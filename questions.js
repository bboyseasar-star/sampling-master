/* D2-SAMPLE 標本調査・母集団の推定：問題文・表・正答・ヒント・解説・誤答の見立てを、同じ params から作る。
 * 文脈・数値はすべて架空（実在の学校・地域・個人のデータは使わない）。
 * 乱数は seed 付きの mulberry32（Math.random・eval・Function は使わない）。
 * 推定値は有理数 {n, d} のまま持ち、丸めは整数の計算だけで行う（浮動小数の誤差を入れない）。 */
(function () {
  'use strict';
  const COURSE_ID = 'sampling';
  const SPEC_ID = 'D2-SAMPLE';
  const RNG_VERSION = 'mulberry32-v1';
  const SCHEMA_VERSION = 2;
  const MAX_RETRY = 50;      // 1問の作り直しの上限（共通仕様 §7-3）
  const GEN_TRIES = 600;     // 1回の生成の中で、条件を満たすまで数を引き直す上限
  const COVERAGE_REQUIRED_GROUPS = ['sample.terms', 'sample.proportion', 'sample.markrecapture'];
  const KANA = ['ア', 'イ', 'ウ', 'エ', 'オ'];

  /* ---------- 乱数 ---------- */
  function fnv(s) { let h = 2166136261; for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619); return h >>> 0; }
  function mulberry32(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
  const int = (r, lo, hi) => lo + Math.floor(r() * (hi - lo + 1));
  const pick = (r, a) => a[Math.floor(r() * a.length)];
  const stepPick = (r, lo, hi, step) => lo + step * int(r, 0, Math.floor((hi - lo) / step));
  function shuffle(r, a) { const b = a.slice(); for (let i = b.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [b[i], b[j]] = [b[j], b[i]]; } return b; }
  function canonical(v) {
    if (Array.isArray(v)) return '[' + v.map(canonical).join(',') + ']';
    if (v && typeof v === 'object') return '{' + Object.keys(v).sort().map(k => JSON.stringify(k) + ':' + canonical(v[k])).join(',') + '}';
    return JSON.stringify(v);
  }

  /* ---------- 整数・有理数（値は小さいので Number の整数で正確に計算できる） ---------- */
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  const lcm = (a, b) => a / gcd(a, b) * b;
  // floor(a / b)（b > 0 の整数）。割り算の丸めの誤差を整数で直す
  function fdiv(a, b) { let q = Math.floor(a / b); while (q * b > a) q--; while ((q + 1) * b <= a) q++; return q; }
  const cdiv = (a, b) => -fdiv(-a, b);
  function rat(n, d) { if (d === undefined) d = 1; if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return { n: n / g, d: d / g }; }
  const eqR = (a, b) => a.n === b.n && a.d === b.d;
  const subR = (a, b) => rat(a.n * b.d - b.n * a.d, a.d * b.d);
  const addR = (a, b) => rat(a.n * b.d + b.n * a.d, a.d * b.d);
  const isInt = r => r.d === 1;
  const isMul = (r, U) => r.d === 1 && r.n % U === 0;
  const geR = (a, k) => a.n >= k * a.d;      // a ≥ k（k は整数）
  const leR = (a, k) => a.n <= k * a.d;
  // 四捨五入（設計 §1-2）: floor((2*num + den*U) / (2*den*U)) * U
  function roundHalfUp(n, d, U) { return fdiv(2 * n + d * U, 2 * d * U) * U; }
  const rhu = (r, U) => roundHalfUp(r.n, r.d, U);
  const round0 = r => roundHalfUp(r.n, r.d, 1);
  const ratLatex = r => (r.d === 1 ? String(r.n) : `\\frac{${r.n}}{${r.d}}`);
  // 解説の小数表示（小数第2位まで。割り切れなければ … を付ける）。MathJax の中で使う
  function decLatex(r) {
    if (r.d === 1) return String(r.n);
    const ip = fdiv(r.n, r.d), h = fdiv(r.n * 100, r.d), exact = (r.n * 100) % r.d === 0;
    const two = String(h - ip * 100).padStart(2, '0');
    if (exact) return `${ip}.${two}`.replace(/0+$/, '').replace(/\.$/, '');
    return `${ip}.${two}\\cdots`;
  }

  /* ---------- 丸め ---------- */
  const PLACE = { 10: '一', 100: '十' };
  const UPPER = { 10: '十', 100: '百' };
  const roundSentence = U => `${PLACE[U]}の位を四捨五入して答えなさい。`;
  // 丸める位の数字（U=10 なら一の位、U=100 なら十の位）と、切り上げか切り捨てか
  function roundDigit(r, U) { const ip = fdiv(r.n, r.d), digit = U === 10 ? ip % 10 : fdiv(ip, 10) % 10; return { digit, up: digit >= 5 }; }
  // 設計 §1-2 のチェック1〜3
  function roundOK(v, U) {
    if (isMul(v, U)) return false;                                   // 1. 丸めが空振りしない
    const ans = rhu(v, U);
    if (roundHalfUp(round0(v), 1, U) !== ans) return false;           // 2. 先に整数へ丸めても同じ答え
    if (ans < 10 * U) return false;                                   // 3. 2けた以上の有効な数
    return true;
  }

  /* ---------- 誤答の見立て ---------- */
  // items: { v: 有理数, code, msg, star（主要誤答）, round（丸め値も登録するか。既定 true） }
  // 正答と同じ値は登録しない。★の誤答（またはその丸め値）が正答と一致したら null（作り直し）
  function buildMis(items, ans, U) {
    const out = [], seen = new Set();
    for (const it of items) {
      if (!it || !it.v) continue;
      const cands = [it.v];
      if (U && it.round !== false) cands.push(rat(rhu(it.v, U)));
      for (let ci = 0; ci < cands.length; ci++) {
        const c = cands[ci], msg = ci > 0 && it.rmsg ? it.rmsg : it.msg;
        if (c.n <= 0) continue;
        if (c.d === 1 && c.n === ans) { if (it.star) return null; continue; }
        const key = c.n + '/' + c.d;
        if (seen.has(key)) continue;
        seen.add(key);
        out.push({ code: it.code, latex: ratLatex(c), value: c, message: msg, star: !!it.star });
      }
    }
    return out;
  }
  // 丸めの誤答（丸め前・整数に丸めただけ・違う位・切り捨て/切り上げの逆）
  function roundMisItems(v, U, ans) {
    const P = PLACE[U], d = roundDigit(v, U), items = [];
    const plain = `${P}の位を四捨五入しよう。答えは${U}の倍数になるよ。`;
    items.push({ v, code: 'SAMPLE-ROUND', msg: plain, star: true, round: false });
    items.push({ v: rat(round0(v)), code: 'SAMPLE-ROUND', msg: plain, star: true, round: false });
    if (U === 100) items.push({ v: rat(rhu(v, 10)), code: 'SAMPLE-ROUND', msg: '四捨五入するのは十の位だよ。十の位の数字を見て、百の位までの数にしよう。', round: false });
    items.push({ v: rat(rhu(v, U * 10)), code: 'SAMPLE-ROUND', msg: `四捨五入するのは${P}の位だよ。${U}の倍数にしよう。`, round: false });
    const lo = fdiv(v.n, v.d * U) * U, other = lo === ans ? lo + U : lo;
    items.push({ v: rat(other), code: 'SAMPLE-ROUND', msg: `${P}の位の数字が${d.digit}なので、${d.up ? '切り上げ' : '切り捨て'}だよ。`, round: false });
    return items;
  }

  /* ---------- 表示の小物 ---------- */
  const M = s => `\\(${s}\\)`;
  const fracL = (a, b) => `\\frac{${a}}{${b}}`;
  // 比の対応表（ヒント2・解説で共通）。head: [左上, 列1, 列2]、rows: [[見出し, 値, 値], …]。□ は求める数
  function ratioTable(head, rows) {
    const cell = v => (v === '□' ? '<td class="unknown">□</td>' : `<td>${v}</td>`);
    return `<table class="ratio-table"><thead><tr>${head.map((h, i) => (i ? `<th scope="col">${h}</th>` : `<th scope="col" class="corner">${h}</th>`)).join('')}</tr></thead><tbody>${rows.map(rw => `<tr><th scope="row">${rw[0]}</th>${cell(rw[1])}${cell(rw[2])}</tr>`).join('')}</tbody></table>`;
  }
  const P_ = s => `<p>${s}</p>`;

  /* =====================================================================
   * Q1 sample.terms 母集団・標本の区別（選択ボタン。5つを毎回同じ順で出す）
   * =================================================================== */
  const TERM_CHOICES = [
    { id: 'population', label: '母集団' }, { id: 'sample', label: '標本' }, { id: 'sampleSize', label: '標本の大きさ' },
    { id: 'census', label: '全数調査' }, { id: 'sampleSurvey', label: '標本調査' }
  ];
  const TERM_LABEL = Object.fromEntries(TERM_CHOICES.map(c => [c.id, c.label]));
  const TERM_CTX = [
    { id: 'school', org: 'ある中学校', pop: N => `全校生徒${N}人`, what: '1日の睡眠時間', N: [420, 780, 10], ns: [40, 50, 60, 80], unit: '人', obj: '生徒' },
    { id: 'town', org: 'ある町', pop: N => `町の全世帯${N}世帯`, what: '1日に出るごみの量', N: [2000, 6000, 100], ns: [100, 150, 200, 300], unit: '世帯', obj: '世帯' },
    { id: 'factory', org: 'ある工場', pop: N => `その日に作った電池${N}個`, what: '使える時間', N: [3000, 9000, 500], ns: [50, 80, 100], unit: '個', obj: '電池' },
    { id: 'farm', org: 'ある農園', pop: N => `その年にとれたみかん${N}個`, what: '糖度', N: [5000, 20000, 1000], ns: [100, 200], unit: '個', obj: 'みかん' },
    { id: 'library', org: 'ある図書館', pop: N => `すべての本${N}冊`, what: '1年間に貸し出された回数', N: [8000, 30000, 1000], ns: [100, 200, 300], unit: '冊', obj: '本' }
  ];
  const TC = Object.fromEntries(TERM_CTX.map(c => [c.id, c]));
  // 全数調査・標本調査のどちらが適するかが、教科書の扱いで一意に決まる場面だけ
  const SURVEY_SCENES = [
    { text: 'ある学校で行う生徒の健康診断', ans: 'census', why: '一人一人の結果が必要' },
    { text: 'ある高校の入学試験', ans: 'census', why: '受験者全員の結果が必要' },
    { text: 'あるクラスで行う修学旅行の参加希望の調査', ans: 'census', why: '一人一人の希望が必要' },
    { text: '飛行機に乗る前の手荷物検査', ans: 'census', why: '1つでも見のがすと困る' },
    { text: 'ある工場で作った電池の、使える時間の検査', ans: 'sampleSurvey', why: '全部調べると売る電池がなくなる' },
    { text: 'ある工場で作った缶詰の、中身の検査', ans: 'sampleSurvey', why: '開けると売れなくなる' },
    { text: 'ある川の水の汚れぐあいの調査', ans: 'sampleSurvey', why: '川の水を全部調べることはできない' },
    { text: 'ある湖にいる魚の数の調査', ans: 'sampleSurvey', why: '全部をつかまえることはできない' },
    { text: 'ある地域のテレビ番組の視聴率の調査', ans: 'sampleSurvey', why: '全世帯を調べると時間や費用がかかりすぎる' }
  ];
  const T_TERMS = {
    id: 'terms', tag: 'sample.terms', diff: 1, variants: ['population', 'sample', 'sampleSize', 'survey'],
    gen(r, o) {
      const variant = o.variant || pick(r, T_TERMS.variants);
      if (variant === 'survey') return { variant, scene: int(r, 0, SURVEY_SCENES.length - 1) };
      const c = pick(r, TERM_CTX);
      return { variant, ctx: c.id, N: stepPick(r, c.N[0], c.N[1], c.N[2]), n: pick(r, c.ns) };
    },
    safe(o) { const v = o.variant || 'population'; return v === 'survey' ? { variant: v, scene: 0 } : { variant: v, ctx: 'school', N: 600, n: 50 }; },
    build(p) {
      const KIND_MIX = '問われているのは調査の種類か、集団（数）の名前かを確かめよう。';
      if (p.variant === 'survey') {
        const s = SURVEY_SCENES[p.scene];
        if (!s) return null;
        const ans = s.ans, fb = {};
        TERM_CHOICES.forEach(c => { if (c.id !== ans) fb[c.id] = (c.id === 'census' || c.id === 'sampleSurvey') ? '全部を調べる必要があるか、一部でよいかを考えよう。' : KIND_MIX; });
        return {
          type: 'choice', ctx: 'scene' + p.scene,
          prompt: `次の調査は、全数調査と標本調査のどちらが適していますか。下の5つから1つ選びなさい。<span class="scene-box">${s.text}</span>`,
          choices: TERM_CHOICES, spec: { kind: 'term', canonicalValue: ans }, answerText: TERM_LABEL[ans], choiceFeedback: fb,
          hints: [
            P_('全部を1つ残らず調べる必要がある調査かな。それとも、一部を調べて全体のようすがわかればよい調査かな。'),
            P_('全部を調べると製品がこわれて売れなくなる・時間や費用がかかりすぎる・そもそも全部は調べられない、という場合は一部だけを調べます。一人一人の結果がどうしても必要な場合は全部を調べます。'),
            P_(`「${s.text}」は、${s.why}ので、<b>${TERM_LABEL[ans]}</b>が適しています。`)
          ],
          point: '全部を調べる必要があるか、一部を調べればよいかで考えよう。', codes: ['SAMPLE-TERMS']
        };
      }
      const c = TC[p.ctx];
      if (!c || !c.ns.includes(p.n)) return null;
      const ans = p.variant, popText = c.pop(p.N), sampText = `選んだ${p.n}${c.unit}の${c.obj}`;
      // 下線部ア・イを問わない問題（標本の大きさ）では、下線と記号を付けない
      const ul = (mark, text) => (ans === 'sampleSize' ? text : `<u class="ul"><b class="ul-mark">${mark}</b>${text}</u>`);
      const lead = `${c.org}で、${ul('ア', popText)}の${c.what}の傾向を調べるために、その中から無作為に${p.n}${c.unit}を選び、${ul('イ', sampText)}について調べました。`;
      const ask = ans === 'population' ? '下線部アを何といいますか。' : ans === 'sample' ? '下線部イを何といいますか。' : `この調査で、${p.n}という数を何といいますか。`;
      const fb = {};
      TERM_CHOICES.forEach(ch => {
        if (ch.id === ans) return;
        if (ch.id === 'census' || ch.id === 'sampleSurvey') { fb[ch.id] = KIND_MIX; return; }
        if (ans === 'population') fb[ch.id] = ch.id === 'sample' ? '調べたい全体が母集団、実際に調べた一部が標本だよ。' : '下線部アは数ではなく、調べたい集団全体だよ。';
        else if (ans === 'sample') fb[ch.id] = ch.id === 'population' ? `実際に調べたのは選んだ${p.n}${c.unit}だけ。それが標本だよ。` : `下線部イは数ではなく、実際に調べた${c.obj}の集まりだよ。`;
        else fb[ch.id] = `${p.n}は集団そのものではなく、標本にふくまれる数。それを標本の大きさというよ。`;
      });
      const mark = ans === 'population' ? '下線部アは母集団' : ans === 'sample' ? '下線部イは標本' : `${p.n}は標本の大きさ`;
      return {
        type: 'choice', ctx: c.id,
        prompt: `${lead}${ask}下の5つから1つ選びなさい。`,
        choices: TERM_CHOICES, spec: { kind: 'term', canonicalValue: ans }, answerText: TERM_LABEL[ans], choiceFeedback: fb,
        hints: [
          P_('この調査で「知りたい」のはどの集団全体かな。実際に調べたのはどの集団かな。'),
          P_(`調査で使う3つの言葉は、①調べたい集団全体、②全体から取り出して実際に調べた一部、③取り出した一部の個数、を表します。${ans === 'sampleSize' ? `${p.n}という数` : ans === 'population' ? '下線部ア' : '下線部イ'}は①〜③のどれにあたるかな。`),
          P_(`${popText}が調べたい全体なので<b>母集団</b>、${sampText}が実際に調べた一部なので<b>標本</b>、標本にふくまれる個数${p.n}を<b>標本の大きさ</b>といいます。${mark}です。`)
        ],
        point: '「調べたい全体」と「実際に調べた一部」と「その個数」を区別しよう。', codes: ['SAMPLE-TERMS']
      };
    }
  };

  /* =====================================================================
   * Q2 sample.random 無作為抽出になっているものを「すべて選ぶ」
   * =================================================================== */
  const RANDOM_CTX = [
    { id: 'S', org: 'ある中学校', pop: N => `全校生徒${N}人`, whats: ['1日の睡眠時間', '1日の家庭学習の時間', '1か月に読んだ本の冊数'], N: [420, 780, 10], ns: [40, 50, 60, 80], unit: '人', obj: '生徒', cs: [1, 2, 3],
      ok: [
        { id: 'S-ok1', t: (N, n) => `全校生徒に1から${N}までの番号をつけ、コンピューターで乱数を発生させて、出た番号の${n}人を選ぶ。`, why: 'コンピューターの乱数で選ぶので' },
        { id: 'S-ok2', t: (N, n) => `全校生徒の名前を1枚に1人ずつ書いたくじをつくり、よくかき混ぜてから${n}枚引いて選ぶ。`, why: '全員分のくじをよく混ぜて引くので' },
        { id: 'S-ok3', t: (N, n) => `全校生徒に番号をつけ、0から9までの数字が同じように出る乱数さいを投げて番号を決め、${n}人を選ぶ。`, why: '乱数さいで番号を決めるので' }
      ],
      ng: [
        { id: 'S-ng1', t: (N, n) => `3年生の中から${n}人を選ぶ。`, reason: '1・2年生は選ばれない' },
        { id: 'S-ng2', t: (N, n) => `運動部に入っている生徒の中から${n}人を選ぶ。`, reason: '運動部以外の生徒は選ばれない' },
        { id: 'S-ng3', t: (N, n) => `調査に答えたいと申し出た生徒から、先着順に${n}人を選ぶ。`, reason: '申し出なかった生徒は選ばれない' },
        { id: 'S-ng4', t: (N, n) => `調査をする係の生徒が、話しかけやすい生徒を${n}人選ぶ。`, reason: '選ぶ人の考えが入る' },
        { id: 'S-ng5', t: (N, n) => `朝、校門を早く通った順に${n}人を選ぶ。`, reason: '遅く来た生徒は選ばれない' },
        { id: 'S-ng6', t: (N, n) => `昼休みに図書室にいた生徒から${n}人を選ぶ。`, reason: '図書室にいなかった生徒は選ばれない' }
      ] },
    { id: 'T', org: 'ある町', pop: N => `町の全世帯${N}世帯`, whats: ['1日に出るごみの量', '朝食を家で食べる人数'], N: [2000, 6000, 100], ns: [100, 150, 200, 300], unit: '世帯', obj: '世帯', cs: [1, 2],
      ok: [
        { id: 'T-ok1', t: (N, n) => `全世帯に番号をつけ、コンピューターで乱数を発生させて${n}世帯を選ぶ。`, why: 'コンピューターの乱数で選ぶので' },
        { id: 'T-ok2', t: (N, n) => `全世帯の番号を書いたくじをよく混ぜて${n}枚引き、その世帯を選ぶ。`, why: '全世帯分のくじをよく混ぜて引くので' }
      ],
      ng: [
        { id: 'T-ng1', t: (N, n) => `駅前で通りかかった人に声をかけ、${n}世帯分を答えてもらう。`, reason: '駅前を通らない人の世帯は選ばれない' },
        { id: 'T-ng2', t: (N, n) => `町役場に近い世帯から順に${n}世帯を選ぶ。`, reason: '町役場から遠い世帯は選ばれない' },
        { id: 'T-ng3', t: (N, n) => `町のホームページで回答を集め、答えてくれた${n}世帯を選ぶ。`, reason: '答えなかった世帯は選ばれない' },
        { id: 'T-ng4', t: (N, n) => `調査員が知り合いの${n}世帯を選ぶ。`, reason: '選ぶ人の考えが入る' }
      ] },
    { id: 'F', org: 'ある工場', pop: N => `その日に作った製品${N}個`, whats: ['不良品の割合'], N: [3000, 9000, 500], ns: [50, 80, 100], unit: '個', obj: '製品', cs: [2],
      ok: [
        { id: 'F-ok1', t: (N, n) => `その日に作った製品すべてに番号をつけ、コンピューターで乱数を発生させて${n}個を選ぶ。`, why: 'コンピューターの乱数で選ぶので' },
        { id: 'F-ok2', t: (N, n) => `製品の番号を書いたくじをよく混ぜて${n}枚引き、その製品を選ぶ。`, why: 'すべての製品の分のくじをよく混ぜて引くので' }
      ],
      ng: [
        { id: 'F-ng1', t: (N, n) => `朝いちばんに作られた${n}個を選ぶ。`, reason: 'ほかの時間に作られた製品は選ばれない' },
        { id: 'F-ng2', t: (N, n) => `見た目のよい製品を${n}個選ぶ。`, reason: '選ぶ人の考えが入る' },
        { id: 'F-ng3', t: (N, n) => `何台かある機械のうち、1台の機械で作られた製品から${n}個を選ぶ。`, reason: 'ほかの機械で作られた製品は選ばれない' }
      ] }
  ];
  const RCX = Object.fromEntries(RANDOM_CTX.map(c => [c.id, c]));
  const T_RANDOM_SET = {
    id: 'random-set', tag: 'sample.random', diff: 1,
    gen(r) {
      const c = pick(r, RANDOM_CTX), cnt = pick(r, c.cs);
      const ok = shuffle(r, c.ok).slice(0, cnt).map(x => x.id), ng = shuffle(r, c.ng).slice(0, 5 - cnt).map(x => x.id);
      return { ctx: c.id, what: int(r, 0, c.whats.length - 1), N: stepPick(r, c.N[0], c.N[1], c.N[2]), n: pick(r, c.ns), order: shuffle(r, ok.concat(ng)) };
    },
    safe() { return { ctx: 'S', what: 0, N: 600, n: 50, order: ['S-ng1', 'S-ok1', 'S-ng4', 'S-ok2', 'S-ng5'] }; },
    build(p) {
      const c = RCX[p.ctx];
      if (!c || !Array.isArray(p.order) || p.order.length !== 5 || new Set(p.order).size !== 5) return null;
      const all = Object.fromEntries(c.ok.map(x => [x.id, Object.assign({ ok: true }, x)]).concat(c.ng.map(x => [x.id, Object.assign({ ok: false }, x)])));
      if (p.order.some(id => !all[id])) return null;
      const choices = p.order.map((id, i) => ({ key: KANA[i], id, text: all[id].t(p.N, p.n), ok: all[id].ok, reason: all[id].reason || '', why: all[id].why || '' }));
      const okKeys = choices.filter(x => x.ok).map(x => x.key), ngs = choices.filter(x => !x.ok);
      if (!okKeys.length || !ngs.length) return null;
      const ex = ngs[0];
      const h3 = '<ul class="judge-list">' + choices.map(x => `<li><b>${x.key}</b> ${x.ok ? `○：${x.why}、どの${c.obj}も同じ確からしさで選ばれる。` : `×：${x.reason}。`}</li>`).join('') + `</ul><p>適切なものは<b>${okKeys.join('、')}</b>です。</p>`;
      return {
        type: 'multi', ctx: c.id,
        prompt: `${c.org}で、${c.pop(p.N)}の${c.whats[p.what]}を調べるために、${p.n}${c.unit}を選んで標本調査を行います。標本の選び方として<b>適切なもの</b>を、次のア〜オの中から<b>すべて</b>選びなさい。`,
        choices, objWord: c.obj, spec: { kind: 'unorderedSet', canonicalValue: okKeys }, answerText: okKeys.join('、'),
        hints: [
          P_(`どの${c.obj}も同じ確からしさで選ばれる方法か、ア〜オを1つずつ確かめよう。`),
          P_(`選ばれる可能性がない${c.obj}がある方法や、選ぶ人の考えが入る方法は適切ではありません。たとえば${ex.key}は、${ex.reason}。ほかの選び方も同じように確かめよう。`),
          h3
        ],
        point: `「どの${c.obj}も同じ確からしさで選ばれるか」を1つずつ確かめよう。乱数やくじで選ぶ方法は無作為に選ぶ方法です。`, codes: ['SAMPLE-BIAS']
      };
    }
  };

  /* =====================================================================
   * Q3・Q4 sample.proportion 標本の割合から推定
   * =================================================================== */
  const PROP_CTX = [
    { id: 'school', N: [420, 780], step: 10, ns: [30, 40, 50, 60], p: [50, 90], unit: '人',
      intro: (N, n, x) => `ある中学校の全校生徒${N}人から無作為に${n}人を選んで調べたところ、「毎日朝食を食べる」と答えた生徒は${x}人でした。`,
      ask: 'この中学校の全校生徒のうち、「毎日朝食を食べる」と答える生徒はおよそ何人と考えられますか。',
      pop: '全校生徒', sampleWord: '選んだ生徒', cond: '「毎日朝食を食べる」と答えた生徒', notCond: '「毎日朝食を食べる」と答えなかった生徒', row: '「毎日朝食を食べる」生徒' },
    { id: 'beans', N: [600, 3000], step: 10, ns: [40, 50, 60, 80], p: [10, 50], unit: '個',
      intro: (N, n, x) => `袋の中に白い豆と黒い豆が合わせて${N}個入っています。袋の中をよくかき混ぜてから無作為に${n}個を取り出して調べたところ、黒い豆は${x}個でした。`,
      ask: '袋の中の黒い豆はおよそ何個と考えられますか。',
      pop: '袋の中の豆', sampleWord: '取り出した豆', cond: '黒い豆', notCond: '白い豆', row: '黒い豆' },
    { id: 'factory', N: [2000, 12000], step: 100, ns: [100, 200, 250, 400], p: [1, 8], unit: '個',
      intro: (N, n, x) => `ある工場でその日に作った製品${N}個から無作為に${n}個を選んで調べたところ、不良品は${x}個でした。`,
      ask: 'その日に作った製品のうち、不良品はおよそ何個と考えられますか。',
      pop: 'その日に作った製品', sampleWord: '選んだ製品', cond: '不良品', notCond: '不良品ではない製品', row: '不良品' },
    { id: 'town', N: [2000, 8000], step: 100, ns: [100, 150, 200], p: [15, 45], unit: '世帯',
      intro: (N, n, x) => `ある町の全世帯${N}世帯から無作為に${n}世帯を選んで調べたところ、ペットを飼っている世帯は${x}世帯でした。`,
      ask: 'この町の全世帯のうち、ペットを飼っている世帯はおよそ何世帯と考えられますか。',
      pop: '町の全世帯', sampleWord: '選んだ世帯', cond: 'ペットを飼っている世帯', notCond: 'ペットを飼っていない世帯', row: 'ペットを飼っている世帯' },
    { id: 'library', N: [8000, 30000], step: 100, ns: [100, 200, 300], p: [10, 40], unit: '冊',
      intro: (N, n, x) => `ある図書館の本${N}冊から無作為に${n}冊を選んで調べたところ、1年間に一度も貸し出されなかった本は${x}冊でした。`,
      ask: 'この図書館の本のうち、1年間に一度も貸し出されなかった本はおよそ何冊と考えられますか。',
      pop: '図書館の本', sampleWord: '選んだ本', cond: '1年間に一度も貸し出されなかった本', notCond: '1年間に1回以上貸し出された本', row: '貸し出されなかった本' }
  ];
  const PCX = Object.fromEntries(PROP_CTX.map(c => [c.id, c]));
  function propX(r, c, n) {
    const xmin = Math.max(1, cdiv(c.p[0] * n, 100)), xmax = Math.min(n - 1, fdiv(c.p[1] * n, 100));
    return xmin > xmax ? null : int(r, xmin, xmax);
  }
  function propBaseChecks(p, c) {
    if (!c || !c.ns.includes(p.n) || p.N < c.N[0] || p.N > c.N[1] || p.N % c.step) return false;
    if (!(p.x >= 1 && p.x <= p.n - 1)) return false;
    if (p.x * 100 < c.p[0] * p.n || p.x * 100 > c.p[1] * p.n) return false;   // 割合が文脈の範囲
    return true;
  }
  // Q3 と Q4 で共通の誤答（標本割合の型）
  function propMisItems(p, c, E) {
    const items = [
      { v: rat(p.x), code: 'SAMPLE-COUNT', msg: `${p.x}は標本の中の数だよ。母集団全体ではどれくらいになるかを考えよう。`, rmsg: `それは標本の中の数（${p.x}）をもとにした数だよ。母集団全体ではどれくらいになるかを考えよう。`, star: true },
      { v: subR(rat(p.N), E), code: 'SAMPLE-COUNT', msg: `それは${c.notCond}の数だよ。何を求めるかをもう一度読もう。`, star: true },
      { v: rat(p.N * p.n, p.x), code: 'SAMPLE-RATIO', msg: `比の対応が逆だよ。標本の${p.n}と母集団の${p.N}、標本の${p.x}と求める数を対応させよう。` },
      { v: rat(100 * p.x, p.n), code: 'SAMPLE-RATIO', msg: `それは割合（％）だよ。割合を全体の${p.N}にかけよう。` }
    ];
    if (p.n - p.x > 0) items.push({ v: rat(p.N * p.x, p.n - p.x), code: 'SAMPLE-COUNT', msg: `割合の分母は標本の大きさ${p.n}だよ。` });
    return items;
  }
  function propTable(p, c) { return ratioTable(['', `標本（${c.sampleWord}）`, `母集団（${c.pop}）`], [['全体の数', p.n, p.N], [`${c.row}の数`, p.x, '□']]); }
  const T_PROP_EXACT = {
    id: 'prop-exact', tag: 'sample.proportion', diff: 1,
    gen(r, o) {
      const c = pick(r, PROP_CTX.filter(x => x.id !== o.avoidCtx)), n = pick(r, c.ns), x = propX(r, c, n);
      if (x === null) return null;
      const L = lcm(p_b(x, n), c.step), lo = cdiv(c.N[0], L) * L, hi = fdiv(c.N[1], L) * L;
      if (lo > hi) return null;
      return { ctx: c.id, N: stepPick(r, lo, hi, L), n, x };
    },
    safe(o) { return o.avoidCtx === 'school' ? { ctx: 'town', N: 4000, n: 200, x: 60 } : { ctx: 'school', N: 600, n: 50, x: 36 }; },
    build(p) {
      const c = PCX[p.ctx];
      if (!propBaseChecks(p, c)) return null;
      const E = rat(p.N * p.x, p.n);
      if (!isInt(E)) return null;
      const e = E.n;
      if (e < 10 || e === p.x || e === p.N - e || e === p.N || e === p.n) return null;
      if (eqR(E, rat(p.N * p.n, p.x)) || eqR(E, rat(100 * p.x, p.n))) return null;
      const mis = buildMis(propMisItems(p, c, E), e, null);
      if (!mis) return null;
      return {
        type: 'number', ctx: c.id, prompt: c.intro(p.N, p.n, p.x) + c.ask, unit: c.unit,
        spec: { kind: 'rational', canonicalValue: { n: e, d: 1 } }, answerLatex: String(e), answerText: String(e), estimate: E, mis,
        hints: [
          P_(`母集団は${c.pop}${p.N}${c.unit}、標本は無作為に選んだ${p.n}${c.unit}です。標本の中で${c.cond}がしめる割合と、母集団の中で${c.cond}がしめる割合は、ほぼ等しいと考えます。`),
          propTable(p, c) + P_(`標本での割合は ${M(fracL(p.x, p.n))} です。母集団での数を□として、比例式をつくろう。`),
          P_(`標本での割合は ${M(fracL(p.x, p.n))}。母集団でも同じ割合と考えて、${M(`${p.N}\\times${fracL(p.x, p.n)}=${e}`)}。（または ${M(`${p.n}:${p.x}=${p.N}:\\square`)} より ${M(`\\square=${e}`)}。）`) + P_(`${c.cond}は、およそ<b>${e}${c.unit}</b>と考えられます。`)
        ],
        point: '標本の割合（あてはまる数÷標本の大きさ）を、母集団の数にかけよう。'
      };
    }
  };
  function p_b(x, n) { return n / gcd(x, n); }
  const T_PROP_ROUND = {
    id: 'prop-round', tag: 'sample.proportion', diff: 2,
    gen(r, o) {
      const c = pick(r, PROP_CTX.filter(x => x.id !== o.avoidCtx)), n = pick(r, c.ns), x = propX(r, c, n);
      if (x === null) return null;
      const N = stepPick(r, c.N[0], c.N[1], c.step), E = rat(N * x, n);
      let U = N < 2000 ? 10 : pick(r, [10, 100]);
      if (!geR(E, 1000)) U = 10;
      return { ctx: c.id, N, n, x, U, dir: r() < 0.5 ? 'up' : 'down' };
    },
    safe(o) { return o.avoidCtx === 'school' ? { ctx: 'town', N: 4300, n: 150, x: 41, U: 10, dir: 'up' } : { ctx: 'school', N: 420, n: 30, x: 16, U: 10, dir: 'down' }; },
    build(p) {
      const c = PCX[p.ctx];
      if (!propBaseChecks(p, c) || (p.U !== 10 && p.U !== 100)) return null;
      if (p.U === 100 && p.N < 2000) return null;
      const E = rat(p.N * p.x, p.n);
      if (p.U === 100 && !geR(E, 1000)) return null;
      if (!roundOK(E, p.U)) return null;
      const ans = rhu(E, p.U), up = ans * E.d > E.n;
      if ((p.dir === 'up') !== up) return null;
      if (eqR(E, rat(p.x)) || eqR(E, subR(rat(p.N), E)) || eqR(E, rat(p.N * p.n, p.x)) || eqR(E, rat(100 * p.x, p.n))) return null;
      if (ans === p.N || ans === p.n || ans === p.x) return null;
      const mis = buildMis(propMisItems(p, c, E).concat(roundMisItems(E, p.U, ans)), ans, p.U);
      if (!mis) return null;
      const d = roundDigit(E, p.U);
      return {
        type: 'number', ctx: c.id, prompt: c.intro(p.N, p.n, p.x) + c.ask + roundSentence(p.U), unit: c.unit, U: p.U,
        spec: { kind: 'rational', canonicalValue: { n: ans, d: 1 }, roundUnit: p.U }, answerLatex: String(ans), answerText: String(ans), estimate: E, mis,
        hints: [
          P_(`母集団は${c.pop}${p.N}${c.unit}、標本は無作為に選んだ${p.n}${c.unit}です。標本の中で${c.cond}がしめる割合と、母集団の中で${c.cond}がしめる割合は、ほぼ等しいと考えます。最後に${PLACE[p.U]}の位を四捨五入します。`),
          propTable(p, c) + P_(`標本での割合は ${M(fracL(p.x, p.n))} です。母集団での数を□として、比例式をつくろう。`),
          P_(`標本での割合は ${M(fracL(p.x, p.n))}。母集団でも同じ割合と考えて、${M(`${p.N}\\times${fracL(p.x, p.n)}=${decLatex(E)}`)}。`) + P_(`${PLACE[p.U]}の位の数字は${d.digit}なので${d.up ? '切り上げ' : '切り捨て'}て、${c.cond}は、およそ<b>${ans}${c.unit}</b>と考えられます。`)
        ],
        point: `標本の割合を母集団の数にかけたあと、${PLACE[p.U]}の位を四捨五入しよう。`
      };
    }
  };

  /* =====================================================================
   * Q5 sample.aggregate 複数回の調査を合計して推定（毎回同じ個数を取り出す）
   * =================================================================== */
  const AGG_CTX = [
    { id: 'ball', box: '箱', a: '赤い玉', b: '白い玉', unit: '個' },
    { id: 'beads', box: '袋', a: '青いビーズ', b: '黄色いビーズ', unit: '個' },
    { id: 'go', box: '袋', a: '黒い碁石', b: '白い碁石', unit: '個' },
    { id: 'lot', box: '箱', a: '当たりくじ', b: 'はずれくじ', unit: '本' }
  ];
  const ACX = Object.fromEntries(AGG_CTX.map(c => [c.id, c]));
  const aggSpread = n => Math.max(1, Math.round(0.25 * n));
  const T_AGG = {
    id: 'aggregate', tag: 'sample.aggregate', diff: 2,
    gen(r) {
      const c = pick(r, AGG_CTX), k = pick(r, [3, 4, 5]), n = pick(r, [10, 20, 25, 30]), N = stepPick(r, 300, 2000, 10), kn = k * n;
      const Ss = [];
      for (let S = cdiv(15 * kn, 100); S <= fdiv(60 * kn, 100); S++) if ((N * S) % kn === 0 && S >= k && S <= k * (n - 1)) Ss.push(S);
      if (!Ss.length) return null;
      const S = pick(r, Ss), dd = aggSpread(n);
      const lo = Math.max(1, cdiv(S - dd * k, k)), hi = Math.min(n - 1, fdiv(S + dd * k, k));
      for (let t = 0; t < 60; t++) {
        const xs = [];
        for (let i = 0; i < k - 1; i++) xs.push(int(r, lo, hi));
        const last = S - xs.reduce((a, b) => a + b, 0);
        if (last < lo || last > hi) continue;
        xs.push(last);
        return { ctx: c.id, N, n, k, xs: shuffle(r, xs) };
      }
      return null;
    },
    safe() { return { ctx: 'ball', N: 600, n: 20, k: 4, xs: [7, 5, 6, 6] }; },
    build(p) {
      const c = ACX[p.ctx];
      if (!c || ![3, 4, 5].includes(p.k) || ![10, 20, 25, 30].includes(p.n) || p.N < 300 || p.N > 2000 || p.N % 10) return null;
      const xs = p.xs, k = p.k, n = p.n, N = p.N, kn = k * n;
      if (!Array.isArray(xs) || xs.length !== k) return null;
      const S = xs.reduce((a, b) => a + b, 0), dd = aggSpread(n);
      if (xs.some(x => x < 1 || x > n - 1 || Math.abs(k * x - S) > dd * k)) return null;
      if (new Set(xs).size < 2 || xs[0] * k === S) return null;
      if (S * 100 < 15 * kn || S * 100 > 60 * kn) return null;
      const E = rat(N * S, kn);
      if (!isInt(E)) return null;
      const e = E.n;
      if (e < 10 || e >= N || e === N || e === n || e === k || xs.includes(e) || e === S || e === kn) return null;
      const mean = rat(S, k);
      const mis = buildMis([
        { v: rat(N * xs[0], n), code: 'SAMPLE-COUNT', msg: `1回分ではなく、${k}回の結果をすべて合わせて考えよう。`, star: true },
        { v: rat(N * S, n), code: 'SAMPLE-COUNT', msg: `${k}回で取り出したのは全部で ${k}×${n}＝${kn}${c.unit} だよ。分母に注意しよう。`, star: true },
        { v: rat(S), code: 'SAMPLE-COUNT', msg: `${S}は取り出した中の${c.a}の合計だよ。${c.box}全体ではどれくらいになるか考えよう。` },
        { v: mean, code: 'SAMPLE-COUNT', msg: `それは1回あたりの平均の数だよ。全体の${N}${c.unit}ではどれくらいかを求めよう。` },
        { v: rat(N - e), code: 'SAMPLE-COUNT', msg: `それは${c.b}の数だよ。` },
        { v: rat(N * kn, S), code: 'SAMPLE-RATIO', msg: '比の対応が逆だよ。取り出した合計と全体、取り出した中の数と求める数を対応させよう。' }
      ], e, null);
      if (!mis) return null;
      const sumText = xs.join('+');
      return {
        type: 'number', ctx: c.id, unit: c.unit,
        prompt: `${c.box}の中に、${c.a}と${c.b}が合わせて${N}${c.unit}入っています。この${c.box}から無作為に${n}${c.unit}を取り出し、${c.a}の数を数えてからもとにもどし、よくかき混ぜる、ということを${k}回くり返したところ、下の表のようになりました。${k}回の結果をすべて合わせて考えると、${c.box}の中の${c.a}はおよそ何${c.unit}と考えられますか。`,
        display: { kind: 'trialTable', head: '回', cols: xs.map((_, i) => `${i + 1}回目`), rowHead: `${c.a}の数（${c.unit}）`, values: xs.slice() },
        spec: { kind: 'rational', canonicalValue: { n: e, d: 1 } }, answerLatex: String(e), answerText: String(e), estimate: E, mis,
        hints: [
          P_(`${k}回で取り出した${c.unit === '本' ? 'くじ' : 'もの'}は全部で何${c.unit}で、そのうち${c.a}は全部で何${c.unit}かな。`),
          P_(`取り出した数の合計は ${k}×${n}＝${kn}${c.unit}、${c.a}の合計は ${sumText}＝${S}${c.unit} です。`) + ratioTable(['', `取り出した合計`, `${c.box}全体`], [['全体の数', kn, N], [`${c.a}の数`, S, '□']]) + P_('この表から比例式をつくろう。'),
          P_(`合計 ${kn}${c.unit} のうち${c.a}は ${S}${c.unit} なので、割合は ${M(fracL(S, kn))}。${c.box}全体の ${N}${c.unit} でも同じ割合と考えて、${M(`${N}\\times${fracL(S, kn)}=${e}`)}。（1回あたりの平均の数を使って考えても、同じ答えになります。）`) + P_(`${c.a}は、およそ<b>${e}${c.unit}</b>と考えられます。`)
        ],
        point: '何回分かの結果は、取り出した数も、あてはまる数も、すべて合計してから割合を求めよう。'
      };
    }
  };

  /* =====================================================================
   * Q6・Q9 sample.markrecapture 印をつけて戻す推定
   * =================================================================== */
  const MARK_CTX = [
    { id: 'pond', place: 'ある池', short: '池', ani: '魚', range: [200, 2000] },
    { id: 'swamp', place: 'ある沼', short: '沼', ani: 'ザリガニ', range: [150, 1200] },
    { id: 'forest', place: 'ある林', short: '林', ani: 'カブトムシ', range: [100, 800] },
    { id: 'field', place: 'ある草原', short: '草原', ani: 'バッタ', range: [300, 3000] }
  ];
  const MCX = Object.fromEntries(MARK_CTX.map(c => [c.id, c]));
  function markPrompt(c, p) {
    return `${c.place}にいる${c.ani}の数を調べるために、${c.ani}を${p.M}匹つかまえて印をつけ、すべて${c.short}にもどしました。数日後、印のついた${c.ani}が全体によく混ざったころに、${c.ani}を${p.C}匹つかまえたところ、そのうち印のついた${c.ani}は${p.R}匹でした。${c.short}にいる${c.ani}はおよそ何匹と考えられますか。ただし、この間に${c.short}の${c.ani}の数は変わらず、印のついた${c.ani}も印のついていない${c.ani}も同じようにつかまるものとします。`;
  }
  function markMisItems(c, p) {
    const { M: m, C, R } = p, items = [
      { v: rat(m * R, C), code: 'SAMPLE-MARK', msg: `比の対応が逆だよ。2回目の${C}匹と${c.short}全体、印つきの${R}匹とはじめの${m}匹を対応させよう。`, star: true },
      { v: rat(m + C), code: 'SAMPLE-MARK', msg: `たし算では全体の数は求められないよ。印のついた${c.ani}の割合を使おう。`, star: true },
      { v: rat(m + C - R), code: 'SAMPLE-MARK', msg: `それは実際につかまえた${c.ani}の数だよ。${c.short}全体の数を割合で推定しよう。`, rmsg: `それは実際につかまえた${c.ani}の数（${m + C - R}匹）をもとにした数だよ。${c.short}全体の数を割合で推定しよう。` },
      { v: rat(m * C), code: 'SAMPLE-MARK', msg: `印のついた${R}匹も使おう。` }
    ];
    const cr = rat(C * R, m); if (isInt(cr)) items.push({ v: cr, code: 'SAMPLE-MARK', msg: '印のついた数どうし、全体の数どうしを対応させよう。' });
    if (C - R > 0) { const z = rat(m * C, C - R); if (isInt(z)) items.push({ v: z, code: 'SAMPLE-MARK', msg: '印のついた数どうし、全体の数どうしを対応させよう。' }); }
    return items;
  }
  function markTable(c, p) { return ratioTable(['', `2回目につかまえた${c.ani}`, `${c.short}全体の${c.ani}`], [['印のついた数', p.R, p.M], ['全体の数', p.C, '□']]); }
  function markBaseChecks(c, p, N) {
    if (!c) return false;
    const { M: m, C, R } = p;
    if (!(R >= 1 && R <= Math.min(m, C))) return false;             // 1 ≤ R ≤ min(M, C)
    if (!geR(N, Math.max(m, C))) return false;                       // N ≥ max(M, C)
    if (3 * R > C) return false;                                     // 印つきが多すぎない（R/C ≤ 1/3）
    if (!geR(N, c.range[0]) || !leR(N, c.range[1])) return false;    // 文脈の範囲
    return true;
  }
  const T_MARK_EXACT = {
    id: 'mark-exact', tag: 'sample.markrecapture', diff: 2,
    gen(r, o) {
      const c = pick(r, MARK_CTX.filter(x => x.id !== o.avoidCtx)), R = int(r, 3, 15), q = int(r, 4, 20), C = q * R;
      if (C > 120) return null;
      return { ctx: c.id, M: stepPick(r, 20, 120, 5), C, R };
    },
    safe(o) { return o.avoidCtx === 'pond' ? { ctx: 'field', M: 60, C: 50, R: 5 } : { ctx: 'pond', M: 60, C: 50, R: 5 }; },
    build(p) {
      const c = MCX[p.ctx], { M: m, C, R } = p;
      if (!c || m < 20 || m > 120 || m % 5 || R < 3 || R > 15 || C > 120) return null;
      const Nr = rat(m * C, R);
      if (!isInt(Nr) || !markBaseChecks(c, p, Nr)) return null;
      const N = Nr.n;
      if (N === m + C || N === m * C || N === m + C - R || N === m || N === C || N === R) return null;
      const mis = buildMis(markMisItems(c, p), N, null);
      if (!mis) return null;
      return {
        type: 'number', ctx: c.id, prompt: markPrompt(c, p), unit: '匹',
        spec: { kind: 'rational', canonicalValue: { n: N, d: 1 } }, answerLatex: String(N), answerText: String(N), estimate: Nr, mis,
        hints: [
          P_(`${c.short}全体では、印のついた${c.ani}は${m}匹です。2回目につかまえた${C}匹の中では、印のついた${c.ani}は${R}匹です。この2つの割合が等しいと考えます。`),
          markTable(c, p) + P_(`${c.short}全体の${c.ani}を□匹として、${M(`${R}:${C}=${m}:\\square`)} の形の比例式をつくろう。`),
          P_(`2回目では ${C}匹のうち ${R}匹（${M(fracL(R, C))}）に印がついていました。${c.short}全体でも印のついた${c.ani}の割合は同じと考えて、全体を□匹とすると ${M(`${R}:${C}=${m}:\\square`)}、${M(`\\square=${m}\\times${C}\\div${R}=${N}`)}。`) + P_(`${c.short}にいる${c.ani}は、およそ<b>${N}匹</b>と考えられます。`)
        ],
        point: '「印のついた数 ÷ 全体の数」が、2回目につかまえた中と全体とで等しいと考えよう。'
      };
    }
  };
  const T_MARK_ROUND = {
    id: 'mark-round', tag: 'sample.markrecapture', diff: 3,
    gen(r, o) {
      const c = pick(r, MARK_CTX.filter(x => x.id !== o.avoidCtx)), m = int(r, 30, 150), C = int(r, 30, 150), R = int(r, 3, 15);
      if (3 * R > C) return null;
      const N = rat(m * C, R);
      const U = leR(N, 999) ? 10 : pick(r, [10, 100]);
      return { ctx: c.id, M: m, C, R, U };
    },
    safe(o) { return o.avoidCtx === 'field' ? { ctx: 'pond', M: 85, C: 64, R: 7, U: 10 } : { ctx: 'field', M: 85, C: 64, R: 7, U: 10 }; },
    build(p) {
      const c = MCX[p.ctx], { M: m, C, R, U } = p;
      if (!c || m < 30 || m > 150 || C < 30 || C > 150 || R < 3 || R > 15 || (U !== 10 && U !== 100)) return null;
      const N = rat(m * C, R);
      if (!markBaseChecks(c, p, N)) return null;
      if (U === 100 && leR(N, 999)) return null;
      if (!roundOK(N, U)) return null;
      const ans = rhu(N, U);
      if (ans === m || ans === C || ans === R) return null;
      const mis = buildMis(markMisItems(c, p).concat(roundMisItems(N, U, ans)), ans, U);
      if (!mis) return null;
      const d = roundDigit(N, U);
      return {
        type: 'number', ctx: c.id, prompt: markPrompt(c, p) + roundSentence(U), unit: '匹', U,
        spec: { kind: 'rational', canonicalValue: { n: ans, d: 1 }, roundUnit: U }, answerLatex: String(ans), answerText: String(ans), estimate: N, mis,
        hints: [
          P_(`${c.short}全体では、印のついた${c.ani}は${m}匹です。2回目につかまえた${C}匹の中では、印のついた${c.ani}は${R}匹です。この2つの割合が等しいと考えます。最後に${PLACE[U]}の位を四捨五入します。`),
          markTable(c, p) + P_(`${c.short}全体の${c.ani}を□匹として、${M(`${R}:${C}=${m}:\\square`)} の形の比例式をつくろう。`),
          P_(`2回目では ${C}匹のうち ${R}匹（${M(fracL(R, C))}）に印がついていました。${c.short}全体でも同じ割合と考えて、${M(`${R}:${C}=${m}:\\square`)}、${M(`\\square=${m}\\times${C}\\div${R}=${decLatex(N)}`)}。`) + P_(`${PLACE[U]}の位の数字は${d.digit}なので${d.up ? '切り上げ' : '切り捨て'}て、${c.short}にいる${c.ani}は、およそ<b>${ans}匹</b>と考えられます。`)
        ],
        point: `比例式で全体の数を求めたあと、${PLACE[U]}の位を四捨五入しよう。`
      };
    }
  };

  /* =====================================================================
   * Q7 sample.random 無作為抽出の手順カードの並べ替え
   * =================================================================== */
  const ORDER_CTX = [
    { id: 'school', org: 'ある中学校', pop: '全校生徒', unit: '人', obj: '生徒', what: '1か月に読んだ本の冊数', cond: '5冊以上読んだ生徒', N: [420, 780, 10], ns: [40, 50, 60, 80] },
    { id: 'town', org: 'ある町', pop: '全世帯', unit: '世帯', obj: '世帯', what: 'ペットを飼っているかどうか', cond: 'ペットを飼っている世帯', N: [2000, 6000, 100], ns: [100, 150, 200, 300] },
    { id: 'factory', org: 'ある工場', pop: 'その日に作った製品', unit: '個', obj: '製品', what: '不良品かどうか', cond: '不良品', N: [3000, 9000, 500], ns: [50, 80, 100] },
    { id: 'farm', org: 'ある農園', pop: 'その年にとれたみかん', unit: '個', obj: 'みかん', what: '糖度', cond: '糖度が基準以上のみかん', N: [5000, 20000, 1000], ns: [100, 200] }
  ];
  const OCX = Object.fromEntries(ORDER_CTX.map(c => [c.id, c]));
  function orderCards(c, N, n) {
    return {
      P1: { text: `${c.pop}（${N}${c.unit}）に、1から${N}までの番号をつける。`, short: '番号をつける', why: '番号がないと、乱数で選べない' },
      P2: { text: `コンピューターで乱数を発生させて、${n}個の番号を選ぶ。`, short: '乱数で選ぶ', why: '選ばないと、調べられない' },
      P3: { text: `選んだ番号の${c.obj}について、${c.what}を調べる。`, short: '調べる', why: '調べないと、割合は出ない' },
      P4: { text: `調べた${n}${c.unit}の中で、${c.cond}の割合を求める。`, short: '割合を求める', why: '割合がないと、推定できない' },
      P5: { text: `求めた割合を${N}にかけて、${c.pop}全体の中の${c.cond}の数を推定する。`, short: '全体の数を推定する', why: '最後に全体の数を推定する' },
      P45: { text: `調べた${n}${c.unit}の中での${c.cond}の割合を求め、${N}にかけて${c.pop}全体の中の数を推定する。`, short: '割合を求めて推定する', why: '最後に、割合から全体の数を推定する' }
    };
  }
  const T_ORDER = {
    id: 'random-order', tag: 'sample.random', diff: 2,
    gen(r) {
      const c = pick(r, ORDER_CTX), five = r() < 0.5, ids = five ? ['P1', 'P2', 'P3', 'P4', 'P5'] : ['P1', 'P2', 'P3', 'P45'];
      let order = null;
      for (let t = 0; t < 30 && !order; t++) { const s = shuffle(r, ids); if (s.join() !== ids.join() && s.join() !== ids.slice().reverse().join()) order = s; }
      if (!order) return null;
      return { ctx: c.id, N: stepPick(r, c.N[0], c.N[1], c.N[2]), n: pick(r, c.ns), cards: ids.length, order };
    },
    safe() { return { ctx: 'school', N: 600, n: 50, cards: 5, order: ['P3', 'P1', 'P5', 'P2', 'P4'] }; },
    build(p) {
      const c = OCX[p.ctx];
      if (!c || !c.ns.includes(p.n)) return null;
      const ids = p.cards === 5 ? ['P1', 'P2', 'P3', 'P4', 'P5'] : p.cards === 4 ? ['P1', 'P2', 'P3', 'P45'] : null;
      if (!ids || !Array.isArray(p.order) || p.order.length !== ids.length || p.order.slice().sort().join() !== ids.slice().sort().join()) return null;
      if (p.order.join() === ids.join() || p.order.join() === ids.slice().reverse().join()) return null;
      const all = orderCards(c, p.N, p.n);
      // 前でなければならない2枚の組（隣り合う工程）。最初に逆になっている組で一言を決める
      const pairs = [
        ['P1', 'P2', 'SAMPLE-BIAS', '番号をつけてからでないと、乱数で選べないよ。'],
        ['P2', 'P3', 'SAMPLE-BIAS', `調べる${c.obj}を無作為に選んでから調べよう。`],
        ['P3', ids.length === 5 ? 'P4' : 'P45', 'SAMPLE-COUNT', '割合は、調べた結果がそろってから求めるよ。']
      ];
      if (ids.length === 5) pairs.push(['P4', 'P5', 'SAMPLE-RATIO', '全体の数を推定するには、先に標本の中の割合が必要だよ。']);
      return {
        type: 'order', ctx: c.id,
        prompt: `${c.org}の${c.pop}${p.N}${c.unit}の中で、${c.cond}の数を標本調査で推定します。正しい手順になるように、カードを上から順に並べかえなさい。`,
        cards: p.order.map(id => ({ id, text: all[id].text, short: all[id].short })), orderPairs: pairs,
        spec: { kind: 'orderedTuple', canonicalValue: ids.slice() }, answerText: ids.map(id => all[id].short).join(' → '),
        hints: [
          P_('標本調査は「選ぶ → 調べる → 計算する」の順に進みます。それぞれのカードがどの段階か考えよう。'),
          P_(`乱数で選ぶためには、先に何が必要かな。最初のカードは「${all.P1.text}」です。`),
          '<ol class="order-solution">' + ids.map(id => `<li>${all[id].text}<br><small>（${all[id].why}）</small></li>`).join('') + '</ol>'
        ],
        point: `「番号をつける → 無作為に選ぶ → 調べる → 割合を求める → 推定する」の順に考えよう。`, codes: ['SAMPLE-BIAS', 'SAMPLE-COUNT', 'SAMPLE-RATIO']
      };
    }
  };

  /* =====================================================================
   * Q8・Q10C sample.markrecapture 白いものに色つきのものを混ぜて推定
   * =================================================================== */
  const MIX_CTX = [
    { id: 'go', item: '碁石', add: '黒い碁石', unit: '個', W: [200, 1500], Ms: [20, 100, 10] },
    { id: 'ball', item: '玉', add: '赤い玉', unit: '個', W: [200, 1500], Ms: [20, 100, 10] },
    { id: 'beads', item: 'ビーズ', add: '青いビーズ', unit: '個', W: [300, 2500], Ms: [20, 100, 10] },
    { id: 'rice', item: '米粒', add: '赤く色をつけた米粒', unit: '粒', W: [1000, 5000], Ms: [100, 300, 50] }
  ];
  const XCX = Object.fromEntries(MIX_CTX.map(c => [c.id, c]));
  function mixPrompt(c, p) {
    const u = c.unit;
    return `袋の中に白い${c.item}がたくさん入っています。その数を調べるために、${c.add}を${p.M}${u}袋に入れ、よくかき混ぜました。そこから無作為に${p.C}${u}を取り出したところ、${c.add}が${p.R}${u}ふくまれていました。<b>はじめに袋に入っていた白い${c.item}</b>はおよそ何${u}と考えられますか。ただし、${c.add}は白い${c.item}と大きさや形が同じで、袋の中はよくかき混ぜてから取り出すものとします。`;
  }
  function mixMisItems(c, p, T) {
    const { M: m, C, R } = p, u = c.unit;
    return [
      { v: T, code: 'SAMPLE-MARK', msg: `それは${c.add}を入れたあとの全体の数だよ。はじめの白い${c.item}は、そこから入れた${m}${u}をひこう。`, star: true },
      { v: rat(C - R), code: 'SAMPLE-COUNT', msg: `${C - R}は取り出した中の白い${c.item}の数だよ。袋全体で考えよう。`, rmsg: `それは取り出した中の白い${c.item}の数（${C - R}${u}）をもとにした数だよ。袋全体で考えよう。`, star: true },
      { v: rat(m * R, C), code: 'SAMPLE-MARK', msg: '比の対応が逆だよ。' },
      { v: rat(m * (C - R), C), code: 'SAMPLE-MARK', msg: `${c.add}${m}${u}に対応するのは、取り出した中の${c.add}${R}${u}だよ。` },
      { v: addR(T, rat(m)), code: 'SAMPLE-MARK', msg: `入れた${m}${u}はたすのではなく、ひくよ。` }
    ];
  }
  function mixTable(c, p) { return ratioTable(['', '取り出した中', '袋全体'], [[`${c.add}の数`, p.R, p.M], ['全体の数', p.C, '□']]); }
  function mixHints(c, p, T, W, last) {
    const { M: m, C, R } = p, u = c.unit;
    return [
      P_(`袋の中には、白い${c.item}と、あとから入れた${c.add}${m}${u}が入っています。取り出した${C}${u}の中の${c.add}の割合と、袋全体の中の割合は等しいと考えます。求めるのは<b>はじめにあった白い${c.item}</b>です。${last ? `最後に${PLACE[last]}の位を四捨五入します。` : ''}`),
      mixTable(c, p) + P_(`まず袋全体の数□を、${M(`${R}:${C}=${m}:\\square`)} から求めよう。そのあと、何をすればはじめの白い${c.item}になるかな。`),
      P_(`${M(`${R}:${C}=${m}:\\square`)} より、袋全体はおよそ ${M(`${m}\\times${C}\\div${R}=${decLatex(T)}`)}${u}。この中には入れた${c.add}${m}${u}がふくまれるので、はじめの白い${c.item}は ${M(`${decLatex(T)}-${m}=${decLatex(W)}`)}${u}。（取り出した中の白い${c.item}は ${C}−${R}＝${C - R}${u} なので、${M(`${R}:${C - R}=${m}:\\square`)} と立てても同じです。）`)
    ];
  }
  function mixBase(c, p) {
    const { M: m, C, R } = p;
    if (!c || R < 3 || R > 15 || C > 150 || m < c.Ms[0] || m > c.Ms[1] || (m - c.Ms[0]) % c.Ms[2]) return null;
    if (!(R >= 1 && R <= Math.min(m, C))) return null;
    if (5 * R > C || C > 20 * R) return null;                        // C/R が 5〜20
    const T = rat(m * C, R);
    if (!geR(T, Math.max(m, C))) return null;
    const W = subR(T, rat(m));
    if (!geR(W, c.W[0]) || !leR(W, c.W[1])) return null;
    if (eqR(W, rat(C - R))) return null;
    return { T, W };
  }
  const T_MIX = {
    id: 'mix', tag: 'sample.markrecapture', diff: 2,
    gen(r) {
      const c = pick(r, MIX_CTX), R = int(r, 3, 15), q = int(r, 5, 20), C = q * R;
      if (C > 150) return null;
      return { ctx: c.id, M: stepPick(r, c.Ms[0], c.Ms[1], c.Ms[2]), C, R };
    },
    safe() { return { ctx: 'go', M: 50, C: 60, R: 6 }; },
    build(p) {
      const c = XCX[p.ctx], b = mixBase(c, p);
      if (!b || !isInt(b.T)) return null;
      const W = b.W.n, { M: m, C, R } = p;
      if (W === m || W === C || W === R) return null;
      const mis = buildMis(mixMisItems(c, p, b.T), W, null);
      if (!mis) return null;
      const h = mixHints(c, p, b.T, b.W, null);
      h[2] += P_(`はじめの白い${c.item}は、およそ<b>${W}${c.unit}</b>と考えられます。`);
      return {
        type: 'number', ctx: c.id, prompt: mixPrompt(c, p), unit: c.unit,
        spec: { kind: 'rational', canonicalValue: { n: W, d: 1 } }, answerLatex: String(W), answerText: String(W), estimate: b.W, mis, hints: h,
        point: '袋全体の数を求めたら、あとから入れた数をひこう。'
      };
    }
  };

  /* =====================================================================
   * Q10 sample.transfer 条件を整理し、丸めも使う推定（型 A・B・C）
   * =================================================================== */
  const MID_SENTENCE = U => `途中の数は四捨五入しないで計算し、最後に${PLACE[U]}の位を四捨五入して答えなさい。`;
  const SPECIES_CTX = [
    { id: 'pond', place: 'ある池', short: '池', group: '魚', sp1: 'フナ', sp2: 'コイ' },
    { id: 'swamp', place: 'ある沼', short: '沼', group: '魚', sp1: 'メダカ', sp2: 'フナ' },
    { id: 'field', place: 'ある草原', short: '草原', group: 'バッタ', sp1: 'トノサマバッタ', sp2: 'ショウリョウバッタ' }
  ];
  const SPX = Object.fromEntries(SPECIES_CTX.map(c => [c.id, c]));
  const DISTRICT_CONDS = ['ペットを飼っている', '家庭菜園をしている', '自転車を持っている'];
  function genTransferA(r) {
    const c = pick(r, SPECIES_CTX), m = int(r, 40, 120), C = int(r, 40, 120), R = int(r, 3, 12);
    if (3 * R > C) return null;
    const F = int(r, cdiv(3 * C, 10), fdiv(7 * C, 10)), N = rat(m * C, R);
    return { variant: 'A', ctx: c.id, M: m, C, R, F, U: leR(N, 999) ? 10 : pick(r, [10, 100]) };
  }
  function buildTransferA(p) {
    const c = SPX[p.ctx], { M: m, C, R, F, U } = p;
    if (!c || m < 40 || m > 120 || C < 40 || C > 120 || R < 3 || R > 12 || 3 * R > C || (U !== 10 && U !== 100)) return null;
    if (F * 10 < 3 * C || F * 10 > 7 * C) return null;
    if (!(R >= 1 && R <= Math.min(m, C))) return null;
    const N = rat(m * C, R), G = rat(m * F, R);
    if (!geR(N, Math.max(m, C))) return null;
    if (U === 100 && leR(N, 999)) return null;
    if (!roundOK(G, U)) return null;
    const ans = rhu(G, U);
    if (roundHalfUp(round0(N) * F, C, U) !== ans) return null;           // 全体を先に整数にしても同じ答え
    if (rhu(N, U) === ans) return null;                                  // 全体の数と答えが同じにならない
    if (ans === m || ans === C || ans === R || ans === F) return null;
    const mis = buildMis([
      { v: N, code: 'SAMPLE-RATIO', msg: `${c.short}全体の${c.group}の数が求められたら、そのうち${c.sp1}がしめる割合をかけよう。`, star: true },
      { v: rat(m * (C - F), R), code: 'SAMPLE-COUNT', msg: `それは${c.sp2}の数だよ。`, star: true },
      { v: rat(F), code: 'SAMPLE-COUNT', msg: `${F}はつかまえた中の${c.sp1}の数だよ。${c.short}全体で考えよう。`, rmsg: `それはつかまえた中の${c.sp1}の数（${F}匹）をもとにした数だよ。${c.short}全体で考えよう。` },
      { v: rat(m * F, C), code: 'SAMPLE-MARK', msg: '印のついた数どうし、全体の数どうしを対応させよう。' }
    ].concat(roundMisItems(G, U, ans)), ans, U);
    if (!mis) return null;
    const d = roundDigit(G, U);
    return {
      type: 'number', ctx: c.id, unit: '匹', U,
      prompt: `${c.place}にいる${c.sp1}と${c.sp2}の数を調べるために、${c.group}を${m}匹つかまえて印をつけ、すべて${c.short}にもどしました。数日後、印のついた${c.group}が全体によく混ざったころに、${c.group}を${C}匹つかまえたところ、印のついた${c.group}は${R}匹で、つかまえた${C}匹のうち${c.sp1}は${F}匹、残りはすべて${c.sp2}でした。${c.short}にいる${c.sp1}はおよそ何匹と考えられますか。ただし、この間に${c.short}の${c.group}の数は変わらず、印のついた${c.group}も印のついていない${c.group}も、${c.sp1}も${c.sp2}も同じようにつかまるものとします。${MID_SENTENCE(U)}`,
      spec: { kind: 'rational', canonicalValue: { n: ans, d: 1 }, roundUnit: U }, answerLatex: String(ans), answerText: String(ans), estimate: G, mis,
      hints: [
        P_(`まず${c.short}全体の${c.group}の数を求め、次にその中の${c.sp1}の数を求める、2段階で考えよう。`),
        P_(`1段階目は ${M(`${R}:${C}=${m}:\\square`)}。2段階目は、2回目につかまえた${C}匹の中の${c.sp1}の割合 ${M(fracL(F, C))} を使おう。`),
        P_(`${c.short}全体は ${M(`${m}\\times${C}\\div${R}=${decLatex(N)}`)} 匹。${c.sp1}の割合は ${M(fracL(F, C))} なので、${M(`${decLatex(N)}\\times${fracL(F, C)}`)}（＝${M(`${m}\\times${F}\\div${R}`)}）${M(`=${decLatex(G)}`)}。`) + P_(`${PLACE[U]}の位の数字は${d.digit}なので${d.up ? '切り上げ' : '切り捨て'}て、${c.short}にいる${c.sp1}は、およそ<b>${ans}匹</b>と考えられます。`)
      ],
      point: '全体の数を求めてから、その中の割合をかける2段階で考えよう。'
    };
  }
  function genTransferB(r) {
    const N1 = stepPick(r, 1000, 5000, 10), N2 = stepPick(r, 1000, 5000, 10), n1 = stepPick(r, 50, 200, 10), n2 = stepPick(r, 50, 200, 10);
    if (n1 === n2) return null;
    const x1 = int(r, cdiv(n1, 10), fdiv(6 * n1, 10)), x2 = int(r, cdiv(n2, 10), fdiv(6 * n2, 10));
    const E = addR(rat(N1 * x1, n1), rat(N2 * x2, n2));
    return { variant: 'B', cond: int(r, 0, DISTRICT_CONDS.length - 1), N1, N2, n1, n2, x1, x2, U: leR(E, 999) ? 10 : pick(r, [10, 100]) };
  }
  function buildTransferB(p) {
    const { N1, N2, n1, n2, x1, x2, U } = p, cond = DISTRICT_CONDS[p.cond];
    if (cond === undefined || (U !== 10 && U !== 100)) return null;
    if ([N1, N2].some(v => v < 1000 || v > 5000 || v % 10) || [n1, n2].some(v => v < 50 || v > 200 || v % 10) || n1 === n2) return null;
    if (n1 * N2 === n2 * N1) return null;                                     // 抽出の割合が地区で違う
    if (x1 * 10 < n1 || x1 * 10 > 6 * n1 || x2 * 10 < n2 || x2 * 10 > 6 * n2) return null;   // 割合 0.1〜0.6
    if (Math.abs(x1 * n2 - x2 * n1) * 20 < n1 * n2) return null;             // 割合の差 0.05 以上
    const e1 = rat(N1 * x1, n1), e2 = rat(N2 * x2, n2), E = addR(e1, e2);
    if (U === 100 && leR(E, 999)) return null;
    if (!roundOK(E, U)) return null;
    const ans = rhu(E, U);
    if (roundHalfUp(round0(e1) + round0(e2), 1, U) !== ans) return null;    // 地区ごとに整数にしても同じ
    if (roundHalfUp(rhu(e1, U) + rhu(e2, U), 1, U) !== ans) return null;     // 地区ごとに先に位で丸めても同じ
    const P = rat((N1 + N2) * (x1 + x2), n1 + n2);
    if (rhu(P, U) === ans) return null;                                       // まとめた割合では正答にならない
    if ([N1, N2, n1, n2, x1, x2].includes(ans)) return null;
    const mis = buildMis([
      { v: P, code: 'SAMPLE-RATIO', msg: '標本の大きさが地区でちがうので、2つの標本をまとめずに、地区ごとに推定してから合計しよう。', star: true },
      { v: e1, code: 'SAMPLE-COUNT', msg: 'もう一方の地区の分も合計しよう。', star: true },
      { v: e2, code: 'SAMPLE-COUNT', msg: 'もう一方の地区の分も合計しよう。', star: true },
      { v: rat(x1 + x2), code: 'SAMPLE-COUNT', msg: `${x1 + x2}は標本の中の数の合計だよ。地区ごとに、全体の世帯数で推定しよう。`, rmsg: `それは標本の中の数の合計（${x1 + x2}世帯）をもとにした数だよ。地区ごとに、全体の世帯数で推定しよう。` }
    ].concat(roundMisItems(E, U, ans)), ans, U);
    if (!mis) return null;
    const d = roundDigit(E, U), cw = `${cond}世帯`;
    return {
      type: 'number', ctx: 'district' + p.cond, unit: '世帯', U,
      prompt: `ある町には東地区と西地区があり、世帯数は東地区が${N1}世帯、西地区が${N2}世帯です。東地区から無作為に${n1}世帯、西地区から無作為に${n2}世帯を選んで調べたところ、${cw}は東地区で${x1}世帯、西地区で${x2}世帯でした。地区ごとに推定してから合計すると、町全体で${cw}はおよそ何世帯と考えられますか。${MID_SENTENCE(U)}`,
      display: { kind: 'districtTable', head: ['地区', '世帯数', '調べた世帯数', `${cw}の数`], rows: [['東地区', N1, n1, x1], ['西地区', N2, n2, x2]] },
      spec: { kind: 'rational', canonicalValue: { n: ans, d: 1 }, roundUnit: U }, answerLatex: String(ans), answerText: String(ans), estimate: E, mis,
      hints: [
        P_(`東地区と西地区で、標本の割合も世帯数もちがいます。地区ごとに推定してから合計します。最後に${PLACE[U]}の位を四捨五入します。`),
        P_(`東地区は ${M(`${n1}:${x1}=${N1}:\\square`)}、西地区は ${M(`${n2}:${x2}=${N2}:\\triangle`)} の比例式をつくろう。`),
        P_(`東地区：${M(`${N1}\\times${fracL(x1, n1)}=${decLatex(e1)}`)}、西地区：${M(`${N2}\\times${fracL(x2, n2)}=${decLatex(e2)}`)}。合計は ${M(`${decLatex(E)}`)}。`) + P_(`${PLACE[U]}の位の数字は${d.digit}なので${d.up ? '切り上げ' : '切り捨て'}て、町全体で${cw}は、およそ<b>${ans}世帯</b>と考えられます。`)
      ],
      point: '標本の大きさや割合が地区でちがうときは、地区ごとに推定してから合計しよう。'
    };
  }
  function genTransferC(r) {
    const c = pick(r, MIX_CTX);
    let U = 10, m;
    if (c.id === 'rice') { U = pick(r, [10, 100]); m = pick(r, [100, 200, 300]); } else m = stepPick(r, 20, 100, 10);
    const R = int(r, 3, 15), C = int(r, 5 * R, Math.min(150, 20 * R));
    if ((m * C) % R === 0) return null;
    return { variant: 'C', ctx: c.id, M: m, C, R, U };
  }
  function buildTransferC(p) {
    const c = XCX[p.ctx], { M: m, C, R, U } = p;
    if (!c || (U !== 10 && U !== 100) || m % U) return null;                 // M を U の倍数にする（丸めの順で答えが変わらない）
    if ((m * C) % R === 0) return null;
    const b = mixBase(c, p);
    if (!b) return null;
    if (!roundOK(b.W, U)) return null;
    const ans = rhu(b.W, U);
    if (rhu(b.T, U) - m !== ans) return null;                                // 全体を先に丸めてからひいても同じ
    if (ans === m || ans === C || ans === R) return null;
    const mis = buildMis(mixMisItems(c, p, b.T).concat(roundMisItems(b.W, U, ans)), ans, U);
    if (!mis) return null;
    const h = mixHints(c, p, b.T, b.W, U), d = roundDigit(b.W, U);
    h[2] += P_(`${PLACE[U]}の位の数字は${d.digit}なので${d.up ? '切り上げ' : '切り捨て'}て、はじめの白い${c.item}は、およそ<b>${ans}${c.unit}</b>と考えられます。`);
    return {
      type: 'number', ctx: c.id, prompt: mixPrompt(c, p) + MID_SENTENCE(U), unit: c.unit, U,
      spec: { kind: 'rational', canonicalValue: { n: ans, d: 1 }, roundUnit: U }, answerLatex: String(ans), answerText: String(ans), estimate: b.W, mis, hints: h,
      point: `袋全体の数を求めたら、あとから入れた数をひき、最後に${PLACE[U]}の位を四捨五入しよう。`
    };
  }
  const T_TRANSFER = {
    id: 'transfer', tag: 'sample.transfer', diff: 3, variants: ['A', 'B', 'C'],
    gen(r, o) {
      const v = o.variant || pick(r, T_TRANSFER.variants);
      return v === 'A' ? genTransferA(r) : v === 'B' ? genTransferB(r) : genTransferC(r);
    },
    safe(o) {
      const v = o.variant || 'A';
      if (v === 'B') return { variant: 'B', cond: 0, N1: 2000, N2: 3600, n1: 80, n2: 120, x1: 11, x2: 51, U: 10 };
      if (v === 'C') return { variant: 'C', ctx: 'go', M: 50, C: 67, R: 6, U: 10 };
      return { variant: 'A', ctx: 'pond', M: 80, C: 70, R: 9, F: 31, U: 10 };
    },
    build(p) { return p.variant === 'A' ? buildTransferA(p) : p.variant === 'B' ? buildTransferB(p) : p.variant === 'C' ? buildTransferC(p) : null; }
  };

  /* =====================================================================
   * セット（10問の並びは SPEC §4 で固定）
   * =================================================================== */
  const TEMPLATES = [T_TERMS, T_RANDOM_SET, T_PROP_EXACT, T_PROP_ROUND, T_AGG, T_MARK_EXACT, T_ORDER, T_MIX, T_MARK_ROUND, T_TRANSFER];
  const BY_ID = Object.fromEntries(TEMPLATES.map(t => [t.id, t]));
  const PLAN = TEMPLATES.map(t => t.id);
  // 同じセットの中で文脈をそろえない組（Q3 と Q4、Q6 と Q9）
  const AVOID_FROM = { 'prop-round': 'prop-exact', 'mark-round': 'mark-exact' };
  const EVIDENCE = { 'sample.terms': [], 'sample.random': [], 'sample.proportion': [], 'sample.aggregate': [], 'sample.markrecapture': [], 'sample.transfer': [] };

  function makeQ(tpl, p, o) {
    const mis = o.mis || [];
    return {
      templateId: tpl.id, courseId: COURSE_ID, specId: SPEC_ID, subskillTag: tpl.tag, difficulty: tpl.diff,
      variant: p.variant || null, ctxId: o.ctx || null,
      generatedParams: p, fingerprint: tpl.id + ':' + canonical(p),
      answerType: o.type, prompt: o.prompt, display: o.display || null,
      choices: o.choices || null, choiceFeedback: o.choiceFeedback || null, objWord: o.objWord || '',
      cards: o.cards || null, orderPairs: o.orderPairs || null,
      answerSpec: o.spec, answerText: o.answerText, answerLatex: o.answerLatex || null,
      unit: o.unit || '', roundUnit: o.U || null, estimate: o.estimate || null,
      misconceptions: mis, diagnosticMatchers: mis,
      misconceptionCodes: Array.from(new Set(mis.map(m => m.code).concat(o.codes || []))),
      hints: o.hints, solution: o.hints[2], workedSolution: o.hints[2], generalPoint: o.point,
      eligibleForD2Mix: EVIDENCE[tpl.tag].length > 0, evidenceYears: EVIDENCE[tpl.tag],
      generatorConstraints: [], provenance: { rngVersion: RNG_VERSION, origin: 'original', note: '文脈・数値はすべて架空の独自生成' }
    };
  }
  function templateSeed(seed, mode, slot) { return fnv(`${seed >>> 0}|${mode}|${slot}|${COURSE_ID}|${RNG_VERSION}`); }
  // 1問を作る。opts: { variant（Q1・Q10 の型をそろえる）, avoidCtx（同じセットで使った文脈） }
  function makeQuestion(templateId, tSeed, excluded, opts) {
    const tpl = BY_ID[templateId];
    if (!tpl) throw new Error('知らないテンプレート: ' + templateId);
    const o = Object.assign({}, opts || {});
    // 型（Q1・Q10）は、作りやすさで偏らないよう、数を引く前に等確率で1回だけ決める
    if (tpl.variants && !o.variant) o.variant = pick(mulberry32(fnv(`${tSeed >>> 0}|${templateId}|variant`)), tpl.variants);
    for (let retry = 0; retry < MAX_RETRY; retry++) {
      const qSeed = fnv(`${tSeed >>> 0}|${templateId}|${retry}`), r = mulberry32(qSeed);
      for (let t = 0; t < GEN_TRIES; t++) {
        const params = tpl.gen(r, o);
        if (!params) continue;
        const built = tpl.build(params);
        if (!built) continue;
        if (o.avoidCtx && built.ctx === o.avoidCtx) continue;
        const q = makeQ(tpl, params, built);
        if (excluded && excluded.has(q.fingerprint)) break;   // 次の retry へ
        q.seed = qSeed; q.retry = retry;
        return q;
      }
    }
    // 予備：検査で必ず成り立つことを確かめた固定の値
    const sp = tpl.safe(o), q = makeQ(tpl, sp, tpl.build(sp));
    q.seed = 0; q.retry = MAX_RETRY;
    return q;
  }
  // slots を省くと通常の10問。復習では、まちがえた問題の { templateId, variant } の並びと、出題済みの fingerprint を渡す
  function makeSession(seed, slots, excludedFingerprints, mode) {
    const m = mode || (slots ? 'review' : 'normal');
    const list = slots || PLAN.map(id => ({ templateId: id }));
    const excluded = new Set(excludedFingerprints || []);
    const out = [];
    list.forEach((s, i) => {
      const slot = typeof s === 'string' ? { templateId: s } : s;
      const opts = { variant: slot.variant || null };
      const from = AVOID_FROM[slot.templateId];
      if (from) { const prev = out.find(x => x.templateId === from); if (prev) opts.avoidCtx = prev.ctxId; }
      const q = makeQuestion(slot.templateId, templateSeed(seed, m, i), excluded, opts);
      excluded.add(q.fingerprint);
      q.slot = i; q.replayId = fnv(q.fingerprint).toString(36);
      out.push(q);
    });
    return out;
  }

  const api = {
    COURSE_ID, SPEC_ID, RNG_VERSION, SCHEMA_VERSION, COVERAGE_REQUIRED_GROUPS, TEMPLATES, PLAN, KANA, TERM_CHOICES,
    makeQuestion, makeSession, templateSeed, roundHalfUp, fnv
  };
  if (typeof window !== 'undefined') window.SamplingQuestions = api;
})();

// ===== 採点（DOM に触らない。検査スクリプトからも呼ぶ） =====
// gradeAnswer(question, input) → { status, kind, reason, message, code, diagnosis, studentLatex, studentText }
//   status: correct / notReduced / negDenominator / wrong / unreadable / empty（empty・unreadable は採点しない）
//   input: 選択式は選んだ id、すべて選ぶ型は記号の配列、並べ替えは { order: [工程ID…], moved: true/false }、数は欄の LaTeX
var SAMPLE_UNIT_RE = /[぀-ヿ㐀-鿿]|\\text|\\mathrm|[a-wyzA-Z]/;
function sampleConsumes(r) { return !!r && r.status !== 'empty' && r.status !== 'unreadable'; }
// 生徒の答えを安全に描き直した LaTeX（数・分数だけ。生の入力は MathJax へ渡さない）。読めないときは null
function sampleStudentLatex(raw) {
  var s = String(raw || '').normalize('NFKC').replace(/[−－ー]/g, '-').replace(/\{,\}/g, ',').replace(/\\[,:;! ]|~/g, '').replace(/\s+/g, '').replace(/\\[dt]frac/g, '\\frac');
  if (/^-?\d{1,3}(,\d{3})+(\.\d+)?$/.test(s)) s = s.replace(/,/g, '');
  if (/^-?\d+(?:\.\d+)?$/.test(s)) return s;
  var dv = s.match(/^(-?\d+(?:\.\d+)?)(?:\\div|÷)(\d+(?:\.\d+)?)$/); if (dv) return dv[1] + '\\div ' + dv[2];
  var f = s.match(/^(-?)\\frac\{?(-?\d+)\}?\{?(-?\d+)\}?$/);
  if (f) return f[1] + '\\frac{' + f[2] + '}{' + f[3] + '}';
  return null;
}
// 小数・整数として読めたときの値（BigInt の分子・分母）。丸め前の値に近いかを見る一言のためだけに使う（採点には使わない）
function sampleDecimalValue(raw) {
  var s = String(raw || '').normalize('NFKC').replace(/\{,\}/g, ',').replace(/\\[,:;! ]/g, '').replace(/\s+/g, '');
  if (/^\d{1,3}(,\d{3})+(\.\d+)?$/.test(s)) s = s.replace(/,/g, '');
  var m = s.match(/^(\d{1,9})(?:\.(\d{1,6}))?$/);
  if (!m) return null;
  var dec = m[2] || '';
  return { n: BigInt(m[1] + dec), d: 10n ** BigInt(dec.length) };
}
function gradeNumberSample(q, rawIn) {
  var raw = String(rawIn == null ? '' : rawIn);
  var res = function (status, kind, message, extra) {
    var o = { status: status, kind: kind, reason: '', message: message || '', code: '', diagnosis: '', studentLatex: null, studentText: '' };
    if (extra) for (var k in extra) o[k] = extra[k];
    return o;
  };
  if (GraderCore.isBlank(raw)) return res('empty', 'incomplete', '答えを入力してから決定しよう。');
  raw = raw.replace(/\{,\}/g, ',');
  var probe = raw.normalize('NFKC');
  if (/[xX]|=/.test(probe.replace(/\\(?:times|text|mathrm)/g, ''))) return res('unreadable', 'incomplete', '文字や = は入れずに、数だけを入力しよう。');
  if (/%/.test(probe)) return res('unreadable', 'incomplete', '％は付けずに、数だけを入力しよう。');
  // \sqrt・\pi などの命令（単位の \text・\mathrm は除く）は、単位の一言より先に見分ける。採点しない扱いは今までと同じ
  if (/\\(?!(?:frac|dfrac|tfrac|placeholder|left|right|cdot|times|div|text|mathrm|textrm|operatorname)(?![A-Za-z]))[A-Za-z]+/.test(probe)) return res('unreadable', 'incomplete', '√ や記号は使わずに、数だけを入力しよう。');
  if (SAMPLE_UNIT_RE.test(probe.replace(/\\(?:frac|dfrac|tfrac|placeholder|left|right|cdot|times|div)/g, ''))) return res('unreadable', 'incomplete', '単位や文字は入れずに、数だけを入力しよう。単位は欄の右に書いてあるよ。');
  var r = GraderCore.gradeNumber(raw, q.answerLatex);
  var st = r.status, msg = GraderCore.message(r) || '';
  if (st === 'empty') return res('empty', 'incomplete', '答えを入力してから決定しよう。');
  if (st === 'unreadable') {
    if (/spaced/i.test(r.reason || '')) msg = '数字と数字のあいだに空白が入っているよ。空白を消して書き直そう。';
    else if (!msg) msg = '答えを読み取れませんでした。数だけを入力しよう。';
    return res('unreadable', 'incomplete', msg, { reason: r.reason || '' });
  }
  var studentLatex = sampleStudentLatex(raw);
  // 「1240÷1」や「\frac{2480}{2}」「1200+40」は計算の途中。値が合っていても「あと一歩」の×
  if ((st === 'correct' || st === 'notReduced') && /\\div(?![A-Za-z])|÷/.test(probe)) return res('notReduced', 'unfinished', '計算を最後までして、1つの数で答えよう。', { studentLatex: studentLatex, code: 'UNFINISHED' });
  if (st === 'correct') return res('correct', 'correct', '', { studentLatex: studentLatex });
  if (st === 'notReduced') return res('notReduced', 'unfinished', '計算を最後までして、1つの数で答えよう。', { studentLatex: studentLatex, code: 'NOT_REDUCED' });
  if (st === 'negDenominator') return res('negDenominator', 'negDenominator', '', { studentLatex: studentLatex, code: 'NEG_DENOMINATOR' });
  if (r.reason === 'expression') return res('notReduced', 'unfinished', '計算を最後までして、1つの数で答えよう。', { studentLatex: studentLatex, code: 'UNFINISHED' });
  if (r.reason === 'mixedNumber') return res('wrong', 'wrong', '帯分数は使わずに書こう。', { studentLatex: studentLatex, code: 'WRONG_VALUE' });
  var out = res('wrong', 'wrong', '', { studentLatex: studentLatex, code: 'WRONG_VALUE' });
  // よくある誤答（値が完全に一致したものだけ。許容誤差は使わない）
  var ms = q.misconceptions || [];
  for (var i = 0; i < ms.length; i++) {
    var hit = false;
    try { hit = GraderCore.gradeNumber(raw, ms[i].latex).status === 'correct'; } catch (e) { hit = false; }
    if (hit) { out.code = ms[i].code; out.diagnosis = ms[i].message; return out; }
  }
  // 丸めの問題で、丸め前の値を小数で書いた（1未満の差）とき。採点は×のまま、一言だけ丸めの注意にする
  if (q.roundUnit && q.estimate) {
    var v = sampleDecimalValue(raw);
    if (v) {
      var En = BigInt(q.estimate.n), Ed = BigInt(q.estimate.d);
      var diff = v.n * Ed - En * v.d; if (diff < 0n) diff = -diff;
      if (diff < Ed * v.d) { out.code = 'SAMPLE-ROUND'; out.diagnosis = (q.roundUnit === 10 ? '一' : '十') + 'の位を四捨五入しよう。答えは' + q.roundUnit + 'の倍数になるよ。'; }
    }
  }
  return out;
}
function gradeAnswer(q, input) {
  if (!q || !q.answerType) throw new Error('gradeAnswer: 問題がありません');
  var base = function (status, kind, message, extra) {
    var o = { status: status, kind: kind, reason: '', message: message || '', code: '', diagnosis: '', studentLatex: null, studentText: '' };
    if (extra) for (var k in extra) o[k] = extra[k];
    return o;
  };
  if (q.answerType === 'number') return gradeNumberSample(q, input);
  if (q.answerType === 'choice') {
    var id = input == null ? '' : String(input);
    if (!id) return base('empty', 'incomplete', '答えを1つ選んでから決定しよう。');
    var ch = (q.choices || []).filter(function (c) { return c.id === id; })[0];
    if (!ch) return base('unreadable', 'incomplete', '答えを1つ選んでから決定しよう。');
    if (id === q.answerSpec.canonicalValue) return base('correct', 'correct', '', { studentText: ch.label });
    return base('wrong', 'wrong', '', { studentText: ch.label, code: 'SAMPLE-TERMS', diagnosis: (q.choiceFeedback || {})[id] || '' });
  }
  if (q.answerType === 'multi') {
    var keys = Array.isArray(input) ? input.map(String) : [];
    var valid = (q.choices || []).map(function (c) { return c.key; });
    keys = valid.filter(function (k) { return keys.indexOf(k) >= 0; });   // 記号の順にそろえ、重複・知らない記号を除く
    if (!keys.length) return base('empty', 'incomplete', 'あてはまるものを選んでから決定しよう。');
    var want = q.answerSpec.canonicalValue, text = keys.join('、');
    var same = keys.length === want.length && want.every(function (k) { return keys.indexOf(k) >= 0; });
    if (same) return base('correct', 'correct', '', { studentText: text });
    var byKey = {}; q.choices.forEach(function (c) { byKey[c.key] = c; });
    var badPick = keys.filter(function (k) { return !byKey[k].ok; })[0];
    var missed = want.filter(function (k) { return keys.indexOf(k) < 0; })[0];
    var diag = badPick ? badPick + 'は、' + byKey[badPick].reason + 'ので、かたよりが出るよ。'
      : missed + 'も、どの' + (q.objWord || 'もの') + 'も同じ確からしさで選ばれる方法だよ。くじや乱数さいも無作為に選ぶ方法だよ。';
    return base('wrong', 'wrong', '', { studentText: text, code: 'SAMPLE-BIAS', diagnosis: diag });
  }
  if (q.answerType === 'order') {
    var order = input && Array.isArray(input.order) ? input.order.map(String) : (Array.isArray(input) ? input.map(String) : []);
    var moved = Array.isArray(input) ? true : !!(input && input.moved);
    var ids = q.answerSpec.canonicalValue;
    if (!moved) return base('empty', 'incomplete', 'カードを並べかえてから決定しよう。');
    if (order.length !== ids.length || order.slice().sort().join() !== ids.slice().sort().join()) return base('unreadable', 'incomplete', 'カードを並べかえてから決定しよう。');
    var shortOf = {}; (q.cards || []).forEach(function (c) { shortOf[c.id] = c.short; });
    var stext = order.map(function (x) { return shortOf[x]; }).join(' → ');
    if (order.join() === ids.join()) return base('correct', 'correct', '', { studentText: stext });
    var pairs = q.orderPairs || [], code = '', diag2 = '';
    for (var j = 0; j < pairs.length; j++) {
      if (order.indexOf(pairs[j][1]) < order.indexOf(pairs[j][0])) { code = pairs[j][2]; diag2 = pairs[j][3]; break; }
    }
    return base('wrong', 'wrong', '', { studentText: stext, code: code || 'SAMPLE-BIAS', diagnosis: diag2 });
  }
  throw new Error('gradeAnswer: 知らない答えの形 ' + q.answerType);
}
if (typeof module !== 'undefined' && module.exports) module.exports = { gradeAnswer: gradeAnswer, sampleConsumes: sampleConsumes };
