(() => {
  'use strict';
  const Q = window.SamplingQuestions;
  const KEYS = { course: `nyushi-daimon2:v2:course:${Q.COURSE_ID}`, history: `nyushi-daimon2:v2:history:${Q.COURSE_ID}` };
  const TOTAL = 10;
  const CLEAR_SCORE = 9;          // 10問中9問以上でクリア
  const NEXT_GUARD_MS = 500;      // 採点直後の Enter・↵ で「次へ」を読み飛ばさない
  const HISTORY_MAX = 20;
  const app = document.querySelector('#app');
  const handwriting = window.SquareRootsHandwriting; // 兄弟アプリと同じ手書き部品
  const memory = new Map();
  let state = { screen: 'HOME' };

  const CLEAR_MESSAGES = ['クリア！ 標本の割合から全体を見通す力がついてきたね。', 'クリア！ 何と何の割合が等しいかを見ぬけたね。', 'クリア！ この調子で入試本番も落ち着いていこう。'];

  /* ---------- 保存（すべて try-catch。使えない端末ではメモリに置く） ---------- */
  const store = {
    get(k) { try { return localStorage.getItem(k); } catch { return memory.has(k) ? memory.get(k) : null; } },
    set(k, v) { try { localStorage.setItem(k, v); } catch { memory.set(k, v); } },
    del(k) { try { localStorage.removeItem(k); } catch { /* 使えない環境 */ } memory.delete(k); }
  };
  function readJSON(key, fallback) {
    try {
      const v = JSON.parse(store.get(key));
      return v && v.schemaVersion === Q.SCHEMA_VERSION ? v : fallback;
    } catch { return fallback; }
  }
  const courseData = () => readJSON(KEYS.course, { schemaVersion: Q.SCHEMA_VERSION, rngVersion: Q.RNG_VERSION, highest: 0, failed: [] });
  const historyItems = () => { const h = readJSON(KEYS.history, null); return h && Array.isArray(h.items) ? h.items : []; };
  function saveCourse(patch) { store.set(KEYS.course, JSON.stringify({ ...courseData(), ...patch, schemaVersion: Q.SCHEMA_VERSION, rngVersion: Q.RNG_VERSION })); }
  function addHistory(score, status) {
    const items = [{ when: new Date().toLocaleString('ja-JP'), score, total: TOTAL, status }, ...historyItems()].slice(0, HISTORY_MAX);
    store.set(KEYS.history, JSON.stringify({ schemaVersion: Q.SCHEMA_VERSION, items }));
  }

  /* ---------- 表示の小物 ---------- */
  function esc(s) { return String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c])); }
  let mathJaxWarned = false;
  function typeset(root) {
    const mj = window.MathJax;
    if (mj && mj.typesetPromise) return mj.typesetPromise([root || app]).catch(() => {});
    return Promise.resolve();
  }
  // MathJax が読めないとき（CDN の失敗・遅れ）は、生の LaTeX を見せずにお知らせを出す
  function watchMathJax() {
    setTimeout(() => {
      if (window.MathJax && window.MathJax.typesetPromise) { typeset(); return; }
      if (mathJaxWarned) return;
      mathJaxWarned = true;
      document.documentElement.classList.add('no-mathjax');
      const bar = document.createElement('div');
      bar.className = 'mj-warning'; bar.setAttribute('role', 'alert');
      bar.innerHTML = '数式を表示する部品を読みこめませんでした。インターネットにつながっているか確かめて、<button type="button" class="ghost" id="mj-reload">ページを読みこみ直す</button>';
      document.body.append(bar);
      bar.querySelector('#mj-reload').onclick = () => location.reload();
    }, 10000);
  }
  // 正しい答え（数は「およそ ○○ 匹」の形。選択・並べ替えは文字）
  function answerHtml(q) {
    if (q.answerType === 'number') return `${esc(q.answerText)}${esc(q.unit)}`;
    return esc(q.answerText);
  }
  // 生徒の答え。生の入力は MathJax に渡さず、描き直した studentLatex だけを数式にする
  function studentHtml(a) {
    if (a.input === 'GIVE_UP') return '（ヒント3を使用）';
    if (a.q.answerType !== 'number') return esc(a.studentText || '');
    if (a.studentLatex) return `\\(${esc(a.studentLatex)}\\)${esc(a.q.unit)}`;
    return `<span class="tex2jax_ignore mathjax_ignore">${esc(a.input)}</span>`;
  }
  function confetti(big) {
    if (window.matchMedia?.('(prefers-reduced-motion: reduce)').matches) return;
    const layer = document.createElement('div');
    layer.className = 'confetti'; layer.setAttribute('aria-hidden', 'true');
    const palettes = [['#5b3fa3', '#f59e0b', '#0ea5e9', '#db2777'], ['#16a34a', '#facc15', '#7c3aed', '#f97316'], ['#2563eb', '#14b8a6', '#f43f5e', '#eab308']];
    const colors = palettes[Date.now() % palettes.length];
    const n = big ? 90 : 26;
    for (let i = 0; i < n; i++) {
      const p = document.createElement('i');
      p.style.left = `${(i * 37) % 100}%`;
      p.style.background = colors[i % colors.length];
      p.style.animationDelay = `${(i % 10) * 60}ms`;
      p.style.setProperty('--drift', `${((i * 53) % 120) - 60}px`);
      layer.append(p);
    }
    document.body.append(layer);
    setTimeout(() => layer.remove(), 2600);
  }

  // 確認のモーダル（modal-dialog.js）が開いている間は、決定・ヒント・ホーム・次へを受け付けない
  const modalOpen = () => !!window.AppModal?.isOpen?.();

  /* ---------- HOME ---------- */
  function home() {
    state = { screen: 'HOME' };
    handwriting?.reset(false);
    const h = historyItems();
    const statusText = x => (x.status === 'clear' ? 'クリア' : x.status === 'interrupted' ? '中断' : '挑戦中');
    app.innerHTML = `<section class="home"><div class="start"><div class="start-in"><h1 class="title"><span class="emoji-icon">👹</span> 高校入試対策シリーズ<br>～大問2・標本調査・母集団の推定～</h1><button class="primary" id="start">▶ スタート！</button><a class="about" href="legal.html">このアプリについて</a></div></div><aside class="history-card"><h2>学習の履歴</h2><div class="history-list">${h.length ? h.map(x => `<div class="history-item"><strong>${Number(x.score) || 0} / ${Number(x.total) || TOTAL}</strong>　${statusText(x)}<br><small>${esc(x.when)}</small></div>`).join('') : '<p class="notice">まだ記録はありません。</p>'}</div><hr><button class="ghost danger" id="reset">この端末の記録を消す</button></aside></section>`;
    document.querySelector('#start').onclick = () => begin('normal');
    document.querySelector('#reset').onclick = async () => {
      if (modalOpen()) return;
      const ok = await AppModal.confirm('このアプリの記録だけを消します。\nよろしいですか？', { title: '記録を消す？', okLabel: '消す', cancelLabel: 'やめる', tone: 'danger' });
      if (!ok || state.screen !== 'HOME') return;
      store.del(KEYS.course); store.del(KEYS.history); home();
    };
  }

  /* ---------- QUESTION ---------- */
  function begin(mode, slots, excluded) {
    const seed = Date.now() >>> 0;
    const round = mode === 'review' ? (state.round || 0) + 1 : 0;
    state = { screen: 'QUESTION', mode, seed, qs: Q.makeSession(seed, slots, excluded, mode), i: 0, answers: [], hints: 0, locked: false, round };
    renderQuestion();
  }

  // 入力欄の「決定」を、実キーの Enter と、仮想キーボードの ↵（MathLive の change）の両方で受ける（兄弟アプリと同じ）
  function bindMathFieldSubmit(mf, onSubmit) {
    if (!mf || mf.dataset.submitBound) return;
    mf.dataset.submitBound = '1';
    let last = 0;
    const fire = () => { const now = Date.now(); if (now - last < 400) return; last = now; onSubmit(); };
    GraderCore.setupMathField(mf, { onEnter: event => { if (!event.repeat) fire(); } });
    mf.addEventListener('change', () => {
      const focused = typeof mf.hasFocus === 'function' ? mf.hasFocus() : document.activeElement === mf;
      if (focused) fire();
    });
    // 仮想キーボードの ↵ は change のあとに input（insertLineBreak）も出す。change を取りこぼしたときの受け皿
    mf.addEventListener('input', e => { if (e && e.inputType === 'insertLineBreak') fire(); });
  }
  // 仮想キーボードが出ている間は <html> に vk-open を付けて高さ固定をゆるめ、入力欄・判定・決定をキーボードの上へ（兄弟アプリと同じ）
  function followVirtualKeyboard(getTargets) {
    const vk = window.mathVirtualKeyboard;
    followVirtualKeyboard.getTargets = getTargets;
    if (!vk || followVirtualKeyboard.bound) return;
    followVirtualKeyboard.bound = true;
    const update = () => {
      const h = Math.round(vk.boundingRect?.height || 0), open = vk.visible !== false && h > 0, root = document.documentElement;
      const was = root.classList.contains('vk-open');
      root.classList.toggle('vk-open', open);
      root.style.setProperty('--vk-height', `${open ? h : 0}px`);
      if (!open) { if (was) window.scrollTo(0, 0); return; }
      measure(h);
      if (!was) setTimeout(() => { if (document.documentElement.classList.contains('vk-open')) measure(Math.round(vk.boundingRect?.height || 0)); }, 300);
    };
    const measure = h => {
      requestAnimationFrame(() => {
        const rects = (followVirtualKeyboard.getTargets() || []).filter(Boolean).map(e => e.getBoundingClientRect())
          .filter(r => r.width > 0 || r.height > 0 || r.top !== 0 || r.left !== 0);
        if (!rects.length) return;
        const top = Math.min(...rects.map(r => r.top)), bottom = Math.max(...rects.map(r => r.bottom));
        const visibleBottom = window.innerHeight - h - 8;
        let dy = 0;
        if (bottom > visibleBottom) dy = bottom - visibleBottom;
        if (top - dy < 8) dy = top - 8;
        if (dy) window.scrollBy(0, dy);
      });
    };
    vk.addEventListener('geometrychange', update);
    vk.addEventListener('virtual-keyboard-toggle', update);
    window.addEventListener('resize', update);
    followVirtualKeyboard.update = update;
  }

  // 資料の表（Q5 の回ごとの結果、Q10 の地区ごとの結果）
  function displayHtml(d) {
    if (!d) return '';
    if (d.kind === 'trialTable') return `<div class="table-wrap"><table class="data-table"><tbody><tr><th scope="row">${esc(d.head)}</th>${d.cols.map(c => `<th scope="col">${esc(c)}</th>`).join('')}</tr><tr><th scope="row">${esc(d.rowHead)}</th>${d.values.map(v => `<td>${esc(v)}</td>`).join('')}</tr></tbody></table></div>`;
    if (d.kind === 'districtTable') return `<div class="table-wrap"><table class="data-table"><thead><tr>${d.head.map(h => `<th scope="col">${esc(h)}</th>`).join('')}</tr></thead><tbody>${d.rows.map(rw => `<tr><th scope="row">${esc(rw[0])}</th>${rw.slice(1).map(v => `<td>${esc(v)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
    return '';
  }

  // 答える場所（数・選択・すべて選ぶ・並べ替え）
  function answerAreaHtml(q) {
    if (q.answerType === 'number') {
      return `<div class="answer-row"><span class="prefix">およそ</span><div class="input-wrap"><math-field id="answer" inputmode="latin" aria-label="答えを数で入力"></math-field></div><span class="unit" aria-label="単位">${esc(q.unit)}</span><button class="primary" id="submit" disabled>決定</button></div>`
        + `<div class="msg-row"><div class="input-msg" id="inputmsg" role="status" aria-live="polite"></div><span class="help">※ 半角の数字だけを入力。単位は書かなくてよい。</span></div>`;
    }
    let body = '';
    if (q.answerType === 'choice') {
      body = `<div class="choice-grid" role="group" aria-label="答えの候補">${q.choices.map(c => `<button type="button" class="choice" data-choice="${esc(c.id)}" aria-pressed="false">${esc(c.label)}</button>`).join('')}</div>`;
    } else if (q.answerType === 'multi') {
      body = `<div class="multi-list" role="group" aria-label="ア〜オ（あてはまるものをすべて選ぶ）">${q.choices.map(c => `<button type="button" class="multi" data-key="${esc(c.key)}" aria-pressed="false"><span class="check" aria-hidden="true"></span><b class="kana">${esc(c.key)}</b><span class="multi-text">${esc(c.text)}</span></button>`).join('')}</div>`;
    } else if (q.answerType === 'order') {
      body = '<ol class="order-list" id="orderlist" aria-label="手順のカード（上から順）"></ol>';
    }
    const help = q.answerType === 'choice' ? '※ 1つ選んでから「決定」を押そう。' : q.answerType === 'multi' ? '※ あてはまるものをすべて選んでから「決定」。もう一度押すと選ぶのをやめられます。' : '※ ▲▼ でカードを動かして、上から正しい順にしてから「決定」。';
    return body + `<div class="pick-row"><div class="msg-row"><div class="input-msg" id="inputmsg" role="status" aria-live="polite"></div><span class="help">${help}</span></div><button class="primary" id="submit">決定</button></div>`;
  }

  function renderOrder(focusId, dir) {
    const q = state.qs[state.i], list = document.querySelector('#orderlist');
    if (!list) return;
    const byId = Object.fromEntries(q.cards.map(c => [c.id, c]));
    const n = state.order.length;
    list.innerHTML = state.order.map((id, k) => `<li class="order-card" data-id="${esc(id)}"><span class="order-no" aria-hidden="true">${k + 1}</span><span class="order-text">${esc(byId[id].text)}</span><span class="order-btns"><button type="button" class="order-btn" data-move="up" data-id="${esc(id)}" aria-label="${k + 1}番目のカードを上へ" ${k === 0 || state.locked ? 'disabled' : ''}>▲</button><button type="button" class="order-btn" data-move="down" data-id="${esc(id)}" aria-label="${k + 1}番目のカードを下へ" ${k === n - 1 || state.locked ? 'disabled' : ''}>▼</button></span></li>`).join('');
    list.querySelectorAll('[data-move]').forEach(b => { b.onclick = () => moveCard(b.dataset.id, b.dataset.move); });
    if (focusId) {
      let b = list.querySelector(`[data-id="${focusId}"][data-move="${dir}"]`);
      if (b && b.disabled) b = list.querySelector(`[data-id="${focusId}"][data-move="${dir === 'up' ? 'down' : 'up'}"]`);
      b?.focus();
    }
  }
  function moveCard(id, dir) {
    if (state.locked || modalOpen()) return;
    const k = state.order.indexOf(id), j = dir === 'up' ? k - 1 : k + 1;
    if (k < 0 || j < 0 || j >= state.order.length) return;
    [state.order[k], state.order[j]] = [state.order[j], state.order[k]];
    state.moved = true;
    showInputMessage('');
    renderOrder(id, dir);
  }

  function renderQuestion() {
    const q = state.qs[state.i], total = state.qs.length;
    const score = state.answers.filter(a => a.ok).length;
    state.sel = null; state.multi = new Set(); state.order = q.cards ? q.cards.map(c => c.id) : null; state.moved = false; state.msgValue = null;
    app.innerHTML = `<section class="screen"><header class="top"><button class="ghost" id="quit">ホームへ</button><b>${state.mode === 'review' ? 'まちがいだけ復習　' : ''}Q ${state.i + 1} / ${total}</b><b class="now-score">得点 ${score}</b></header><div class="progress" role="progressbar" aria-valuemin="0" aria-valuemax="${total}" aria-valuenow="${state.i}"><i style="width:${state.i / total * 100}%"></i></div>`
      + `<div class="problem work-layout"><article class="question-card type-${q.answerType}"><div class="prompt">${q.prompt}</div>${displayHtml(q.display)}<div class="answer-area">${answerAreaHtml(q)}</div></article>`
      + `<aside class="support-card"><h3>ヒント・解説</h3><button class="secondary hint-button" id="hint">ヒント</button><div class="support-scroll" id="supportscroll"><div id="hintbox"></div></div></aside></div></section>`;
    document.querySelector('#quit').onclick = quit;
    document.querySelector('#hint').onclick = showHint;
    document.querySelector('#submit').onclick = submit;
    if (q.answerType === 'number') {
      const mf = document.querySelector('#answer');
      bindMathFieldSubmit(mf, () => { if (state.locked) document.querySelector('#next')?.click(); else submit(); });
      followVirtualKeyboard(() => [document.querySelector('.answer-row'), document.querySelector('#inputmsg'), document.querySelector('#submit'), document.querySelector('.feedback'), document.querySelector('#next')]);
      try { mf.mathModeSpace = '\\:'; } catch { /* 古い版では設定できない */ }
      // 一言は、答えを書きかえたときだけ消す（↵ の後の input では消さない）
      mf.addEventListener('input', e => { if (e && e.inputType === 'insertLineBreak') return; if (mf.value === state.msgValue) return; showInputMessage(''); });
      // MathLive の読み込みが済むまで「決定」は押せない
      const ready = () => { const b = document.querySelector('#submit'); if (b && !state.locked) b.disabled = false; };
      if (window.customElements) customElements.whenDefined('math-field').then(ready).catch(() => {});
    } else if (q.answerType === 'choice') {
      document.querySelectorAll('[data-choice]').forEach(b => {
        b.onclick = () => {
          if (state.locked || modalOpen()) return;
          state.sel = b.dataset.choice;
          document.querySelectorAll('[data-choice]').forEach(x => x.setAttribute('aria-pressed', String(x === b)));
          showInputMessage('');
        };
      });
    } else if (q.answerType === 'multi') {
      document.querySelectorAll('[data-key]').forEach(b => {
        b.onclick = () => {
          if (state.locked || modalOpen()) return;
          const k = b.dataset.key;
          if (state.multi.has(k)) state.multi.delete(k); else state.multi.add(k);
          b.setAttribute('aria-pressed', String(state.multi.has(k)));
          showInputMessage('');
        };
      });
    } else if (q.answerType === 'order') renderOrder();
    let mount = document.querySelector('#handwriting-fixed-mount');
    if (!mount) { mount = document.createElement('div'); mount.id = 'handwriting-fixed-mount'; document.body.append(mount); handwriting?.mount(mount); }
    handwriting?.reset(true);
    typeset();
    window.scrollTo(0, 0);
    followVirtualKeyboard.update?.();
  }

  // ヒント・解説の欄が枠からあふれているとき、下に続きがあることを示す（影と「▼ 続きがあります」）
  function updateMore() {
    const el = document.querySelector('#supportscroll');
    if (!el) return;
    if (!el.dataset.moreBound) { el.dataset.moreBound = '1'; el.addEventListener('scroll', updateMore, { passive: true }); }
    el.classList.toggle('has-more', el.scrollHeight - el.scrollTop - el.clientHeight > 6);
    el.classList.toggle('has-above', el.scrollTop > 6);
  }
  window.addEventListener('resize', () => updateMore());
  // 同じ一言をもう一度出すときも、決定に反応したことが分かるように点滅させる
  function showInputMessage(text) {
    const box = document.querySelector('#inputmsg');
    if (!box) return;
    box.textContent = text;
    const mfNow = document.querySelector('#answer');
    state.msgValue = text && mfNow ? String(mfNow.value || '') : null;
    box.classList.remove('flash');
    if (text) { void box.offsetWidth; box.classList.add('flash'); }
  }

  function addHint(html, n) {
    const box = document.querySelector('#hintbox');
    box.insertAdjacentHTML('beforeend', `<div class="hint hint-step"><span class="hint-step-badge">${n}</span>${html}</div>`);
    typeset(box).then(() => { box.lastElementChild?.scrollIntoView?.({ block: 'nearest' }); updateMore(); });
    updateMore();
  }
  async function showHint() {
    if (modalOpen()) return;
    const q = state.qs[state.i];
    if (state.locked) return;
    if (state.hints < 2) {
      state.hints++;
      addHint(q.hints[state.hints - 1], state.hints);
      if (state.hints === 2) document.querySelector('#hint').textContent = 'ヒント（答え）';
      return;
    }
    const at = state.i;
    const ok = await AppModal.confirm('答えを見ると、この問題は不正解で確定します。', { title: '⚠️ 次のヒントは答えだよ！', okLabel: '答えを見る', cancelLabel: 'やめる', tone: 'warn' });
    // 待っている間に画面や問題が変わっていたら何もしない（ギブアップは1回だけ）
    if (ok && state.screen === 'QUESTION' && state.i === at && state.qs[at] === q && !state.locked && state.hints === 2) {
      state.hints = 3;
      addHint(q.hints[2], 3);
      lock({ status: 'wrong', kind: 'wrong', reason: 'giveUp', message: '' }, 'GIVE_UP');
    }
  }

  function currentInput(q) {
    if (q.answerType === 'number') { const mf = document.querySelector('#answer'); return mf ? String(mf.value || '') : ''; }
    if (q.answerType === 'choice') return state.sel;
    if (q.answerType === 'multi') return Array.from(state.multi);
    return { order: state.order.slice(), moved: state.moved };
  }
  function submit() {
    if (modalOpen() || state.locked || state.screen !== 'QUESTION') return;
    const q = state.qs[state.i];
    const input = currentInput(q);
    let r;
    try { r = gradeAnswer(q, input); }
    catch { r = { status: 'unreadable', kind: 'incomplete', reason: 'error', message: '読み取れませんでした。答えを確かめて、もう一度決定しよう。' }; }
    // 空欄・書きかけ・何も選んでいない答えは採点しない・消費しない・記録しない
    if (!sampleConsumes(r)) {
      showInputMessage(r.message || '答えを入力してから決定しよう。');
      followVirtualKeyboard.update?.();
      if (q.answerType === 'number') document.querySelector('#answer')?.focus?.();
      return;
    }
    lock(r, q.answerType === 'number' ? input : JSON.stringify(input));
  }

  function verdictOf(r) {
    if (r.status === 'correct') return { cls: 'good', title: '○ 正解' };
    if (r.status === 'negDenominator') return { cls: 'neg', title: '△ 書き直そう', note: '値は合っているけど、分母にマイナスがあるので正解には数えないよ。' };
    if (r.status === 'notReduced' && r.kind === 'notation') return { cls: 'notation', title: '× 不正解（書き方）' };
    if (r.status === 'notReduced') return { cls: 'unfinished', title: '× 不正解（あと一歩）' };
    return { cls: 'bad', title: '× 不正解' };
  }

  function lock(r, input) {
    if (state.locked) return;
    state.locked = true;
    state.lockedAt = Date.now();
    const q = state.qs[state.i];
    const ok = r.status === 'correct';
    const entry = { q, ok, status: r.status, kind: r.kind, input, studentLatex: r.studentLatex || '', studentText: r.studentText || '', code: input === 'GIVE_UP' ? 'GIVE_UP' : (r.code || ''), hints: state.hints };
    state.answers.push(entry);
    showInputMessage('');
    const mf = document.querySelector('#answer');
    if (mf) { mf.setAttribute('readonly', ''); mf.readOnly = true; }
    document.querySelector('#hint').disabled = true;
    document.querySelector('#submit').disabled = true;
    document.querySelectorAll('[data-choice],[data-key],[data-move]').forEach(b => { b.disabled = true; });
    // 選択式は、正しい答えに印を付ける（色だけに頼らず「正解」の文字も付ける）
    if (q.answerType === 'choice') document.querySelector(`[data-choice="${q.answerSpec.canonicalValue}"]`)?.classList.add('is-answer');
    if (q.answerType === 'multi') q.answerSpec.canonicalValue.forEach(k => document.querySelector(`[data-key="${k}"]`)?.classList.add('is-answer'));
    const v = verdictOf(r);
    let detail = '';
    if (!ok) {
      const note = v.note || String(r.message || '');
      const cause = r.diagnosis || (input === 'GIVE_UP' ? '' : q.generalPoint);
      detail = (note ? `<p class="feedback-msg">${esc(note)}</p>` : '')
        + (input === 'GIVE_UP' ? '' : `<p>あなたの答え：${studentHtml(entry)}</p>`)
        + `<p>正しい答え：<b>${q.answerType === 'number' ? 'およそ ' : ''}${answerHtml(q)}</b></p>`
        + (cause ? `<p class="cause"><b>確かめよう：</b>${esc(cause)}</p>` : '')
        + (input === 'GIVE_UP' ? '' : `<div class="solution">${q.solution}</div>`)
        + (cause === q.generalPoint ? '' : `<p class="next-point"><b>次に気をつけること：</b>${esc(q.generalPoint)}</p>`);
    }
    const support = document.querySelector('.support-card');
    const scroller = document.querySelector('#supportscroll');
    scroller.insertAdjacentHTML('beforeend', `<div class="feedback ${v.cls === 'good' || v.cls === 'bad' ? v.cls : 'bad ' + v.cls}"><b>${v.title}</b>${detail}</div>`);
    support.insertAdjacentHTML('beforeend', `<button class="primary" id="next">${state.i + 1 === state.qs.length ? '結果を見る' : '次へ'}</button>`);
    if (ok) confetti(false);
    const top = document.querySelector('.now-score');
    if (top) top.textContent = `得点 ${state.answers.filter(a => a.ok).length}`;
    document.querySelector('#next').onclick = () => {
      if (modalOpen()) return;
      if (Date.now() - (state.lockedAt || 0) < NEXT_GUARD_MS) return;
      state.i++;
      state.locked = false;
      state.hints = 0;
      state.i === state.qs.length ? result() : renderQuestion();
    };
    // 判定の先頭が見えるようにスクロールし、下に続きがあれば「▼ 続きがあります」を出す
    const showFeedback = () => { const fb = scroller.querySelector('.feedback'); if (fb && !document.documentElement.classList.contains('vk-open')) scroller.scrollTop = Math.max(0, fb.offsetTop - 4); updateMore(); };
    showFeedback();
    typeset(support).then(showFeedback);
    followVirtualKeyboard.update?.();
    setTimeout(() => { if (!document.documentElement.classList.contains('vk-open')) document.querySelector('#next')?.focus({ preventScroll: false }); }, NEXT_GUARD_MS);
  }

  async function quit() {
    if (modalOpen()) return;
    const s = state;
    if (s.mode === 'normal') {
      const ok = await AppModal.confirm('ここまでの記録は「中断」として残ります。', { title: 'ホームへ戻る？', okLabel: 'ホームへ戻る', cancelLabel: '続ける' });
      if (!ok || state !== s || s.screen !== 'QUESTION') return;
      addHistory(s.answers.filter(a => a.ok).length, 'interrupted');
    } else {
      const ok = await AppModal.confirm('復習をやめて、ホームへ戻ります。', { title: 'ホームへ戻る？', okLabel: 'ホームへ戻る', cancelLabel: '続ける' });
      if (!ok || state !== s || s.screen !== 'QUESTION') return;
    }
    home();
  }

  /* ---------- RESULT ---------- */
  function markOf(a) {
    if (a.status === 'correct') return '○';
    if (a.status === 'negDenominator') return '△（書き直そう）';
    if (a.status === 'notReduced') return a.kind === 'notation' ? '×（書き方）' : '×（あと一歩）';
    return '×';
  }
  function result() {
    state.screen = 'RESULT';
    handwriting?.reset(false);
    const score = state.answers.filter(a => a.ok).length, normal = state.mode === 'normal';
    const failures = state.answers.filter(a => !a.ok);
    let message;
    if (normal) {
      const failed = failures.map(a => ({ templateId: a.q.templateId, subskillTag: a.q.subskillTag, variant: a.q.variant, seed: a.q.seed }));
      saveCourse({ highest: Math.max(courseData().highest || 0, score), failed });
      const clear = score >= CLEAR_SCORE;
      addHistory(score, clear ? 'clear' : 'challenging');
      message = clear ? CLEAR_MESSAGES[state.seed % CLEAR_MESSAGES.length] : `あと少し！ ${CLEAR_SCORE}問以上でクリアです。まちがえた問題を復習しよう。`;
      if (clear) confetti(true);
    } else message = failures.length ? 'もう一度、まちがえた問題を直そう。' : '復習できました！ 全問正解です。';
    app.innerHTML = `<section class="screen result-screen"><div class="top"><button class="ghost" id="home">ホームへ</button><b>${normal ? '結果' : '復習の結果'}</b><span></span></div><p class="result-msg">${esc(message)}</p><div class="score">${score} / ${state.qs.length}</div><div class="result-list">${state.answers.map((a, i) => `<div class="review" title="問題の再現ID：${esc(a.q.replayId)}"><b class="${a.ok ? 'ok' : 'ng'}">Q${i + 1} ${markOf(a)}</b>　あなたの答え：${studentHtml(a)}　／　正答：${answerHtml(a.q)}</div>`).join('')}</div><div class="actions result-actions">${failures.length ? '<button class="primary" id="review">まちがいだけ復習</button>' : ''}<button class="secondary" id="again">もう一度</button><button class="secondary" id="home2">ホームへ</button></div></section>`;
    document.querySelector('#home').onclick = home;
    document.querySelector('#home2').onclick = home;
    document.querySelector('#again').onclick = () => begin('normal');
    const rv = document.querySelector('#review');
    if (rv) rv.onclick = () => begin('review', failures.map(a => ({ templateId: a.q.templateId, variant: a.q.variant })), state.answers.map(a => a.q.fingerprint));
    typeset();
  }

  // 「決定」以外でも Enter で次へ進めるように（ロック中で、ボタン・欄の外にフォーカスがあるとき）
  document.addEventListener('keydown', e => {
    if (e.key !== 'Enter' || e.isComposing || e.keyCode === 229 || e.repeat || state.screen !== 'QUESTION' || !state.locked || modalOpen()) return;
    if (e.target && e.target.closest && e.target.closest('button, a, math-field, input, textarea, select')) return;
    e.preventDefault();
    document.querySelector('#next')?.click();
  });

  home();
  watchMathJax();
})();
