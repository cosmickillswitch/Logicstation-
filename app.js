/* ================= Logicstation — app ================= */
'use strict';

const $ = s => document.querySelector(s);
const store = {
  get(k, d) { try { const v = localStorage.getItem('logicstation.' + k); return v === null ? d : v; } catch (e) { return d; } },
  set(k, v) { try { localStorage.setItem('logicstation.' + k, v); } catch (e) { /* storage unavailable */ } },
};
const loadJSON = (k, d) => { try { return JSON.parse(store.get(k, '')) || d; } catch (e) { return d; } };

const EXAMPLES = [
  { label: 'Wet streets', text: 'If it rains, the streets are wet. The streets are wet. So it rained.' },
  { label: 'Socrates', text: 'All men are mortal. Socrates is a man. So Socrates is mortal.' },
  { label: 'Dogs and cats', text: 'All cats are mammals. All dogs are mammals. Therefore all dogs are cats.' },
  { label: 'Rain or snow', text: 'Either it is raining or it is snowing. It is not raining. So it is snowing.' },
  { label: 'Necessity', text: 'Necessarily, if it rains the ground is wet. Possibly it rains. So possibly the ground is wet.' },
  { label: 'Taxes', text: 'You must pay taxes. So you may pay taxes.' },
  { label: 'Symbols', text: 'P → Q, Q → R ⊢ P → R' },
  { label: 'Quantifier shift', text: '∀y∃x Lxy ⊢ ∃x∀y Lxy' },
];

const SYSTEMS = [
  { k: 'pl', name: 'Propositional' }, { k: 'syl', name: 'Categorical' }, { k: 'fol', name: 'First-order' }, { k: 'hol', name: 'Higher-order' },
  { k: 'modal', name: 'Modal' }, { k: 'prob', name: 'Probability' }, { k: 'sets', name: 'Sets' },
];
const LOGIC = ['pl', 'syl', 'fol', 'modal'];
const ICON = {
  translate: '<path d="M4 6h10M4 12h7M4 18h10"/><path d="M16 9l4 3-4 3"/>',
  prove: '<path d="M5 4v16M5 8h8M5 14h11M5 20h14"/>',
  diagram: '<circle cx="9" cy="12" r="6"/><circle cx="15" cy="12" r="6"/>',
  fallacies: '<path d="M12 3l9 16H3z"/><path d="M12 10v4M12 17v.5"/>',
  learn: '<path d="M4 19V5a2 2 0 0 1 2-2h12v16H6a2 2 0 0 0-2 2"/><path d="M8 7h6"/>',
  notes: '<path d="M4 20l4-1 11-11-3-3L5 16z"/><path d="M14 6l3 3"/>',
};
const SECTIONS = [['translate', 'Translate'], ['prove', 'Prove'], ['diagram', 'Diagram'], ['fallacies', 'Fallacies'], ['learn', 'Learn'], ['notes', 'Notes']];
const svgIcon = k => `<svg viewBox="0 0 24 24" aria-hidden="true">${ICON[k]}</svg>`;

const BAYES_START = 'test';
const state = {
  text: store.get('text', EXAMPLES[0].text),
  analysedText: '',
  master: null, analysis: null, error: null, aiExtra: null,
  sys: store.get('sys', 'pl'), section: store.get('section', 'translate'),
  lens: { pl: 'table', prob: 'bayes' },
  frame: null, mustMode: store.get('must', 'deontic'), editOpen: false,
  fitch: { logic: 'classical', step: 0, res: null, key: '' },
  probs: {},
  bayes: null,
  conj: { a: 0.05, ba: 0.6, A: 'Linda is a bank teller', B: 'Linda is a feminist' },
  lib: { sys: 'all', kind: 'glossary', q: '' },
  fal: { cat: 'formal', q: '' },
  saved: loadJSON('saved', []),
  notes: store.get('notes', ''),
};

const BAYES_PRESETS = {
  test: { prior: 0.001, sens: 0.99, fpr: 0.01, H: 'has the disease', Hp: 'have the disease', E: 'tests positive', Ep: 'test positive', pop: 'people', q: 'Someone tests positive. How likely is it that they have the disease?', label: 'Medical test' },
  dna: { prior: 1 / 5e6, sens: 1, fpr: 1e-6, H: 'is the culprit', Hp: 'are the culprit', E: 'matches the DNA', Ep: 'match the DNA', pop: 'people in the city', q: 'A suspect’s DNA matches. How likely is it that he is the culprit?', label: 'DNA match' },
  spam: { prior: 0.3, sens: 0.4, fpr: 0.01, H: 'is spam', Hp: 'are spam', E: 'mentions “free money”', Ep: 'mention “free money”', pop: 'emails', q: 'An email mentions “free money”. How likely is it to be spam?', label: 'Spam filter' },
};

state.bayes = { ...BAYES_PRESETS[BAYES_START], preset: BAYES_START };

/* ---------- analysis ---------- */
function splitTopLevel(s) {
  const out = []; let d = 0, cur = '';
  for (const c of s) { if (c === '(') d++; if (c === ')') d--; if (c === ',' && d === 0) { out.push(cur); cur = ''; } else cur += c; }
  out.push(cur); return out.map(x => x.trim()).filter(Boolean);
}
function isSymbolic(t) { return /⊢|\|-/.test(t); }
function symbolicMaster(text) {
  let t = text.replace(/\|-/g, '⊢');
  if (!/[A-Z][a-z]/.test(t.replace(/⊢/g, ''))) t = t.replace(/\b([a-z])\b/g, c => c.toUpperCase());
  const parts = t.split('⊢');
  if (parts.length > 2) throw new Error('Use only one ⊢.');
  const prem = parts.length === 2 ? splitTopLevel(parts[0]) : [];
  const conc = (parts.length === 2 ? parts[1] : parts[0]).trim();
  if (!conc) throw new Error('Add a conclusion after ⊢.');
  const P = s => { try { return parseFormula(s); } catch (e) { throw new Error(`“${s}”: ${e.message}`); } };
  return { premises: prem.map(s => ({ src: s, f: P(s) })), conclusion: { src: conc, f: P(conc) }, dict: { atoms: {}, preds: {}, consts: {} }, notes: [], source: 'symbolic' };
}
function builtinMaster(text) {
  const r = EN.read(text, { mustMode: state.mustMode });
  return { premises: r.premises, conclusion: r.conclusion, dict: r.dict, notes: r.notes, usedMust: r.usedMust, source: 'builtin' };
}
function analyse() {
  const text = $('#arg').value.trim();
  state.error = null;
  if (!text) { state.master = null; state.analysis = null; render(); return; }
  state.text = text; store.set('text', text);
  state.frame = null;
  if (isSymbolic(text) && /[∀∃]\s*[A-Z]/.test(text)) {
    nd.hol.text = text; store.set('hol', text); state.master = null; state.analysis = null;
    state.sys = 'hol'; store.set('sys', 'hol'); state.analysedText = text; render(); return;
  }
  try {
    state.master = isSymbolic(text) ? symbolicMaster(text) : builtinMaster(text);
    state.analysedText = text;
    runChecks(true);
  } catch (e) { state.error = e.message || String(e); state.analysis = null; }
  render();
}
function runChecks(reset) {
  const a = analyzeArgument(state.master, state.frame);
  state.analysis = a;
  if (reset && LOGIC.includes(state.sys)) state.sys = a.best;
  if (!state.frame) state.frame = a.views.modal.frame;
  state.fitch.res = null; state.fitch.key = '';
}
function renderResults() { render(); } // used by carried-over helpers
function logicView() {
  const a = state.analysis; if (!a) return null;
  return a.views[LOGIC.includes(state.sys) ? state.sys : 'pl'];
}
function argView() { const a = state.analysis; if (!a) return null; return a.views[LOGIC.includes(state.sys) ? state.sys : a.best]; }
const sysName = k => (SYSTEMS.find(s => s.k === k) || {}).name || k;

/* ---------- reading: highlight what the reader spotted ---------- */
const CUES = [
  ['concl', ['it follows that', 'which means that', 'which means', 'we can conclude that', 'therefore', 'thus', 'hence', 'consequently', 'so', 'ergo']],
  ['conn', ['if and only if', 'only if', 'just in case', 'unless', 'either', 'neither', 'nor', 'if', 'then', 'and', 'or', 'not', 'but', 'since', 'because', 'given that', 'although', 'whenever', 'never']],
  ['quant', ['everyone', 'everything', 'everybody', 'someone', 'something', 'somebody', 'nobody', 'nothing', 'no one', 'all', 'every', 'each', 'some', 'none', 'no', 'any', 'only']],
  ['modal', ['necessarily', 'possibly', 'necessary', 'possible', 'impossible', 'permissible', 'permitted', 'allowed', 'obligatory', 'forbidden', 'required', 'must', 'may', 'might', 'should', 'ought', 'cannot', 'can', 'could', 'has to', 'have to']],
  ['prob', ['probably', 'likely', 'unlikely', 'chance', 'percent', 'probability', 'odds', 'usually', 'often', 'rarely', 'most', 'few', 'many']],
];
const CUE_CAT = new Map(); CUES.forEach(([c, ws]) => ws.forEach(w => { if (!CUE_CAT.has(w)) CUE_CAT.set(w, c); }));
const CUE_RE = new RegExp('\\b(' + [...CUE_CAT.keys()].sort((a, b) => b.length - a.length).map(w => w.replace(/ /g, '\\s+')).join('|') + ')\\b', 'gi');
function highlight(text) {
  return esc(text).replace(CUE_RE, m => `<span class="hl ${CUE_CAT.get(m.toLowerCase().replace(/\s+/g, ' '))}">${m}</span>`).replace(/\n/g, '<br>');
}
function cuesFound(text) { const s = new Set(); (text.match(CUE_RE) || []).forEach(m => s.add(CUE_CAT.get(m.toLowerCase().replace(/\s+/g, ' ')))); return s; }

/* ---------- decision tree ---------- */
function decisionTree(a, text) {
  const I = a.info, syl = a.views.syl, cues = cuesFound(text);
  const rows = [];
  rows.push({ q: 'Words like must, possibly, allowed?', yes: I.modal });
  if (I.modal) rows.push({ q: 'So the argument needs worlds: modal logic', end: 'modal' });
  else {
    rows.push({ q: 'Words like all, some, no, or names with properties?', yes: I.quant });
    if (I.quant) {
      const fits = syl.applicable && !(syl.res.singulars || []).length;
      rows.push({ q: 'Two premises linking three classes (a syllogism)?', yes: fits });
      rows.push({ q: fits ? 'Categorical logic draws it as a Venn diagram' : 'First-order logic looks inside the sentences', end: fits ? 'syl' : 'fol' });
    } else rows.push({ q: 'Only whole sentences joined by if, and, or, not: propositional logic', end: 'pl' });
  }
  return { rows, prob: cues.has('prob') };
}

/* ---------- fallacy spotting ---------- */
function fallaciesFor(a) {
  const out = [], K = f => show(f);
  const pl = a.views.pl, best = a.views[a.best];
  const bestValid = best.verdict === 'valid' || best.verdict === 'valid-import';
  if (!bestValid && pl.verdict === 'invalid') {
    const P = pl.prem, C = pl.conc, has = f => P.some(p => K(p) === K(f));
    P.forEach(p => {
      if (p.t === 'imp') {
        if (has(p.b) && K(C) === K(p.a)) out.push({ name: 'Affirming the consequent', why: `From ${K(p)} and ${K(p.b)} you can’t get ${K(p.a)}: something else could make ${K(p.b)} true.` });
        if (P.some(q => q.t === 'not' && K(q.a) === K(p.a)) && C.t === 'not' && K(C.a) === K(p.b)) out.push({ name: 'Denying the antecedent', why: `${K(p)} says nothing about what happens when ${K(p.a)} is false.` });
        if (P.length === 1 && C.t === 'imp' && K(C.a) === K(p.b) && K(C.b) === K(p.a)) out.push({ name: 'Converting a conditional', why: `${K(C)} is the converse of ${K(p)}; they can come apart.` });
      }
      if (p.t === 'or' && C.t === 'not' && ((has(p.a) && K(C.a) === K(p.b)) || (has(p.b) && K(C.a) === K(p.a)))) out.push({ name: 'Affirming a disjunct', why: `“Or” is usually inclusive: both sides of ${K(p)} could be true.` });
      if (p.t === 'not' && p.a.t === 'and' && ((P.some(q => q.t === 'not' && K(q.a) === K(p.a.a)) && K(C) === K(p.a.b)) || (P.some(q => q.t === 'not' && K(q.a) === K(p.a.b)) && K(C) === K(p.a.a)))) out.push({ name: 'Denying a conjunct', why: `${K(p)} only says they aren’t both true; both could be false.` });
    });
  }
  const syl = a.views.syl;
  if (syl.applicable && syl.verdict === 'invalid') {
    const n = fallacyName(syl.res).replace(/<[^>]+>/g, '').replace(/^ Traditional name: /, '').replace(/\.$/, '');
    if (n) out.push({ name: cap(n), why: 'This syllogism breaks one of the traditional rules, so its premises can be drawn without the conclusion appearing.' });
  }
  if (pl.verdict === 'valid' && pl.prem.some(p => K(p) === K(pl.conc))) out.push({ name: 'Begging the question', why: 'The conclusion is already one of the premises. The argument is valid but gives no independent reason to believe it.' });
  const fol = a.views.fol;
  if (fol.verdict === 'invalid' && fol.prem.length === 1) {
    const p = fol.prem[0], c = fol.conc;
    if (p.t === 'all' && p.a.t === 'some' && c.t === 'some' && c.a.t === 'all') out.push({ name: 'Quantifier shift', why: '“Everyone has someone” doesn’t give “someone for everyone”. The order of ∀ and ∃ matters.' });
  }
  const md = a.views.modal;
  if (a.info.modal && md.verdict === 'invalid') {
    const box = md.prem.find(p => p.t === 'box' && p.a.t === 'imp');
    if (box && md.prem.some(p => K(p) === K(box.a.a)) && md.conc.t === 'box' && K(md.conc.a) === K(box.a.b)) out.push({ name: 'Modal fallacy', why: 'A necessary connection doesn’t make the consequent necessary: □(A → B) and A give B, not □B.' });
  }
  return out;
}

/* ---------- render: chrome ---------- */
function renderChrome() {
  $('#systems').innerHTML = SYSTEMS.map(s => {
    const best = state.analysis && state.analysis.best === s.k;
    return `<button data-sys="${s.k}" class="${state.sys === s.k ? 'on' : ''}" aria-pressed="${state.sys === s.k}">${best ? '<span class="dot" title="Best fit"></span>' : ''}${s.name}</button>`;
  }).join('');
  const nav = SECTIONS.map(([k, n]) => `<button data-sec="${k}" class="${state.section === k ? 'on' : ''}" aria-current="${state.section === k ? 'page' : 'false'}">${svgIcon(k)}${n}</button>`).join('');
  $('#side').innerHTML = nav; $('#bottom').innerHTML = nav;
  $('#argPane').classList.toggle('hidden-phone', state.section !== 'translate');
  $('#body').classList.toggle('wide', state.section === 'notes');
  const ex = EXAMPLES.map((e, i) => `<button class="chip" data-ex="${i}">${esc(e.label)}</button>`);
  const sv = state.saved.map((s, i) => `<button class="chip" data-saved="${i}" title="${esc(s.text)}">★ ${esc(s.label)}</button>`);
  $('#examples').innerHTML = sv.concat(ex).join('');
}

/* ---------- render: argument pane ---------- */
function renderArg() {
  const out = $('#argOut');
  if (state.error) { out.innerHTML = `<div class="callout warn"><div class="lab">Couldn’t read that</div><p>${esc(state.error)}</p></div>`; return; }
  const a = state.analysis;
  if (!a) { out.innerHTML = state.sys === 'hol' && state.analysedText === nd.hol.text ? '<div class="callout info"><div class="lab">HIGHER-ORDER</div><p>This argument quantifies over properties, so it’s handled in the Higher-order system.</p></div>' : '<p class="muted small">Analyse an argument to see it translated, checked and drawn.</p>'; return; }
  const v = argView();
  const tree = decisionTree(a, state.analysedText);
  const fl = fallaciesFor(a);
  const m = state.master;
  const mustToggle = m.source === 'builtin' && m.usedMust;
  const premLines = v.prem.map((f, i) => `<li><span class="n">${i + 1}</span><span>${esc(show(f))}</span></li>`).join('');
  out.innerHTML = `
    ${m.source === 'builtin' ? `<div class="card"><div class="spread"><h3 style="margin:0">WHAT THE READER SPOTTED</h3></div>
      <div class="reading" style="margin-top:8px">${highlight(state.analysedText)}</div>
      <div class="legend"><span><i style="background:var(--accent-soft)"></i>connectives</span><span><i style="background:var(--green-bg)"></i>quantifiers</span><span><i style="background:var(--plum-bg)"></i>modal</span><span><i style="background:var(--teal-bg)"></i>probability</span><span><i style="background:var(--amber-bg)"></i>conclusion</span></div>
      ${mustToggle ? `<div class="row" style="margin-top:10px"><span class="small">Read “must / should” as</span><div class="seg"><button data-must="deontic" class="${state.mustMode === 'deontic' ? 'on' : ''}">Obligation</button><button data-must="plain" class="${state.mustMode === 'plain' ? 'on' : ''}">Plain fact</button></div></div>` : ''}
    </div>` : ''}
    <div><h3 style="margin-top:0">KEY</h3>${keyHTML(v)}</div>
    <div class="card tight"><ul class="symlist">${premLines}<li><span class="n">∴</span><span>${esc(show(v.conc))}</span></li></ul></div>
    <div class="row"><span class="small muted">${esc(sysName(v.key))}:</span>${verdictBadge(v.verdict, true)}</div>
    <div class="callout good"><div class="lab">SUGGESTED SYSTEM</div><p><b>${esc(sysName(a.best))}</b></p>
      <div class="tree">${tree.rows.map(r => r.end ? `<div><span>→</span><span>${esc(r.q)}</span></div>` : `<div><b class="${r.yes ? 'yes' : 'no'}">${r.yes ? 'Yes' : 'No'}</b><span>${esc(r.q)}</span></div>`).join('')}</div>
      ${tree.prob ? '<p class="small">It also uses words like “probably”: try the <button class="chip" data-sys="prob">Probability</button> lens for how strongly the premises support it.</p>' : ''}
    </div>
    ${fl.map(f => `<div class="callout warn"><div class="lab">${svgIcon('fallacies').replace('<svg', '<svg width="16" height="16" fill="none" stroke="currentColor" stroke-width="2"')}POSSIBLE FALLACY</div><p><b>${esc(f.name)}.</b> ${esc(f.why)}</p><p><button class="chip" data-fallink="${esc(f.name)}">Look it up</button></p></div>`).join('')}
    ${(m.notes || []).filter(n => !/must \/ has to/.test(n)).map(n => `<p class="note">${esc(n)}</p>`).join('')}
  `;
}

/* ---------- render: main ---------- */
function verdictLine(v) {
  const s = { valid: 'The conclusion follows: no way for every premise to be true and the conclusion false.', 'valid-import': 'Valid if every term refers to something (traditional logic), but not in modern logic.', invalid: 'The premises can all be true while the conclusion is false.', unknown: 'The checker couldn’t settle this within its limits.', na: 'This system doesn’t apply here.' }[v.verdict];
  return `<div class="verdict">${verdictBadge(v.verdict, true)}<span class="muted">${s}</span></div>`;
}
function strip() {
  const v = argView(); if (!v) return '';
  return `<div class="strip card tight"><div class="row" style="padding:8px 0"><span class="mono">${esc(v.prem.map(show).join(', '))} ⊢ ${esc(show(v.conc))}</span>${verdictBadge(v.verdict)}</div></div>`;
}
function needArg() { return `<div class="card empty">Write or pick an argument on the ${matchMedia('(max-width:700px)').matches ? 'Translate tab' : 'left'} and press Analyse.</div>`; }

function render() {
  renderChrome(); renderArg();
  const main = $('#main');
  const S = state.section;
  let html = '';
  if (S === 'translate') html = mainTranslate();
  else if (S === 'prove') html = strip() + mainProve();
  else if (S === 'diagram') html = strip() + mainDiagram();
  else if (S === 'fallacies') html = mainFallacies();
  else if (S === 'learn') html = mainLearn();
  else html = mainNotes();
  main.innerHTML = html;
  afterRender();
}
function afterRender() {
  const v = logicView();
  if (state.section === 'prove' || state.section === 'diagram') {
    if (state.sys === 'syl' && v && v.applicable) drawVenns(v);
    if (state.section === 'diagram' && state.sys === 'pl' && v) drawPLVenns(v);
  }
  if (state.section === 'prove' && state.sys === 'pl' && state.lens.pl === 'prob') updateStrength();
  if (state.sys === 'prob' && (state.section === 'prove' || state.section === 'diagram')) updateProb();
  if (state.sys === 'sets' && ['translate', 'prove', 'diagram'].includes(state.section)) SetLab.refresh();
  if (state.sys === 'hol' && state.section === 'translate') holOutput();
  if (state.section === 'learn') updateLib();
  if (state.section === 'fallacies') updateFal();
  if (state.section === 'notes') Notes.after();
}

function mainTranslate() {
  const a = state.analysis;
  if (state.sys === 'sets') return SetLab.translate();
  if (state.sys === 'hol') return holTranslate();
  if (!a) return needArg();
  const v = logicView();
  return `
    <div class="card"><h2>How each system reads it</h2><p class="muted small" style="margin:0 0 10px">★ marks the best fit. Tap one to switch.</p>
      <div class="sysgrid">${LOGIC.map(k => { const t = a.views[k]; return `<button data-sys="${k}" class="${(LOGIC.includes(state.sys) ? state.sys : 'pl') === k ? 'on' : ''}"><span>${k === a.best ? '<span class="star">★</span>' : ''}${esc(sysName(k))}</span>${verdictBadge(t.verdict)}</button>`; }).join('')}</div>
    </div>
    <div class="card">
      <h2>${esc(LOGIC.includes(state.sys) ? sysName(state.sys) : 'Propositional')}</h2>
      <p class="sysnote">${systemNote(v, a)}</p>
      ${v.key === 'syl' && !v.applicable ? '' : `<h3>IN LOGICAL ENGLISH</h3>${argumentHTML(v)}<h3>VERDICT</h3>${verdictLine(v)}<div class="row" style="margin-top:12px"><button class="btn small" data-sec="prove">Open the proof</button><button class="btn ghost small" data-sec="diagram">Draw it</button></div>`}
    </div>
    ${missingHTML(a)}
    <div class="card">
      <button class="btn ghost small" id="edit-toggle" aria-expanded="${state.editOpen}">${state.editOpen ? '▾' : '▸'} Edit the symbols by hand</button>
      ${state.editOpen ? `<div style="margin-top:10px"><p class="muted small">Change letters, meanings or formulas, then re-check. One line per premise (P1:, P2: …) and C: for the conclusion.</p>
        <div class="keypad">${['¬', '∧', '∨', '→', '↔', '∀x', '∃x', '□', '◇', 'O(', 'P(', 'F(', '(', ')'].map(k => `<button data-ins="${esc(k)}">${esc(k)}</button>`).join('')}</div>
        <textarea id="edit-text" class="code" rows="9" spellcheck="false" autocapitalize="off" autocorrect="off">${esc(masterToText(state.master))}</textarea>
        <div class="row" style="margin-top:8px"><button class="btn small" id="apply-edit">Re-check</button><span id="edit-err" class="small" style="color:var(--bad)"></span></div></div>` : ''}
    </div>`;
}

/* ---------- Prove ---------- */
function mainProve() {
  const a = state.analysis;
  if (state.sys === 'prob') return probWorkbench();
  if (state.sys === 'sets') return SetLab.prove();
  if (state.sys === 'hol') return holProve();
  if (!a) return needArg();
  const v = logicView();
  if (v.key === 'syl' && !v.applicable) return `<div class="card"><h2>Categorical logic doesn’t fit</h2><p>${esc(v.res.reason || '')}</p><button class="btn small" data-sys="${a.best}">Use ${esc(sysName(a.best))}</button></div>`;
  if (v.key === 'pl') {
    const lens = state.lens.pl;
    const tabs = `<div class="tabs" role="tablist">${[['table', 'Truth table'], ['fitch', 'Fitch proof'], ['prob', 'Probability']].map(([k, n]) => `<button role="tab" aria-selected="${lens === k}" class="${lens === k ? 'on' : ''}" data-lens="${k}">${n}</button>`).join('')}</div>`;
    if (lens === 'fitch') return tabs + fitchHTML(v);
    if (lens === 'prob') return tabs + strengthHTML(v);
    return tabs + `<div class="card">${verdictLine(v)}<div style="margin-top:10px">${plValidityHTML(v)}</div></div><div>${truthTableHTML(v)}</div>`;
  }
  if (v.key === 'syl') {
    const s = v.res;
    return `<div class="card">${verdictLine(v)}<p style="margin:10px 0 0">Figure ${s.fig}, mood <span class="mono">${esc(s.mood)}</span>${s.name ? ` — traditionally <b>${esc(s.name.replace('*', ''))}</b>` : ''}.</p>${sylValidityHTML(v)}</div>
      <div class="card"><h3 style="margin-top:0">VENN DIAGRAM</h3>${vennHTML(v).html}</div>`;
  }
  if (v.key === 'fol') {
    const fl = state.lens.fol || 'model';
    const ftabs = `<div class="tabs" role="tablist">${[['model', 'Countermodel'], ['nd', 'Natural deduction']].map(([k, n]) => `<button role="tab" aria-selected="${fl === k}" class="${fl === k ? 'on' : ''}" data-flens="${k}">${n}</button>`).join('')}</div>`;
    if (fl === 'nd') return ftabs + folNDHTML(v);
    return ftabs + `<div class="card">${verdictLine(v)}<div style="margin-top:10px">${folValidityHTML(v)}</div></div><p class="muted small">Validity in first-order logic depends on objects and properties, so it is checked with models (a domain of objects) rather than a truth table. Natural deduction builds the proof.</p>`;
  }
  const ml = state.lens.modal || 'model';
  const mtabs = `<div class="tabs" role="tablist">${[['model', 'Countermodel'], ['tableau', 'Tableau, step by step']].map(([k, n]) => `<button role="tab" aria-selected="${ml === k}" class="${ml === k ? 'on' : ''}" data-mlens="${k}">${n}</button>`).join('')}</div>`;
  const head = `<div class="card"><h3 style="margin-top:0">FRAME</h3>${framesHTML(v)}<p class="muted small">${esc(FRAME_INFO[v.frame])}</p>${verdictLine(v)}</div>`;
  if (ml === 'tableau') return mtabs + head + tableauHTML(v);
  return mtabs + head + `<div class="card">${modalValidityHTML(v)}</div>`;
}

/* Modal tableau (DiamondBox engine) */
const FRAME_AX = { K: {}, D: { D: true }, T: { T: true }, S4: { T: true, 4: true }, S5: { T: true, 5: true } };
function toDB(f, deonticIdx) {
  const c = g => toDB(g, deonticIdx);
  switch (f.t) {
    case 'atom': return { t: 'atom', p: f.n };
    case 'bot': return { t: 'bot' };
    case 'top': return { t: 'not', a: { t: 'bot' } };
    case 'not': return { t: 'not', a: c(f.a) };
    case 'and': case 'or': case 'imp': case 'iff': return { t: f.t, a: c(f.a), b: c(f.b) };
    case 'box': return { t: 'box', i: 0, a: c(f.a) };
    case 'dia': return { t: 'dia', i: 0, a: c(f.a) };
    case 'O': return { t: 'box', i: deonticIdx, a: c(f.a) };
    case 'P': return { t: 'dia', i: deonticIdx, a: c(f.a) };
    case 'F': return { t: 'box', i: deonticIdx, a: { t: 'not', a: c(f.a) }, as: 'F' };
  }
  throw new Error('The tableau handles sentence letters with modal operators only.');
}
function fromDB(f, deonticIdx) {
  const c = g => fromDB(g, deonticIdx);
  switch (f.t) {
    case 'atom': return { t: 'atom', n: f.p };
    case 'bot': return { t: 'bot' };
    case 'not': return { t: 'not', a: c(f.a) };
    case 'box': if (f.as === 'F') return { t: 'F', a: c(f.a.a) }; return { t: deonticIdx > 0 && f.i === deonticIdx ? 'O' : 'box', a: c(f.a) };
    case 'dia': return { t: f.i === deonticIdx && deonticIdx > 0 ? 'P' : 'dia', a: c(f.a) };
    default: return { t: f.t, a: c(f.a), b: c(f.b) };
  }
}
function tableauHTML(v) {
  const TB = state.tab || (state.tab = { key: '', step: 0, res: null });
  const usesAlet = v.alet, usesDeon = v.deon;
  const dIdx = usesAlet && usesDeon ? 1 : 0, nA = usesAlet && usesDeon ? 2 : 1;
  const k = v.frame + '|' + v.prem.map(show).join(',') + '|' + show(v.conc);
  if (TB.key !== k) {
    TB.key = k;
    try { TB.res = DBox.tableau(v.prem.map(f => toDB(f, dIdx)), toDB(v.conc, dIdx), FRAME_AX[v.frame] || {}, nA); TB.err = null; }
    catch (e) { TB.res = null; TB.err = e.message; }
    if (TB.res) { let n = 0; TB.res.lines.forEach(x => { if (x.kind === 'node' || x.kind === 'rel') x.no = ++n; }); TB.step = TB.res.lines.length; }
  }
  if (!TB.res) return `<div class="card">${esc(TB.err || 'No tableau.')}</div>`;
  const L = TB.res.lines, n = L.length, step = Math.max(1, Math.min(TB.step || n, n)), cur = L[step - 1];
  const showF = f => show(usesDeon && !usesAlet ? fromDBDeon(f) : fromDB(f, dIdx));
  const wn = w => 'w' + DBox.sub(w);
  const lineNo = i => (L[i - 1] && L[i - 1].no) || i;
  const refsTxt = r => r.map(lineNo).join(', ');
  const opOf = f => f.t === 'not' ? '¬' : { and: '∧', or: '∨', imp: '→', iff: '↔' }[f.t] || (f.t === 'box' ? (usesDeon && (!usesAlet || f.i === dIdx) ? 'O' : '□') : f.t === 'dia' ? (usesDeon && (!usesAlet || f.i === dIdx) ? 'P' : '◇') : '');
  const just = x => {
    if (x.kind === 'node') { if (x.rule === 'prem') return 'Premise'; if (x.rule === 'concl') return 'Assume false'; return opOf(L[x.refs[0] - 1].f) + ' ' + refsTxt(x.refs); }
    if (x.kind === 'rel') return x.rule === 'T' ? 'T' : x.rule === 'pi' ? opOf(L[x.refs[0] - 1].f) + ' ' + refsTxt(x.refs) : x.rule + ' ' + refsTxt(x.refs);
    if (x.kind === 'close') return '✕ ' + refsTxt(x.refs);
    return '';
  };
  const refset = new Set(cur.refs || []);
  const rows = L.slice(0, step).map((x, i) => {
    let body;
    if (x.kind === 'node') body = `<span class="ftxt"><span class="wt">${wn(x.w)}</span> ${x.s ? '⊨' : '⊭'} ${esc(showF(x.f))}</span>`;
    else if (x.kind === 'rel') body = `<span class="ftxt muted">${wn(x.w)} R${nA > 1 ? DBox.sub(x.i + 1) : ''} ${wn(x.v)}</span>`;
    else if (x.kind === 'branch') body = `<span class="ftxt" style="color:var(--accent)">Branch ${esc(x.label)}</span>`;
    else if (x.kind === 'close') body = `<span class="ftxt" style="color:var(--bad)">✕ closed</span>`;
    else body = `<span class="ftxt" style="color:var(--good)">${x.unfinished ? '… stopped' : '○ open'}</span>`;
    return `<div class="prow${i === step - 1 ? ' cur' : refset.has(i + 1) ? ' isref' : ''}"><span class="num">${x.no || ''}</span><div class="fcell">${'<span class="bar"></span>'.repeat(x.depth)}${body}</div><span class="just">${esc(just(x))}</span></div>`;
  }).join('');
  const F = f => `<span class="f">${esc(showF(f))}</span>`, truth = s => (s ? 'true' : 'false'), at = i => L[i - 1], ln = i => 'line ' + lineNo(i);
  let ex = '', title = '';
  if (cur.kind === 'branch') { const src = at(cur.refs[0]); title = 'Split'; ex = `${F(src.f)} being ${truth(src.s)} at ${wn(src.w)} (${ln(cur.refs[0])}) can happen in ${cur.of} ways, so the tableau splits. This is case ${cur.idx + 1}; every case must close for validity.`; }
  else if (cur.kind === 'close') { title = 'Branch closes'; ex = cur.bot ? '⊥ can’t be true anywhere, so this branch closes.' : `Contradiction at ${wn(cur.w)}: ${F(cur.f)} is both true and false (${cur.refs.map(ln).join(' and ')}).`; }
  else if (cur.kind === 'open') { title = 'Branch open'; ex = cur.unfinished ? 'The search stopped at its size limit before this branch finished.' : 'Nothing more applies and there is no contradiction, so this branch stays open: it describes a countermodel.'; }
  else if (cur.kind === 'rel') {
    title = cur.rule === 'pi' ? 'New world' : 'Frame rule ' + cur.rule;
    if (cur.rule === 'T') ex = `In ${v.frame} every world can access itself, so ${wn(cur.w)} sees ${wn(cur.w)}.`;
    else if (cur.rule === '4') ex = `Access is transitive in ${v.frame}: chained arrows give ${wn(cur.w)} sees ${wn(cur.v)}.`;
    else if (cur.rule === '5') ex = `Access is euclidean in ${v.frame}: two worlds seen from the same world see each other, so ${wn(cur.w)} sees ${wn(cur.v)}.`;
    else if (cur.rule === 'B') ex = `Access is symmetric, so ${wn(cur.w)} sees ${wn(cur.v)}.`;
    else if (cur.rule === 'D') ex = `In ${v.frame} every world sees at least one world. ${wn(cur.w)} saw none, so add ${wn(cur.v)}.`;
    else { const src = at(cur.refs[0]); ex = `${F(src.f)} is ${truth(src.s)} at ${wn(src.w)}, which needs some accessible world where ${F(src.f.a)} is ${truth(src.s)}. Introduce a new one, ${wn(cur.v)}.`; }
  } else {
    const r = cur.rule;
    if (r === 'prem') { title = 'Premise'; ex = `Suppose the premise ${F(cur.f)} is true at the actual world ${wn(0)}.`; }
    else if (r === 'concl') { title = 'Negated conclusion'; ex = `To test validity, suppose the conclusion ${F(cur.f)} is false at ${wn(0)}. If every branch then contradicts itself, the argument is valid.`; }
    else {
      const src = at(cur.refs[0]), f = src.f;
      if (r === 'nu') { title = 'Necessity rule'; const e = at(cur.refs[1]); ex = `${F(f)} is ${truth(src.s)} at ${wn(src.w)}, so ${F(f.a)} is ${truth(src.s)} at every world ${wn(src.w)} sees, including ${wn(e.v)} (${ln(cur.refs[1])}).`; }
      else if (r === 'piNode') { title = 'New world'; ex = `At the new world ${wn(cur.w)}, ${F(cur.f)} is ${truth(cur.s)}, as ${F(f)} being ${truth(src.s)} at ${wn(src.w)} requires.`; }
      else { title = 'Propositional rule'; ex = f.t === 'not' ? `${F(f)} is ${truth(src.s)} at ${wn(src.w)}, so ${F(f.a)} is ${truth(!src.s)} there.` : `${F(f)} is ${truth(src.s)} at ${wn(src.w)} (${ln(cur.refs[0])}), so ${F(cur.f)} is ${truth(cur.s)} there.`; }
    }
  }
  return `<div class="card"><p class="small" style="margin:0">${TB.res.closed ? `<b>Every branch closes</b>, so the argument is valid in ${esc(v.frame)}.` : `<b>A branch stays open</b>, so the argument is not valid in ${esc(v.frame)}. The open branch is the countermodel.`} ${nA > 1 ? 'R₁ is necessity (□◇), R₂ is obligation (O, P).' : ''}</p></div>
    <div class="proof">${rows}</div>
    <div class="ctrl"><button class="btn ghost small" data-tstep="first" ${step <= 1 ? 'disabled' : ''}>Start</button><button class="btn ghost small" data-tstep="prev" ${step <= 1 ? 'disabled' : ''} aria-label="Previous step">‹</button>
      <input type="range" min="1" max="${n}" value="${step}" id="tstep" aria-label="Tableau step"><button class="btn ghost small" data-tstep="next" ${step >= n ? 'disabled' : ''} aria-label="Next step">›</button><button class="btn ghost small" data-tstep="all" ${step >= n ? 'disabled' : ''}>All</button><span class="small muted">step ${step} of ${n}</span></div>
    <div class="explain"><b>Step ${step}: ${esc(title)}</b><p>${ex}</p></div>`;
}
function fromDBDeon(f) {
  const c = fromDBDeon;
  switch (f.t) {
    case 'atom': return { t: 'atom', n: f.p }; case 'bot': return { t: 'bot' }; case 'not': return { t: 'not', a: c(f.a) };
    case 'box': return f.as === 'F' ? { t: 'F', a: c(f.a.a) } : { t: 'O', a: c(f.a) };
    case 'dia': return { t: 'P', a: c(f.a) };
    default: return { t: f.t, a: c(f.a), b: c(f.b) };
  }
}

/* Fitch */
const toFitch = f => f.t === 'top' ? { t: 'not', a: { t: 'bot' } } : f.a ? { t: f.t, a: toFitch(f.a), b: f.b ? toFitch(f.b) : undefined } : f;
const FLOGICS = { classical: ['Classical', 'Every rule, including indirect proof (IP).'], intuitionistic: ['Intuitionistic', 'No indirect proof; ex falso (⊥E) allowed. A proof must construct what it claims.'], minimal: ['Minimal', 'Only introduction and elimination rules; ⊥ has no special power.'] };
function fitchHTML(v) {
  const F = state.fitch;
  const k = F.logic + '|' + v.prem.map(show).join(',') + '|' + show(v.conc);
  if (F.key !== k) {
    F.key = k;
    try { F.res = Fitch.proveSequent(v.prem.map(toFitch), toFitch(v.conc), F.logic); } catch (e) { F.res = { ok: false, err: e.message }; }
    F.step = F.res.ok ? F.res.lines.length : 0;
  }
  const seg = `<div class="row"><div class="seg">${Object.entries(FLOGICS).map(([k2, [n]]) => `<button data-logic="${k2}" class="${F.logic === k2 ? 'on' : ''}">${n}</button>`).join('')}</div><span class="muted small">${FLOGICS[F.logic][1]}</span></div>`;
  if (!F.res.ok) {
    let why;
    if (v.verdict === 'invalid') { const c = v.res.counter[0]; why = `<b>Not valid, so there’s nothing to prove.</b> With ${esc(v.res.atoms.map(x => x + ' = ' + (c[x] ? 'T' : 'F')).join(', '))} every premise is true and the conclusion false.`; }
    else if (F.logic !== 'classical') why = `<b>No ${F.logic} proof found.</b> It is classically valid but seems to need ${F.logic === 'minimal' ? 'ex falso or indirect proof' : 'indirect proof'}. Try Classical.`;
    else why = `<b>No proof found.</b> ${F.res.gaveUp ? 'The search ran out of steps.' : ''}`;
    return `<div class="card">${seg}<p style="margin:12px 0 0">${why}</p></div>`;
  }
  const lines = F.res.lines, n = lines.length, step = Math.max(1, Math.min(F.step || n, n)), cur = lines[step - 1];
  const refset = new Set(); cur.refs.forEach(r => { if (Array.isArray(r)) { for (let i = r[0]; i <= r[1]; i++) refset.add(i); } else refset.add(r); });
  const lastPrem = lines.reduce((m, L, i) => (L.rule === 'Premise' ? i : m), -1);
  const ruleLabel = r => (r === 'X' ? '⊥E' : r);
  const refText = refs => refs.map(r => (Array.isArray(r) ? (r[0] === r[1] ? r[0] : r[0] + '–' + r[1]) : r)).join(', ');
  const rows = lines.slice(0, step).map((L, i) => {
    const just = L.rule === 'Premise' || L.rule === 'Assumption' ? L.rule : ruleLabel(L.rule) + ' ' + refText(L.refs);
    return `<div class="prow${i === step - 1 ? ' cur' : refset.has(i + 1) ? ' isref' : ''}"><span class="num">${i + 1}</span><div class="fcell">${'<span class="bar"></span>'.repeat(L.depth + 1)}<span class="ftxt${L.rule === 'Assumption' || i === lastPrem ? ' line' : ''}">${esc(Fitch.str(L.f))}</span></div><span class="just">${esc(just)}</span></div>`;
  }).join('');
  const title = cur.rule === 'Premise' || cur.rule === 'Assumption' ? cur.rule : ruleLabel(cur.rule);
  return `<div class="card">${seg}<p class="small" style="margin:10px 0 0">Proved in ${n} lines. Step through it.</p></div>
    <div class="proof">${rows}</div>
    <div class="ctrl"><button class="btn ghost small" data-step="first" ${step <= 1 ? 'disabled' : ''}>Start</button><button class="btn ghost small" data-step="prev" ${step <= 1 ? 'disabled' : ''} aria-label="Previous line">‹</button>
      <input type="range" min="1" max="${n}" value="${step}" id="fstep" aria-label="Proof line"><button class="btn ghost small" data-step="next" ${step >= n ? 'disabled' : ''} aria-label="Next line">›</button><button class="btn ghost small" data-step="all" ${step >= n ? 'disabled' : ''}>All</button><span class="small muted">line ${step} of ${n}</span></div>
    <div class="explain"><b>Line ${step}: ${esc(title)}</b><p>${fitchExplain(cur, lines)}</p></div>`;
}
function fitchExplain(L, lines) {
  const F = f => `<span class="f">${esc(Fitch.str(f))}</span>`;
  const at = n => lines[n - 1].f, ln = n => `line ${n}`, rng = r => (r[0] === r[1] ? `line ${r[0]}` : `lines ${r[0]}–${r[1]}`), R = L.refs;
  switch (L.rule) {
    case 'Premise': return `A premise. We may use ${F(L.f)} from the start.`;
    case 'Assumption': {
      const T = L.target;
      switch (L.purpose) {
        case 'imp': return `Open a subproof by assuming ${F(L.f)}. If ${F(T)} follows inside it, →I gives the conditional.`;
        case 'not': return `Assume ${F(L.f)} and aim for a contradiction (⊥). Reaching ⊥ lets ¬I conclude ${F({ t: 'not', a: L.f })}.`;
        case 'iff1': return `First half of ↔I: assume ${F(L.f)} and show ${F(T)}.`;
        case 'iff2': return `Second half of ↔I: assume ${F(L.f)} and show ${F(T)}.`;
        case 'case1': return `∨E, first case: suppose the left disjunct of ${F(at(L.disj))}, ${F(L.f)}, and show ${F(T)}.`;
        case 'case2': return `∨E, second case: suppose the right disjunct, ${F(L.f)}, and show ${F(T)} again.`;
        case 'ip': return `Indirect proof: assume the opposite, ${F(L.f)}. If that leads to ⊥, IP gives ${F(L.f.a)}.`;
      } return 'Assumption.';
    }
    case '∧E': return `∧ elimination. ${F(at(R[0]))} (${ln(R[0])}) is a conjunction, so its part ${F(L.f)} holds.`;
    case '∧I': return `∧ introduction. We have ${F(at(R[0]))} (${ln(R[0])}) and ${F(at(R[1]))} (${ln(R[1])}), so both together.`;
    case '∨I': return `∨ introduction. ${F(at(R[0]))} holds (${ln(R[0])}), so any disjunction with it as one side holds.`;
    case '∨E': return `∨ elimination. From ${F(at(R[0]))} (${ln(R[0])}), both cases (${rng(R[1])} and ${rng(R[2])}) reach ${F(L.f)}, so it holds either way.`;
    case '→I': return `→ introduction. Assuming ${F(at(R[0][0]))} led to ${F(at(R[0][1]))} (${rng(R[0])}), so we close the subproof with ${F(L.f)}.`;
    case '→E': return `→ elimination (modus ponens). ${F(at(R[0]))} (${ln(R[0])}) and ${F(at(R[1]))} (${ln(R[1])}) give ${F(L.f)}.`;
    case '↔I': return `↔ introduction. Each side was derived from the other (${rng(R[0])} and ${rng(R[1])}).`;
    case '↔E': return `↔ elimination. ${F(at(R[0]))} (${ln(R[0])}) and one side, ${F(at(R[1]))} (${ln(R[1])}), give the other.`;
    case '¬I': return `¬ introduction. Assuming ${F(at(R[0][0]))} produced ⊥ (${rng(R[0])}), so the assumption is false.`;
    case '¬E': return `¬ elimination. ${F(at(R[0]))} (${ln(R[0])}) and ${F(at(R[1]))} (${ln(R[1])}) contradict each other: ⊥.`;
    case 'X': return `Ex falso (⊥E). ⊥ on ${ln(R[0])} lets us infer anything, here ${F(L.f)}. Minimal logic lacks this rule.`;
    case 'IP': return `Indirect proof. Assuming ${F(at(R[0][0]))} led to ⊥ (${rng(R[0])}), so ${F(L.f)}. This rule makes the logic classical.`;
    case 'R': return `Reiteration. Copy ${F(L.f)} from ${ln(R[0])} so this subproof can end on it.`;
  }
  return '';
}

/* ---------- Probability ---------- */
function strengthHTML(v) {
  const atoms = v.res.atoms;
  if (atoms.length > 12) return `<div class="card">Too many sentence letters (${atoms.length}) to weigh every case.</div>`;
  atoms.forEach(x => { if (state.probs[x] == null) state.probs[x] = 0.5; });
  return `<div class="card"><h2>How strongly do the premises support it?</h2>
    <p class="muted small" style="margin:4px 0 12px">Set how likely each basic sentence is (treated as independent). The app weighs every row of the truth table to find the chance the conclusion is true <i>given</i> the premises. A valid argument always scores 100%; an invalid one can still be strong or weak.</p>
    <div class="sliders">${atoms.map(x => `<div class="slider"><label for="pr-${esc(x)}"><b class="mono">${esc(x)}</b> ${esc(v.D.atoms[x] || '')}</label><output id="po-${esc(x)}">${Math.round(state.probs[x] * 100)}%</output><input type="range" id="pr-${esc(x)}" data-prob="${esc(x)}" min="0" max="100" value="${Math.round(state.probs[x] * 100)}"></div>`).join('')}</div></div>
    <div class="card" id="strengthOut"></div>`;
}
function updateStrength() {
  const v = logicView(), box = $('#strengthOut'); if (!box || !v) return;
  const atoms = v.res.atoms, n = atoms.length;
  let pp = 0, pc = 0, both = 0;
  for (let m = 0; m < (1 << n); m++) {
    const val = rowVal(atoms, m);
    let w = 1; atoms.forEach(x => { w *= val[x] ? state.probs[x] : 1 - state.probs[x]; });
    const allP = v.prem.every(p => evalPL(p, val)), c = evalPL(v.conc, val);
    if (allP) pp += w; if (c) pc += w; if (allP && c) both += w;
  }
  const s = pp > 0 ? both / pp : NaN;
  const pct = x => (isNaN(x) ? '—' : (x * 100).toFixed(x > 0.995 || x < 0.005 ? 1 : 0) + '%');
  const word = isNaN(s) ? 'The premises can’t all be true together.' : v.verdict === 'valid' ? 'Valid: true premises guarantee the conclusion.' : s >= 0.9 ? 'Strong, but not valid.' : s >= 0.6 ? 'Moderate support.' : s > 0.4 ? 'The premises barely move it.' : 'Weak: the conclusion is more likely false.';
  box.innerHTML = `<div class="spread"><div><div class="small muted">P(conclusion | premises)</div><div class="big">${pct(s)}</div></div><div style="flex:1;min-width:160px;max-width:360px"><div class="meter"><div style="width:${isNaN(s) ? 0 : s * 100}%"></div></div><p class="small" style="margin:6px 0 0">${word}</p></div></div>
    <div class="stats" style="margin-top:12px"><div class="stat"><div class="k">P(all premises)</div><div class="v">${pct(pp)}</div></div><div class="stat"><div class="k">P(conclusion)</div><div class="v">${pct(pc)}</div></div><div class="stat"><div class="k">change from premises</div><div class="v">${isNaN(s) ? '—' : (s - pc >= 0 ? '+' : '') + Math.round((s - pc) * 100) + ' pts'}</div></div></div>`;
}

function probWorkbench() {
  const lens = state.lens.prob;
  const tabs = `<div class="tabs" role="tablist">${[['bayes', 'Bayes and base rates'], ['strength', 'Argument strength'], ['conj', 'Conjunction']].map(([k, n]) => `<button role="tab" aria-selected="${lens === k}" class="${lens === k ? 'on' : ''}" data-plens="${k}">${n}</button>`).join('')}</div>`;
  if (lens === 'strength') { const v = logicView(); return tabs + (v ? strengthHTML(v) : needArg()); }
  if (lens === 'conj') {
    const c = state.conj;
    return tabs + `<div class="card"><h2>Can a more detailed story be more likely?</h2><p class="muted small" style="margin:4px 0 12px">No: P(A and B) = P(A) × P(B given A), which can never exceed P(A). Move the sliders and the second bar never passes the first.</p>
      <div class="sliders"><div class="slider"><label for="cj-a">P(${esc(c.A)})</label><output id="cjo-a"></output><input type="range" id="cj-a" data-conj="a" min="0" max="100" value="${Math.round(c.a * 100)}"></div>
      <div class="slider"><label for="cj-ba">P(${esc(c.B)}, given that)</label><output id="cjo-ba"></output><input type="range" id="cj-ba" data-conj="ba" min="0" max="100" value="${Math.round(c.ba * 100)}"></div></div></div><div class="card" id="probOut"></div>`;
  }
  const b = state.bayes;
  const presets = Object.entries(BAYES_PRESETS).map(([k, p]) => `<button class="chip ${b.preset === k ? 'on' : ''}" data-preset="${k}">${esc(p.label)}</button>`).join('');
  const logS = (x, id, field, label) => `<div class="slider"><label for="${id}">${label}</label><output id="${id}-o"></output><input type="range" id="${id}" data-bayes="${field}" data-log="1" min="0" max="600" value="${Math.round((Math.log10(Math.max(x, 1e-6)) + 6) * 100)}"></div>`;
  return tabs + `<div class="card"><div class="chips" style="margin-bottom:12px">${presets}</div>
    <h2>${esc(b.q)}</h2>
    <div class="sliders" style="margin-top:12px">
      ${logS(b.prior, 'by-prior', 'prior', `Base rate: how common it is to begin with, P(${esc(b.H)})`)}
      <div class="slider"><label for="by-sens">If it’s true, chance of the evidence: P(${esc(b.E)} | ${esc(b.H)})</label><output id="by-sens-o"></output><input type="range" id="by-sens" data-bayes="sens" min="0" max="1000" value="${Math.round(b.sens * 1000)}"></div>
      ${logS(b.fpr, 'by-fpr', 'fpr', `If it’s false, chance of the evidence anyway: P(${esc(b.E)} | not)`)}
    </div></div><div class="card" id="probOut"></div>`;
}
const fmtP = x => { if (x === 0) return '0%'; if (x >= 0.1) return (x * 100).toFixed(x > 0.999 ? 2 : 1).replace(/\.0$/, '') + '%'; if (x >= 0.001) return (x * 100).toFixed(2) + '%'; return '1 in ' + Math.round(1 / x).toLocaleString('en-GB'); };
function updateProb() {
  const box = $('#probOut');
  if (state.section === 'prove' && state.lens.prob === 'strength') { updateStrength(); return; }
  if (state.section === 'prove' && state.lens.prob === 'conj' && box) {
    const c = state.conj, ab = c.a * c.ba;
    $('#cjo-a').textContent = Math.round(c.a * 100) + '%'; $('#cjo-ba').textContent = Math.round(c.ba * 100) + '%';
    box.innerHTML = `<div class="res"><div>${esc(c.A)}</div><div class="meter"><div style="width:${c.a * 100}%"></div></div><div class="small muted">${fmtP(c.a)}</div>
      <div style="margin-top:8px">${esc(c.A)} <b>and</b> ${esc(c.B).replace(/^Linda is /, 'is ')}</div><div class="meter"><div style="width:${ab * 100}%;background:var(--warn)"></div></div><div class="small muted">${fmtP(ab)}</div></div>
      <p class="small" style="margin:10px 0 0">Adding detail can only keep the probability the same or shrink it. When the detailed version <i>feels</i> more likely, that’s the representativeness heuristic at work.</p>`;
    return;
  }
  const b = state.bayes;
  const pe = b.sens * b.prior + b.fpr * (1 - b.prior), post = pe > 0 ? b.sens * b.prior / pe : 0;
  const tree = $('#probTree'); if (tree) tree.innerHTML = bayesTree(b, pe, post);
  if (!$('#by-prior-o')) return;
  $('#by-prior-o').textContent = fmtP(b.prior); $('#by-sens-o').textContent = fmtP(b.sens); $('#by-fpr-o').textContent = fmtP(b.fpr);
  const N = b.prior >= 0.01 ? 1000 : b.prior >= 0.0001 ? 100000 : 10000000;
  const tp = b.sens * b.prior * N, fp = b.fpr * (1 - b.prior) * N, have = b.prior * N;
  const r = x => (x < 10 ? (Math.round(x * 10) / 10).toLocaleString('en-GB') : Math.round(x).toLocaleString('en-GB'));
  const lr = b.fpr > 0 ? b.sens / b.fpr : Infinity;
  let dots = '';
  const D = 1000, dt = Math.round(b.sens * b.prior * D), df = Math.round(b.fpr * (1 - b.prior) * D), dn = Math.round(b.prior * D) - dt;
  if (dt + df >= 1 && dt + df <= D) {
    const cls = []; for (let i = 0; i < dt; i++) cls.push('tp'); for (let i = 0; i < Math.max(0, dn); i++) cls.push('fn'); for (let i = 0; i < df; i++) cls.push('fp');
    while (cls.length < D) cls.push('');
    dots = `<h3>1,000 ${esc(b.pop)}</h3><div class="dots" role="img" aria-label="${dt} true positives and ${df} false positives out of 1000">${cls.map(c => `<i class="${c}"></i>`).join('')}</div>
      <div class="legend"><span><i style="background:var(--accent)"></i>${esc(b.Hp)} and ${esc(b.Ep)}</span><span><i style="background:var(--warn)"></i>${esc(b.Ep)} but don’t</span><span><i style="background:var(--shade)"></i>${esc(b.Hp)}, missed</span></div>`;
  }
  box.innerHTML = `<div class="spread"><div><div class="small muted">P(${esc(b.H)} | ${esc(b.E)})</div><div class="big">${fmtP(post)}</div></div><div style="flex:1;min-width:160px;max-width:360px"><div class="meter"><div style="width:${post * 100}%"></div></div></div></div>
    <p style="margin:12px 0 0">Out of <b>${N.toLocaleString('en-GB')}</b> ${esc(b.pop)}, about <b>${r(have)}</b> ${esc(b.Hp)}, and <b>${r(tp)}</b> of those ${esc(b.Ep)}. Of the other ${r(N - have)}, about <b>${r(fp)}</b> ${esc(b.Ep)} anyway. So of all the ${esc(b.pop)} that ${esc(b.Ep)}, only ${r(tp)} in ${r(tp + fp)} ${esc(b.Hp)}.</p>
    <div class="stats" style="margin-top:12px"><div class="stat"><div class="k">prior</div><div class="v">${fmtP(b.prior)}</div></div><div class="stat"><div class="k">P(evidence)</div><div class="v">${fmtP(pe)}</div></div><div class="stat"><div class="k">likelihood ratio</div><div class="v">${isFinite(lr) ? (lr >= 100 ? Math.round(lr).toLocaleString('en-GB') : lr.toFixed(1)) : '∞'}</div></div></div>
    ${dots}
    <p class="small muted" style="margin:10px 0 0">Bayes: P(H | E) = P(E | H) × P(H) ÷ P(E). Ignoring P(H) is <button class="chip" data-fallink="Base-rate neglect">base-rate neglect</button>.</p>`;
}
function bayesTree(b, pe, post) {
  const W = 640, H = 300, x0 = 30, x1 = 230, x2 = 430;
  const node = (x, y, t) => `<circle cx="${x}" cy="${y}" r="5" fill="var(--ink)"/>${t ? `<text x="${x + 10}" y="${y + 4}" font-size="14" fill="var(--ink)">${esc(t)}</text>` : ''}`;
  const edge = (xa, ya, xb, yb, p) => `<line x1="${xa}" y1="${ya}" x2="${xb}" y2="${yb}" stroke="var(--muted)" stroke-width="1.6"/><text x="${(xa + xb) / 2 - 8}" y="${(ya + yb) / 2 - 6}" font-size="13" fill="var(--accent)" font-family="JetBrains Mono, monospace">${fmtP(p)}</text>`;
  const ys = [40, 110, 190, 260];
  const leaves = [['E', b.sens * b.prior, true], ['not E', (1 - b.sens) * b.prior], ['E', b.fpr * (1 - b.prior), true], ['not E', (1 - b.fpr) * (1 - b.prior)]];
  return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Probability tree">
    ${edge(x0, 150, x1, 75, b.prior)}${edge(x0, 150, x1, 225, 1 - b.prior)}
    ${edge(x1, 75, x2, ys[0], b.sens)}${edge(x1, 75, x2, ys[1], 1 - b.sens)}${edge(x1, 225, x2, ys[2], b.fpr)}${edge(x1, 225, x2, ys[3], 1 - b.fpr)}
    ${node(x0, 150, '')}${node(x1, 75, b.H)}${node(x1, 225, 'not')}
    ${leaves.map(([t, p, hi], i) => `${node(x2, ys[i], '')}<text x="${x2 + 12}" y="${ys[i] + 4}" font-size="14" fill="${hi ? 'var(--accent-ink)' : 'var(--muted)'}" font-weight="${hi ? 600 : 400}">${t === 'E' ? esc(b.E) : 'not'}: ${fmtP(p)}</text>`).join('')}
  </svg>`;
}

/* ---------- Diagram ---------- */
function mainDiagram() {
  const a = state.analysis;
  if (state.sys === 'sets') return SetLab.diagram();
  if (state.sys === 'hol') return holDiagram();
  if (state.sys === 'prob') {
    const b = state.bayes;
    return `<div class="card"><h2>Probability tree</h2><p class="muted small" style="margin:4px 0 0">Each path multiplies along its branches. The highlighted leaves are all the ${esc(b.pop)} that ${esc(b.Ep)}; Bayes asks what share of them came down the top branch. Change the numbers in Prove.</p><div class="fig" id="probTree" style="min-height:300px;margin-top:10px"></div></div>`;
  }
  if (!a) return needArg();
  const v = logicView();
  if (v.key === 'pl') {
    const atoms = v.res.atoms;
    if (atoms.length > 3) return `<div class="card"><h2>Too many letters to draw</h2><p>Venn diagrams work for up to three sentence letters; this argument has ${atoms.length}. The truth table in Prove shows the same information.</p></div>`;
    const fs = v.prem.map((f, i) => ['P' + (i + 1), f]).concat([['∴', v.conc]]);
    return `<div class="card"><h2>Formulas as regions</h2><p class="muted small" style="margin:4px 0 0">Each circle is the set of situations where a letter is true. A formula is true in the shaded region, so ∧ is overlap (∩), ∨ is union (∪) and ¬ is the outside. The argument is valid when the region where all premises hold sits inside the conclusion’s region.</p></div>
      <div class="lib">${fs.map(([l, f], i) => `<div class="item"><div class="spread"><b>${l}</b><span class="mono">${esc(show(f))}</span></div><canvas class="plvenn" data-i="${i}" width="720" height="520" aria-label="Venn diagram of ${esc(show(f))}"></canvas></div>`).join('')}
      <div class="item" style="grid-column:1/-1"><div class="spread"><b>All premises together</b>${verdictBadge(v.verdict)}</div><canvas class="plvenn" data-i="all" width="720" height="520" aria-label="Premises together"></canvas><p class="small muted" style="margin:0">Shaded: every premise true. <span style="color:var(--bad)">Red</span>: premises true but conclusion false (a counterexample). No red means valid.</p></div></div>`;
  }
  if (v.key === 'syl') return v.applicable ? `<div class="card"><h2>Venn diagram</h2>${vennHTML(v).html}</div>` : `<div class="card">${esc(v.res.reason || '')}</div>`;
  if (v.key === 'modal') {
    const r = v.res;
    return `<div class="card"><h3 style="margin-top:0">FRAME</h3>${framesHTML(v)}${r.verdict === 'invalid' ? `<h2>Kripke countermodel</h2>${kripkeSVG(r.model, v)}` : `<p>${r.verdict === 'valid' ? 'Valid in ' + esc(r.frame) + ': there’s no countermodel to draw. Try a weaker frame such as K.' : esc(r.reason || 'Undetermined.')}</p>`}</div>`;
  }
  const r = v.res;
  if (r.verdict !== 'invalid') return `<div class="card"><h2>No countermodel</h2><p>${r.verdict === 'valid' ? 'Every model that makes the premises true makes the conclusion true, so there is nothing to draw.' : 'None found within the search limits.'}</p></div>`;
  const M = r.model, preds = Object.keys(M.ext).filter(p => M.ext[p].arity <= 1);
  if (!preds.length) return `<div class="card"><h2>Countermodel</h2>${folValidityHTML(v)}</div>`;
  return `<div class="card"><h2>Countermodel</h2><p class="muted small" style="margin:4px 0 10px">A small world of objects where every premise is true and the conclusion false.</p>
    <div class="tt-wrap"><table class="tt"><thead><tr><th>object</th>${preds.map(p => `<th>${esc(p)}</th>`).join('')}</tr></thead><tbody>
    ${M.domain.map(d => `<tr><td>${esc(d)}${Object.entries(M.consts).filter(([, x]) => String(x) === String(d)).map(([c]) => ' = ' + esc(c)).join('')}</td>${preds.map(p => { const has = M.ext[p].tuples.includes(String(d)); return `<td class="${has ? 't' : 'f'}">${has ? '✓' : '·'}</td>`; }).join('')}</tr>`).join('')}
    </tbody></table></div>${folValidityHTML(v)}</div>`;
}
function drawPLVenns(v) {
  const atoms = v.res.atoms, n = atoms.length;
  const css = getComputedStyle(document.documentElement);
  const col = k => css.getPropertyValue(k).trim();
  const ink = col('--ink'), shade = col('--shade'), card = col('--card'), bad = col('--bad'), muted = col('--muted');
  const hex = h => { const x = h.replace('#', ''); return [parseInt(x.slice(0, 2), 16), parseInt(x.slice(2, 4), 16), parseInt(x.slice(4, 6), 16)]; };
  const sc = hex(shade), bc = hex(bad);
  const C = n === 1 ? [[360, 270]] : n === 2 ? [[290, 270], [430, 270]] : [[290, 215], [430, 215], [360, 335]];
  const R = n === 3 ? 135 : 160;
  document.querySelectorAll('canvas.plvenn').forEach(cv => {
    const ctx = cv.getContext('2d'), W = cv.width, H = cv.height;
    ctx.fillStyle = card; ctx.fillRect(0, 0, W, H);
    const which = cv.dataset.i;
    const f = which === 'all' ? null : (which == v.prem.length ? v.conc : v.prem[+which]);
    const img = ctx.getImageData(0, 0, W, H);
    for (let y = 21; y < H - 21; y++) for (let x = 21; x < W - 21; x++) {
      const val = {}; atoms.forEach((a, k) => { val[a] = (x - C[k][0]) ** 2 + (y - C[k][1]) ** 2 <= R * R; });
      let c = null;
      if (f) { if (evalPL(f, val)) c = sc; }
      else if (v.prem.every(p => evalPL(p, val))) c = evalPL(v.conc, val) ? sc : bc;
      if (c) { const i = (y * W + x) * 4; img.data[i] = c[0]; img.data[i + 1] = c[1]; img.data[i + 2] = c[2]; img.data[i + 3] = 255; }
    }
    ctx.putImageData(img, 0, 0);
    ctx.strokeStyle = muted; ctx.lineWidth = 2; ctx.strokeRect(20, 20, W - 40, H - 40);
    ctx.strokeStyle = ink; ctx.lineWidth = 3;
    C.forEach(([x, y]) => { ctx.beginPath(); ctx.arc(x, y, R, 0, Math.PI * 2); ctx.stroke(); });
    ctx.fillStyle = ink; ctx.font = '600 30px "JetBrains Mono", monospace'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    const lp = n === 1 ? [[360, 70]] : n === 2 ? [[200, 70], [520, 70]] : [[160, 80], [560, 80], [360, 500]];
    atoms.forEach((a, k) => ctx.fillText(a, lp[k][0], lp[k][1]));
  });
}

/* ---------- Fallacies ---------- */
const FAL_CATS = [['formal', 'Formal'], ['informal', 'Informal'], ['probability', 'Probability'], ['biases', 'Cognitive biases'], ['rhetoric', 'Rhetoric']];
function mainFallacies() {
  const mine = state.analysis ? fallaciesFor(state.analysis) : [];
  return `<div class="card"><h2>How not to reason</h2><p class="muted small" style="margin:4px 0 10px">Formal fallacies are errors of logical form, which Prove can show with a counterexample. Informal fallacies, probability mistakes and biases are errors of content and judgement. Rhetoric is how arguments persuade, sound or not.</p>
    ${mine.length ? `<div class="callout warn" style="margin-bottom:10px"><div class="lab">YOUR ARGUMENT</div><p>${mine.map(f => esc(f.name)).join(', ')}</p></div>` : ''}
    <div class="row"><div class="seg">${FAL_CATS.map(([k, n]) => `<button data-falcat="${k}" class="${state.fal.cat === k ? 'on' : ''}">${n}</button>`).join('')}</div></div>
    <input type="search" id="falq" placeholder="Search fallacies, biases, rhetoric" value="${esc(state.fal.q)}" style="margin-top:10px" aria-label="Search"></div>
    <div class="lib" id="falList"></div>`;
}
function falItems() {
  const q = state.fal.q.trim().toLowerCase();
  let items;
  if (q) items = [...formalFallacies(), ...['informal', 'probability', 'biases', 'rhetoric'].flatMap(c => LS_REASON[c].map(x => ({ ...x, cat: c })))];
  else if (state.fal.cat === 'formal') items = formalFallacies();
  else items = LS_REASON[state.fal.cat].map(x => ({ ...x, cat: state.fal.cat }));
  if (q) items = items.filter(x => JSON.stringify(x).toLowerCase().includes(q));
  return items;
}
function formalFallacies() { return LS_LEARN.items.filter(i => i.kind === 'fallacies').map(i => ({ ...i, cat: 'formal' })); }
const CAT_LABEL = { formal: 'Formal', informal: 'Informal', probability: 'Probability', biases: 'Cognitive bias', rhetoric: 'Rhetoric' };
function updateFal() {
  const box = $('#falList'); if (!box) return;
  const items = falItems();
  box.innerHTML = items.length ? items.map(itemHTML).join('') : '<div class="empty">Nothing matches that search.</div>';
}
function itemHTML(i) {
  const tag = i.cat ? CAT_LABEL[i.cat] + (i.sys ? ' · ' + sysName(i.sys) : '') : sysName(i.sys);
  const checkable = i.fm && /⊢/.test(i.fm);
  const acts = [];
  if (checkable) acts.push(`<button class="btn ghost small" data-load="${esc(i.fm)}">Check it</button>`);
  if (i.demo) acts.push(`<button class="btn ghost small" data-demo="${esc(i.demo)}">${i.demo.startsWith('bayes') ? 'Work it out' : 'Try it'}</button>`);
  if (i.sep) acts.push(`<a class="small" href="https://plato.stanford.edu/entries/${esc(i.sep)}/" target="_blank" rel="noopener">Read: ${esc(LS_LEARN.sepNames[i.sep] || i.sep)} (SEP)</a>`);
  return `<article class="item"><span class="tag">${esc(tag)}</span><h4>${i.hFm === false ? `<span class="mono">${esc(i.h)}</span>` : esc(i.h)}</h4>
    ${i.fm && i.hFm !== false ? `<div class="fm">${esc(i.fm)}</div>` : ''}
    ${(Array.isArray(i.p) ? i.p : i.p ? [i.p] : []).map(t => `<p>${esc(t)}</p>`).join('')}
    ${i.ex ? `<p class="ex">${esc(i.ex)}</p>` : ''}
    ${i.pair ? `<dl>${i.pair.map(([k, x]) => `<dt>${esc(k)}</dt><dd class="mono">${esc(x)}</dd>`).join('')}</dl>` : ''}
    ${i.rows ? `<dl>${i.rows.filter(r => r && r[1]).map(([k, x]) => `<dt>${esc(k)}</dt><dd>${esc(x)}</dd>`).join('')}</dl>` : ''}
    ${i.spot ? `<p class="spot"><b>Spot it:</b> ${esc(i.spot)}</p>` : ''}
    ${acts.length ? `<div class="acts">${acts.join('')}</div>` : ''}</article>`;
}

/* ---------- Learn ---------- */
const KINDS = [['glossary', 'Glossary'], ['ambiguity', 'Ambiguity'], ['wellformed', 'Well-formed'], ['standard', 'Standard form']];
const READING = [
  ['Stanford Encyclopedia of Philosophy', 'https://plato.stanford.edu/', 'Free, peer-reviewed entries on every area of logic.'],
  ['forall x: Calgary', 'https://forallx.openlogicproject.org/', 'A free textbook covering propositional, first-order and modal logic with Fitch proofs.'],
  ['Open Logic Project', 'https://openlogicproject.org/', 'Open-source texts on set theory, computability and more advanced logic.'],
  ['Internet Encyclopedia of Philosophy: Fallacies', 'https://iep.utm.edu/fallacy/', 'A long, careful catalogue of fallacies.'],
  ['Seeing Theory', 'https://seeing-theory.brown.edu/', 'Visual, interactive introduction to probability and statistics.'],
];
function mainLearn() {
  const L = state.lib;
  return `<div class="card"><h2>Learn</h2>
    <div class="chips" style="margin-top:8px">${[['all', 'All systems'], ...LOGIC.map(k => [k, sysName(k)]), ['sets', 'Sets']].map(([k, n]) => `<button class="chip ${L.sys === k ? 'on' : ''}" data-libsys="${k}">${n}</button>`).join('')}</div>
    <div class="row" style="margin-top:10px"><div class="seg">${KINDS.map(([k, n]) => `<button data-libkind="${k}" class="${L.kind === k ? 'on' : ''}">${n}</button>`).join('')}</div></div>
    <input type="search" id="libq" placeholder="Search terms" value="${esc(L.q)}" style="margin-top:10px" aria-label="Search terms"></div>
    <div class="lib" id="libList"></div>
    <div class="card"><h3 style="margin-top:0">FURTHER READING</h3><div class="res">${READING.map(([t, u, d]) => `<div><a href="${u}" target="_blank" rel="noopener">${esc(t)}</a> <span class="muted">— ${esc(d)}</span></div>`).join('')}</div></div>`;
}
function updateLib() {
  const box = $('#libList'); if (!box) return;
  const L = state.lib, q = L.q.trim().toLowerCase();
  let items = LS_LEARN.items.filter(i => i.kind !== 'fallacies' && (L.sys === 'all' || i.sys === L.sys));
  if (q) items = items.filter(i => JSON.stringify(i).toLowerCase().includes(q)); else items = items.filter(i => i.kind === L.kind);
  box.innerHTML = items.length ? items.map(itemHTML).join('') : `<div class="empty">${q ? 'Nothing matches that search.' : 'No entries of this kind for this system yet.'}</div>`;
}

/* ---------- Notes ---------- */
function mainNotes() { return Notes.html(); }

/* ---------- events ---------- */
function loadText(t) { $('#arg').value = t; analyse(); }
function go(section, sys) { if (sys) { state.sys = sys; store.set('sys', sys); } if (section) { state.section = section; store.set('section', section); } render(); $('#main').scrollTop = 0; }
function bind() {
  document.addEventListener('click', e => {
    const t = e.target.closest('button'); if (!t) return;
    const d = t.dataset;
    if (d.sys) { state.sys = d.sys; store.set('sys', d.sys); render(); }
    else if (d.sec) go(d.sec);
    else if (d.ex !== undefined) loadText(EXAMPLES[+d.ex].text);
    else if (d.saved !== undefined) loadText(state.saved[+d.saved].text);
    else if (t.id === 'go') analyse();
    else if (t.id === 'save') {
      const text = $('#arg').value.trim(); if (!text) return;
      const label = text.replace(/\s+/g, ' ').slice(0, 22) + (text.length > 22 ? '…' : '');
      state.saved = [{ label, text }, ...state.saved.filter(s => s.text !== text)].slice(0, 12);
      store.set('saved', JSON.stringify(state.saved)); renderChrome();
    }
    else if (t.id === 'tonotes') {
      const b = Notes.argumentBlock(); if (!b) return;
      Notes.send(b); t.textContent = 'Sent ✓'; setTimeout(() => { t.textContent = 'Send to notes'; }, 1400);
      if (state.section === 'notes') render();
    }
    else if (d.lens) { state.lens.pl = d.lens; render(); }
    else if (d.plens) { state.lens.prob = d.plens; render(); }
    else if (d.flens) { state.lens.fol = d.flens; render(); }
    else if (d.mlens) { state.lens.modal = d.mlens; render(); }
    else if (d.tstep) { const T = state.tab, n = T.res ? T.res.lines.length : 1; T.step = { first: 1, prev: Math.max(1, T.step - 1), next: Math.min(n, T.step + 1), all: n }[d.tstep]; render(); }
    else if (d.logic) { state.fitch.logic = d.logic; state.fitch.key = ''; render(); }
    else if (d.step) {
      const F = state.fitch, n = F.res && F.res.ok ? F.res.lines.length : 1;
      F.step = { first: 1, prev: Math.max(1, F.step - 1), next: Math.min(n, F.step + 1), all: n }[d.step]; render();
    }
    else if (d.frame) { state.frame = d.frame; runChecks(false); render(); }
    else if (d.must) { state.mustMode = d.must; store.set('must', d.must); if (state.master && state.master.source === 'builtin') { state.master = builtinMaster(state.analysedText); runChecks(false); render(); } }
    else if (t.id === 'edit-toggle') { state.editOpen = !state.editOpen; render(); }
    else if (d.ins) { const ta = $('#edit-text'); const s = ta.selectionStart, en = ta.selectionEnd; ta.setRangeText(d.ins, s, en, 'end'); ta.focus(); }
    else if (t.id === 'apply-edit') {
      try { state.master = textToMaster($('#edit-text').value, state.master); state.master.best = null; runChecks(true); render(); }
      catch (err) { $('#edit-err').textContent = err.message; }
    }
    else if (d.addMiss !== undefined) {
      const set = state.analysis.views.pl.missing[+d.addMiss], added = state.analysis.views.pl.added, m = state.master;
      const dictAtoms = { ...m.dict.atoms };
      set.forEach(f => info([f]).atoms.forEach(x => { if (!dictAtoms[x] && state.analysis.views.pl.D.atoms[x] && !added.find(y => y.n === x)) dictAtoms[x] = state.analysis.views.pl.D.atoms[x]; }));
      state.master = { ...m, dict: { ...m.dict, atoms: dictAtoms }, premises: [...m.premises, ...set.map(f => ({ src: '(added assumption)', f: substituteBack(f, added) }))] };
      runChecks(false); render();
    }
    else if (d.preset) { Object.assign(state.bayes, BAYES_PRESETS[d.preset], { preset: d.preset }); render(); }
    else if (d.falcat) { state.fal.cat = d.falcat; state.fal.q = ''; render(); }
    else if (d.fallink) { state.fal.q = d.fallink; go('fallacies'); }
    else if (d.libsys) { state.lib.sys = d.libsys; render(); }
    else if (d.libkind) { state.lib.kind = d.libkind; state.lib.q = ''; render(); }
    else if (d.load) { state.sys = 'pl'; loadText(d.load); if (state.analysis && state.analysis.best === 'pl') state.lens.pl = /⊢ /.test(d.load.trim().slice(0, 2)) || d.load.trim().startsWith('⊢') ? 'fitch' : state.lens.pl; go('prove'); }
    else if (d.demo) {
      const [k, rest] = [d.demo.slice(0, d.demo.indexOf(':')), d.demo.slice(d.demo.indexOf(':') + 1)];
      if (k === 'arg') { loadText(rest); go('translate'); }
      else if (rest === 'conj') { state.lens.prob = 'conj'; go('prove', 'prob'); }
      else { Object.assign(state.bayes, BAYES_PRESETS[rest], { preset: rest }); state.lens.prob = 'bayes'; go('prove', 'prob'); }
    }
    else if (t.id === 'copynotes') {
      const msg = $('#notesmsg');
      try { navigator.clipboard.writeText(state.notes).then(() => { msg.textContent = 'Copied.'; }, () => { msg.textContent = 'Copy isn’t allowed here; select the text instead.'; }); } catch (err) { msg.textContent = 'Copy isn’t allowed here; select the text instead.'; }
    }
  });
  document.addEventListener('input', e => {
    const t = e.target, d = t.dataset;
    if (d.prob) { state.probs[d.prob] = +t.value / 100; const o = document.getElementById('po-' + d.prob); if (o) o.textContent = t.value + '%'; updateStrength(); }
    else if (d.bayes) { state.bayes[d.bayes] = d.log ? Math.pow(10, +t.value / 100 - 6) : +t.value / 1000; state.bayes.preset = ''; updateProb(); }
    else if (d.conj) { state.conj[d.conj] = +t.value / 100; updateProb(); }
    else if (t.id === 'libq') { state.lib.q = t.value; updateLib(); }
    else if (t.id === 'falq') { state.fal.q = t.value; updateFal(); }
    else if (t.id === 'notes') { state.notes = t.value; store.set('notes', t.value); }
  });
  document.addEventListener('change', e => { if (e.target.id === 'tstep') { state.tab.step = +e.target.value; render(); const s = $('#tstep'); if (s) s.focus(); return; } if (e.target.id === 'fstep') { state.fitch.step = +e.target.value; render(); const s = $('#fstep'); if (s) s.focus(); } });
  $('#arg').addEventListener('keydown', e => { if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) { e.preventDefault(); analyse(); } });
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => render());
  new MutationObserver(() => render()).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
}

function init() {
  $('#arg').value = state.text;
  bind();
  if (state.text) analyse(); else render();
  if ('serviceWorker' in navigator && location.protocol === 'https:' && !/claude|anthropic/.test(location.hostname)) navigator.serviceWorker.register('sw.js').catch(() => {});
}
window.addEventListener('DOMContentLoaded', init);
