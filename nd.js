/* ================= Logicstation — natural deduction for first-order and higher-order logic ================= */
const HOL_PRESETS = [
  ['Indiscernibles share properties', '∀X(Xa ↔ Xb), Fa ⊢ Fb'],
  ['Alice has some property', 'Fa ⊢ ∃X Xa'],
  ['Every property at once', '∀X Xa ⊢ Fa ∧ Ga'],
  ['Leibniz’s law, one way', '∀X(Xa → Xb) ⊢ ∀X(Xb → Xa)'],
  ['Telling apart ≠ the same (invalid)', '∃X(Xa ∧ ¬Xb) ⊢ ∀X(Xa → Xb)'],
  ['Something has every property (invalid)', '∀x∃X Xx ⊢ ∃X∀x Xx'],
];
const nd = {
  fol: { key: '', step: 0, res: null, logic: 'classical' },
  hol: { key: '', step: 0, res: null, logic: 'classical', text: store.get('hol', HOL_PRESETS[0][1]), model: null },
};

function parseSeq(text, mode) {
  const t = text.replace(/\|-/g, '⊢');
  const parts = t.split('⊢');
  if (parts.length > 2) throw new Error('Use only one ⊢.');
  const prem = parts.length === 2 ? splitTopLevel(parts[0]) : [];
  const conc = (parts.length === 2 ? parts[1] : parts[0]).trim();
  if (!conc) throw new Error('Add a conclusion after ⊢.');
  const P = s => { try { return LWB.parse(s, mode); } catch (e) { throw new Error(`“${s}”: ${e.message}`); } };
  return { prem: prem.map(P), conc: P(conc) };
}
function folSeqFromView(v) { return v.prem.map(show).join(', ') + (v.prem.length ? ' ' : '') + '⊢ ' + show(v.conc); }

function ndCompute(S, seqText, mode) {
  const k = S.logic + '|' + mode + '|' + seqText;
  if (S.key === k) return;
  S.key = k; S.err = null; S.res = null; S.model = null;
  try {
    const q = parseSeq(seqText, mode);
    S.seq = q;
    S.res = LWB.proveSequent(q.prem, q.conc, S.logic);
    if (!S.res.ok && S.logic === 'classical') S.model = LWB.findModel(q.prem, q.conc);
    S.step = S.res.ok ? S.res.lines.length : 0;
  } catch (e) { S.err = e.message; }
}
function ndLogicSeg(which, S) {
  return `<div class="row"><div class="seg">${Object.entries(FLOGICS).map(([k, [n]]) => `<button data-ndlogic="${which}:${k}" class="${S.logic === k ? 'on' : ''}">${n}</button>`).join('')}</div><span class="muted small">${FLOGICS[S.logic][1]}</span></div>`;
}
function ndProofHTML(which, S) {
  if (S.err) return `<div class="card"><span class="err">${esc(S.err)}</span></div>`;
  const seg = ndLogicSeg(which, S);
  if (!S.res.ok) {
    const m = S.model && S.model.model;
    return `<div class="card">${seg}<p style="margin:12px 0 0">${m ? '<b>Not valid, so there’s nothing to prove.</b> Here is a small world where the premises are true and the conclusion false:' : S.res.gaveUp ? '<b>No proof found:</b> the search ran out of steps.' : S.logic !== 'classical' ? `<b>No ${S.logic} proof found.</b> Try Classical.` : '<b>No proof found</b>, and no counterexample with up to three objects.'}</p>${m ? modelHTML(m) : ''}</div>`;
  }
  const lines = S.res.lines, n = lines.length, step = Math.max(1, Math.min(S.step || n, n)), cur = lines[step - 1];
  const refset = new Set(); cur.refs.forEach(r => { if (Array.isArray(r)) { for (let i = r[0]; i <= r[1]; i++) refset.add(i); } else refset.add(r); });
  const lastPrem = lines.reduce((m, L, i) => (L.rule === 'Premise' ? i : m), -1);
  const ruleLabel = r => (r === 'X' ? '⊥E' : r);
  const refText = refs => refs.map(r => (Array.isArray(r) ? (r[0] === r[1] ? r[0] : r[0] + '–' + r[1]) : r)).join(', ');
  const rows = lines.slice(0, step).map((L, i) => {
    const just = L.rule === 'Premise' || L.rule === 'Assumption' ? L.rule : ruleLabel(L.rule) + ' ' + refText(L.refs);
    const flag = L.rule === 'Assumption' && L.fresh ? `<span class="flag">${esc(L.fresh)}</span>` : '';
    return `<div class="prow${i === step - 1 ? ' cur' : refset.has(i + 1) ? ' isref' : ''}"><span class="num">${i + 1}</span><div class="fcell">${'<span class="bar"></span>'.repeat(L.depth + 1)}<span class="ftxt${L.rule === 'Assumption' || i === lastPrem ? ' line' : ''}">${flag}${esc(LWB.str(L.f))}</span></div><span class="just">${esc(just)}</span></div>`;
  }).join('');
  const title = cur.rule === 'Premise' || cur.rule === 'Assumption' ? cur.rule : ruleLabel(cur.rule);
  const F = f => `<span class="f">${esc(LWB.str(f))}</span>`;
  return `<div class="card">${seg}<p class="small" style="margin:10px 0 0">Proved in ${n} lines. Step through it.</p></div>
    <div class="proof">${rows}</div>
    <div class="ctrl"><button class="btn ghost small" data-ndstep="${which}:first" ${step <= 1 ? 'disabled' : ''}>Start</button><button class="btn ghost small" data-ndstep="${which}:prev" ${step <= 1 ? 'disabled' : ''} aria-label="Previous line">‹</button>
      <input type="range" min="1" max="${n}" value="${step}" data-ndrange="${which}" aria-label="Proof line"><button class="btn ghost small" data-ndstep="${which}:next" ${step >= n ? 'disabled' : ''} aria-label="Next line">›</button><button class="btn ghost small" data-ndstep="${which}:all" ${step >= n ? 'disabled' : ''}>All</button><span class="small muted">line ${step} of ${n}</span></div>
    <div class="explain"><b>Line ${step}: ${esc(title)}</b><p>${LWB.explainND(cur, lines, F)}</p></div>`;
}
function modelHTML(M) {
  const nm = i => String(i + 1);
  const rows = [];
  rows.push(`<div><b>Objects:</b> <span class="mono">{${[...Array(M.n).keys()].map(nm).join(', ')}}</span></div>`);
  const cs = Object.entries(M.cm); if (cs.length) rows.push(`<div><b>Names:</b> <span class="mono">${cs.map(([c, i]) => `${esc(c)} = ${nm(i)}`).join(', ')}</span></div>`);
  M.preds.forEach(([p, ar]) => {
    const bits = M.pm[p], tuples = [];
    const total = Math.pow(M.n, ar);
    for (let idx = 0; idx < total; idx++) if (((bits / Math.pow(2, idx)) | 0) % 2 === 1) { const t = []; let x = idx; for (let k = 0; k < ar; k++) { t.push(nm(x % M.n)); x = Math.floor(x / M.n); } tuples.push(ar > 1 ? '(' + t.join(', ') + ')' : t[0] || 'true'); }
    rows.push(`<div><b class="mono">${esc(p)}</b> ${ar === 0 ? (tuples.length ? 'is true' : 'is false') : `holds of <span class="mono">{${tuples.join(', ') || ''}}</span>`}</div>`);
  });
  return `<div class="res" style="margin-top:10px">${rows.join('')}</div>`;
}

/* first-order natural deduction lens */
function folNDHTML(v) {
  ndCompute(nd.fol, folSeqFromView(v), 'fol');
  return ndProofHTML('fol', nd.fol);
}

/* higher-order system */
function holTranslate() {
  return `<div class="card"><h2>Higher-order logic</h2><p class="muted small" style="margin:4px 0 10px">First-order logic quantifies over things (∀x). Higher-order logic can also quantify over properties (∀X): “every property Alice has, Bob has too”. Write predicates before names (<span class="mono">Fa</span>, <span class="mono">Lab</span>), lowercase variables for things and capitals X, Y for properties.</p>
    <div class="chips">${HOL_PRESETS.map(([n, s], i) => `<button class="chip ${nd.hol.text === s ? 'on' : ''}" data-holpre="${i}">${esc(n)}</button>`).join('')}</div>
    <div class="keypad">${['∀', '∃', 'X', 'Y', 'x', 'y', '¬', '∧', '∨', '→', '↔', '(', ')', ',', '⊢'].map(k => `<button data-holins="${esc(k)}">${esc(k)}</button>`).join('')}</div>
    <input type="text" id="holtext" class="mono" value="${esc(nd.hol.text)}" spellcheck="false" autocapitalize="off" autocorrect="off" aria-label="Higher-order argument">
    <div id="holOut" style="margin-top:10px"></div>
    ${state.analysis && state.analysis.info.quant ? `<div class="row" style="margin-top:10px"><button class="btn ghost small" data-holfrom="1">Use my argument’s first-order form</button></div>` : ''}
    <div class="row" style="margin-top:12px"><button class="btn small" data-sec="prove">Prove it</button></div></div>
    <div class="card"><h3 style="margin-top:0">WHY IT MATTERS</h3><ul class="plan"><li><b>Leibniz’s law:</b> a = b exactly when a and b share every property, ∀X(Xa ↔ Xb). That definition needs ∀X.</li><li><b>Induction:</b> “every property true of 0 and passed from n to n + 1 is true of every number” is one higher-order axiom, not an infinite list.</li><li><b>The cost:</b> with full (standard) semantics, no proof system can capture every higher-order truth, unlike first-order logic, which is complete. This app checks proofs, and looks for small counterexamples where properties range over all subsets.</li></ul>
    <p class="small" style="margin:8px 0 0"><a href="https://plato.stanford.edu/entries/logic-higher-order/" target="_blank" rel="noopener">Read: Second-order and Higher-order Logic (SEP)</a></p></div>`;
}
function holOutput() {
  const box = $('#holOut'); if (!box) return;
  try { const q = parseSeq(nd.hol.text, 'hol'); box.innerHTML = `<div class="card tight"><ul class="symlist">${q.prem.map((f, i) => `<li><span class="n">${i + 1}</span><span>${esc(LWB.str(f))}</span></li>`).join('')}<li><span class="n">∴</span><span>${esc(LWB.str(q.conc))}</span></li></ul></div>`; }
  catch (e) { box.innerHTML = `<span class="err">${esc(e.message)}</span>`; }
}
function holProve() {
  ndCompute(nd.hol, nd.hol.text, 'hol');
  return `<div class="card tight"><div class="row" style="padding:10px 0"><span class="mono">${esc(nd.hol.text)}</span><button class="chip" data-sec="translate">Edit</button></div></div>` + ndProofHTML('hol', nd.hol);
}
function holDiagram() {
  const S = nd.hol; const save = S.logic; S.logic = 'classical'; ndCompute(S, S.text, 'hol');
  let html;
  if (S.err) html = `<span class="err">${esc(S.err)}</span>`;
  else if (S.res.ok) html = '<p>Valid: every model that makes the premises true makes the conclusion true, so there is no countermodel to draw.</p>';
  else html = S.model && S.model.model ? `<p class="muted small" style="margin:0">Properties (X, Y) range over every subset of the objects.</p>${modelHTML(S.model.model)}` : '<p>No countermodel with up to three objects.</p>';
  S.logic = save; S.key = '';
  return `<div class="card"><h2>Countermodel</h2>${html}</div>`;
}

document.addEventListener('click', e => {
  const t = e.target.closest('button'); if (!t) return;
  const d = t.dataset;
  if (d.ndstep) { const [w, a] = d.ndstep.split(':'), S = nd[w], n = S.res && S.res.ok ? S.res.lines.length : 1; S.step = { first: 1, prev: Math.max(1, S.step - 1), next: Math.min(n, S.step + 1), all: n }[a]; render(); }
  else if (d.ndlogic) { const [w, l] = d.ndlogic.split(':'); nd[w].logic = l; nd[w].key = ''; render(); }
  else if (d.holpre !== undefined) { nd.hol.text = HOL_PRESETS[+d.holpre][1]; store.set('hol', nd.hol.text); render(); }
  else if (d.holfrom) { nd.hol.text = folSeqFromView(state.analysis.views.fol); store.set('hol', nd.hol.text); render(); }
  else if (d.holins) { const inp = $('#holtext'); if (!inp) return; const s = inp.selectionStart ?? inp.value.length, en = inp.selectionEnd ?? inp.value.length; inp.setRangeText(d.holins, s, en, 'end'); inp.focus(); inp.dispatchEvent(new Event('input', { bubbles: true })); }
});
document.addEventListener('input', e => { if (e.target.id === 'holtext') { nd.hol.text = e.target.value; store.set('hol', nd.hol.text); holOutput(); } });
document.addEventListener('change', e => { const w = e.target.dataset && e.target.dataset.ndrange; if (w) { nd[w].step = +e.target.value; render(); } });
