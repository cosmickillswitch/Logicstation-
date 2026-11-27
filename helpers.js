/* Rendering helpers carried over from Argument Lab (truth tables, Venn, Kripke, key, symbolisation editing). */
const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const cap = s => s.charAt(0).toUpperCase() + s.slice(1);

const SYSTEM_NAMES = { pl: 'Propositional', syl: 'Syllogistic', fol: 'Predicate', modal: 'Modal' };
function systemTitle(v) {
  if (v.key === 'modal') return (v.deon && !v.alet ? 'Deontic' : 'Modal') + ' logic (' + v.frame + ')';
  return SYSTEM_NAMES[v.key] + ' logic';
}
function tabTitle(v) { return v.key === 'modal' ? (v.deon && !v.alet ? 'Deontic' : 'Modal') : SYSTEM_NAMES[v.key]; }
const VERDICT = {
  valid: { word: 'Valid', cls: 'ok', icon: '✓' },
  'valid-import': { word: 'Valid with existential import', cls: 'warn', icon: '✓*' },
  invalid: { word: 'Invalid', cls: 'bad', icon: '✗' },
  unknown: { word: 'Undetermined', cls: 'warn', icon: '?' },
  na: { word: 'Not applicable', cls: 'na', icon: '–' },
};

/* ---------- editing ---------- */
function masterToText(m) {
  const lines = ['# Key'];
  Object.entries(m.dict.atoms).forEach(([k, v]) => lines.push(`${k} = ${v}`));
  Object.entries(m.dict.preds).forEach(([k, v]) => {
    const n = (v.match(/\{(\d)\}/g) || []).length || 1; const vars = 'xyz'.slice(0, Math.max(1, new Set(v.match(/\{\d\}/g)).size));
    lines.push(`${k}${vars} = ${v.replace(/\{(\d)\}/g, (_, i) => vars[+i])}`);
  });
  Object.entries(m.dict.consts).forEach(([k, v]) => lines.push(`${k} = ${v}`));
  lines.push('', '# Argument');
  m.premises.forEach((p, i) => lines.push(`P${i + 1}: ${show(p.f)}`));
  lines.push(`C: ${show(m.conclusion.f)}`);
  return lines.join('\n');
}
function textToMaster(text, old) {
  const dict = { atoms: {}, preds: {}, consts: {} }, prem = [];
  let conc = null;
  text.split('\n').forEach((raw, ln) => {
    const line = raw.trim();
    if (!line || line.startsWith('#')) return;
    let m;
    if ((m = /^(P\d*|C|∴)\s*[:.)]\s*(.+)$/i.exec(line))) {
      let f;
      try { f = parseFormula(m[2]); } catch (e) { throw new Error(`Line ${ln + 1} (“${m[2]}”): ${e.message}`); }
      if (/^(C|∴)$/i.test(m[1])) conc = f; else prem.push(f);
      return;
    }
    if ((m = /^([A-Za-z][0-9']*)([a-z]*)\s*=\s*(.+)$/.exec(line))) {
      const [, sym, vars, mean] = m;
      if (/^[A-Z]/.test(sym) && !vars) dict.atoms[sym] = mean;
      else if (/^[A-Z]/.test(sym)) { let tpl = mean; vars.split('').forEach((v, i) => { tpl = tpl.replace(new RegExp('\\b' + v + '\\b', 'g'), '{' + i + '}'); }); dict.preds[sym] = tpl; }
      else dict.consts[sym] = mean;
      return;
    }
    throw new Error(`Line ${ln + 1}: write “P1: formula”, “C: formula” or “R = meaning”.`);
  });
  if (!conc) throw new Error('Add a conclusion line, e.g. “C: P”.');
  return {
    ...old, dict,
    premises: prem.map((f, i) => ({ src: old && old.premises[i] && show(old.premises[i].f) === show(f) ? old.premises[i].src : '(edited)', f })),
    conclusion: { src: old && show(old.conclusion.f) === show(conc) ? old.conclusion.src : '(edited)', f: conc },
  };
}
function substituteBack(f, added) {
  const map = new Map(added.map(a => [a.n, a.src]));
  const rec = g => {
    if (g.t === 'atom' && map.has(g.n)) return parseFormula(map.get(g.n));
    if (g.a && g.b) return { t: g.t, a: rec(g.a), b: rec(g.b) };
    if (g.a) return { ...g, a: rec(g.a) };
    return g;
  };
  return rec(f);
}
function addPremise(f, label) {
  state.master = { ...state.master, premises: [...state.master.premises, { src: label, f }] };
  runChecks(false); renderResults();
}

/* ---------- rendering helpers ---------- */
function usedSymbols(fs) {
  const atoms = new Set(), preds = new Set(), consts = new Set();
  const rec = (f, bound) => {
    if (f.t === 'atom') atoms.add(f.n);
    if (f.t === 'pred') { preds.add(f.p); f.args.forEach(a => { if (!bound.includes(a)) consts.add(a); }); }
    if (f.t === 'all' || f.t === 'some') return rec(f.a, [...bound, f.v]);
    if (f.a) rec(f.a, bound); if (f.b) rec(f.b, bound);
  };
  fs.forEach(f => rec(f, []));
  return { atoms: [...atoms], preds: [...preds], consts: [...consts] };
}
function keyHTML(v) {
  const u = usedSymbols([...v.prem, v.conc]);
  const rows = [];
  u.atoms.forEach(a => rows.push(`<div class="key-row"><span class="sym">${esc(a)}</span><span>${esc(v.D.atoms[a] || '(no meaning given)')}</span></div>`));
  u.preds.forEach(p => {
    const tpl = v.D.preds[p] || '';
    const vars = 'xyz'.slice(0, Math.max(1, new Set(tpl.match(/\{\d\}/g) || ['{0}']).size));
    rows.push(`<div class="key-row"><span class="sym">${esc(p + vars)}</span><span>${esc(tpl.replace(/\{(\d)\}/g, (_, i) => vars[+i]))}</span></div>`);
  });
  u.consts.forEach(c => rows.push(`<div class="key-row"><span class="sym">${esc(c)}</span><span>${esc(v.D.consts[c] || c)}</span></div>`));
  return rows.length ? `<div class="key">${rows.join('')}</div>` : '<p class="muted">No symbols.</p>';
}
function termNoun(tplOrName, D) {
  if (tplOrName.startsWith('#')) { const c = tplOrName.slice(1); return D.consts[c] || c; }
  const tpl = D.preds[tplOrName] || tplOrName;
  let m;
  if ((m = /^\{0\} is an? (.+)$/.exec(tpl))) return m[1];
  if ((m = /^\{0\} is (.+)$/.exec(tpl))) return m[1] + ' thing';
  return 'thing that ' + tpl.replace(/^\{0\}\s*/, '');
}
function predPhrase(p, D, neg) {
  const tpl = (D.preds[p] || p + '(x)').replace(/^\{0\}\s*/, '');
  if (!neg) return tpl;
  if (/^is /.test(tpl)) return tpl.replace(/^is /, 'is not ');
  return 'does not ' + tpl.replace(/^(\w+?)(e?s)\b/, '$1');
}
function catSentence(c, D) {
  if (c.S.startsWith('#')) { const name = termNoun(c.S, D); return cap(name + ' ' + predPhrase(c.P, D, c.form === 'E')); }
  const S = termNoun(c.S, D);
  switch (c.form) {
    case 'A': return 'Every ' + S + ' ' + predPhrase(c.P, D) + '.';
    case 'E': return 'No ' + S + ' ' + predPhrase(c.P, D) + '.';
    case 'I': return 'Some ' + S + ' ' + predPhrase(c.P, D) + '.';
    case 'O': return 'Some ' + S + ' ' + predPhrase(c.P, D, true) + '.';
  }
}

function argumentHTML(v) {
  const m = state.master;
  const syl = v.key === 'syl' && v.res.applicable ? v.res : null;
  const row = (label, f, src, extra) => `
    <li class="step">
      <div class="step-label">${label}</div>
      <div class="step-body">
        ${src ? `<div class="src">“${esc(src)}”</div>` : ''}
        <div class="le">${esc(syl && extra ? extra : sentence(f, v.D))}</div>
        <div class="formula">${esc(show(f))}</div>
      </div>
    </li>`;
  const lab = i => {
    if (!syl) return 'P' + (i + 1);
    return (i === syl.iMaj ? 'Major' : 'Minor') + `<small>${[syl.maj, syl.min][i === syl.iMaj ? 0 : 1].form}</small>`;
  };
  const items = v.prem.map((f, i) => row(lab(i), f, m.premises[i] && m.premises[i].src, syl ? catSentence(i === syl.iMaj ? syl.maj : syl.min, v.D) : null));
  items.push(row(syl ? `∴<small>${syl.conc.form}</small>` : '∴', v.conc, m.conclusion.src, syl ? catSentence(syl.conc, v.D) : null));
  return `<ol class="steps">${items.join('')}</ol>`;
}

function verdictBadge(verdict, big) {
  const x = VERDICT[verdict] || VERDICT.unknown;
  return `<span class="badge ${x.cls}${big ? ' big' : ''}">${big ? x.word : x.icon}</span>`;
}

/* ---------- system notes ---------- */
function systemNote(v, a) {
  const pl = a.views.pl, best = a.best;
  const list = arr => arr.map(x => '“' + esc(x.gloss) + '”').join(', ');
  switch (v.key) {
    case 'pl':
      if (!v.added.length) return 'This argument is built entirely from whole sentences joined by “if”, “and”, “or” and “not”, so propositional logic captures all of its structure.';
      return `Propositional logic only sees whole sentences. It has to treat ${list(v.added)} as unanalysed sentence letters, so it can’t see the ${a.info.quant ? 'quantifiers and shared terms' : ''}${a.info.quant && a.info.modal ? ' or the ' : ''}${a.info.modal ? 'modal operators' : ''} inside them.` +
        (pl.verdict === 'invalid' && a.views[best].verdict.startsWith('valid') ? ` That is why it calls the argument invalid even though it is valid in ${systemTitle(a.views[best]).toLowerCase()}.` : '');
    case 'syl':
      if (!v.res.applicable) return esc(v.res.reason);
      return `A categorical syllogism in figure ${v.res.fig}, mood ${v.res.mood}${v.res.name ? ' — traditionally called <b>' + esc(v.res.name.replace('*', '')) + '</b>' : ''}.` +
        (v.res.singulars.length ? ' Traditional logic treats the singular statement as a universal one about a one-member class — workable, but predicate logic handles names more naturally.' : '') +
        (v.verdict === 'valid-import' ? ' It is valid only if every term picks out at least one thing (Aristotle’s existential import); modern logic doesn’t assume that.' : '');
    case 'fol': {
      if (!a.info.quant) return 'No quantifiers or predicates are needed here: sentence letters are just zero-place predicates, so predicate logic agrees with propositional logic.' + (v.added.length ? ` It has no modal operators, so it treats ${list(v.added)} as unanalysed.` : '');
      return 'Predicate logic looks inside sentences: it represents properties (predicates), individuals (names) and “all” / “some” (quantifiers).' + (v.added.length ? ` It has no modal operators, so it treats ${list(v.added)} as unanalysed.` : '');
    }
    case 'modal': {
      let s = '';
      if (!a.info.modal) s = 'There is no obligation, permission, necessity or possibility in this argument, so modal logic adds nothing and agrees with propositional logic. ';
      else if (v.deon) s = 'Deontic logic adds operators for obligation O, permission P and prohibition F, evaluated over “ideal” alternative worlds. ';
      else s = 'Modal logic adds □ (necessarily) and ◇ (possibly), evaluated over accessible possible worlds. ';
      if (v.added.length) s += `It has no quantifiers, so it treats ${list(v.added)} as unanalysed. `;
      return s + esc(FRAME_INFO[v.frame]);
    }
  }
  return '';
}

/* ---------- validity sections ---------- */
function plValidityHTML(v) {
  const r = v.res;
  if (r.verdict === 'unknown') return `<p>${esc(r.reason)}</p>`;
  if (r.verdict === 'valid') return `<p>${!r.consistent ? 'The premises contradict each other, so they can never all be true together — which makes the argument valid trivially (“from a contradiction, anything follows”).' : 'In every row where all the premises are true, the conclusion is true too. There is no way to make the premises true and the conclusion false.'}</p>`;
  const c = r.counter[0];
  const parts = r.atoms.map(a => `<li><span class="sym">${esc(a)}</span> ${c[a] ? '<b class="t">true</b>' : '<b class="f">false</b>'} <span class="muted">— ${esc(v.D.atoms[a] || '')}</span></li>`).join('');
  return `<p><b>Counterexample.</b> Make these assignments and every premise comes out true while the conclusion comes out false${r.counter.length > 1 ? ` (one of ${r.counter.length})` : ''}:</p><ul class="assign">${parts}</ul>`;
}
function truthTableHTML(v) {
  const r = v.res;
  if (!r.rows) return `<p class="muted">${r.atoms.length} sentence letters would need ${Math.pow(2, r.atoms.length).toLocaleString()} rows, which is too many to show.</p>`;
  const n = r.atoms.length;
  const only = n > 6;
  const rows = only ? r.rows.filter(x => x.allP) : r.rows;
  const cell = b => `<td class="${b ? 't' : 'f'}">${b ? 'T' : 'F'}</td>`;
  const head = r.atoms.map(a => `<th>${esc(a)}</th>`).join('') + v.prem.map((f, i) => `<th class="pc" title="${esc(show(f))}">P${i + 1}</th>`).join('') + `<th class="pc" title="${esc(show(v.conc))}">∴</th>`;
  const body = rows.map(x => `<tr class="${x.allP ? (x.cv ? 'good' : 'counter') : ''}">${r.atoms.map(a => cell(x.v[a])).join('')}${x.pv.map((b, i) => cell(b).replace('<td class="', '<td class="pc ')).join('')}${cell(x.cv).replace('<td class="', '<td class="pc ')}</tr>`).join('');
  const legend = v.prem.map((f, i) => `<div><b>P${i + 1}</b> <span class="formula inline">${esc(show(f))}</span></div>`).join('') + `<div><b>∴</b> <span class="formula inline">${esc(show(v.conc))}</span></div>`;
  return `<div class="tt-legend">${legend}</div>
    ${only ? `<p class="muted small">${Math.pow(2, n)} rows in full; showing only the ${rows.length} where every premise is true.</p>` : ''}
    <div class="tt-wrap"><table class="tt"><thead><tr>${head}</tr></thead><tbody>${body || `<tr><td colspan="99" class="muted">No row makes all the premises true.</td></tr>`}</tbody></table></div>
    <p class="muted small"><span class="sw good"></span> premises and conclusion all true &nbsp; <span class="sw counter"></span> counterexample row</p>`;
}
function folValidityHTML(v) {
  const r = v.res;
  if (r.verdict === 'valid') {
    const how = r.method === 'pl' ? 'it is already valid as a propositional pattern, so it stays valid when you look inside the sentences.' : 'with only one-place predicates, predicate logic is decidable — every kind of model that could matter was checked, and none has true premises with a false conclusion.';
    return `<p><b>Proved.</b> No interpretation makes the premises true and the conclusion false: ${how}</p>`;
  }
  if (r.verdict === 'unknown') return `<p>No countermodel with up to ${r.maxN || 0} objects was found${r.reason ? ' (' + esc(r.reason) + ')' : ''}. Predicate logic with relations is undecidable, so this is evidence of validity, not a proof.</p>`;
  const M = r.model;
  const items = [];
  items.push(`<li>Domain: {${M.domain.join(', ')}}</li>`);
  Object.entries(M.consts).forEach(([c, d]) => items.push(`<li><span class="sym">${esc(c)}</span> (${esc(v.D.consts[c] || c)}) is object ${d}</li>`));
  Object.entries(M.ext).forEach(([p, e]) => items.push(`<li><span class="sym">${esc(p)}</span> (${esc(termNoun(p, v.D))}) holds of: {${e.tuples.join('; ') || '—'}}</li>`));
  Object.entries(M.atoms).forEach(([a, b]) => items.push(`<li><span class="sym">${esc(a)}</span> is ${b ? '<b class="t">true</b>' : '<b class="f">false</b>'}</li>`));
  return `<p><b>Countermodel.</b> In this small world every premise is true and the conclusion is false:</p><ul class="assign">${items.join('')}</ul>`;
}
function modalValidityHTML(v) {
  const r = v.res;
  if (r.verdict === 'valid') {
    const how = r.method === 'pl' ? 'it is already valid as a propositional pattern, so it is valid in every modal system.' : r.method === 's5' ? 'every S5 model up to the size that could matter was checked.' : 'a semantic tableau for “premises true, conclusion false” closes on every branch.';
    return `<p><b>Proved in ${r.frame}.</b> ${cap(how)}</p>`;
  }
  if (r.verdict === 'unknown') return `<p>${esc(r.reason || 'Could not decide.')}</p>`;
  return `<p><b>Countermodel in ${r.frame}.</b> At world w0 every premise is true and the conclusion is false.</p>${kripkeSVG(r.model, v)}`;
}
function framesHTML(v) {
  return `<div class="frames">${['K', 'D', 'T', 'S4', 'S5'].map(fr => {
    const x = v.frames[fr]; const vd = VERDICT[x.verdict];
    return `<button class="frame ${fr === v.frame ? 'on' : ''}" data-frame="${fr}"><span>${fr}</span><span class="badge ${vd.cls}">${vd.icon}</span></button>`;
  }).join('')}</div>`;
}

/* ---------- Kripke diagram ---------- */
function kripkeSVG(M, v) {
  const N = M.N, atoms = info([...v.prem, v.conc]).atoms;
  const W = 340, R0 = 24;
  const H = N <= 3 ? 190 : 270;
  const pos = [];
  if (N <= 3) for (let i = 0; i < N; i++) pos.push([W / (N + 1) * (i + 1), 80]);
  else for (let i = 0; i < N; i++) { const a = -Math.PI / 2 + 2 * Math.PI * i / N; pos.push([W / 2 + 105 * Math.cos(a), 130 + 85 * Math.sin(a)]); }
  const universal = N > 1 && M.R.every(r => r.every(Boolean));
  let edges = '';
  if (!universal) for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
    if (!M.R[i][j]) continue;
    const [x1, y1] = pos[i];
    if (i === j) { edges += `<path d="M ${x1 - 9} ${y1 - R0 + 2} C ${x1 - 26} ${y1 - R0 - 30}, ${x1 + 26} ${y1 - R0 - 30}, ${x1 + 9} ${y1 - R0 + 2}" class="edge" marker-end="url(#arr)"/>`; continue; }
    const [x2, y2] = pos[j];
    const dx = x2 - x1, dy = y2 - y1, d = Math.hypot(dx, dy), ux = dx / d, uy = dy / d;
    const both = M.R[j][i];
    const off = both ? 9 : 0, nx = -uy * off, ny = ux * off;
    const sx = x1 + ux * R0 + nx, sy = y1 + uy * R0 + ny, ex = x2 - ux * (R0 + 4) + nx, ey = y2 - uy * (R0 + 4) + ny;
    edges += `<path d="M ${sx} ${sy} L ${ex} ${ey}" class="edge" marker-end="url(#arr)"/>`;
  }
  let nodes = '';
  pos.forEach(([x, y], i) => {
    const lits = atoms.map(a => (M.val[i][a] ? a : '¬' + a));
    const lines = []; for (let k = 0; k < lits.length; k += 4) lines.push(lits.slice(k, k + 4).join(' '));
    nodes += `<circle cx="${x}" cy="${y}" r="${R0}" class="world${i === 0 ? ' actual' : ''}"/>${i === 0 ? `<circle cx="${x}" cy="${y}" r="${R0 + 4}" class="world-ring"/>` : ''}
      <text x="${x}" y="${y + 5}" class="wlabel">w${i}</text>
      ${lines.map((l, k) => `<text x="${x}" y="${y + R0 + 16 + k * 14}" class="wlits">${esc(l)}</text>`).join('')}`;
  });
  const desc = [];
  for (let i = 0; i < N; i++) {
    const t = atoms.filter(a => M.val[i][a]);
    const sees = universal ? 'every world' : (M.R[i].map((b, j) => b ? 'w' + j : null).filter(Boolean).join(', ') || 'no world');
    desc.push(`<li><b>w${i}</b>${i === 0 ? ' (actual)' : ''}: ${t.length ? t.map(a => '<span class="sym">' + esc(a) + '</span>').join(' ') + ' true' : 'all letters false'}${atoms.length && t.length < atoms.length && t.length ? ', the rest false' : ''}; sees ${sees}</li>`);
  }
  return `<svg viewBox="0 0 ${W} ${H}" class="kripke" role="img" aria-label="Kripke countermodel">
    <defs><marker id="arr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" class="arrowhead"/></marker></defs>
    ${edges}${nodes}</svg>${universal ? '<p class="muted small">In S5 every world sees every world, so arrows are omitted.</p>' : ''}<ul class="assign">${desc.join('')}</ul>`;
}

/* ---------- Venn diagram ---------- */
function vennHTML(v) {
  const s = v.res;
  const labels = { S: termNoun(s.S, v.D), P: termNoun(s.P, v.D), M: termNoun(s.M, v.D) };
  let html = `<div class="venn-box"><canvas class="venn" data-kind="premises" width="600" height="500"></canvas><p class="muted small">Premises drawn: shading = empty, × = something exists here (on a line when it could be either side).</p></div>`;
  if (!s.modernValid) html += `<div class="venn-box"><canvas class="venn" data-kind="counter" width="600" height="500"></canvas><p class="muted small">A way to make the premises true and the conclusion false: ● marks a non-empty region, shading an empty one.</p></div>`;
  return { html, labels };
}
function drawVenns(v) {
  const s = v.res;
  const css = getComputedStyle(document.documentElement);
  const ink = css.getPropertyValue('--ink').trim(), shade = css.getPropertyValue('--shade').trim(), accent = css.getPropertyValue('--accent').trim(), card = css.getPropertyValue('--card').trim();
  const labels = { S: termNoun(s.S, v.D), P: termNoun(s.P, v.D), M: termNoun(s.M, v.D) };
  document.querySelectorAll('canvas.venn').forEach(cv => {
    const ctx = cv.getContext('2d'), W = cv.width, H = cv.height;
    const C = [[220, 190], [380, 190], [300, 320]], r = 130;
    const inC = (x, y, k) => (x - C[k][0]) ** 2 + (y - C[k][1]) ** 2 <= r * r;
    const region = (x, y) => (inC(x, y, 0) ? 1 : 0) | (inC(x, y, 1) ? 2 : 0) | (inC(x, y, 2) ? 4 : 0);
    ctx.fillStyle = card; ctx.fillRect(0, 0, W, H);
    const kind = cv.dataset.kind;
    const empty = kind === 'premises' ? s.shaded : [...Array(8).keys()].filter(r2 => r2 && !(s.counterOcc & (1 << r2)));
    const img = ctx.getImageData(0, 0, W, H);
    const hex = shade.replace('#', '');
    const sc = [parseInt(hex.slice(0, 2), 16), parseInt(hex.slice(2, 4), 16), parseInt(hex.slice(4, 6), 16)];
    const sums = Array.from({ length: 8 }, () => [0, 0, 0]);
    for (let y = 0; y < H; y += 1) for (let x = 0; x < W; x += 1) {
      const rg = region(x, y);
      if (rg && (x % 4 === 0 && y % 4 === 0)) { sums[rg][0] += x; sums[rg][1] += y; sums[rg][2]++; }
      if (rg && empty.includes(rg)) { const i = (y * W + x) * 4; img.data[i] = sc[0]; img.data[i + 1] = sc[1]; img.data[i + 2] = sc[2]; img.data[i + 3] = 255; }
    }
    ctx.putImageData(img, 0, 0);
    const cent = sums.map(([a, b, n]) => (n ? [a / n, b / n] : null));
    ctx.lineWidth = 3; ctx.strokeStyle = ink;
    C.forEach(([x, y]) => { ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.stroke(); });
    ctx.fillStyle = ink; ctx.font = '600 26px system-ui, sans-serif'; ctx.textAlign = 'center';
    const lab = t => (t.length > 18 ? t.slice(0, 17) + '…' : t);
    ctx.fillText(lab(labels.S), 150, 42); ctx.fillText(lab(labels.P), 450, 42); ctx.fillText(lab(labels.M), 300, 482);
    ctx.fillStyle = accent; ctx.font = '700 34px system-ui, sans-serif'; ctx.textBaseline = 'middle';
    if (kind === 'premises') {
      s.marks.forEach(regs => {
        const pts = regs.map(x => cent[x]).filter(Boolean);
        if (!pts.length) return;
        const x = pts.reduce((a, p) => a + p[0], 0) / pts.length, y = pts.reduce((a, p) => a + p[1], 0) / pts.length;
        ctx.fillText('×', x, y);
      });
      s.singulars.forEach(t => {
        const bit = t === s.S ? 1 : t === s.P ? 2 : 4;
        const regs = [...Array(8).keys()].filter(x => (x & bit) && !s.shaded.includes(x));
        const pts = regs.map(x => cent[x]).filter(Boolean);
        if (pts.length) { const x = pts.reduce((a, p) => a + p[0], 0) / pts.length, y = pts.reduce((a, p) => a + p[1], 0) / pts.length; ctx.fillText('●', x, y); }
      });
    } else {
      for (let rg = 1; rg < 8; rg++) if (s.counterOcc & (1 << rg)) { const c = cent[rg]; if (c) ctx.fillText('●', c[0], c[1]); }
    }
  });
}

/* ---------- missing premises ---------- */
function missingHTML(a) {
  const v = a.views.pl;
  const bestV = a.views[a.best];
  const items = [];
  if (state.aiExtra && state.aiExtra.implicit.length) state.aiExtra.implicit.forEach((x, i) => {
    items.push(`<li><div class="le">${esc(sentence(x.f, state.master.dict))}</div><div class="formula">${esc(show(x.f))}</div>${x.reason ? `<div class="muted small">${esc(x.reason)}</div>` : ''}<button class="btn small" data-add-ai="${i}">Add as premise</button></li>`);
  });
  if (v.missing && v.missing.length && (a.best === 'pl' || a.best === 'modal') && bestV.verdict !== 'valid' && bestV.verdict !== 'valid-import') v.missing.forEach((set, i) => {
    const en = set.map(f => sentence(f, v.D)).join(' And: ');
    items.push(`<li><div class="le">${esc(en)}</div><div class="formula">${esc(set.map(show).join('   ·   '))}</div><button class="btn small" data-add-miss="${i}">Add ${set.length > 1 ? 'both' : 'as premise'}</button></li>`);
  });
  if (!items.length) return '';
  return `<section class="card"><h3>Missing premise?</h3><p class="muted small">Unstated assumptions that would make the argument valid${state.aiExtra && state.aiExtra.implicit.length ? ' (the first ones are Claude’s reading of what the author assumes; the rest are found by search)' : ' (found by searching simple “if… then…” links between its sentences)'}.</p><ul class="missing">${items.join('')}</ul></section>`;
}

function sylValidityHTML(v) {
  const s = v.res;
  if (s.modernValid) return `<p><b>Valid.</b> Whatever the premises say must already be drawn into the diagram once they are drawn — no extra information is needed to read off the conclusion.</p>`;
  if (s.tradValid) return `<p><b>Valid only with existential import.</b> If we assume there really are ${esc(termNoun(s.S, v.D))}s, ${esc(termNoun(s.P, v.D))}s and ${esc(termNoun(s.M, v.D))}s, the conclusion follows; without that assumption it doesn’t.</p>`;
  return `<p><b>Invalid.</b> The premises can be drawn without the conclusion being shown.${fallacyName(s)}</p>`;
}
function fallacyName(s) {
  const dist = (c, t) => (c.S === t && (c.form === 'A' || c.form === 'E')) || (c.P === t && (c.form === 'E' || c.form === 'O'));
  const neg = c => c.form === 'E' || c.form === 'O';
  const out = [];
  if (!dist(s.maj, s.M) && !dist(s.min, s.M)) out.push('undistributed middle');
  if (dist(s.conc, s.P) && !dist(s.maj, s.P)) out.push('illicit major');
  if (dist(s.conc, s.S) && !dist(s.min, s.S)) out.push('illicit minor');
  if (neg(s.maj) && neg(s.min)) out.push('exclusive premises');
  if ((neg(s.maj) || neg(s.min)) !== neg(s.conc)) out.push(neg(s.conc) ? 'negative conclusion from affirmative premises' : 'affirmative conclusion from a negative premise');
  return out.length ? ' Traditional name: <b>' + out.join(', ') + '</b>.' : '';
}

