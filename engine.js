/* ================= Argument Lab — logic engine ================= */
'use strict';

const L = {
  atom: n => ({ t: 'atom', n }),
  not: a => ({ t: 'not', a }),
  and: (a, b) => ({ t: 'and', a, b }),
  or: (a, b) => ({ t: 'or', a, b }),
  imp: (a, b) => ({ t: 'imp', a, b }),
  iff: (a, b) => ({ t: 'iff', a, b }),
  mod: (t, a) => ({ t, a }),
  pred: (p, args) => ({ t: 'pred', p, args }),
  all: (v, a) => ({ t: 'all', v, a }),
  some: (v, a) => ({ t: 'some', v, a }),
  top: () => ({ t: 'top' }),
  bot: () => ({ t: 'bot' }),
};
const BIN = new Set(['and', 'or', 'imp', 'iff']);
const PL_TYPES = new Set(['atom', 'not', 'and', 'or', 'imp', 'iff', 'top', 'bot']);
const MODAL_TYPES = new Set(['O', 'P', 'F', 'box', 'dia']);
const QUANT_TYPES = new Set(['pred', 'all', 'some']);

/* ---------- tokenizer & parser ---------- */
function normalizeSymbols(src) {
  return src
    .replace(/<->|<=>|≡|⟷|⇔/g, '↔')
    .replace(/->|=>|⊃|⟶|⇒/g, '→')
    .replace(/\/\\/g, '∧').replace(/\\\//g, '∨')
    .replace(/&&?|\^|·|•/g, '∧')
    .replace(/\|\|?/g, '∨')
    .replace(/~|!|−|¬/g, '¬')
    .replace(/\[\]|■|◻/g, '□')
    .replace(/<>|⋄|♢|◊/g, '◇')
    .replace(/\bforall\s*/gi, '∀').replace(/\bexists\s*/gi, '∃');
}

function tokenize(src) {
  const s = normalizeSymbols(src);
  const toks = [];
  let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    if ('()¬∧∨→↔□◇∀∃⊤⊥,'.includes(c)) { toks.push({ k: c }); i++; continue; }
    if (/[A-Z]/.test(c)) {
      let j = i + 1;
      while (j < s.length && /[0-9']/.test(s[j])) j++;
      const name = s.slice(i, j);
      let k = j;
      while (k < s.length && /[a-z]/.test(s[k])) k++;
      if (k > j) { toks.push({ k: 'PRED', name, args: s.slice(j, k).split('') }); i = k; continue; }
      if (s[j] === '(') {
        const m = /^\(\s*([a-z](?:\s*,\s*[a-z])*)\s*\)/.exec(s.slice(j));
        if (m) { toks.push({ k: 'PRED', name, args: m[1].split(/\s*,\s*/) }); i = j + m[0].length; continue; }
      }
      toks.push({ k: 'UP', name }); i = j; continue;
    }
    if (/[a-z]/.test(c)) { toks.push({ k: 'LOW', name: c }); i++; continue; }
    throw new Error(`Unexpected character “${c}”`);
  }
  return toks;
}

function parseFormula(src) {
  const toks = tokenize(src);
  if (!toks.length) throw new Error('Empty formula');
  let p = 0;
  const peek = () => toks[p];
  const next = () => toks[p++];
  const label = t => t ? (t.name || t.k) : 'end of formula';
  const expect = k => { const t = next(); if (!t || t.k !== k) throw new Error(`Expected “${k === 'LOW' ? 'a variable' : k}” but found “${label(t)}”`); return t; };
  const starts = t => t && ['(', '¬', '□', '◇', '∀', '∃', '⊤', '⊥', 'UP', 'PRED'].includes(t.k);
  function iff() { let a = imp(); while (peek() && peek().k === '↔') { next(); a = L.iff(a, imp()); } return a; }
  function imp() { const a = or(); if (peek() && peek().k === '→') { next(); return L.imp(a, imp()); } return a; }
  function or() { let a = and(); while (peek() && peek().k === '∨') { next(); a = L.or(a, and()); } return a; }
  function and() { let a = un(); while (peek() && peek().k === '∧') { next(); a = L.and(a, un()); } return a; }
  function un() {
    const t = next();
    if (!t) throw new Error('Formula ends too soon');
    switch (t.k) {
      case '¬': return L.not(un());
      case '□': return L.mod('box', un());
      case '◇': return L.mod('dia', un());
      case '⊤': return L.top();
      case '⊥': return L.bot();
      case '∀': case '∃': { const v = expect('LOW'); const b = un(); return t.k === '∀' ? L.all(v.name, b) : L.some(v.name, b); }
      case '(': { const f = iff(); expect(')'); return f; }
      case 'UP':
        if ((t.name === 'O' || t.name === 'P' || t.name === 'F') && starts(peek())) return L.mod(t.name, un());
        return L.atom(t.name);
      case 'PRED': return L.pred(t.name, t.args);
      default: throw new Error(`Unexpected “${label(t)}”`);
    }
  }
  const f = iff();
  if (p < toks.length) throw new Error(`Unexpected “${label(toks[p])}” after a complete formula`);
  return f;
}

/* ---------- printing ---------- */
const SYM = { and: '∧', or: '∨', imp: '→', iff: '↔' };
function show(f) {
  switch (f.t) {
    case 'atom': return f.n;
    case 'pred': return f.p + f.args.join('');
    case 'top': return '⊤';
    case 'bot': return '⊥';
    case 'not': return '¬' + wrapU(f.a);
    case 'box': return '□' + wrapU(f.a);
    case 'dia': return '◇' + wrapU(f.a);
    case 'O': case 'P': case 'F': return f.t + '(' + show(f.a) + ')';
    case 'all': return '∀' + f.v + wrapU(f.a);
    case 'some': return '∃' + f.v + wrapU(f.a);
    default: return wrapB(f.a, f.t) + ' ' + SYM[f.t] + ' ' + wrapB(f.b, f.t);
  }
}
function wrapU(a) { return BIN.has(a.t) ? '(' + show(a) + ')' : show(a); }
function wrapB(a, pt) { return BIN.has(a.t) && !(a.t === pt && (pt === 'and' || pt === 'or')) ? '(' + show(a) + ')' : show(a); }

/* ---------- logical English ---------- */
function fillPred(p, args, D) {
  const tpl = (D.preds && D.preds[p]) || (p + '(' + args.map((_, i) => '{' + i + '}').join(', ') + ')');
  return tpl.replace(/\{(\d)\}/g, (_, i) => { const a = args[+i]; return (D.consts && D.consts[a]) || a; });
}
function negPhrase(s) {
  if (/ is /.test(s)) return s.replace(/ is /, ' is not ');
  if (/ are /.test(s)) return s.replace(/ are /, ' are not ');
  if (/ has /.test(s)) return s.replace(/ has /, ' does not have ');
  return null;
}
function eng(f, D, top = true) {
  const W = g => (BIN.has(g.t) ? '[' + eng(g, D, false) + ']' : eng(g, D, false));
  const Wc = (g, pt) => (BIN.has(g.t) && g.t !== pt ? '[' + eng(g, D, false) + ']' : eng(g, D, false));
  switch (f.t) {
    case 'atom': return (D.atoms && D.atoms[f.n]) || f.n;
    case 'top': return 'something that is always true (⊤)';
    case 'bot': return 'a contradiction (⊥)';
    case 'pred': return fillPred(f.p, f.args, D);
    case 'not': {
      if (f.a.t === 'pred') { const s = negPhrase(fillPred(f.a.p, f.a.args, D)); if (s) return s; }
      return 'it is not the case that ' + W(f.a);
    }
    case 'and': return Wc(f.a, 'and') + ' and ' + Wc(f.b, 'and');
    case 'or': return (top && f.a.t !== 'or' ? 'either ' : '') + Wc(f.a, 'or') + ' or ' + Wc(f.b, 'or');
    case 'imp': return 'if ' + W(f.a) + ', then ' + W(f.b);
    case 'iff': return W(f.a) + ' if and only if ' + W(f.b);
    case 'O': return 'it is obligatory that ' + W(f.a);
    case 'P': return 'it is permissible that ' + W(f.a);
    case 'F': return 'it is forbidden that ' + W(f.a);
    case 'box': return 'necessarily, ' + W(f.a);
    case 'dia': return 'possibly, ' + W(f.a);
    case 'all': return 'for every ' + f.v + ', ' + (BIN.has(f.a.t) && !top ? W(f.a) : eng(f.a, D, top));
    case 'some': return 'there is at least one ' + f.v + ' such that ' + (BIN.has(f.a.t) && !top ? W(f.a) : eng(f.a, D, top));
  }
  return show(f);
}
function sentence(f, D) { const s = eng(f, D, true); return s.charAt(0).toUpperCase() + s.slice(1) + '.'; }

/* ---------- inspection ---------- */
function info(fs) {
  const atoms = [], preds = new Map(), consts = [];
  let deon = false, alet = false, quant = false;
  const add = (arr, x) => { if (!arr.includes(x)) arr.push(x); };
  function rec(f, bound) {
    switch (f.t) {
      case 'atom': add(atoms, f.n); break;
      case 'pred':
        if (preds.has(f.p) && preds.get(f.p) !== f.args.length) throw new Error(`Predicate ${f.p} is used with different numbers of terms`);
        preds.set(f.p, f.args.length); quant = true;
        f.args.forEach(a => { if (!bound.includes(a)) add(consts, a); });
        break;
      case 'all': case 'some': quant = true; rec(f.a, [...bound, f.v]); break;
      case 'O': case 'P': case 'F': deon = true; rec(f.a, bound); break;
      case 'box': case 'dia': alet = true; rec(f.a, bound); break;
      default: if (f.a) rec(f.a, bound); if (f.b) rec(f.b, bound);
    }
  }
  fs.forEach(f => rec(f, []));
  return { atoms, preds, consts, deon, alet, modal: deon || alet, quant };
}

/* ---------- propositional ---------- */
function evalPL(f, v) {
  switch (f.t) {
    case 'atom': return !!v[f.n];
    case 'top': return true;
    case 'bot': return false;
    case 'not': return !evalPL(f.a, v);
    case 'and': return evalPL(f.a, v) && evalPL(f.b, v);
    case 'or': return evalPL(f.a, v) || evalPL(f.b, v);
    case 'imp': return !evalPL(f.a, v) || evalPL(f.b, v);
    case 'iff': return evalPL(f.a, v) === evalPL(f.b, v);
  }
  throw new Error('Not propositional: ' + show(f));
}
function rowVal(atoms, m) { const n = atoms.length, v = {}; atoms.forEach((a, i) => { v[a] = !(m & (1 << (n - 1 - i))); }); return v; }

function plCheck(prem, concl) {
  const atoms = info([...prem, concl]).atoms, n = atoms.length;
  if (n > 22) return { verdict: 'unknown', atoms, reason: 'Too many sentence letters to check (' + n + ').' };
  const keep = n <= 10, rows = [], counter = [];
  let valid = true, consistent = false;
  for (let m = 0; m < (1 << n); m++) {
    const v = rowVal(atoms, m);
    const pv = prem.map(p => evalPL(p, v)), cv = evalPL(concl, v), allP = pv.every(Boolean);
    if (allP) consistent = true;
    if (allP && !cv) { valid = false; if (counter.length < 64) counter.push(v); }
    if (keep) rows.push({ v, pv, cv, allP });
  }
  return { verdict: valid ? 'valid' : 'invalid', atoms, rows: keep ? rows : null, counter, consistent, proof: true };
}

/* missing-premise finder (bitset truth tables) */
function findMissingPremises(prem, concl, avoid = [], maxOut = 6) {
  const atoms = info([...prem, concl]).atoms, n = atoms.length;
  if (n === 0 || n > 10) return [];
  const N = 1 << n;
  const col = f => { const c = new Uint8Array(N); for (let m = 0; m < N; m++) c[m] = evalPL(f, rowVal(atoms, m)) ? 1 : 0; return c; };
  const P = new Uint8Array(N).fill(1);
  prem.forEach(p => { const c = col(p); for (let m = 0; m < N; m++) P[m] &= c[m]; });
  const C = col(concl);
  const cands = [];
  const A = atoms.map(L.atom);
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (i !== j) {
    cands.push(L.imp(A[i], A[j]), L.imp(A[i], L.not(A[j])), L.imp(L.not(A[i]), A[j]));
  }
  for (let i = 0; i < n; i++) cands.push(A[i], L.not(A[i]));
  const cc = cands.map(f => ({ f, c: col(f) }));
  const test = (a, b) => {
    let helps = true, cons = false, begs = true;
    for (let m = 0; m < N; m++) {
      const x = a[m] & (b ? b[m] : 1);
      if (P[m] & x) { cons = true; if (!C[m]) { helps = false; break; } }
      if (x && !C[m]) begs = false;
    }
    return helps && cons && !begs;
  };
  const concAtoms = info([concl]).atoms;
  const atomsOf = f => info([f]).atoms;
  const score = f => (f.t === 'atom' || f.t === 'not' ? 4 : 0)
    + (f.t === 'imp' && concAtoms.includes((f.b.t === 'not' ? f.b.a : f.b).n) ? 1 : 0)
    + (f.t === 'imp' && f.a.t === 'not' ? 1 : 0)
    + atomsOf(f).filter(a => avoid.includes(a)).length * 3;
  cc.forEach(x => { x.s = score(x.f); });
  cc.sort((x, y) => x.s - y.s);
  const out = [];
  cc.forEach(x => { if (out.length < maxOut && test(x.c)) out.push([x.f]); });
  if (out.length || n > 9) return out;
  const pairs = [];
  for (let i = 0; i < cc.length; i++) for (let j = i + 1; j < cc.length; j++) {
    if (test(cc[i].c, cc[j].c)) pairs.push({ s: cc[i].s + cc[j].s, fs: [cc[i].f, cc[j].f] });
    if (pairs.length > 400) break;
  }
  pairs.sort((x, y) => x.s - y.s);
  return pairs.slice(0, maxOut).map(x => x.fs);
}

/* ---------- predicate logic ---------- */
function evalFOL(f, M, env) {
  switch (f.t) {
    case 'atom': return !!M.atoms[f.n];
    case 'top': return true;
    case 'bot': return false;
    case 'not': return !evalFOL(f.a, M, env);
    case 'and': return evalFOL(f.a, M, env) && evalFOL(f.b, M, env);
    case 'or': return evalFOL(f.a, M, env) || evalFOL(f.b, M, env);
    case 'imp': return !evalFOL(f.a, M, env) || evalFOL(f.b, M, env);
    case 'iff': return evalFOL(f.a, M, env) === evalFOL(f.b, M, env);
    case 'pred': return M.holds(f.p, f.args.map(a => (a in env ? env[a] : M.consts[a])));
    case 'all': { for (const d of M.dom) { env[f.v] = d; const r = evalFOL(f.a, M, env); if (!r) { delete env[f.v]; return false; } } delete env[f.v]; return true; }
    case 'some': { for (const d of M.dom) { env[f.v] = d; const r = evalFOL(f.a, M, env); if (r) { delete env[f.v]; return true; } } delete env[f.v]; return false; }
  }
  throw new Error('Predicate logic cannot evaluate ' + f.t);
}

function folCheck(prem, concl, budget = 3e6) {
  const I = info([...prem, concl]);
  const preds = [...I.preds.entries()];
  const k = preds.length, c = I.consts.length, a = I.atoms.length;
  const test = M => { for (const p of prem) if (!evalFOL(p, M, {})) return false; return !evalFOL(concl, M, {}); };
  const monadic = preds.every(([, ar]) => ar <= 1);
  const T = 1 << k;
  if (monadic && k <= 4) {
    const est = Math.pow(2, T) * Math.pow(Math.max(1, T / 2), c) * Math.pow(2, a);
    if (est <= budget * 4) {
      const idx = {}; preds.forEach(([p], i) => idx[p] = i);
      for (let S = 1; S < (1 << T); S++) {
        const dom = []; for (let t = 0; t < T; t++) if (S & (1 << t)) dom.push(t);
        const nc = Math.pow(dom.length, c);
        for (let ci = 0; ci < nc; ci++) {
          const consts = {}; let r = ci;
          I.consts.forEach(x => { consts[x] = dom[r % dom.length]; r = Math.floor(r / dom.length); });
          for (let av = 0; av < (1 << a); av++) {
            const atoms = {}; I.atoms.forEach((x, i) => atoms[x] = !!(av & (1 << i)));
            const M = { dom, consts, atoms, holds: (p, args) => !!((args[0] >> idx[p]) & 1) };
            if (test(M)) return { verdict: 'invalid', model: describeFOL(M, preds, I), complete: true };
          }
        }
      }
      return { verdict: 'valid', complete: true, proof: true, method: 'monadic' };
    }
  }
  // bounded search for relational / large cases
  let maxN = 0;
  for (let n = 1; n <= 8; n++) {
    const sizes = preds.map(([, ar]) => Math.pow(n, ar));
    const B = sizes.reduce((x, y) => x + y, 0);
    const total = Math.pow(2, B) * Math.pow(n, c) * Math.pow(2, a);
    if (total > budget || B > 30) break;
    maxN = n;
    const dom = [...Array(n).keys()];
    const off = {}; let o = 0; preds.forEach(([p], i) => { off[p] = o; o += sizes[i]; });
    const ar = {}; preds.forEach(([p, r]) => ar[p] = r);
    for (let bits = 0; bits < Math.pow(2, B); bits++) {
      const holds = (p, args) => { let ix = 0; for (const x of args) ix = ix * n + x; return !!((bits >>> (off[p] + ix)) & 1) || (B > 30 ? false : false); };
      const nc = Math.pow(n, c);
      for (let ci = 0; ci < nc; ci++) {
        const consts = {}; let r = ci;
        I.consts.forEach(x => { consts[x] = r % n; r = Math.floor(r / n); });
        for (let av = 0; av < (1 << a); av++) {
          const atoms = {}; I.atoms.forEach((x, i) => atoms[x] = !!(av & (1 << i)));
          const M = { dom, consts, atoms, holds };
          if (test(M)) return { verdict: 'invalid', model: describeFOL(M, preds, I), complete: false };
        }
      }
    }
  }
  return { verdict: 'unknown', maxN, complete: false };
}

function describeFOL(M, preds, I) {
  const names = new Map(); M.dom.forEach((d, i) => names.set(d, String(i + 1)));
  const ext = {};
  preds.forEach(([p, ar]) => {
    const tuples = [];
    const rec = (pre) => {
      if (pre.length === ar) { if (M.holds(p, pre)) tuples.push(pre.map(x => names.get(x)).join(',')); return; }
      M.dom.forEach(d => rec([...pre, d]));
    };
    rec([]);
    ext[p] = { arity: ar, tuples };
  });
  const consts = {}; I.consts.forEach(x => consts[x] = names.get(M.consts[x]));
  const atoms = {}; I.atoms.forEach(x => atoms[x] = !!M.atoms[x]);
  return { domain: M.dom.map(d => names.get(d)), ext, consts, atoms };
}

/* ---------- modal logic: NNF + tableaux ---------- */
function nnf(f, neg = false) {
  const N = (t, a, b) => ({ t, a, b });
  switch (f.t) {
    case 'atom': return { t: 'lit', n: f.n, pos: !neg };
    case 'top': return { t: neg ? 'bot' : 'top' };
    case 'bot': return { t: neg ? 'top' : 'bot' };
    case 'not': return nnf(f.a, !neg);
    case 'and': return neg ? N('or', nnf(f.a, true), nnf(f.b, true)) : N('and', nnf(f.a), nnf(f.b));
    case 'or': return neg ? N('and', nnf(f.a, true), nnf(f.b, true)) : N('or', nnf(f.a), nnf(f.b));
    case 'imp': return neg ? N('and', nnf(f.a), nnf(f.b, true)) : N('or', nnf(f.a, true), nnf(f.b));
    case 'iff': return neg
      ? N('or', N('and', nnf(f.a), nnf(f.b, true)), N('and', nnf(f.a, true), nnf(f.b)))
      : N('or', N('and', nnf(f.a), nnf(f.b)), N('and', nnf(f.a, true), nnf(f.b, true)));
    case 'box': case 'O': return neg ? { t: 'dia', a: nnf(f.a, true) } : { t: 'box', a: nnf(f.a) };
    case 'dia': case 'P': return neg ? { t: 'box', a: nnf(f.a, true) } : { t: 'dia', a: nnf(f.a) };
    case 'F': return nnf({ t: 'O', a: { t: 'not', a: f.a } }, neg);
  }
  throw new Error('The modal checker cannot handle ' + f.t);
}
function nkey(f) {
  if (f._k) return f._k;
  let k;
  switch (f.t) {
    case 'lit': k = (f.pos ? '' : '~') + f.n; break;
    case 'top': k = 'T'; break;
    case 'bot': k = 'F'; break;
    case 'and': k = '(' + nkey(f.a) + '&' + nkey(f.b) + ')'; break;
    case 'or': k = '(' + nkey(f.a) + '|' + nkey(f.b) + ')'; break;
    case 'box': k = '[]' + nkey(f.a); break;
    case 'dia': k = '<>' + nkey(f.a); break;
  }
  f._k = k; return k;
}

function tableau(gamma, frame) {
  const refl = frame === 'T' || frame === 'S4';
  const trans = frame === 'S4';
  let steps = 0;
  function world(g, path) { return expand(g.slice(), new Map(), [], [], [], new Set(), path); }
  function expand(todo, lits, boxes, boxF, dias, seen, path) {
    if (++steps > 300000) throw new Error('LIMIT');
    while (todo.length) {
      const f = todo.pop(), k = nkey(f);
      if (seen.has(k)) continue;
      seen.add(k);
      switch (f.t) {
        case 'top': break;
        case 'bot': return null;
        case 'lit': if (lits.has(f.n) && lits.get(f.n) !== f.pos) return null; lits.set(f.n, f.pos); break;
        case 'and': todo.push(f.a, f.b); break;
        case 'or':
          for (const ch of [f.a, f.b]) {
            const r = expand([...todo, ch], new Map(lits), [...boxes], [...boxF], [...dias], new Set(seen), path);
            if (r) return r;
          }
          return null;
        case 'box': boxes.push(f.a); boxF.push(f); if (refl) todo.push(f.a); break;
        case 'dia': dias.push(f.a); break;
      }
    }
    const node = { lits, label: seen, children: [], refs: [] };
    const passed = trans ? [...boxes, ...boxF] : [...boxes];
    const succ = dias.map(d => [d, ...passed]);
    if (frame === 'D' && !dias.length && boxes.length) succ.push([...passed]);
    const np = [...path, node];
    for (const g of succ) {
      if (trans) {
        const ks = g.map(nkey);
        const anc = np.find(x => ks.every(k => x.label.has(k)));
        if (anc) { node.refs.push(anc); continue; }
      }
      const ch = world(g, np);
      if (!ch) return null;
      node.children.push(ch);
    }
    return node;
  }
  return world(gamma, []);
}

function treeToKripke(root, frame) {
  const worlds = [], id = new Map();
  (function vis(n) { id.set(n, worlds.length); worlds.push(n); n.children.forEach(vis); })(root);
  const N = worlds.length;
  const R = Array.from({ length: N }, () => new Array(N).fill(false));
  worlds.forEach(n => { n.children.forEach(c => R[id.get(n)][id.get(c)] = true); n.refs.forEach(r => R[id.get(n)][id.get(r)] = true); });
  if (frame === 'T' || frame === 'S4') for (let i = 0; i < N; i++) R[i][i] = true;
  if (frame === 'S4') for (let k = 0; k < N; k++) for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) if (R[i][k] && R[k][j]) R[i][j] = true;
  if (frame === 'D') for (let i = 0; i < N; i++) if (!R[i].some(Boolean)) R[i][i] = true;
  return { N, R, val: worlds.map(n => { const o = {}; n.lits.forEach((v, k) => { if (v) o[k] = true; }); return o; }) };
}

function evalK(f, M, w) {
  switch (f.t) {
    case 'atom': return !!M.val[w][f.n];
    case 'top': return true;
    case 'bot': return false;
    case 'not': return !evalK(f.a, M, w);
    case 'and': return evalK(f.a, M, w) && evalK(f.b, M, w);
    case 'or': return evalK(f.a, M, w) || evalK(f.b, M, w);
    case 'imp': return !evalK(f.a, M, w) || evalK(f.b, M, w);
    case 'iff': return evalK(f.a, M, w) === evalK(f.b, M, w);
    case 'box': case 'O': for (let u = 0; u < M.N; u++) if (M.R[w][u] && !evalK(f.a, M, u)) return false; return true;
    case 'F': for (let u = 0; u < M.N; u++) if (M.R[w][u] && evalK(f.a, M, u)) return false; return true;
    case 'dia': case 'P': for (let u = 0; u < M.N; u++) if (M.R[w][u] && evalK(f.a, M, u)) return true; return false;
  }
  throw new Error('Modal evaluation cannot handle ' + f.t);
}

function countDia(f) { if (!f || typeof f !== 'object') return 0; return (f.t === 'dia' ? 1 : 0) + countDia(f.a) + countDia(f.b); }

function modalCheck(prem, concl, frame, budget = 2e6) {
  const atoms = info([...prem, concl]).atoms;
  const verify = M => prem.every(p => evalK(p, M, 0)) && !evalK(concl, M, 0);
  if (frame === 'S5') {
    const g = [...prem.map(p => nnf(p)), nnf(concl, true)];
    const mMax = g.reduce((s, f) => s + countDia(f), 0) + 1;
    const a = atoms.length;
    let reached = 0;
    for (let m = 1; m <= mMax; m++) {
      if (Math.pow(2, m * a) > budget) break;
      reached = m;
      const R = Array.from({ length: m }, () => new Array(m).fill(true));
      for (let bits = 0; bits < Math.pow(2, m * a); bits++) {
        const val = Array.from({ length: m }, (_, w) => { const o = {}; atoms.forEach((x, i) => { if ((bits >>> (w * a + i)) & 1) o[x] = true; }); return o; });
        const M = { N: m, R, val };
        if (verify(M)) return { verdict: 'invalid', model: M, frame };
      }
    }
    if (reached === mMax) return { verdict: 'valid', proof: true, method: 's5', frame };
    return { verdict: 'unknown', frame, reason: `No countermodel with up to ${reached} worlds (a full check needs ${mMax}).` };
  }
  let node;
  try { node = tableau([...prem.map(p => nnf(p)), nnf(concl, true)], frame); }
  catch (e) { if (e.message === 'LIMIT') return { verdict: 'unknown', frame, reason: 'The tableau got too large to finish.' }; throw e; }
  if (!node) return { verdict: 'valid', proof: true, method: 'tableau', frame };
  const M = treeToKripke(node, frame);
  return { verdict: 'invalid', model: M, frame, verified: verify(M) };
}

/* ---------- categorical syllogisms ---------- */
const VALID_FORMS = {
  1: { AAA: 'Barbara', EAE: 'Celarent', AII: 'Darii', EIO: 'Ferio', AAI: 'Barbari*', EAO: 'Celaront*' },
  2: { EAE: 'Cesare', AEE: 'Camestres', EIO: 'Festino', AOO: 'Baroco', EAO: 'Cesaro*', AEO: 'Camestrop*' },
  3: { IAI: 'Disamis', AII: 'Datisi', OAO: 'Bocardo', EIO: 'Ferison', AAI: 'Darapti*', EAO: 'Felapton*' },
  4: { AEE: 'Calemes', IAI: 'Dimatis', EIO: 'Fresison', AAI: 'Bamalip*', AEO: 'Calemos*', EAO: 'Fesapo*' },
};
function classifyCat(f, top = true) {
  const p1 = (g, v) => g.t === 'pred' && g.args.length === 1 && g.args[0] === v;
  if (f.t === 'all' && f.a.t === 'imp' && p1(f.a.a, f.v)) {
    const b = f.a;
    if (p1(b.b, f.v)) return { form: 'A', S: b.a.p, P: b.b.p };
    if (b.b.t === 'not' && p1(b.b.a, f.v)) return { form: 'E', S: b.a.p, P: b.b.a.p };
  }
  if (f.t === 'some' && f.a.t === 'and' && p1(f.a.a, f.v)) {
    const b = f.a;
    if (p1(b.b, f.v)) return { form: 'I', S: b.a.p, P: b.b.p };
    if (b.b.t === 'not' && p1(b.b.a, f.v)) return { form: 'O', S: b.a.p, P: b.b.a.p };
  }
  if (f.t === 'not') {
    const g = f.a;
    if (g.t === 'some') { const c = classifyCat(g, false); if (c && c.form === 'I') return { form: 'E', S: c.S, P: c.P }; }
    if (g.t === 'all') { const c = classifyCat(g, false); if (c && c.form === 'A') return { form: 'O', S: c.S, P: c.P }; }
    if (top && g.t === 'pred' && g.args.length === 1) return { form: 'E', S: '#' + g.args[0], P: g.p, singular: true };
  }
  if (top && f.t === 'pred' && f.args.length === 1) return { form: 'A', S: '#' + f.args[0], P: f.p, singular: true };
  return null;
}
const CAT_WORDS = { A: 'All S are P', E: 'No S are P', I: 'Some S are P', O: 'Some S are not P' };

function syllogismCheck(prem, concl) {
  const all = [...prem, concl];
  const cats = all.map(f => classifyCat(f));
  const bad = cats.findIndex(c => !c);
  if (bad >= 0) return { applicable: false, reason: `“${show(all[bad])}” isn't a categorical statement (All / No / Some … are …).` };
  if (prem.length !== 2) return { applicable: false, reason: `A syllogism has exactly two premises; this argument has ${prem.length}.` };
  const terms = [...new Set(cats.flatMap(c => [c.S, c.P]))];
  const cc = cats[2];
  const S = cc.S, P = cc.P;
  if (terms.length !== 3) return { applicable: false, reason: `A syllogism uses exactly three terms; this argument has ${terms.length}.` };
  const M = terms.find(t => t !== S && t !== P);
  const has = (c, t) => c.S === t || c.P === t;
  let iMaj = cats.slice(0, 2).findIndex(c => has(c, P) && has(c, M));
  let iMin = cats.slice(0, 2).findIndex((c, i) => i !== iMaj && has(c, S) && has(c, M));
  if (iMaj < 0 || iMin < 0) return { applicable: false, reason: 'Each premise must link the middle term to one of the conclusion’s terms.' };
  const maj = cats[iMaj], min = cats[iMin];
  const fig = maj.S === M ? (min.P === M ? 1 : 3) : (min.P === M ? 2 : 4);
  const mood = maj.form + min.form + cc.form;
  // region model: bit0 S, bit1 P, bit2 M
  const bit = { [S]: 1, [P]: 2, [M]: 4 };
  const inT = (r, t) => !!(r & bit[t]);
  const sat = (c, occ) => {
    const regs = [...Array(8).keys()].filter(r => inT(r, c.S) && (c.form === 'A' || c.form === 'O' ? !inT(r, c.P) : inT(r, c.P)));
    const any = regs.some(r => occ & (1 << r));
    return c.form === 'A' || c.form === 'E' ? !any : any;
  };
  const singulars = terms.filter(t => t.startsWith('#'));
  const ok = (occ, imp) => {
    for (const t of singulars) { const n = [...Array(8).keys()].filter(r => inT(r, t) && (occ & (1 << r))).length; if (n !== 1) return false; }
    if (imp) for (const t of terms) if (![...Array(8).keys()].some(r => inT(r, t) && (occ & (1 << r)))) return false;
    return true;
  };
  let modern = null, trad = null;
  for (let occ = 0; occ < 256; occ++) {
    if (sat(maj, occ) && sat(min, occ) && !sat(cc, occ)) {
      if (modern === null && ok(occ, false)) modern = occ;
      if (trad === null && ok(occ, true)) trad = occ;
    }
  }
  // diagram for premises: shaded regions + X marks
  const shaded = [];
  [maj, min].forEach(c => { if (c.form === 'A' || c.form === 'E') for (let r = 0; r < 8; r++) if (inT(r, c.S) && (c.form === 'A' ? !inT(r, c.P) : inT(r, c.P))) shaded.push(r); });
  const marks = [];
  [maj, min].forEach(c => {
    if (c.form === 'I' || c.form === 'O' || (c.singular)) {
      const regs = [...Array(8).keys()].filter(r => inT(r, c.S) && (c.form === 'O' ? !inT(r, c.P) : (c.form === 'E' ? !inT(r, c.P) : inT(r, c.P))) && !shaded.includes(r));
      if (!c.singular) marks.push(regs);
    }
  });
  return {
    applicable: true, S, P, M, mood, fig, maj, min, conc: cc, iMaj, iMin,
    name: VALID_FORMS[fig][mood] || null,
    modernValid: modern === null, tradValid: trad === null,
    counterOcc: modern, shaded: [...new Set(shaded)], marks, singulars,
  };
}

/* ---------- flattening between systems ---------- */
function makeAllocator(reserved) {
  const used = new Set(reserved);
  const avoid = new Set(['I', 'V']);
  return {
    used,
    take(words) {
      const ws = (words || []).map(w => String(w).toUpperCase().replace(/[^A-Z]/g, '')).filter(Boolean);
      for (const w of ws.slice(0, 1)) for (const ch of w) if (!used.has(ch) && !avoid.has(ch)) { used.add(ch); return ch; }
      for (const w of ws.slice(1)) if (!used.has(w[0]) && !avoid.has(w[0])) { used.add(w[0]); return w[0]; }
      for (const ch of 'ABCDEGHJKLMNQRSTUWXYZ') if (!used.has(ch)) { used.add(ch); return ch; }
      let i = 1; while (used.has('A' + i)) i++; used.add('A' + i); return 'A' + i;
    },
  };
}
function lettersIn(fs) {
  const s = new Set();
  fs.forEach(f => walk(f, g => { if (g.t === 'atom') s.add(g.n); if (g.t === 'pred') s.add(g.p); }));
  return s;
}
function walk(f, fn) { fn(f); if (f.a) walk(f.a, fn); if (f.b) walk(f.b, fn); }

function flatten(fs, D, keep) {
  // keep(f) → true if node type is understood by target system
  const reserved = lettersIn(fs);
  ['O', 'P', 'F'].forEach(x => reserved.add(x));
  const alloc = makeAllocator(reserved);
  const map = new Map(), added = [];
  const atoms = { ...(D.atoms || {}) };
  function rec(f) {
    if (keep(f)) {
      if (f.a && f.b) return { t: f.t, a: rec(f.a), b: rec(f.b) };
      if (f.a) return { ...f, a: rec(f.a) };
      return f;
    }
    const k = show(f);
    if (!map.has(k)) {
      const gloss = eng(f, D, true);
      const words = gloss.split(/[^A-Za-z]+/).filter(w => w.length > 3 && !/^(that|every|there|least|such|case|obligatory|permissible|forbidden|necessarily|possibly|either)$/i.test(w));
      const n = alloc.take(words);
      map.set(k, n); atoms[n] = gloss; added.push({ n, src: k, gloss });
    }
    return L.atom(map.get(k));
  }
  return { fs: fs.map(rec), D: { atoms, preds: D.preds || {}, consts: D.consts || {} }, added };
}
const keepPL = f => PL_TYPES.has(f.t);
const keepModal = f => PL_TYPES.has(f.t) || MODAL_TYPES.has(f.t);
const keepFOL = f => PL_TYPES.has(f.t) || f.t === 'pred' || f.t === 'all' || f.t === 'some';

/* ---------- whole-argument analysis ---------- */
const FRAME_INFO = {
  K: 'K — the minimal modal logic: no assumptions about accessibility.',
  D: 'D (standard deontic logic) — every world has an ideal alternative, so whatever is obligatory is permissible: O(p) → P(p). It does not assume obligations are met.',
  T: 'T — accessibility is reflexive, so what is necessary (or obligatory) is actually true: □p → p.',
  S4: 'S4 — reflexive and transitive: □p → p and □p → □□p.',
  S5: 'S5 — every world sees every world: modalities collapse, ◇p → □◇p.',
};

function decideBest(I, syl) {
  if (I.modal) return 'modal';
  if (I.quant) return syl && syl.applicable && !syl.singulars.length ? 'syl' : 'fol';
  return 'pl';
}

function analyzeArgument(master, frameChoice) {
  const prem = master.premises.map(p => p.f), concl = master.conclusion.f;
  const all = [...prem, concl];
  const I = info(all);
  const D = master.dict;
  const views = {};

  // Propositional
  const fpl = flatten(all, D, keepPL);
  const plPrem = fpl.fs.slice(0, -1), plConc = fpl.fs[fpl.fs.length - 1];
  const plRes = plCheck(plPrem, plConc);
  views.pl = { key: 'pl', title: 'Propositional', applicable: true, prem: plPrem, conc: plConc, D: fpl.D, added: fpl.added, res: plRes, verdict: plRes.verdict };
  if (plRes.verdict === 'invalid') views.pl.missing = findMissingPremises(plPrem, plConc, fpl.added.map(x => x.n));

  // Syllogistic
  let syl = null;
  if (I.quant && !I.modal) {
    try { syl = syllogismCheck(prem, concl); } catch (e) { syl = { applicable: false, reason: e.message }; }
  } else syl = { applicable: false, reason: I.modal ? 'Syllogistic logic has no modal or deontic operators.' : 'There are no “all / no / some” statements here: the argument is built from whole sentences, so syllogistic logic has nothing to work on.' };
  views.syl = { key: 'syl', title: 'Syllogistic', applicable: !!syl.applicable, prem, conc: concl, D, res: syl,
    verdict: syl.applicable ? (syl.modernValid ? 'valid' : syl.tradValid ? 'valid-import' : 'invalid') : 'na' };

  // Predicate
  const ffol = flatten(all, D, keepFOL);
  const fPrem = ffol.fs.slice(0, -1), fConc = ffol.fs[ffol.fs.length - 1];
  let folRes;
  if (plRes.verdict === 'valid') folRes = { verdict: 'valid', proof: true, method: 'pl' };
  else { try { folRes = folCheck(fPrem, fConc); } catch (e) { folRes = { verdict: 'unknown', reason: e.message }; } }
  views.fol = { key: 'fol', title: 'Predicate', applicable: true, prem: fPrem, conc: fConc, D: ffol.D, added: ffol.added, res: folRes, verdict: folRes.verdict };

  // Modal
  const fm = flatten(all, D, keepModal);
  const mPrem = fm.fs.slice(0, -1), mConc = fm.fs[fm.fs.length - 1];
  const defaultFrame = I.deon ? 'D' : 'S5';
  const frame = frameChoice || master.frame || defaultFrame;
  const frames = {};
  ['K', 'D', 'T', 'S4', 'S5'].forEach(fr => {
    if (plRes.verdict === 'valid') { frames[fr] = { verdict: 'valid', proof: true, method: 'pl', frame: fr }; return; }
    try { frames[fr] = modalCheck(mPrem, mConc, fr); } catch (e) { frames[fr] = { verdict: 'unknown', reason: e.message, frame: fr }; }
  });
  views.modal = { key: 'modal', title: I.deon && !I.alet ? 'Deontic' : 'Modal', applicable: true, prem: mPrem, conc: mConc, D: fm.D, added: fm.added,
    res: frames[frame], frames, frame, defaultFrame, verdict: frames[frame].verdict, deon: I.deon, alet: I.alet };

  let best = master.best && views[master.best] && views[master.best].applicable ? master.best : decideBest(I, syl);
  if (best === 'syl' && !views.syl.applicable) best = decideBest(I, syl);
  return { views, best, info: I };
}

const Logic = { L, makeAllocator };
/* export for node tests */
if (typeof module !== 'undefined') module.exports = { L, parseFormula, show, eng, sentence, info, plCheck, findMissingPremises, folCheck, modalCheck, syllogismCheck, flatten, analyzeArgument, makeAllocator, CAT_WORDS, FRAME_INFO, evalK };

/* ================= Argument Lab — rule-based English reader ================= */
'use strict';

const EN = (() => {
  const STOP = new Set(('a an the is are am was were be been being do does did done will would shall can could it its that this these those ' +
    'there you your i we they them one always still also just really indeed then to of which who whom so very ' +
    'he she him her his hers their get gets got getting become becomes became').split(' '));
  const PRON = new Set(['he', 'she', 'him', 'her']);
  const SUBJ = new Set(['it', 'he', 'she', 'they', 'we', 'you', 'i', 'there', 'the', 'this', 'some', 'all', 'no', 'every', 'each']);
  const NOSPLIT_BEFORE = new Set(['that', 'to', 'of', 'in', 'on', 'at', 'with', 'for', 'by', 'from', 'and', 'or', 'than', 'as', 'if', 'when',
    'whether', 'because', 'since', 'not', 'is', 'are', 'was', 'were', 'be', 'been', 'being', 'a', 'an', 'the', 'do', 'does', 'did', 'never', 'always']);
  const FUNC = new Set(('if then all every each some no not any only either neither both since because therefore so thus hence it he she they we you ' +
    'i the a an this that there when whenever unless although though while but and or still yet given suppose assuming necessarily possibly').split(' '));
  const VERBISH = new Set(['is', 'was', 'are', 'has', 'have', 'does', 'did', 'do', 'must', 'may', 'might', 'can', 'will', 'would', 'should', 'ought', 'never', 'always', 'cannot', 'could']);
  const IRREG = { men: 'man', women: 'woman', people: 'person', children: 'child', mice: 'mouse', feet: 'foot', teeth: 'tooth', geese: 'goose',
    is: 'be', are: 'be', am: 'be', was: 'be', were: 'be', has: 'have', had: 'have', does: 'do', did: 'do', wore: 'wear', worn: 'wear', gods: 'god', socrates: 'socrates' };
  const KEEP_S = new Set(['socrates', 'always', 'yes', 'gas', 'bus', 'this', 'thus', 'its', 'less', 'news', 'species', 'series', 'physics', 'ethics', 'mathematics']);

  function stem(w) {
    if (IRREG[w]) return IRREG[w];
    if (KEEP_S.has(w)) return w;
    if (w.length > 4 && w.endsWith('ies')) return w.slice(0, -3) + 'y';
    if (w.length > 5 && w.endsWith('ing')) { let s = w.slice(0, -3); if (/([^aeiouls])\1$/.test(s)) s = s.slice(0, -1); return s; }
    if (w.length > 4 && w.endsWith('ly')) return w.slice(0, -2);
    if (w.length > 4 && w.endsWith('ed')) { let s = w.slice(0, -2); if (/([^aeiouls])\1$/.test(s)) s = s.slice(0, -1); return s; }
    if (w.length > 3 && /(ss|x|z|ch|sh)es$/.test(w)) return w.slice(0, -2);
    if (w.length > 3 && w.endsWith('s') && !w.endsWith('ss') && !w.endsWith('us') && !w.endsWith('is')) return w.slice(0, -1);
    return w;
  }
  function singularPhrase(p) { return p.split(' ').map(w => (IRREG[w] && !VERBISH.has(w) ? IRREG[w] : stem(w))).join(' '); }
  const article = w => (/^[aeiou]/.test(w) ? 'an' : 'a');
  const cap = s => s.charAt(0).toUpperCase() + s.slice(1);

  function prep(text) {
    return text.replace(/[’‘`]/g, "'").replace(/[“”]/g, '"').replace(/\r/g, '')
      .replace(/\b(it|he|she|that|there|what|who)'s\b/gi, '$1 is')
      .replace(/\bcan't\b/gi, 'cannot').replace(/\bwon't\b/gi, 'will not').replace(/\bshan't\b/gi, 'shall not')
      .replace(/\b(\w+)n't\b/gi, '$1 not').replace(/\b(\w+)'re\b/gi, '$1 are').replace(/\bI'm\b/g, 'I am')
      .replace(/\b(\w+)'ll\b/gi, '$1 will').replace(/\b(\w+)'ve\b/gi, '$1 have')
      .replace(/\balthought\b/gi, 'although').replace(/\bcan not\b/gi, 'cannot');
  }

  function detectNames(text) {
    const names = new Set(), schem = new Set();
    const sents = text.replace(/([.!?;:])\s+/g, '$1\n').split(/\n+/);
    sents.forEach(s => {
      const words = s.match(/[A-Za-z][A-Za-z']*/g) || [];
      words.forEach((w, i) => {
        if (w.length === 1) {
          if (w === 'I') return;
          if (w === 'A' && words[i + 1] && /^[a-z]/.test(words[i + 1])) return;
          if (/[A-Z]/.test(w)) schem.add(w.toLowerCase());
          return;
        }
        if (!/^[A-Z][a-z]/.test(w) || FUNC.has(w.toLowerCase())) return;
        const nx = (words[i + 1] || '').toLowerCase();
        if (i > 0) { names.add(w.toLowerCase()); return; }
        if (VERBISH.has(nx) || (/^[a-z]/.test(words[i + 1] || '') && nx.length > 3 && nx.endsWith('s') && !nx.endsWith('ss'))) names.add(w.toLowerCase());
      });
    });
    return { names, schem };
  }

  /* ---------- main entry ---------- */
  function read(rawText, opts = {}) {
    const mustMode = opts.mustMode || 'deontic';
    const text = prep(rawText.trim());
    const { names, schem } = detectNames(text);
    const nameList = [...names];
    const ctx = { names, schem, defaultName: nameList[0] || null, mustMode, atoms: new Map(), preds: new Map(), consts: new Map(), terms: [], notes: [], usedMust: false };
    const lowText = text.toLowerCase();
    ctx.catMode = /(^|[\n.;,]\s*|\b(?:therefore|so|thus|hence|that)\s+)(all|every|each|no|some|any|only|not all|not every)\s+[a-z]/m.test(lowText);

    // split into sentences
    const sents = text.replace(/([.!?])\s+/g, '$1\n').split(/\n+/).map(s => s.trim().replace(/[.!?]+$/, '').trim()).filter(Boolean).map(s => s.toLowerCase().replace(/^(necessarily|possibly|it is necessary that|it is possible that),\s+/, '$1 ').replace(/\b(?:must|should) have been\b/g, 'was').replace(/\b(?:must|should) have (?=\w+(?:ed|en|t)\b)/g, ''));
    let premChunks = [], conc = null;
    const CONC = /(^|,\s*|\s)(therefore|thus|hence|so|consequently|ergo|it follows that|which means that|which means|we can conclude that|this shows that)\b\s*,?\s*/;
    sents.forEach(s => {
      const m = CONC.exec(s);
      if (m) {
        const before = s.slice(0, m.index).replace(/[,;]\s*$/, '').trim();
        if (before) premChunks.push(before);
        if (conc) premChunks.push(conc);
        conc = s.slice(m.index + m[0].length).trim();
      } else premChunks.push(s);
    });
    if (!conc) {
      // "since A, B" / "B because A"
      const last = premChunks[premChunks.length - 1] || '';
      let m;
      if ((m = /^(?:since|because|given that|as) (.+)$/.exec(last))) {
        const sp = splitCond(m[1], ctx);
        if (sp) { premChunks.pop(); premChunks.push(sp[0]); conc = sp[1]; }
      } else if ((m = /^(.+?) because (.+)$/.exec(last))) { premChunks.pop(); premChunks.push(m[2]); conc = m[1]; }
    }
    if (!conc) {
      if (premChunks.length > 1) conc = premChunks.pop();
      else { conc = premChunks.pop() || ''; ctx.notes.push('No premises found, so this is checked as a single statement (is it a logical truth?).'); }
    }
    const premTexts = premChunks.flatMap(c => splitPremiseChunk(c, ctx));

    const premises = premTexts.map(s => ({ src: s, c: parseClause(s, ctx) }));
    const conclusion = { src: conc, c: parseClause(conc, ctx) };
    return finish(premises, conclusion, ctx);
  }

  /* ---------- splitting ---------- */
  const COND_START = /^(if|whenever|when|unless|although|though|even though|while|whilst|since|because|provided that|providing that|assuming|given that|supposing|suppose|in case)\b/;
  function isComplete(s, ctx) {
    const m = COND_START.exec(s);
    if (!m) return true;
    const rest = s.slice(m[0].length).trim();
    return !!splitCond(rest, ctx);
  }
  function splitPremiseChunk(s, ctx) {
    const parts = s.split(/\s*(?:;|,\s*but\s+|,\s*still\s*,?\s*|,\s*however\s*,?\s*|,\s*and yet\s+|,\s*yet\s+|,\s*moreover\s*,?\s*|,\s*furthermore\s*,?\s*|,\s*also\s+)\s*/).filter(Boolean);
    const out = [];
    parts.forEach(p => {
      const pieces = p.split(/\s*,\s*/).filter(Boolean);
      let buf = '';
      pieces.forEach(pc => {
        const joinPrev = /^(then|and|or|but|nor)\b/.test(pc) || /^(to|not to)\b/.test(pc);
        if (!buf && joinPrev && out.length) { buf = out.pop() + ', ' + pc; }
        else buf = buf ? buf + ', ' + pc : pc;
        if (isComplete(buf, ctx)) { out.push(buf); buf = ''; }
      });
      if (buf) out.push(buf);
    });
    return out.map(x => x.replace(/^(and|but|still|also|moreover|furthermore|however)\s+/, '').trim()).filter(Boolean);
  }
  function headSplit(s, ctx) {
    const w = s.split(/\s+/);
    for (let i = 2; i < w.length; i++) {
      if ((SUBJ.has(w[i]) || ctx.names.has(w[i])) && !NOSPLIT_BEFORE.has(w[i - 1])) return [w.slice(0, i).join(' '), w.slice(i).join(' ')];
    }
    return null;
  }
  function splitCond(rest, ctx) {
    let m = /^(.+?),?\s+then\s+(.+)$/.exec(rest);
    if (m) return [m[1].replace(/,$/, ''), m[2]];
    const i = rest.indexOf(', ');
    if (i > 0) return [rest.slice(0, i), rest.slice(i + 2)];
    return headSplit(rest, ctx);
  }
  function splitOn(s, seps) {
    let best = null;
    for (const sep of seps) { const i = s.indexOf(sep); if (i > 0 && (!best || i < best.i)) best = { i, sep }; }
    return best ? [s.slice(0, best.i).trim(), s.slice(best.i + best.sep.length).trim()] : null;
  }
  function splitIf(s) {
    const re = / if /g; let m;
    while ((m = re.exec(s))) {
      const before = s.slice(0, m.index);
      if (/(\bonly|\beven|\bas|\band only)$/.test(before)) continue;
      if (/^and only if /.test(s.slice(m.index + 1))) continue;
      if (m.index > 0) return [before.trim(), s.slice(m.index + 4).trim()];
    }
    return null;
  }

  /* ---------- ellipsis repair for coordination ---------- */
  const NEG_RE = /\b(not|cannot|never)\b/;
  const removeNeg = s => s.replace(/\bcannot\b/, 'can').replace(/\b(not|never)\s+/, '').replace(/\s+/g, ' ').trim();
  function fixEllipsis(a, b, ctx) {
    const bt = b.trim();
    if (/^(not to|to not|to)\s/.test(bt)) {
      const i = a.indexOf(' to ');
      if (i > 0) {
        let pre = a.slice(0, i);
        const neg = NEG_RE.test(pre);
        if (neg) pre = removeNeg(pre);
        return { a: neg ? removeNeg(a) : a, b: pre + ' ' + bt, neg };
      }
    }
    if (/^(permissible|permitted|obligatory|forbidden|required|necessary|possible|impermissible|allowed|ok|okay|wrong|mandatory)\b/.test(bt)) return { a, b: 'it is ' + bt, neg: false };
    const fa = a.split(' ')[0], fb = bt.split(' ')[0];
    if ((SUBJ.has(fa) || ctx.names.has(fa)) && !SUBJ.has(fb) && !ctx.names.has(fb) &&
      (VERBISH.has(fb) || (fb.length > 2 && fb.endsWith('s') && !fb.endsWith('ss')))) return { a, b: fa + ' ' + bt, neg: false };
    return { a, b: bt, neg: false };
  }

  /* ---------- clause parsing ---------- */
  const N = {
    not: a => ({ t: 'not', a }), and: (a, b) => ({ t: 'and', a, b }), or: (a, b) => ({ t: 'or', a, b }),
    imp: (a, b) => ({ t: 'imp', a, b }), iff: (a, b) => ({ t: 'iff', a, b }), mod: (t, a) => ({ t, a }),
  };
  function clean(s) {
    return s.replace(/\s+/g, ' ').replace(/^[,;:\s]+|[,;:.!?\s]+$/g, '')
      .replace(/^(?:and|but|still|yet|also|moreover|furthermore|however|so|thus|hence|therefore),?\s+/, '').trim();
  }
  function coord(kind, a, b, ctx) {
    const r = fixEllipsis(a, b, ctx);
    const node = N[kind](parseClause(r.a, ctx), parseClause(r.b, ctx));
    return r.neg ? N.not(node) : node;
  }
  function inflect(subj, vp) {
    const w = vp.split(' ');
    if (!w[0]) return subj;
    const third = !['you', 'they', 'we', 'i'].includes(subj);
    if (third) {
      const v = w[0];
      const irr = { be: 'is', have: 'has', do: 'does', go: 'goes' };
      if (irr[v]) w[0] = irr[v];
      else if (!/s$/.test(v) || /ss$/.test(v)) w[0] = /(s|sh|ch|x|z|o)$/.test(v) ? v + 'es' : (/[^aeiou]y$/.test(v) ? v.slice(0, -1) + 'ies' : v + 's');
    } else if (w[0] === 'be') w[0] = 'are';
    return subj + ' ' + w.join(' ');
  }

  function parseClause(raw, ctx) {
    const s = clean(raw);
    if (!s) throw new Error('Empty sentence');
    let m, sp;
    if ((m = /^it is not (?:the case|true) that (.+)$/.exec(s)) || (m = /^it is false that (.+)$/.exec(s))) return N.not(parseClause(m[1], ctx));
    if ((m = /^neither (.+?) nor (.+)$/.exec(s))) { const r = fixEllipsis(m[1], m[2], ctx); return N.and(N.not(parseClause(r.a, ctx)), N.not(parseClause(r.b, ctx))); }
    // wide-scope modal prefixes come before any connective split ("Necessarily, if A then B")
    if ((m = /^it is impossible that (.+)$/.exec(s))) return N.not(N.mod('dia', parseClause(m[1], ctx)));
    if ((m = /^(?:it is )?(?:logically )?necessar(?:y|ily true) that (.+)$/.exec(s)) || (m = /^necessarily,? (.+)$/.exec(s))) return N.mod('box', parseClause(m[1], ctx));
    if ((m = /^(?:it is )?(?:logically )?possible that (.+)$/.exec(s)) || (m = /^possibly,? (.+)$/.exec(s))) return N.mod('dia', parseClause(m[1], ctx));
    if ((sp = splitOn(s, [' if and only if ', ' iff ', ' just in case ', ' exactly when ']))) return N.iff(parseClause(sp[0], ctx), parseClause(sp[1], ctx));
    if ((m = /^(?:if|whenever|when|provided that|providing that|assuming that|assuming|given that|supposing that|suppose that|in case) (.+)$/.exec(s)) && (sp = splitCond(m[1], ctx)))
      return N.imp(parseClause(sp[0], ctx), parseClause(sp[1], ctx));
    if ((m = /^unless (.+)$/.exec(s)) && (sp = splitCond(m[1], ctx))) return N.imp(N.not(parseClause(sp[0], ctx)), parseClause(sp[1], ctx));
    if ((m = /^(?:although|though|even though|while|whilst) (.+)$/.exec(s)) && (sp = splitCond(m[1], ctx))) {
      const pb = parseClause(sp[1], ctx);
      let pa = parseClause(sp[0], ctx);
      pa = fillEllipsis(pa, pb);
      return N.and(pa, pb);
    }
    if ((m = /^(?:since|because) (.+)$/.exec(s)) && (sp = splitCond(m[1], ctx))) return N.and(parseClause(sp[0], ctx), parseClause(sp[1], ctx));
    if ((m = /^either (.+?) or (.+)$/.exec(s))) return coord('or', m[1], m[2], ctx);
    if ((m = /^both (.+?) and (.+)$/.exec(s))) return coord('and', m[1], m[2], ctx);

    // definitions: "X is a Y that is Z", "X means Z"
    if ((m = /^(.+?) (?:is defined as|means that|means|is when) (.+)$/.exec(s)) || (m = /^((?!if |all |some |no |every |each )[a-z][a-z ]*?) is (?:a|an) [a-z ]+? (?:that|which) (?:is )?(.+)$/.exec(s))) {
      const subj = m[1].trim();
      if (!ctx.names.has(subj) && !SUBJ.has(subj)) {
        const node = atomOf(subj, ctx);
        let body = m[2].trim();
        body = body.replace(/^(.*?\b(?:permissible|obligatory|forbidden)\b.*?)\s+(?=(?:permissible|obligatory|forbidden)\b)/, (x, a) => (/\b(and|or)$/.test(a.trim()) ? x : a + ' and '));
        if (/^(permissible|obligatory|forbidden|possible|necessary)\b/.test(body)) body = 'it is ' + body;
        ctx.terms.push({ text: subj, node });
        return N.iff(node, parseClause(body, ctx));
      }
    }
    // a defined term used as subject: "X cannot be ..." → X → (it cannot be ...)
    for (const term of ctx.terms) if (s.startsWith(term.text + ' ')) return N.imp(term.node, parseClause('it ' + s.slice(term.text.length + 1), ctx));

    if ((sp = splitOn(s, [', but ', ', and ', ', yet ', ', although ', ', though ', ', while ']))) return N.and(parseClause(sp[0], ctx), parseClause(sp[1], ctx));
    if ((sp = splitOn(s, [', or ']))) return coord('or', sp[0], sp[1], ctx);
    if ((sp = splitOn(s, [' only if ']))) return N.imp(parseClause(sp[0], ctx), parseClause(sp[1], ctx));
    if ((sp = splitOn(s, [' unless ']))) return N.imp(N.not(parseClause(sp[1], ctx)), parseClause(sp[0], ctx));
    if ((sp = splitIf(s))) return N.imp(parseClause(sp[1], ctx), parseClause(sp[0], ctx));
    if ((sp = splitOn(s, [' whenever ', ' when ', ' provided that ', ' as long as ', ' in case ']))) return N.imp(parseClause(sp[1], ctx), parseClause(sp[0], ctx));
    if ((sp = splitOn(s, [' or ']))) return coord('or', sp[0], sp[1], ctx);
    if ((sp = splitOn(s, [' and ', ' but ']))) return coord('and', sp[0], sp[1], ctx);

    // sentential modal / deontic prefixes
    if ((m = /^(?:it is |it's )?(?:morally )?(?:permissible|permitted|allowed|acceptable|ok|okay|fine) (?:that |to |for (\w+) to )(.+)$/.exec(s))) return N.mod('P', parseClause((m[1] ? m[1] + ' ' : '') + m[2], ctx));
    if ((m = /^(?:it is )?(?:morally )?(?:obligatory|required|mandatory|compulsory|a duty|our duty) (?:that |to |for (\w+) to )(.+)$/.exec(s))) return N.mod('O', parseClause((m[1] ? m[1] + ' ' : '') + m[2], ctx));
    if ((m = /^(?:it is )?(?:morally )?(?:forbidden|prohibited|impermissible|not permissible|not permitted|wrong) (?:that |to |for (\w+) to )(.+)$/.exec(s))) return N.mod('F', parseClause((m[1] ? m[1] + ' ' : '') + m[2], ctx));
    if ((m = /^it is impossible that (.+)$/.exec(s))) return N.not(N.mod('dia', parseClause(m[1], ctx)));
    if ((m = /^(?:it is )?(?:logically )?necessar(?:y|ily true) that (.+)$/.exec(s)) || (m = /^necessarily,? (.+)$/.exec(s))) return N.mod('box', parseClause(m[1], ctx));
    if ((m = /^(?:it is )?(?:logically )?possible that (.+)$/.exec(s)) || (m = /^possibly,? (.+)$/.exec(s))) return N.mod('dia', parseClause(m[1], ctx));

    // categorical statements
    if (ctx.catMode) { const c = categorical(s, ctx); if (c) return c; }

    // embedded modal verbs: "Ralph must wear…", "he is allowed to…"
    if ((m = /^(.+?) (must not|may not|should not|ought not to|is not allowed to|are not allowed to|is not permitted to|are not permitted to|is forbidden to|are forbidden to|must|has to|have to|ought to|should|is required to|are required to|is obliged to|is obligated to|is allowed to|are allowed to|is permitted to|are permitted to|may)(?:\s+(.*))?$/.exec(s))) {
      const subj = m[1], modal = m[2], vp = (m[3] || '').trim();
      if (subj.split(' ').length <= 4 && !/\b(if|when|that|and|or)\b/.test(subj)) {
        if (/^must$|^has to$|^have to$|^ought to$|^should$/.test(modal) && /^be\b/.test(vp)) {
          return parseClause(inflect(subj, vp), ctx); // epistemic "must be"
        }
        if (!vp) return { t: 'ellip', mod: /allowed|permitted|may/.test(modal) ? 'P' : 'O', neg: /not/.test(modal) };
        const body = () => parseClause(inflect(subj, vp), ctx);
        const isMust = /^(must|has to|have to|ought to|should|is required to|are required to|is obliged to|is obligated to)$/.test(modal);
        if (isMust) { ctx.usedMust = true; return ctx.mustMode === 'plain' ? body() : N.mod('O', body()); }
        if (/^must not|^should not|^ought not to/.test(modal)) { ctx.usedMust = true; return ctx.mustMode === 'plain' ? N.not(body()) : N.mod('O', N.not(body())); }
        if (/not allowed|not permitted|may not/.test(modal)) return N.not(N.mod('P', body()));
        if (/forbidden/.test(modal)) return N.mod('F', body());
        return N.mod('P', body());
      }
    }
    if (ctx.catMode) { const c = singular(s, ctx); if (c) return c; }
    return atomOf(s, ctx);
  }
  function fillEllipsis(pa, pb) {
    if (!pa || pa.t !== 'ellip') return pa;
    const core = n => (n.t === 'imp' ? core(n.b) : n.a && !n.b ? core(n.a) : n.t === 'and' || n.t === 'or' ? core(n.a) : n);
    const c = core(pb);
    const body = pa.neg ? N.not(c) : c;
    return N.mod(pa.mod, body);
  }

  /* ---------- categorical & singular ---------- */
  function predOf(phrase, kind, ctx) {
    let p = phrase.trim().replace(/^(?:a|an|the)\s+/, '');
    const hadArticle = /^(?:a|an)\s/.test(phrase.trim());
    let sing = singularPhrase(p);
    let tpl;
    if (kind === 'verb') tpl = '{0} ' + p;
    else {
      const noun = kind === 'term' || hadArticle || sing !== p;
      tpl = noun ? '{0} is ' + article(sing) + ' ' + sing : '{0} is ' + p;
    }
    const key = kind === 'verb' ? p.split(' ').map(stem).join(' ') : sing;
    if (!ctx.preds.has(key)) ctx.preds.set(key, { key, tpl, order: ctx.preds.size, words: sing.split(' ') });
    return key;
  }
  const P1 = (key, arg) => ({ t: 'cpred', key, arg });
  function categorical(s, ctx) {
    let m;
    const term = x => predOf(x, 'term', ctx);
    const pr = x => predOf(x, 'pred', ctx);
    const A = (S, P, neg) => ({ t: 'all', v: 'x', a: N.imp(P1(S, 'x'), neg ? N.not(P1(P, 'x')) : P1(P, 'x')) });
    const I = (S, P, neg) => ({ t: 'some', v: 'x', a: N.and(P1(S, 'x'), neg ? N.not(P1(P, 'x')) : P1(P, 'x')) });
    if ((m = /^not (?:all|every) (.+?) (?:are|is) (.+)$/.exec(s))) return I(term(m[1]), pr(m[2]), true);
    if ((m = /^(?:all|every|each|any) (.+?) (?:are|is) (not )?(.+)$/.exec(s))) return A(term(m[1]), pr(m[3]), !!m[2]);
    if ((m = /^no (.+?) (?:is|are) (.+)$/.exec(s))) return A(term(m[1]), pr(m[2]), true);
    if ((m = /^some (.+?) (?:is|are) not (.+)$/.exec(s))) return I(term(m[1]), pr(m[2]), true);
    if ((m = /^some (.+?) (?:is|are) (.+)$/.exec(s))) return I(term(m[1]), pr(m[2]), false);
    if ((m = /^only (.+?) (?:are|is) (.+)$/.exec(s))) return A(term(m[2]), term(m[1]), false);
    if ((m = /^(?:all|every|each|any) (\w+) (?:do not |does not |never )(.+)$/.exec(s))) return A(term(m[1]), predOf(m[2], 'verb', ctx), true);
    if ((m = /^(?:all|every|each|any) (\w+) (\w+.*)$/.exec(s))) return A(term(m[1]), predOf(m[2], 'verb', ctx), false);
    if ((m = /^no (\w+) (\w+.*)$/.exec(s))) return A(term(m[1]), predOf(m[2], 'verb', ctx), true);
    if ((m = /^some (\w+) (?:do not |does not |never )(.+)$/.exec(s))) return I(term(m[1]), predOf(m[2], 'verb', ctx), true);
    if ((m = /^some (\w+) (\w+.*)$/.exec(s))) return I(term(m[1]), predOf(m[2], 'verb', ctx), false);
    if ((m = /^(\w+) are (not )?(.+)$/.exec(s)) && !SUBJ.has(m[1]) && !['they', 'we', 'you', 'these', 'those'].includes(m[1]) && singularPhrase(m[1]) !== m[1]) return A(term(m[1]), pr(m[3]), !!m[2]);
    return null;
  }
  function singular(s, ctx) {
    let m;
    const nameNode = n => { if (!ctx.consts.has(n)) ctx.consts.set(n, { name: n }); return n; };
    if ((m = /^(\w+) (?:is|was) (not )?(.+)$/.exec(s)) && ctx.names.has(m[1])) {
      const k = predOf(m[3], 'pred', ctx); const node = P1(k, { c: nameNode(m[1]) });
      return m[2] ? N.not(node) : node;
    }
    if ((m = /^(\w+) (does not |never )?(\w+.*)$/.exec(s)) && ctx.names.has(m[1]) && ctx.catMode) {
      const k = predOf(m[3], 'verb', ctx); const node = P1(k, { c: nameNode(m[1]) });
      return m[2] ? N.not(node) : node;
    }
    return null;
  }

  /* ---------- atoms ---------- */
  function atomOf(s, ctx) {
    const w = s.split(/\s+/).filter(Boolean);
    let toIdx = w.indexOf('to'); if (toIdx < 0) toIdx = w.length;
    let neg = false; const keep = [];
    w.forEach((x, i) => {
      const internal = i > toIdx || (x === 'not' && w[i + 1] === 'to');
      if (!internal && (x === 'not' || x === 'never')) { neg = !neg; return; }
      if (!internal && x === 'cannot') { neg = !neg; keep.push('can'); return; }
      if (!internal && x === 'no' && w[i + 1] === 'longer') { neg = !neg; return; }
      keep.push(x);
    });
    const resolved = keep.filter(x => !['always', 'still', 'also', 'longer', 'indeed', 'really'].includes(x)).map(x => (PRON.has(x) && ctx.defaultName ? ctx.defaultName : x));
    const keyWords = resolved.filter(x => !STOP.has(x) && (x.length > 1 || ctx.schem.has(x))).map(stem);
    const key = [...new Set(keyWords)].sort().join(' ') || resolved.join(' ');
    const gloss = resolved.map((x, i) => (ctx.names.has(x) ? cap(x) : ctx.schem.has(x) && x.length === 1 ? x.toUpperCase() : x)).join(' ');
    let a = ctx.atoms.get(key);
    if (!a) { a = { key, glosses: new Map(), order: ctx.atoms.size, words: [...new Set(keyWords)] }; ctx.atoms.set(key, a); }
    a.glosses.set(gloss, (a.glosses.get(gloss) || 0) + 1);
    const node = { t: 'catom', key };
    return neg ? N.not(node) : node;
  }

  /* ---------- letters & conversion ---------- */
  function finish(premises, conclusion, ctx) {
    const all = [...premises.map(p => p.c), conclusion.c];
    let deon = false;
    const scan = n => { if (!n || typeof n !== 'object') return; if (['O', 'P', 'F'].includes(n.t)) deon = true; scan(n.a); scan(n.b); };
    all.forEach(scan);
    const reserved = deon ? ['O', 'P', 'F'] : [];
    const alloc = Logic.makeAllocator(reserved);
    // document frequency of words across atoms
    const df = new Map();
    ctx.atoms.forEach(a => a.words.forEach(w => df.set(w, (df.get(w) || 0) + 1)));
    const atomLetter = new Map(), dict = { atoms: {}, preds: {}, consts: {} };
    [...ctx.atoms.values()].sort((x, y) => x.order - y.order).forEach(a => {
      const ws = a.words.map((w, i) => ({ w, i, d: df.get(w) || 0 }))
        .filter(x => !(x.w.length === 1 && ctx.schem.has(x.w) && deon && 'opf'.includes(x.w)))
        .sort((x, y) => x.d - y.d || x.i - y.i).map(x => x.w);
      const n = alloc.take(ws.length ? ws : ['A']);
      atomLetter.set(a.key, n);
      let best = '', bc = -1;
      a.glosses.forEach((c, g) => { if (c > bc) { bc = c; best = g; } });
      dict.atoms[n] = best;
    });
    const predLetter = new Map();
    [...ctx.preds.values()].sort((x, y) => x.order - y.order).forEach(p => {
      const n = alloc.take(p.words.slice().reverse());
      predLetter.set(p.key, n);
      dict.preds[n] = p.tpl;
    });
    const constLetter = new Map(), usedLow = new Set(['x', 'y', 'z', 'w', 'v']);
    ctx.consts.forEach((c, name) => {
      let ch = [...name].find(x => !usedLow.has(x)) || 'a';
      usedLow.add(ch); constLetter.set(name, ch); dict.consts[ch] = cap(name);
    });
    const conv = n => {
      switch (n.t) {
        case 'catom': return Logic.L.atom(atomLetter.get(n.key));
        case 'cpred': return Logic.L.pred(predLetter.get(n.key), [typeof n.arg === 'string' ? n.arg : constLetter.get(n.arg.c)]);
        case 'ellip': return Logic.L.atom('?');
        case 'all': case 'some': return { t: n.t, v: n.v, a: conv(n.a) };
        default: return n.b ? { t: n.t, a: conv(n.a), b: conv(n.b) } : n.a ? { t: n.t, a: conv(n.a) } : n;
      }
    };
    const notes = [...ctx.notes];
    if (ctx.usedMust) notes.push(ctx.mustMode === 'plain' ? '“must / has to / should” is being read as a plain statement of fact.' : '“must / has to / should” is being read as obligation (deontic O).');
    return {
      premises: premises.map(p => ({ src: p.src, f: conv(p.c) })),
      conclusion: { src: conclusion.src, f: conv(conclusion.c) },
      dict, notes, usedMust: ctx.usedMust,
    };
  }

  return { read };
})();

if (typeof module !== 'undefined') module.exports = EN;

