/* ================= Logicstation — Notes =================
   Pages (A4, A5, Letter or a canvas that grows), paper styles, zoom, text boxes with formatting,
   pen / pencil / highlighter with Apple Pencil pressure, stroke eraser, lasso select, undo, import and export. */
const Notes = (() => {
  'use strict';
  const SIZES = { a4: ['A4', 794, 1123], a5: ['A5', 559, 794], letter: ['Letter', 816, 1056], infinite: ['Infinite', 1400, 1600] };
  const PAPERS = [['ruled', 'Ruled'], ['margin', 'Margined'], ['squared', 'Squared'], ['dotted', 'Dotted'], ['blank', 'Blank']];
  const COLORS = ['#1B1D24', '#3646B8', '#B3261E', '#1E7A3A', '#B25E00', '#7B2FA1'];
  const HILITES = ['#FFE14D', '#7EE0A1', '#FF9EC4', '#8FD3FF'];
  const FONTS = [['Inter, system-ui, sans-serif', 'Sans'], ['Georgia, "Times New Roman", serif', 'Serif'], ['"JetBrains Mono", ui-monospace, monospace', 'Mono'], ['"Bradley Hand", "Segoe Print", "Comic Sans MS", cursive', 'Hand']];
  const KEY = 'logicstation.notebook';
  const uid = () => Math.random().toString(36).slice(2, 9);

  const newPage = (size, paper, n) => ({ id: uid(), title: 'Page ' + n, size, paper, w: SIZES[size][1], h: SIZES[size][2], strokes: [], texts: [] });
  let NB = null;
  function load() {
    try { NB = JSON.parse(localStorage.getItem(KEY) || 'null'); } catch (e) { NB = null; }
    if (!NB || !Array.isArray(NB.pages) || !NB.pages.length) {
      NB = { pages: [newPage('a4', 'ruled', 1)], cur: 0, tool: 'pen', color: COLORS[0], hl: HILITES[0], width: 3, zoom: 1, finger: false, font: FONTS[0][0], fsize: 18 };
      const old = (typeof state !== 'undefined' && state.notes) || '';
      if (old.trim()) NB.pages[0].texts.push({ id: uid(), x: 60, y: 80, w: 640, html: escHTML(old).replace(/\n/g, '<br>'), font: FONTS[2][0], size: 15, color: COLORS[0] });
    }
    NB.cur = Math.min(NB.cur || 0, NB.pages.length - 1);
  }
  const escHTML = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  let saveTimer = null, lastErr = '';
  function save() {
    clearTimeout(saveTimer);
    saveTimer = setTimeout(() => {
      try { localStorage.setItem(KEY, JSON.stringify(NB)); lastErr = ''; }
      catch (e) { lastErr = 'This device’s storage for the app is full. Export your notes to keep them safe.'; }
      const m = document.getElementById('nb-msg'); if (m && lastErr) m.textContent = lastErr;
    }, 400);
  }
  const page = () => NB.pages[NB.cur];

  /* only simple formatting survives in a text box */
  function clean(html) {
    const t = document.createElement('template'); t.innerHTML = html;
    const OK = new Set(['B', 'STRONG', 'I', 'EM', 'U', 'BR', 'DIV', 'P', 'SPAN']);
    const walk = n => [...n.childNodes].forEach(c => {
      if (c.nodeType === 1) { if (!OK.has(c.tagName)) { c.replaceWith(document.createTextNode(c.textContent)); return; } [...c.attributes].forEach(a => c.removeAttribute(a.name)); walk(c); }
      else if (c.nodeType !== 3) c.remove();
    });
    walk(t.content); return t.innerHTML;
  }

  /* undo */
  let undo = [], redo = [];
  const snap = () => JSON.stringify({ strokes: page().strokes, texts: page().texts, w: page().w, h: page().h });
  function checkpoint() { undo.push(snap()); if (undo.length > 40) undo.shift(); redo = []; }
  function restore(s) { const o = JSON.parse(s); Object.assign(page(), o); sel = null; draw(); renderTexts(); save(); syncButtons(); }

  /* ---------- view ---------- */
  let sel = null; // {strokes:Set(index), texts:Set(id), box:[x0,y0,x1,y1]}
  function html() {
    if (!NB) load();
    const P = page(), z = NB.zoom;
    const toolBtn = (k, label, icon) => `<button class="tool ${NB.tool === k ? 'on' : ''}" data-nt="${k}" aria-label="${label}" title="${label}" aria-pressed="${NB.tool === k}"><svg viewBox="0 0 24 24" aria-hidden="true">${icon}</svg></button>`;
    return `<div class="nb">
      <div class="nbbar">
        <div class="row">
          <label class="sr" for="nb-page">Page</label><select id="nb-page" aria-label="Page">${NB.pages.map((p, i) => `<option value="${i}" ${i === NB.cur ? 'selected' : ''}>${escHTML(p.title)} · ${SIZES[p.size][0]}</option>`).join('')}</select>
          <button class="btn ghost small" data-nb="new">+ Page</button>
          <input type="text" id="nb-title" value="${escHTML(P.title)}" aria-label="Page title" style="max-width:180px">
          <select id="nb-size" aria-label="Page size">${Object.entries(SIZES).map(([k, [n]]) => `<option value="${k}" ${P.size === k ? 'selected' : ''}>${n}</option>`).join('')}</select>
          <select id="nb-paper" aria-label="Paper">${PAPERS.map(([k, n]) => `<option value="${k}" ${P.paper === k ? 'selected' : ''}>${n}</option>`).join('')}</select>
          <div class="seg"><button data-nb="zout" aria-label="Zoom out">−</button><button data-nb="zfit" aria-label="Fit width">${Math.round(z * 100)}%</button><button data-nb="zin" aria-label="Zoom in">+</button></div>
        </div>
        <div class="row">
          <div class="tools" role="group" aria-label="Tools">
            ${toolBtn('pen', 'Pen', '<path d="M4 20l4-1 11-11-3-3L5 16z"/>')}
            ${toolBtn('pencil', 'Pencil', '<path d="M4 20l3-1 12-12-2-2L5 17z"/><path d="M14 6l2 2"/><path d="M4 20l1.5-4"/>')}
            ${toolBtn('hl', 'Highlighter', '<path d="M7 15l6-11 5 3-6 11z"/><path d="M7 15l-2 5h5l2-2"/>')}
            ${toolBtn('eraser', 'Eraser', '<path d="M8 20h12"/><path d="M5 15l9-9 5 5-9 9H8z"/>')}
            ${toolBtn('lasso', 'Lasso select', '<path d="M12 4c5 0 8 2.5 8 5.5S16 15 11 15s-7-2-7-5 3-6 8-6z" stroke-dasharray="3 2"/><path d="M8 15c-1 2 0 4 2 5"/>')}
            ${toolBtn('text', 'Text box', '<path d="M5 6h14M12 6v13M9 19h6"/>')}
            ${toolBtn('hand', 'Move around', '<path d="M8 13V6a1.5 1.5 0 0 1 3 0v5M11 11V4.5a1.5 1.5 0 0 1 3 0V11M14 11V6a1.5 1.5 0 0 1 3 0v8c0 4-2.5 6-6 6s-5-2-7-5l-1.5-2.5a1.5 1.5 0 0 1 2.5-1.5L8 13"/>')}
          </div>
          <div class="swatches" role="group" aria-label="Colour">${(NB.tool === 'hl' ? HILITES : COLORS).map(c => `<button class="sw2 ${(NB.tool === 'hl' ? NB.hl : NB.color) === c ? 'on' : ''}" data-ncol="${c}" style="background:${c}" aria-label="Colour ${c}"></button>`).join('')}</div>
          <label class="small muted" for="nb-width">Size</label><input type="range" id="nb-width" min="1" max="12" value="${NB.width}" style="width:110px">
          <label class="small"><input type="checkbox" id="nb-finger" ${NB.finger ? 'checked' : ''}> Draw with finger</label>
          <span class="grow"></span>
          <button class="btn ghost small" data-nb="undo" aria-label="Undo" ${undo.length ? '' : 'disabled'}>↶</button><button class="btn ghost small" data-nb="redo" aria-label="Redo" ${redo.length ? '' : 'disabled'}>↷</button>
        </div>
        <div class="row" id="nb-fmt" hidden>
          <span class="small muted">Text:</span>
          <select id="nb-font" aria-label="Font">${FONTS.map(([v, n]) => `<option value='${v}'>${n}</option>`).join('')}</select>
          <select id="nb-fsize" aria-label="Font size">${[12, 14, 16, 18, 22, 28, 36, 48].map(s => `<option value="${s}">${s}</option>`).join('')}</select>
          <button class="btn ghost small" data-fmt="bold" aria-label="Bold"><b>B</b></button><button class="btn ghost small" data-fmt="italic" aria-label="Italic"><i>I</i></button><button class="btn ghost small" data-fmt="underline" aria-label="Underline"><u>U</u></button>
          <button class="btn ghost small" data-fmt="del">Delete box</button>
        </div>
        <div class="row" id="nb-selbar" hidden><span class="small muted" id="nb-selinfo"></span><button class="btn ghost small" data-nb="seldup">Duplicate</button><button class="btn ghost small" data-nb="selcol">Recolour</button><button class="btn ghost small" data-nb="seldel">Delete</button><button class="btn ghost small" data-nb="selnone">Done</button></div>
      </div>
      <div class="nbscroll" id="nb-scroll">
        <div class="nbpage" id="nb-page-el" style="width:${P.w * z}px;height:${P.h * z}px">
          <div class="paper paper-${P.paper}" style="width:${P.w}px;height:${P.h}px;transform:scale(${z})"></div>
          <canvas id="nb-canvas" style="width:${P.w * z}px;height:${P.h * z}px;touch-action:${NB.finger || NB.tool === 'hand' ? (NB.tool === 'hand' ? 'pan-x pan-y' : 'none') : 'pan-x pan-y'}"></canvas>
           <div class="textlayer${NB.tool === 'text' ? ' editing' : ''}" id="nb-texts" style="width:${P.w}px;height:${P.h}px;transform:scale(${z})"></div>
        </div>
      </div>
      <div class="nbfoot row">
        <button class="btn ghost small" data-nb="insarg">Insert my argument</button>
        <button class="btn ghost small" data-nb="instt">Insert truth table</button>
        <span class="grow"></span>
        <button class="btn ghost small" data-nb="export">Export notes</button>
        <button class="btn ghost small" data-nb="copy">Copy as text</button>
        <label class="btn ghost small" style="display:inline-flex;align-items:center">Import<input type="file" id="nb-import" accept=".json,application/json" hidden></label>
        <button class="btn ghost small" data-nb="png">Save page as image</button>
        <button class="btn ghost small" data-nb="delpage" ${NB.pages.length < 2 ? 'disabled' : ''}>Delete page</button>
      </div>
      <p class="small muted" id="nb-msg">Apple Pencil draws; fingers scroll and pinch to zoom. Notes are kept on this device only, so export them now and then.</p>
    </div>`;
  }

  /* ---------- drawing ---------- */
  let cv = null, ctx = null, scale = 1;
  function setupCanvas() {
    cv = document.getElementById('nb-canvas'); if (!cv) return;
    const P = page(), want = (window.devicePixelRatio || 1) * NB.zoom;
    scale = Math.min(want, Math.sqrt(15e6 / (P.w * P.h)));
    cv.width = Math.round(P.w * scale); cv.height = Math.round(P.h * scale);
    ctx = cv.getContext('2d');
    draw();
  }
  function strokePath(c, s) {
    const pts = s.pts;
    c.strokeStyle = s.color; c.lineCap = s.tool === 'hl' ? 'square' : 'round'; c.lineJoin = 'round';
    c.globalAlpha = s.tool === 'hl' ? 0.38 : s.tool === 'pencil' ? 0.72 : 1;
    c.globalCompositeOperation = s.tool === 'hl' ? 'multiply' : 'source-over';
    if (s.tool === 'hl') {
      c.lineWidth = s.w * 4; c.beginPath(); c.moveTo(pts[0][0], pts[0][1]);
      for (let i = 1; i < pts.length; i++) c.lineTo(pts[i][0], pts[i][1]);
      if (pts.length === 1) c.lineTo(pts[0][0] + 0.1, pts[0][1]);
      c.stroke();
    } else {
      const base = s.tool === 'pencil' ? s.w * 0.7 : s.w;
      if (pts.length === 1) { c.beginPath(); c.arc(pts[0][0], pts[0][1], base * (0.4 + pts[0][2]) / 2, 0, 7); c.fillStyle = s.color; c.fill(); }
      for (let i = 1; i < pts.length; i++) {
        const a = pts[i - 1], b = pts[i], m0 = i > 1 ? [(pts[i - 2][0] + a[0]) / 2, (pts[i - 2][1] + a[1]) / 2] : a, m1 = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
        c.lineWidth = base * (0.35 + (a[2] + b[2]) * 0.65);
        c.beginPath(); c.moveTo(m0[0], m0[1]); c.quadraticCurveTo(a[0], a[1], m1[0], m1[1]); c.stroke();
        if (i === pts.length - 1) { c.beginPath(); c.moveTo(m1[0], m1[1]); c.lineTo(b[0], b[1]); c.stroke(); }
      }
    }
    c.globalAlpha = 1; c.globalCompositeOperation = 'source-over';
  }
  function draw() {
    if (!ctx) return;
    const P = page();
    ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.clearRect(0, 0, cv.width, cv.height);
    ctx.setTransform(scale, 0, 0, scale, 0, 0);
    P.strokes.forEach(s => strokePath(ctx, s));
    if (live) strokePath(ctx, live);
    if (lassoPts.length > 1) { ctx.setLineDash([6, 5]); ctx.strokeStyle = '#3646B8'; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(lassoPts[0][0], lassoPts[0][1]); lassoPts.forEach(p => ctx.lineTo(p[0], p[1])); ctx.stroke(); ctx.setLineDash([]); }
    if (sel && sel.box) { const [x0, y0, x1, y1] = sel.box; ctx.setLineDash([6, 5]); ctx.strokeStyle = '#3646B8'; ctx.lineWidth = 1.5; ctx.strokeRect(x0 - 6, y0 - 6, x1 - x0 + 12, y1 - y0 + 12); ctx.setLineDash([]); }
  }

  /* ---------- text boxes ---------- */
  function renderTexts() {
    const layer = document.getElementById('nb-texts'); if (!layer) return;
    layer.innerHTML = page().texts.map(t => `<div class="tbox${sel && sel.texts.has(t.id) ? ' picked' : ''}" data-tid="${t.id}" contenteditable="${NB.tool === 'text' ? 'true' : 'false'}" spellcheck="true" style="left:${t.x}px;top:${t.y}px;width:${t.w}px;font-family:${escHTML(t.font)};font-size:${t.size}px;color:${t.color}">${clean(t.html)}</div>`).join('');
  }
  let focusId = null;
  function showFmt(on) {
    const f = document.getElementById('nb-fmt'); if (!f) return; f.hidden = !on;
    if (on) { const t = page().texts.find(x => x.id === focusId); if (t) { document.getElementById('nb-font').value = t.font; document.getElementById('nb-fsize').value = t.size; } }
  }

  /* ---------- pointer input ---------- */
  let live = null, lassoPts = [], moving = null, pid = null;
  const toPage = e => { const r = cv.getBoundingClientRect(); return [(e.clientX - r.left) / NB.zoom, (e.clientY - r.top) / NB.zoom]; };
  const pressure = e => (e.pointerType === 'pen' ? (e.pressure || 0.5) : 0.5);
  function inPoly(p, poly) { let c = false; for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) { const [xi, yi] = poly[i], [xj, yj] = poly[j]; if ((yi > p[1]) !== (yj > p[1]) && p[0] < (xj - xi) * (p[1] - yi) / (yj - yi) + xi) c = !c; } return c; }
  function selBox() {
    const P = page(); let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
    sel.strokes.forEach(i => P.strokes[i].pts.forEach(([x, y]) => { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }));
    document.querySelectorAll('.tbox').forEach(el => { if (!sel.texts.has(el.dataset.tid)) return; const t = P.texts.find(q => q.id === el.dataset.tid); x0 = Math.min(x0, t.x); y0 = Math.min(y0, t.y); x1 = Math.max(x1, t.x + t.w); y1 = Math.max(y1, t.y + el.offsetHeight); });
    sel.box = x1 > x0 ? [x0, y0, x1, y1] : null;
  }
  function syncButtons() {
    const u = document.querySelector('[data-nb=undo]'), r = document.querySelector('[data-nb=redo]');
    if (u) u.disabled = !undo.length; if (r) r.disabled = !redo.length;
    const sb = document.getElementById('nb-selbar');
    if (sb) { sb.hidden = !(sel && sel.box); if (sel) document.getElementById('nb-selinfo').textContent = `${sel.strokes.size} stroke${sel.strokes.size === 1 ? '' : 's'}, ${sel.texts.size} text box${sel.texts.size === 1 ? '' : 'es'} selected`; }
  }
  function grow(x, y) {
    const P = page(); if (P.size !== 'infinite') return false;
    let changed = false;
    if (x > P.w - 200) { P.w += 800; changed = true; }
    if (y > P.h - 200) { P.h += 800; changed = true; }
    return changed;
  }
  function eraseAt(x, y) {
    const P = page(), r = 10 + NB.width; let hit = false;
    for (let i = P.strokes.length - 1; i >= 0; i--) if (P.strokes[i].pts.some(([a, b]) => (a - x) ** 2 + (b - y) ** 2 < r * r)) { P.strokes.splice(i, 1); hit = true; }
    if (hit) draw();
  }
  function down(e) {
    if (!cv || e.target !== cv) return;
    const drawingPointer = e.pointerType === 'pen' || e.pointerType === 'mouse' || NB.finger;
    if (NB.tool === 'hand' || !drawingPointer) return;
    const [x, y] = toPage(e);
    if (NB.tool === 'text') {
      checkpoint();
      const t = { id: uid(), x, y: y - 10, w: 280, html: '', font: NB.font, size: NB.fsize, color: NB.color };
      page().texts.push(t); renderTexts(); save();
      const el = document.querySelector(`.tbox[data-tid="${t.id}"]`); if (el) { el.focus(); focusId = t.id; showFmt(true); }
      e.preventDefault(); return;
    }
    e.preventDefault(); cv.setPointerCapture(e.pointerId); pid = e.pointerId;
    if (NB.tool === 'lasso') {
      if (sel && sel.box && x >= sel.box[0] - 8 && x <= sel.box[2] + 8 && y >= sel.box[1] - 8 && y <= sel.box[3] + 8) { checkpoint(); moving = [x, y]; return; }
      sel = null; lassoPts = [[x, y]]; renderTexts(); syncButtons(); return;
    }
    checkpoint();
    if (NB.tool === 'eraser') { live = null; eraseAt(x, y); return; }
    live = { tool: NB.tool, color: NB.tool === 'hl' ? NB.hl : NB.color, w: NB.width, pts: [[x, y, pressure(e)]] };
    draw();
  }
  function move(e) {
    if (pid !== e.pointerId) return;
    const evs = e.getCoalescedEvents ? e.getCoalescedEvents() : [e];
    for (const ev of evs.length ? evs : [e]) {
      const [x, y] = toPage(ev);
      if (moving) {
        const dx = x - moving[0], dy = y - moving[1]; moving = [x, y]; const P = page();
        sel.strokes.forEach(i => P.strokes[i].pts.forEach(p => { p[0] += dx; p[1] += dy; }));
        P.texts.forEach(t => { if (sel.texts.has(t.id)) { t.x += dx; t.y += dy; } });
        sel.box = sel.box.map((v, k) => v + (k % 2 ? dy : dx));
      } else if (NB.tool === 'lasso') lassoPts.push([x, y]);
      else if (NB.tool === 'eraser') eraseAt(x, y);
      else if (live) live.pts.push([x, y, pressure(ev)]);
    }
    if (moving) { draw(); document.querySelectorAll('.tbox').forEach(el => { const t = page().texts.find(q => q.id === el.dataset.tid); if (t) { el.style.left = t.x + 'px'; el.style.top = t.y + 'px'; } }); }
    else draw();
  }
  function up(e) {
    if (pid !== e.pointerId) return; pid = null;
    const P = page();
    if (moving) { moving = null; save(); return; }
    if (NB.tool === 'lasso') {
      if (lassoPts.length > 2) {
        const S = new Set(), T = new Set();
        P.strokes.forEach((s, i) => { const inside = s.pts.filter(p => inPoly(p, lassoPts)).length; if (inside * 2 >= s.pts.length) S.add(i); });
        P.texts.forEach(t => { if (inPoly([t.x + 20, t.y + 12], lassoPts)) T.add(t.id); });
        sel = (S.size || T.size) ? { strokes: S, texts: T } : null;
      }
      lassoPts = []; renderTexts(); if (sel) selBox(); draw(); syncButtons(); return;
    }
    if (live && live.pts.length) {
      P.strokes.push(live);
      const last = live.pts[live.pts.length - 1]; live = null;
      if (grow(last[0], last[1])) { save(); rebuild(); return; }
    }
    live = null; draw(); save(); syncButtons();
  }

  /* ---------- actions ---------- */
  function rebuild() { const m = document.getElementById('main'); if (m && state.section === 'notes') { const sc = document.getElementById('nb-scroll'); const pos = sc ? [sc.scrollLeft, sc.scrollTop] : [0, 0]; m.innerHTML = html(); after(); const s2 = document.getElementById('nb-scroll'); if (s2) { s2.scrollLeft = pos[0]; s2.scrollTop = pos[1]; } } }
  function setZoom(z) { NB.zoom = Math.max(0.3, Math.min(3, Math.round(z * 100) / 100)); save(); rebuild(); }
  function nextY(P) {
    return P.texts.reduce((m, t) => {
      const el = document.querySelector(`.tbox[data-tid="${t.id}"]`);
      const h = el ? el.offsetHeight : ((t.html.match(/<br>|<div>|<p>/gi) || []).length + 1) * t.size * 1.4 + 8;
      return Math.max(m, t.y + h + 24);
    }, 60);
  }
  function insertText(htmlStr, font) {
    checkpoint();
    const P = page(); let y = nextY(P);
    if (y > P.h - 160 && P.size === 'infinite') P.h += 800;
    P.texts.push({ id: uid(), x: 60, y: Math.min(y, P.h - 140), w: Math.min(640, P.w - 120), html: htmlStr, font: font || NB.font, size: 15, color: NB.color });
    save(); if (P.size === 'infinite') rebuild(); else { renderTexts(); syncButtons(); }
  }
  function argumentBlock() {
    const a = state.analysis; if (!a) return null;
    const v = a.views[['pl', 'syl', 'fol', 'modal'].includes(state.sys) ? state.sys : a.best];
    const word = (VERDICT[v.verdict] || {}).word || v.verdict;
    return `${escHTML(state.analysedText)}<br><b>${escHTML(v.prem.map(show).join(', '))} ⊢ ${escHTML(show(v.conc))}</b><br>${escHTML(sysName(v.key))}: ${escHTML(word)}`;
  }
  function truthTableBlock() {
    const a = state.analysis; if (!a) return null;
    const v = a.views.pl, atoms = v.res.atoms; if (atoms.length > 4) return null;
    const cols = [...atoms, ...v.prem.map(show), '∴ ' + show(v.conc)];
    const rows = [];
    for (let m = 0; m < (1 << atoms.length); m++) {
      const val = rowVal(atoms, m);
      rows.push([...atoms.map(x => (val[x] ? 'T' : 'F')), ...v.prem.map(p => (evalPL(p, val) ? 'T' : 'F')), evalPL(v.conc, val) ? 'T' : 'F']);
    }
    const wd = cols.map((c, i) => Math.max(c.length, ...rows.map(r => r[i].length)));
    const line = r => r.map((c, i) => c.padEnd(wd[i])).join(' │ ');
    return [line(cols), wd.map(w => '─'.repeat(w)).join('─┼─'), ...rows.map(line)].map(escHTML).join('<br>').replace(/ /g, '&nbsp;');
  }
  function exportJSON() {
    const data = JSON.stringify({ app: 'Logicstation', kind: 'notebook', version: 1, saved: new Date().toISOString(), notebook: NB });
    const msg = document.getElementById('nb-msg');
    try {
      const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([data], { type: 'application/json' }));
      a.download = 'logicstation-notes.json'; document.body.appendChild(a); a.click(); a.remove();
      if (msg) msg.textContent = 'Exported. On iPad, choose Save to Files to keep it in Files or iCloud Drive. If nothing appeared, this viewer blocks downloads: open the app from its own web address instead.';
    } catch (e) { if (msg) msg.textContent = 'Downloads are blocked here.'; }
  }
  function copyText() {
    const txt = NB.pages.map(p => `# ${p.title}\n` + p.texts.map(t => { const d = document.createElement('div'); d.innerHTML = clean(t.html.replace(/<br>/g, '\n')); return d.textContent; }).join('\n\n')).join('\n\n');
    const msg = document.getElementById('nb-msg');
    try { navigator.clipboard.writeText(txt).then(() => { msg.textContent = 'Typed text from every page copied.'; }, () => { msg.textContent = 'Copying isn’t allowed in this viewer.'; }); } catch (e) { msg.textContent = 'Copying isn’t allowed in this viewer.'; }
  }
  function importFile(file) {
    const r = new FileReader();
    r.onload = () => {
      const msg = document.getElementById('nb-msg');
      try {
        const o = JSON.parse(r.result), nb = o.notebook || o;
        if (!Array.isArray(nb.pages)) throw new Error('not a Logicstation notebook');
        nb.pages.forEach(p => { p.strokes = (p.strokes || []).filter(s => Array.isArray(s.pts)); p.texts = (p.texts || []).map(t => ({ ...t, html: clean(String(t.html || '')) })); if (!SIZES[p.size]) p.size = 'a4'; });
        NB = Object.assign({}, NB, nb, { cur: 0 }); undo = []; redo = []; sel = null; save(); rebuild();
        const m2 = document.getElementById('nb-msg'); if (m2) m2.textContent = `Imported ${nb.pages.length} page${nb.pages.length === 1 ? '' : 's'}.`;
      } catch (e) { if (msg) msg.textContent = 'That file couldn’t be read: ' + e.message + '.'; }
    };
    r.readAsText(file);
  }
  function savePNG() {
    const P = page(), c = document.createElement('canvas'), k = 2;
    c.width = P.w * k; c.height = P.h * k; const x = c.getContext('2d');
    x.fillStyle = '#FFFDF8'; x.fillRect(0, 0, c.width, c.height); x.setTransform(k, 0, 0, k, 0, 0);
    paperOnCanvas(x, P);
    P.strokes.forEach(s => strokePath(x, s));
    P.texts.forEach(t => { const d = document.createElement('div'); d.innerHTML = clean(t.html.replace(/<br>/gi, '\n').replace(/<\/(div|p)>/gi, '\n')); x.fillStyle = t.color; x.font = `${t.size}px ${t.font}`; d.textContent.split('\n').forEach((ln, i) => x.fillText(ln, t.x + 4, t.y + t.size * 1.35 * (i + 1))); });
    try { const a = document.createElement('a'); a.href = c.toDataURL('image/png'); a.download = (P.title || 'page') + '.png'; document.body.appendChild(a); a.click(); a.remove(); } catch (e) { /* blocked */ }
  }
  function paperOnCanvas(x, P) {
    x.strokeStyle = '#C9D3E6'; x.lineWidth = 1;
    if (P.paper === 'ruled' || P.paper === 'margin') { for (let y = 32; y < P.h; y += 32) { x.beginPath(); x.moveTo(0, y); x.lineTo(P.w, y); x.stroke(); } if (P.paper === 'margin') { x.strokeStyle = '#E8A0A0'; x.beginPath(); x.moveTo(80, 0); x.lineTo(80, P.h); x.stroke(); } }
    if (P.paper === 'squared') { for (let y = 0; y < P.h; y += 24) { x.beginPath(); x.moveTo(0, y); x.lineTo(P.w, y); x.stroke(); } for (let xx = 0; xx < P.w; xx += 24) { x.beginPath(); x.moveTo(xx, 0); x.lineTo(xx, P.h); x.stroke(); } }
    if (P.paper === 'dotted') { x.fillStyle = '#AAB4C8'; for (let y = 24; y < P.h; y += 24) for (let xx = 24; xx < P.w; xx += 24) { x.beginPath(); x.arc(xx, y, 1.2, 0, 7); x.fill(); } }
  }

  /* ---------- wiring (called after the page is in the DOM) ---------- */
  function after() {
    if (!document.getElementById('nb-canvas')) return;
    setupCanvas(); renderTexts(); syncButtons();
  }
  let pinch = null;
  /* Safari scrolls with the Pencil unless its touches are cancelled */
  document.addEventListener('touchstart', e => { if (e.target.id !== 'nb-canvas' || NB.tool === 'hand') return; if (NB.finger || [...e.touches].some(t => t.touchType === 'stylus')) e.preventDefault(); }, { passive: false });
  document.addEventListener('touchmove', e => { if (e.target.id !== 'nb-canvas' || NB.tool === 'hand') return; if (NB.finger || [...e.touches].some(t => t.touchType === 'stylus')) e.preventDefault(); }, { passive: false });
  document.addEventListener('pointerdown', down, { passive: false });
  document.addEventListener('pointermove', move, { passive: false });
  document.addEventListener('pointerup', up); document.addEventListener('pointercancel', up);
  document.addEventListener('gesturestart', e => { if (!document.getElementById('nb-scroll') || !e.target.closest || !e.target.closest('#nb-scroll')) return; e.preventDefault(); pinch = NB.zoom; }, { passive: false });
  document.addEventListener('gesturechange', e => { if (pinch == null) return; e.preventDefault(); const z = Math.max(0.3, Math.min(3, pinch * e.scale)); const pg = document.getElementById('nb-page-el'); if (pg) pg.style.transform = `scale(${z / NB.zoom})`; }, { passive: false });
  document.addEventListener('gestureend', e => { if (pinch == null) return; e.preventDefault(); const z = pinch * e.scale; pinch = null; const pg = document.getElementById('nb-page-el'); if (pg) pg.style.transform = ''; setZoom(z); }, { passive: false });
  document.addEventListener('wheel', e => { if (!e.ctrlKey || !e.target.closest || !e.target.closest('#nb-scroll')) return; e.preventDefault(); setZoom(NB.zoom * (e.deltaY < 0 ? 1.1 : 0.9)); }, { passive: false });
  document.addEventListener('click', e => {
    const t = e.target.closest('button'); if (!t || !document.querySelector('.nb')) return;
    const d = t.dataset;
    if (d.nt) { NB.tool = d.nt; sel = null; save(); rebuild(); }
    else if (d.ncol) {
      if (NB.tool === 'hl') NB.hl = d.ncol; else NB.color = d.ncol;
      const tb = focusId && page().texts.find(x => x.id === focusId);
      if (tb && NB.tool === 'text') { checkpoint(); tb.color = d.ncol; renderTexts(); }
      save(); document.querySelectorAll('.sw2').forEach(b => b.classList.toggle('on', b.dataset.ncol === d.ncol));
    }
    else if (d.fmt) {
      const tb = page().texts.find(x => x.id === focusId); if (!tb) return;
      if (d.fmt === 'del') { checkpoint(); page().texts = page().texts.filter(x => x.id !== focusId); focusId = null; showFmt(false); renderTexts(); save(); syncButtons(); return; }
      const el = document.querySelector(`.tbox[data-tid="${focusId}"]`); if (el) { el.focus(); document.execCommand(d.fmt); tb.html = clean(el.innerHTML); save(); }
    }
    else if (d.nb) {
      const P = page(), msg = document.getElementById('nb-msg');
      switch (d.nb) {
        case 'new': NB.pages.push(newPage(P.size, P.paper, NB.pages.length + 1)); NB.cur = NB.pages.length - 1; undo = []; redo = []; sel = null; save(); rebuild(); break;
        case 'delpage': if (NB.pages.length > 1) { if (t.dataset.confirm !== '1') { t.dataset.confirm = '1'; t.textContent = 'Tap again to delete'; return; } NB.pages.splice(NB.cur, 1); NB.cur = Math.max(0, NB.cur - 1); undo = []; redo = []; save(); rebuild(); } break;
        case 'zin': setZoom(NB.zoom * 1.25); break;
        case 'zout': setZoom(NB.zoom / 1.25); break;
        case 'zfit': { const sc = document.getElementById('nb-scroll'); setZoom(sc ? (sc.clientWidth - 24) / P.w : 1); break; }
        case 'undo': if (undo.length) { redo.push(snap()); restore(undo.pop()); } break;
        case 'redo': if (redo.length) { undo.push(snap()); restore(redo.pop()); } break;
        case 'insarg': { const b = argumentBlock(); if (b) insertText(b); else if (msg) msg.textContent = 'Analyse an argument first.'; break; }
        case 'instt': { const b = truthTableBlock(); if (b) insertText(b, FONTS[2][0]); else if (msg) msg.textContent = 'Analyse an argument with at most four sentence letters first.'; break; }
        case 'export': exportJSON(); break;
        case 'copy': copyText(); break;
        case 'png': savePNG(); break;
        case 'seldel': if (sel) { checkpoint(); P.strokes = P.strokes.filter((_, i) => !sel.strokes.has(i)); P.texts = P.texts.filter(x => !sel.texts.has(x.id)); sel = null; draw(); renderTexts(); save(); syncButtons(); } break;
        case 'seldup': if (sel) { checkpoint(); const ns = new Set(), nt = new Set(); sel.strokes.forEach(i => { const c = JSON.parse(JSON.stringify(P.strokes[i])); c.pts.forEach(p => { p[0] += 24; p[1] += 24; }); P.strokes.push(c); ns.add(P.strokes.length - 1); }); P.texts.filter(x => sel.texts.has(x.id)).forEach(x => { const c = { ...x, id: uid(), x: x.x + 24, y: x.y + 24 }; P.texts.push(c); nt.add(c.id); }); sel = { strokes: ns, texts: nt }; renderTexts(); selBox(); draw(); save(); syncButtons(); } break;
        case 'selcol': if (sel) { checkpoint(); sel.strokes.forEach(i => { if (P.strokes[i].tool !== 'hl') P.strokes[i].color = NB.color; }); P.texts.forEach(x => { if (sel.texts.has(x.id)) x.color = NB.color; }); draw(); renderTexts(); save(); } break;
        case 'selnone': sel = null; draw(); renderTexts(); syncButtons(); break;
      }
    }
  });
  document.addEventListener('change', e => {
    const t = e.target; if (!document.querySelector('.nb')) return;
    const P = page();
    if (t.id === 'nb-page') { NB.cur = +t.value; undo = []; redo = []; sel = null; save(); rebuild(); }
    else if (t.id === 'nb-size') { checkpoint(); P.size = t.value; if (t.value !== 'infinite') { P.w = SIZES[t.value][1]; P.h = SIZES[t.value][2]; } else { P.w = Math.max(P.w, SIZES.infinite[1]); P.h = Math.max(P.h, SIZES.infinite[2]); } save(); rebuild(); }
    else if (t.id === 'nb-paper') { P.paper = t.value; save(); rebuild(); }
    else if (t.id === 'nb-finger') { NB.finger = t.checked; save(); rebuild(); }
    else if (t.id === 'nb-font' || t.id === 'nb-fsize') {
      const tb = P.texts.find(x => x.id === focusId);
      if (t.id === 'nb-font') NB.font = t.value; else NB.fsize = +t.value;
      if (tb) { checkpoint(); if (t.id === 'nb-font') tb.font = t.value; else tb.size = +t.value; renderTexts(); const el = document.querySelector(`.tbox[data-tid="${focusId}"]`); if (el) el.focus(); }
      save();
    }
    else if (t.id === 'nb-import' && t.files[0]) importFile(t.files[0]);
  });
  document.addEventListener('input', e => {
    const t = e.target;
    if (t.id === 'nb-width') { NB.width = +t.value; save(); }
    else if (t.id === 'nb-title') { page().title = t.value || 'Untitled'; save(); const o = document.querySelector(`#nb-page option[value="${NB.cur}"]`); if (o) o.textContent = `${page().title} · ${SIZES[page().size][0]}`; }
    else if (t.classList && t.classList.contains('tbox')) { const tb = page().texts.find(x => x.id === t.dataset.tid); if (tb) { tb.html = clean(t.innerHTML); save(); } }
  });
  document.addEventListener('focusin', e => { if (e.target.classList && e.target.classList.contains('tbox')) { focusId = e.target.dataset.tid; showFmt(true); } });
  document.addEventListener('focusout', e => {
    if (!e.target.classList || !e.target.classList.contains('tbox')) return;
    const id = e.target.dataset.tid;
    setTimeout(() => {
      const tb = page().texts.find(x => x.id === id);
      if (tb && !e.target.textContent.trim() && document.activeElement !== e.target) { page().texts = page().texts.filter(x => x.id !== id); save(); renderTexts(); }
    }, 150);
  });

  function send(htmlStr) {
    if (!NB) load();
    const P = page();
    const y = nextY(P);
    if (y > P.h - 160 && P.size === 'infinite') P.h += 800;
    P.texts.push({ id: uid(), x: 60, y: Math.min(y, P.h - 140), w: Math.min(640, P.w - 120), html: htmlStr, font: NB.font, size: 15, color: NB.color });
    save();
  }
  return { html, after, load, send, argumentBlock };
})();
