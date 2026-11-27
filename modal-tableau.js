/* Modal tableaux from DiamondBox, wrapped so its names don't clash. */
const DBox=(()=>{
/* ================= formulas ================= */
const BOT={t:'bot'};
const mk=(t,a,b)=>({t,a,b});
const atom=p=>({t:'atom',p});
const SYM={and:'∧',or:'∨',imp:'→',iff:'↔'};
const SUB='₀₁₂₃₄₅₆₇₈₉';
const sub=n=>String(n).split('').map(d=>SUB[+d]).join('');
const isM=f=>f.t==='box'||f.t==='dia';
function key(f){switch(f.t){case'atom':return f.p;case'bot':return'⊥';case'not':return'¬'+key(f.a);case'box':return'□'+f.i+key(f.a);case'dia':return'◇'+f.i+key(f.a);default:return'('+key(f.a)+SYM[f.t]+key(f.b)+')';}}
function opSym(f,tab,nA){
  if(tab==='deontic')return f.t==='box'?(f.as==='F'?'F':'O'):'P';
  if(tab==='epistemic'){const s=f.t==='box'?'K':'M';return nA>1?s+sub(f.i+1):s;}
  return f.t==='box'?'□':'◇';}
const simple=f=>f.t==='atom'||f.t==='bot'||f.t==='not'||isM(f);
function str(f,tab,nA){
  const S=g=>str(g,tab,nA);
  switch(f.t){
    case'atom':return f.p;case'bot':return'⊥';
    case'not':{const s=S(f.a);return'¬'+(simple(f.a)?s:'('+s+')');}
    case'box':case'dia':{
      if(f.as==='F'&&f.a.t==='not'){const s=S(f.a.a);return'F'+(simple(f.a.a)?s:'('+s+')');}
      const s=S(f.a);return opSym(f,tab,nA)+(simple(f.a)?s:'('+s+')');}
  }
  const wrap=(c,right)=>{const s=S(c);if(simple(c))return s;if(c.t===f.t&&(f.t==='and'||f.t==='or'||(f.t==='imp'&&right)))return s;return'('+s+')';};
  return wrap(f.a,false)+' '+SYM[f.t]+' '+wrap(f.b,true);
}
const OPS=[['<->','iff'],['<=>','iff'],['↔','iff'],['->','imp'],['=>','imp'],['→','imp'],['⊃','imp'],['/\\','and'],['∧','and'],['&&','and'],['&','and'],['^','and'],['\\/','or'],['∨','or'],['||','or'],['|','or'],
  ['¬','not'],['~','not'],['!','not'],['-','not'],['⊥','bot'],['#','bot'],['(','('],[')',')'],['[]','box'],['□','box'],['◻','box'],['<>','dia'],['◇','dia'],['◊','dia'],['⋄','dia']];
function tokenize(s,tab){
  const toks=[];let i=0;
  while(i<s.length){const c=s[i];if(/\s/.test(c)){i++;continue;}
    const m=OPS.find(([k])=>s.startsWith(k,i));if(m){toks.push({t:m[1],i:0});i+=m[0].length;continue;}
    if(/[a-z]/.test(c)){const w=/^[a-z][a-z0-9_']*/.exec(s.slice(i))[0];
      const kw={and:'and',or:'or',not:'not',implies:'imp',iff:'iff',bot:'bot',false:'bot'}[w];
      toks.push(kw?{t:kw}:{t:'atom',p:w});i+=w.length;continue;}
    if(/[A-Z]/.test(c)){
      if(tab==='deontic'&&'OPF'.includes(c)){toks.push({t:c==='O'?'box':c==='P'?'dia':'forbid',i:0});i++;continue;}
      if(tab==='epistemic'&&'KM'.includes(c)){i++;let n=1;
        const m2=/^(?:_?([0-9])|([₀-₉]))/.exec(s.slice(i));
        if(m2){n=m2[1]!=null?+m2[1]:SUB.indexOf(m2[2]);i+=m2[0].length;}
        toks.push({t:c==='K'?'box':'dia',i:n-1});continue;}
      throw new Error(tab==='alethic'?'Use □ and ◇ for modal operators. Variables are lowercase, like p.':tab==='deontic'?'Deontic operators are O, P and F. Variables are lowercase, like p.':'Epistemic operators are K and M. Variables are lowercase, like p.');}
    throw new Error('I don’t recognise “'+c+'”.');}
  return toks;}
function parse(s,tab,nA){
  nA=nA||1;const toks=tokenize(s,tab);let p=0;
  const peek=()=>toks[p]&&toks[p].t;
  const iff=()=>{let l=imp();while(peek()==='iff'){p++;l=mk('iff',l,imp());}return l;};
  const imp=()=>{const l=or();if(peek()==='imp'){p++;return mk('imp',l,imp());}return l;};
  const or=()=>{let l=and();while(peek()==='or'){p++;l=mk('or',l,and());}return l;};
  const and=()=>{let l=un();while(peek()==='and'){p++;l=mk('and',l,un());}return l;};
  const un=()=>{const t=toks[p];
    if(!t)throw new Error('The formula ends too early.');
    if(t.t==='not'){p++;return mk('not',un());}
    if(t.t==='box'||t.t==='dia'||t.t==='forbid'){p++;
      if(t.i<0||t.i>=nA)throw new Error('There is no agent '+(t.i+1)+'. Add more agents above.');
      const a=un();if(t.t==='forbid')return{t:'box',i:0,a:mk('not',a),as:'F'};return{t:t.t,i:t.i,a};}
    if(t.t==='('){p++;const f=iff();if(peek()!==')')throw new Error('A “(” is missing its “)”.');p++;return f;}
    if(t.t==='atom'){p++;return atom(t.p);}
    if(t.t==='bot'){p++;return BOT;}
    throw new Error('Expected a formula but found “'+(SYM[t.t]||t.t)+'”.');};
  if(!toks.length)throw new Error('Empty box.');
  const f=iff();if(p<toks.length)throw new Error('Unexpected “'+(SYM[toks[p].t]||toks[p].p||toks[p].t)+'” after a complete formula.');
  return f;}
function atomsOf(f,s){s=s||new Set();if(f.t==='atom')s.add(f.p);else if(f.a){atomsOf(f.a,s);if(f.b)atomsOf(f.b,s);}return s;}

/* ================= systems ================= */
const AXES=['D','T','B','4','5'];
const SYSTEMS=[['K',''],['D','D'],['T','T'],['B','TB'],['K4','4'],['S4','T4'],['K45','45'],['KD45','D45'],['S5','T5'],['KB','B'],['KD4','D4'],['KD5','D5'],['KDB','DB'],['KB5','B5']];
function normAx(ax){const s=new Set(AXES.filter(a=>ax[a]));
  if(s.has('T'))s.delete('D');
  if(s.has('T')&&(s.has('5')||(s.has('B')&&s.has('4')))){return'T5';}
  if(s.has('B')&&s.has('4')&&!s.has('5'))s.add('5');
  if(s.has('B')&&s.has('5'))s.delete('4'),s.add('4');
  return AXES.filter(a=>s.has(a)).join('');}
function sysName(ax){const n=normAx(ax);const hit=SYSTEMS.find(([,k])=>normAx(axFrom(k))===n);return hit?hit[0]:'K'+n;}
function axFrom(k){const o={};AXES.forEach(a=>o[a]=k.includes(a));return o;}

/* ================= tableau ================= */
function tableau(premises,goal,ax,nA,cap){
  cap=cap||9;nA=nA||1;
  const lines=[];let steps=0;
  const add=o=>{lines.push(o);return lines.length;};
  const nk=(s,w,k)=>(s?'T':'F')+w+'|'+k;
  const ek=(i,w,v)=>i+':'+w+'>'+v;
  const mkB=()=>({nodes:[],idx:new Map(),edges:new Map(),worlds:1,done:new Set(),depth:0,path:'',unfinished:false,blockedBy:{}});
  const clone=b=>({nodes:b.nodes.slice(),idx:new Map(b.idx),edges:new Map(b.edges),worlds:b.worlds,done:new Set(b.done),depth:b.depth,path:b.path,unfinished:b.unfinished,blockedBy:Object.assign({},b.blockedBy)});
  function addNode(b,w,s,f,rule,refs,extra){
    const k=key(f),id=nk(s,w,k);if(b.idx.has(id))return{dup:true};
    const ln=add(Object.assign({kind:'node',w,s,f,rule,refs,depth:b.depth},extra||{}));
    b.nodes.push({w,s,f,k,ln});b.idx.set(id,ln);
    const opp=b.idx.get(nk(!s,w,k));
    if(opp){add({kind:'close',w,refs:[Math.min(opp,ln),Math.max(opp,ln)],depth:b.depth,f});return{closed:true};}
    if(s&&f.t==='bot'){add({kind:'close',w,refs:[ln],depth:b.depth,f,bot:true});return{closed:true};}
    return{ln};}
  function addEdge(b,i,w,v,rule,refs){const k=ek(i,w,v);if(b.edges.has(k))return 0;const ln=add({kind:'rel',i,w,v,rule,refs,depth:b.depth});b.edges.set(k,{i,w,v,ln});return ln;}
  const succ=(b,i,w)=>{const o=[];for(let v=0;v<b.worlds;v++)if(b.edges.has(ek(i,w,v)))o.push(v);return o;};
  function relClose(b){
    for(let i=0;i<nA;i++){
      if(ax.T)for(let w=0;w<b.worlds;w++)if(addEdge(b,i,w,w,'T',[]))return true;
      const E=[...b.edges.values()].filter(e=>e.i===i);
      if(ax.B)for(const e of E)if(addEdge(b,i,e.v,e.w,'B',[e.ln]))return true;
      if(ax['4'])for(const a of E)for(const c of E)if(a.v===c.w&&addEdge(b,i,a.w,c.v,'4',[a.ln,c.ln]))return true;
      if(ax['5'])for(const a of E)for(const c of E)if(a.w===c.w&&addEdge(b,i,a.v,c.v,'5',[a.ln,c.ln]))return true;}
    return false;}
  function blocked(b,w){
    const set=u=>new Set(b.nodes.filter(n=>n.w===u).map(n=>(n.s?'T':'F')+n.k));
    const sw=set(w);
    for(let u=0;u<w;u++){const su=set(u);if([...sw].every(x=>su.has(x))){b.blockedBy[w]=u;return true;}}
    return false;}
  const alpha=n=>{const f=n.f,s=n.s;
    if(f.t==='not')return[[!s,f.a]];
    if(s&&f.t==='and')return[[true,f.a],[true,f.b]];
    if(!s&&f.t==='or')return[[false,f.a],[false,f.b]];
    if(!s&&f.t==='imp')return[[true,f.a],[false,f.b]];
    return null;};
  const beta=n=>{const f=n.f,s=n.s;
    if(s&&f.t==='or')return[[[true,f.a]],[[true,f.b]]];
    if(!s&&f.t==='and')return[[[false,f.a]],[[false,f.b]]];
    if(s&&f.t==='imp')return[[[false,f.a]],[[true,f.b]]];
    if(s&&f.t==='iff')return[[[true,f.a],[true,f.b]],[[false,f.a],[false,f.b]]];
    if(!s&&f.t==='iff')return[[[true,f.a],[false,f.b]],[[false,f.a],[true,f.b]]];
    return null;};
  function expand(b){
    for(;;){
      if(++steps>5000||lines.length>900){b.unfinished=true;add({kind:'open',depth:b.depth,unfinished:true});return{open:true,b,unfinished:true};}
      let acted=false;
      for(const n of b.nodes){if(b.done.has(n.ln))continue;const alt=alpha(n);if(!alt)continue;b.done.add(n.ln);
        for(const[s,g]of alt){const r=addNode(b,n.w,s,g,'prop',[n.ln]);if(r.closed)return{closed:true};}
        acted=true;break;}
      if(acted)continue;
      if(relClose(b))continue;
      for(const n of b.nodes){const f=n.f;if(!((n.s&&f.t==='box')||(!n.s&&f.t==='dia')))continue;
        for(const v of succ(b,f.i,n.w)){const r=addNode(b,v,n.s,f.a,'nu',[n.ln,b.edges.get(ek(f.i,n.w,v)).ln]);if(r.closed)return{closed:true};if(!r.dup){acted=true;break;}}
        if(acted)break;}
      if(acted)continue;
      if(ax.D&&!ax.T){for(const n of b.nodes){const f=n.f;if(!((n.s&&f.t==='box')||(!n.s&&f.t==='dia')))continue;if(succ(b,f.i,n.w).length)continue;
        if(b.worlds>=cap){b.unfinished=true;continue;}const v=b.worlds++;addEdge(b,f.i,n.w,v,'D',[n.ln]);acted=true;break;}
        if(acted)continue;}
      for(const n of b.nodes){const f=n.f;if(!((!n.s&&f.t==='box')||(n.s&&f.t==='dia'))||b.done.has(n.ln))continue;
        if(succ(b,f.i,n.w).some(v=>b.idx.has(nk(n.s,v,key(f.a))))){b.done.add(n.ln);continue;}
        if(ax['4']&&blocked(b,n.w))continue;
        if(b.worlds>=cap){b.unfinished=true;continue;}
        const v=b.worlds++;const el=addEdge(b,f.i,n.w,v,'pi',[n.ln]);b.done.add(n.ln);
        const r=addNode(b,v,n.s,f.a,'piNode',[n.ln,el]);if(r.closed)return{closed:true};
        acted=true;break;}
      if(acted)continue;
      let best=null,bs=-1;
      for(const n of b.nodes){if(b.done.has(n.ln))continue;const alts=beta(n);if(!alts)continue;
        const sc=alts.filter(a=>a.some(([s,g])=>b.idx.has(nk(!s,n.w,key(g))))).length;if(sc>bs){best={n,alts};bs=sc;}}
      if(best){const{n,alts}=best;b.done.add(n.ln);
        for(let j=0;j<alts.length;j++){const c=clone(b);c.depth=b.depth+1;c.path=(b.path?b.path+'.':'')+(j+1);
          add({kind:'branch',label:c.path,refs:[n.ln],depth:c.depth,idx:j,of:alts.length});
          let closed=false;for(const[s,g]of alts[j]){const r=addNode(c,n.w,s,g,'prop',[n.ln]);if(r.closed){closed=true;break;}}
          if(closed)continue;
          const res=expand(c);if(!res.closed)return res;}
        return{closed:true};}
      add({kind:'open',depth:b.depth,unfinished:b.unfinished});
      return{open:true,b,unfinished:b.unfinished};}}
  const b=mkB();let res=null;
  for(const p of premises){const r=addNode(b,0,true,p,'prem',[]);if(r.closed){res={closed:true};break;}}
  if(!res){const r=addNode(b,0,false,goal,'concl',[]);if(r.closed)res={closed:true};}
  if(!res)res=expand(b);
  return Object.assign(res,{lines});
}
function evalM(f,M,w){switch(f.t){case'atom':return M.val[w].has(f.p);case'bot':return false;case'not':return!evalM(f.a,M,w);
  case'and':return evalM(f.a,M,w)&&evalM(f.b,M,w);case'or':return evalM(f.a,M,w)||evalM(f.b,M,w);case'imp':return!evalM(f.a,M,w)||evalM(f.b,M,w);case'iff':return evalM(f.a,M,w)===evalM(f.b,M,w);
  case'box':return M.R[f.i][w].every(v=>evalM(f.a,M,v));case'dia':return M.R[f.i][w].some(v=>evalM(f.a,M,v));}}
function closeRel(R,n,ax){
  const has=(w,v)=>R[w].includes(v),put=(w,v)=>{if(!has(w,v)){R[w].push(v);return true;}return false;};
  let ch=true;while(ch){ch=false;
    for(let w=0;w<n;w++){if(ax.T&&put(w,w))ch=true;
      for(const v of[...R[w]]){if(ax.B&&put(v,w))ch=true;
        for(const u of[...R[v]])if(ax['4']&&put(w,u))ch=true;
        for(const u of[...R[w]])if(ax['5']&&put(v,u))ch=true;}}}
  if(ax.D)for(let w=0;w<n;w++)if(!R[w].length)R[w].push(w);
  R.forEach(r=>r.sort((a,b)=>a-b));return R;}
function modelFromBranch(b,ax,nA){
  const n=b.worlds,R=[];for(let i=0;i<nA;i++){R.push([...Array(n)].map(()=>[]));}
  b.edges.forEach(e=>{if(!R[e.i][e.w].includes(e.v))R[e.i][e.w].push(e.v);});
  Object.entries(b.blockedBy).forEach(([w,u])=>{for(let i=0;i<nA;i++)R[i][u].forEach(v=>{if(!R[i][+w].includes(v))R[i][+w].push(v);});});
  R.forEach(r=>closeRel(r,n,ax));
  const val=[...Array(n)].map(()=>new Set());b.nodes.forEach(x=>{if(x.s&&x.f.t==='atom')val[x.w].add(x.f.p);});
  return{n,R,val};}
function checkModel(M,prem,goal){return prem.every(p=>evalM(p,M,0))&&!evalM(goal,M,0);}
function relOK(R,n,ax){
  for(let w=0;w<n;w++){if(ax.T&&!R[w].includes(w))return false;if(ax.D&&!R[w].length)return false;
    for(const v of R[w]){if(ax.B&&!R[v].includes(w))return false;
      for(const u of R[v])if(ax['4']&&!R[w].includes(u))return false;
      for(const u of R[w])if(ax['5']&&!R[v].includes(u))return false;}}
  return true;}
function bruteModel(prem,goal,ax,nA,maxN,budget){
  maxN=maxN||3;budget=budget||200000;
  const as=[...[...prem,goal].reduce((s,f)=>atomsOf(f,s),new Set())];
  for(let n=1;n<=maxN;n++){
    const rels=[];for(let m=0;m<(1<<(n*n));m++){const R=[...Array(n)].map((_,w)=>{const o=[];for(let v=0;v<n;v++)if((m>>(w*n+v))&1)o.push(v);return o;});if(relOK(R,n,ax))rels.push(R);}
    const nv=Math.pow(2,n*as.length),combos=Math.pow(rels.length,nA)*nv;
    if(combos>budget)break;
    const idx=new Array(nA).fill(0);
    for(let c=0;c<Math.pow(rels.length,nA);c++){let x=c;for(let i=0;i<nA;i++){idx[i]=x%rels.length;x=Math.floor(x/rels.length);}
      const R=idx.map(k=>rels[k]);
      for(let v=0;v<nv;v++){const val=[...Array(n)].map((_,w)=>new Set(as.filter((a,j)=>(v>>(w*as.length+j))&1)));
        const M={n,R,val};if(checkModel(M,prem,goal))return M;}}}
  return null;}
function decide(prem,goal,ax,nA){
  const tb=tableau(prem,goal,ax,nA);
  if(tb.closed)return{valid:true,tb};
  let M=null;
  if(tb.b){const m=modelFromBranch(tb.b,ax,nA);if(checkModel(m,prem,goal))M=m;}
  if(!M)M=bruteModel(prem,goal,ax,nA);
  return{valid:M?false:null,tb,M};}

return {tableau,decide,key,sub,str};})();
