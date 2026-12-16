const $ = id => document.getElementById(id);
const src = $('src');
const imp = (a,b) => "lo du'u "+a+" kei cu nibli lo du'u "+b+" kei";
const p='broda', q='brode', r='brodi';
const samples = {
  auto:[
    ['恒等',imp(p,p),'同じ命題を仮定すると、その命題をそのまま導けます。'],
    ['定数',imp(p,imp(q,p)),'P₀ を仮定すれば、次にどんな命題を仮定しても P₀ を使えます。'],
    ['合成',imp(imp(q,r),imp(imp(p,q),imp(p,r))),'P₀ から P₁ へ、P₁ から P₂ へ。2つの含意をつなげます。'],
    ['反例',imp(p,q),'P₀ を仮定しただけで、別の命題 P₁ を導けるか試します。'],
    ['パースの法則',imp(imp(imp(p,q),p),p),'古典論理では成り立ちます。構成的な証明探索と二値の反例探索の違いを確認できます。'],
    ['対象外','ganai broda gi broda','一般のロジバンで使える表現でも、FLP-0 の対象外なら拒否します。']
  ],
  manual:[
    ['恒等','identity : P -> P := intro h0; exact h0','仮定 h0 を置き、その仮定を使ってゴールを閉じます。'],
    ['含意の適用','forward : (P -> Q) -> P -> Q := intro h0; intro h1; apply h0; exact h1','apply h0 でゴールを Q から P に変換します。'],
    ['定理の参照','identity : P -> P := intro h0; exact h0\ncopy : P -> P := exact identity','先に検査した定理を後の行から参照できます。'],
    ['型エラー','wrong : P -> Q := intro h0; exact h0','仮定の型とゴールの型が一致しない例です。']
  ]
};
const messages=[
 ['証明を検証しました','Rust 検査器が元の命題に対する証明を確認しました。'],
 ['判定保留','探索範囲内で証明も二値の反例も見つかりませんでした。反例がないだけでは構成的な証明にはなりません。'],
 ['構文を確認してください','文全体を解析できません。単語の区切りや kei の位置を確認してください。'],
 ['FLP-0 の対象外です','broda、brode、brodi と明示的な nibli 構文を使ってください。'],
 ['上限に達しました','文を短くするか、入れ子を減らしてください。'],
 ['構文木を検証できません','入力と解析結果が一致しません。'],
 ['証明が拒否されました','Rust 検査器が証明を受理しませんでした。'],
 ['検査に失敗しました','入力や実行環境を確認してください。'],
 ['証明を確認してください','手順の抜けや型の不一致を確認してください。'],
 ['反例を検証しました','次の割り当てで式全体が偽になることを Rust 検査器が確認しました。']
];
let mode='auto', selected=0, result, worker, timer, pending=false, ready=false;
let serial=0, request=0, requested=null;
const encoder=new TextEncoder();
const cap=()=>mode==='auto'?4096:65536;
// UTF-8 is never shorter than the UTF-16 code-unit count for JS strings.
// Avoid allocating another huge buffer merely to display the byte meter.
const byteCount=()=>src.value.length>cap()?null:encoder.encode(src.value).length;
const el=(tag,text)=>{const node=document.createElement(tag);node.textContent=text;return node;};
const pressed=(node,on)=>node.setAttribute('aria-pressed',String(on));
const pretty=s=>s.replaceAll('->','→').replace(/P([012])/g,(_,n)=>'P'+'₀₁₂'[n]);
function show(title,detail,kind='',formula=''){
  const box=$('result');
  box.className=kind;
  const label=el('strong',title);
  label.prepend(el('i',kind==='good'?'✓':kind==='bad'?'!':'·'));
  box.replaceChildren(label);
  if(formula) {
    const f=el('div',pretty(formula));
    f.className='formula';
    box.append(f);
  }
  box.append(el('p',detail));
  $('details').hidden=true;
  $('view').replaceChildren();
  $('time').textContent='';
}
function view(code){
  if(!result)return;
  pressed($('code'),code);
  pressed($('mapping'),!code);
  const pane=$('view');
  pane.replaceChildren();
  if(code){
    pane.append(el('p','生成した Lean 4 コードです。Lean での検証は未実行です。'),el('pre',result.lean));
    const copy=el('button','コードをコピー');
    copy.className='link';
    copy.onclick=async()=>{
      try{await navigator.clipboard.writeText(result.lean);copy.textContent='コピーしました';}
      catch{copy.textContent='コードを選択してコピーしてください';}
    };
    pane.append(copy);
    return;
  }
  for(const [,span,text,,formula] of result.nodes){
    const row=el('button','');
    row.className='row';
    row.title=text;
    row.append(el('span',text),el('b',pretty(formula)));
    row.onclick=()=>{src.focus();src.setSelectionRange(...span.split('..').map(Number));};
    pane.append(row);
  }
  pane.append(el('p','行を選ぶと、対応する原文をハイライトします。'));
}
function finish(data){
  clearTimeout(timer);
  pending=false;
  result=data;
  data.source=requested?.source;
  data.mode=requested?.mode;
  const [title,detail]=messages[data.status];
  const ok=data.status===0;
  if(mode==='manual'){
    const errors=data.diagnostics.map(d=>(d.line+1)+' 行目 · '+d.message);
    show(ok?'すべて検査済み':title,
         [data.verified.length?'検査済み · '+data.verified.join(', '):'',...errors].filter(Boolean).join('\n')||'宣言を入力してください。',ok?'good':'bad');
  }else{
    show(title,detail,ok?'good':data.status===1?'':'bad',data.nodes?.at(-1)?.[4]);
    if(data.status===9){
      const values=data.model.flatMap((value,i)=>
        data.nodes.some(row=>row[4]==='P'+i)
          ? [pretty('P'+i)+' ('+[p,q,r][i]+') = '+(value?'真':'偽')] : []);
      $('result').append(el('p',values.join('\n')));
    }
    if(ok&&data.certificate) $('result').append(saver(data));
    if(data.nodes?.length){
      $('details').hidden=false;
      $('code').hidden=!data.lean;
      view(false);
    }
  }
  $('time').textContent=data.ms.toFixed(2)+' ms';
}
// Offer only the checked LPFLP001 bytes for the source shown now. Editing,
// switching mode or rerunning replaces this result and detaches the button.
function saver(data){
  const wrap=el('div','');
  wrap.className='save';
  const button=el('button','証明書を保存 (.lpf)');
  button.className='link';
  button.id='save';
  button.onclick=()=>{
    if(result!==data||pending||mode!=='auto'||data.mode!=='auto'||src.value!==data.source){
      button.disabled=true;
      button.textContent='入力が変更されたため保存できません';
      return;
    }
    const url=URL.createObjectURL(new Blob([data.certificate],{type:'application/octet-stream'}));
    const link=document.createElement('a');
    link.href=url;
    link.download='flp0-proof.lpf';
    document.body.append(link);
    link.click();
    link.remove();
    setTimeout(()=>URL.revokeObjectURL(url),0);
  };
  wrap.append(button,el('p','原文と証明項を含む LPFLP001 証明書です。受け取った人は同じ原文を別に用意し、ネイティブ検査器で再検査できます。Lean は実行していません。'));
  return wrap;
}
function stop(){
  clearTimeout(timer);
  worker?.terminate();
  worker=null;
  ready=pending=false;
  request=0;
  requested=null;
  result=null;
  $('runtime').className='runtime';
  $('runtime').textContent='Wasm 待機中';
}
function error(){
  stop();
  show('実行を中断しました','通信環境やブラウザを確認して再実行してください。','bad');
}
function run(){
  if(pending) stop();
  result=null;
  const bytes=byteCount();
  if(bytes===null||bytes>cap()){
    stop();
    show(...messages[4],'bad');
    return;
  }
  if(!src.value.trim()){show('入力が空です','例題を選択するか、命題を入力してください。');return;}
  const payload={source:src.value,mode,id:++serial};
  request=payload.id;
  requested=payload;
  pending=true;
  show('検査中…','ブラウザ内で処理しています。');
  timer=setTimeout(error,20000);
  const send=()=>{
    try{worker.postMessage(payload);}
    catch{error();}
  };
  if(ready){send();return;}
  $('runtime').textContent='Wasm 読込中';
  let w;
  try{w=worker=new Worker(new URL('./worker.js',import.meta.url),{type:'module'});}
  catch{error();return;}
  w.onerror=()=>{if(worker===w) error();};
  w.onmessageerror=w.onerror;
  w.onmessage=({data})=>{
    if(worker!==w)return;
    if(!data||typeof data!=='object'){error();return;}
    if(data.ready&&!ready&&pending){
      ready=true;
      $('runtime').textContent='Wasm 準備完了';
      $('runtime').className='runtime ready';
      send();
    }else if(data.failed&&(data.id===request||!ready)){error();}
    else if(pending&&data.id===request){
      try{finish(data);}
      catch{error();}
    }
  };
}
function edited(){
  if(pending)stop();
  result=null;
  const bytes=byteCount();
  $('size').textContent=(bytes===null?'>'+cap():bytes)+' / '+cap()+' B';
  const index=samples[mode].findIndex(x=>x[1]===src.value);
  [...$('examples').children].forEach((b,i)=>pressed(b,i===index));
  $('hint').textContent=samples[mode][index]?.[2]??(mode==='auto'?"含意は lo du'u A kei cu nibli lo du'u B kei と書きます。":"1行につき1つの宣言を入力してください。");
  show('未検査','入力が変更されました。もう一度実行してください。');
}
function choose(i){
  selected=i;
  src.value=samples[mode][i][1];
  edited();
  run();
}
function setMode(value){
  mode=value;
  const auto=mode==='auto';
  pressed($('auto'),auto);
  pressed($('manual'),!auto);
  $('label').textContent=auto?'ロジバン入力':'証明スクリプト';
  $('language').textContent=auto?'FLP-0':'PROOF';
  $('run').firstElementChild.textContent=auto?'▶　証明する':'▶　検査する';
  $('examples').replaceChildren(...samples[mode].map(([title],i)=>{
    const button=el('button',title);
    button.onclick=()=>choose(i);
    return button;
  }));
  choose(0);
}
src.oninput=edited;
src.onkeydown=e=>{if(e.key==='Enter'&&(e.ctrlKey||e.metaKey)){e.preventDefault();run();}};
$('auto').onclick=()=>setMode('auto');
$('manual').onclick=()=>setMode('manual');
$('reset').onclick=()=>choose(selected);
$('run').onclick=run;
$('mapping').onclick=()=>view(false);
$('code').onclick=()=>view(true);
setMode('auto');
