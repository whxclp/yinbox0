
// ===== PWA 注册 =====
if('serviceWorker' in navigator){ window.addEventListener('load', ()=>{ navigator.serviceWorker.register('sw.js').catch(()=>{}); }); }
// ===== 数据 =====
const INSTRUMENTS = ['二胡','唢呐','笛子','钢琴','小提琴','吉他','古筝','琵琶','大提琴','长笛','萨克斯','小号','手风琴','葫芦丝','埙','箫','扬琴','阮','口琴','陶笛'];
let songs = [];        // 全量歌单（来自 songs.json）
let shown = [];        // 当前筛选后展示的歌单（播放按此顺序）
let cur = -1;          // 当前播放歌在 shown 中的下标
let playQueue = null;  // 当前播放队列（shown 下标数组）：从「收藏」起播时=收藏列表顺序；null=按 shown 全局顺序
let mode = 0;          // 0顺序 1循环 2单曲 3随机
const MODES = ['顺序','循环','单曲','随机'];
let favFilter = false;
let curOnline = null;
let lastOnlineResults = [];
let favs = {};
try{ favs = JSON.parse(localStorage.getItem('cloudFavs')||'{}'); }catch(e){ favs = {}; }
let favsBanned = {};
try{ favsBanned = JSON.parse(localStorage.getItem('cloudFavsBanned')||'{}'); }catch(e){ favsBanned = {}; }
// 新入库的歌先自动进「收藏」，NEW_DAYS 天后自动归位到原分类（改 newHoldDays 可调天数）
let NEW_DAYS = parseInt(localStorage.getItem('newHoldDays')||'7', 10); if(!(NEW_DAYS>0)) NEW_DAYS = 7;
function isHeldNew(s){
  if(!s || !s.added) return false;
  const t = Date.parse(String(s.added));
  if(isNaN(t)) return false;
  return (Date.now() - t) < NEW_DAYS*86400000;
}
function inFav(s){
  if(!s) return false;
  if(favs[s.file] || favs[s.title]) return true;
  if(favsBanned[s.file]) return false;
  return isHeldNew(s);
}
// ===== 一键打开本机流畅版，并把收藏带过去 =====
// 收藏不再塞进地址栏（以前是 #fav=YINFAV1%3A%7B... 那一长串）。
// 现在先把收藏码 POST 给本机服务的 /favhandoff 暂存，再跳到干净地址，
// 落地页进来后自己 GET /favhandoff 取走。老地址（带 #fav=）仍然认，兼容旧链接。
const LOCAL_BASE = 'http://127.0.0.1:8093';
function openLocal(){
  // 用原来那套“必进”的写法：直接把收藏码放到 #fav= 跳过去。
  // 落地页一进来就会把地址清洗成 /pc-player.html，所以地址栏只会闪一下长串，不会停留。
  const payload = 'YINFAV1:' + JSON.stringify(favs);
  window.location.href = LOCAL_BASE + '/pc-player.html#fav=' + encodeURIComponent(payload);
}
// 把收藏码并入本机收藏（并清掉对应的“取消收藏”标记）
function applyFavPayload(raw){
  try{
    if(!raw || String(raw).indexOf('YINFAV1:') !== 0) return false;
    const obj = JSON.parse(String(raw).slice(8));
    if(!obj || typeof obj !== 'object') return false;
    favs = Object.assign({}, favs, obj);
    localStorage.setItem('cloudFavs', JSON.stringify(favs));
    Object.keys(obj).forEach(k=>{ delete favsBanned[k]; });
    localStorage.setItem('cloudFavsBanned', JSON.stringify(favsBanned));
    return true;
  }catch(e){ return false; }
}
// 落地页接收①：老式的 #fav= 长链接，取完顺手把地址洗干净
(function importHashFavs(){
  try{
    const m = location.hash.match(/fav=([^&]+)/);
    if(!m) return;
    const raw = decodeURIComponent(m[1]);
    if(!applyFavPayload(raw)) return;
    history.replaceState(null, '', location.pathname + location.search);
  }catch(e){}
})();
// 落地页接收②：本机服务 /favhandoff 里暂存的收藏
(async function importHandoffFavs(){
  try{
    const r = await fetch('/favhandoff', {cache:'no-store'});
    const j = await r.json();
    if(j && j.payload && applyFavPayload(j.payload)){
      if(typeof applyFilter === 'function' && songs && songs.length){ applyFilter(); }
    }
  }catch(e){}
})();

const audio = new Audio();
audio.preload = 'metadata';
const mvWrap = document.getElementById('mvWrap');
const mvPlayer = document.getElementById('mvPlayer');
mvPlayer.preload = 'metadata';
// 双击 MV 视频全屏 / 退出全屏
mvPlayer.addEventListener('dblclick', function(){
  if(document.fullscreenElement){ document.exitFullscreen(); }
  else if(mvPlayer.requestFullscreen){ mvPlayer.requestFullscreen(); }
});
let curMedia = audio;   // 当前播放的媒体（audio 或 video）

// 兜底：加载时强制回到主界面（防止手机浏览器恢复上次的「网上搜歌」面板状态）
try{ document.getElementById('onlineSearch').style.display='none'; }catch(e){}

// ===== 歌单加载（本机缓存秒开 + 多线路并发 + gzip 小包 + 歌词分离）=====
// 背景：GitHub Pages 国内直连很慢（实测 767KB 的 songs.json 要 30~60s）。
// 现在的做法：
//   ① 歌单拆成「列表」和「歌词」两个文件：列表仅 30KB(gz)，先把界面秒开；
//      歌词单独后台加载，播到有词的歌时已经就位。
//   ② 优先走加速镜像 gh-proxy（实测比直连快 5~6 倍），镜像与官方站多线路抢答，谁先回用谁。
//   ③ 上一份歌单/歌词缓存在 localStorage，二次打开 0 等待。
const SONGS_CACHE_KEY = 'cloudSongsCacheV2';
const LRC_CACHE_KEY = 'cloudLrcCacheV1';
const SONGS_REPO = (function(){
  try{
    var seg = location.pathname.split('/').filter(Boolean)[0];
    return (location.hostname.indexOf('github.io') >= 0 && seg) ? seg : 'yinbox3';
  }catch(e){ return 'yinbox3'; }
})();
const SONGS_RAW = 'https://raw.githubusercontent.com/whxclp/' + SONGS_REPO + '/main/';
const SONGS_MIRROR = 'https://gh-proxy.com/';
let lrcMap = null;

function songsApplyData(d){
  songs = Array.isArray(d.songs) ? d.songs.filter(s=>s && s.file) : [];
  // 收藏 = 用户显式点序号收藏（本设备 localStorage）；新入库歌曲不自动进收藏
  // 首次打开：无收藏记录则空收藏，全部歌曲显示在「歌曲」分类
  applyFilter();
}
function songsReadCache(key){
  try{
    var o = JSON.parse(localStorage.getItem(key) || 'null');
    return (o && o.d) ? o : null;
  }catch(e){ return null; }
}
function songsWriteCache(key, text){
  try{ localStorage.setItem(key, JSON.stringify({t: Date.now(), n: text.length, d: JSON.parse(text)})); }catch(e){}
}
function songsGunzip(buf){
  if(typeof DecompressionStream !== 'function') return Promise.reject(new Error('no DecompressionStream'));
  var ds = new DecompressionStream('gzip');
  return new Response(new Response(buf).body.pipeThrough(ds)).text();
}
function songsFetchOne(url, gz, ms){
  var ctrl = new AbortController();
  var tid = setTimeout(function(){ ctrl.abort(); }, ms);
  return fetch(url, {signal: ctrl.signal, cache: 'force-cache'})
    .then(function(r){
      if(!r.ok) throw new Error('HTTP ' + r.status);
      return gz ? r.arrayBuffer().then(songsGunzip) : r.text();
    })
    .finally(function(){ clearTimeout(tid); });
}
// 多线路抢答：镜像优先，官方站兜底
function songsRace(name, gz, mirrorMs, directMs){
  var lines = [
    songsFetchOne(SONGS_MIRROR + SONGS_RAW + name + '.gz', true, mirrorMs),
    songsFetchOne(SONGS_MIRROR + SONGS_RAW + name, false, mirrorMs + 10000),
    songsFetchOne(name + '?v=' + Date.now(), false, directMs)
  ];
  return new Promise(function(resolve, reject){
    var done = false, fails = 0;
    lines.forEach(function(p){
      p.then(function(t){ if(!done){ done = true; resolve(t); } })
       .catch(function(){ fails++; if(!done && fails === lines.length) reject(new Error('all sources failed')); });
    });
  });
}
// 把歌词并进已加载的歌单（列表里没有 lrc 字段时用）
function songsMergeLrc(){
  if(!lrcMap) return 0;
  var n = 0;
  songs.forEach(function(s){ if(!s.lrc && lrcMap[s.file]){ s.lrc = lrcMap[s.file]; n++; } });
  if(n && cur >= 0){
    var cs = shown[cur];
    if(cs && cs.lrc){
      var lrc = parseLrc(cs.lrc || '');
      if(lrc && lrc.lines && lrc.lines.length){ showLyric(lrc, 0); renderTracks(cs, lrc); }
    }
  }
  return n;
}
function songsLoadLrc(){
  var cached = songsReadCache(LRC_CACHE_KEY);
  if(cached && cached.d){ lrcMap = cached.d; songsMergeLrc(); }
  songsRace('lrc.json', true, 20000, 45000).then(function(t){
    var d = JSON.parse(t);
    if(!d || typeof d !== 'object') throw new Error('bad lrc json');
    lrcMap = d;
    songsMergeLrc();
    songsWriteCache(LRC_CACHE_KEY, t);
  }).catch(function(){});
}
function loadSongs(){
  var cached = songsReadCache(SONGS_CACHE_KEY);
  if(cached && cached.d){
    try{ songsApplyData(cached.d); }catch(e){ cached = null; }
  }
  // ① 先拿「轻列表」（30KB gz）：镜像 → 官方站
  songsRace('songs.light.json', true, 15000, 40000).then(function(t){
    var d = JSON.parse(t);
    if(!d || !Array.isArray(d.songs)) throw new Error('bad songs json');
    var changed = !cached || (t.length !== cached.n);
    if(changed){ songsApplyData(d); }
    songsWriteCache(SONGS_CACHE_KEY, t);
    songsMergeLrc();
    // ② 歌词后台补：列表已上屏，不挡打开速度
    setTimeout(songsLoadLrc, 600);
  }).catch(function(){
    // ③ 轻列表都不通，退回完整 songs.json（老结构，自带 lrc）
    songsRace('songs.json', true, 30000, 60000).then(function(t){
      var d = JSON.parse(t);
      if(!d || !Array.isArray(d.songs)) throw new Error('bad songs json');
      songsApplyData(d);
    }).catch(function(){
      if(!cached){
        document.getElementById('list').innerHTML =
          '<div class="empty">歌单加载失败。<br>如果是本地双击打开（file://），浏览器不允许读取歌曲清单——<br>请部署到 GitHub 网页后使用（见 README 第一步）。</div>';
      }
    });
  });
}

// ===== 工具分类（可下载的小脚本；文件统一放媒体仓 yinbox3）=====
const TOOLS = [
  {name:'双响炮', href:'https://whxclp.github.io/yinbox3/双响炮2.5.2.user.js', save:'双响炮2.5.2.user.js', desc:'抖音等视频站过滤广告·直播·登录弹窗，自定义清晰度，禁自动播放、双击全屏（需先装暴力猴）'},
  {name:'歌词配轴工具', href:'https://whxclp.github.io/yinbox3/歌词配轴工具.html', save:'歌词配轴工具.html', desc:'音频/视频打轴、导出 LRC·SRT，可去掉画面上的歌词与水印'},
  {name:'视频音频合并·单文件版', href:'https://whxclp.github.io/yinbox3/视频音频合并.html', save:'视频音频合并.html', desc:'三模式合成：①视频小段拼接 ②音频小段拼接 ③音视频合成；双击本文件即用，纯本地不上传'},
  {name:'视频音频合并·扩展版', href:'https://whxclp.github.io/yinbox3/视频音频合并扩展.zip', save:'视频音频合并扩展.zip', desc:'扩展版 1.2.0：装进浏览器工具栏点开即用；解压后在 edge://extensions 选择「加载解压缩的扩展」'},
  {name:'视频音频合并·扩展版（含Cookie）', href:'https://whxclp.github.io/yinbox3/视频音频合并扩展（含Cookie）.zip', save:'视频音频合并扩展（含Cookie）.zip', desc:'扩展版（含 Cookie 采集）：合成时可带上网页 Cookie 抓直链；解压后在 edge://extensions 选择「加载解压缩的扩展」'},
  {name:'三合一插件 v3.0', href:'https://whxclp.github.io/yinbox3/三合一插件（Cookie+网盘清理+音视频合并）v3.0.zip', save:'三合一插件（Cookie+网盘清理+音视频合并）v3.0.zip', desc:'MV3 扩展三合一：Cookie 采集 + 百度网盘清理 + 音视频合并；解压后在 edge://extensions 选择「加载解压缩的扩展」'},
  {name:'视频音频合并·脚本版', href:'https://whxclp.github.io/yinbox3/视频音频合并.user.js', save:'视频音频合并.user.js', desc:'篡改猴脚本版 1.2.0：装好篡改猴后，在任意网页的脚本菜单里打开同一套三模式界面'},
  {name:'新实力·录制增强版', href:'https://whxclp.github.io/yinbox3/%E6%96%B0%E5%AE%9E%E5%8A%9B_%E5%BD%95%E5%88%B6%E5%A2%9E%E5%BC%BA%E7%89%88.user.js', save:'新实力_录制增强版.user.js', desc:'新实力视频下载：开开关才抓、真实听完到片尾才允许合并，分段嗅探与直链解析（需先装暴力猴）'},
  {name:'电视盒子助手·BoxADB 网页版桥接', href:'https://whxclp.github.io/yinbox3/电视盒子助手（BoxADB网页版桥接）.zip', save:'电视盒子助手（BoxADB网页版桥接）.zip', desc:'Windows 上跑 boxadb-bridge.exe（监听 127.0.0.1:8765），浏览器开 wukongdaily.github.io/boxadb 填盒子 IP 即可无线 adb；启动.bat 里改 TV_IP，盒子需先 USB 执行过一次 adb tcpip 5555'}
];

// ===== 筛选与分类 =====
function classify(s){
  const raw = String(s.title||'') + ' ' + String(s.artist||'');
  if(raw.includes('蒲剧')) return 'puju';
  if(raw.includes('二人转')) return 'errenzhuan';
  if(s && s.type === 'mv') return 'mv';
  if(s && s.type === 'instrument') return 'instrument';
  if(raw.includes('（曲）') || raw.includes('(曲)')) return 'instrument';
  for(const i of INSTRUMENTS){ if(raw.includes(i)) return 'instrument'; }
  return 'song';
}
function isExtFile(s){
  return !/\.(mp3|mp4|m4a|aac|wav|flac|ogg|webm|ogv)(\?|#|$)/i.test(String(s && s.file || ''));
}
function applyFilter(){
  const kw = (document.getElementById('kw').value||'').trim().toLowerCase();
  const normTxt = t=>String(t||'').toLowerCase().replace(/[（()）\s，,。.·・-]/g,'');
  const needle = normTxt(kw);
  // 搜索时自动切回「全部」：否则当前分类（如 MV）会把别的分类里的命中结果藏起来，看着像"搜不到"
  if(needle) window._yinboxView = '__all__';
  shown = songs.filter(s=>{
    // 收藏状态不参与筛选：已收藏进原分组，未收藏（取消过的）进「备选」分类
    if(!needle) return true;
    return (normTxt(s.title)+' '+normTxt(s.artist)).includes(needle);
  });
  // 显示顺序 = 播放顺序：按标题自然排序（数字序），合集内相邻
  // 显示顺序 = 播放顺序：歌曲组最优先，其次合集分类，再其他；组内标题自然排序，合集内相邻
  const gr = s=>{ if(s.coll) return 1; const c=classify(s); return c==='song'?0:(c==='instrument'?2:(c==='puju'?3:(c==='errenzhuan'?4:5))); };
  shown.sort((a,b)=>{
    const ga=gr(a), gb=gr(b);
    if(ga!==gb) return ga-gb;
    if(a.coll && b.coll && a.coll!==b.coll) return String(a.coll).localeCompare(String(b.coll),'zh-Hans-CN',{numeric:true});
    return String(a.title||'').localeCompare(String(b.title||''),'zh-Hans-CN',{numeric:true});
  });
  playQueue = null;   // 筛选/收藏变化后旧队列可能失效，下次从列表点播时会重建
  render();
}
// ===== 网上搜歌 =====
let SEARCH_API = localStorage.getItem('searchApi') || localStorage.getItem('searchApiAuto') || 'https://1405f253.r27.cpolar.top';
// 地址自动发现：每次打开读本站 search-api.json（看门狗在隧道地址变化时自动更新它）
fetch('search-api.json?t='+Date.now()).then(r=>r.json()).then(j=>{
  if(j && j.api){
    if(!localStorage.getItem('searchApi')){
      SEARCH_API = j.api;
      localStorage.setItem('searchApiAuto', j.api);
    }else if(localStorage.getItem('searchApi')!==j.api){
      // 手动配置过的地址和最新发布的不一致：探活，不通就自动切到最新地址（解决隧道换地址后一直搜不出来）
      Promise.race([fetch(SEARCH_API+'/ping').then(r=>r.ok).catch(()=>false), new Promise(res=>setTimeout(()=>res(false),4000))]).then(ok=>{
        if(!ok){ SEARCH_API = j.api; localStorage.removeItem('searchApi'); localStorage.setItem('searchApiAuto', j.api); }
      });
    }
  }
}).catch(()=>{});
(function(){
  try{
    const saved = JSON.parse(localStorage.getItem('cloudSearchResult')||'null');
    if(saved && saved.html){
      document.getElementById('oresults').innerHTML = saved.html;
      document.querySelectorAll('#oresults .oitem.playing').forEach(el=>el.classList.remove('playing'));
      document.getElementById('okw').value = saved.kw || localStorage.getItem('cloudSearchKw')||'';
      // 只恢复搜索记录，不自动弹出搜歌页（点「网上搜歌」再看）
    }
  }catch(e){}
  renderHist();
})();
function toggleOnline(){
  const el = document.getElementById('onlineSearch');
  el.style.display = el.style.display === 'block' ? 'none' : 'block';
  if(el.style.display === 'block'){ renderHist(); const ok=document.getElementById('okw'); ok.value = ok.value || localStorage.getItem('cloudSearchKw')||''; ok.focus(); }
}
document.getElementById('okw').addEventListener('keydown', e=>{ if(e.key==='Enter' && !e.isComposing && e.keyCode!==229) searchOnline(); });
function searchOnline(){
  const kw = document.getElementById('okw').value.trim();
  const box = document.getElementById('oresults');
  localStorage.setItem('cloudSearchKw', kw);
  if(!kw){ box.innerHTML = '<div class="empty">请输入歌名或歌手</div>'; return; }
  box.innerHTML = '<div class="empty">搜索中…（网易云+酷狗+QQ+B站，自动过滤VIP）</div>';
  fetch(SEARCH_API + '/search?kw=' + encodeURIComponent(kw))
    .then(r=>r.json())
    .then(j=>{
      if(!j.playable || !j.playable.length){
        box.innerHTML = '<div class="empty">没有可播放的版本（VIP/失效已过滤）。<br>把歌名告诉我，我人工搜抖音/视频号找好版本。</div>';
        return;
      }
        lastOnlineResults = j.playable;
        const wants = JSON.parse(localStorage.getItem('cloudWants')||'[]');
      box.innerHTML = j.playable.map(r=>{
        const srcTxt = r.source==='netease' ? '网易' : r.source==='kugou' ? '酷狗' : r.source==='qq' ? 'QQ' : 'B站';
        const srcCls = r.source==='netease' ? 'n' : r.source==='kugou' ? 'k' : r.source==='qq' ? 'q' : 'b';
        const wanted = wants.some(w=>w.source===r.source && w.id===r.id);
        const playing = curOnline && curOnline.src===r.source && curOnline.id===r.id;
        return '<div class="oitem'+(playing?' playing':'')+'">'
          + '<span class="src '+srcCls+'">'+srcTxt+'</span>'
          + '<div class="meta"><div class="t">'+esc(r.title)+'</div><div class="a">'+esc(r.artist||'')+(r.extra?' · '+esc(r.extra):'')+'</div></div>'
          + '<button class="play" onclick="tryOnline(this,\''+r.source+'\',\''+escJs(r.id)+'\')">试听</button>'
          + '<button class="'+(wanted?'wanted':'want')+'" onclick="wantAdd(this,\''+r.source+'\',\''+escJs(r.id)+'\')">'+(wanted?'已标记':'归队')+'</button>'
          + '</div>';
      }).join('') + '<div class="tip">共 '+j.playable.length+' 个可播版本，已过滤 '+j.blocked.length+' 个VIP/失效。QQ为官方正版源，网易云/酷狗为正版标注；B站为视频（含教学/翻唱/现场）。智能排序：歌名歌手全匹配的排最前。</div>';
      localStorage.setItem('cloudSearchResult', JSON.stringify({kw: kw, html: box.innerHTML}));
      saveHist(kw); renderHist();
    })
    .catch(e=>{
      box.innerHTML = '<div class="empty">搜索失败：'+esc(e.message)+'<br>电脑端需先启动搜索服务；手机端需配置云端接口。</div>';
    });
}
function tryOnline(btn, src, id){
  stopMedia();
  exitMvMode();
  curOnline = {src:src, id:id};
  document.querySelectorAll('#oresults .oitem.playing').forEach(el=>el.classList.remove('playing'));
  let row = null;
  if(btn && btn.closest){ row = btn.closest('.oitem'); if(row) row.classList.add('playing'); }
  const title = row ? (row.querySelector('.t').textContent||'') : '';
  const artist = row ? (row.querySelector('.a').textContent||'') : '';
  const hit = (lastOnlineResults||[]).find(r=>r.source===src && String(r.id)===String(id));
  playOnline(src, id, title, artist, hit && hit.url);
}
function playOnline(src, id, title, artist, url){
  if(url){ startOnlineAudio(url, src, id, title, artist, true); return; }
  fetch(SEARCH_API + '/play?src='+src+'&id='+encodeURIComponent(id))
    .then(r=>r.json())
    .then(j=>{
      if(j.url){ startOnlineAudio(j.url, src, id, title, artist, false); }
      else { alert('该版本暂不可播'); }
    })
    .catch(e=>alert('获取播放链接失败：'+e.message));
}
function startOnlineAudio(url, src, id, title, artist, canRefresh){
  audio.src = url;
  audio.onerror = canRefresh ? function(){
    audio.onerror = null;
    fetch(SEARCH_API + '/play?src='+src+'&id='+encodeURIComponent(id))
      .then(r=>r.json())
      .then(j=>{ if(j.url && curOnline && curOnline.src===src && curOnline.id===id){ startOnlineAudio(j.url, src, id, title, artist, false); } })
      .catch(()=>{});
  } : null;
  audio.play().catch(()=>{});
  document.getElementById('nowTitle').textContent = title || '网上试听';
  document.getElementById('nowArtist').textContent = artist;
  setMediaSession(document.getElementById('nowTitle').textContent, document.getElementById('nowArtist').textContent);
  document.getElementById('lyricBox').style.display='none';
  loadOnlineLyric(src, id);
  syncControls();
}
function loadOnlineLyric(src, id){
  const box = document.getElementById('lyricBox');
  if(src !== 'netease'){ box.style.display='none'; return; }
  fetch(SEARCH_API + '/lyric?src='+src+'&id='+encodeURIComponent(id))
    .then(r=>r.json())
    .then(j=>{
      if(j && j.lrc){
        const lrc = parseLrc(j.lrc);
        if(!lrc){ box.style.display='none'; return; }
        audio.ontimeupdate = ()=> updateProg(lrc);
        showLyric(lrc, audio.currentTime||0);
      } else { box.style.display='none'; }
    })
    .catch(()=>{ box.style.display='none'; });
}
function wantAdd(btn, src, id){
  let w = JSON.parse(localStorage.getItem('cloudWants')||'[]');
  const i = w.findIndex(x=>x.source===src && x.id===id);
  if(i >= 0){
    w.splice(i, 1);
    btn.className = 'want';
    btn.textContent = '归队';
  } else {
    w.push({source:src, id:id});
    btn.className = 'wanted';
    btn.textContent = '已标记';
  }
  localStorage.setItem('cloudWants', JSON.stringify(w));
}
function escJs(s){ return String(s).replace(/\\/g,'\\\\').replace(/'/g,"\\'"); }
function saveHist(kw){
  let h = JSON.parse(localStorage.getItem('cloudSearchHist')||'[]');
  h = [kw].concat(h.filter(x=>x!==kw)).slice(0,10);
  localStorage.setItem('cloudSearchHist', JSON.stringify(h));
}
function renderHist(){
  const el = document.getElementById('ohist');
  if(!el) return;
  const h = JSON.parse(localStorage.getItem('cloudSearchHist')||'[]');
  if(!h.length){ el.replaceChildren(); return; }
  el.innerHTML = '<span style="font-size:12px;color:var(--sub);margin-right:4px;">历史：</span>' + h.map(k=>
    '<span style="display:inline-block;background:var(--btn);border:1px solid var(--line);border-radius:12px;padding:3px 8px;font-size:13px;margin:2px;cursor:pointer;" onclick="histSearch(\''+escJs(k)+'\')">'+esc(k)+'<span style="margin-left:5px;color:#f66;cursor:pointer;" onclick="event.stopPropagation();histDel(\''+escJs(k)+'\')">×</span></span>'
  ).join('');
}
function histSearch(kw){ document.getElementById('okw').value = kw; searchOnline(); }
function histDel(kw){
  let h = JSON.parse(localStorage.getItem('cloudSearchHist')||'[]');
  h = h.filter(x=>x!==kw);
  localStorage.setItem('cloudSearchHist', JSON.stringify(h));
  renderHist();
}
function render(){
const cats = {fav:[], song:[], instrument:[], puju:[], errenzhuan:[], mv:[]};
const colls = {};
shown.forEach(s=>{
if(inFav(s)){ cats.fav.push(s); }  // 收藏分类照常收录，但不再从原分类移走：点序号只是红心点亮/熄灭，节目原地不动
if(s.coll){ (colls[s.coll] || (colls[s.coll]=[])).push(s); }
else { cats[classify(s)].push(s); }
});
  const st = document.getElementById('stat');
  let html = '';
  document.getElementById('list').className = favFilter ? 'fav-grid' : '';
  if(!songs.length){
    html = '<div class="empty">歌单还是空的。<br>把歌曲文件放进 <b>songs/</b> 文件夹，在 songs.json 里登记即可（详见 README）。</div>';
  } else if(!shown.length){
    html = '<div class="empty">没有符合筛选条件的歌曲。</div>';
  } else {
const sec = (items, label, tagText, tagClass, secId)=>{
if(!items.length && secId !== 'fav') return '';   // 「收藏」分类空也保留显示（收藏（0））
// 排序：MV 排最前，普通条目居中（保持原标题自然排序），网址条目排到末尾
items = items.toSorted((a,b)=>{
  // 「收藏」里：还在「新」窗口内的新歌按入库日期倒序排最前（最新的先看到）
  if(secId === 'fav'){
    const na = isHeldNew(a) ? 1 : 0, nb = isHeldNew(b) ? 1 : 0;
    if(na !== nb) return nb - na;
    if(na === 1){
      const ta = Date.parse(String(a.added)) || 0, tb = Date.parse(String(b.added)) || 0;
      if(ta !== tb) return tb - ta;
    }
  }
  const ra = isExtFile(a) ? 2 : (a.type === 'mv' ? 0 : 1);
  const rb = isExtFile(b) ? 2 : (b.type === 'mv' ? 0 : 1);
  return ra - rb;
});
return '<div class="group-title" id="sec-'+(secId||'')+'">'+label+'（'+items.length+'）</div>' + secItems(items, tagText, tagClass, secId === 'fav');
};
    const secItems = (items, tagText, tagClass, isFavSec)=>{
      let s = '';
      items.forEach((it,i)=>{
const isPlaying = cur>=0 && shown[cur]===it;
const fav = inFav(it);
const ext = isExtFile(it);
const tag = tagText ? `<span class="tag ${tagClass}">${tagText}</span>` : '';
const newTag = (isHeldNew(it) && !(favs[it.file]||favs[it.title])) ? '<span class="tag m">新</span>' : '';
s += `<div class="song${isPlaying?' playing':''}${ext?' ext':''}" onclick="playAt(${shown.indexOf(it)},${isFavSec?1:0})" title="${ext?'点击打开网址':'点击播放'}">
<span class="idx${fav?'':' off'}" onclick="event.stopPropagation();toggleFav('${esc(it.file)}','${esc(it.title||'')}')" title="${fav?'取消收藏（点序号）':'未收藏（点序号恢复收藏）'}">${isPlaying?'▶':i+1}</span>
<span class="meta">
<div class="t">${ext?'🔗 ':''}${esc(it.title||it.file.split('/').pop())}</div>
<div class="a">${esc(it.artist||'')}</div>
</span>
${tag}${newTag}
</div>`;
      });
      return s;
    };
    // 收藏优先展示（平时听歌），其次歌曲，再合集与其他分类
    html += sec(cats.fav,'收藏','','','fav');
    html += sec(cats.song,'歌曲','','','song');
    // 合集分类：含「·」的按父名聚合成父子区块（如 二人转→小帽/正戏），其余单层展示
    const secGroups = [];   // 父子区块
    const secPlain = [];    // 单层合集名
    Object.keys(colls).sort((a,b)=>String(a).localeCompare(String(b),'zh-Hans-CN',{numeric:true}))
      .forEach(name=>{
        if(name.indexOf('·')>=0){
          const fa = name.split('·')[0];
          let g = secGroups.find(x=>x.label===fa);
          if(!g){ g = {label:fa, groups:[]}; secGroups.push(g); }
          g.groups.push({tagText:name.split('·')[1], items:colls[name]});
        } else { secPlain.push(name); }
      });
    secGroups.forEach(g=>{
      const total = g.groups.reduce((n,x)=>n+x.items.length,0);
      html += '<div class="group-title" id="sec-coll-'+g.label+'">'+g.label+'（'+total+'）</div>';
      g.groups.forEach(sub=>{
        html += '<div class="sub-title" id="sec-coll-'+g.label+'·'+sub.tagText+'">'+sub.tagText+'（'+sub.items.length+'）</div>' + secItems(sub.items, sub.tagText, 'c', false);
      });
    });
secPlain.forEach(name=>{ html += sec(colls[name], '合集 · '+name, name, 'c', 'coll-'+name); });
html += sec(cats.instrument,'器乐曲','器乐','i','instrument');
html += sec(cats.puju,'蒲剧','蒲剧','p','puju');
html += sec(cats.errenzhuan,'二人转','二人转','e','errenzhuan');
html += sec(cats.mv,'MV','MV','m','mv');
// 工具分类：脚本类条目，右侧「下载」直接存到本机
html += '<div class="group-title" id="sec-tools">工具（'+TOOLS.length+'）</div>';
TOOLS.forEach(t=>{
  html += '<div class="song tool">' +
    '<span class="idx">⤓</span>' +
    '<span class="meta"><div class="t">'+esc(t.name)+'</div><div class="a">'+esc(t.desc||'')+'</div></span>' +
    '<a class="dl" href="'+encodeURI(t.href)+'" download="'+esc(t.save)+'" onclick="event.stopPropagation()">下载</a>' +
    '</div>';
});
  }
  const statEl = document.getElementById('statTop');
  if(statEl){ statEl.innerHTML = '共 '+songs.length+' 首 · 显示 '+shown.length+' 首'; }
  const rulesEl = document.getElementById('statRules');
  if(rulesEl){ rulesEl.innerHTML = '显示顺序=播放顺序（标题自然排序，合集内循环）· 点歌曲左侧序号=<b>收藏/取消收藏</b>（新入库的歌 <b>'+NEW_DAYS+'</b> 天内自动进收藏，到期自动归位）：收藏的歌进「收藏」分类（平时听歌用），其余在「歌曲」分类'; }
  document.getElementById('list').innerHTML = html;
  // 顶部分类直达导航：精简为 5 大内容分类（备选与合集分类靠列表滚动/搜索定位）
  const nav = document.getElementById('navchips');
  if(nav){
    const chips = [];
    const chip = (name, target)=>{ chips.push('<span class="chip" data-t="'+target+'">'+esc(name)+'</span>'); };
    chip('全部','__all__');
    chip('收藏','sec-fav');
    chip('歌曲','sec-song');
    chip('器乐曲','sec-instrument');
    chip('蒲剧','sec-puju');
    if(colls['二人转·小帽']||colls['二人转·正戏']){ chip('二人转（小帽、正戏）','sec-coll-二人转'); }
    else { chip('二人转','sec-errenzhuan'); }
    chip('MV','sec-mv');
    if(colls['杜殿虎歌曲'] && colls['杜殿虎歌曲'].length){ chip('杜殿虎歌曲','sec-coll-杜殿虎歌曲'); }
    if(TOOLS.length){ chip('工具','sec-tools'); }
    // 最末尾一项：本机流畅版（用本机硬盘播放，不受 GitHub 限速；收藏一起带过去）
    try{
      if(!window.matchMedia('(max-width: 820px)').matches){
        chips.push('<span class="chip" data-local="1" style="color:#16a34a;border-color:#16a34a">⚡ 本机流畅版</span>');
      }
    }catch(e){}
    nav.innerHTML = chips.join('');
    nav.onclick = e=>{
      const c = e.target.closest('.chip');
      if(!c) return;
      if(c.dataset.local){ openLocal(); return; }
      window._yinboxView = c.dataset.t;
      applyView();
    };
    applyView();
  }
function applyView(){
  const v = window._yinboxView || '__all__';
  const list = document.getElementById('list');
  if(!list) return;
  let curSec = null;
  Array.prototype.forEach.call(list.children, el=>{
    const isSec = el.id && el.id.indexOf('sec-')===0;
    if(isSec){ curSec = el.id; }
    const show = (v==='__all__' || curSec===v);
    el.style.display = (isSec || curSec) ? (show?'':'none') : '';
  });
  const nav = document.getElementById('navchips');
  if(nav) nav.querySelectorAll('.chip').forEach(ch=>ch.classList.toggle('on', ch.dataset.t===v));
  window.scrollTo({top:0});
}
  // 点页面空白处 = 暂停/继续播放（歌曲行/按钮/导航/输入框除外），只注册一次
  if(!document._toggleHooked){
    document._toggleHooked = true;
    document.addEventListener('click', e=>{
      const t = e.target;
      if(t.closest('.song,.chip,button,input,.player,#navchips,#lyricBox,#mvSide')) return;
      if(cur>=0){
        if(curMedia.paused){ curMedia.play().catch(()=>{}); }
        else { curMedia.pause(); }
      }
    });
  }
}
function esc(x){ return String(x==null?'':x).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;').replace(/'/g,'&#39;'); }

// ===== 锁屏媒体控制（Media Session）=====
function setMediaSession(title, artist){
  if(!('mediaSession' in navigator)) return;
  try{
    navigator.mediaSession.metadata = new MediaMetadata({
      title: title || '音盒',
      artist: artist || '',
      album: '音盒 · 云端版',
    });
    if(!navigator.mediaSession._hooked){
      navigator.mediaSession.setActionHandler('play', ()=>{ if(cur>=0 && !playing) curMedia.play().catch(()=>{}); });
      navigator.mediaSession.setActionHandler('pause', ()=>pauseNow());
      navigator.mediaSession.setActionHandler('previoustrack', ()=>prevSong());
      navigator.mediaSession.setActionHandler('nexttrack', ()=>nextSong());
      navigator.mediaSession._hooked = true;
    }
  }catch(e){}
}
function setPlaybackState(p){
  if('mediaSession' in navigator){ try{ navigator.mediaSession.playbackState = p; }catch(e){} }
}
// ===== 播放 =====
let loadGen = 0;      // 加载代数：切歌时自增，作废所有未完成的分段加载
let segCtrl = null;   // 当前分段下载的中断器
function invalidatePendingLoad(){
  loadGen++;
  if(segCtrl){ try{ segCtrl.abort(); }catch(e){} segCtrl = null; }
}
async function loadSegmented(media, parts){
  // 分段合并播放：mp3/mp4 大文件拆成多段上传，这里顺序拉取后 Blob 拼接
  // 若中途切歌（loadGen 变化），立即放弃，不再抢占正在播放的歌曲
  const gen = loadGen;
  if(segCtrl){ try{ segCtrl.abort(); }catch(e){} }
  const ctrl = new AbortController(); segCtrl = ctrl;
  try{
    const blobs = [];
    for(const p of parts){
      let got = false;
      for(const pre of ['', 'songs/']){
        const cands = mediaCandidates(pre + p);
        for(const cu of cands){
          try{
            const r = await fetch(cu, {cache:'no-store', signal: ctrl.signal});
            if(r.ok){ blobs.push(await r.blob()); got = true; break; }
            mediaMarkBad(cu);
          }catch(e){ if(e && e.name === 'AbortError') throw e; }
        }
        if(got) break;
      }
      if(gen !== loadGen) return;
      if(!got) throw new Error('404 ' + p);
    }
    if(gen !== loadGen) return;
    const isV = /\.mp4$/i.test(parts[0]);
    const url = URL.createObjectURL(new Blob(blobs, {type: isV ? 'video/mp4' : 'audio/mpeg'}));
    media.src = url;
    media.play().catch(()=>{});
  }catch(e){
    if(e && e.name === 'AbortError') return;
    if(gen !== loadGen) return;
    const s = (typeof cur === 'number' && shown[cur]) ? shown[cur] : null;
    document.getElementById('nowTitle').textContent = '播放失败：' + ((s && s.title) || '');
  } finally {
    if(segCtrl === ctrl) segCtrl = null;
  }
}
// ===== 媒体线路 =====
// 背景：GitHub Pages 给音频的带宽实测只有 3~5KB/s（一首 3MB 的歌要 10 分钟），
// 手机网络更差，表现为点了不动/一直转圈。同一份文件走 gh-proxy 镜像实测 28~34KB/s，
// 足够边下边播。所以媒体地址统一改走镜像，镜像不通再退回官方站。
const MEDIA_PROXY = 'https://gh-proxy.com/https://raw.githubusercontent.com/';
function toProxyUrl(u){
  const m = /^https:\/\/whxclp\.github\.io\/([^\/]+)\/(.+)$/i.exec(u);
  if(!m) return null;
  return MEDIA_PROXY + 'whxclp/' + m[1] + '/main/' + m[2];
}
function absMediaUrl(f){
  if(/^https?:\/\//i.test(f)) return f;
  return 'https://whxclp.github.io/' + SONGS_REPO + '/' + encodeURI(f);
}
// 候选地址：镜像优先（同一文件），官方站兜底；相对路径保留相对写法（兼容站点根与 songs/ 子目录）
function mediaCandidates(f){
  const bases = /^https?:\/\//i.test(f) ? [f] : [f, 'songs/' + f];
  const prox = [], raw = [];
  const noProxy = localStorage.getItem('mediaNoProxy') || '';
  bases.forEach(function(b){
    const p = toProxyUrl(absMediaUrl(b));
    if(p && noProxy.indexOf(p) < 0) prox.push(p);
    raw.push(/^https?:\/\//i.test(b) ? b : encodeURI(b));
  });
  return prox.concat(raw);
}
function mediaMarkBad(u){
  try{
    const noProxy = (localStorage.getItem('mediaNoProxy') || '').split('|').filter(Boolean).slice(-40);
    if(noProxy.indexOf(u) < 0){ noProxy.push(u); localStorage.setItem('mediaNoProxy', noProxy.join('|')); }
  }catch(e){}
}
function loadMedia(media, f){
  // 轻量库：歌曲文件引用线上地址，先镜像后官方，逐个降级
  const chain = mediaCandidates(f);
  let i = 0;
  const apply = ()=>{ media.src = chain[i]; };
  media.onerror = ()=>{
    if(i + 1 < chain.length){
      mediaMarkBad(chain[i]);
      i++;
      apply();
      media.play().catch(()=>{});
    } else {
      // 所有线路都失败：真正失败才提示
      const s = (typeof cur === 'number' && shown[cur]) ? shown[cur] : null;
      document.getElementById('nowTitle').textContent = '播放失败：' + ((s && s.title) || f);
    }
  };
  apply();
}
// ===== HLS 流式播放（自适应码率 360p/480p；线路并发测速择优，失败自动换线路）=====
let hlsInst = null;
let hlsWanted = 0;
let hlsWarm = 0;
let hlsHostPref = '';
try{ hlsHostPref = sessionStorage.getItem('hlsHostPref') || ''; }catch(e){}
function hlsHosts(){
  var repo = SONGS_REPO;
  return [
    'https://gh-proxy.com/https://raw.githubusercontent.com/whxclp/' + repo + '/main/',
    'https://gcore.jsdelivr.net/gh/whxclp/' + repo + '@main/',
    'https://whxclp.github.io/' + repo + '/'
  ];
}
function hlsCands(rel){
  rel = String(rel || '');
  if(/^https?:\/\//i.test(rel)) return [rel];
  if(location.hostname.indexOf('github.io') < 0) return [rel];
  var p = rel.split('/').map(encodeURIComponent).join('/');
  var hosts = hlsHosts();
  if(hlsHostPref){
    hosts = hosts.filter(function(h){ return h !== hlsHostPref; }).sort(function(){ return 0; });
    hosts.unshift(hlsHostPref);
  }
  return hosts.map(function(h){ return h + p; });
}
function destroyHls(){
  hlsWanted++;
  if(hlsInst){ try{ hlsInst.destroy(); }catch(e){} hlsInst = null; }
}
function hlsFallback(media, s){
  const src = (s && s.file) || '';
  if(src) loadMedia(media, src);
}
function hlsInject(t){
  const sc = document.createElement('script');
  sc.textContent = t;
  document.body.appendChild(sc);
}
function hlsFetchText(u, ms){
  return new Promise(function(resolve, reject){
    const ctl = (typeof AbortController !== 'undefined') ? new AbortController() : null;
    const tm = setTimeout(function(){ try{ if(ctl) ctl.abort(); }catch(e){} reject(new Error('timeout')); }, ms);
    const opt = { cache: 'force-cache' };
    if(ctl) opt.signal = ctl.signal;
    fetch(u, opt).then(function(r){
      if(!r.ok) throw new Error('HTTP ' + r.status);
      return r.text();
    }).then(function(t){ clearTimeout(tm); resolve(t); }).catch(function(e){ clearTimeout(tm); reject(e); });
  });
}
function hlsGunzip(u, ms){
  return new Promise(function(resolve, reject){
    const ctl = (typeof AbortController !== 'undefined') ? new AbortController() : null;
    const tm = setTimeout(function(){ try{ if(ctl) ctl.abort(); }catch(e){} reject(new Error('timeout')); }, ms);
    const opt = { cache: 'force-cache' };
    if(ctl) opt.signal = ctl.signal;
    fetch(u, opt).then(function(r){
      if(!r.ok) throw new Error('HTTP ' + r.status);
      return r.blob();
    }).then(function(b){
      const ds = new DecompressionStream('gzip');
      return new Response(b.stream().pipeThrough(ds)).text();
    }).then(function(t){ clearTimeout(tm); resolve(t); }).catch(function(e){ clearTimeout(tm); reject(e); });
  });
}
function ensureHlsLib(cb){
  if(window.Hls) return cb(true);
  const KEY = 'hlsJsCache_v1';
  let cached = null;
  try{ cached = localStorage.getItem(KEY); }catch(e){}
  if(cached && cached.length > 50000){ hlsInject(cached); if(window.Hls) return cb(true); }
  if(location.hostname.indexOf('github.io') < 0){
    hlsFetchText('hls.js', 15000).then(function(t){
      if(t && t.length > 50000){ try{ localStorage.setItem(KEY, t); }catch(e){} hlsInject(t); }
      cb(!!window.Hls);
    }).catch(function(){ cb(false); });
    return;
  }
  var hosts = hlsHosts();
  var gz = (typeof DecompressionStream !== 'undefined');
  var jobs = [];
  hosts.forEach(function(h){
    if(gz) jobs.push(hlsGunzip(h + 'hls.js.gz', 15000));
    jobs.push(hlsFetchText(h + 'hls.js', 20000));
  });
  var settled = 0;
  var finished = false;
  jobs.forEach(function(jb){
    jb.then(function(t){
      if(finished) return;
      if(!t || t.length < 50000) return;
      finished = true;
      try{ localStorage.setItem(KEY, t); }catch(e){}
      hlsInject(t);
      cb(!!window.Hls);
    }).catch(function(){});
  });
  setTimeout(function(){ if(!finished && !window.Hls) cb(false); }, 22000);
}
function warmHlsLib(){
  if(hlsWarm || window.Hls) return;
  try{ if((localStorage.getItem('hlsJsCache_v1') || '').length > 50000) return; }catch(e){}
  hlsWarm = 1;
  ensureHlsLib(function(){});
}
window.addEventListener('load', function(){
  setTimeout(function(){
    try{ if(songs && songs.some(function(x){ return !!(x && x.hls); })) warmHlsLib(); }catch(e){}
  }, 1200);
});
function playHls(media, rel, s){
  destroyHls();
  const my = hlsWanted;
  const cands = hlsCands(rel);
  ensureHlsLib(function(ok){
    if(my !== hlsWanted) return;
    if(!(ok && window.Hls && window.Hls.isSupported())){
      if(media.canPlayType('application/vnd.apple.mpegurl')){ media.src = cands[0]; media.play().catch(function(){}); return; }
      hlsFallback(media, s);
      media.play().catch(function(){});
      return;
    }
    // 并发测速：谁的 master 先回来就用谁
    var order = [];
    var picked = false;
    function startWith(urls){
      if(my !== hlsWanted || picked) return;
      picked = true;
      let ci = 0;
      function weary(){
        if(my !== hlsWanted) return;
        if(ci >= urls.length){ hlsFallback(media, s); media.play().catch(function(){}); return; }
        const url = urls[ci++];
        const h = new window.Hls({
          maxBufferLength: 12, maxMaxBufferLength: 30, capLevelToPlayerSize: true, startLevel: 0,
          manifestLoadingMaxRetry: 1, manifestLoadingTimeOut: 10000,
          levelLoadingTimeOut: 12000, fragLoadingTimeOut: 16000, fragLoadingMaxRetry: 2
        });
        hlsInst = h;
        let started = false;
        h.on(window.Hls.Events.MANIFEST_PARSED, function(){ started = true; media.play().catch(function(){}); });
        h.on(window.Hls.Events.ERROR, function(ev, data){
          if(!data || !data.fatal) return;
          try{ h.destroy(); }catch(e){}
          if(hlsInst === h) hlsInst = null;
          if(!started || data.type === 'networkError'){ weary(); return; }
          hlsFallback(media, s);
          media.play().catch(function(){});
        });
        h.loadSource(url);
        h.attachMedia(media);
      }
      weary();
    }
    var probes = cands.map(function(u, i){
      var t0 = Date.now();
      return hlsFetchText(u, 4500).then(function(){ return { u: u, i: i, ms: Date.now() - t0 }; }).catch(function(){ return null; });
    });
    Promise.all(probes).then(function(list){
      if(my !== hlsWanted) return;
      var good = list.filter(Boolean).sort(function(a, b){ return a.ms - b.ms; });
      if(!good.length) good = cands.map(function(u){ return { u: u }; });
      var best = good[0].u;
      try{ hlsHostPref = best.slice(0, best.length - rel.split('/').map(encodeURIComponent).join('/').length); sessionStorage.setItem('hlsHostPref', hlsHostPref); }catch(e){}
      var ordered = [best].concat(cands.filter(function(x){ return x !== best; }));
      startWith(ordered);
    });
  });
}
function stopMedia(){
  invalidatePendingLoad();
  destroyHls();
  audio.pause();
  audio.removeAttribute('src');
  audio.load();
  mvPlayer.pause();
  mvPlayer.removeAttribute('src');
  mvPlayer.load();
  mvWrap.style.display = 'none';
}
// ===== MV 全屏模式：画面铺满，节目单收进右侧竖条 =====
const mvSide = document.getElementById('mvSide');
const mvSideBody = document.getElementById('mvSideBody');
const playerBarEl = document.querySelector('.player');
const lyricBoxEl = document.getElementById('lyricBox');
let listHome = null;   // 歌单原本在页面里的位置（退出全屏模式时还原）
let lyricHome = null;  // 歌词条原本位置（全屏时移进底部播放条，退出还原）
function syncMvLayout(){
  if(!document.body.classList.contains('mv-mode')) return;
  document.body.style.setProperty('--playerH', (playerBarEl.offsetHeight || 130) + 'px');
}
function enterMvMode(){
  const list = document.getElementById('list');
  if(!listHome) listHome = {p: list.parentNode, n: list.nextSibling};
  if(list.parentNode !== mvSideBody) mvSideBody.appendChild(list);
  if(!lyricHome) lyricHome = {p: lyricBoxEl.parentNode, n: lyricBoxEl.nextSibling};
  if(lyricBoxEl.parentNode !== playerBarEl) playerBarEl.insertBefore(lyricBoxEl, playerBarEl.firstChild);
  // 收起可能开着的浮层，避免盖住全屏视频
  document.getElementById('onlineSearch').style.display = 'none';
  document.getElementById('diagBadge').style.display = 'none';
  if(!document.body.classList.contains('mv-mode')){
    document.body.classList.add('mv-mode');
    requestAnimationFrame(syncMvLayout);
  }
}
function exitMvMode(){
  if(!document.body.classList.contains('mv-mode')) return;
  document.body.classList.remove('mv-mode');
  mvSide.classList.remove('open');
  const list = document.getElementById('list');
  if(listHome && list.parentNode !== listHome.p) listHome.p.insertBefore(list, listHome.n);
  if(lyricHome && lyricBoxEl.parentNode !== lyricHome.p) lyricHome.p.insertBefore(lyricBoxEl, lyricHome.n);
}
function toggleMvSide(){ mvSide.classList.toggle('open'); }
document.getElementById('mvStrip').addEventListener('click', toggleMvSide);
document.getElementById('mvSideClose').addEventListener('click', toggleMvSide);
document.getElementById('mvExit').addEventListener('click', exitMvMode);
document.getElementById('mvFs').addEventListener('click', ()=>{
  if(document.fullscreenElement){ document.exitFullscreen(); }
  else if(mvPlayer.requestFullscreen){ mvPlayer.requestFullscreen(); }
  else if(mvPlayer.webkitEnterFullscreen){ mvPlayer.webkitEnterFullscreen(); }
});
// 竖条抽屉里点歌后自动收起
mvSideBody.addEventListener('click', e=>{
  if(e.target.closest('.song')) mvSide.classList.remove('open');
});
// 抽屉展开时点外部区域：只收起抽屉，不触发暂停/播放
document.addEventListener('click', e=>{
  if(!document.body.classList.contains('mv-mode') || !mvSide.classList.contains('open')) return;
  if(e.target.closest('#mvSide')) return;
  mvSide.classList.remove('open');
  e.stopPropagation();
}, true);
window.addEventListener('resize', syncMvLayout);
function playAt(i, favSec){
  if(i<0 || i>=shown.length) return;
  // 从「收藏」区起播：之后的上一首/下一首/播完自动切歌都留在收藏列表内；
  // 从其它分类起播：回到原有的全局顺序（各分类内顺序播放的既有行为不变）
  if(favSec === 1){ playQueue = buildFavQueue(); }
  else if(favSec === 0){ playQueue = null; }
  cur = i;
  const s = shown[i];
  const isVid = (s.type === 'mv') || /\.(webm|ogv)(\?|#|$)/i.test(s.file||'');
  if(!/\.(mp3|mp4|m4a|aac|wav|flac|ogg|webm|ogv)(\?|#|$)/i.test(s.file||'')){
    // 外链条目（如B站合集）：新标签页打开，不进播放器
    window.open(s.file, '_blank');
    document.getElementById('nowTitle').textContent = '外链：' + (s.title || s.file);
    render();
    return;
  }
  stopMedia();
  if(s.parts && s.parts.length){
    // 分段大文件：Blob 拼接播放
    curMedia = isVid ? mvPlayer : audio;
    if(isVid){ mvWrap.style.display = 'block'; enterMvMode(); }
    else { exitMvMode(); }
    loadSegmented(curMedia, s.parts);
  } else if(isVid){
    curMedia = mvPlayer;
    if(s.hls){
      mvWrap.style.display = 'block';
      enterMvMode();
      playHls(mvPlayer, s.hls, s);
    } else {
      loadMedia(mvPlayer, s.file);
      mvWrap.style.display = 'block';
      enterMvMode();
    }
  } else {
    curMedia = audio;
    exitMvMode();
    loadMedia(audio, s.file);
  }
  const lrc = parseLrc(s.lrc||'');
  curMedia.onloadedmetadata = ()=>{ durEl.textContent = fmt(curMedia.duration); };
  curMedia.play().catch(e=>{
    if(e.name==='AbortError') return;
    // 媒体可能仍在加载，onerror 会在两路径都失败时兜底提示
    setTimeout(()=>{
      if(curMedia.error || curMedia.networkState === 3){
        const s = shown[cur];
        document.getElementById('nowTitle').textContent = '播放失败：' + ((s && s.title) || '');
      }
    }, 1200);
  });
  document.getElementById('nowTitle').textContent = s.title || s.file.split('/').pop();
  document.getElementById('nowArtist').textContent = s.artist || '';
  setMediaSession(s.title || s.file.split('/').pop(), s.artist || '');
  showLyric(lrc, 0);
  renderTracks(s, lrc);
  curMedia.ontimeupdate = ()=>{ updateProg(lrc); markCurTrack(); };
  let endRetried = false;
  curMedia.onended = ()=>{
    // 诊断：ended触发时的真实内部状态（时长/进度/速率），异常时可截图定位
    try{
      const srcName = decodeURIComponent((curMedia.currentSrc||'').split('/').pop()||'').split('?')[0].slice(0,26);
      mediaDiag('播完信号 t=' + (curMedia.currentTime||0).toFixed(2) + 's / ' + (curMedia.duration||0).toFixed(2) + 's 速率×' + curMedia.playbackRate + ' 源=' + srcName);
    }catch(e){}
    // 保险：时长>10s 却在进度<1s 时触发 ended，多半是资源缓存污染/加载异常，
    // 加缓存戳重试一次，避免"秒播完就切下一首"
    const sNow = shown[cur];
    if(!endRetried && curMedia.duration > 10 && (curMedia.currentTime||0) < 1
       && sNow && sNow.file && !(sNow.parts && sNow.parts.length)){
      endRetried = true;
      const sep = sNow.file.indexOf('?')>=0 ? '&' : '?';
      loadMedia(curMedia, sNow.file + sep + 'r=' + Date.now());
      curMedia.play().catch(()=>{});
      return;
    }
    nextSong(true);
  };
  syncControls();
  render();
}
let playing = false;
function mediaDiag(msg){
  const el = document.getElementById('diagBadge');
  if(!el) return;
  el.textContent = '🔍 ' + msg;
  el.style.display = 'block';
  clearTimeout(el._t);
  el._t = setTimeout(()=>{ el.style.display='none'; }, 20000);
}
[audio, mvPlayer].forEach(m=>{
  m.addEventListener('error', ()=>{
    if(!m.currentSrc) return;   // 空源触发的error不算
    const me = m.error;
    mediaDiag('加载出错 code=' + (me?me.code:'?') + ' ' + (me?me.message:'') + ' @' + decodeURIComponent((m.currentSrc||'').split('/').pop()||'').slice(0,40));
  });
});
function clearFailMsg(){
  const nt = document.getElementById('nowTitle');
  if(nt.textContent.indexOf('播放失败') === 0){
    const s = shown[cur];
    if(s){ nt.textContent = s.title || s.file.split('/').pop(); }
  }
}
function markPlaying(v){ playing = v; setPlaybackState(v?'playing':'paused'); syncControls(); }
audio.addEventListener('playing', clearFailMsg);
mvPlayer.addEventListener('playing', clearFailMsg);
audio.addEventListener('play', ()=>{ markPlaying(true); });
audio.addEventListener('pause', ()=>{ markPlaying(false); });
audio.addEventListener('ended', ()=>{ markPlaying(false); });
mvPlayer.addEventListener('play', ()=>{ markPlaying(true); });
mvPlayer.addEventListener('pause', ()=>{ markPlaying(false); });
mvPlayer.addEventListener('ended', ()=>{ markPlaying(false); });
function pauseNow(){ if(playing) curMedia.pause(); }
function togglePlay(){
  if(cur<0){ if(shown.length) playAt(0); return; }
  if(!playing){
    curMedia.play().catch(e=>{ if(e.name!=='AbortError') document.getElementById('nowTitle').textContent='播放失败: '+e.name; });
  }
}
function syncControls(){
  const pb = document.getElementById('playBtn');
  const pab = document.getElementById('pauseBtn');
  if(pb) pb.disabled = playing;
  if(pab) pab.disabled = !playing;
}
function stopSong(){
  cur = -1;
  playQueue = null;
  stopMedia();
  exitMvMode();
  document.getElementById('nowTitle').textContent = '-- 未播放 --';
  document.getElementById('nowArtist').textContent = '';
  setMediaSession('', '');
  setPlaybackState('none');
  document.getElementById('lyricBox').style.display = 'none';
  curEl.textContent = '0:00';
  durEl.textContent = '0:00';
  fillEl.style.width = '0%';
  knobEl.style.left = '0%';
  syncControls();
  render();
}
function collNextIdx(curIdx, dir){
  const s = shown[curIdx];
  if(!s || !s.coll) return -1;
  const same = [];
  shown.forEach((x,i)=>{ if(x.coll===s.coll) same.push(i); });
  if(same.length < 2) return -1;
  const pos = same.indexOf(curIdx);
  return same[(pos + dir + same.length) % same.length];
}
function isExternal(s){ return !!s && !/\.(mp3|mp4|m4a|aac|wav|flac|ogg|webm|ogv)(\?|#|$)/i.test(s.file||''); }
// 收藏队列：与「收藏」区展示顺序一致（MV → 普通 → 外链，同级保持 shown 顺序），元素是 shown 下标
function buildFavQueue(){
  const rank = s => isExtFile(s) ? 2 : (s.type === 'mv' ? 0 : 1);
  return shown.filter(inFav).sort((a,b)=>rank(a)-rank(b)).map(s=>shown.indexOf(s)).filter(i=>i>=0);
}
function activeQueue(){
  return (playQueue && playQueue.length > 1 && playQueue.indexOf(cur) >= 0) ? playQueue : null;
}
function nextSong(auto){
  if(!shown.length) return;
  const q = activeQueue();
  let next, from = cur, guard = 0;
  for(;;){
    if(mode===3){ next = q ? q[Math.floor(Math.random()*q.length)] : Math.floor(Math.random()*shown.length); }
    else if(mode===2){ next = from; }
    else if(q){
      // 收藏队列内顺序前进（不在合集内串场），到头按模式处理
      const qp = q.indexOf(from);
      const np = (qp < 0 ? 0 : qp) + 1;
      if(np >= q.length){ next = (mode===1 || !auto) ? q[0] : -1; }
      else { next = q[np]; }
    }
    else {
      next = collNextIdx(from, 1);
      if(next < 0){
        next = from + 1;
        if(next >= shown.length){ next = mode===1 ? 0 : (auto ? -1 : 0); }
      }
    }
    if(next < 0) break;
    // 外链条目（无媒体后缀）不进播放器，自动切换时跳过，避免弹窗打开网址
    if(mode===2){ if(isExternal(shown[next])){ next = -1; } break; }
    if(!isExternal(shown[next])) break;
    if(++guard > (q ? q.length : shown.length)){ next = -1; break; }
    from = next;
  }
  if(next<0){ curMedia.pause(); curMedia.currentTime = 0; return; }
  playAt(next);
}
function prevSong(){
  if(cur<0 || !shown.length) return;
  if(curMedia.currentTime > 3){ curMedia.currentTime = 0; return; }
  const q = activeQueue();
  let p;
  if(q){
    p = q[(q.indexOf(cur)-1+q.length) % q.length];
  } else {
    p = collNextIdx(cur, -1);
    if(p < 0){ p = (cur-1+shown.length) % shown.length; }
  }
  let guard = 0;
  const lim = q ? q.length : shown.length;
  while(isExternal(shown[p])){
    if(++guard > lim){ p = cur; break; }
    p = q ? q[(q.indexOf(p)-1+q.length) % q.length] : (p-1+shown.length) % shown.length;
  }
  playAt(p);
}
function seekBy(delta){
  if(!curMedia.duration || Number.isNaN(curMedia.duration)) return;
  const t = Math.min(curMedia.duration, Math.max(0, (curMedia.currentTime||0) + delta));
  curMedia.currentTime = t;
  updateProg(parseLrc(shown[cur] ? shown[cur].lrc : '') || null);
}
function cycleMode(){ mode = (mode+1)%4; document.getElementById('modeBtn').textContent = MODES[mode]; }

// ===== 进度 =====
const curEl = document.getElementById('cur'), durEl = document.getElementById('dur');
const fillEl = document.getElementById('progFill'), knobEl = document.getElementById('progKnob');
function updateProg(lrc){
  const t = curMedia.currentTime || 0, d = curMedia.duration || 0;
  curEl.textContent = fmt(t);
  if(d){ const p = t/d*100; fillEl.style.width = p+'%'; knobEl.style.left = p+'%'; }
  showLyric(lrc, t);
  syncMvLayout();
}
function fmt(sec){
  sec = Math.max(0, Math.floor(sec||0));
  const m = Math.floor(sec/60), s = sec%60;
  return m+':'+String(s).padStart(2,'0');
}
(function(){
  const bar = document.getElementById('progBar');
  function calcP(clientX){
    const r = bar.getBoundingClientRect();
    return Math.min(1, Math.max(0, (clientX-r.left)/r.width));
  }
  function preview(p){
    if(!curMedia.duration) return;
    curEl.textContent = fmt(p * curMedia.duration);
    fillEl.style.width = (p*100)+'%'; knobEl.style.left = (p*100)+'%';
  }
  function applySeek(p){
    if(!curMedia.duration) return;
    curMedia.currentTime = p * curMedia.duration;
  }
  bar.addEventListener('click', e=> applySeek(calcP(e.clientX)));
  let dragging = false, dragP = 0;
  bar.addEventListener('mousedown', e=>{ dragging = true; dragP = calcP(e.clientX); preview(dragP); e.preventDefault(); });
  window.addEventListener('mousemove', e=>{ if(dragging){ dragP = calcP(e.clientX); preview(dragP); } });
  window.addEventListener('mouseup', ()=>{ if(dragging){ dragging = false; applySeek(dragP); } });
  bar.addEventListener('touchstart', e=>{ dragging = true; dragP = calcP(e.touches[0].clientX); preview(dragP); }, {passive:false});
  bar.addEventListener('touchmove', e=>{ if(dragging){ dragP = calcP(e.touches[0].clientX); preview(dragP); e.preventDefault(); } }, {passive:false});
  bar.addEventListener('touchend', ()=>{ if(dragging){ dragging = false; applySeek(dragP); } });
})();

// ===== 音量 =====
let muted = false;
let volume = 0.8;   // 当前音量 0~1
const volSlider = document.getElementById('volSlider');
function syncVolIcon(){
  document.getElementById('volOn').style.display = muted ? 'none' : '';
  document.getElementById('volOff').style.display = muted ? '' : 'none';
}
function applyVol(){
  const v = muted ? 0 : volume;
  audio.volume = v; audio.muted = muted;
  mvPlayer.volume = v; mvPlayer.muted = muted;
  volSlider.value = Math.round(volume * 100);
  syncVolIcon();
}
function toggleVol(){
  muted = !muted;
  applyVol();
}
window.toggleVol = toggleVol;
volSlider.addEventListener('input', ()=>{
  volume = (volSlider.value || 0) / 100;
  if(volume > 0 && muted){ muted = false; }
  applyVol();
});
const volBtnEl = document.getElementById('volBtn');
if(volBtnEl){
  volBtnEl.addEventListener('click', function(e){
    e.preventDefault(); e.stopPropagation();
    toggleVol();
  }, true);
}
applyVol();

// ===== 收藏（本设备）=====
function toggleFav(file, title, btn){
  const curFav = inFav({file: file, title: title});
  if(curFav){
    if(favs[file]) delete favs[file];
    if(favs[title]) delete favs[title];
    favsBanned[file] = 1;
  } else {
    favs[file] = 1;
    delete favsBanned[file];
  }
  localStorage.setItem('cloudFavs', JSON.stringify(favs));
  localStorage.setItem('cloudFavsBanned', JSON.stringify(favsBanned));
  if(btn){ btn.classList.toggle('on', inFav({file: file, title: title})); btn.textContent = inFav({file: file, title: title}) ? '♥' : '♡'; }
  applyFilter();
}
function toggleFavFilter(){
  favFilter = !favFilter;
  document.getElementById('favFilter').classList.toggle('on', favFilter);
  applyFilter();
}
function favAll(){
  songs.forEach(s=>{ favs[s.file] = 1; });
  localStorage.setItem('cloudFavs', JSON.stringify(favs));
  localStorage.setItem('cloudFavsBanned', JSON.stringify({}));
  alert('已全部收藏，共 '+songs.length+' 首，全部歌曲已恢复。');
  applyFilter();
}
function favClearAll(){
  const n = Object.keys(favs).length;
  if(!n){ alert('本设备还没有收藏的歌曲，无需取消。'); return; }
  if(!confirm('确定取消全部收藏吗？全部歌曲将回到「歌曲」分类（点“一键全部收藏”可全部恢复）')) return;
  const banned = {};
  songs.forEach(s=>{ banned[s.file] = 1; });
  favs = {};
  localStorage.setItem('cloudFavs', JSON.stringify(favs));
  localStorage.setItem('cloudFavsBanned', JSON.stringify(banned));
  applyFilter();
  alert('已取消全部收藏，全部歌曲已回到「歌曲」分类。点“一键全部收藏”可全部恢复。');
}
function favExport(){
  const n = Object.keys(favs).length;
  if(!n){ alert('本设备还没有收藏的歌曲。点上方「一键全部收藏」收藏后这里才有内容。'); return; }
  const code = 'YINFAV1:' + JSON.stringify(favs);
  if(navigator.clipboard && navigator.clipboard.writeText){
    navigator.clipboard.writeText(code).then(()=>{
      alert('已复制收藏码（'+n+' 首）。在另一台设备点“导入收藏”粘贴即可同步。');
    }).catch(()=>{ prompt('复制下面这段收藏码（'+n+' 首），到另一台设备点“导入收藏”粘贴：', code); });
  } else {
    prompt('复制下面这段收藏码（'+n+' 首），到另一台设备点“导入收藏”粘贴：', code);
  }
}
function favImport(){
  const raw = prompt('粘贴另一台设备导出的收藏码（YINFAV1: 开头）：');
  if(!raw) return;
  if(raw.indexOf('YINFAV1:') !== 0){ alert('格式不对：需要 YINFAV1: 开头的收藏码'); return; }
  try{
    const j = JSON.parse(raw.slice(8));
    if(typeof j !== 'object' || j === null) throw new Error('内容不对');
    favs = j;
    localStorage.setItem('cloudFavs', JSON.stringify(favs));
    applyFilter();
    alert('导入完成，共 '+Object.keys(favs).length+' 首收藏。');
  }catch(e){ alert('解析失败：'+e.message); }
}

// ===== 歌词 =====
function parseLrc(text){
  text = String(text||'');
  if(!text.trim()) return null;
  const re = /\[(\d+):(\d+(?:\.\d+)?)\]/g;
  if(!re.test(text)){
    return {plain: text.split(/\n/).map(s=>s.trim()).filter(Boolean)};
  }
  re.lastIndex = 0;
  const out = [];
  let m, last = 0, lines = text.split(/\n/);
  for(const ln of lines){
    let t = null;
    while((m = re.exec(ln)) !== null){ t = (+m[1])*60 + (+m[2]); }
    const content = ln.replace(re,'').trim();
    if(content){ out.push({t: t!=null?t:last, text:content}); if(t!=null) last = t; }
  }
  out.sort((a,b)=>a.t-b.t);
  return out.length ? out : null;
}
let lrcDom = null;
function showLyric(lrc, t){
  const box = document.getElementById('lyricBox');
  if(!lrc){ box.style.display='none'; return; }
  box.classList.toggle('mv', curMedia === mvPlayer);
  box.style.textAlign = 'center';
  if(lrc.plain){
    // 无时间轴歌词：多行展示，可滚动
    box.classList.remove('single'); box.classList.add('plain');
    if(!lrcDom || lrcDom.lrc !== lrc || !lrcDom.plain){
      box.innerHTML = lrc.plain.map(s=>'<div class="lrcline">'+s+'</div>').join('');
      lrcDom = {lrc, plain:true, els:Array.from(box.querySelectorAll('.lrcline')), lastIdx:-2};
      box.scrollTop = 0;
    }
    box.style.display='block';
    return;
  }
  // 时间轴歌词：单行显示当前句，超长横向滚动
  box.classList.add('single'); box.classList.remove('plain');
  let idx = -1;
  for(let i=lrc.length-1;i>=0;i--){ if(lrc[i].t <= t+0.2){ idx = i; break; } }
  if(idx<0){
    // 前奏/未到第一句：显示第一句预览（置灰），不空白
    box.style.display='block';
    if(!lrcDom || lrcDom.lrc !== lrc || lrcDom.plain){
      box.innerHTML = '<div class="lrcwrap"><span class="lrcline pre"></span></div>';
      lrcDom = {lrc, plain:false, lastIdx:-2};
    }
    if(lrcDom.lastIdx !== -1){
      lrcDom.lastIdx = -1;
      const el = box.querySelector('.lrcline');
      el.textContent = lrc[0].text;
    }
    return;
  }
  box.style.display='block';
  if(!lrcDom || lrcDom.lrc !== lrc || lrcDom.plain){
    box.innerHTML = '<div class="lrcwrap"><span class="lrcline"></span></div>';
    lrcDom = {lrc, plain:false, lastIdx:-2};
  }
  if(lrcDom.lastIdx !== idx){
    lrcDom.lastIdx = idx;
    const el = box.querySelector('.lrcline');
    el.textContent = lrc[idx].text;
    const wrap = box.querySelector('.lrcwrap');
    requestAnimationFrame(()=>{
      const over = el.scrollWidth > wrap.clientWidth;
      el.classList.toggle('long', over);
    });
  }
}
// 曲目清单（白兰完整版等含 tracks 字段的条目）：点击跳转到对应时间点
function renderTracks(s, lrc){
  const box = document.getElementById('trackBox');
  if(!s || !s.tracks || !s.tracks.length || curMedia === mvPlayer){ box.style.display='none'; return; }
  window._curTracks = s.tracks;
  box.innerHTML = '<div class="ttl">曲目清单 · 点击任意一首跳转选听</div>' + s.tracks.map(t=>
    '<div class="tk" data-t="'+t.t+'" data-i="'+t.n+'"><span class="no">'+t.n+'</span><span class="tm">'+fmt(t.t)+'</span><span class="nm">'+esc(t.name)+'</span></div>'
  ).join('');
  box.style.display='block';
  box.onclick = e=>{
    const row = e.target.closest('.tk');
    if(!row) return;
    const t = parseFloat(row.dataset.t);
    if(Number.isNaN(t)) return;
    curMedia.currentTime = t;
    if(lrc) showLyric(lrc, t);
    box.querySelectorAll('.tk').forEach(r=>r.classList.toggle('cur', r===row));
    const wrap = box.querySelector('.ttl'); if(wrap) wrap.textContent='曲目清单 · 正在播 第'+row.dataset.i+'首';
  };
}
function markCurTrack(){
  const box = document.getElementById('trackBox');
  if(!box || box.style.display==='none' || !window._curTracks) return;
  const t = curMedia.currentTime || 0;
  let idx = 0;
  for(let i=0;i<window._curTracks.length;i++){ if(window._curTracks[i].t <= t) idx = i; }
  const rows = box.querySelectorAll('.tk');
  rows.forEach((r,i)=>r.classList.toggle('cur', i===idx));
  const cur = rows[idx]; if(cur && cur.scrollIntoView) cur.scrollIntoView({block:'nearest'});
}
// 无歌词时显示当前歌名
audio.addEventListener('play', ()=>{
  const s = shown[cur];
  if(s && !parseLrc(s.lrc||'')){
    const box = document.getElementById('lyricBox');
    box.textContent = s.title||''; box.style.display='block';
  }
});
audio.addEventListener('pause', ()=>{
  if(!audio.currentTime){ document.getElementById('lyricBox').style.display='none'; }
});

// ===== 启动 =====
document.getElementById('kw').addEventListener('input', applyFilter);
document.getElementById('modeBtn').textContent = MODES[mode];
syncControls();
loadSongs();

// ===== h5player 扩展菜单左移 =====
// 该扩展的"菜单"下拉锚在顶栏最右侧按钮上且默认向右展开，会超出屏幕右边被裁切（设置项看不见）。
// 扩展把顶栏注入普通页面 DOM，这里用站点脚本持续把它的下拉改为 bottom-end（向左展开）。
(function(){
  function fixH5pMenus(){
    try{
      document.querySelectorAll('.h5player-popup-wrap sl-dropdown').forEach(function(d){
        if(d.getAttribute('placement') !== 'bottom-end'){
          d.setAttribute('placement', 'bottom-end');
        }
      });
    }catch(e){}
  }
  var pending = false;
  new MutationObserver(function(){
    if(pending) return;
    pending = true;
    requestAnimationFrame(function(){ pending = false; fixH5pMenus(); });
  }).observe(document.documentElement, {childList:true, subtree:true});
  document.addEventListener('DOMContentLoaded', fixH5pMenus);
  fixH5pMenus();
})();
// ===== 人气榜（测试版新增：复用音盒搜索/播放/归队引擎） =====
const RANK_CHARTS = [{"name":"流行指数榜","listenNum":7953220,"songs":[{"n":"季候风","a":"王菲","al":"执迷不悔","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002Oen8n3cKClG_5.jpg"},{"n":"我好像在哪见过你","a":"薛之谦","al":"初学者","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000dcZ9I1nzO62_1.jpg"},{"n":"难生恨","a":"DAWN","al":"难生恨","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001HbTL21T4QDT_3.jpg"},{"n":"迟来的情话","a":"张家旺","al":"迟来的情话","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000007qwpc1XDkXo_3.jpg"},{"n":"隔岸","a":"可楼","al":"隔岸 (女版)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000042uV2d3a2IjF_1.jpg"},{"n":"爱是难解的签","a":"一只白羊","al":"爱是难解的签","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002ZeUy20FicrV_1.jpg"},{"n":"你冷一分我就退一分","a":"苏清墨","al":"你冷一分我就退一分","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003U3pbQ2CuRWf_1.jpg"},{"n":"Bad Boy Club","a":"刘宇","al":"Bad Boy Club","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001gOdd60TDRhu_1.jpg"},{"n":"不懂事","a":"吴炳文","al":"不懂事","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000000VbgK0B6o2e_6.jpg"},{"n":"过渡期","a":"小宇-宋念宇","al":"再一次","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001Uw5qE3Wjlo6_4.jpg"},{"n":"我不愿看到你流泪的眼睛","a":"еяхат музыка","al":"Only Look At Me (氛围版)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004dSEW32P4baF_1.jpg"},{"n":"月下签","a":"蒲熠星","al":"月下签","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003kOLwh4SCHL5_1.jpg"},{"n":"天空之外","a":"弦子","al":"陪你到世界之巅 电视剧原声带","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002zUgJU2juo1u_1.jpg"},{"n":"You Are All I Need","a":"FLY COAST","al":"Flight Number 001","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000B8U3p19UV0b_2.jpg"},{"n":"自由的你","a":"G.E.M.邓紫棋","al":"自由的你","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002Cy8kL400ft2_3.jpg"},{"n":"一身傲骨不认输","a":"兴俊拔","al":"一身傲骨不认输","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000Pcioa2ud37T_1.jpg"},{"n":"深宵秋别","a":"张偲偲","al":"深宵秋别","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001ea5eD1ET0vZ_1.jpg"},{"n":"Moonride","a":"Hearts2Hearts","al":"Moonride","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004BnVzt0HGFcy_1.jpg"},{"n":"You're Under Arrest","a":"ILLIT","al":"BREAK EVEN","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001vZgxP31tZzd_1.jpg"},{"n":"时间会回答","a":"七元","al":"时间会回答","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004Nydxc3ReaDR_1.jpg"},{"n":"暗恋过 结局呢","a":"新街口组合","al":"国王","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000013bTvi0ZvSbw_1.jpg"},{"n":"如果爱是命中注定的相遇","a":"铃草","al":"如果爱是命中注定的相遇","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000ztLWE4E1xd3_1.jpg"},{"n":"发如雪","a":"周杰伦","al":"十一月的萧邦","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000024bjiL2aocxT_5.jpg"},{"n":"误会对白","a":"鹭卓","al":"ALL IN ALL","c":"https://y.gtimg.cn/music/photo_new/T062R300x300M000003fffvb0mBMVX.jpg"},{"n":"Turn End","a":"Vnriet","al":"Every One You(后来看谁都像你)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001Y53JD3q3wxq_1.jpg"},{"n":"her","a":"ZVC","al":"her (boy version)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000008g2yO0nEh1t_1.jpg"},{"n":"致亲爱的自己","a":"梓渝","al":"梓渝","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000035Y3b01o1BsG_1.jpg"},{"n":"爱情太美又太伤","a":"王欣心","al":"爱情太美又太伤（温柔治愈版）","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003mZlhH3vOGJo_1.jpg"},{"n":"以物易物","a":"DYLAN尹海阳","al":"INDIVIDUAL: 个体差异","c":"https://y.gtimg.cn/music/photo_new/T062R300x300M0000038yM112pbczh.jpg"},{"n":"我听人说思念像风一样","a":"雪山阿木","al":"我听人说思念像风一样(纯享版)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004elj0l2ZjU7Y_1.jpg"},{"n":"Insomnia","a":"RIIZE","al":"Insomnia","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003LQ1uy0nnYl6_1.jpg"},{"n":"后来的我和你","a":"高冷","al":"后来的我和你","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004ad0ne3kVygo_2.jpg"},{"n":"Call your name (Gv)","a":"澤野弘之","al":"「進撃の巨人」Season3 オリジナル・サウンドトラック","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000GHr773SppMX_1.jpg"},{"n":"风吹过","a":"张玮","al":"风吹过","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004HdMIu3BxTYc_1.jpg"},{"n":"有些人再难遇见","a":"小柚子","al":"有些人再难遇见（治愈童声）","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000VkKQe23m4qG_1.jpg"},{"n":"RUD3","a":"王栎鑫","al":"RUD3","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001KlLNU04Xncb_3.jpg"},{"n":"多幸运","a":"韩安旭","al":"多幸运","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000008wVjT0MSG3T_3.jpg"},{"n":"眼神","a":"孙燕姿","al":"The Moment","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002ehzTm0TxXC2_4.jpg"},{"n":"时过境迁","a":"苏艺馨Chency","al":"时过境迁","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001zUnnV4T1qwb_2.jpg"},{"n":"火山遥 (我是火一样的姑娘)","a":"陈日春","al":"火山遥 (我是火一样的姑娘)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002SikoW1V5Ero_1.jpg"},{"n":"山那头 (风刮着原上柳)","a":"杨小东","al":"山那头 (风刮着原上柳)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004WGyAy0udVjv_1.jpg"},{"n":"人儿啊请慢下来","a":"石满仓","al":"人儿啊请慢下来（就等风来 静待花开）","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000016yQUL3M7OWt_1.jpg"},{"n":"Cherry Candy","a":"Lunak","al":"Cherry Candy","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001KsTdW3f3W9A_1.jpg"},{"n":"茉茉","a":"Nzwin 黄跃成","al":"茉茉","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000vinRR01agny_1.jpg"},{"n":"Wish You Well","a":"张智成","al":"你爱上的...","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002RBVbE1ef8kW_9.jpg"},{"n":"可我只是海","a":"LBI利比（时柏尘）","al":"可我只是海","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003cFq1Z1oIpyN_3.jpg"},{"n":"秋风一吹又老一岁","a":"周深深","al":"秋风一吹又老一岁","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000m01tJ0EPgzA_1.jpg"},{"n":"请爱我朴素的容颜和滚烫的灵魂","a":"薛盯峨","al":"如果可以我想和你回到那天相遇","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004D0yfb4CfOf4_1.jpg"},{"n":"天外来物","a":"薛之谦","al":"天外来物","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000K9Zp13TZp5s_1.jpg"},{"n":"老人与海","a":"海鸣威","al":"老人与海","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002xkMav17d28o_3.jpg"}]},{"name":"热歌榜","listenNum":19300000,"songs":[{"n":"天龙八部之宿敌","a":"许嵩","al":"天龙八部之宿敌","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002JzRQD2zjvxG_3.jpg"},{"n":"我好像在哪见过你","a":"薛之谦","al":"初学者","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000dcZ9I1nzO62_1.jpg"},{"n":"我不难过","a":"孙燕姿","al":"未完成","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004VSvF52mQoQp_5.jpg"},{"n":"季候风","a":"王菲","al":"执迷不悔","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002Oen8n3cKClG_5.jpg"},{"n":"甲乙丙丁 (你我怎么两清)","a":"李佳薇","al":"甲乙丙丁","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M00000446QRA1fTdqA_2.jpg"},{"n":"NEON","a":"A2O LITE","al":"NEON","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001BLmVC0kTjAd_2.jpg"},{"n":"雨爱","a":"杨丞琳","al":"雨爱","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000jcKFG0sQrD0_3.jpg"},{"n":"我怀念的","a":"孙燕姿","al":"逆光","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000P3l050Olt27_5.jpg"},{"n":"演员","a":"薛之谦","al":"绅士","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003y8dsH2wBHlo_4.jpg"},{"n":"恋人","a":"李荣浩","al":"黑马","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004HaG7p4ZkhXA_1.jpg"},{"n":"情歌","a":"梁静茹","al":"静茹 & 情歌 别再为他流泪","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002E4IXe1ESUij_4.jpg"},{"n":"幻听","a":"许嵩","al":"梦游计","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004RbL3b0BDIe2_2.jpg"},{"n":"You Are All I Need","a":"FLY COAST","al":"Flight Number 001","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000B8U3p19UV0b_2.jpg"},{"n":"Always Online","a":"林俊杰","al":"JJ陆","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002g6zv02X7SNi_4.jpg"},{"n":"Moonride","a":"Hearts2Hearts","al":"Moonride","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004BnVzt0HGFcy_1.jpg"},{"n":"特别的人","a":"方大同","al":"危险世界","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000GvdTR0qcKh8_2.jpg"},{"n":"爱错","a":"王力宏","al":"心中的日月","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002ElVxf43rOue_2.jpg"},{"n":"红色高跟鞋","a":"蔡健雅","al":"若你碰到他","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002dOge41xlS8x_2.jpg"},{"n":"开始懂了","a":"孙燕姿","al":"我要的幸福","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004KRIQr1oCp2A_6.jpg"},{"n":"素颜","a":"许嵩","al":"素颜","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000035f8nw11cjkf_5.jpg"},{"n":"发如雪","a":"周杰伦","al":"十一月的萧邦","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000024bjiL2aocxT_5.jpg"},{"n":"春娇与志明","a":"街道办GDC","al":"春娇与志明","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000lrXyA0MlEEo_5.jpg"},{"n":"我们俩","a":"郭顶","al":"微微","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003sMyYb4HZAAz_4.jpg"},{"n":"江南","a":"林俊杰","al":"第二天堂","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000y5gq7449K9I_3.jpg"},{"n":"唯一","a":"G.E.M.邓紫棋","al":"T.I.M.E.","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002d6m7k0xCbSv_4.jpg"},{"n":"失眠","a":"Suki刘舒妤","al":"Ladies Night","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002xCeeN4EJ1Ke_3.jpg"},{"n":"时过境迁","a":"苏艺馨Chency","al":"时过境迁","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001zUnnV4T1qwb_2.jpg"},{"n":"其实","a":"薛之谦","al":"意外","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000QgFcm0v8WaF_1.jpg"},{"n":"泪海","a":"许茹芸","al":"泪海","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001Ugmj01giuzO_4.jpg"},{"n":"天外来物","a":"薛之谦","al":"天外来物","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000K9Zp13TZp5s_1.jpg"},{"n":"美人鱼","a":"林俊杰","al":"第二天堂","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000y5gq7449K9I_3.jpg"},{"n":"雨过后的风景","a":"Dizzy Dizzo (蔡诗芸)","al":"黑色彩虹","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000038xSkp1EcVBf_5.jpg"},{"n":"晴天","a":"周杰伦","al":"叶惠美","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000MkMni19ClKG_5.jpg"},{"n":"富士山下","a":"陈奕迅","al":"What's Going On...?","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004Z85XP1c25b7_5.jpg"},{"n":"心墙","a":"郭静","al":"在树上唱歌","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003EHcB24J8t9Z_2.jpg"},{"n":"多远都要在一起","a":"G.E.M.邓紫棋","al":"新的心跳","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003c616O2Zlswm_4.jpg"},{"n":"玻璃","a":"Gareth.T","al":"玻璃","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002kIED92uw8L5_1.jpg"},{"n":"认真的雪","a":"薛之谦","al":"薛之谦","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003mUYW22JXKVK_2.jpg"},{"n":"刻在我心底的名字","a":"卢广仲","al":"刻在我心底的名字","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004QG0W52P5GUq_1.jpg"},{"n":"遇见","a":"孙燕姿","al":"The Moment","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002ehzTm0TxXC2_4.jpg"},{"n":"最佳损友","a":"陈奕迅","al":"Life Continues","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002FT46H18G1jW_4.jpg"},{"n":"坏女孩","a":"徐良","al":"不良少年","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002apRhZ4Bq99d_2.jpg"},{"n":"我好想你","a":"苏打绿","al":"秋：故事（苏打绿版）","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004QF5kp0jgyba_1.jpg"},{"n":"你不要那样看着我的眼睛","a":"蔡琴","al":"你不要那样看着我的眼睛","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003HVu7R0mCMM8_3.jpg"},{"n":"偏爱","a":"张芸京","al":"破天荒","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003ha6C92GRuVE_2.jpg"},{"n":"阴天","a":"莫文蔚","al":"You Can","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000hTTJN3oScZr_5.jpg"},{"n":"十年","a":"陈奕迅","al":"黑白灰","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000GDz8k03UOaI_2.jpg"},{"n":"隔岸","a":"可楼","al":"隔岸 (女版)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000042uV2d3a2IjF_1.jpg"},{"n":"不将就","a":"李荣浩","al":"有理想","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001fi1zG0EjU2u_2.jpg"},{"n":"瞬","a":"郑润泽","al":"瞬","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001qvyI10urb5z_1.jpg"}]},{"name":"新歌榜","listenNum":200933,"songs":[{"n":"NEON","a":"A2O LITE","al":"NEON","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001BLmVC0kTjAd_2.jpg"},{"n":"当世界年纪小","a":"任素汐","al":"当世界年纪小","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001sDI7i2dOu2V_1.jpg"},{"n":"Bad Boy Club","a":"刘宇","al":"Bad Boy Club","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001gOdd60TDRhu_1.jpg"},{"n":"SUPERSTAR","a":"A2O SOUL","al":"SUPERSTAR","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001dHUST1Nfvsd_2.jpg"},{"n":"隔岸","a":"可楼","al":"隔岸 (女版)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000042uV2d3a2IjF_1.jpg"},{"n":"月下签","a":"蒲熠星","al":"月下签","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003kOLwh4SCHL5_1.jpg"},{"n":"牵挂","a":"曾沛慈","al":"牵挂","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000018CRqi0xIzCf_1.jpg"},{"n":"DESERVE","a":"BABYMONSTER","al":"DESERVE","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003QFzz937ZzY3_1.jpg"},{"n":"You're Under Arrest","a":"ILLIT","al":"BREAK EVEN","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001vZgxP31tZzd_1.jpg"},{"n":"今夜让我带你高飞远走","a":"五月天 阿信","al":"今夜让我带你高飞远走","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002bU34N4Erieg_1.jpg"},{"n":"其实雨也没多大","a":"正在进行石女士","al":"其实雨也没多大","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003tJKBC46d2uS_1.jpg"},{"n":"Insomnia","a":"RIIZE","al":"Insomnia","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003LQ1uy0nnYl6_1.jpg"},{"n":"小城","a":"任素汐","al":"小城","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001Zy47F4Kj5fy_1.jpg"},{"n":"Dear my crazy soulmate","a":"IU","al":"이 별로부터","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003lEju02M6CI1_1.jpg"},{"n":"时间会回答","a":"七元","al":"时间会回答","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004Nydxc3ReaDR_1.jpg"},{"n":"误会对白","a":"鹭卓","al":"ALL IN ALL","c":"https://y.gtimg.cn/music/photo_new/T062R300x300M000003fffvb0mBMVX.jpg"},{"n":"后来的我和你","a":"高冷","al":"后来的我和你","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004ad0ne3kVygo_2.jpg"},{"n":"山海不说话 (我路过山 山不说话)","a":"陳鴨梨Charlie","al":"山海不说话 (我路过山 山不说话)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002wTQGF40dcAF_1.jpg"},{"n":"戒断 (BAD HABITS TONITE)","a":"A2O MAY","al":"戒断 (BAD HABITS TONITE)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003khFss2ipkup_1.jpg"},{"n":"RUD3","a":"王栎鑫","al":"RUD3","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001KlLNU04Xncb_3.jpg"},{"n":"一身傲骨不认输","a":"兴俊拔","al":"一身傲骨不认输","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000Pcioa2ud37T_1.jpg"},{"n":"空余恨","a":"周深深","al":"空余恨","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000013jelJ4JWC39_1.jpg"},{"n":"风吹过","a":"张玮","al":"风吹过","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004HdMIu3BxTYc_1.jpg"},{"n":"秋风一吹又老一岁","a":"周深深","al":"秋风一吹又老一岁","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000m01tJ0EPgzA_1.jpg"},{"n":"轻轻","a":"肖战","al":"轻轻","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001zU1173lcnR3_1.jpg"},{"n":"若你看见花开","a":"杨小壮","al":"若你看见花开","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004aaPnx1izMbf_1.jpg"},{"n":"her","a":"ZVC","al":"her (boy version)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000008g2yO0nEh1t_1.jpg"},{"n":"好想好想","a":"古巨基","al":"新白娘子传奇+琼瑶八点档金曲CD2","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M0000031jc3244pKR9_1.jpg"},{"n":"Pop","a":"ILLIT","al":"BREAK EVEN","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001vZgxP31tZzd_1.jpg"},{"n":"Cherry Candy","a":"Lunak","al":"Cherry Candy","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001KsTdW3f3W9A_1.jpg"},{"n":"也会有人代替你","a":"供销社乐队","al":"也会有人代替你","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000rxOlT0NzfM8_1.jpg"},{"n":"有你爱就明媚","a":"Fozik佛子克","al":"有你爱就明媚","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001qc6Wl2qZDqM_1.jpg"},{"n":"ADDICTED","a":"JISOO","al":"ADDICTED","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003DhpqU4YoEFB_1.jpg"},{"n":"Baby's Horizon","a":"TF家族-张函瑞","al":"Baby's Horizon","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000000QPAxd2ROzd8_1.jpg"},{"n":"大漠长明","a":"指南针","al":"大漠长明","c":"https://y.gtimg.cn/music/photo_new/T062R300x300M000001U7xDV2S1iSq.jpg"},{"n":"路过你的城市","a":"米奇老虎","al":"路过你的城市(车窗外的天）","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001Swahb2GvkGE_1.jpg"},{"n":"荒","a":"平生不晚","al":"荒","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004JGbzZ2V0xZz_1.jpg"},{"n":"I Don't Car!","a":"蒋敦豪","al":"那就充分扎实地逐个拥抱 (Bug and hug)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003mc32Z3FRTxC_1.jpg"},{"n":"故乡的炊烟","a":"天津李四","al":"故乡的炊烟","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000001y54Da24DQDJ_2.jpg"},{"n":"你想要的都在路上","a":"天雯","al":"你想要的都在路上","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003D2gr941gfpD_1.jpg"},{"n":"无尽冬","a":"周深","al":"无尽冬","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002JkES13koV1w_1.jpg"},{"n":"和你的每一件小事","a":"TF_ING邓佳鑫","al":"和你的每一件小事","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003Xm7St3BNTEP_1.jpg"},{"n":"JUICE","a":"周震南","al":"JUICE","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003JVtM84GHuqi_1.jpg"},{"n":"你也没有错","a":"羊羊","al":"你也没有错","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000002ivy9m4IqkKQ_1.jpg"},{"n":"渡口","a":"张杰","al":"渡口 (长征寻访回顾曲)","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003wxdSq05dOJq_1.jpg"},{"n":"最难得","a":"单依纯","al":"最难得","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003gAhIn30xN4e_1.jpg"},{"n":"ILLUSION - Sped","a":"MIKS","al":"ILLUSION","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003YR4qP23L8dA_2.jpg"},{"n":"面目全非","a":"张远","al":"面目全非","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004Sktpx4ZUPZK_1.jpg"},{"n":"那女孩对我说","a":"赵乃吉","al":"那女孩对我说","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000004FlVr11YthLN_1.jpg"},{"n":"自己的灯自己点","a":"尤映冬","al":"自己的灯自己点","c":"https://y.gtimg.cn/music/photo_new/T002R300x300M000003E1hgX0XIVRB_1.jpg"}]}];
let rankCur = 0;
function toggleRank(){
  const el = document.getElementById('rankPanel');
  const show = el.style.display !== 'block';
  el.style.display = show ? 'block' : 'none';
  if(show){
    const o = document.getElementById('onlineSearch');
    if(o) o.style.display = 'none';
    if(!el.dataset.inited){ renderRank(); el.dataset.inited = '1'; }
  }
}
function rkFmtWan(n){ return n >= 10000 ? (n/10000).toFixed(1).replace(/\.0$/,'') + ' 万' : String(n); }
function renderRank(){
  const body = document.getElementById('rankBody');
  const c = RANK_CHARTS[rankCur];
  if(!c) return;
  const medal = i => i===0 ? '🥇' : i===1 ? '🥈' : '🥉';
  let tabs = '<div class="rk-tabs">' + RANK_CHARTS.map((x,i)=>
    '<span class="rk-tab'+(i===rankCur?' on':'')+'" onclick="rankSwitch('+i+')">'+esc(x.name)+'</span>').join('') + '</div>';
  let meta = '<div class="rk-meta">'+rkFmtWan(c.listenNum)+'人在听 · 数据快照 2026-11-01 · 点「试听」直接播，点「归队」标记进歌单</div>';
  let rows = '<div class="rk-list">' + c.songs.map((s,i)=>
    '<div class="rk-row">'
    + '<span class="rk-no">'+(i<3 ? medal(i) : (i+1))+'</span>'
    + '<img class="rk-cov" src="'+esc(s.c)+'" alt="" loading="lazy" onerror="this.style.visibility=\'hidden\'">'
    + '<div class="rk-meta3"><div class="rk-t">'+esc(s.n)+'</div><div class="rk-a">'+esc(s.a)+' · '+esc(s.al)+'</div></div>'
    + '<button class="rk-play sm" onclick="rankTry(this,\''+escJs(s.n)+'\',\''+escJs(s.a)+'\')">试听</button>'
    + '<button class="rk-want sm" onclick="rankWant(this,\''+escJs(s.n)+'\',\''+escJs(s.a)+'\')">归队</button>'
    + '</div>').join('') + '</div>';
  body.innerHTML = tabs + meta + rows;
}
function rankSwitch(i){ rankCur = i; renderRank(); }
function rankSearchFirst(name, artist, cb){
  fetch(SEARCH_API + '/search?kw=' + encodeURIComponent(name + ' ' + artist))
    .then(r=>r.json())
    .then(j=>{
      const hit = (j.playable || [])[0];
      if(!hit){ alert('没找到「'+name+'」的可播放版本'); return; }
      cb(hit);
    })
    .catch(e=>alert('搜索失败：'+e.message));
}
function rankTry(btn, name, artist){
  if(btn) btn.textContent = '搜索中…';
  rankSearchFirst(name, artist, hit=>{
    if(btn) btn.textContent = '试听';
    playOnline(hit.source, hit.id, name, artist, hit.url);
  });
}
function rankWant(btn, name, artist){
  rankSearchFirst(name, artist, hit=>{ wantAdd(btn, hit.source, hit.id); });
}


window.__appInjected = 1;
