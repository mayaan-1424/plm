const $=i=>document.getElementById(i),C=$('c'),X=C.getContext('2d'),R=Math.random,PI=Math.PI,Q=new URLSearchParams(location.search);
const cl=(v,a=0,b=1)=>Math.max(a,Math.min(b,v)),S=x=>(x=cl(x))*x*x*(x*(6*x-15)+10),lum=(r,g,b)=>(.299*r+.587*g+.114*b)/255;
const canvas=(w,h)=>Object.assign(document.createElement('canvas'),{width:w,height:h});
let W,H,D,sky,img,P,drones=[],box,t0=performance.now(),name=Q.get('name')??localStorage.name??'';

/* ---------- scene ---------- */
function skyline(){sky=canvas(W*D,H*D);const g=sky.getContext('2d'),base=H*.965;g.scale(D,D);
 let l=g.createLinearGradient(0,H*.8,0,base);l.addColorStop(0,'rgba(70,35,90,0)');l.addColorStop(1,'rgba(90,45,80,.45)');g.fillStyle=l;g.fillRect(0,H*.8,W,base-H*.8);
 for(let x=0;x<W;){const w=(18+R()*55)*cl(W/1100,.45,1),h=H*(.03+R()*R()*(W>H?.1:.07));g.fillStyle='#030306';g.fillRect(x,base-h,w+1,h);
  if(R()<.12)g.fillRect(x+w/2,base-h-H*.025,2,H*.025);
  for(let a=x+2;a<x+w-3;a+=6)for(let b=base-h+3;b<base-4;b+=7)if(R()<.06){g.fillStyle=`rgba(255,${190+R()*50|0},120,${.25+R()*.35})`;g.fillRect(a,b,2,2)}x+=w}
 g.fillStyle='#000';g.fillRect(0,base,W,H-base)}

/* ---------- read the photo ---------- */
function analyze(){const w=720,h=Math.round(w*img.height/img.width),g=canvas(w,h).getContext('2d');g.drawImage(img,0,0,w,h);
 const p=g.getImageData(0,0,w,h).data,N=w*h,px=i=>[p[i*4],p[i*4+1],p[i*4+2]],dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1],a[2]-b[2]);
 // background colours: k-means on the top rows and upper side columns
 const s=[];for(let y=0;y<h*.62;y++)for(let x=0;x<w;x++)if(y<3||x<3||x>=w-3)s.push(px(y*w+x));
 let k=[0,1,2,3].map(i=>s[(i+.5)*s.length/4|0]),n;
 for(let it=0;it<10;it++){const a=k.map(()=>[0,0,0]);n=[0,0,0,0];for(const c of s){let j=0;for(let i=1;i<4;i++)if(dist(c,k[i])<dist(c,k[j]))j=i;n[j]++;c.forEach((v,q)=>a[j][q]+=v)}k=k.map((c,i)=>n[i]?a[i].map(v=>v/n[i]):c)}
 k=k.filter((c,i)=>n[i]>=s.length*.1);const bd=c=>Math.min(...k.map(q=>dist(c,q))),tol=cl(s.map(bd).sort((a,b)=>a-b)[s.length*.85|0]*1.6+16,24,72);
 const near=i=>[i%w?i-1:-1,i%w<w-1?i+1:-1,i-w,i+w].filter(j=>j>=0&&j<N);
 // flood the background in from the borders, keeping out of a protected oval
 const bg=new Uint8Array(N),st=[],oval=(i,o)=>((i%w-o.x)/o.rx)**2+(((i/w|0)-o.y)/o.ry)**2<1;
 const flood=o=>{bg.fill(0);const add=i=>{if(!bg[i]&&(p[i*4+3]<128||!oval(i,o)&&bd(px(i))<tol)){bg[i]=1;st.push(i)}};
  for(let i=0;i<N;i++)if(i<w||i>=N-w||i%w==0||i%w==w-1)add(i);while(st.length)near(st.pop()).forEach(add)};
 const blobs=m=>{const seen=new Uint8Array(N),out=[];for(let i=0;i<N;i++)if(m[i]&&!seen[i]){const b=[i];seen[i]=1;for(let q=0;q<b.length;q++)for(const j of near(b[q]))if(m[j]&&!seen[j]){seen[j]=1;b.push(j)}out.push(b)}return out.sort((a,b)=>b.length-a.length)};
 // face: the best-scoring patch of skin
 const face=()=>{const skin=new Uint8Array(N);let v=[];for(let i=0;i<N;i++)if(!bg[i]){const[r,g,b]=px(i),Y=lum(r,g,b)*255,cb=128-.1687*r-.3313*g+.5*b,cr=128+.5*r-.4187*g-.0813*b;if(Y>30&&cr>136&&cr<178&&cb>80&&cb<132&&r>b){skin[i]=1;v.push(Y)}}
  let cut=.55*v.sort((a,b)=>a-b)[v.length*.9|0];
  let col=0,n=0,ys=[];for(let i=0;i<N;i+=7){const c=px(i);col+=Math.max(...c)-Math.min(...c);n++;if(!bg[i])ys.push(lum(...c)*255)}
  if(col/n<16){cut=ys.sort((a,b)=>a-b)[ys.length*.62|0];for(let i=0;i<N;i++)skin[i]=!bg[i]&&i<N*.7}
  for(let i=0;i<N;i++)if(skin[i]&&lum(...px(i))*255<cut)skin[i]=0;
  let best,bs=0;for(const b of blobs(skin)){if(b.length<Math.max(30,N*.0004))break;const xs=b.map(i=>i%w),yy=b.map(i=>i/w|0),x0=xs.reduce((a,v)=>Math.min(a,v)),x1=xs.reduce((a,v)=>Math.max(a,v)),y0=yy.reduce((a,v)=>Math.min(a,v)),y1=yy.reduce((a,v)=>Math.max(a,v)),bw=x1-x0+1,bh=y1-y0+1,f=b.length/bw/bh,a=bh/bw;
   const sc=Math.sqrt(b.length)*(a>.7&&a<3?1:.35)*(f>.4?1:f>.25?.6:.3)*(x0<1||x1>w-2?.12:1)*(b.length>N*.25?.1:1)*(1-Math.abs((x0+x1)/2/w-.5))*(1-y0/h*.6);if(sc>bs){bs=sc;best={b,y0,bh}}}
  if(!best)return{x:w/2,y:h*.42,rx:w*.16,ry:h*.2};
  const rows={};for(const i of best.b){const y=i/w|0;if(y<best.y0+best.bh*.45){const r=rows[y]||=[w,0,0,0];r[0]=Math.min(r[0],i%w);r[1]=Math.max(r[1],i%w);r[2]+=i%w;r[3]++}}
  const r=Object.values(rows),fw=r.map(q=>q[1]-q[0]+1).sort((a,b)=>a-b)[r.length*.7|0],x=r.reduce((a,q)=>a+q[2]/q[3],0)/r.length,fh=fw*1.32;
  return{x,y:best.y0-fw*.08+fh/2,rx:fw*.53,ry:fh*.53}};
 flood({x:w/2,y:h*.42,rx:w*.13,ry:h*.18});let F=face();flood({...F,rx:F.rx*1.2,ry:F.ry*1.2});
 let fg=new Uint8Array(N);(blobs(bg.map(v=>1-v))[0]||[]).forEach(i=>fg[i]=1);
 const part=fg.reduce((a,v)=>a+v,0)/N;if(part<.05||part>.92)fg=fg.map((v,i)=>oval(i,{x:F.x,y:F.y+F.ry*.6,rx:F.rx*1.9,ry:F.ry*2}));
 F=face();
 // exposure: stretch, then gamma so the face is bright
 const L=Float32Array.from({length:N},(_,i)=>lum(...px(i))),sorted=a=>a.sort((a,b)=>a-b),all=sorted([...L].filter((v,i)=>fg[i])),lo=all[all.length*.02|0],hi=all[all.length*.985|0]||1;
 const st01=v=>cl((v-lo)/(hi-lo+1e-3)),fv=sorted([...L].filter((v,i)=>oval(i,F)).map(st01)),gm=cl(Math.log(.66)/Math.log(cl(fv[fv.length*.6|0],.02,.98)),.3,3);
 for(let i=0;i<N;i++){const nl=st01(L[i])**gm,f=nl/Math.max(L[i],.004);for(let q=0;q<3;q++)p[i*4+q]=cl(p[i*4+q]*f,0,255);L[i]=nl}
 // sharpen: boost local contrast so eyes, nose and lips stand out
 const T=new Float64Array((w+1)*(h+1));for(let y=0;y<h;y++)for(let x=0,s=0;x<w;x++){s+=L[y*w+x];T[(y+1)*(w+1)+x+1]=T[y*(w+1)+x+1]+s}
 for(let i=0;i<N;i++){const x=i%w,y=i/w|0,a=Math.max(0,x-9),b=Math.max(0,y-9),c=Math.min(w,x+10),d=Math.min(h,y+10),A=(u,v)=>T[v*(w+1)+u],m=(u,v,s,t)=>(A(s,t)-A(u,t)-A(s,v)+A(u,v))/(s-u)/(t-v),nl=cl(L[i]+.6*(L[i]-m(a,b,c,d))+.6*Math.max(0,.62-m(Math.max(0,x-60),Math.max(0,y-60),Math.min(w,x+61),Math.min(h,y+61)))),f=nl/Math.max(L[i],.004);for(let q=0;q<3;q++)p[i*4+q]=cl(p[i*4+q]*f,0,255);L[i]=nl}
 const core={x:F.x,y:F.y,rx:F.rx/2,ry:F.ry/2},ids=[...L.keys()].filter(i=>oval(i,core)),avg=[0,1,2].map(q=>ids.reduce((a,i)=>a+p[i*4+q],0)/ids.length),FL=Math.max(.3,lum(...avg));
 const bust=fg.map((v,i)=>v&&(i/w|0)<h*.985-h*.06*((i%w-F.x)/(w/2))**2),skin=bust.map((v,i)=>v&&(oval(i,F)||dist(px(i),avg)<80&&L[i]>.35*FL));
 P={w,h,p,L,fg,bust,skin,F,FL,oval}}

/* ---------- place the drones ---------- */
const FONT=Object.fromEntries('A:062046,1434 B:06003041423303,3344453606 C:4130100105163645 D:00062644412000 E:40000646,0333 F:400006,0333 G:41301001051636454323 H:0006,4046,0343 I:1030,2026,1636 J:4045361605 K:0006,4003,1246 L:000646 M:0600234046 N:06004640 O:103041453616050110 P:06003041423303 Q:103041453616050110,2446 R:06003041423303,2346 S:413010010213334445361605 T:0040,2026 U:000516364540 V:002640 W:0016233640 X:0046,4006 Y:002340,2326 Z:00400646'.split(' ').map(s=>[s[0],s.slice(2).split(',')]));
function build(){if(!P)return;const{w,h,p,L,fg,bust,skin,F,FL,oval}=P,n=name.toUpperCase().slice(0,24);
 const textH=n?Math.min(H*.06,W*.1):0,gap=n?H*.02:0,room=H*.965-H*(W>H?.14:.11),sc=Math.min(W*.9/w,(room-textH-gap)/h),spare=room-h*sc-gap-textH;
 const top=Math.max(H*.025,W>H?spare-H*.04:spare*.45),left=(W-w*sc)/2;box={x:left,y:top,w:w*sc,h:h*sc+gap+textH,F};
 const faceAt=i=>oval(i,F);let area=0;for(let i=0;i<w*h;i++)if(bust[i]&&(faceAt(i)||skin[i]))area++;
 const sp=Math.max(5,Math.sqrt(area*sc*sc/(3200*.62*cl(w*sc/900,.6,1)))),rad=Math.max(1,Math.round(sp/sc*.4)),grid=new Map();drones=[];P.sp=sp;
 const free=(x,y,m)=>{const a=x/sp|0,b=y/sp|0;for(let i=a-1;i<=a+1;i++)for(let j=b-1;j<=b+1;j++)for(const d of grid.get(i+','+j)||[])if(Math.hypot(d.x-x,d.y-y)<m)return false;return true};
 const put=(x,y,c,a=1,dark)=>{c=c.map(v=>Math.min(255,Math.round(v/32)*32));const d={x,y,c:`rgb(${c.map(v=>v|0)})`,m:`rgb(${c.map(v=>v*.3+178|0)})`,a},k=(x/sp|0)+','+(y/sp|0);grid.has(k)?grid.get(k).push(d):grid.set(k,[d]);drones.push(d)};
 const patch=(x,y)=>{const o=[];for(let j=-rad;j<=rad;j++)for(let i=-rad;i<=rad;i++){const a=x+i|0,b=y+j|0;if(a>=0&&a<w&&b>=0&&b<h&&fg[b*w+a])o.push(b*w+a)}return o};
 const drone=(u,v,m,line,cu=u,cv=v)=>{const x=left+u*sc,y=top+v*sc,ids=patch(cu,cv);if(!ids.length||!free(x,y,m))return;
  let c=[0,1,2].map(q=>ids.reduce((a,i)=>a+p[i*4+q],0)/ids.length);c=[c[0]*1.35+30,c[1]*1.35+20,c[2]*1.35+25];const me=(c[0]+c[1]+c[2])/3;c=c.map(z=>Math.max(0,me+(z-me)*1.45));const mx=Math.max(...c);c=c.map(z=>z*255/mx);
  const i=(v|0)*w+(u|0);c=c.map(z=>line?z*.62+76:z*(faceAt(i)?Math.min(1,.35+.7*L[i]):Math.min(1,.5+.7*L[i]**.9)));const s=cl((h*.985-v)/(h*.2));put(x,y,c,.12+.88*s*s*(3-2*s))};
 // 1) silhouette
 for(let y=1;y<h-1;y++)for(let x=1;x<w-1;x++){const i=y*w+x;if(bust[i]&&!(fg[i-1]&&fg[i+1]&&fg[i-w]&&fg[i+w])){const dx=F.x-x,dy=F.y+F.ry-y,l=Math.hypot(dx,dy)||1;drone(x,y,.92*sp,true,x+dx/l*2.2*rad,y+dy/l*2.2*rad)}}
 // 2) skin fill, leaving gaps for eyes, brows, nostrils and smile
 const I=new Float64Array((w+1)*(h+1));for(let y=0;y<h;y++)for(let x=0,s=0;x<w;x++){s+=L[y*w+x];I[(y+1)*(w+1)+x+1]=I[y*(w+1)+x+1]+s}
 const local=(x,y)=>{const a=Math.max(0,x-16),b=Math.max(0,y-16),c=Math.min(w,x+17),d=Math.min(h,y+17),A=(i,j)=>I[j*(w+1)+i];return(A(c,d)-A(a,d)-A(c,b)+A(a,b))/(c-a)/(d-b)};
 let row=0;for(let y=top;y<top+h*sc;y+=sp*.866,row++)for(let x=left+(row%2)*sp/2;x<left+w*sc;x+=sp){const u=(x-left)/sc,v=(y-top)/sc,U=u|0,V=v|0,i=V*w+U,ids=patch(u,v);
  if(!bust[i]||!(faceAt(i)||ids.filter(j=>skin[j]).length>ids.length/2))continue;
  if(faceAt(i)){const r=p[i*4],g=p[i*4+1],b=p[i*4+2],lip=r>g&&r>b&&(r-Math.min(g,b))/r>.3&&Math.abs(60*(g-b)/(r-Math.min(g,b)))<15;
   if(!lip&&(ids.filter(j=>L[j]<FL*.38).length>ids.length*.3||L[i]<local(U,V)*.78||L[i]<FL*.35))continue}
  drone(u,v,.62*sp)}
 // 3) hair and clothes as lines along the strongest edges
 const B=L.map((_,i)=>{let s=0;for(const a of[-w,0,w])for(const b of[-1,0,1])s+=L[i+a+b]??L[i];return s/9}),E=[];
 for(let i=w;i<w*(h-1);i++)if(bust[i]&&!skin[i]&&!faceAt(i))E.push([Math.hypot(B[i+1]-B[i-1],B[i+w]-B[i-w]),i]);
 E.sort((a,b)=>b[0]-a[0]).slice(0,E.length*.38).forEach(([,i])=>drone(i%w,i/w|0,.98*sp,true));
 // name in single-stroke drone letters
 if(n){const tw=n.length*5.6-1.6,u=Math.min(textH/6,W*.82/tw),ty=top+h*sc+gap;let x0=(W-tw*u)/2;
  for(const ch of n){for(const s of FONT[ch]||[]){const q=s.match(/\d\d/g).map(a=>[x0+a[0]*u,ty+a[1]*u]);for(let i=1;i<q.length;i++){const[a,b]=q[i-1],[c,d]=q[i],m=Math.ceil(Math.hypot(c-a,d-b)/(.78*u));for(let j=0;j<=m;j++){const x=a+(c-a)*j/m,y=b+(d-b)*j/m;if(free(x,y,.55*u))put(x,y,[255,196,140])}}}x0+=5.6*u}}
 // globe points (same top-to-bottom, left-to-right order as the picture) and launch spots
 const N=drones.length,pts=[...Array(N)].map((_,i)=>{const y=1-2*(i+.5)/N,r=Math.sqrt(1-y*y),a=i*2.39996;return{x:r*Math.cos(a),y:-y,z:r*Math.sin(a)}}),ds=[...drones].sort((a,b)=>a.y-b.y),m=Math.ceil(N/Math.max(1,Math.round(Math.sqrt(N)/1.4)));
 pts.sort((a,b)=>a.y-b.y);for(let i=0;i<N;i+=m){const a=ds.slice(i,i+m).sort((a,b)=>a.x-b.x),b=pts.slice(i,i+m).sort((a,b)=>a.x-b.x);a.forEach((d,j)=>d.g=b[j])}
 const cols=Math.ceil(N/10);[...drones].sort((a,b)=>a.x-b.x).forEach((d,i)=>{d.lx=W*.06+(i/10|0)/cols*W*.88;d.ly=H*.975+i%10*H*.0016;d.d=R()*.22})}

/* ---------- fireworks and firecracker sound ---------- */
let rockets=[],sparks=[],flashes=[],next=0,AC,out,noise,on=false;
function audio(){if(!AC){AC=new AudioContext();const c=AC.createDynamicsCompressor();c.threshold.value=-16;c.ratio.value=6;out=AC.createGain();out.gain.value=.7;out.connect(c).connect(AC.destination);noise=AC.createBuffer(1,AC.sampleRate*2,AC.sampleRate);const d=noise.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=R()*2-1}AC.resume()}
function snd(x,delay,dur,type,f0,f1,vol){if(!on||!AC)return;const t=AC.currentTime+delay,g=AC.createGain(),pan=AC.createStereoPanner();let s,f;pan.pan.value=cl(x/W*2-1,-1,1);
 if(type=='sine'){s=f=AC.createOscillator();s.connect(g)}else{s=AC.createBufferSource();s.buffer=noise;f=AC.createBiquadFilter();f.type=type;s.connect(f).connect(g)}
 f.frequency.setValueAtTime(f0,t);f.frequency.exponentialRampToValueAtTime(f1,t+dur);g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.001,t+dur);g.connect(pan).connect(out);s.start(t);s.stop(t+dur)}
function spot(){let x,y,i=0,m=Math.min(W,H)*.1;do{x=W*(.04+R()*.92);y=H*.965*(.08+R()*.72)}while(box&&i++<30&&x>box.x-m&&x<box.x+box.w+m&&y>box.y-m&&y<box.y+box.h+m);return[x,y]}
function launch(){const[x,y]=spot(),T=.9+R()*.6;rockets.push({x,y,T,a:0});if(R()<.55)snd(x,0,T,'sine',700+R()*300,1800+R()*900,.035);snd(x,0,T,'bandpass',2500,5000,.05)}
function burst(x,y,quiet){const m=Math.min(W,H),ring=R()<.3,gold=R()<.18,hs=[[0,30],[45,55],[120,160],[190,210],[280,320],[330,350]][R()*6|0],col=gold?'rgb(255,200,120)':`hsl(${hs[0]+R()*(hs[1]-hs[0])},100%,64%)`,V=m*(.2+R()*.12);
 for(let i=110+R()*80;i>0;i--){const a=R()*2*PI,v=V*(ring?1:Math.sqrt(R()));sparks.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v,a:0,max:gold?2.6+R():1.3+R()*.9,k:gold?1.6:1.1,col})}
 flashes.push({x,y,a:0,col});if(quiet)return;const far=1-y/H,d=.04+far*.18,v=1-far*.5;snd(x,d,.45,'sine',95,38,.6*v);snd(x,d,1.2+R()*.8,'lowpass',1200,160,.35*v);snd(x,d,.12,'highpass',2000,2000,.3*v);
 if(gold||R()<.35)for(let i=26+R()*30;i>0;i--)snd(x,d+(gold?1.4:.8)+R()*1.1,.012+R()*.02,'highpass',3000,3000,.12*v)}
function works(dt){X.globalCompositeOperation='lighter';X.lineCap='round';
 rockets=rockets.filter(r=>{r.a+=dt;const at=a=>H*.965+(r.y-H*.965)*(1-(1-cl(a/r.T))**2);X.strokeStyle='rgba(255,220,180,.8)';X.lineWidth=1.8;X.beginPath();X.moveTo(r.x,at(r.a));X.lineTo(r.x,at(r.a-.08));X.stroke();if(r.a<r.T)return true;burst(r.x,r.y)});
 flashes=flashes.filter(f=>{f.a+=dt;const r=Math.min(W,H)*.32,g=X.createRadialGradient(f.x,f.y,0,f.x,f.y,r);g.addColorStop(0,f.col);g.addColorStop(1,'transparent');X.globalAlpha=.22*cl(1-f.a/.6);X.fillStyle=g;X.fillRect(f.x-r,f.y-r,2*r,2*r);return f.a<.6});
 X.lineWidth=1.8;sparks=sparks.filter(s=>{s.a+=dt;const k=Math.exp(-s.k*dt);s.vx*=k;s.vy=s.vy*k+H*.09*dt;s.x+=s.vx*dt;s.y+=s.vy*dt;const q=s.a/s.max;if(q>=1)return false;
  X.globalAlpha=(1-q)**1.5*(q>.6?.6+.4*Math.sin(40*s.a):1);X.strokeStyle=s.col;X.beginPath();X.moveTo(s.x,s.y);X.lineTo(s.x-s.vx*.07,s.y-s.vy*.07);X.stroke();return true});
 // back to normal blending
 X.globalCompositeOperation='source-over';X.globalAlpha=1}

/* ---------- the 27 s show ---------- */
const mix=(a,b,q)=>a+(b-a)*q,dot=(x,y,r,c)=>{X.fillStyle=c;X.beginPath();X.arc(x,y,r,0,7);X.fill()};
function frame(t,dt){X.setTransform(D,0,0,D,0,0);const g=X.createLinearGradient(0,0,0,H*.965);g.addColorStop(0,'#010207');g.addColorStop(1,'#0a0b1a');X.fillStyle=g;X.fillRect(0,0,W,H);
 works(dt);
 if(drones.length){const{F}=box,s=box.w/P.w,fx=box.x+F.x*s,fy=box.y+(F.y+F.ry)*s;
  // dark backing so fireworks stay behind the face
  const shade=S((t-6.8)/1.5)*(1-S((t-19.3)/1.5));X.globalAlpha=shade*.92;X.fillStyle='#05060f';X.beginPath();X.ellipse(fx,box.y+F.y*s,F.rx*s,F.ry*s,0,0,7);X.fill();
  const rot=2*PI*(S((t-1.5)/6.5)+S((t-19.6)/6.5)),co=Math.cos(rot),si=Math.sin(rot),r=.4*Math.min(box.w,box.h),cx=W/2,cy=box.y+box.h*.47,br=1+.007*Math.sin(2*PI*t/4.8),lift=-.003*P.h*s*(.5+.5*Math.sin(2*PI*t/4.8));
  const rr=Math.max(1.4,P.sp*.27);
  const A=new Map(),B=new Map(),add=(M,k,c,a,x,y,r)=>{let o=M.get(k);o||M.set(k,o={c,a,p:new Path2D()});o.p.moveTo(x+r,y);o.p.arc(x,y,r,0,7)};
  for(const d of drones){const q=(a,b)=>S(((t-a)/(b-a)-d.d)/(1-d.d)),x3=d.g.x*co+d.g.z*si,z=d.g.z*co-d.g.x*si,k=1.25/(1.6-z*.5),gx=cx+x3*r*k,gy=cy+d.g.y*r*k,gb=.35+.65*(z+1)/2;
   const tx=fx+(d.x-fx)*br,ty=fy+(d.y-fy)*br+lift;let x,y,a;
   if(t<4){const e=q(1.2,4);x=mix(d.lx,gx,e);y=mix(d.ly,gy,e);a=mix(.5*S((t-d.d*2.5)/.5),gb,e)}
   else if(t<19.3){const e=q(4.8,8.3);x=mix(gx,tx,e);y=mix(gy,ty,e);a=mix(gb,d.a,e)}
   else if(t<22.8){const e=q(19.3,22.8);x=mix(tx,gx,e);y=mix(ty,gy,e);a=mix(d.a,gb,e)}
   else{const e=q(22.8,26.2);x=mix(gx,d.lx,e);y=mix(gy,d.ly,e);a=mix(gb,.5,e)*(1-S(t-26))}
   const al=Math.round(cl(a)*8)/8;if(!al)continue;x+=.6*Math.sin(2*t+d.d*90);y+=.6*Math.cos(1.7*t+d.d*60);
   add(A,d.c+al,d.c,al,x,y,rr);add(B,d.m+al,d.m,al,x,y,rr*.58)}
  for(const M of[A,B])for(const o of M.values()){X.globalAlpha=o.a;X.fillStyle=o.c;X.fill(o.p)}}
 X.globalAlpha=1;X.drawImage(sky,0,0,W,H)}
let last=t0;function loop(now){const dt=Math.min(.05,(now-last)/1000),t=((now-t0)/1000)%27;last=now;
 if((next-=dt)<=0){const busy=t>6&&t<20;launch();if(busy&&R()<.4)launch();next=busy?.3+R()*.5:.9+R()*1.3}frame(t,dt);requestAnimationFrame(loop)}

/* ---------- interface ---------- */
function resize(){D=Math.min(2,devicePixelRatio);W=innerWidth;H=innerHeight;C.width=W*D;C.height=H*D;skyline();rockets=[];sparks=[];build()}
function load(src){const i=new Image();i.crossOrigin='anonymous';i.onload=()=>{try{img=i;analyze();build();$('hi').hidden=true;t0=performance.now()}catch(e){alert('That photo could not be read. Try another one.')}};i.onerror=()=>alert('That photo could not be opened.');i.src=src}
const file=f=>{if(f&&f.type.startsWith('image')){const r=new FileReader();r.onload=()=>load(r.result);r.readAsDataURL(f)}};
function save(){const keep=[rockets,sparks,flashes],was=on;rockets=[];sparks=[];flashes=[];on=false;
 if(box)for(let i=0;i<6;i++){const a=i/6*2*PI;burst(cl(W/2+Math.cos(a)*(box.w*.5+W*.14),30,W-30),cl(box.y+box.h/2+Math.sin(a)*box.h*.55,30,H*.8),true)}
 for(let i=0;i<10;i++)works(.055);frame(14,.001);const url=C.toDataURL();[rockets,sparks,flashes]=keep;on=was;Object.assign(document.createElement('a'),{href:url,download:(name||'my')+'-drone-show.png'}).click()}
const acts={photo:['u','M21 19V5c0-1.1-.9-2-2-2H5c-1.1 0-2 .9-2 2v14c0 1.1.9 2 2 2h14c1.1 0 2-.9 2-2zM8.5 13.5l2.5 3.01L14.5 12l4.5 6H5l3.5-4.5z',()=>$('file').click()],
 name:['n','M2.5 4v3h5v12h3V7h5V4h-13zm19 5h-9v3h3v7h3v-7h3V9z',()=>{const v=prompt('Name in drones (empty for none)',name);if(v!==null){name=localStorage.name=v.trim();build()}}],
 replay:['r','M12 5V1L7 6l5 5V7c3.31 0 6 2.69 6 6s-2.69 6-6 6-6-2.69-6-6H4c0 4.42 3.58 8 8 8s8-3.58 8-8-3.58-8-8-8z',()=>t0=performance.now()],
 save:['s','M19 9h-4V3H9v6H5l7 7 7-7zM5 18v2h14v-2H5z',save],
 sound:['m','',()=>{on=!on;localStorage.sound=on?1:'';if(on)audio();icon()}]};
for(const[k,[key,d,f]]of Object.entries(acts)){const b=document.createElement('button');b.id=k;b.title=b.ariaLabel=k;b.innerHTML=`<svg viewBox="0 0 24 24"><path d="${d}"/></svg>`;b.onclick=f;$('bar').append(b)}
const icon=()=>$('sound').querySelector('path').setAttribute('d',on?'M3 9v6h4l5 5V4L7 9H3zm13.5 3c0-1.77-1.02-3.29-2.5-4.03v8.05c1.48-.73 2.5-2.25 2.5-4.02zM14 3.23v2.06c2.89.86 5 3.54 5 6.71s-2.11 5.85-5 6.71v2.06c4.01-.91 7-4.49 7-8.77s-2.99-7.86-7-8.77z':'M4.27 3L3 4.27 7.73 9H3v6h4l5 5v-6.73l4.25 4.25c-.67.52-1.42.93-2.25 1.18v2.06c1.38-.31 2.63-.95 3.69-1.81L19.73 21 21 19.73l-9-9L4.27 3zM12 4L9.91 6.09 12 8.18V4z');icon();
let hide;const wake=()=>{$('bar').className='';clearTimeout(hide);hide=setTimeout(()=>$('bar').className='off',2800)};
['mousemove','pointerdown','keydown'].forEach(e=>addEventListener(e,wake));
addEventListener('keydown',e=>{if(e.target.tagName!='INPUT')Object.values(acts).find(a=>a[0]==e.key.toLowerCase())?.[2]()});
addEventListener('click',()=>{if(!on&&!AC&&localStorage.sound){on=true;audio();icon()}},{once:true});
C.onclick=()=>t0=performance.now()-4800;
addEventListener('dragover',e=>e.preventDefault());addEventListener('drop',e=>{e.preventDefault();file(e.dataTransfer.files[0])});
$('file').onchange=e=>file(e.target.files[0]);$('pick').onclick=()=>{name=$('nm').value.trim();localStorage.name=name;$('file').click()};
addEventListener('resize',resize);resize();wake();requestAnimationFrame(loop);
const src=Q.get('photo')||window.PHOTO_SRC;src?load(src):($('hi').hidden=false,$('nm').value=name);
