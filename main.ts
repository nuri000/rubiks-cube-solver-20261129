import*as fs from'node:fs';
const nw=()=>performance.now(),T0=nw(),V=Math.imul,mn=Math.min,H=0x9e3779b1,K=40320,W=2187,N1=64430,N2=2768,E=1<<17,GM=E-1,F='URFDLB',
I16=Int16Array,A=(n=40)=>new Uint8Array(n),B=n=>new Uint16Array(n),D=n=>new Int32Array(n),
hx=s=>[...s].map(c=>parseInt(c,16)),FC='0123 3740 0451 4765 1562 2673'.split(' ').map(hx),FE='0123 0b48 1859 4765 296a 3a7b'.split(' ').map(hx),
CF=[8,9,20,6,18,38,0,36,47,2,45,11,29,26,15,27,44,24,33,53,42,35,17,51],EF=[5,10,7,19,3,37,1,46,32,16,28,25,30,43,34,52,23,12,21,41,50,39,48,14],
CC='URF UFL ULB UBR DFR DLF DBL DRB'.split(' '),EC='UR UF UL UB DR DF DL DB FR FL BL BR'.split(' '),
mk=(c=A())=>{for(let i=0;i<12;i++){if(i<8)c[i]=i;c[16+i]=i;}return c;},
P=(a,b,o=A())=>{for(let i=0,f,x;i<12;i++){if(i<8){f=b[i];x=a[8+f]+b[8+i];o[i]=a[f];o[8+i]=x>2?x-3:x;}f=b[16+i];o[16+i]=a[16+f];o[28+i]=a[28+f]^b[28+i];}return o;},
iv=(a,o=A())=>{for(let i=0,p,x;i<12;i++){if(i<8){p=a[i];x=a[8+i];o[p]=i;o[8+p]=x?3-x:0;}p=a[16+i];o[16+p]=i;o[28+p]=a[28+i];}return o;},
iS=c=>c.every((v,i)=>v==(i<8?i:i>15&&i<28?i-16:0)),eq=(a,b)=>a.every((v,i)=>v==b[i]),
pr=s=>{let c=A(),i=0;for(;i<8;i++){let o=0,b=i*3,g=j=>s[CF[b+(o+j)%3]];while(!'UD'.includes(g(0)))o++;c[i]=CC.indexOf(g(0)+g(1)+g(2));c[8+i]=o;}for(i=0;i<12;i++){let a=s[EF[i*2]],b=s[EF[i*2+1]],j=EC.indexOf(a+b);c[16+i]=j<0?(c[28+i]=1,EC.indexOf(b+a)):j;}return c;},
M=[],G1=[0,1,2,4,7,9,10,11,13,16],mY=(p,e,o,k)=>{let c=A();c.set(hx(p));if(k)c.set(hx(k),8);c.set(hx(e),16);if(o)c.set(hx(o),28);return c;},
S=Array(16),SI=A(16),SM=A(256),SR=A(256);
for(let f=0;f<6;f++){let q=mk(),c=FC[f],e=FE[f];for(let i=0;i<4;i++){q[c[i]]=c[(i+3)&3];if(f%3)q[8+c[i]]=i&1?2:1;q[16+e[i]]=e[(i+3)&3];if(f%3==2)q[28+e[i]]=1;}let h=P(q,q);M.push(q,h,P(h,q));}
{
let sF=mY('54761032','6547210398ba'),sU=mY('30127456','30127456b89a','000000001111'),sL=mY('10325476','2103654798ba'),cF=mk(),a,b,c,i,j;
for(a=0;a<2;a++){let cU=cF;for(b=0;b<4;b++){let cL=cU;for(c=0;c<2;c++){S[(a<<3)|(b<<1)|c]=cL;cL=P(cL,sL);}cU=P(cU,sU);}cF=P(cF,sF);}
for(i=0;i<16;i++)for(j=0;j<16;j++){let p=P(S[i],S[j]),k=S.findIndex(x=>eq(x,p));SM[(i<<4)|j]=k;if(!k)SI[i]=j;}
for(i=0;i<16;i++)for(j=0;j<16;j++)SR[(i<<4)|j]=SM[(j<<4)|SI[i]];
}
const cS=(s,c,o=A())=>{let a=S[s],b=S[SI[s]],m=s&1,i=0,f,x;for(;i<12;i++){if(i<8){f=b[i];x=c[8+f];o[i]=a[c[f]];o[8+i]=m?x?3-x:0:x;}f=b[16+i];o[16+i]=a[16+c[16+f]];o[28+i]=a[28+c[16+f]]^c[28+f]^b[28+i];}return o;},
AC=[mk(),mY('03741265','80b492a61375','111111110000','21211212'),A()];
P(AC[1],AC[1],AC[2]);
const cA=(a,c)=>a?P(P(AC[a],c),AC[3-a]):c,SV=A(288),AV=A(54);
{let t=A(),f=c=>M.findIndex(x=>eq(x,c));for(let s=0;s<16;s++)for(let m=0;m<18;m++)SV[s*18+m]=f(cS(s,M[m],t));for(let a=0;a<3;a++)for(let m=0;m<18;m++)AV[a*18+m]=f(cA(a,M[m]));}
const mS=new I16(4096),C=(n,k)=>{let r=1,i=0;for(;i<k;i++)r=r*(n-i)/(i+1);return r;},
gX=(c,o,n,b)=>{let x=0,i=0;for(;i<n;i++)x=x*b+c[o+i];return x;},
sX=(c,o,n,b,x)=>{let p=0,i=n;for(;i--;){let v=x%b;c[o+i]=v;p+=v;x=(x/b)|0;}c[o+n]=(b-p%b)%b;},
gS=c=>{let s=0,k=4,i=11;for(;i>=0&&k;i--)if(c[16+i]>7)k--;else s+=C(i,k-1);return s;},
sS=(c,x)=>{let k=4,u=0,s=8,i=11;for(;i>=0;i--)if(k&&x>=C(i,k-1)){x-=C(i,k-1);c[16+i]=u++;}else if(k){c[16+i]=s++;k--;}else c[16+i]=u++;},
gP=(a,o,n)=>{let r=0,i=0;for(;i<n-1;i++){let c=0,v=a[o+i];for(let j=i+1;j<n;j++)if(a[o+j]<v)c++;r=(r+c)*(n-1-i);}return r;},
sP=(a,o,n,r,b=0)=>{let v=(1<<n)-1,f=n>4?5040:6;for(let i=0;i<n;i++){let q=(r/f)|0;r-=q*f;if(i<n-1)f=(f/(n-1-i))|0;for(let t=0,u=0;u<n;u++)if(v&(1<<u)){if(t==q){a[o+i]=b+u;v^=1<<u;break;}t++;}}},
fM=B(36864),tM=B(39366),sM=B(8910),U=B(K*18),cM=B(K*10),R=B(K*18),L2=[4,7,13,16].map(m=>R.subarray(m*K,(m+1)*K)),
eM=B(K*10),zM=A(240),T=B(W*16),cC=B(K*16),eC=B(K*16),zC=A(384),tD=A(W),
fR=D(1013760).fill(-1),fT=D(N1*18),fD=A(N1),b4=D(1<<10),b5=D(1<<13),b6=D(1<<16),b7=D(1<<19),l8=D((N1*W+31)>>>5),
pC=A(K*24),pE=A(K*24),pM=A(K),cR=D(K).fill(-1),cG=[0,1,2].map(()=>A((N2*W+1)>>1)),
VM=A(126),VL=A(7),Q=A(18),VS=A(2016),gK=new Float64Array(E),gV=A(E);
let uL=L2[0];
for(let m=0;m<18;m++)Q[m]=(m/3)|0;
for(let l=0;l<7;l++){let n=0;for(let m=0;m<18;m++){let f=Q[m];if(l<6&&(f==l||f==l-3))continue;VM[l*18+n++]=m;}VL[l]=n;for(let s=0;s<16;s++)for(let i=0;i<n;i++)VS[(s*7+l)*18+i]=SV[s*18+VM[l*18+i]];}
function init(){
let c=mk(),d=A(),i,j,m,s,u,v,h,t,b,sC=B(7920),sx=B(7920),fP=B(32768);
for(i=0;i<495;i++){sS(c,i);for(j=0,b=0;j<12;j++)if(c[16+j]>7)b|=1<<j;mS[b]=i;for(m=0;m<18;m++)sM[i*18+m]=gS(P(c,M[m],d));for(s=0;s<16;s++){cS(s,c,d);sC[i*16+s]=gS(d);sx[i*16+s]=gX(d,28,11,2);}}
c=mk();for(i=0;i<2048;i++){sX(c,28,11,2,i);for(m=0;m<18;m++)fM[i*18+m]=gX(P(c,M[m],d),28,11,2);for(s=0;s<16;s++)fP[i*16+s]=gX(cS(s,c,d),28,11,2)^sx[s];}
c=mk();for(i=0;i<W;i++){sX(c,8,7,3,i);for(m=0;m<18;m++)tM[i*18+m]=gX(P(c,M[m],d),8,7,3)<<4;for(s=0;s<16;s++)T[(i<<4)|s]=gX(cS(s,c,d),8,7,3);}
const b1=(w,mv,n)=>{w.fill(255);w[0]=0;let q=B(n);for(h=0,t=1;h<t;){u=q[h++];let x=w[u]+1;b=u*18;for(m=0;m<18;m++){v=mv[b+m]>>4;if(w[v]>254){w[v]=x;q[t++]=v;}}}},
ob=(n,r,q,w,fn)=>{for(let k=0,i=0;i<n;i++){if(r[i]+1)continue;q[k]=i;let sf=0;for(s=0;s<16;s++){let z=fn(i,s);if(z==i)sf|=1<<s;if(r[z]<0)r[z]=(k<<4)|SI[s];}w[k++]=sf;}};
b1(tD,tM,W);
let f0=D(N1),fS=B(N1);
ob(1013760,fR,f0,fS,(i,s)=>(sC[(i>>11)*16+s]<<11)|(fP[(i&2047)*16+s]^sx[(i>>11)*16+s]));
for(i=0;i<N1;i++){let r=f0[i],a=r>>11,e=r&2047;b=i*18;for(m=0;m<18;m++)fT[b+m]=fR[(sM[a*18+m]<<11)|fM[e*18+m]];}
b1(fD,fT,N1);
const mP=(i,d)=>{l8[i>>>5]|=1<<i;if(d<8){let x=V(i,H),m=(1<<x)|(1<<(x>>>5))|(1<<(x>>>10));b7[x>>>13]|=m;if(d<7){b6[x>>>16]|=m;if(d<6){b5[x>>>19]|=m;if(d<5)b4[x>>>22]|=m;}}}},
ng=[3,5,6,8,12,14,15,17],nx=D(12e5),sb=(fr,mR,mv,st,tb,fm)=>{
for(let dp=0;dp<mR;dp++){
let nd=dp+1,s0=dp<mR-1,mL=fm&&!dp?8:18,nl=0,ad=(a,e)=>{let ix=a*W+e;if(tb?tb[ix]<9:l8[ix>>>5]&(1<<ix))return 0;if(tb)tb[ix]=nd;else mP(ix,nd);if(s0)nx[nl++]=(a<<12)|e;return 1;};
for(let i=0;i<fr.length;i++){let q=fr[i],cb=(q>>>12)*18,o=(q&4095)*18;for(let j=0;j<mL;j++){let m=fm&&!dp?fm[j]:j,f=mv[cb+m],a=f>>4,e=T[tM[o+m]|(f&15)];if(ad(a,e)){let sf=st[a];if(sf-1)for(let k=1;k<16;k++)if(sf&(1<<k))ad(a,T[(e<<4)|k]);}}}
if(s0)fr=nx.slice(0,nl);
}
};
mP(0,0);sb([0],8,fT,fS,0,0);
let p8=A(8),q8=A(8),r8=(a,b,o)=>{for(let k=0;k<8;k++)q8[k]=a[b[o+k]];return gP(q8,0,8);},qC=(a,b,o)=>{for(let k=0;k<8;k++)q8[k]=a[o+p8[b[o+k]]];return gP(q8,0,8);};
for(i=0;i<K;i++){
sP(p8,0,8,i);let a=i*18,b=i*10,e=i*16;
for(m=0;m<18;m++){let x=M[m];U[a+m]=r8(p8,x,0);R[m*K+i]=r8(x,p8,0);}
for(j=0;j<10;j++){let g=G1[j];cM[b+j]=U[a+g];eM[b+j]=r8(p8,M[g],16);}
for(s=0;s<16;s++){let a0=S[s],b0=S[SI[s]];cC[e+s]=qC(a0,b0,0);eC[e+s]=qC(a0,b0,16);}
}
c=mk();for(i=0;i<24;i++){sP(c,24,4,i,8);for(j=0;j<10;j++)zM[i*10+j]=gP(P(c,M[G1[j]],d),24,4);for(s=0;s<16;s++)zC[i*16+s]=gP(cS(s,c,d),24,4);}
const b2=(tb,mv)=>{tb.fill(255);tb[0]=0;let q=D(K*24);for(h=0,t=1;h<t;){let st=q[h++],p=st>>>5,o=st&31,x=tb[p*24+o]+1,pb=p*10,ob=o*10;for(j=0;j<10;j++){let a=mv[pb+j],e=zM[ob+j],y=a*24+e;if(tb[y]>254){tb[y]=x;q[t++]=(a<<5)|e;}}}};
b2(pC,cM);b2(pE,eM);
for(i=0;i<K;i++){for(j=0,m=255,b=i*24;j<24;j++)if(pC[b+j]<m)m=pC[b+j];pM[i]=m;}
let c0=B(N2),cs=B(N2),c1=D(N2*18),tG=A(N2*W);
ob(K,cR,c0,cs,(i,s)=>cC[i*16+s]);
for(i=0;i<N2;i++){let a=c0[i]*18,e=i*18;for(m=0;m<18;m++)c1[e+m]=cR[U[a+m]];}
for(i=0;i<K;i++)cR[i]=(((cR[i]>>4)*W)<<4)|(cR[i]&15);
for(let k=2;k<5;k++){
tG.fill(9);let nl=0;for(i=0;i<N2;i++)if(pM[c0[i]]<=k){tG[i*W]=0;nx[nl++]=i<<12;}
sb(nx.slice(0,nl),k<4?7:6,c1,cs,tG,ng);
let tb=cG[k-2];for(i=0;i<tb.length;i++)tb[i]=tG[i<<1]|(tG[(i<<1)|1]<<4);
}
gh(gk(0,0,0)+1,0);
let fc=[0],fe=[0],nc=B(8192),ne=D(8192);
for(let d=0;d<7;d++){
let x=d+1,s0=d<6,nl=0;
for(i=0;i<fc.length;i++){let a=fc[i]*10,e0=fe[i],b=(e0>>5)*10,o=(e0&31)*10;for(j=0;j<10;j++){let cp=cM[a+j],ep=eM[b+j],sl=zM[o+j];if(gh(gk(cp,ep,sl)+1,x)&&s0){nc[nl]=cp;ne[nl++]=(ep<<5)|sl;}}}
if(s0){fc=nc.slice(0,nl);fe=ne.slice(0,nl);}
}
}
const gk=(c,e,s)=>{let a=c*16,b=e*16,d=s*16,r=1e15,m=K;for(let i=0;i<16;i++){let v=cC[a+i];if(v<=m){let k=(v*K+eC[b+i])*24+zC[d+i];if(v<m||k<r){m=v;r=k;}}}return r;},
gh=(k,d=-1)=>{let l=k>>>0,h=(V(l^((k/2**32)|0),H)^V(l>>>16,0x85ebca77))>>>0;h^=h>>>15;h=V(h,0x2c1b3c6d)>>>0;for(let i=(h^(h>>>12))&GM;;i=(i+1)&GM){let v=gK[i];if(v==k)return d<0?gV[i]:0;if(!v){if(d<0)return-1;gK[i]=k;gV[i]=d;return 1;}}},
gl=(c,e,s)=>gh(gk(c,e,s)+1),
g1=x=>{if(!x)return 0;if(!(l8[x>>>5]&(1<<x)))return 9;let h=V(x,H),m=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));return(b7[h>>>13]&m)-m?8:(b6[h>>>16]&m)-m?7:(b5[h>>>19]&m)-m?6:(b4[h>>>22]&m)-m?5:1;},
gr=(c,e,s,d)=>{let r=[];for(;d;d--)for(let j=0;j<10;j++){let a=cM[c*10+j],b=eM[e*10+j],o=zM[s*10+j];if(gl(a,b,o)==d-1){r.push(G1[j]);c=a;e=b;s=o;break;}}return r;},
sp=a=>{let s=[];for(let u of a){while(s.length){let p=s.at(-1),x=Q[p],y=Q[u];if(x==y){let q=(p%3+u%3+2)&3;s.pop();if(!q){u=-1;break;}u=x*3+q-1;}else if(s.length>1&&x%3==y%3&&Q[s.at(-2)]==y){let d=s.pop(),v=s.pop(),q=(v%3+u%3+2)&3;if(q)s.push(y*3+q-1);u=d;}else break;}if(u>=0)s.push(u);}return s;},
pp=A(24);let pn=0;
function p2(c,e,s,r,l,d,n){
if(r<8){let v=gl(c,e,s);return v>=0&&v<=r?[...pp.subarray(0,d),...gr(c,e,s,v)]:0;}
if(++pn>n||pC[c*24+s]>r||pE[e*24+s]>r)return 0;
let a=c*10,b=e*10,o=s*10;
for(let j=0;j<10;j++){let m=G1[j],f=Q[m];if(f==l||(l>=0&&f==l-3))continue;pp[d]=m;let x=p2(cM[a+j],eM[b+j],zM[o+j],r-1,f,d+1,n);if(x||pn>n)return x;}
return 0;
}
const s2=(c,e,s,m,l,n)=>{
if(m<0)return 0;let a=pC[c*24+s],b=pE[e*24+s];if(a>m||b>m)return 0;
let d=gl(c,e,s);if(d>=0)return d<=m?gr(c,e,s,d):0;if(m<8)return 0;
pn=0;for(let k=Math.max(8,a,b);k<=m;k++){let x=p2(c,e,s,k,l,0,n);if(x||pn>n)return x;}return 0;
},
um=(p,n,q,b,k,w)=>{let o=(w%3?3-w%3:0)*18,r=[...p.subarray(0,n),...q,...[...b.subarray(0,k)].reverse()].map(x=>AV[o+x]);return sp(w>2?r.reverse().map(x=>x-x%3+2-x%3):r);};
let Z,cV,cW=0,cB=0,cF=-1,Y=24,dm=0,dM=8,N=0,L=0,G=E,X=0;
const ce=()=>{G=N+E;if(nw()-T0>=55000){X=1;L=0;return 1;}return 0;},
tA=A(),tB=A(),pP=A(16),bR=A(8),J=A(320),bV=[0,1,2,3,4,5,6,7].map(i=>J.subarray(i*40,i*40+40));
function ch(n,p,l,m){
let b=cB,t=b+n,a=cF>=0?cF:t<9?3:t<11?11-t:0,k=mn(Z.l-1-t,7+a);if(k<0)return;
let u=(m&1)&&pM[p]<=k,q=(m&2)?uL[p]:0,v=(m&2)&&pM[q]<=k;if(!u&&!v)return;
let eS=cV,eD=tA,z=a?a<2?12:a<3?120:600:0;
for(let j=0;j<n;j++){let x=M[pP[j]];for(let i=16;i<28;i++)eD[i]=eS[16+x[i]];eS=eD;eD=eS==tA?tB:tA;}
const tr=(c,es,w)=>{let s=gP(es,24,4);if(pC[c*24+s]>k)return;let e=gP(es,16,8);if(pE[e*24+s]>k)return;let o=s2(c,e,s,k,n?l:-1,z);if(o){if(w>=0)bR[b-1]=w+2;let r=um(pP,n,o,bR,b,cW);if(r.length<Z.l){Z.b=r;Z.l=r.length;Y=Z.l-1-b;}if(w>=0)bR[b-1]=w;k=mn(Z.l-1-t,7+a);}};
if(u)tr(p,eS,-1);
if(v&&k>=0){let w=bR[b-1],y=M[w+1];for(let i=16;i<28;i++)eD[i]=y[16+eS[i]];tr(q,eD,w);}
}
const gg=(a,m)=>a<m?cG[a<2?0:a-2]:null,
cg=(g,p,t,r,m,l)=>{
let q,i;
if(m&1){q=cR[p];i=(q>>4)+T[t|SR[r|(q&15)]];if(((g[i>>1]>>((i&1)<<2))&15)>l){m&=2;if(!m)return 0;}}
if(m==2){q=cR[uL[p]];i=(q>>4)+T[t|SR[r|(q&15)]];if(((g[i>>1]>>((i&1)<<2))&15)>l)return 0;}
return m;
},
p0=(c,s,t,p,d,m)=>{let a=Y-d;if(a<0)return;if(a<5&&d>0&&d<=(a<4?7:6)){m=cg(cG[a<2?0:a-2],p,t<<4,s<<4,m,d);if(!m)return;}p1(c,s,t,p,d,6,0,m);};
function p1(c,s,t,p,r,l,d,m){
if(!r){if(!c&&!t)ch(d,p,l<6?l:-1,m);return;}
let a=Y-d-r;if(a<0)return;
let x=c*18,z=t*18,q=r-1,h=p*18,f=l*18,b=(s*7+l)*18,n=VL[l];
if(!q){N++;for(let i=0;i<n;i++){let v=VM[f+i];if(v%3==1||!(Q[v]%3))continue;let j=VS[b+i];if(tM[z+j]||fT[x+j]>>4)continue;pP[d]=v;ch(d+1,U[h+v],Q[v],m);if(d+1>Y)return;}return;}
if((N+=2)>L||(N>=G&&ce()))return;
let y=Y,k=s<<4;
if(q<6){
let g=gg(a,5);
for(let i=0;i<n;i++){
let j=VS[b+i],o=tM[z+j];if(tD[o>>4]>q)continue;
let u=fT[x+j],e=u>>4;if(fD[e]>q)continue;
let w=u&15,v=T[o|w];
if(q>3){let C0=V(e*W+v,H),D0=(1<<C0)|(1<<(C0>>>5))|(1<<(C0>>>10));if(((q==4?b4[C0>>>22]:b5[C0>>>19])&D0)-D0)continue;}
if(!e&&!v)continue;
let mv=VM[f+i],np=U[h+mv],nm=g?cg(g,np,o,k,m,q):m;if(!nm)continue;
pP[d]=mv;p1(e,SM[(w<<4)|s],v,np,q,Q[mv],d+1,nm);
if(N>L||d+r>Y)return;
if(Y-y){y=Y;g=gg(y-d-r,5);}
}
return;
}
if(q<8){
let mx=q==6?5:4,g=gg(a,mx);
for(let i=0;i<n;i++){
let j=VS[b+i],u=fT[x+j],e=u>>4;if(q==6&&fD[e]>6)continue;
let w=u&15,o=tM[z+j],v=T[o|w],C0=V(e*W+v,H),D0=(1<<C0)|(1<<(C0>>>5))|(1<<(C0>>>10));
if(((q==6?b6[C0>>>16]:b7[C0>>>13])&D0)-D0||(!e&&!v))continue;
let mv=VM[f+i],np=U[h+mv],nm=g?cg(g,np,o,k,m,q):m;if(!nm)continue;
pP[d]=mv;p1(e,SM[(w<<4)|s],v,np,q,Q[mv],d+1,nm);
if(N>L||d+r>Y)return;
if(Y-y){y=Y;g=gg(y-d-r,mx);}
}
return;
}
for(let i=0;i<n;i++){
let j=VS[b+i],u=fT[x+j],e=u>>4,w=u&15,v=T[tM[z+j]|w];
if(q==8&&!(l8[(e*W+v)>>>5]&(1<<(e*W+v))))continue;
if(!e&&!v)continue;
let mv=VM[f+i];pP[d]=mv;p1(e,SM[(w<<4)|s],v,U[h+mv],q,Q[mv],d+1,m);
if(N>L||d+r>Y)return;
}
}
const NW=[3,6,12,15],eP=A(12),cP=A(8),FB=B(12),TD=new I16(48);
for(let i=0;i<11;i++)FB[i]=1024>>i;
for(let s=0,p=729;s<7;s++,p/=3)for(let d=1;d<3;d++)for(let o=0;o<3;o++)TD[(d-1)*24+s*3+o]=((o+d)%3-o)*p;
function df(k,l,p){
if(N>L||dm>Y)return;
let s=k*40,d=s+40;
if(k+1==cB){
let b0=0,f0=0,t0=0,o=s+8;
for(let i=0;i<12;i++){let q=J[s+16+i];eP[q]=i;if(q>7)b0|=1<<i;if(i<11)f0=(f0<<1)|J[s+28+i];}
for(let i=0;i<8;i++){cP[J[s+i]]=i;if(i<7)t0=t0*3+J[o+i];}
for(let x=0;x<4;x++){
let m=NW[x],f=Q[m];if(l<6&&(f==l||f==l-3))continue;
N+=dM==7?1:2;if(N>=G&&ce())return;
let fe=FE[f],fc=FC[f],e0=eP[fe[0]],e1=eP[fe[1]],e2=eP[fe[2]],e3=eP[fe[3]],
bm=b0^(1<<e0)^(1<<e1)^(1<<e2)^(1<<e3),fl=x&1?f0^FB[e0]^FB[e1]^FB[e2]^FB[e3]:f0,
pk=fR[(mS[bm]<<11)|fl],cl=pk>>4,si=pk&15,c0=cP[fc[0]],c1=cP[fc[1]],c2=cP[fc[2]],c3=cP[fc[3]],
tw=t0+TD[c0*3+J[o+c0]]+TD[24+c1*3+J[o+c1]]+TD[c2*3+J[o+c2]]+TD[24+c3*3+J[o+c3]],ts=T[(tw<<4)|si],sd=dm;
if(dM==7){let h=V(cl*W+ts,H),b2=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));if((b7[h>>>13]&b2)-b2)continue;if((b6[h>>>16]&b2)-b2&&sd<7)sd=7;}
else if(dm<9){let h=g1(cl*W+ts);if(h>dM)continue;if(h>sd)sd=h;}
let ed=mn(dM,Y);if(sd>ed)continue;
let u=M[m];for(let i=0;i<12;i++)J[d+16+i]=u[16+J[s+16+i]];
bR[k]=m;cV=bV[k+1];uL=L2[x];let q=R[m*K+p];
for(let z=sd;z<=ed;z++){if(z>Y)break;p0(cl,si,ts,q,z,3);if(N>L)return;}
}
return;
}
for(let vo=l*18,n=VL[l],i=0;i<n;i++){let m=VM[vo+i];P(M[m],bV[k],bV[k+1]);bR[k]=m;df(k+1,Q[m],R[m*K+p]);if(N>L)return;}
}
const rs=(z,v,b,a,e,f=-1)=>{
Z=z;cW=v;cB=b;dm=a;dM=e;cF=f;Y=z.l-1-b;if(a>Y)return;
if(!b){let o=z.v[v];cV=o;let q=fR[(gS(o)<<11)|gX(o,28,11,2)],c=q>>4,s=q&15,t=T[(gX(o,8,7,3)<<4)|s],h=g1(c*W+t);if(h>e)return;let p=gP(o,0,8),x=h>a?h:a,y=mn(e,Y);for(let d=x;d<=y;d++){if(d>Y)break;p0(c,s,t,p,d,1);if(N>L)return;}return;}
J.set(z.v[v]);df(0,6,gP(z.v[v],0,8));
},
CP=[2e6,4e6,2e7,6e7,24e6],SH='00800990118022800aa0199033800bb11aa129911bb12aa1399144810cc11cc249923aa22bb255820dd21dd32cc366743bb34aa359930ee368831ee32dd33cc34bb35aa3',
TI=[60,90,110,120,35,60,95,105,25,52,85,95,20,45,78,92,0,0,35,65],
ev=(z,i,v,g)=>{let s=parseInt(SH.slice(i*4,i*4+4),16);L=mn(g,N+CP[s&15]);rs(z,v,s>>12,(s>>8)&15,(s>>4)&15);};
function sv(cs){
let a=cs.map(o=>{let v=iv(o);return{o,v:[o,cA(1,o),cA(2,o),v,cA(1,v),cA(2,v)],b:0,l:25};});
G=1e9;for(let z of a){if(iS(z.o)){z.b=[];z.l=0;continue;}L=N+3e5;for(let d=0;d<13&&!z.b;d++)for(let v=0;v<6&&!z.b;v++)rs(z,v,0,d,d,12);}
G=E;
for(let i=0;i<15&&!X;i++){if(i==10&&nw()-T0>=45500){X=1;break;}for(let z of a){if(X||z.l<=(i<10?14:15))continue;for(let v=0;v<6&&!X;v++)ev(z,i,v,1e9);}}
let B0=136e6,C0=(B0/6)|0,ns=D(a.length).fill(90),nc=C0;N=0;G=E;
while(N<B0&&!X){
if(N>=nc){while(N>=nc)nc+=C0;if(nw()-T0>=45500)break;}
let pk=-1,bp=-1e9;
for(let i=0;i<a.length;i++){let u=ns[i],l=a[i].l;if(u>=204||l<16)continue;let j=(u/6)|0;if(j>28&&l<18)continue;let p=TI[(j<21?0:j<24?4:j<27?8:j<29?12:16)+(l>18?3:l-16)]*100-u;if(p>bp){bp=p;pk=i;}}
if(pk<0)break;
let u=ns[pk]++;ev(a[pk],(u/6)|0,u%6,B0);
}
return a.map(s=>s.b||[]);
}
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
init();
const d0=fs.readdirSync(I).sort(),r0=sv(d0.map(d=>pr(fs.readFileSync(`${I}/${d}/cube.txt`,'utf8').trim())));
d0.map((d,i)=>{fs.mkdirSync(`${O}/${d}`,{recursive:true});fs.writeFileSync(`${O}/${d}/solution.txt`,r0[i].map(m=>F[Q[m]]+['','2',"'"][m%3]).join(' ')+'\n');});
