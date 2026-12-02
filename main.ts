import{mkdirSync as md,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join as jn}from'node:path';
const nw=()=>performance.now(),T0=nw(),im=Math.imul,mn=Math.min,H=0x9e3779b1,K=40320,W=2187,N1=64430,N2=2768,GM=131071,F='URFDLB';
const U8=Uint8Array,U16=Uint16Array,I16=Int16Array,I32=Int32Array,A=(n=40)=>new U8(n),B=n=>new U16(n),D=n=>new I32(n);
const FC=[[0,1,2,3],[3,7,4,0],[0,4,5,1],[4,7,6,5],[1,5,6,2],[2,6,7,3]],FE=[[0,1,2,3],[0,11,4,8],[1,8,5,9],[4,7,6,5],[2,9,6,10],[3,10,7,11]];
const CF=[8,9,20,6,18,38,0,36,47,2,45,11,29,26,15,27,44,24,33,53,42,35,17,51],EF=[5,10,7,19,3,37,1,46,32,16,28,25,30,43,34,52,23,12,21,41,50,39,48,14];
const CC='URF UFL ULB UBR DFR DLF DBL DRB'.split(' '),EC='UR UF UL UB DR DF DL DB FR FL BL BR'.split(' ');
const mk=(c=A())=>{for(let i=0;i<12;i++){if(i<8)c[i]=i;c[16+i]=i;}return c;};
const ml=(a,b,o=A())=>{let i=0,f,x;for(;i<8;i++){f=b[i];x=a[8+f]+b[8+i];o[i]=a[f];o[8+i]=x>2?x-3:x;}for(i=0;i<12;i++){f=b[16+i];o[16+i]=a[16+f];o[28+i]=a[28+f]^b[28+i];}return o;};
const iv=(a,o=A())=>{let i=0,p,x;for(;i<8;i++){p=a[i];x=a[8+i];o[p]=i;o[8+p]=x?3-x:0;}for(i=0;i<12;i++){p=a[16+i];o[16+p]=i;o[28+p]=a[28+i];}return o;};
const iS=c=>c.every((v,i)=>v==(i<8?i:i>15&&i<28?i-16:0)),eq=(a,b)=>a.every((v,i)=>v==b[i]);
const pr=s=>{let c=A(),i=0;for(;i<8;i++){let o=0,b=i*3;while(!'UD'.includes(s[CF[b+o]]))o++;c[i]=CC.indexOf(s[CF[b+o]]+s[CF[b+(o+1)%3]]+s[CF[b+(o+2)%3]]);c[8+i]=o;}for(i=0;i<12;i++){let a=s[EF[i*2]],b=s[EF[i*2+1]],j=EC.indexOf(a+b);c[16+i]=j<0?(c[28+i]=1,EC.indexOf(b+a)):j;}return c;};
const M=[],G1=[0,1,2,4,7,9,10,11,13,16],MG=new Int8Array(18).fill(-1);
for(let f=0;f<6;f++){let q=mk(),c=FC[f],e=FE[f];for(let i=0;i<4;i++){q[c[i]]=c[(i+3)&3];if(f%3)q[8+c[i]]=i&1?2:1;q[16+e[i]]=e[(i+3)&3];if(f%3==2)q[28+e[i]]=1;}let h=ml(q,q);M.push(q,h,ml(h,q));}
for(let i=0;i<10;i++)MG[G1[i]]=i;
const mY=(p,e,o,k)=>{let c=A();c.set(p);if(k)c.set(k,8);c.set(e,16);if(o)c.set(o,28);return c;};
const SC=Array(16),SI=A(16),SM=A(256),SR=A(256);
{
let sF=mY([5,4,7,6,1,0,3,2],[6,5,4,7,2,1,0,3,9,8,11,10]),sU=mY([3,0,1,2,7,4,5,6],[3,0,1,2,7,4,5,6,11,8,9,10],[0,0,0,0,0,0,0,0,1,1,1,1]),sL=mY([1,0,3,2,5,4,7,6],[2,1,0,3,6,5,4,7,9,8,11,10]);
let cF=mk(),a,b,c,i,j;
for(a=0;a<2;a++){let cU=cF;for(b=0;b<4;b++){let cL=cU;for(c=0;c<2;c++){SC[(a<<3)|(b<<1)|c]=cL;cL=ml(cL,sL);}cU=ml(cU,sU);}cF=ml(cF,sF);}
for(i=0;i<16;i++)for(j=0;j<16;j++){let p=ml(SC[i],SC[j]),k=SC.findIndex(x=>eq(x,p));SM[(i<<4)|j]=k;if(!k)SI[i]=j;}
for(i=0;i<16;i++)for(j=0;j<16;j++)SR[(i<<4)|j]=SM[(j<<4)|SI[i]];
}
const cS=(s,c,o=A())=>{let S=SC[s],Si=SC[SI[s]],m=s&1,i=0,f,x;for(;i<8;i++){f=Si[i];x=c[8+f];o[i]=S[c[f]];o[8+i]=m?x?3-x:0:x;}for(i=0;i<12;i++){f=Si[16+i];o[16+i]=S[16+c[16+f]];o[28+i]=S[28+c[16+f]]^c[28+f]^Si[28+i];}return o;};
const AC=[mk(),mY([0,3,7,4,1,2,6,5],[8,0,11,4,9,2,10,6,1,3,7,5],[1,1,1,1,1,1,1,1,0,0,0,0],[2,1,2,1,1,2,1,2]),A()];
ml(AC[1],AC[1],AC[2]);
const cA=(a,c)=>a?ml(ml(AC[a],c),AC[3-a]):c,SV=A(288),AV=A(54);
{let t=A(),fM=c=>M.findIndex(x=>eq(x,c));for(let s=0;s<16;s++)for(let m=0;m<18;m++)SV[s*18+m]=fM(cS(s,M[m],t));for(let a=0;a<3;a++)for(let m=0;m<18;m++)AV[a*18+m]=fM(cA(a,M[m]));}
const Ck=D(65),mS=new I16(4096).fill(-1);
for(let n=0;n<13;n++){Ck[n*5]=1;for(let k=1;k<5&&k<=n;k++)Ck[n*5+k]=Ck[(n-1)*5+k-1]+Ck[(n-1)*5+k];}
const gF=c=>{let x=0,i=0;for(;i<11;i++)x=(x<<1)|c[28+i];return x;};
const sF=(c,x)=>{let p=0,i=10;for(;i>=0;i--){let b=x&1;c[28+i]=b;p^=b;x>>=1;}c[39]=p;};
const gT=c=>{let x=0,i=0;for(;i<7;i++)x=x*3+c[8+i];return x;};
const sT=(c,x)=>{let p=0,i=6;for(;i>=0;i--){let o=x%3;c[8+i]=o;p+=o;x=(x/3)|0;}c[15]=(3-p%3)%3;};
const gS=c=>{let s=0,k=4,i=11;for(;i>=0&&k;i--)if(c[16+i]>7)k--;else s+=Ck[i*5+k-1];return s;};
const sS=(c,x)=>{let k=4,u=0,s=8,i=11;for(;i>=0;i--)if(k&&x>=Ck[i*5+k-1]){x-=Ck[i*5+k-1];c[16+i]=u++;}else if(k){c[16+i]=s++;k--;}else c[16+i]=u++;};
const gP=(a,o,n)=>{let r=0,i=0;for(;i<n-1;i++){let c=0,v=a[o+i];for(let j=i+1;j<n;j++)if(a[o+j]<v)c++;r=(r+c)*(n-1-i);}return r;};
const sP=(a,o,n,r,b=0)=>{let av=(1<<n)-1,fc=n>4?5040:6;for(let i=0;i<n;i++){let q=(r/fc)|0;r-=q*fc;if(i<n-1)fc=(fc/(n-1-i))|0;let c=0;for(let v=0;v<n;v++)if(av&(1<<v)){if(c==q){a[o+i]=b+v;av^=1<<v;break;}c++;}}};
const fM=B(36864),tM=B(39366),sM=B(8910),c8=B(K*18),cM=B(K*10),cL=B(K*18),L2=[4,7,13,16].map(m=>cL.subarray(m*K,(m+1)*K));
let uL=L2[0];
const eM=B(K*10),zM=A(240),tC=B(W*16),cC=B(K*16),eC=B(K*16),zC=A(384),tD=A(W).fill(255);
const fR=D(1013760).fill(-1),fT=D(N1*18),fD=A(N1).fill(255),b4=D(1<<10),b5=D(1<<13),b6=D(1<<16),b7=D(1<<19),l8=D((N1*W+31)>>>5);
const pC=A(K*24),pE=A(K*24),pM=A(K).fill(255),cR=D(K).fill(-1),cG=[0,1,2].map(()=>A((N2*W+1)>>1));
const VM=A(126),VL=A(7),NG=A(56),NL=A(7),MF=A(18),VS=A(2016),NS=A(896),gK=new Float64Array(1<<17),gV=A(1<<17);
for(let m=0;m<18;m++)MF[m]=(m/3)|0;
for(let l=0;l<7;l++){let n1=0,n2=0;for(let m=0;m<18;m++){let f=MF[m];if(l<6&&(f==l||f==l-3))continue;VM[l*18+n1++]=m;if(MG[m]<0)NG[l*8+n2++]=m;}VL[l]=n1;NL[l]=n2;for(let s=0;s<16;s++){for(let i=0;i<n1;i++)VS[(s*7+l)*18+i]=SV[s*18+VM[l*18+i]];for(let i=0;i<n2;i++)NS[(s*7+l)*8+i]=SV[s*18+NG[l*8+i]];}}
function init(){
let c=mk(),d=A(),i,j,m,s,u,v,h,t,b;
for(i=0;i<2048;i++){sF(c,i);for(m=0;m<18;m++)fM[i*18+m]=gF(ml(c,M[m],d));}
c=mk();for(i=0;i<W;i++){sT(c,i);for(m=0;m<18;m++)tM[i*18+m]=gT(ml(c,M[m],d))<<4;for(s=0;s<16;s++)tC[(i<<4)|s]=gT(cS(s,c,d));}
let slC=B(7920),slX=B(7920),flP=B(32768);
c=mk();for(i=0;i<495;i++){sS(c,i);for(j=0,b=0;j<12;j++)if(c[16+j]>7)b|=1<<j;mS[b]=i;for(m=0;m<18;m++)sM[i*18+m]=gS(ml(c,M[m],d));for(s=0;s<16;s++){cS(s,c,d);slC[i*16+s]=gS(d);slX[i*16+s]=gF(d);}}
c=mk();for(i=0;i<2048;i++){sF(c,i);for(s=0;s<16;s++)flP[i*16+s]=gF(cS(s,c,d))^slX[s];}
const b1=(ds,mv,n)=>{ds[0]=0;let q=B(n);for(h=0,t=1;h<t;){u=q[h++];let nd=ds[u]+1;b=u*18;for(m=0;m<18;m++){v=mv[b+m]>>4;if(ds[v]>254){ds[v]=nd;q[t++]=v;}}}};
b1(tD,tM,W);
let fsTR=D(N1),fsS=B(N1),cls=0;
for(i=0;i<1013760;i++){if(fR[i]+1)continue;fsTR[cls]=i;let sl=i>>11,fl=i&2047,sf=0;for(s=0;s<16;s++){let nr=(slC[sl*16+s]<<11)|(flP[fl*16+s]^slX[sl*16+s]);if(nr==i)sf|=1<<s;if(fR[nr]<0)fR[nr]=(cls<<4)|SI[s];}fsS[cls++]=sf;}
for(i=0;i<N1;i++){let r=fsTR[i],sl=r>>11,fl=r&2047;b=i*18;for(m=0;m<18;m++)fT[b+m]=fR[(sM[sl*18+m]<<11)|fM[fl*18+m]];}
b1(fD,fT,N1);
const mP=(ix,dp)=>{l8[ix>>>5]|=1<<ix;if(dp<8){let x=im(ix,H),bm=(1<<x)|(1<<(x>>>5))|(1<<(x>>>10));b7[x>>>13]|=bm;if(dp<7){b6[x>>>16]|=bm;if(dp<6){b5[x>>>19]|=bm;if(dp<5)b4[x>>>22]|=bm;}}}};
const A18=[...Array(18).keys()],NG1=[3,5,6,8,12,14,15,17],nx=D(12e5);
const sBfs=(fr,mR,mvT,sfT,tb,fm)=>{
for(let dp=0;dp<mR;dp++){
let nd=dp+1,s0=dp<mR-1,mvs=dp||!fm?A18:fm,mL=mvs.length,nL=0;
for(let i=0;i<fr.length;i++){let st=fr[i],cb=(st>>>12)*18,t0=(st&4095)*18;for(let j=0;j<mL;j++){let m=mvs[j],nF=mvT[cb+m],nC=nF>>4,nT=tC[tM[t0+m]|(nF&15)],nB=nC*W,ix=nB+nT;if(tb?tb[ix]>8:!(l8[ix>>>5]&(1<<ix))){if(tb)tb[ix]=nd;else mP(ix,nd);if(s0)nx[nL++]=(nC<<12)|nT;let sf=sfT[nC];if(sf-1)for(let k=1;k<16;k++)if(sf&(1<<k)){let sT=tC[(nT<<4)|k],sI=nB+sT;if(tb?tb[sI]>8:!(l8[sI>>>5]&(1<<sI))){if(tb)tb[sI]=nd;else mP(sI,nd);if(s0)nx[nL++]=(nC<<12)|sT;}}}}}
if(s0)fr=nx.slice(0,nL);
}
};
mP(0,0);sBfs(new I32([0]),8,fT,fsS,0,0);
let p8=A(8),q8=A(8);
for(i=0;i<K;i++){
sP(p8,0,8,i);let m18=i*18,mb=i*10,sb=i*16,k;
for(m=0;m<18;m++){let Mm=M[m];for(k=0;k<8;k++)q8[k]=p8[Mm[k]];c8[m18+m]=gP(q8,0,8);for(k=0;k<8;k++)q8[k]=Mm[p8[k]];cL[m*K+i]=gP(q8,0,8);}
for(j=0;j<10;j++){let Mm=M[G1[j]];cM[mb+j]=c8[m18+G1[j]];for(k=0;k<8;k++)q8[k]=p8[Mm[16+k]];eM[mb+j]=gP(q8,0,8);}
for(s=0;s<16;s++){let S=SC[s],Si=SC[SI[s]];for(k=0;k<8;k++)q8[k]=S[p8[Si[k]]];cC[sb+s]=gP(q8,0,8);for(k=0;k<8;k++)q8[k]=S[16+p8[Si[16+k]]];eC[sb+s]=gP(q8,0,8);}
}
c=mk();for(i=0;i<24;i++){sP(c,24,4,i,8);for(j=0;j<10;j++)zM[i*10+j]=gP(ml(c,M[G1[j]],d),24,4);for(s=0;s<16;s++)zC[i*16+s]=gP(cS(s,c,d),24,4);}
const b2=(tb,mv)=>{tb.fill(255);tb[0]=0;let q=D(K*24);for(h=0,t=1;h<t;){let st=q[h++],p=st>>>5,sl=st&31,ds=tb[p*24+sl]+1,pb=p*10,sb=sl*10;for(j=0;j<10;j++){let np=mv[pb+j],ns=zM[sb+j],nst=np*24+ns;if(tb[nst]>254){tb[nst]=ds;q[t++]=(np<<5)|ns;}}}};
b2(pC,cM);b2(pE,eM);
for(i=0;i<K;i++){for(j=0,m=255,b=i*24;j<24;j++)if(pC[b+j]<m)m=pC[b+j];pM[i]=m;}
let cpTR=B(N2),cpS=B(N2),nCp=0;
for(i=0;i<K;i++){if(cR[i]+1)continue;cpTR[nCp]=i;let sf=0;b=i*16;for(s=0;s<16;s++){let nc=cC[b+s];if(nc==i)sf|=1<<s;if(cR[nc]<0)cR[nc]=(nCp<<4)|SI[s];}cpS[nCp++]=sf;}
let cpSM=D(N2*18),tmpG=A(N2*W);
for(i=0;i<N2;i++){let mb=cpTR[i]*18,sb=i*18;for(m=0;m<18;m++)cpSM[sb+m]=cR[c8[mb+m]];}
for(i=0;i<K;i++)cR[i]=(((cR[i]>>4)*W)<<4)|(cR[i]&15);
for(let k=2;k<5;k++){
tmpG.fill(9);let nL=0;for(i=0;i<N2;i++)if(pM[cpTR[i]]<=k){tmpG[i*W]=0;nx[nL++]=i<<12;}
sBfs(nx.slice(0,nL),k<4?7:6,cpSM,cpS,tmpG,NG1);
let tb=cG[k-2];for(i=0;i<tb.length;i++)tb[i]=tmpG[i<<1]|(tmpG[(i<<1)|1]<<4);
}
gH(gK0(0,0,0)+1,0);
let fC=new U16([0]),fE=new I32([0]),nC=B(8192),nE=D(8192);
for(let dp=0;dp<7;dp++){
let nd=dp+1,s0=dp<6,nL=0;
for(i=0;i<fC.length;i++){let cb=fC[i]*10,e0=fE[i],eb=(e0>>5)*10,sb=(e0&31)*10;for(j=0;j<10;j++){let cp=cM[cb+j],ep=eM[eb+j],sl=zM[sb+j];if(gH(gK0(cp,ep,sl)+1,nd)&&s0){nC[nL]=cp;nE[nL++]=(ep<<5)|sl;}}}
if(s0){fC=nC.slice(0,nL);fE=nE.slice(0,nL);}
}
}
const gK0=(cp,ep,sl)=>{let cb=cp*16,eb=ep*16,sb=sl*16,bs=1e15,mC=K;for(let s=0;s<16;s++){let v=cC[cb+s];if(v<=mC){let k=(v*K+eC[eb+s])*24+zC[sb+s];if(v<mC||k<bs){mC=v;bs=k;}}}return bs;};
const hK=k=>{let l=k%4294967296,h=(im(l^((k/4294967296)|0),H)^im(l>>>16,0x85ebca77))>>>0;h^=h>>>15;h=im(h,0x2c1b3c6d)>>>0;return(h^(h>>>12))&GM;};
const gH=(k,dp=-1)=>{let i=hK(k);for(;;){let v=gK[i];if(v==k)return dp<0?gV[i]:0;if(!v){if(dp<0)return-1;gK[i]=k;gV[i]=dp;return 1;}i=(i+1)&GM;}};
const gL=(cp,ep,sl)=>gH(gK0(cp,ep,sl)+1);
const g1=ix=>{if(!ix)return 0;if(!(l8[ix>>>5]&(1<<ix)))return 9;let h=im(ix,H),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));return(b7[h>>>13]&bm)-bm?8:(b6[h>>>16]&bm)-bm?7:(b5[h>>>19]&bm)-bm?6:(b4[h>>>22]&bm)-bm?5:1;};
const gR=(cp,ep,sl,dp)=>{let mv=[];for(let d=dp;d;d--)for(let j=0;j<10;j++){let nc=cM[cp*10+j],ne=eM[ep*10+j],ns=zM[sl*10+j];if(gL(nc,ne,ns)==d-1){mv.push(G1[j]);cp=nc;ep=ne;sl=ns;break;}}return mv;};
const mN=m=>F[(m/3)|0]+['','2',"'"][m%3],iM=m=>m-m%3+2-m%3;
const sp=ms=>{
let st=[];
for(let u of ms){
while(st.length){let p=st.at(-1),f1=MF[p],f2=MF[u];if(f1==f2){let q=(p%3+u%3+2)&3;st.pop();if(!q){u=-1;break;}u=f1*3+q-1;}else if(st.length>1&&(f1-f2==3||f2-f1==3)&&MF[st.at(-2)]==f2){let md=st.pop(),pp=st.pop(),q=(pp%3+u%3+2)&3;if(q)st.push(f2*3+q-1);u=md;}else break;}
if(u>=0)st.push(u);
}
return st;
};
const p2P=A(24);let p2N=0;
function p2D(cp,ep,sl,r,lf,dp,mN0){
if(r<8){let d=gL(cp,ep,sl);return d>=0&&d<=r?[...p2P.subarray(0,dp),...gR(cp,ep,sl,d)]:0;}
if(++p2N>mN0||pC[cp*24+sl]>r||pE[ep*24+sl]>r)return 0;
let cb=cp*10,eb=ep*10,sb=sl*10;
for(let j=0;j<10;j++){let m=G1[j],f=MF[m];if(f==lf||(lf>=0&&f==lf-3))continue;p2P[dp]=m;let x=p2D(cM[cb+j],eM[eb+j],zM[sb+j],r-1,f,dp+1,mN0);if(x||p2N>mN0)return x;}
return 0;
}
const s2=(cp,ep,sl,mD,lf,mN0)=>{
if(mD<0)return 0;let h1=pC[cp*24+sl],h2=pE[ep*24+sl];if(h1>mD||h2>mD)return 0;
let d0=gL(cp,ep,sl);if(d0>=0)return d0<=mD?gR(cp,ep,sl,d0):0;if(mD<8)return 0;
p2N=0;for(let lm=Math.max(8,h1,h2);lm<=mD;lm++){let x=p2D(cp,ep,sl,lm,lf,0,mN0);if(x||p2N>mN0)return x;}return 0;
};
const um=(p,n,q,b,bl,w)=>{let aO=(w%3?3-w%3:0)*18,r=[...p.subarray(0,n),...q,...[...b.subarray(0,bl)].reverse()].map(x=>AV[aO+x]);return sp(w>2?r.reverse().map(iM):r);};
let st0,cV,cW=0,cB=0,cF=-1,cD=24,dm=0,dM=8,gN=0,gL0=0,gC=131072,gA=0;
const cE=()=>{gC=gN+131072;if(nw()-T0>=55000){gA=1;gL0=0;return 1;}return 0;};
const rc=(st,s)=>{if(s.length<st.l){st.b=s;st.l=s.length;cD=st.l-1-cB;}};
const tA=A(),tB=A(),t2=A(),pP=A(16),bR=A(8),bS=A(320),bV=[0,1,2,3,4,5,6,7].map(i=>bS.subarray(i*40,i*40+40));
function ch(n,cp1,lf,tm){
let bl=cB,tt=bl+n,ap=cF>=0?cF:tt<9?3:tt<11?11-tt:0,mD=mn(st0.l-1-tt,7+ap);if(mD<0)return;
let ok1=(tm&1)&&pM[cp1]<=mD,cp2=(tm&2)?uL[cp1]:0,ok2=(tm&2)&&pM[cp2]<=mD;if(!ok1&&!ok2)return;
let eS=cV,eD=tA,pL=ap?ap<2?12:ap<3?120:600:0;
for(let k=0;k<n;k++){let Mm=M[pP[k]];for(let i=16;i<28;i++)eD[i]=eS[16+Mm[i]];eS=eD;eD=eS==tA?tB:tA;}
const tr=(cp,es,b0)=>{let sl=gP(es,24,4);if(pC[cp*24+sl]>mD)return;let ep=gP(es,16,8);if(pE[ep*24+sl]>mD)return;let q=s2(cp,ep,sl,mD,n?lf:-1,pL);if(q){if(b0>=0)bR[bl-1]=b0+2;rc(st0,um(pP,n,q,bR,bl,cW));if(b0>=0)bR[bl-1]=b0;mD=mn(st0.l-1-tt,7+ap);}};
if(ok1)tr(cp1,eS,-1);
if(ok2&&mD>=0){let b0=bR[bl-1],M2=M[b0+1];for(let i=16;i<28;i++)t2[i]=M2[16+eS[i]];tr(cp2,t2,b0);}
}
const cg=(g,cp,tw,rB,tm,lm)=>{
if(tm&1){let q=cR[cp],i=(q>>4)+tC[tw|SR[rB|(q&15)]];if(((g[i>>1]>>((i&1)<<2))&15)>lm){tm&=2;if(!tm)return 0;}}
if(tm==2){let q=cR[uL[cp]],i=(q>>4)+tC[tw|SR[rB|(q&15)]];if(((g[i>>1]>>((i&1)<<2))&15)>lm)return 0;}
return tm;
};
const p1R=(cl,si,tw,cp,d1,tm)=>{let mD=cD-d1;if(mD<0)return;if(mD<5&&d1>0&&d1<=(mD<4?7:6)){tm=cg(cG[mD<2?0:mD-2],cp,tw<<4,si<<4,tm,d1);if(!tm)return;}p1(cl,si,tw,cp,d1,6,0,tm);};
function p1(fC,fS,tw,cp,r,lf,dp,tm){
if(!r){if(!fC&&!tw)ch(dp,cp,lf<6?lf:-1,tm);return;}
let mD=cD-dp-r;if(mD<0)return;
let fB=fC*18,tB=tw*18,r1=r-1;
if(!r1){gN++;let cB0=cp*18,vO=lf*8,sO=(fS*7+lf)*8,vL=NL[lf];for(let i=0;i<vL;i++){let sm=NS[sO+i];if(tM[tB+sm]||fT[fB+sm]>>4)continue;let m=NG[vO+i];pP[dp]=m;ch(dp+1,c8[cB0+m],MF[m],tm);if(dp+1>cD)return;}return;}
if((gN+=2)>gL0||(gN>=gC&&cE()))return;
let cB0=cp*18,vO=lf*18,sO=(fS*7+lf)*18,vL=VL[lf],sM0=cD,rB=fS<<4;
if(r1<6){
let g=mD<5?cG[mD<2?0:mD-2]:null;
for(let i=0;i<vL;i++){
let sm=VS[sO+i],nT0=tM[tB+sm];if(tD[nT0>>4]>r1)continue;
let nF=fT[fB+sm],nC=nF>>4;if(fD[nC]>r1)continue;
let ds=nF&15,nT=tC[nT0|ds];
if(r1>3){let h=im(nC*W+nT,H),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));if(((r1==4?b4[h>>>22]:b5[h>>>19])&bm)-bm)continue;}
if(!nC&&!nT)continue;
let m=VM[vO+i],nc=c8[cB0+m],nt=tm;
if(g){if(nt&1){let q=cR[nc],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>r1){nt&=2;if(!nt)continue;}}if(nt==2){let q=cR[uL[nc]],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>r1)continue;}}
pP[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,nc,r1,MF[m],dp+1,nt);
if(gN>gL0||dp+r>cD)return;
if(cD-sM0){sM0=cD;mD=sM0-dp-r;g=mD<5?cG[mD<2?0:mD-2]:null;}
}
return;
}
if(r1==6){
let g=mD<5?cG[mD<2?0:mD-2]:null;
for(let i=0;i<vL;i++){
let sm=VS[sO+i],nF=fT[fB+sm],nC=nF>>4;if(fD[nC]>6)continue;
let ds=nF&15,nT0=tM[tB+sm],nT=tC[nT0|ds],h=im(nC*W+nT,H),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));
if((b6[h>>>16]&bm)-bm||(!nC&&!nT))continue;
let m=VM[vO+i],nc=c8[cB0+m],nt=tm;
if(g){if(nt&1){let q=cR[nc],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>6){nt&=2;if(!nt)continue;}}if(nt==2){let q=cR[uL[nc]],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>6)continue;}}
pP[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,nc,6,MF[m],dp+1,nt);
if(gN>gL0||dp+7>cD)return;
if(cD-sM0){sM0=cD;mD=sM0-dp-7;g=mD<5?cG[mD<2?0:mD-2]:null;}
}
return;
}
if(r1==7){
let g=mD<4?cG[mD<2?0:mD-2]:null;
for(let i=0;i<vL;i++){
let sm=VS[sO+i],nF=fT[fB+sm],nC=nF>>4,ds=nF&15,nT0=tM[tB+sm],nT=tC[nT0|ds],h=im(nC*W+nT,H),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));
if((b7[h>>>13]&bm)-bm||(!nC&&!nT))continue;
let m=VM[vO+i],nc=c8[cB0+m],nt=tm;
if(g){if(nt&1){let q=cR[nc],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>7){nt&=2;if(!nt)continue;}}if(nt==2){let q=cR[uL[nc]],j=(q>>4)+tC[nT0|SR[rB|(q&15)]];if(((g[j>>1]>>((j&1)<<2))&15)>7)continue;}}
pP[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,nc,7,MF[m],dp+1,nt);
if(gN>gL0||dp+8>cD)return;
if(cD-sM0){sM0=cD;mD=sM0-dp-8;g=mD<4?cG[mD<2?0:mD-2]:null;}
}
return;
}
for(let i=0;i<vL;i++){
let sm=VS[sO+i],nF=fT[fB+sm],nC=nF>>4,ds=nF&15,nT=tC[tM[tB+sm]|ds];
if(r1==8&&!(l8[(nC*W+nT)>>>5]&(1<<(nC*W+nT))))continue;
if(!nC&&!nT)continue;
let m=VM[vO+i];pP[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,c8[cB0+m],r1,MF[m],dp+1,tm);
if(gN>gL0||dp+r>cD)return;
}
}
const NW=[3,6,12,15],eP=A(12),cP=A(8),FB=B(12),TD=new I16(48);
for(let i=0;i<11;i++)FB[i]=1024>>i;
for(let s=0,p=729;s<7;s++,p/=3)for(let d=1;d<3;d++)for(let o=0;o<3;o++)TD[(d-1)*24+s*3+o]=((o+d)%3-o)*p;
function df(bC,lf,cp){
if(gN>gL0||dm>cD)return;
let s=bC*40,d=s+40;
if(bC+1==cB){
let bm0=0,fl0=0,tw0=0;
for(let i=0;i<12;i++){let p=bS[s+16+i];eP[p]=i;if(p>7)bm0|=1<<i;if(i<11)fl0=(fl0<<1)|bS[s+28+i];}
for(let i=0;i<8;i++){cP[bS[s+i]]=i;if(i<7)tw0=tw0*3+bS[s+8+i];}
for(let ix=0;ix<4;ix++){
let m=NW[ix],f=MF[m];if(lf<6&&(f==lf||f==lf-3))continue;
gN+=dM==7?1:2;if(gN>=gC&&cE())return;
let fe=FE[f],fc=FC[f],e0=eP[fe[0]],e1=eP[fe[1]],e2=eP[fe[2]],e3=eP[fe[3]];
let bm=bm0^(1<<e0)^(1<<e1)^(1<<e2)^(1<<e3),fl=ix&1?fl0^FB[e0]^FB[e1]^FB[e2]^FB[e3]:fl0;
let pk=fR[(mS[bm]<<11)|fl],cl=pk>>4,si=pk&15,c0=cP[fc[0]],c1=cP[fc[1]],c2=cP[fc[2]],c3=cP[fc[3]];
let tw=tw0+TD[c0*3+bS[s+8+c0]]+TD[24+c1*3+bS[s+8+c1]]+TD[c2*3+bS[s+8+c2]]+TD[24+c3*3+bS[s+8+c3]],twS=tC[(tw<<4)|si],sD=dm;
if(dM==7){let h=im(cl*W+twS,H),bm2=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));if((b7[h>>>13]&bm2)-bm2)continue;if((b6[h>>>16]&bm2)-bm2&&sD<7)sD=7;}
else if(dm<9){let h=g1(cl*W+twS);if(h>dM)continue;if(h>sD)sD=h;}
let eD=mn(dM,cD);if(sD>eD)continue;
let Mm=M[m];for(let i=0;i<12;i++)bS[d+16+i]=Mm[16+bS[s+16+i]];
bR[bC]=m;cV=bV[bC+1];uL=L2[ix];let cp0=cL[m*K+cp];
for(let d1=sD;d1<=eD;d1++){if(d1>cD)break;p1R(cl,si,twS,cp0,d1,3);if(gN>gL0)return;}
}
return;
}
let vO=lf*18,vL=VL[lf];
for(let i=0;i<vL;i++){let m=VM[vO+i];ml(M[m],bV[bC],bV[bC+1]);bR[bC]=m;df(bC+1,MF[m],cL[m*K+cp]);if(gN>gL0)return;}
}
const rS=(st,v,bT,d1m,d1M,fp=-1)=>{
st0=st;cW=v;cB=bT;dm=d1m;dM=d1M;cF=fp;cD=st.l-1-bT;if(d1m>cD)return;
if(!bT){let V=st.v[v];cV=V;let pk=fR[(gS(V)<<11)|gF(V)],cl=pk>>4,si=pk&15,twS=tC[(gT(V)<<4)|si],h=g1(cl*W+twS);if(h>d1M)return;let cp0=gP(V,0,8),sD=h>d1m?h:d1m,eD=mn(d1M,cD);for(let d1=sD;d1<=eD;d1++){if(d1>cD)break;p1R(cl,si,twS,cp0,d1,1);if(gN>gL0)return;}return;}
bS.set(st.v[v]);df(0,6,gP(st.v[v],0,8));
};
const CP=[2e6,4e6,2e7,6e7,24e6],SH='00800990118022800aa0199033800bb11aa129911bb12aa1399144810cc11cc249923aa22bb255820dd21dd32cc366743bb34aa359930ee368831ee32dd33cc34bb35aa3';
const TI=[60,90,110,120,35,60,95,105,25,52,85,95,20,45,78,92,0,0,35,65];
const eV=(st,si,v,gM)=>{let s=parseInt(SH.slice(si*4,si*4+4),16);gL0=mn(gM,gN+CP[s&15]);rS(st,v,s>>12,(s>>8)&15,(s>>4)&15);};
function sv(cs){
let sts=cs.map(o=>{let v=iv(o);return{o,v:[o,cA(1,o),cA(2,o),v,cA(1,v),cA(2,v)],b:0,l:25};});
gC=0x3fffffff;for(let st of sts){if(iS(st.o)){st.b=[];st.l=0;continue;}gL0=gN+3e5;for(let d1=0;d1<13&&!st.b;d1++)for(let v=0;v<6&&!st.b;v++)rS(st,v,0,d1,d1,12);}
gC=131072;
for(let si=0;si<15&&!gA;si++){if(si==10&&nw()-T0>=45500){gA=1;break;}for(let st of sts){if(gA||st.l<=(si<10?14:15))continue;for(let v=0;v<6&&!gA;v++)eV(st,si,v,0x3fffffff);}}
let BD=136e6,CS=(BD/6)|0,nS=D(sts.length).fill(90),nC=CS;gN=0;gC=131072;
while(gN<BD&&!gA){
if(gN>=nC){while(gN>=nC)nC+=CS;if(nw()-T0>=45500)break;}
let pk=-1,bP=-1e9;
for(let i=0;i<sts.length;i++){let ns=nS[i],ln=sts[i].l;if(ns>=204||ln<16)continue;let si=(ns/6)|0;if(si>28&&ln<18)continue;let p=TI[(si<21?0:si<24?4:si<27?8:si<29?12:16)+(ln>18?3:ln-16)]*100-ns;if(p>bP){bP=p;pk=i;}}
if(pk<0)break;
let step=nS[pk]++;eV(sts[pk],(step/6)|0,step%6,BD);
}
return sts.map(s=>s.b||[]);
}
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
init();
const ids=rd(I).sort(),sols=sv(ids.map(id=>pr(rf(jn(I,id,'cube.txt'),'utf8').trim())));
for(let i=0;i<ids.length;i++){md(jn(O,ids[i]),{recursive:true});wf(jn(O,ids[i],'solution.txt'),sols[i].map(mN).join(' ')+'\n');}
