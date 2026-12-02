import{mkdirSync as md,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join as jn}from'node:path';
const nw=()=>performance.now(),T0=nw(),CMS=45500,EMS=55000,im=Math.imul,mn=Math.min;
const U8=Uint8Array,U16=Uint16Array,I16=Int16Array,I32=Int32Array,I8=Int8Array,F='URFDLB';
const BCP=[[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const BCO=[[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const BEP=[[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const BEO=[[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];
const CF=[[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF=[[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC='URF UFL ULB UBR DFR DLF DBL DRB'.split(' '),EC='UR UF UL UB DR DF DL DB FR FL BL BR'.split(' ');
const mkS=()=>{let c=new U8(40),i=0;for(;i<8;i++)c[i]=i;for(i=0;i<12;i++)c[16+i]=i;return c;};
const mul=(a,b,o=new U8(40))=>{
for(let i=0;i<8;i++){let f=b[i],x=a[8+f]+b[8+i];o[i]=a[f];o[8+i]=x>2?x-3:x;}
for(let i=0;i<12;i++){let f=b[16+i];o[16+i]=a[16+f];o[28+i]=a[28+f]^b[28+i];}
return o;
};
const inv=(a,o=new U8(40))=>{
for(let i=0;i<8;i++){let p=a[i],x=a[8+i];o[p]=i;o[8+p]=x?3-x:0;}
for(let i=0;i<12;i++){let p=a[16+i];o[16+p]=i;o[28+p]=a[28+i];}
return o;
};
const isS=c=>{for(let i=0;i<8;i++)if(c[i]-i||c[8+i])return 0;for(let i=0;i<12;i++)if(c[16+i]-i||c[28+i])return 0;return 1;};
const prs=s=>{
let c=new U8(40),i=0;
for(;i<8;i++){let o=0;while(s[CF[i][o]]!=='U'&&s[CF[i][o]]!=='D')o++;c[i]=CC.indexOf(s[CF[i][o]]+s[CF[i][(o+1)%3]]+s[CF[i][(o+2)%3]]);c[8+i]=o;}
for(i=0;i<12;i++){let a=s[EF[i][0]],b=s[EF[i][1]],j=EC.indexOf(a+b),o=0;if(j<0){j=EC.indexOf(b+a);o=1;}c[16+i]=j;c[28+i]=o;}
return c;
};
const M=[];
for(let f=0;f<6;f++){let q=new U8(40);q.set(BCP[f]);q.set(BCO[f],8);q.set(BEP[f],16);q.set(BEO[f],28);let h=mul(q,q);M.push(q,h,mul(h,q));}
const G1=[0,1,2,4,7,9,10,11,13,16],MG1=new I8(18).fill(-1);
for(let i=0;i<10;i++)MG1[G1[i]]=i;
const mkY=(cp,ep,eo)=>{let c=new U8(40);c.set(cp);c.set(ep,16);if(eo)c.set(eo,28);return c;};
const SF2=mkY([5,4,7,6,1,0,3,2],[6,5,4,7,2,1,0,3,9,8,11,10]);
const SU4=mkY([3,0,1,2,7,4,5,6],[3,0,1,2,7,4,5,6,11,8,9,10],[0,0,0,0,0,0,0,0,1,1,1,1]);
const SLR=mkY([1,0,3,2,5,4,7,6],[2,1,0,3,6,5,4,7,9,8,11,10]);
const SC=Array(16),SI=new U8(16),SM=new U8(256),SR=new U8(256);
{
let cF=mkS();
for(let a=0;a<2;a++){let cU=cF;for(let b=0;b<4;b++){let cL=cU;for(let c=0;c<2;c++){SC[(a<<3)|(b<<1)|c]=cL;cL=mul(cL,SLR);}cU=mul(cU,SU4);}cF=mul(cF,SF2);}
const eq=(a,b)=>{for(let i=0;i<40;i++)if(a[i]-b[i])return 0;return 1;};
for(let i=0;i<16;i++)for(let j=0;j<16;j++){let p=mul(SC[i],SC[j]);for(let k=(i^j)&1;k<16;k+=2)if(eq(p,SC[k])){SM[(i<<4)|j]=k;if(!k)SI[i]=j;break;}}
for(let f=0;f<16;f++)for(let c=0;c<16;c++)SR[(f<<4)|c]=SM[(c<<4)|SI[f]];
}
const cS=(s,c,o=new U8(40))=>{
let S=SC[s],Si=SC[SI[s]],mr=s&1,i=0;
for(;i<8;i++){let f=Si[i],x=c[8+f];o[i]=S[c[f]];o[8+i]=mr?(x?3-x:0):x;}
for(i=0;i<12;i++){let f=Si[16+i];o[16+i]=S[16+c[16+f]];o[28+i]=S[28+c[16+f]]^c[28+f]^Si[28+i];}
return o;
};
const bAx=()=>{
let fd=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]],T=new U8(40);
let rot=f=>{let[x,y,z]=fd[f];return fd.findIndex(([a,b,c])=>a===y&&b===z&&c===x);};
let rs=s=>[...s].map(ch=>F[rot(F.indexOf(ch))]).join('');
for(let i=0;i<8;i++){let r=rs(CC[i]);for(let k=0;k<8;k++)for(let o=0;o<3;o++)if(CC[k][o]===r[0]&&CC[k][(o+1)%3]===r[1]&&CC[k][(o+2)%3]===r[2]){T[i]=k;T[8+i]=o?3-o:0;}}
for(let i=0;i<12;i++){let r=rs(EC[i]),j=EC.indexOf(r),o=0;if(j<0){j=EC.indexOf(r[1]+r[0]);o=1;}T[16+i]=j;T[28+i]=o;}
return T;
};
const AC=[mkS(),bAx(),new U8(40)];mul(AC[1],AC[1],AC[2]);
const AI=[AC[0],AC[2],AC[1]];
{let t=mul(mul(AC[1],M[0]),AI[1]);for(let i=0;i<40;i++)if(t[i]-M[3][i]){for(let j=0;j<8;j++){let o=AC[1][8+j];AC[1][8+j]=o?3-o:0;}mul(AC[1],AC[1],AC[2]);break;}}
const cA=(a,c,o=new U8(40))=>a?mul(mul(AC[a],c),AI[a],o):(o.set(c),o);
const SMV=new U8(288),AMV=new U8(54);
{
let t=new U8(40),fM=c=>{for(let m=0;m<18;m++){let ok=1;for(let i=0;i<40;i++)if(c[i]-M[m][i]){ok=0;break;}if(ok)return m;}throw 0;};
for(let s=0;s<16;s++)for(let m=0;m<18;m++)SMV[s*18+m]=fM(cS(s,M[m],t));
for(let a=0;a<3;a++)for(let m=0;m<18;m++)AMV[a*18+m]=fM(cA(a,M[m],t));
}
const Cnk=new I32(65);
for(let n=0;n<=12;n++){Cnk[n*5]=1;for(let k=1;k<=4&&k<=n;k++)Cnk[n*5+k]=Cnk[(n-1)*5+k-1]+Cnk[(n-1)*5+k];}
const mSl=new I16(4096).fill(-1);
const gFl=c=>{let x=0;for(let i=0;i<11;i++)x=(x<<1)|c[28+i];return x;};
const sFl=(c,x)=>{let p=0;for(let i=10;i>=0;i--){let b=x&1;c[28+i]=b;p^=b;x>>=1;}c[39]=p;};
const gTw=c=>{let x=0;for(let i=0;i<7;i++)x=x*3+c[8+i];return x;};
const sTw=(c,x)=>{let p=0;for(let i=6;i>=0;i--){let o=x%3;c[8+i]=o;p+=o;x=(x/3)|0;}c[15]=(3-p%3)%3;};
const gSl=c=>{let s=0,k=4;for(let i=11;i>=0&&k>0;i--)if(c[16+i]>7)k--;else s+=Cnk[i*5+k-1];return s;};
const sSl=(c,x)=>{let k=4,u=0,s=8;for(let i=11;i>=0;i--)if(k>0&&x>=Cnk[i*5+k-1]){x-=Cnk[i*5+k-1];c[16+i]=u++;}else if(k>0){c[16+i]=s++;k--;}else c[16+i]=u++;};
const gP8=(a,o)=>{let r=0;for(let i=0;i<7;i++){let n=0,v=a[o+i];for(let j=i+1;j<8;j++)if(a[o+j]<v)n++;r=(r+n)*(7-i);}return r;};
const sP8=(a,o,r)=>{let av=255,fc=5040;for(let i=0;i<8;i++){let q=(r/fc)|0;r-=q*fc;if(i<7)fc=(fc/(7-i))|0;let n=0;for(let v=0;v<8;v++)if(av&(1<<v)){if(n===q){a[o+i]=v;av^=1<<v;break;}n++;}}};
const gEP=c=>{let r=0;for(let i=0;i<3;i++){let n=0,v=c[24+i];for(let j=i+1;j<4;j++)if(c[24+j]<v)n++;r=(r+n)*(3-i);}return r;};
const sEP=(c,r)=>{let av=15,fc=6;for(let i=0;i<4;i++){let q=(r/fc)|0;r-=q*fc;if(i<3)fc=(fc/(3-i))|0;let n=0;for(let v=0;v<4;v++)if(av&(1<<v)){if(n===q){c[24+i]=8+v;av^=1<<v;break;}n++;}}};
const flM=new U16(36864),twM=new U16(39366),slM=new U16(8910),cpM18=new U16(725760),cpM=new U16(403200),cpL18=new U16(725760);
const CLM2=[4,7,13,16].map(m=>cpL18.subarray(m*40320,(m+1)*40320));
let curL2=CLM2[0];
const epM=new U16(403200),seM=new U8(240),twC=new U16(34992),cpC=new U16(645120),epC=new U16(645120),seC=new U8(384),twD=new U8(2187).fill(255);
const NFS=64430,fsR=new I32(1013760).fill(-1),fsM=new I32(NFS*18),fsD=new U8(NFS).fill(255);
const b4=new I32(1<<10),b5=new I32(1<<13),b6=new I32(1<<16),b7=new I32(1<<19),le8=new I32((NFS*2187+31)>>>5);
const p2C=new U8(967680),p2E=new U8(967680),p2M=new U8(40320).fill(255);
const NCP=2768,cpR=new I32(40320).fill(-1),cG1=[0,1,2].map(()=>new U8((NCP*2187+1)>>1));
const VM=new U8(126),VL=new U8(7),NG=new U8(56),NL=new U8(7),MF=new U8(18),SVS=new U8(2016),SNS=new U8(896);
for(let m=0;m<18;m++)MF[m]=(m/3)|0;
for(let lf=0;lf<7;lf++){
let n1=0,n2=0;
for(let m=0;m<18;m++){let f=MF[m];if(lf<6&&(f===lf||f===lf-3))continue;VM[lf*18+n1++]=m;if(MG1[m]<0)NG[lf*8+n2++]=m;}
VL[lf]=n1;NL[lf]=n2;
for(let s=0;s<16;s++){for(let i=0;i<n1;i++)SVS[(s*7+lf)*18+i]=SMV[s*18+VM[lf*18+i]];for(let i=0;i<n2;i++)SNS[(s*7+lf)*8+i]=SMV[s*18+NG[lf*8+i]];}
}
const G1D=7,G1M=(1<<17)-1,g1K=new Float64Array(1<<17),g1V=new U8(1<<17);
function init(){
let c=mkS(),d=new U8(40);
for(let i=0;i<2048;i++){sFl(c,i);for(let m=0;m<18;m++)flM[i*18+m]=gFl(mul(c,M[m],d));}
c.set(mkS());
for(let i=0;i<2187;i++){sTw(c,i);for(let m=0;m<18;m++)twM[i*18+m]=gTw(mul(c,M[m],d))<<4;for(let s=0;s<16;s++)twC[(i<<4)|s]=gTw(cS(s,c,d));}
c.set(mkS());
for(let i=0;i<495;i++){sSl(c,i);for(let m=0;m<18;m++)slM[i*18+m]=gSl(mul(c,M[m],d));}
twD[0]=0;
{let q=new U16(2187);for(let h=0,t=1;h<t;){let u=q[h++],nd=twD[u]+1,b=u*18;for(let m=0;m<18;m++){let v=twM[b+m]>>4;if(twD[v]===255){twD[v]=nd;q[t++]=v;}}}}
let sSr=new U8(192),sIn=new U8(192),sOu=new U8(192);
for(let s=0;s<16;s++){let S=SC[s],Si=SC[SI[s]];for(let i=0;i<12;i++){sSr[s*12+i]=Si[16+i];sOu[s*12+i]=S[28]^Si[28+i];sIn[s*12+i]=S[36]^Si[28+i];}}
let slB=new U16(495);c.set(mkS());
for(let sl=0;sl<495;sl++){sSl(c,sl);let m=0;for(let i=0;i<12;i++)if(c[16+i]>7)m|=1<<i;slB[sl]=m;mSl[m]=sl;}
let slC=new U16(7920),slX=new U16(7920),flP=new U16(32768);
for(let sl=0;sl<495;sl++){let bm=slB[sl];for(let s=0;s<16;s++){let nb=0,fx=0,b=s*12;for(let i=0;i<12;i++){let inS=(bm>>sSr[b+i])&1;if(inS)nb|=1<<i;if(i<11&&(inS?sIn[b+i]:sOu[b+i]))fx|=1<<(10-i);}slC[sl*16+s]=mSl[nb];slX[sl*16+s]=fx;}}
for(let fl=0;fl<2048;fl++){let pa=0;for(let t=fl;t;t&=t-1)pa^=1;let e12=(fl<<1)|pa;for(let s=0;s<16;s++){let nf=0,b=s*12;for(let i=0;i<11;i++)nf=(nf<<1)|((e12>>(11-sSr[b+i]))&1);flP[fl*16+s]=nf;}}
let fsTR=new I32(NFS),fsS=new U16(NFS),cls=0;
for(let raw=0;raw<1013760;raw++){
if(fsR[raw]!==-1)continue;fsTR[cls]=raw;let sl=raw>>11,fl=raw&2047,sf=0;
for(let s=0;s<16;s++){let nr=(slC[sl*16+s]<<11)|(flP[fl*16+s]^slX[sl*16+s]);if(nr===raw)sf|=1<<s;if(fsR[nr]===-1)fsR[nr]=(cls<<4)|SI[s];}
fsS[cls++]=sf;
}
for(let i=0;i<NFS;i++){let raw=fsTR[i],sl=raw>>11,fl=raw&2047,b=i*18;for(let m=0;m<18;m++)fsM[b+m]=fsR[(slM[sl*18+m]<<11)|flM[fl*18+m]];}
fsD[0]=0;
{let q=new U16(NFS);for(let h=0,t=1;h<t;){let u=q[h++],nd=fsD[u]+1,b=u*18;for(let m=0;m<18;m++){let v=fsM[b+m]>>4;if(fsD[v]===255){fsD[v]=nd;q[t++]=v;}}}}
const mkP1=(ix,dp)=>{le8[ix>>>5]|=1<<ix;if(dp<=7){let h=im(ix,0x9e3779b1),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));b7[h>>>13]|=bm;if(dp<=6){b6[h>>>16]|=bm;if(dp<=5){b5[h>>>19]|=bm;if(dp<=4)b4[h>>>22]|=bm;}}}};
mkP1(0,0);
(()=>{
let fr=new I32([0]);
for(let dp=0;dp<7;dp++){
let nd=dp+1,cap=mn(fr.length*14+64,12e5),nx=new I32(cap),nL=0;
for(let fi=0;fi<fr.length;fi++){
let st=fr[fi],fC=st>>>12,tw=st&4095,fb=fC*18,tb=tw*18;
for(let m=0;m<18;m++){
let nF=fsM[fb+m],nC=nF>>4,si=nF&15,nT=twC[twM[tb+m]|si],nB=nC*2187,nI=nB+nT;
if((le8[nI>>>5]&(1<<nI))===0){
mkP1(nI,nd);if(nL===cap){cap=(cap*1.5)|0;let t=new I32(cap);t.set(nx);nx=t;}nx[nL++]=(nC<<12)|nT;
let sf=fsS[nC];
if(sf-1)for(let k=1;k<16;k++)if(sf&(1<<k)){let sT=twC[(nT<<4)|k],sI=nB+sT;if((le8[sI>>>5]&(1<<sI))===0){mkP1(sI,nd);if(nL===cap){cap=(cap*1.5)|0;let t=new I32(cap);t.set(nx);nx=t;}nx[nL++]=(nC<<12)|sT;}}
}
}
}
fr=nx.subarray(0,nL);
}
for(let fi=0;fi<fr.length;fi++){
let st=fr[fi],fC=st>>>12,tw=st&4095,fb=fC*18,tb=tw*18;
for(let m=0;m<18;m++){
let nF=fsM[fb+m],nC=nF>>4,si=nF&15,nT=twC[twM[tb+m]|si],nB=nC*2187,nI=nB+nT,wi=nI>>>5,bit=1<<nI;
if((le8[wi]&bit)===0){le8[wi]|=bit;let sf=fsS[nC];if(sf-1)for(let k=1;k<16;k++)if(sf&(1<<k)){let sI=nB+twC[(nT<<4)|k];le8[sI>>>5]|=1<<sI;}}
}
}
})();
let p8=new U8(8),q8=new U8(8),SG=[1,2,8],UB=[0,3,4,5,8,9];
for(let i=0;i<40320;i++){
sP8(p8,0,i);let m18=i*18,mb=i*10,sb=i*16;
for(let f=0;f<6;f++){let m=f*3,Mm=M[m];for(let k=0;k<8;k++)q8[k]=p8[Mm[k]];cpM18[m18+m]=gP8(q8,0);for(let k=0;k<8;k++)q8[k]=Mm[p8[k]];cpL18[m*40320+i]=gP8(q8,0);}
for(let gi=0;gi<6;gi++){let j=UB[gi],Mm=M[G1[j]];for(let k=0;k<8;k++)q8[k]=p8[Mm[16+k]];epM[mb+j]=gP8(q8,0);}
cpC[sb]=i;epC[sb]=i;
for(let g=0;g<3;g++){let s=SG[g],S=SC[s],Si=SC[SI[s]];for(let k=0;k<8;k++)q8[k]=S[p8[Si[k]]];cpC[sb+s]=gP8(q8,0);for(let k=0;k<8;k++)q8[k]=S[16+p8[Si[16+k]]];epC[sb+s]=gP8(q8,0);}
}
for(let i=0;i<40320;i++){
let m18=i*18,mb=i*10;
for(let f=0;f<6;f++){let m=f*3,r1=cpM18[m18+m],r2=cpM18[r1*18+m];cpM18[m18+m+1]=r2;cpM18[m18+m+2]=cpM18[r2*18+m];let lB=m*40320,l1=cpL18[lB+i],l2=cpL18[lB+l1];cpL18[lB+40320+i]=l2;cpL18[lB+80640+i]=cpL18[lB+l2];}
for(let j=0;j<10;j++)cpM[mb+j]=cpM18[m18+G1[j]];
let u1=epM[mb],u2=epM[u1*10];epM[mb+1]=u2;epM[mb+2]=epM[u2*10];
let d1=epM[mb+5],d2=epM[d1*10+5];epM[mb+6]=d2;epM[mb+7]=epM[d2*10+5];
}
for(let i=0;i<40320;i++){let sb=i*16,c2=cpC[sb+2],c4=cpC[c2*16+2],e2=epC[sb+2],e4=epC[e2*16+2];cpC[sb+4]=c4;cpC[sb+6]=cpC[c4*16+2];epC[sb+4]=e4;epC[sb+6]=epC[e4*16+2];}
for(let i=0;i<40320;i++){let sb=i*16;for(let u=2;u<8;u+=2){cpC[sb+8+u]=cpC[cpC[sb+u]*16+8];epC[sb+8+u]=epC[epC[sb+u]*16+8];}}
for(let i=0;i<40320;i++){let sb=i*16,c1=cpC[sb+1]*16,e1=epC[sb+1]*16;for(let s=2;s<16;s+=2){cpC[sb+s+1]=cpC[c1+s];epC[sb+s+1]=epC[e1+s];}}
c.set(mkS());
for(let i=0;i<24;i++){sEP(c,i);for(let j=0;j<10;j++)seM[i*10+j]=gEP(mul(c,M[G1[j]],d));for(let s=0;s<16;s++)seC[i*16+s]=gEP(cS(s,c,d));}
const bfsP2=(tb,mv)=>{tb.fill(255);tb[0]=0;let q=new I32(967680);for(let h=0,t=1;h<t;){let st=q[h++],p=st>>>5,sl=st&31,ds=tb[p*24+sl]+1,pb=p*10,sb=sl*10;for(let j=0;j<10;j++){let np=mv[pb+j],ns=seM[sb+j],nst=np*24+ns;if(tb[nst]===255){tb[nst]=ds;q[t++]=(np<<5)|ns;}}}};
bfsP2(p2C,cpM);bfsP2(p2E,epM);
for(let cp=0;cp<40320;cp++){let m=255,b=cp*24;for(let sl=0;sl<24;sl++)if(p2C[b+sl]<m)m=p2C[b+sl];p2M[cp]=m;}
{
let cpTR=new U16(NCP),cpS=new U16(NCP),nCp=0;
for(let cp=0;cp<40320;cp++){if(cpR[cp]!==-1)continue;cpTR[nCp]=cp;let sf=0,b=cp*16;for(let s=0;s<16;s++){let nc=cpC[b+s];if(nc===cp)sf|=1<<s;if(cpR[nc]===-1)cpR[nc]=(nCp<<4)|SI[s];}cpS[nCp++]=sf;}
let cpSM=new I32(NCP*18);
for(let i=0;i<NCP;i++){let mb=cpTR[i]*18,sb=i*18;for(let m=0;m<18;m++)cpSM[sb+m]=cpR[cpM18[mb+m]];}
for(let i=0;i<40320;i++)cpR[i]=(((cpR[i]>>4)*2187)<<4)|(cpR[i]&15);
let NG1=[3,5,6,8,12,14,15,17],A18=[...Array(18).keys()],tmpG=new U8(NCP*2187);
const bfsG=k=>{
tmpG.fill(9);let sd=[];for(let cC=0;cC<NCP;cC++)if(p2M[cpTR[cC]]<=k){tmpG[cC*2187]=0;sd.push(cC<<12);}
let gf=new I32(sd),mR=k<=3?7:6;
for(let dp=0;dp<mR;dp++){
let nd=dp+1,st0=dp<mR-1,mvs=dp?A18:NG1,mL=mvs.length,cap=st0?mn(gf.length*14+64,6e5):0,nx=st0?new I32(cap):null,nL=0;
for(let fi=0;fi<gf.length;fi++){
let st=gf[fi],cC=st>>>12,tw=st&4095,cb=cC*18,tb=tw*18;
for(let mi=0;mi<mL;mi++){
let m=mvs[mi],nC0=cpSM[cb+m],nC=nC0>>4,si=nC0&15,nT=twC[twM[tb+m]|si],nB=nC*2187,nI=nB+nT;
if(tmpG[nI]===9){
tmpG[nI]=nd;if(st0){if(nL===cap){cap=(cap*1.5)|0;let t=new I32(cap);t.set(nx);nx=t;}nx[nL++]=(nC<<12)|nT;}
let sf=cpS[nC];
if(sf-1)for(let s=1;s<16;s++)if(sf&(1<<s)){let sT=twC[(nT<<4)|s],sI=nB+sT;if(tmpG[sI]===9){tmpG[sI]=nd;if(st0){if(nL===cap){cap=(cap*1.5)|0;let t=new I32(cap);t.set(nx);nx=t;}nx[nL++]=(nC<<12)|sT;}}}
}
}
}
if(st0)gf=nx.subarray(0,nL);
}
let tb=cG1[k-2];for(let i=0;i<tb.length;i++)tb[i]=tmpG[i<<1]|(tmpG[(i<<1)|1]<<4);
};
for(let k=2;k<=4;k++)bfsG(k);
}
g1I(g1K0(0,0,0)+1,0);
let fC=new U16([0]),fE=new U16([0]),fS=new U8([0]);
for(let dp=0;dp<G1D;dp++){
let nd=dp+1,st0=dp<G1D-1,cap=st0?mn(fC.length*8+64,1<<16):0,nC=st0?new U16(cap):null,nE=st0?new U16(cap):null,nS=st0?new U8(cap):null,nL=0;
for(let i=0;i<fC.length;i++){
let cb=fC[i]*10,eb=fE[i]*10,sb=fS[i]*10;
for(let j=0;j<10;j++){
let cp=cpM[cb+j],ep=epM[eb+j],sl=seM[sb+j];
if(g1I(g1K0(cp,ep,sl)+1,nd)&&st0){
if(nL===cap){cap=(cap*1.5)|0;let t1=new U16(cap);t1.set(nC);nC=t1;let t2=new U16(cap);t2.set(nE);nE=t2;let t3=new U8(cap);t3.set(nS);nS=t3;}
nC[nL]=cp;nE[nL]=ep;nS[nL]=sl;nL++;
}
}
}
if(st0){fC=nC.subarray(0,nL);fE=nE.subarray(0,nL);fS=nS.subarray(0,nL);}
}
}
const g1K0=(cp,ep,sl)=>{
let cb=cp*16,mC=cpC[cb],eb=ep*16,sb=sl*16,bs=1e15;
for(let s=1;s<16;s++){let v=cpC[cb+s];if(v<mC)mC=v;}
for(let s=0;s<16;s++)if(cpC[cb+s]===mC){let k=(mC*40320+epC[eb+s])*24+seC[sb+s];if(k<bs)bs=k;}
return bs;
};
const hK=k=>{let lo=k%4294967296,hi=(k/4294967296)|0,h=(im(lo^hi,0x9e3779b1)^im(lo>>>16,0x85ebca77))>>>0;h^=h>>>15;h=im(h,0x2c1b3c6d)>>>0;return(h^(h>>>12))&G1M;};
const g1L=(cp,ep,sl)=>{let k=g1K0(cp,ep,sl)+1,i=hK(k);for(;;){let v=g1K[i];if(v===k)return g1V[i];if(!v)return-1;i=(i+1)&G1M;}};
const g1I=(k,dp)=>{let i=hK(k);for(;;){let v=g1K[i];if(v===k)return 0;if(!v){g1K[i]=k;g1V[i]=dp;return 1;}i=(i+1)&G1M;}};
const gP1=ix=>{
if(!ix)return 0;if((le8[ix>>>5]&(1<<ix))===0)return 9;
let h=im(ix,0x9e3779b1),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));
return(b7[h>>>13]&bm)!==bm?8:(b6[h>>>16]&bm)!==bm?7:(b5[h>>>19]&bm)!==bm?6:(b4[h>>>22]&bm)!==bm?5:1;
};
const g1R=(cp,ep,sl,dp)=>{
let mv=[];
for(let d=dp;d>0;d--)for(let j=0;j<10;j++){let nc=cpM[cp*10+j],ne=epM[ep*10+j],ns=seM[sl*10+j];if(g1L(nc,ne,ns)===d-1){mv.push(G1[j]);cp=nc;ep=ne;sl=ns;break;}}
return mv;
};
const mN=m=>F[(m/3)|0]+['','2',"'"][m%3],iM=m=>m-m%3+2-m%3;
const simp=mvs=>{
let st=[];
for(let cur of mvs){
while(st.length){
let pr=st[st.length-1],f1=(pr/3)|0,f2=(cur/3)|0;
if(f1===f2){let p=(pr%3+cur%3+2)&3;st.pop();if(!p){cur=-1;break;}cur=f1*3+p-1;}
else if(st.length>1&&(f1-f2===3||f2-f1===3)&&((st[st.length-2]/3)|0)===f2){let md=st.pop(),pp=st.pop(),p=(pp%3+cur%3+2)&3;if(p)st.push(f2*3+p-1);cur=md;}
else break;
}
if(cur>=0)st.push(cur);
}
return st;
};
const p2P=new U8(24);let p2N=0;
function p2D(cp,ep,sl,rem,lf,dp,mN0){
if(rem<=G1D){let d=g1L(cp,ep,sl);if(d>=0&&d<=rem){let o=[];for(let i=0;i<dp;i++)o.push(p2P[i]);for(let x of g1R(cp,ep,sl,d))o.push(x);return o;}return null;}
if(++p2N>mN0||p2C[cp*24+sl]>rem||p2E[ep*24+sl]>rem)return null;
let cb=cp*10,eb=ep*10,sb=sl*10;
for(let j=0;j<10;j++){let m=G1[j],f=(m/3)|0;if(f===lf||(lf>=0&&f===lf-3))continue;p2P[dp]=m;let r=p2D(cpM[cb+j],epM[eb+j],seM[sb+j],rem-1,f,dp+1,mN0);if(r!==null||p2N>mN0)return r;}
return null;
}
const sP2=(cp,ep,sl,mD2,lf,mN0)=>{
if(mD2<0)return null;
let h1=p2C[cp*24+sl],h2=p2E[ep*24+sl];if(h1>mD2||h2>mD2)return null;
let d0=g1L(cp,ep,sl);if(d0>=0)return d0<=mD2?g1R(cp,ep,sl,d0):null;
if(mD2<=G1D)return null;
p2N=0;
for(let lm=Math.max(8,h1>h2?h1:h2);lm<=mD2;lm++){let r=p2D(cp,ep,sl,lm,lf,0,mN0);if(r!==null||p2N>mN0)return r;}
return null;
};
const unmap=(p1,p1L,p2,bR,bL,ax,iv)=>{
let aO=(ax?3-ax:0)*18,raw=[];
for(let i=0;i<p1L;i++)raw.push(AMV[aO+p1[i]]);
for(let x of p2)raw.push(AMV[aO+x]);
for(let i=bL-1;i>=0;i--)raw.push(AMV[aO+bR[i]]);
if(iv){raw.reverse();for(let i=0;i<raw.length;i++)raw[i]=iM(raw[i]);}
return simp(raw);
};
let cSt,cV,cAx=0,cInv=0,cBL=0,cBI=0,cFP=-1,cMD1=24,cD1m=0,cD1M=8,cBT=0,gN=0,gNL=0,gNC=131072,gAb=0;
const chkE=()=>{gNC=gN+131072;if(nw()-T0>=EMS){gAb=1;gNL=0;return 1;}return 0;};
const rec=(st,sol)=>{
if(sol.length>=st.l)return;
let c=new U8(st.o),t=new U8(40);
for(let x of sol){mul(c,M[x],t);let sw=c;c=t;t=sw;}
if(!isS(c))throw 0;
st.b=sol;st.l=sol.length;cMD1=st.l-1-cBL;
};
const tA=new U8(40),tB=new U8(40),tM2=new U8(40),p1P=new U8(16),bRS=new U8(8),bCS=new U8(320);
function chkL(len,cp1,lf,tm){
let bL=cBL,tot=bL+len,ap=cFP>=0?cFP:(tot<=8?3:tot===9?2:tot===10?1:0),mD2=mn(cSt.l-1-tot,7+ap);if(mD2<0)return;
let ok1=(tm&1)&&p2M[cp1]<=mD2,cp2=(tm&2)?curL2[cp1]:0,ok2=(tm&2)&&p2M[cp2]<=mD2;if(!ok1&&!ok2)return;
let eS=cV,eD=tA;
for(let k=0;k<len;k++){let Mm=M[p1P[k]];for(let i=16;i<28;i++)eD[i]=eS[16+Mm[i]];eS=eD;eD=eS===tA?tB:tA;}
let p2L=ap?ap===1?12:ap===2?120:600:0;
if(ok1){let sl1=gEP(eS);if(p2C[cp1*24+sl1]<=mD2){let ep1=gP8(eS,16);if(p2E[ep1*24+sl1]<=mD2){let p2=sP2(cp1,ep1,sl1,mD2,len?lf:-1,p2L);if(p2){rec(cSt,unmap(p1P,len,p2,bRS,bL,cAx,cInv));mD2=mn(cSt.l-1-tot,7+ap);}}}}
if(ok2&&mD2>=0){let b0=bRS[bL-1],M2=M[b0+1];for(let i=16;i<28;i++)tM2[i]=M2[16+eS[i]];let sl2=gEP(tM2);if(p2C[cp2*24+sl2]<=mD2){let ep2=gP8(tM2,16);if(p2E[ep2*24+sl2]<=mD2){let p2=sP2(cp2,ep2,sl2,mD2,len?lf:-1,p2L);if(p2){bRS[bL-1]=b0+2;rec(cSt,unmap(p1P,len,p2,bRS,bL,cAx,cInv));bRS[bL-1]=b0;}}}}
}
function p1R(cls,si,twS,cp,d1,tm){
let mD2=cMD1-d1;if(mD2<0)return;
if(mD2<=4&&d1>0&&d1<=(mD2<=3?7:6)){
let tb=cG1[mD2<2?0:mD2-2],twB=twS<<4,rB=si<<4;
if(tm&1){let q1=cpR[cp],i1=(q1>>4)+twC[twB|SR[rB|(q1&15)]];if(((tb[i1>>1]>>((i1&1)<<2))&15)>d1){tm&=2;if(!tm)return;}}
if(tm===2){let q2=cpR[curL2[cp]],i2=(q2>>4)+twC[twB|SR[rB|(q2&15)]];if(((tb[i2>>1]>>((i2&1)<<2))&15)>d1)return;}
}
p1(cls,si,twS,cp,d1,6,0,tm);
}
function p1(fC,fS,twS,cp,rem,lf,dp,tm){
if(!rem){if(!fC&&!twS)chkL(dp,cp,lf<6?lf:-1,tm);return;}
let mD2=cMD1-dp-rem;if(mD2<0)return;
let fB=fC*18,tB=twS*18,r1=rem-1;
if(!r1){
gN++;let cB=cp*18,vO=lf*8,sO=(fS*7+lf)*8,vL=NL[lf];
for(let i=0;i<vL;i++){let sm=SNS[sO+i];if(twM[tB+sm]||fsM[fB+sm]>>4)continue;let m=NG[vO+i];p1P[dp]=m;chkL(dp+1,cpM18[cB+m],MF[m],tm);if(dp+1>cMD1)return;}
return;
}
if((gN+=2)>gNL||(gN>=gNC&&chkE()))return;
let cB=cp*18,vO=lf*18,sO=(fS*7+lf)*18,vL=VL[lf];
if(r1<=5){
let sM=cMD1,cg=mD2<=4?cG1[mD2<2?0:mD2-2]:null,rB=fS<<4;
for(let i=0;i<vL;i++){
let sm=SVS[sO+i],nT0=twM[tB+sm];if(twD[nT0>>4]>r1)continue;
let nF=fsM[fB+sm],nC=nF>>4;if(fsD[nC]>r1)continue;
let ds=nF&15,nT=twC[nT0|ds];
if(r1>=4){let h=im(nC*2187+nT,0x9e3779b1),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));if(r1===4?(b4[h>>>22]&bm)!==bm:(b5[h>>>19]&bm)!==bm)continue;}
if(!nC&&!nT)continue;
let m=VM[vO+i],ncp=cpM18[cB+m],ctm=tm;
if(cg){
if(ctm&1){let q1=cpR[ncp],i1=(q1>>4)+twC[nT0|SR[rB|(q1&15)]];if(((cg[i1>>1]>>((i1&1)<<2))&15)>r1){ctm&=2;if(!ctm)continue;}}
if(ctm===2){let q2=cpR[curL2[ncp]],i2=(q2>>4)+twC[nT0|SR[rB|(q2&15)]];if(((cg[i2>>1]>>((i2&1)<<2))&15)>r1)continue;}
}
p1P[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,ncp,r1,MF[m],dp+1,ctm);
if(gN>gNL||dp+rem>cMD1)return;
if(cMD1-sM){sM=cMD1;mD2=sM-dp-rem;cg=mD2<=4?cG1[mD2<2?0:mD2-2]:null;}
}
return;
}
if(r1===6){
let sM=cMD1,cg=mD2<=4?cG1[mD2<2?0:mD2-2]:null,rB=fS<<4;
for(let i=0;i<vL;i++){
let sm=SVS[sO+i],nF=fsM[fB+sm],nC=nF>>4;if(fsD[nC]>6)continue;
let ds=nF&15,nT0=twM[tB+sm],nT=twC[nT0|ds],h=im(nC*2187+nT,0x9e3779b1),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));
if((b6[h>>>16]&bm)!==bm||(!nC&&!nT))continue;
let m=VM[vO+i],ncp=cpM18[cB+m],ctm=tm;
if(cg){
if(ctm&1){let q1=cpR[ncp],i1=(q1>>4)+twC[nT0|SR[rB|(q1&15)]];if(((cg[i1>>1]>>((i1&1)<<2))&15)>6){ctm&=2;if(!ctm)continue;}}
if(ctm===2){let q2=cpR[curL2[ncp]],i2=(q2>>4)+twC[nT0|SR[rB|(q2&15)]];if(((cg[i2>>1]>>((i2&1)<<2))&15)>6)continue;}
}
p1P[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,ncp,6,MF[m],dp+1,ctm);
if(gN>gNL||dp+7>cMD1)return;
if(cMD1-sM){sM=cMD1;mD2=sM-dp-7;cg=mD2<=4?cG1[mD2<2?0:mD2-2]:null;}
}
return;
}
if(r1===7){
let sM=cMD1,cg=mD2<=3?cG1[mD2<2?0:mD2-2]:null,rB=fS<<4;
for(let i=0;i<vL;i++){
let sm=SVS[sO+i],nF=fsM[fB+sm],nC=nF>>4,ds=nF&15,nT0=twM[tB+sm],nT=twC[nT0|ds],h=im(nC*2187+nT,0x9e3779b1),bm=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));
if((b7[h>>>13]&bm)!==bm||(!nC&&!nT))continue;
let m=VM[vO+i],ncp=cpM18[cB+m],ctm=tm;
if(cg){
if(ctm&1){let q1=cpR[ncp],i1=(q1>>4)+twC[nT0|SR[rB|(q1&15)]];if(((cg[i1>>1]>>((i1&1)<<2))&15)>7){ctm&=2;if(!ctm)continue;}}
if(ctm===2){let q2=cpR[curL2[ncp]],i2=(q2>>4)+twC[nT0|SR[rB|(q2&15)]];if(((cg[i2>>1]>>((i2&1)<<2))&15)>7)continue;}
}
p1P[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,ncp,7,MF[m],dp+1,ctm);
if(gN>gNL||dp+8>cMD1)return;
if(cMD1-sM){sM=cMD1;mD2=sM-dp-8;cg=mD2<=3?cG1[mD2<2?0:mD2-2]:null;}
}
return;
}
if(r1===8){
for(let i=0;i<vL;i++){
let sm=SVS[sO+i],nF=fsM[fB+sm],nC=nF>>4,ds=nF&15,nT=twC[twM[tB+sm]|ds],ix=nC*2187+nT;
if((le8[ix>>>5]&(1<<ix))===0||(!nC&&!nT))continue;
let m=VM[vO+i];p1P[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,cpM18[cB+m],8,MF[m],dp+1,tm);
if(gN>gNL||dp+9>cMD1)return;
}
return;
}
for(let i=0;i<vL;i++){
let sm=SVS[sO+i],nF=fsM[fB+sm],nC=nF>>4,ds=nF&15,nT=twC[twM[tB+sm]|ds];
if(!nC&&!nT)continue;
let m=VM[vO+i];p1P[dp]=m;p1(nC,SM[(ds<<4)|fS],nT,cpM18[cB+m],r1,MF[m],dp+1,tm);
if(gN>gNL||dp+rem>cMD1)return;
}
}
const fb=st=>{
if(isS(st.o)){st.b=[];st.l=0;return;}
let sv=gNL;gNL=gN+3e5;cSt=st;cBL=0;cBI=0;cFP=12;cMD1=st.l-1;
for(let d1=0;d1<=12&&!st.b;d1++)for(let v=0;v<6&&!st.b;v++){
let V=st.v[v];cV=V;cAx=v%3;cInv=(v/3)|0;
let pk=fsR[(gSl(V)<<11)|gFl(V)],cls=pk>>4,si=pk&15,twS=twC[(gTw(V)<<4)|si];
if(gP1(cls*2187+twS)<=d1)p1R(cls,si,twS,gP8(V,0),d1,1);
}
gNL=sv;
};
const lMul=(m,s,d)=>{
let Mm=M[m],i=0;
for(;i<8;i++){let f=bCS[s+i],o=Mm[8+f]+bCS[s+8+i];bCS[d+i]=Mm[f];bCS[d+8+i]=o>2?o-3:o;}
for(i=0;i<12;i++){let f=bCS[s+16+i];bCS[d+16+i]=Mm[16+f];bCS[d+28+i]=Mm[28+f]^bCS[s+28+i];}
};
const NCW=[3,6,12,15],bVw=[0,1,2,3,4,5,6,7].map(i=>bCS.subarray(i*40,i*40+40));
const eP=new U8(12),cP=new U8(8),FB=new U16([1024,512,256,128,64,32,16,8,4,2,1,0]),P3=[729,243,81,27,9,3,1,0],TD=new I16(48);
for(let d=1;d<=2;d++)for(let s=0;s<8;s++)for(let o=0;o<3;o++)TD[(d-1)*24+s*3+o]=(((o+d)%3)-o)*P3[s];
const BE=[0,4,8,11,1,5,8,9,2,6,9,10,3,7,10,11],BC=[0,3,4,7,0,1,4,5,1,2,5,6,2,3,6,7],BD=[24,0,0,24,0,24,24,0,0,24,24,0,0,24,24,0];
function dfs(bC,lf,cp){
if(gN>gNL||cD1m>cMD1)return;
let s=bC*40,d=s+40;
if(bC+1===cBT){
let bm0=0,fl0=0,tw0=0;
for(let i=0;i<12;i++){let p=bCS[s+16+i];eP[p]=i;if(p>7)bm0|=1<<i;if(i<11)fl0=(fl0<<1)|bCS[s+28+i];}
for(let i=0;i<8;i++){cP[bCS[s+i]]=i;if(i<7)tw0=tw0*3+bCS[s+8+i];}
for(let ix=0;ix<4;ix++){
let m=NCW[ix],f=MF[m];if(lf<6&&(f===lf||f===lf-3))continue;
gN+=cD1M===7?1:2;if(gN>=gNC&&chkE())return;
let o4=ix<<2,e0=eP[BE[o4]],e1=eP[BE[o4+1]],e2=eP[BE[o4+2]],e3=eP[BE[o4+3]];
let bm=bm0^(1<<e0)^(1<<e1)^(1<<e2)^(1<<e3),fl=(ix&1)?(fl0^FB[e0]^FB[e1]^FB[e2]^FB[e3]):fl0;
let pk=fsR[(mSl[bm]<<11)|fl],cls=pk>>4,si=pk&15;
let c0=cP[BC[o4]],c1=cP[BC[o4+1]],c2=cP[BC[o4+2]],c3=cP[BC[o4+3]];
let tw=tw0+TD[BD[o4]+c0*3+bCS[s+8+c0]]+TD[BD[o4+1]+c1*3+bCS[s+8+c1]]+TD[BD[o4+2]+c2*3+bCS[s+8+c2]]+TD[BD[o4+3]+c3*3+bCS[s+8+c3]];
let twS=twC[(tw<<4)|si],sD=cD1m;
if(cD1M===7){let h=im(cls*2187+twS,0x9e3779b1),bm2=(1<<h)|(1<<(h>>>5))|(1<<(h>>>10));if((b7[h>>>13]&bm2)!==bm2)continue;if((b6[h>>>16]&bm2)!==bm2&&sD<7)sD=7;}
else if(cD1m<=8){let h=gP1(cls*2187+twS);if(h>cD1M)continue;if(h>sD)sD=h;}
let eD=cD1M<cMD1?cD1M:cMD1;if(sD>eD)continue;
let Mm=M[m];for(let i=0;i<12;i++)bCS[d+16+i]=Mm[16+bCS[s+16+i]];
bRS[bC]=m;cV=bVw[bC+1];cBI=ix;curL2=CLM2[ix];let cp0=cpL18[m*40320+cp];
for(let d1=sD;d1<=eD;d1++){if(d1>cMD1)break;p1R(cls,si,twS,cp0,d1,3);if(gN>gNL)return;}
}
return;
}
let vO=lf*18,vL=VL[lf];
for(let i=0;i<vL;i++){let m=VM[vO+i];lMul(m,s,d);bRS[bC]=m;dfs(bC+1,MF[m],cpL18[m*40320+cp]);if(gN>gNL)return;}
}
const runS=(st,v,bT,d1m,d1M)=>{
cSt=st;cAx=v%3;cInv=(v/3)|0;cBL=bT;cBT=bT;cD1m=d1m;cD1M=d1M;cFP=-1;cMD1=st.l-1-bT;
if(d1m>cMD1)return;
if(!bT){
let V=st.v[v];cV=V;cBI=0;
let pk=fsR[(gSl(V)<<11)|gFl(V)],cls=pk>>4,si=pk&15,twS=twC[(gTw(V)<<4)|si],h=gP1(cls*2187+twS);
if(h>d1M)return;
let cp0=gP8(V,0),sD=h>d1m?h:d1m,eD=d1M<cMD1?d1M:cMD1;
for(let d1=sD;d1<=eD;d1++){if(d1>cMD1)break;p1R(cls,si,twS,cp0,d1,1);if(gN>gNL)return;}
return;
}
bCS.set(st.v[v]);dfs(0,6,gP8(st.v[v],0));
};
const SH=[[0,0,8,2e6],[0,9,9,2e6],[1,1,8,2e6],[2,2,8,2e6],[0,10,10,2e6],[1,9,9,2e6],[3,3,8,2e6],[0,11,11,4e6],[1,10,10,4e6],[2,9,9,4e6],[1,11,11,4e6],[2,10,10,4e6],[3,9,9,4e6],[4,4,8,4e6],[0,12,12,4e6],[1,12,12,2e7],[4,9,9,2e7],[3,10,10,2e7],[2,11,11,2e7],[5,5,8,2e7],[0,13,13,2e7],[1,13,13,6e7],[2,12,12,6e7],[6,6,7,24e6],[3,11,11,6e7],[4,10,10,6e7],[5,9,9,6e7],[0,14,14,6e7],[6,8,8,6e7],[1,14,14,6e7],[2,13,13,6e7],[3,12,12,6e7],[4,11,11,6e7],[5,10,10,6e7]];
const exV=(st,si,v,gM)=>{let[b,a,c,k]=SH[si];gNL=mn(gM,gN+k);runS(st,v,b,a,c);};
function solve(cubes){
gN=0;
let sts=cubes.map(o=>{let iv=inv(o);return{o,v:[o,cA(1,o),cA(2,o),iv,cA(1,iv),cA(2,iv)],b:null,l:25};});
gNC=0x3fffffff;for(let st of sts)fb(st);
gNC=131072;
for(let si=0;si<15&&!gAb;si++){
if(si===10&&nw()-T0>=CMS)return sts.map(s=>s.b??[]);
for(let st of sts){if(gAb||st.l<=(si<10?14:15))continue;for(let v=0;v<6&&!gAb;v++)exV(st,si,v,0x3fffffff);}
}
let BUD=136e6,CS=(BUD/6)|0,tSt=SH.length*6,nSt=new I32(sts.length).fill(90),nCo=CS;gN=0;gNC=131072;
while(gN<BUD&&!gAb){
if(gN>=nCo){while(gN>=nCo)nCo+=CS;if(nw()-T0>=CMS)break;}
let pk=-1,bPr=-1e9;
for(let i=0;i<sts.length;i++){
let ns=nSt[i],ln=sts[i].l;if(ns>=tSt||ln<=15)continue;
let si=(ns/6)|0;if(si>=29&&ln<=17)continue;
let ti=si<=20?(ln>=19?12e3:ln===18?11e3:ln===17?9e3:6e3):si<=23?(ln>=19?10500:ln===18?9500:ln===17?6e3:3500):si<=26?(ln>=19?9500:ln===18?8500:ln===17?5200:2500):si<=28?(ln>=19?9200:ln===18?7800:ln===17?4500:2e3):(ln>=19?6500:3500);
let pr=ti-ns;if(pr>bPr){bPr=pr;pk=i;}
}
if(pk<0)break;
let step=nSt[pk]++;exV(sts[pk],(step/6)|0,step%6,BUD);
}
return sts.map(s=>s.b??[]);
}
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
init();
const ids=rd(I).sort(),sols=solve(ids.map(id=>prs(rf(jn(I,id,'cube.txt'),'utf8').trim())));
for(let i=0;i<ids.length;i++){md(jn(O,ids[i]),{recursive:true});wf(jn(O,ids[i],'solution.txt'),sols[i].map(mN).join(' ')+'\n');}
