"""Cells for PowersFive/Low/Cell.lean: grows the tree of leaves of one cell, with exact integer bounds for the powers, and writes the Lean terms.
Boxes are integers (q0,q1,a0,a1,z0,z1,t0,t1) in the units 1/1000, 1/1000, 1/1024, 1/2048. The LP uses the same integer bounds as the kernel check."""
import sys, os, math, time, functools
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE]
import numpy as np, mpmath as mp
from low_q0 import BLeaf, QLeaf
import low_leafx as leafx, low_exact as lx
from low_exact import hx, pk
mp.mp.dps=60
UN=1<<30; S48=1<<48; R15=1<<15; U33=1<<33; PSI=2097152000
cd=lambda a,b:-((-a)//b)
@functools.lru_cache(None)
def powU(X,Y,q):
    g=math.gcd(X,Y); X//=g; Y//=g; K=int(mp.ceil(UN*mp.power(mp.mpf(X)/Y,mp.mpf(q)/1000)-mp.mpf(10)**-25)); assert X**q*UN**1000<=K**1000*Y**q; return K
@functools.lru_cache(None)
def powL(X,Y,q): K=int(mp.floor(UN*mp.power(mp.mpf(X)/Y,mp.mpf(q)/1000)+mp.mpf(10)**-25)); assert K**1000*Y**q<=X**q*UN**1000; return K
def logs(X,Y):
    x=mp.mpf(X)/Y; w=int(mp.ceil(S48*mp.power(x,mp.mpf(1)/R15))); v=int(mp.ceil(S48*mp.power(x,-mp.mpf(1)/R15))); assert X*S48**R15<=w**R15*Y and Y*S48**R15<=v**R15*X; return w,v
@functools.lru_cache(None)
def target(q0,q1,ex=False):
    """fields N D qm K K' w v w' v' T0 T1 of Tg"""
    if ex: N,D,qm=2,3,0
    else: qm=(q0+q1)//2; N,D=int(round(leafx.LD(1+qm/1000)[2]*10000)),10000
    M=D-N; K,K2=powL(N,D,qm),powL(M,D,qm); (w,v),(w2,v2)=logs(N,D),logs(M,D); W1=(4*N**3*M+4*N*M**3)*N; W2=(N**4+6*N*N*M*M)*M; u=1000*U33
    T0=81*(W1*K*(u+(qm-q0)*(S48-w))+W2*K2*(u+(qm-q0)*(S48-w2)))//(D**5*u); T1=81*(W1*K*(u-(q1-qm)*(v-S48))+W2*K2*(u-(q1-qm)*(v2-S48)))//(D**5*u)
    assert T1<=T0 and (q1-qm)*(v2-S48)<=u; return N,D,qm,K,K2,w,v,w2,v2,T0,T1
def bil(u0,u1,D,q0,q1):
    K=[powU(u0+u1,2*D,q) for q in (q0,q1)]; s=u0+u1; return K,[cd(K[i]*((1000-q)*s+2*q*u),1000*s) for u in (u0,u1) for i,q in enumerate((q0,q1))]
def rh(C,q0,q1): return [cd(4*(1000+(q0,q1)[i%2])*C[i]+(q1-q0)*max(C[i&2]-C[(i&2)+1],0),4000) for i in range(4)]
def line(a0,a1,q0,q1,Dd,E,S,r,A,B,which,ex):
    """VA, VB of the line through (0,b),(e,b) (which 0) or (e,b),(a-r,r) (which 1), as small as the checks allow"""
    a=(a0,a1); K,EQ=bil(E[0],E[1],1000*Dd,q0,q1); b=[(1000-a[j])*Dd for j in (0,1)]; e=[E[j]-b[j] for j in (0,1)]; s=[a[j]*S for j in (0,1)]; VA=[0]*4; VB=[0]*4
    if min(e)<0 or max(r[j]-(1000-a[j])*S for j in (0,1))>0 or max(r[j]-s[j] for j in (0,1))>0: return None
    for i in (0,1):
        q=(q0,q1)[i]/1000; raw=[]
        if ex and q0==0 and i==0:
            for j in (0,1): VA[2*j+i]=VB[2*j+i]=UN
            continue
        for j in (0,1):
            bb=1-a[j]/1000; ee=e[j]/(1000*Dd); rr=r[j]/(1000*S); aa=a[j]/1000; P=((0,bb),(ee,bb)) if which==0 else ((ee,bb),(aa-rr,rr)); (x1,y1),(x2,y2)=P; d=x1*y2-x2*y1; v1,v2=(x1+y1)**(1+q),(x2+y2)**(1+q)
            va,vb=((v1*y2-v2*y1)/d,(x1*v2-x2*v1)/d) if abs(d)>1e-7 else (aa**q,aa**q)
            if vb>va: va=vb=max(aa**q,0)
            raw.append((va,vb))
        f=1.; q_=lambda V,j:V[2*j+i]/UN
        for j in (0,1): f=max(f,q_(B,j)/raw[j][1],q_(EQ,j)*(e[j]+b[j])/(raw[j][0]*e[j]+raw[j][1]*b[j]),q_(A,j)*s[j]/(raw[j][0]*(s[j]-r[j])+raw[j][1]*r[j]))
        cr=lambda P,e,b:(q_(P,0)*(e[1]+b[1])+q_(P,1)*(e[0]+b[0]))/(raw[0][0]*e[1]+raw[0][1]*b[1]+raw[1][0]*e[0]+raw[1][1]*b[0])
        f=max(f,cr(EQ,e,b),cr(A,[s[j]-r[j] for j in (0,1)],r))
        for j in (0,1): VB[2*j+i]=int(math.ceil(raw[j][1]*f*UN))+2; VA[2*j+i]=max(int(math.ceil(raw[j][0]*f*UN))+2,VB[2*j+i])
    return K,EQ,VA,VB
def geo(L): return None
arr=lambda Q:[[Q[0]/UN,Q[2]/UN],[Q[1]/UN,Q[3]/UN]]          # [th][al]
def wrow(am):
    """second weight row (al,al,be,be)/16: al/be is the best fraction for 2b/a with be <= 40 that is not 1 and lies on the same side of 1"""
    r=2*(1-am)/am; return min(((x,be) for be in range(16,41) for x in (math.floor(r*be),math.ceil(r*be)) if x!=be and (x<be)==(r<1)),key=lambda y:abs(y[0]/y[1]-r))
class Mixin:
    def setup(s,box,k,kc,d1,tg,noex):
        q0,q1,a0,a1,z0,z1,t0,t1=s.ib=box; s.ik,s.ikc,s.id1=k,kc,d1; s.q0,s.q1,s.a0,s.a1=q0/1000,q1/1000,a0/1000,a1/1000; s.z0,s.z1,s.t0,s.t1=z0/1024,z1/1024,t0/2048,t1/2048
        s.k=k/1000; s.caps=[(kc/1000,d1/1000)] if kc else []; s.noex=noex; ex=q0==0 and not noex; s.tg=tg; am=(s.a0+s.a1)/2; al,be=wrow(am); s.om16=[(16,16),(al,be)]; s.om=[(1.,)*4,(al/16,al/16,be/16,be/16)]
        s.pd={}; ba=lambda m:((1000-a0)*m,(1000-a1)*m); Q={}
        for nm,(u0,u1),D in (('A',(a0,a1),1000),('B',ba(1),1000),('G',ba(2097152+z1*(t1-2048)),PSI),('V',ba(1024-z0),1024000)): s.pd[nm],Q[nm]=bil(u0,u1,D,q0,q1); Q['P'+nm]=rh(Q[nm],q0,q1)
        s.rowk=[]; s.M=[]; s.EQ={}
        ls=[]
        if kc: c=1000*kc+(1000-kc)*d1; ls.append((2,kc,[c-1000*(1000-a) for a in (a0,a1)],1,[d1,d1]))
        psi=PSI-z1*max(2048000-k*t0,0); ls.append((1,k*2097152,[1000*k*2097152-(1000-a)*psi for a in (a0,a1)],PSI*(1000-k),[1000*(1000-a)*(PSI-psi) for a in (a0,a1)]))
        for kind,Dd,E,S,r in ls:
            for wh in (0,1):
                x=line(a0,a1,q0,q1,Dd,E,S,r,Q['A'],Q['B'],wh,ex) if min(E)>0 else None
                if x is None: s.rowk.append(0); s.M.append((Q['A'],Q['A'])); continue
                s.EQ[kind]=x[:2]; s.rowk.append(kind); s.M.append(x[2:])
        while len(s.M)<4: s.M.append((Q['A'],Q['A'])); s.rowk.append(0)
        s.Q=Q; s.A=arr(Q['A']); s.B=arr(Q['B']); s.maj=[('a',s.A,s.A)]+[('l%d'%i,arr(x),arr(y)) for i,(x,y) in enumerate(s.M) if s.rowk[i]]; s.mi=[i for i in range(4) if s.rowk[i]]
        s.nc=len(s.caps); s.nm=len(s.maj); inA,inN=leafx.inA,leafx.inN; cl=lambda i:'V' if inA[i] and inN[i] else 'B' if inA[i] else 'G' if inN[i] else 'A'
        s.spec=[None if cl(i)=='A' else arr(Q[cl(i)]) for i in range(35)]; s.PR=[arr(Q['P'+cl(i)]) for i in range(35)]; s.T=[tg[9]/(81*UN),tg[10]/(81*UN)]; s._cols()
class NB(Mixin,BLeaf):
    def __init__(s,*a): s.setup(*a)
class NQ(Mixin,QLeaf):
    def __init__(s,*a): s.setup(*a)
def mk(box,k,kc,d1,tg,noex): return (NB if noex or box[0]>=200 else NQ)(box,k,kc,d1,tg,noex)     # multipliers affine in q for small q
def data(L):
    """integer data of a solved leaf, format of low_exact"""
    y=L.y; tI={tt:i for i,tt in enumerate(lx.TY)}; assert leafx.TY==lx.TY; q0,q1,a0,a1,z0,z1,t0,t1=L.ib; S=UN
    D=dict(q0=q0,q1=q1,a0=a0,a1=a1,z0=z0,z1=z1,t0=t0,t1=t1,k=L.ik,kc=L.ikc,d1=L.id1); D['nB']=(1000-D['kc'])*D['d1']; D['nA']=1000*D['kc']+D['nB']
    fl=lambda x:max(int(math.floor(x*S+1e-6)),0); ex=q0==0 and not L.noex; ys=(getattr(L,'y0',y),y)
    if ex: ys=(np.where(abs(ys[0]-np.round(ys[0]))<1e-6,np.round(ys[0]),ys[0]),y)      # exact values at q = 0
    D['w']=[fl(y[L.iw]) for y in ys]; D['m']=[[fl(v) for v in y[L.im:L.im+4]] for y in ys]; D['om']=L.om16; D['n']=[[fl(y[L.io+i]) for y in ys] for i in range(2)]
    pos={('x',None):0,('cap',0):1,('sel',None):2,('spec',None):3}; D['R']=[]
    for h,y in enumerate(ys):
        R={tt:[0]*8 for tt in lx.TY}
        for col,(i,kind,j) in enumerate(L.C): R[lx.TY[i]][(3 if j==0 else 4+L.mi[j-1]) if kind=='maj' else pos[(kind,j)]]+=fl(y[col])
        for tt in lx.TY:
            need=D['w'][h]+sum(m*x for m,x in zip(D['m'][h],tt)); d=need-sum(R[tt][3:])
            if ex and h==0: assert R[tt][:3]==[0,0,0]; R[tt][3+max(range(5),key=lambda j:R[tt][3+j])]+=d
            elif d>0: R[tt][3]+=d
        D['R'].append([R[tt] for tt in lx.ORD])
    Q=L.Q; D['C']=[pk(Q[c]) for c in ('A','B','G','V')]; D['P']=[pk(Q['P'+c]) for c in ('A','B','G','V')]; D['M']=[(pk(x),pk(z)) for x,z in L.M]
    T0,T1=L.tg[9:]; D['T']=pk([T0,T1]*2); D['TT']=pk([T0*(5000+q0)//1000,T1*(5000+q1)//1000]*2)
    t=lx.t; U,N,_=lx.sums(D); f1=1024*lx.W1(D); Sp=0; A=1000*U; B=(S*N+1000*f1)*lx.J1
    for e in lx.F5:
        if lx.inA(e) or lx.inN(e): continue
        for j in range(6): sh=lx.S4*lx.IX[e]+lx.W*j; Sp+=max((A>>sh)%t-(B>>sh)%t,0)<<sh
    D['S']=Sp; D['sg']=(0,1) if ex else (1,1); return D
def leaf_lean(L,D):
    f=lambda *v:', '.join(hx(x) for x in v); qd=lambda Q:'⟨%s⟩'%f(*Q); z=(1,[UN]*4); e=lambda kind:L.EQ.get(kind,((1,1),[1]*4)); p=L.pd
    return '.lf %s ⟨%s, %s, %s, %s, %s, %s⟩'%(lx.lean(D),f(L.ib[0],L.ib[1],*p['A'],*p['B'],*p['G'],*p['V']),qd(e(1)[1]),f(*e(1)[0]),qd(e(2)[1]),f(*e(2)[0]),f(*L.rowk))
def small(D):
    """size conditions of Leaf.small and chk; returns the names of the failing parts"""
    bad=[]; qs=lambda x:sum((x>>(lx.W*j))%lx.t for j in lx.PO)
    if max([qs(x) for x in D['C']+D['P']]+[qs(x) for M in D['M'] for x in M]+[qs(D['T']),qs(D['TT'])])>1<<40: bad.append('quad')
    if sum(map(sum,D['n']))+sum(D['w'])+sum(D['sg'])+sum(map(sum,D['m']))>1<<40: bad.append('mult')
    if sum(sum(r) for R in D['R'] for r in R)>1<<44: bad.append('rows')
    if sum(map(sum,D['om']))>128 or D['k']+D['kc']+D['d1']>3000: bad.append('om')
    return bad
def pcheck(L):
    """exact copy of pchk in PowersFive/Low/Pow.lean; returns the names of the failing parts"""
    q0,q1,a0,a1,z0,z1,t0,t1=L.ib; k,kc,d1=L.ik,L.ikc,L.id1; Q=L.Q; bad=[]; sub=lambda x,y:max(x-y,0)
    le=lambda x,y:all(u<=v for u,v in zip(x,y))
    def pw(X,Y,q,K): return X**q*UN**1000<=K**1000*Y**q
    def bilB(u0,u1,D,K,C): s=u0+u1; return u0>0 and u1>0 and D>0 and max(q0,q1)<=1000 and pw(s,2*D,q0,K[0]) and pw(s,2*D,q1,K[1]) and all(K[i]*((1000-q)*s+2*q*u)<=1000*s*C[2*j+i] for j,u in enumerate((u0,u1)) for i,q in enumerate((q0,q1)))
    def rhB(C,R): return all(4*(1000+(q0,q1)[i%2])*C[i]+(q1-q0)*sub(C[i&2],C[(i&2)+1])<=4000*R[i] for i in range(4))
    def v3(R,VA,VB,e,b): return all(R[2*j+i]*(e[j]+b[j])<=VA[2*j+i]*e[j]+VB[2*j+i]*b[j] for i in (0,1) for j in (0,1)) and all(R[i]*(e[1]+b[1])+R[2+i]*(e[0]+b[0])<=VA[i]*e[1]+VB[i]*b[1]+VA[2+i]*e[0]+VB[2+i]*b[0] for i in (0,1))
    def lineB(D,E,S,r,K,EQ,VA,VB):
        a=(a0,a1); c=[D>0 and S>0]+[(1000-a[j])*D<=E[j] and r[j]<=(1000-a[j])*S and r[j]<=a[j]*S for j in (0,1)]+[le(VB,VA),le(Q['B'],VB),bilB(E[0],E[1],1000*D,K,EQ),v3(EQ,VA,VB,[sub(E[j],(1000-a[j])*D) for j in (0,1)],[(1000-a[j])*D for j in (0,1)]),v3(Q['A'],VA,VB,[sub(a[j]*S,r[j]) for j in (0,1)],r)]
        return [i for i,x in enumerate(c) if not x]
    ba=lambda m:((1000-a0)*m,(1000-a1)*m)
    if not(q0<=q1 and a0>0 and t1>=2048): bad.append('box')
    for nm,(u0,u1),D in (('A',(a0,a1),1000),('B',ba(1),1000),('G',ba(2097152+z1*sub(t1,2048)),PSI),('V',ba(sub(1024,z0)),1024000)):
        if not bilB(u0,u1,D,L.pd[nm],Q[nm]): bad.append(nm)
        if not rhB(Q[nm],Q['P'+nm]): bad.append('P'+nm)
    psi=sub(PSI,z1*sub(2048000,k*t0)); c=1000*kc+(1000-kc)*d1
    for i,(r,(VA,VB)) in enumerate(zip(L.rowk,L.M)):
        if r==0:
            if not(le(Q['A'],VA) and le(Q['A'],VB)): bad.append(('row',i))
        elif r==1:
            if not(0<k<1000 and all((1000-a)*psi<=1000*k*2097152 for a in (a0,a1))): bad.append(('row',i,'dom'))
            x=lineB(k*2097152,[sub(1000*k*2097152,(1000-a)*psi) for a in (a0,a1)],PSI*(1000-k),[1000*(1000-a)*(PSI-psi) for a in (a0,a1)],*L.EQ[1],VA,VB)
            if x: bad.append(('row',i,'sel',x))
        else:
            if not(0<kc<1000 and all(1000*(1000-a)<=c for a in (a0,a1))): bad.append(('row',i,'dom'))
            x=lineB(kc,[sub(c,1000*(1000-a)) for a in (a0,a1)],1,[d1,d1],*L.EQ[2],VA,VB)
            if x: bad.append(('row',i,'cap',x))
    return bad
def noB(E,b):
    k,kc,d1,d0,_=E; q0,q1,a0,a1,z0,z1,t0,t1=b
    return a1*2097152<(1000-a1)*z0*t0 or 2048000<t0*k or (1000-a0)*z1*t1<d0*2097152 or (1000-kc)*d1*2097152<(1000-a1)*z0*max(2048000-kc*t1,0)
def nn(b): return (1000-b[2])*b[5]*b[7]<=b[2]*2097152
class Grow:
    """E=(k,kc,d1,d0,u)"""
    def __init__(s,E,thr=3e-4,tmax=600,minw=(1,1,1,8),log=None): s.E=E; s.thr=thr; s.t0=time.time(); s.tmax=tmax; s.minw=minw; s.n=0; s.lp=0; s.bad=[]; s.log=log; s.val=[]; s.memo={}; s.rej=[]
    def solve(s,b,tg):
        if (b,tg) in s.memo: return s.memo[b,tg]
        k,kc,d1,d0,u=s.E; s.lp+=1
        if not nn(b): r=(None,None)
        else:
            L=mk(b,k,kc,d1,tg,u); v=L.solve(); r=(v,L if v is not None else None)
        s.memo[b,tg]=r; return r
    def grow(s,b,tg):
        if noB(s.E,b): return ('no',)
        if s.bad and s.bad[-1][0]=='time': return None
        if time.time()-s.t0>s.tmax: s.bad.append(('time',b)); return None
        v,L=s.solve(b,tg)
        if v is not None and v>s.thr:
            D=data(L); c=lx.check(D,False); pb=pcheck(L)+small(D)
            if pb: s.rej.append(('pow',b,pb))
            elif all(c): s.n+=1; s.val.append(v); s.memo.clear(); return ('lf',L,D)
            if not pb and not all(c): s.rej.append(('chk',b,v,c))
        best=None; ex0=b[0]==0 and not s.E[4]
        for i,(nm,U) in enumerate((('sq',4),('sa',4),('sz',64),('st',64))):
            lo,hi=b[2*i],b[2*i+1]
            if hi-lo<2*s.minw[i]: continue
            U=min(U,2**int(math.log2(max((hi-lo)//4,1)))) if i>1 else 1
            c=int(round((lo+hi)/2/U))*U
            if not lo<c<hi: continue
            ch=[b[:2*i]+iv+b[2*i+2:] for iv in ((lo,c),(c,hi))]; tgs=[target(*x[:2],x[0]==0 and not s.E[4]) for x in ch] if i==0 else [tg,tg]; sc=[]
            for x,g in zip(ch,tgs):
                if noB(s.E,x): sc.append(.05); continue
                u=s.solve(x,g)[0]; sc.append(-9 if u is None else min(u,.05))
            z=min(sc)+.3*max(sc)
            if best is None or z>best[0]: best=(z,nm,c,ch,tgs)
        if best is None: s.bad.append((b,v)); return None
        _,nm,c,ch,tgs=best; l=s.grow(ch[0],tgs[0]); r=s.grow(ch[1],tgs[1]) if len(s.bad)<4 else None; return (nm,c,tgs if nm=='sq' else None,l,r)
def tgl(g): return '⟨%s⟩'%', '.join(hx(x) for x in g)
def lean(t):
    if t[0]=='no': return '.no'
    if t[0]=='lf': return leaf_lean(t[1],t[2])
    return '.%s %d %s(%s) (%s)'%(t[0],t[1],'' if t[2] is None else ' '.join(tgl(g) for g in t[2])+' ',lean(t[3]),lean(t[4]))
def full(t):
    """no open box in the tree"""
    return t is not None and (t[0] in ('no','lf') or full(t[3]) and full(t[4]))
def envl(E): return '⟨%d, %d, %d, %d, %s⟩'%(*E[:4],'true' if E[4] else 'false')
if __name__=='__main__':
    # corner leaves: ze in [1/16, 1]
    out=[]
    for k,a0,a1 in ((560,661,667),(540,666,679)):
        E=(k,0,1000,0,True); tg=target(0,11); t1=cd(2048000,k); G=Grow(E,tmax=100); b=(0,11,a0,a1,64,1024,2048,t1); t=G.grow(b,tg); print(E,b,'leaves',G.n,'LPs',G.lp,'bad',G.bad,'least LP value %.4f'%min(G.val or [0]),flush=True); out.append((E,b,tg,t))
    assert all(full(o[3]) for o in out); f=open(os.path.join(HERE,'..','PowersFive','Low','Outer.lean'),'w')
    f.write('import PowersFive.Low.Cell\n\n/-!\n# The two leaves for `ze ≥ 1/16` next to the corner (`gen5/low_cell.py`)\n-/\n\nset_option maxRecDepth 100000\n\nnamespace PowersFive.Low.Outer\n\n')
    f.write('def tg : Tg := %s\n\ntheorem tg_ok : tgB 0 11 tg = true := by decide +kernel\n\n'%tgl(out[0][2]))
    for n,(E,b,tg,t) in enumerate(out): f.write('def e%d : Env := %s\n\ndef t%d : Tr := %s\n\ntheorem t%d_ok : t%d.ok e%d tg.T0 tg.T1 %s = true := by decide +kernel\n\n'%(n,envl(E),n,lean(t),n,n,n,' '.join(map(str,b))))
    f.write('''/-- Certificates with a uniform slack for `ze ≥ 1/16`; `p = 1` is included. -/
theorem outer {p a k ze th X Z : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ 101 / 100)
    (hk : 661 / 1000 ≤ a ∧ a ≤ 2 / 3 ∧ k = 14 / 25 ∨ 2 / 3 ≤ a ∧ a ≤ 678 / 1000 ∧ k = 27 / 50) (hz : 1 / 16 ≤ ze) (hz1 : ze ≤ 1) (ht : 1 ≤ th) (htk : th * k ≤ 1)
    (eZ : Z = ze * (1 - a)) (eX : X = a - th * Z) : PowersFive.Dual.CertS 1024 sig p a k X Z [] := by
  have hT := tok tg_ok
  have cap : ∀ τ ∈ PowersFive.Dual.tys, ∀ c : Fin 4 → ℝ, ∀ k' : ℝ, 0 ≤ a → PowersFive.Dual.Point a k' X Z [] τ c → c 2 + c 3 ≤ 1 := fun τ _ c k' ha hc => by
    have u2 := hc.le 2
    have u3 := hc.le 3
    simp only [PowersFive.Dual.atoms, Matrix.cons_val] at u2 u3
    linarith
  have hZ1 : ∀ {l : ℝ}, 0 ≤ l → l ≤ a → a ≤ 1 → ze * (1 - a) ≤ 1 - l := fun hl h h' => by
    have := mul_le_mul_of_nonneg_right hz1 (sub_nonneg.2 h'); linarith
  rcases hk with ⟨a1, a2, ek⟩ | ⟨a1, a2, ek⟩
  · have e : k = (e0.k : ℕ) / 1000 := by rw [ek]; norm_num [e0]
    have hz' := hZ1 (l := 661 / 1000) (by norm_num) a1 (by linarith)
    have t1 : th ≤ 25 / 14 := by rw [ek] at htk; linarith
    have hz0 : 0 ≤ ze * (1 - a) := mul_nonneg (by linarith) (by linarith)
    have X0 : 0 ≤ X := by
      have := mul_le_mul t1 hz' hz0 (by norm_num)
      rw [eX, eZ]; linarith
    have hX : X ≤ a := by rw [eX, eZ]; have := mul_nonneg (show 0 ≤ th by linarith) hz0; linarith
    have := t0.ok_cert (H := []) t0_ok hT (p := p) (a := a) (ze := ze) (th := th) (X := X) (Z := Z)
      ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by linarith, hz1, ht, by rw [← e]; exact htk, eZ, eX, X0, by simp only [e0]; push_cast; linarith, by simp only [e0]; rw [eZ]; push_cast; linarith⟩
      (fun τ hτ c hc => by have := cap τ hτ c _ (by linarith) hc; simp only [e0]; push_cast; linarith)
    rw [← e] at this
    simpa [Env.sl, e0] using this
  · have e : k = (e1.k : ℕ) / 1000 := by rw [ek]; norm_num [e1]
    have hz' := hZ1 (l := 2 / 3) (by norm_num) a1 (by linarith)
    have t2 : th ≤ 50 / 27 := by rw [ek] at htk; linarith
    have hz0 : 0 ≤ ze * (1 - a) := mul_nonneg (by linarith) (by linarith)
    have X0 : 0 ≤ X := by
      have := mul_le_mul t2 hz' hz0 (by norm_num)
      rw [eX, eZ]; linarith
    have hX : X ≤ a := by rw [eX, eZ]; have := mul_nonneg (show 0 ≤ th by linarith) hz0; linarith
    have := t1.ok_cert (H := []) t1_ok hT (p := p) (a := a) (ze := ze) (th := th) (X := X) (Z := Z)
      ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by linarith, hz1, ht, by rw [← e]; exact htk, eZ, eX, X0, by simp only [e1]; push_cast; linarith, by simp only [e1]; rw [eZ]; push_cast; linarith⟩
      (fun τ hτ c hc => by have := cap τ hτ c _ (by linarith) hc; simp only [e1]; push_cast; linarith)
    rw [← e] at this
    simpa [Env.sl, e1] using this

/-- `PowersFive.Low.Corner.OuterCorner`, written out. -/
theorem outer_corner : ∀ P₀ : ℝ, 1 < P₀ → ∃ K σ : ℝ, 0 < σ ∧ ∀ p a k ze th X Z : ℝ, P₀ ≤ p → p ≤ 101 / 100 →
    (661 / 1000 ≤ a ∧ a ≤ 2 / 3 ∧ k = 14 / 25 ∨ 2 / 3 ≤ a ∧ a ≤ 678 / 1000 ∧ k = 27 / 50) →
    1 / 16 ≤ ze → ze ≤ 1 → 1 ≤ th → th * k ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → PowersFive.Dual.CertS K σ p a k X Z [] :=
  fun _ h => ⟨1024, sig, sig_pos, fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => outer (h.le.trans h1) h2 h3 h4 h5 h6 h7 h8 h9⟩

end PowersFive.Low.Outer
'''); f.close()
