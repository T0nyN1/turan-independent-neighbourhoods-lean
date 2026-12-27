"""Exact-type leaf: multipliers constant on a box (q,a,ze,th); everything affine in theta (q) and alpha (a) through corner values.
Atoms in the order of PowersFive.Dual: 0 = A&N(S) (X), 1 = A\\N(S), 2 = B&N(S) (Z), 3 = B\\N(S).
steps: list of caps (k1,d1): k1 x + y <= k1 a + (1-k1) d1 for all; selection slope k."""
import numpy as np, itertools, sys, time, warnings; warnings.filterwarnings('ignore')
import math
from math import factorial, comb
from scipy.optimize import linprog, minimize_scalar
from scipy.sparse import csr_matrix, hstack, vstack, identity
L1=40/81
TY=[t for t in itertools.product(range(5),repeat=4) if sum(t)==4]; IT={t:i for i,t in enumerate(TY)}
ET=[t for t in itertools.product(range(6),repeat=4) if sum(t)==5 and t[2]+t[3]>0 and t[1]+t[3]>0]; NE=len(ET)
inA=[t[2]+t[3]==0 for t in TY]; inN=[t[1]+t[3]==0 for t in TY]
def mlt(t):
    r=factorial(sum(t))
    for x in t: r//=factorial(x)
    return r
MT=np.array([mlt(t) for t in TY],float); ME=np.array([mlt(t) for t in ET],float); TA=np.array(TY); EA=np.array(ET)
def pred(e,i): e=list(e); e[i]-=1; return IT[tuple(e)]
def F(p,a):
    b=1-a; return 4*a**3*b*a**p+(a**4+6*a*a*b*b)*b**p+4*a*b**3*a**p
_L={}
def LD(p):
    """L(p), L'(p)"""
    p=round(p,10)
    if p not in _L:
        r=minimize_scalar(lambda a:-F(p,a),bounds=(.6,.93),method='bounded',options=dict(xatol=1e-13)); a=r.x; b=1-a
        _L[p]=(-r.fun,(4*a**3*b+4*a*b**3)*a**p*np.log(a)+(a**4+6*a*a*b*b)*b**p*np.log(b),a)
    return _L[p]
EPS=1e-9
class Leaf:
    def __init__(s,box,k,caps,tight=False):
        (s.q0,s.q1),(s.a0,s.a1),(s.z0,s.z1),(s.t0,s.t1)=box; s.k=k; s.caps=caps; s.box=box; am=(s.a0+s.a1)/2; dq=s.q1-s.q0
        cor=lambda f:[[f(th,al) for al in (0,1)] for th in (0,1)]; Q=(s.q0,s.q1); Aa=(s.a0,s.a1)
        ep=[0. if x==0 else EPS for x in Q]; up=lambda base,slope,lim: (lambda th,al: base**Q[th]*(1+Q[th]*slope*(Aa[al]-am)/base)+ep[th])
        A=cor(up(am,1.,0)); Bb=cor(up(1-am,-1.,0))
        zc=[(a,z,t) for a in Aa for z in (s.z0,s.z1) for t in (s.t0,s.t1)]
        g=max((1-a)*z*t+(1-a)*(1-z) for a,z,t in zc); u3=(1-s.a0)*(1-s.z0); G=cor(lambda th,al:g**Q[th]+ep[th]); U3=cor(lambda th,al:max(u3,1e-9)**Q[th]+ep[th])
        s.maj=[('a',A,A)]                                                  # (name, M0 corners, M1 corners)
        lines=[(k1,lambda a,k1=k1,d1=d1:(1-k1)*d1) for k1,d1 in caps]+[(k,lambda a:max((1-a)*z*(1-k*t) for z in (s.z0,s.z1) for t in (s.t0,s.t1)))]
        for j,(kj,hf) in enumerate(lines):
            ver=lambda a:(lambda r,e:[(a,0.),(a-r,r),(e,1-a),(0.,1-a)])(min(max(hf(a),0)/(1-kj),1-a),min(max(a-(1-a-max(hf(a),0))/kj,0.),2*a-1))
            for nm in ('E1','E2'):
                M=[[None,None],[None,None]]
                for th in (0,1):
                    p=1+Q[th]
                    def raw(a):
                        V=ver(a); (x1,y1),(x2,y2)=(V[3],V[2]) if nm=='E1' else (V[2],V[1])
                        if nm=='E1' and x2<1e-3: x1,y1,x2,y2=0.,1-a,a,1-a
                        if nm=='E2' and abs(x1-x2)<1e-3: x1,y1,x2,y2=a,0.,a-(1-a),1-a
                        v1=(x1+y1)**p; v2=(x2+y2)**p; d=x1*y2-x2*y1; return (v1*y2-v2*y1)/d,(x1*v2-x2*v1)/d
                    m=[raw(s.a0),raw(s.a1)]; f=1.
                    for al in np.linspace(0,1,21):
                        a=s.a0+al*(s.a1-s.a0); M0=(1-al)*m[0][0]+al*m[1][0]; M1=(1-al)*m[0][1]+al*m[1][1]
                        for x,y in ver(a): f=max(f,(x+y)**p/(M0*x+M1*y))
                    for al in (0,1): M[th][al]=(m[al][0]*f+ep[th],m[al][1]*f+ep[th])
                s.maj.append(('%s_%d'%(nm,j),[[M[t][l][0] for l in (0,1)] for t in (0,1)],[[M[t][l][1] for l in (0,1)] for t in (0,1)]))
        # caps for the types
        s.nc=len(caps); s.nm=len(s.maj); s.cols=[]                         # per type: list of (kind, index)
        s.spec=[U3 if inA[i] and inN[i] else Bb if inA[i] else G if inN[i] else None for i in range(35)]
        s.PR=[]
        for i in range(35):
            C=s.spec[i] or A; s.PR.append([[ (1+Q[th])*C[th][al]+dq/4*max(C[0][al]-C[1][al],0)+EPS for al in (0,1)] for th in (0,1)])
        pm=1+(s.q0+s.q1)/2; l,dl,_=LD(pm); s.T=[l-dl*dq/2-EPS,l+dl*dq/2-EPS] if s.q0>0 else [L1,L1+dq*LD(1+1e-9)[1]-EPS]; s.A=A; s.B=Bb
        s.om=[(1.,1.,1.,1.),(round(2*(1-am)/am,3),)*2+(1.,1.)]
        s._cols()
    def _cols(s):
        """variables: per type x (s<=a), cap rows, selection row, majorants; then nu, w, mu.  coefficient tensors"""
        C=[]        # each: (type, dict i->[th][al] coefficient in 5 c_eps/eps_i ..., rhs kind)
        for i in range(35):
            C.append((i,'x',None)); 
            for j in range(s.nc): C.append((i,'cap',j))
            C.append((i,'sel',None))
            if s.spec[i]: C.append((i,'spec',None))
            if not inA[i]:
                for m in range(s.nm): 
                    if not(inN[i] and m==0): C.append((i,'maj',m))
        s.C=C; n=len(C); s.ny=n+len(s.om)+1+4; s.io=n; s.iw=n+len(s.om); s.im=s.iw+1
        s.c=np.zeros((2,2,NE,s.ny)); s.J=np.zeros((35,s.ny))
        succ=[[ (tuple(TY[i][j]+(j==r) for j in range(4))) for r in range(4)] for i in range(35)]; IE={e:i for i,e in enumerate(ET)}
        def add(col,i,co,th,al):
            for r in range(4):
                e=IE.get(succ[i][r])
                if e is not None and co[r]: s.c[th,al,e,col]+=ET[e][r]*co[r]/5
        for col,(i,kind,j) in enumerate(C):
            for th in (0,1):
                for al in (0,1):
                    if kind=='x': co=(-1,)*4
                    elif kind=='cap': co=(-s.caps[j][0],)*2+(-1,-1)
                    elif kind=='sel': co=(-s.k,)*2+(-1,-1)
                    elif kind=='spec': co=(s.spec[i][th][al],)*4
                    else: co=(s.maj[j][1][th][al],)*2+(s.maj[j][2][th][al],)*2
                    add(col,i,co,th,al)
            if kind in('spec','maj'): s.J[i,col]=-1
        for i in range(35):
            s.J[i,s.iw]=1
            for r in range(4):
                s.J[i,s.im+r]=TY[i][r]
                for th in (0,1):
                    for al in (0,1): co=[0]*4; co[r]=s.PR[i][th][al]; add(s.im+r,i,co,th,al)
        for m,om in enumerate(s.om): s.c[:,:,:,s.io+m]-=np.prod(np.array(om)[None]**EA,axis=1)[None,None]
    def rows(s,Z,th):
        """at points (al,ze,t): bound row (y part), P_eps*(1-al), P_eps*al, norm row"""
        al,ze,t=Z.T; a=s.a0+al*(s.a1-s.a0); b=1-a; X=a-b*ze*t; u=np.stack([X,a-X,b*ze,b*(1-ze)],1); N=len(Z)
        Pt=MT*np.prod(u[:,None]**TA[None],axis=2); Pe=ME*np.prod(u[:,None]**EA[None],axis=2); R=np.zeros((N,s.ny)); hs=s.k*X+b*ze
        for col,(i,kind,j) in enumerate(s.C):
            if kind=='x': R[:,col]=Pt[:,i]*a
            elif kind=='cap': R[:,col]=Pt[:,i]*(s.caps[j][0]*a+(1-s.caps[j][0])*s.caps[j][1])
            elif kind=='sel': R[:,col]=Pt[:,i]*hs
        for m,om in enumerate(s.om): R[:,s.io+m]=L1*(u@np.array(om))**5
        nrm=np.zeros((N,s.ny)); nrm[:,s.iw]=1; nrm[:,s.im:]=(5+(s.q0,s.q1)[th])*u
        return R,Pe*(1-al)[:,None],Pe*al[:,None],nrm
    def solve(s,grid=(3,4,3)):
        g=[0.5-0.5*np.cos(np.pi*np.arange(n)/(n-1)) if n>1 else np.array([.5]) for n in grid]
        Z=np.array(list(itertools.product(g[0],s.z0+(s.z1-s.z0)*g[1],s.t0+(s.t1-s.t0)*g[2]))); K=len(Z); ny=s.ny; n=ny+4*NE+1; A=[];B=[]
        for th in (0,1):
            for al in (0,1):
                M=np.zeros((NE,n)); M[:,:ny]=s.c[th,al]; o=ny+(2*th+al)*NE; M[np.arange(NE),o+np.arange(NE)]=-1; A.append(M); B.append(np.zeros(NE))
        M=np.zeros((35,n)); M[:,:ny]=s.J; A.append(M); B.append(np.zeros(35)); qm=(s.q0+s.q1)/2
        for th in (0,1):
            R,P0,P1,nr=s.rows(Z,th); M=np.zeros((K,n)); M[:,:ny]=(R-s.T[th]*nr)/qm; o=ny+2*th*NE; M[:,o:o+NE]=P0/qm; M[:,o+NE:o+2*NE]=P1/qm; M[:,-1]=1; A.append(M); B.append(np.zeros(K))
        zc=np.array([[.5,(s.z0+s.z1)/2,(s.t0+s.t1)/2]]); eq=np.zeros((1,n)); eq[0,:ny]=s.rows(zc,0)[3][0]
        c=np.zeros(n); c[-1]=-1; A=np.concatenate(A)
        r=linprog(c,A_ub=csr_matrix(A),b_ub=np.concatenate(B),A_eq=csr_matrix(eq),b_eq=[1.],bounds=[(0,None)]*(n-1)+[(None,.05)],method='highs')
        if r.status: return None
        s.t=-r.fun; s.y=r.x[:ny]; return s.t
    def value(s,Z,th,y=None):
        """slack/q at points"""
        y=s.y if y is None else y; R,P0,P1,nr=s.rows(Z,th); sg=[np.maximum(s.c[th,al]@y,0) for al in (0,1)]
        return (s.T[th]*(nr@y)-R@y-P0@sg[0]-P1@sg[1])/((s.q0+s.q1)/2)
if __name__=='__main__':
    import json
    F0=json.load(open('f_26.json')); rng=np.random.default_rng(0)
    for rec in F0[:4]:
        for st in (0,1):
            for lf in rec['steps'][st]['leaves'][:5]:
                lo,hi,v0,w,nz=lf; ch=rec['chain']; k=ch[st][1]; caps=[(c[1],c[2]) for c in ch[:st]]; t=time.time()
                L=Leaf(list(zip(lo,hi)),k,caps); v=L.solve(); tt=time.time()-t; Z=np.stack([rng.random(400),lo[2]+(hi[2]-lo[2])*rng.random(400),lo[3]+(hi[3]-lo[3])*rng.random(400)],1)
                print(np.round(lo,3),np.round(np.array(hi)-lo,3),'robust %.4f'%v0,'leafx %s'%(None if v is None else round(v,4)),'min random %.4f'%min(L.value(Z,0).min(),L.value(Z,1).min()) if v is not None else '','nnz',int((L.y>1e-9).sum()) if v is not None else '','%.2fs'%tt,flush=True)
