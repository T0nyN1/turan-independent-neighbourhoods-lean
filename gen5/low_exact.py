"""Exact integer data of a leaf from the LP solution, and an exact check in Python (same formulas as PowersFive/Low/Check.lean)."""
import sys, os, math
sys.path[:0]=[os.path.dirname(os.path.abspath(__file__))]
from low_const import *
import numpy as np
S=1<<30; t=1<<W; J1=(1+t)*(1+t**3); ORD=[t_ for c in range(4) for t_ in TY if cls(t_)==c]; PO=(0,1,3,4)
def pk(v): return sum(int(x)*t**j for j,x in zip(PO,v))
def cor(M,up=True,u=S,ex=False):
    """[th][al] -> packed, rounded up or down; ex: the values for theta = 0 are exact"""
    f=(lambda x:math.ceil(x*u)+2) if up else (lambda x:math.floor(x*u)-2)
    def g(x):
        assert abs(x*u-round(x*u))<1e-4 and (x==0 or not up or abs(x-1)<1e-12),x; return round(x*u)
    g=g if ex else f
    return pk([g(M[0][0]),f(M[1][0]),g(M[0][1]),f(M[1][1])])
pr=lambda v:v[0]+v[1]*t
def data(L,om16):
    """L: solved BLeaf whose weights are om16/16"""
    y=L.y; tI={tt:i for i,tt in enumerate(sorted(TY))}; import low_leafx as leafx; assert leafx.TY==sorted(TY)
    n1000=lambda x:int(round(x*1000)); D={}
    q0,q1,a0,a1=(n1000(v) for v in (L.q0,L.q1,L.a0,L.a1)); D.update(q0=q0,q1=q1,a0=a0,a1=a1,z0=int(round(L.z0*1024)),z1=int(round(L.z1*1024)),t0=int(round(L.t0*2048)),t1=int(round(L.t1*2048)))
    for nm,v,d in (('q0',L.q0,1000),('q1',L.q1,1000),('a0',L.a0,1000),('a1',L.a1,1000),('z0',L.z0,1024),('z1',L.z1,1024),('t0',L.t0,2048),('t1',L.t1,2048)): assert abs(D[nm]/d-v)<1e-12,(nm,v)
    D['k']=n1000(L.k); D['kc'],D['d1']=(n1000(L.caps[0][0]),n1000(L.caps[0][1])) if L.caps else (0,1000)
    D['nB']=(1000-D['kc'])*D['d1']; D['nA']=1000*D['kc']+D['nB']
    fl=lambda x:max(int(math.floor(x*S+1e-6)),0); ex=L.q0==0 and not getattr(L,'noex',False); ys=(getattr(L,'y0',y),y)
    D['w']=[fl(y[L.iw]) for y in ys]; D['m']=[[fl(v) for v in y[L.im:L.im+4]] for y in ys]
    D['om']=om16; D['n']=[[fl(y[L.io+i]) for y in ys] for i in range(2)]
    pos={('x',None):0,('cap',0):1,('sel',None):2,('spec',None):3}; D['R']=[]
    for h,y in enumerate(ys):
        R={tt:[0]*8 for tt in TY}
        for col,(i,kind,j) in enumerate(L.C):
            q=3+j if kind=='maj' else pos[(kind,j)]          # row 0 is s^p <= A s; rows 1.. as in L.maj
            R[TY[i]][q]+=fl(y[col])
        for tt in TY:
            need=D['w'][h]+sum(m*x for m,x in zip(D['m'][h],tt)); d=need-sum(R[tt][3:])
            if ex and h==0: assert R[tt][:3]==[0,0,0]; R[tt][3+max(range(5),key=lambda j:R[tt][3+j])]+=d
            elif d>0: R[tt][3]+=d
        D['R'].append([R[tt] for tt in ORD])
    zero=[[0.,0.],[0.,0.]]; i0=lambda c:[i for i,tt in enumerate(TY) if cls(tt)==c][0]
    D['C']=[cor(L.spec[i0(c)] or L.A,ex=ex) for c in range(4)]; D['P']=[cor(L.PR[i0(c)]) for c in range(4)]
    M=[(cor(m[1],ex=ex),cor(m[2],ex=ex)) for m in L.maj[1:]]; M+=[(cor(zero),cor(zero))]*(4-len(M))       # unused rows: only trivial numbers with multiplier 0
    D['M']=M; D['T']=cor([[L.T[0]]*2,[L.T[1]]*2],False,81*S,ex); D['TT']=cor([[L.T[0]*(5+L.q0)]*2,[L.T[1]*(5+L.q1)]*2],False,81*S,ex)
    # S'
    U,N,_=sums(D); f1=1024*W1(D); Sp=0; A=1000*U; B=(S*N+1000*f1)*J1
    for e in F5:
        if inA(e) or inN(e): continue
        for j in range(6):
            sh=S4*IX[e]+W*j; Sp+=max((A>>sh)%t-(B>>sh)%t,0)<<sh
    D['S']=Sp; D['sg']=(0,1) if ex else (1,1); return D
def sums(D):
    U=N=R=0; m=[a+b*t for a,b in zip(*D['m'])]
    for k in (0,1):
        for tt,r in zip(ORD,D['R'][k]): assert D['w'][k]+sum(a*b for a,b in zip(D['m'][k],tt))<=sum(r[3:])
    for tt,r0,r1 in zip(ORD,*D['R']):
        r=[a+b*t for a,b in zip(r0,r1)]
        x,wc,y=r[:3]; v=r[3:]; c=cls(tt); VA=v[0]*D['C'][c]+sum(v[i+1]*D['M'][i][0] for i in range(4)); VB=v[0]*D['C'][c]+sum(v[i+1]*D['M'][i][1] for i in range(4)); P=D['P'][c]
        sh=[S4*IX[succ(tt,i)] for i in range(4)]; mm=mlt(tt)
        for i in range(4):
            U+=mm*(((VA if i<2 else VB)+P*m[i])<<sh[i]); N+=mm*((x*1000+wc*D['kc']+y*D['k'] if i<2 else 1000*(x+wc+y))<<sh[i])
            R+=mm*((x*10**6+wc*D['nA']+(y*D['k']*1000 if i==0 else 0) if i<2 else wc*D['nB']+(y*10**6 if i==2 else 0))<<sh[i])
    return U,N,R
def W1(D): return sum(pr(n)*sum(mlt(e)*al**(e[0]+e[1])*be**(e[2]+e[3])<<(S4*IX[e]) for e in F5) for n,(al,be) in zip(D['n'],D['om']))
def dle(a,b,n):
    H=(t//2)*((t**n-1)//(t-1)); return (H+b-a)&H==H
def check(D,verbose=False):
    U,N,R=sums(D); f1=1024*W1(D); onE=sum(CST); Sp=D['S']
    ok1=dle(1000*U,(S*N+1000*f1)*J1+Sp+NOCC,336); ok0=dle(Sp,(1<<200)*((t**336-1)//(t-1)),336)
    Kt=(1<<120)*onE*(1+t)*J1+10**6*(pr(D['w'])*D['T']*onE+D['TT']*sum((a+b*t)*e for a,b,e in zip(*D['m'],EI)))-((81*S*R+40*10**6*f1)*J1+81000*Sp)
    if Kt<0: return ok0,ok1,False
    st=[1,3,21,126]; X=[t**s for s in st]; b=(1000-D['a0'])+(1000-D['a1'])*X[1]; bz=b*(D['z0']+D['z1']*X[2]); u1=bz*(D['t0']+D['t1']*X[3]); o3=2048*(1+X[3]); u2=bz*o3
    u3=b*((1024-D['z0'])+(1024-D['z1'])*X[2])*o3; u0=(D['a0']+D['a1']*X[1])*1024*(1+X[2])*o3-u1; u=[u0,u1,u2,u3]
    E=sum((Kt>>(S4*IX[e]))%(1<<S4)*math.prod(u[i]**e[i] for i in range(4)) for e in F5); ones5=((1+X[1])*(1+X[2])*(1+X[3]))**5*J1
    B=((1<<120)*(1+t)+pr(D['sg']))*2097152000**5*ones5; ok2=dle(B,E,756)
    if verbose:
        B0=(1<<120)*(1+t)*2097152000**5*ones5; ref=(1+t)*ones5
        dg=[((E+(1<<319)*((t**756-1)//(t-1))-B0)>>(W*j))%t-(1<<319) for j in range(756)]; ref=[(ref>>(W*j))%t for j in range(756)]
        for h in range(3): print('theta^%d smallest slack %.3g'%(h,min(x/(r*2097152000**5*81*S*S*10**6) for x,r in zip(dg[h::3],ref[h::3]))),end=' ')
    return ok0,ok1,ok2
hx=lambda n:'%#x'%n if n>9 else '%d'%n
def lean(D):
    def rw(R):
        l='.nil'
        for r in reversed(R): l='.cons '+' '.join(hx(x) for x in r)+' (%s)'%l
        return l
    qd=lambda n:'⟨%s⟩'%', '.join(hx((n>>(W*j))%t) for j in PO); f=lambda *v:', '.join(hx(x) for x in v); same=D['R'][0]==D['R'][1]
    b='⟨%s, %s, %s, %s, %s, %s, %s, %s⟩'%('r, r' if same else rw(D['R'][0])+', '+rw(D['R'][1]),f(*D['w'],*(x for p in zip(*D['m']) for x in p)),', '.join(qd(z) for c in range(4) for z in (D['C'][c],D['P'][c])),', '.join(qd(z) for M in D['M'] for z in M),
        f(D['k'],D['kc'],D['d1'],*D['om'][0],*D['om'][1],*D['n'][0],*D['n'][1]),qd(D['T']),qd(D['TT']),f(D['a0'],D['a1'],D['z0'],D['z1'],D['t0'],D['t1'],*D['sg']))
    return '(let r : Rw := %s; %s)'%(rw(D['R'][0]),b) if same else b
