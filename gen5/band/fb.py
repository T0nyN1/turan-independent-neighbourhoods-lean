"""final band regions: band.py with boxes for lam, rho^q that are proved in Lean (PowersFive/Low/Band/Base.lean)"""
import band
from band import *
T=Fr(2,3)
class PR:
    """bound for the sum of absolute coefficients, denominator, formal degrees (as `ev` with ab = true)"""
    __slots__=('n','d','e')
    def __init__(s,n,d=1,e=(0,)*5): s.n,s.d,s.e=n,d,e
    @staticmethod
    def of(x):
        if isinstance(x,PR): return x
        x=Fr(x); return PR(abs(x.numerator),x.denominator)
    def __add__(a,b):
        b=PR.of(b); g=math.gcd(a.d,b.d); m=tuple(map(max,a.e,b.e)); return PR(a.n*(b.d//g)*2**(sum(m)-sum(a.e))+b.n*(a.d//g)*2**(sum(m)-sum(b.e)),a.d*(b.d//g),m)
    __radd__=__sub__=__rsub__=__add__
    def __neg__(a): return a
    def __mul__(a,b):
        b=PR.of(b)
        if a.n==0 or b.n==0: return PR(0)
        return PR(a.n*b.n,a.d*b.d,tuple(x+y for x,y in zip(a.e,b.e)))
    __rmul__=__mul__
N0=250
class FR(Reg):
    def __init__(s,*a,**k):
        super().__init__(*a,**k); r=float(s.rho); s.c1=dn(N0*(1-r**(1/N0))-1e-7,10**4)
        assert s.rho<=(1-s.c1/N0)**N0; s.c2=up(float(s.c1)**2/2,10**4); s.l0=Fr(693147,10**6)
        if s.unitA:
            D=s.dr[1]; assert s.dr[0]>=0; Mh=Fr(693148,10**6)+Fr(9,2)*D+10*D*D; s.Mh=Mh
            s.lb=(dn(s.l0-Fr(9,8)*D*D-s.q1/2*Mh**2,10**4),up(Fr(693148,10**6)+10*D*D-s.q0*s.l0**2*(Fr(1,2)-Fr(2,9)*s.q1*Mh),10**4))
        else: s.lc=(Fr(1,10**6),up(Fr(74006,10**6)*s.q1,10**5))       # width of the box of lam: 1/10^6 + (2/9)(ln 2)^3 q1 q
    def point(s,x,y,sg,t,l,F=float):
        p=super().point(x,y,sg,t,l,F)
        if not s.unitA: p['lam']=F(s.l0)-F(s.l1)*p['q']+l*(F(s.lc[0])+F(s.lc[1])*p['q'])
        return p
C=Fr(3,50)
PART=dict(P2=(Fr(662,1000)-T,0,T-Fr(662,1000),0),P3=(0,0,0,C),P4=(0,C,Fr(1,120),Fr(3,25)-C))
def reg(typ,q0,q1,k,part,z0,zq,w0,wq,sc=None):
    d0,dq,W,Wq=PART[part]; return FR(typ,Fr(q0),Fr(q1),Fr(k),d0,dq,W,(Fr(z0),Fr(zq)),(Fr(w0),Fr(wq)),Wq=Wq,sc=sc)
A,B=('1/100','3/100'),('3/100','3/50'); M=('1/100','3/50'); K2,K3='57/100','14/25'
J=dict(a2=(('S',*A,K2,'P2',0,0,0,'1/10'),'1/500'),a3=(('S',*A,K3,'P3',0,0,0,'1/10'),'1/250'),a4=(('E',*A,K3,'P4',0,0,0,'1/5'),'1/10'),
 m2=(('S',*M,K2,'P2',0,'1/10','1/16',0),'1/50'),m3=(('S',*M,K3,'P3',0,'1/10','1/16',0),'1/50'),m4=(('A',*M,K3,'P4',0,'1/5','1/16',0),'1/10'),
 b2=(('S',*B,K2,'P2',0,0,0,'1/10'),'1/400'),b3=(('S',*B,K3,'P3',0,0,0,'1/10'),'1/250'),b4=(('E',*B,K3,'P4',0,0,0,'1/5'),'1/10'))
def box(R,val):
    """formal degrees and bits of main / of the side conditions"""
    v=[PR(1,1,tuple(int(i==j) for j in range(5))) for i in range(5)]; L=conds(R,R.point(*v,F=PR.of),lambda n:PR.of(val.get(n,0)),F=PR.of,one=PR(1)); r=[]
    for S in ([p for l,p in L if l=='main'],[p for l,p in L if l!='main' and isinstance(p,PR)]):
        e=tuple(max(p.e[i] for p in S) for i in range(5)); r.append((max((p.n*2**(sum(e)-sum(p.e))).bit_length() for p in S)+1,)+e)
    return r
def plain(x):
    """the same data with Python floats, for writing as text"""
    if isinstance(x,np.floating): return float(x)
    if isinstance(x,(tuple,list)): return type(x)(map(plain,x))
    if isinstance(x,dict): return {plain(k):plain(v) for k,v in x.items()}
    return x
def run(n,tmax=500,verbose=False,cap=None,mb=False):
    a,c=J[n]; R=reg(*a); band.TL=15.; r=solve(R,cap=float(Fr(cap or c)),tmax=tmax,tol=1e-8,verbose=verbose,mb=mb)
    return R,r
if __name__=='__main__':
    for n in sys.argv[1:]:
        mb=n.endswith('+'); n=n.rstrip('+'); t0=time.time(); R,r=run(n,mb=mb)
        if isinstance(r,str): print(n,r,'%.0fs'%(time.time()-t0),flush=True); continue
        open('fin_%s.txt'%n,'w').write(repr(plain((n,r)))+'\n'); v=rnd_(r[1]); print(n,'%+.5f at %s%s %.0fs'%(r[0],np.round(r[2][1],2),'' if r[4] else ' (not converged: upper bound)',time.time()-t0),'boxes',box(R,v),flush=True)
        t0=time.time(); DM=degs(R,list(v),main=True); bad,info=exact(R,v,r[3],DM); print('   exact: bad',bad[:6],len(bad),'main',info,'%.0fs'%(time.time()-t0),flush=True)
