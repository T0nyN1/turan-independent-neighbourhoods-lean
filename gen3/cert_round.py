"""Rounded certificates for Three/Cert: integer rows, multipliers, objective tables and bounds; exact check of all inequalities."""
from cert_model import *
import math
D=8192; U=2**16; S=D*D*U*U; G=S//D**3   # scale S; coefficients of the majorants have the denominator G
def nz(x): return int(round(x))
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def elev(p,n=3):
    while len(p)<n+1: p=pmul(p,[1,1])
    return p
def rows(types,mats,den,lo,hi,basis):
    """rows0, rows1 for the raw flags: index 8*c+f (type 1) and 16*sg+f (type 3, sg = number of B + 4*edge)"""
    R1=[[[],[]] for _ in range(16)]; R3=[[[],[]] for _ in range(128)]
    for t,R in zip(types,mats):
        n=len(R); L=np.linalg.cholesky(sym(R,n)/den); Li=[[nz(L[i,j]*U) if j<=i else 0 for j in range(n)] for i in range(n)]
        nf=len(t['flags'])
        N=[[[0,0] for _ in range(n)] for _ in range(nf)]
        for j in range(n):
            if basis:
                for f,v in t['basis'][j].items(): N[int(f)][j]=list(v)+[0]*(2-len(v))
            else: N[j][j]=[1,0]
        fr=flagraw(t)
        for f in range(nf):
            for e,x in enumerate((lo,hi)):
                u=[sum((N[f][j][0]*D+N[f][j][1]*x)*Li[j][k] for j in range(n)) for k in range(n)]
                for r in fr[f]:
                    if t['k']==1: R1[r][e]=u
                    else:
                        sg=r//16; q=bin(sg&7).count('1')+4*(sg>>3); R3[q*16+r%16][e]=u
    return R1,R3
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def qcols(r,q):
    a=dot(r[0],q[0]); b=dot(r[0],q[1])+dot(r[1],q[0]); c=dot(r[1],q[1])
    return [a,a+b,b+c,c]
def lcols(l,lo,hi,e): # lambda (a - e), scale S = (S/D) D
    a=lo-D*e; b=hi-D*e
    return [l*a,l*(2*a+b),l*(a+2*b),l*b]
def lams(b,dfl):
    La=[0]*256
    for i,l in b['lam'].items():
        for d in degraw(dfl[int(i)]): La[d]=max(0,nz(float(Fr(l))*(S//D)))>>20<<20
    return La
def tables(box):
    T1=[qcols(box['R1'][x>>3],box['R1'][(x>>6<<3)+(x&7)]) for x in range(128)]
    T3=[qcols(box['R3'][x>>4],box['R3'][(x>>8<<4)+(x&15)]) for x in range(2048)]
    TL=[lcols(box['lam'][x&255],box['lo'],box['hi'],x>>8) for x in range(512)]
    return T1,T3,TL,box['O']
def rawidx(s,m):
    I1,I3,IL,IO=raw(s,m); J3=[]
    for x in I3:
        sg=x>>8; k=(sg&1,sg>>1&1,sg>>2&1)
        J3.append(((sum(k)+4*(sg>>3)) if k[0]<=k[1]<=k[2] else 4)*256+(x&255))
    return I1,J3,IL,IO
RI=[rawidx(s,m) for s,m in SV]
def values(box):
    T=[np.array(t,dtype=object) for t in tables(box)]
    box['mx']=max(abs(x) for t in T for r in t for x in r)
    return [sum(t[i].sum(axis=0) for t,i in zip(T,I)) for I in RI]
def bern8(c,lo,hi):
    """coefficients of sum_s C(5,s) a^s b^(5-s) c_s(P,Q) in P^(8-j) Q^j, times D^5"""
    r=[0]*9
    for s in range(6):
        p=[math.comb(5,s)]
        for _ in range(s): p=pmul(p,[lo,hi])
        for _ in range(5-s): p=pmul(p,[D-lo,D-hi])
        for j,x in enumerate(pmul(p,list(c[s]))): r[j]+=x
    return r
def objL(pen): # density plus pen/100 * bad triple; scale S
    O=[]
    for x in range(64):
        k=[x>>n&1 for n in range(6)]; bad=k[3]!=(1 if k[0]+k[1]+k[2]==1 else 0)
        v=S*k[3]+(S//100+1 if bad and pen else 0); O.append([v,3*v,3*v,v])
    return O
def objG(gc): # gc[chi][l] = 4 columns, chi = number of B among i, j
    O=[]
    for x in range(64):
        k=[x>>n&1 for n in range(6)]; e=[1,k[3],k[3]*k[4],k[3]*k[4]*k[5]]; g=gc[k[0]+k[1]]
        O.append([sum(g[l][c]*e[l] for l in range(4)) for c in range(4)])
    return O
def ab(lo,hi): return [lo,hi],[D-lo,D-hi]   # D a, D b
def gtight(r,q,lo,hi):
    """columns of g_AB, g_BB; r, q integers over G; scale S = G D^3"""
    A,B=ab(lo,hi); one=[1,1]
    A2=pmul(A,A); A3=pmul(A2,A)
    add=lambda *ps:[sum(z) for z in zip(*ps)]
    sc=lambda c,p:[c*x for x in p]
    # t - b + (a-t)(r0 + r1 (a-t) + r2 (a-t)^2)
    g0=add(sc(-G*D*D,elev(B)),sc(r[0]*D*D,elev(A)),sc(r[1]*D,elev(A2)),sc(r[2],A3))
    g1=add(sc((G-r[0])*D**3,elev(one)),sc(-2*r[1]*D*D,elev(A)),sc(-3*r[2]*D,elev(A2)))
    g2=add(sc(r[1]*D**3,elev(one)),sc(3*r[2]*D*D,elev(A)))
    g3=sc(-r[2]*D**3,elev(one))
    z=[0]*4
    return [[z]*4,[g0,g1,g2,g3],[z]+[sc(x*D**3,elev(one)) for x in q]]
def finish(box,pen=False):
    V=values(box); c=[None]*6
    if box['kind'][0]=='t':
        c=[list(V[ISPL[s]]) for s in range(6)]
    else:
        c=[[max(V[i][j] for i,(s2,m) in enumerate(SV) if s2==s) for j in range(4)] for s in range(6)]
    slack=min(min(c[s][j]-V[i][j] for j in range(4)) for i,(s,m) in enumerate(SV) if i not in ISPL or box['kind'][0]!='t')
    box['c']=c; box['slack']=slack/(120*S); return box
def tight(b,isH,lo,hi):
    R1,R3=rows(Tj['types'],b['R'],b['den'],lo,hi,True)
    box=dict(kind='tH' if isH else 'tL',lo=lo,hi=hi,R1=R1,R3=R3,lam=lams(b,Tj['degree_flags']))
    if isH:
        r=[nz(float(Fr(x))*G) for x in b['r']]; q=[nz(float(Fr(x))*G) for x in b['q']]
        # raise r0 and q0 until the majorants hold on the whole box (its ends were rounded to multiples of 1/D)
        l,h=lo/D,hi/D; t=np.linspace(0,h,20001)
        while min(np.polyval([r[2]/G,r[1]/G,r[0]/G-1,2*l-1],t))<1e-5: r[0]+=2
        while min(np.polyval([q[2]/G,q[1]/G,q[0]/G-1,1-h],t))<1e-5: q[0]+=2
        box['r'],box['q']=r,q; box['O']=objG(gtight(r,q,lo,hi))
    else: box['O']=objL(True)
    return finish(box)
def strict(b,isH,lo,hi):
    R1,R3=rows(Sj['types'],b['Q'],b['den'],lo,hi,False)
    box=dict(kind='sH' if isH else 'sL',lo=lo,hi=hi,R1=R1,R3=R3,lam=lams(b,Sj['degree_flags']))
    if isH:
        g=[[nz(float(Fr(x))*2**20) for x in p] for p in b['g']]; box['g']=g
        box['O']=objG([[[x*(S>>20)*m for m in (1,3,3,1)] for x in p] for p in g])
    else: box['O']=objL(False)
    return finish(box)
def cuts(bs,a0,a1): # integer breakpoints over D
    n=len(bs); xs=[math.floor(a0*D)]
    for b in bs[:-1]: xs.append(round(Fr(b['a'][1])*D))
    xs.append(math.ceil(a1*D)); return list(zip(xs,xs[1:]))
def allboxes():
    out=[]
    t0,t1=map(Fr,Tj['a_range']); s0,s1=map(Fr,Sj['a_range'])
    for bs,f,h,a0,a1 in ((Tj['L'],tight,0,t0,t1),(Tj['H'],tight,1,t0,t1),(Sj['L'],strict,0,s0,s1),(Sj['H'],strict,1,s0,s1)):
        for b,(lo,hi) in zip(bs,cuts(bs,a0,a1)): out.append(f(b,h,lo,hi))
    return out
if __name__=="__main__":
    for b in allboxes():
        lo,hi=b['lo'],b['hi']; r=bern8(b['c'],lo,hi); K=120*S*D**5
        A,B=ab(lo,hi); AB=[x-y for x,y in zip(A,B)]
        if b['kind']=='tL': T=[3*120*S*D*D*x for x in elev(pmul(pmul(A,A),B),8)]
        elif b['kind']=='tH': T=[2*120*S*D*D*x for x in elev(pmul(pmul(A,B),AB),8)]
        else:
            t=(3*Fr(16,25)**2*Fr(9,25)-Fr(1,500)) if b['kind']=='sL' else 2*Fr(16,25)*Fr(9,25)*Fr(7,25)
            T=[t*K*math.comb(8,j) for j in range(9)]
        print(b['kind'],lo,hi,'slack %.2e'%b['slack'],'max 2^%.1f'%math.log2(b['mx']),'T4' ,all(x==y for x,y in zip(r,T)), 'gap %.2e'%min(float((y-x)/(K*math.comb(8,j))) for j,(x,y) in enumerate(zip(r,T))))
