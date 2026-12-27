"""Integer model of the checker for Lemmas 3.13 and 3.15: natural numbers only, all roundings outward.
Every final box of uc*.json and front*.json is checked. usage: model.py [processes]"""
import json,sys,os
from itertools import combinations_with_replacement as cwr
from multiprocessing import Pool
A=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../certificates/five_one/')
R=10**9
SB=14; S=1000<<SB          # scale of a, e, zeta, r
FB=10; FS=1<<FB            # scale of f
K=S*100<<6                 # scale of slopes, heights and rows
Om=100*R                   # shift of omega and pi
P5=list(cwr(range(4),5)); P4=list(cwr(range(4),4)); I4={p:i for i,p in enumerate(P4)}
DROP=[[I4[p[:i]+p[i+1:]] for i in range(5)] for p in P5]
OK=[any(i>=2 for i in p) and any(i in (0,2) for i in p) for p in P5]
JB=[sum(i>=2 for i in p) for p in P5]
MAPS=[[[list(cwr(range(4),n)).index(tuple(sorted(t+(j,)))) for j in range(4)] for t in cwr(range(4),n-1)] for n in range(1,6)]
cd=lambda x,y:-(-x//y)
def sub(x,y): return x-y if x>y else 0
def setup(kind,lo,hi,strict):
    al,zl,rl,fl=lo; ah,zh,rh,fh=hi
    if kind=='high':
        if 2*ah<S+zl or 4*rl>S-al: return None
        al=max(al,(S+zl)//2); zh=min(zh,2*ah-S); rh=min(rh,(S-al)//4 if (S-al)%4==0 else cd(S-al,4))
        km=K*(S-ah-rh)//(ah-zl-rh)
        kp=min(K,cd(K*(S-al-rl),al-zh-rl)) if al>zh+rl else K
    else:
        if 4*rl>S-al or 81*zl>41*(S-al)+81: return None
        rh=min(rh,cd(S-al,4)); zh=min(zh,cd(41*(S-al),81)+1)
        km=K*sub(S-ah,zh+rh)//(ah-rh)
        kp=min(K,cd(K*(S-al-zl-rl),al-rl))
    q=K//S; q4=q//4
    # heights (scale K) of the line at d = d4/(4S)
    lowh=lambda d4,k,r:(k*d4+(K-k)*4*r)//(4*S)
    highh=lambda d4,k,r:cd(k*d4+(K-k)*4*r,4*S)
    mid=[]
    for a in (al,ah):
        t4=S-a
        mid.append((a,t4,lowh(t4,km,rl),q4*t4 if 4*rh>S-ah else highh(t4,kp,rh)))
    left=[]
    if kind=='high' and 100*al>=64*S and 100*zh<=4*S and 1000*rh<=5*S and (rl>0 or strict):
        for a in (al,ah):
            for d in (3*a*(q//100),q4*(S-a)):
                for y in ((km*d+(K-km)*q*rl)//K,cd(kp*d+(K-kp)*q*rh,K)): left.append((d,q*a-d,K-q*a-y,y))
    elif kind=='high' and 100*al>=64*S and 100*zh<=4*S and rh==0:
        left=[(0,q*a,K-q*a,0) for a in (al,ah)]
    else:
        for a,t4,y0,y1 in mid:
            for r in (rl,rh): left.append((q*r,q*(a-r),q*(S-a-r),q*r))
            for y in (y0,y1): left.append((q4*t4,q*a-q4*t4,K-q*a-y,y))
    right=[]
    for a,t4,y0,y1 in mid:
        for i,y in enumerate((y0,y1)):
            m=(q4*t4,q*a-q4*t4,K-q*a-y,y)
            ends=[(q*(a-e),q*e,0,q*(S-a)) for e in (zl,zh)] if kind=='high' else [(q*a,0,q*z,q*(S-a-z)) for z in ((zh,) if i==0 else (zl,))]
            for w in ends:
                for f in (fl,fh): right.append(tuple((FS-f)*x+f*z for x,z in zip(m,w)))
    h2=cd((K-kp)*rh,S)
    rows=[((K,)*4,(K,K,0,0),0),((kp,kp,K,K),(kp+h2,kp+h2,h2,h2),0)]
    if kind=='high': h=cd(km*zh,S); rows.append(((km,km,K,K),(h,h,K+h,K+h),0))
    else: rows.append(((km,km,K,K),(0,0,K,K),q*zl))
    return left,right,rows
def coeffs(w,p,rows):
    out=[]
    for k,(phi,dr) in enumerate(zip(P5,DROP)):
        pos=sum(40*K*(w[i]+Om) for i in phi); neg=0; sup=sum(K*(w[i]+Om) for i in phi)+5*K*Om
        for j,(al,be,z) in enumerate(rows):
            for i,q in zip(phi,dr):
                x=w[4+35*j+q]; pos+=81*be[i]*x; neg+=81*z*x; sup+=al[i]*x
        c=sub(pos,neg)
        if OK[k]: c+=81*sub(5*K*(p[JB[k]-1]+Om),sup)
        out.append(c)
    return out
def top(V,c):
    assert all(min(v)>=0 for v in V),V
    V=sorted(set(V)); D=sum(V[0]); assert all(sum(v)==D for v in V)
    def go(s,n,f):
        if n==1: return max(sum(x*y for x,y in zip(f,v)) for v in V[s:])
        return max(go(i,n-1,[sum(x*f[j] for x,j in zip(V[i],m)) for m in MAPS[n-1]]) for i in range(s,len(V)))
    return go(0,5,c),D
def leaf(a):
    kind,lo,hi,strict,o=a; d=setup(kind,lo,hi,strict)
    if d is None: return None if o==[] else -1
    b0,d0=top(d[0],coeffs(o[:109],[Om+R+x for x in o[218:]],d[2])); b1,d1=top(d[1],coeffs(o[109:218],[Om+R-x for x in o[218:]],d[2]))
    b0+=b0>>50; b1+=b1>>50        # room for `salt` in Checker.lean
    g=400*K*(R+Om-10)*d0**5*d1**5-b0*d1**5-b1*d0**5
    return g/(400*K*R*d0**5*d1**5) if g>0 else -1
G={'high':[520,530,540,550,560,570,580,590,600,610,620,630,640,645,650,655],'low':[520,550,580,610,630,640,650,655]}
def boxes(kind,i):
    g0,g1=G[kind][i:i+2]; out=[]
    def go(lo,hi,o,strict):
        if type(o)==list and len(o)==3 and type(o[1])==list:
            j,L,H=o
            if j==4: h=list(hi); h[2]=0; go(lo,h,L,False); go(lo,hi,H,True); return
            assert (lo[j]+hi[j])%2==0,'depth'
            m=(lo[j]+hi[j])//2; h=list(hi); h[j]=m; l=list(lo); l[j]=m; go(lo,h,L,strict); go(l,hi,H,strict); return
        out.append((kind,lo,hi,strict,o))
    top_=2*g1-1000 if kind=='high' else 244
    go([g0*S//1000,0,0,0],[g1*S//1000,top_*S//1000,120*S//1000,FS],json.load(open(A+('front' if kind=='high' else 'uc')+'%d.json'%i)),False)
    return out
if __name__=='__main__':
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
        tot=0; bad=0
        for kind in ('low','high'):
            for i in range(len(G[kind])-1):
                b=boxes(kind,i); r=pool.map(leaf,b,chunksize=4); g=[x for x in r if x is not None]; tot+=len(r); bad+=sum(x<0 for x in g)
                print(kind,i,len(r),'empty',len(r)-len(g),'failed',sum(x<0 for x in g),'smallest margin',int(min(x for x in g)*1e12) if min(g)>0 else [k for k,x in enumerate(r) if x is not None and x<0][:5],flush=True)
        print('boxes',tot,'failed',bad)
