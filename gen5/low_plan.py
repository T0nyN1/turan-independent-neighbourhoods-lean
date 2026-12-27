"""Cells for PowersFive/Low: one or two slopes, greedy widths in a. Output: pickles for low_emit.py.
usage: low_plan.py left|right a_from a_to out.pkl q0 q1             (a and q = p - 1 in thousandths)
       low_plan.py cell a0 a1 out.pkl q0 q1 k1 d0 k2              (one cell with given slopes)
The search stops by time limits, so the cells found depend on the speed of the machine; the kernel checks the result in any case.
Slopes of the left side: k1 a little above the smallest slope that works at ze = 1, d0 = 1000 (a - X) for the first selection, k2 just above (1-a)/a."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from low_cell import *
import pickle
KG=[(.529,.905),(.532,.918),(.5355,.955),(.5385,.955),(0.54,0.943),(.542,.938),(0.545,0.917),(0.55,0.897),(0.555,0.877),(0.56,0.857),(0.565,0.838),(0.57,0.818),(0.575,0.8),(0.58,0.788),(0.585,0.774),(0.59,0.761),(0.595,0.748),(0.6,0.734),(0.605,0.721),(0.61,0.706),(0.615,0.692),(0.62,0.678),(0.625,0.664),(0.63,0.65),(0.635,0.635),(0.64,0.62),(0.645,0.604),(0.65,0.588),(0.655,0.571),(0.66,0.554),(0.665,0.532),(.677,.54),(.70,.5),(.82,.5)]
K1=[(.535,.958),(.545,.915),(.5625,.858),(.5775,.803),(.5925,.765),(.6075,.730),(.6225,.690),(.64,.640),(.65,.610),(.6565,.590),(.662,.575)]
D0=[(.535,10),(.55,20),(.5625,30),(.57,25),(.5775,22),(.5925,18),(.6075,14),(.6225,8),(.65,5),(.662,5)]
DY=[(.535,12),(.545,14),(.5625,30),(.57,25),(.5775,22),(.5925,18),(.6075,13),(.6225,9),(.636,5),(.662,5)]       # d0 for q >= .01
KX=[(.535,.002),(.5625,.003),(.57,.013),(.5775,.02),(.585,.012),(.5925,.003),(.6225,.001),(.638,.006),(.6445,.014),(.65,.016),(.6565,.018),(.662,.022)]
SH=[(.02,[(.545,.006),(.555,.004),(.565,0.),(.62,0.),(.64,.008),(.662,.008)]),(.045,[(.58,0.),(.61,.008),(.6525,.004),(.662,.01)]),(.08,[(.565,0.),(.58,.006),(.595,.012),(.61,.013),(.63,.03),(.6525,.036),(.662,.036)])]        # shift of k1 for larger q
KY=[(.535,.002),(.5625,.003),(.57,.013),(.5775,.015),(.585,.008),(.5925,.002),(.61,.008),(.63,.004),(.642,.005),(.648,.014),(.6525,.0145),(.6575,.017),(.662,.019)]       # k2 for q >= .03
def shift(q,a): return float(np.interp(q,[.01,.02,.045,.08],[0.]+[ip(T,a) for _,T in SH]))
ip=lambda T,a:float(np.interp(a,*zip(*T)))
def pick(q0,q1,a0,w): return int(math.ceil(1000*np.interp(a0/1000,*zip(*KG))))
def run(q0,q1,a0,a1,k,thr=3e-4,tmax=160,u=False,verbose=True):
    """one slope"""
    E=(k,0,1000,0,u); tg=target(q0,q1,q0==0 and not u); b=(q0,q1,a0,a1,0,1024,2048,cd(2048000,k)); G=Grow(E,thr=thr,tmax=tmax); t=G.grow(b,tg)
    if verbose: print('cell',b,'k',k,'leaves',G.n,'LPs',G.lp,'complete',full(t),'open',G.bad[:3],flush=True)
    return E,b,tg,t,G
def run2(q0,q1,a0,a1,k1,d0,k2,thr=1e-4,tmax=160,verbose=True):
    ex=q0==0; tg=target(q0,q1,ex); out=[]; t0=time.time()
    for E,k in (((k1,0,1000,d0,False),k1),((k2,k1,d0,0,False),k2)):
        b=(q0,q1,a0,a1,0,1024,2048,cd(2048000,k)); G=Grow(E,thr=thr,tmax=tmax); t=G.grow(b,tg); out.append((E,b,tg,t,G))
        if verbose: print('cell',b,'k1 %d d0 %d k2 %d'%(k1,d0,k2),'part',len(out),'leaves',G.n,'LPs',G.lp,'%.0fs'%(time.time()-G.t0),'complete',full(t),'least %.4f'%min(G.val or [0]),'bad',G.bad[:2],'rejected',G.rej[:2],flush=True)
        if not full(t): break
    return out
def left(a,A1,name,q0,q1):
    out=[]; tot=0; t0=time.time()
    while a<A1:
        got=None
        for w in ((5,3,2) if 600<=a<638 or q0>0 and not (q0<30 and 588<=a<600) else (3,2)) if a>=535 else ():
            if a+w>A1: continue
            m=(a+w/2)/1000; best=None
            for dk,dd,dx in ((0,0,0),(-.006,2,.004),(.01,0,0)):
                k1=int(round(1000*(ip(K1,m)+dk+shift((q0+q1)/2000,m)))); d0=int(round(ip(D0 if q0==0 else DY,m)+dd)); k2=int(math.ceil(1000*(1000-a)/a))+int(round(1000*(ip(KY if q0>=10 else KX,m)+dx)))
                r=run2(q0,q1,a,a+w,k1,d0,k2,thr=2e-5,tmax=25 if q0==0 else 70 if a<640 else 130,verbose=False)
                if len(r)==2 and all(full(x[3]) for x in r):
                    n=sum(x[4].n for x in r)
                    if best is None or n<best[0]: best=(n,r)
                    break
            if best: got=('two',w,(k1,d0,k2),best[0],[(x[0],x[1],x[2],lean(x[3]),x[4].n) for x in best[1]],min(min(x[4].val or [1]) for x in best[1])); break
        if got is None or (q0==0 and got[3]>9*got[1]):
            for w in (3,2,1):
                if a+w>A1: continue
                k0=pick(q0,q1,a,w); ok=False
                for dk in (2,4,1,7):
                    k=k0+dk
                    if k*a<1000*(1000-a)*1.0005 or k>=1000: continue
                    r=run(q0,q1,a,a+w,k,thr=2e-5,tmax=30 if w>1 else 90,verbose=False)
                    if full(r[3]): ok=True; break
                if ok:
                    if got is None or r[4].n/w<got[3]/got[1]: got=('one',w,k,r[4].n,[(r[0],r[1],r[2],lean(r[3]),r[4].n)],min(r[4].val or [1]))
                    break
        if got is None: print('FAILED at',a,flush=True); a+=1; continue
        tot+=got[3]; print('cell a [%d,%d) %s %s leaves %d total %d least %.5f %.0fs'%(a,a+got[1],got[0],got[2],got[3],tot,got[5],time.time()-t0),flush=True); out.append((a,got)); a+=got[1]; pickle.dump(((q0,q1),out),open(name,'wb'))
    print('end',tot,flush=True)
def right(a,B,name,q0,q1):
    out=[]; t0=time.time(); tot=0
    while a<B:
        got=None
        for w in (60,40,25,15,8,4,2,1):
            w=min(w,B-a)
            for k in (510,530,550,500,520,540,int(1000*(1000-a)/a)+3,460,420):
                if k*a<1000*(1000-a)*1.0005: continue
                r=run(q0,q1,a,a+w,k,thr=1e-4,tmax=2.5 if w>4 else 12,verbose=False)
                if full(r[3]) and r[4].n<=(1 if w>4 else 4): got=(w,k,r); break
            if got: break
        if not got: print('FAILED at',a,flush=True); a+=1; continue
        w,k,r=got; tot+=r[4].n; print('cell a [%d,%d) k %d leaves %d least %.4f %.0fs'%(a,a+w,k,r[4].n,min(r[4].val or [1]),time.time()-t0),flush=True)
        out.append((a,('one',w,k,r[4].n,[(r[0],r[1],r[2],lean(r[3]),r[4].n)],min(r[4].val or [1])))); a+=w; pickle.dump(((q0,q1),out),open(name,'wb'))
    print('end',tot)
def cell(a0,a1,name,q0,q1,k1,d0,k2):
    r=run2(q0,q1,a0,a1,k1,d0,k2,thr=2e-5,tmax=400); assert len(r)==2 and all(full(x[3]) for x in r)
    pickle.dump(((q0,q1),[(a0,('two',a1-a0,(k1,d0,k2),sum(x[4].n for x in r),[(x[0],x[1],x[2],lean(x[3]),x[4].n) for x in r],0))]),open(name,'wb'))
if __name__=='__main__' and sys.argv[1]=='cell': cell(int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],*[int(x) for x in sys.argv[5:10]])
elif __name__=='__main__': {'left':left,'right':right}[sys.argv[1]](int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6]))
