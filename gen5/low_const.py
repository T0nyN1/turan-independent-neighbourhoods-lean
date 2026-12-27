"""Constants for the kernel checker of part Low: writes PowersFive/Low/Const.lean."""
import itertools
from math import factorial
F5=sorted(t for t in itertools.product(range(6),repeat=4) if sum(t)==5); TY=sorted(t for t in itertools.product(range(5),repeat=4) if sum(t)==4)
IX={e:i for i,e in enumerate(F5)}
def mlt(t):
    r=factorial(sum(t))
    for x in t: r//=factorial(x)
    return r
W=320; S4=6*W                                    # digits: 320 bits; six coefficients (degree 2 in theta, 1 in alpha) for each of the 56 types
tE=lambda e:1<<(S4*IX[e])
succ=lambda t,i:tuple(t[j]+(j==i) for j in range(4))
inA=lambda t:t[2]==0 and t[3]==0
inN=lambda t:t[1]==0 and t[3]==0
cls=lambda t:3 if inA(t) and inN(t) else 1 if inA(t) else 2 if inN(t) else 0
CST=[sum(mlt(e)*tE(e) for e in F5 if e[0]+e[1]==n) for n in range(6)]
EI=[sum(mlt(e)*e[i]//5*tE(e) for e in F5) for i in range(4)]
NOCC=sum((1<<200)*sum(1<<(W*j) for j in range(6))*tE(e) for e in F5 if inA(e) or inN(e))   # large digits for the types that are no edges
if __name__=='__main__':
    o=['import Turan5.Checker','','/-! Constants of the kernel checker, written by `gen5/low_const.py`. -/','','namespace PowersFive.Low','',
     '/-- Constant data of a type `τ`: `mult τ`, the entries, and the shifts `1920 * index (succ τ i)`. -/','inductive Tx | nil | cons (m a0 a1 a2 a3 p0 p1 p2 p3 : Nat) (l : Tx)\nderiving DecidableEq','']
    for c,nm in enumerate(('txG','txA','txN','txU')):
        l='.nil'
        for t in reversed([t for t in TY if cls(t)==c]): l='.cons %d %d %d %d %d %d %d %d %d (%s)'%((mlt(t),)+t+tuple(S4*IX[succ(t,i)] for i in range(4))+(l,))
        o+=['def %s : Tx := %s'%(nm,l),'']
    for n in range(6): o+=['def cst%d : Nat := %#x'%(n,CST[n]),'']
    for i in range(4): o+=['def ei%d : Nat := %#x'%(i,EI[i]),'']
    o+=['def onesE : Nat := %#x'%sum(CST),'','def nocc : Nat := %#x'%NOCC,'','end PowersFive.Low']
    open('PowersFive/Low/Const.lean','w').write('\n'.join(o)+'\n')
