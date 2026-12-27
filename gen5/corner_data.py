"""Data of the six corner regions as Lean terms (type `Reg`), from gen5/corner/region<n>.json."""
import json, itertools, sys
from fractions import Fraction as Fr
from math import factorial
P4=[t for t in itertools.product(range(5),repeat=4) if sum(t)==4]; P5=[t for t in itertools.product(range(6),repeat=4) if sum(t)==5]
mult=lambda t:factorial(sum(t))//(factorial(t[0])*factorial(t[1])*factorial(t[2])*factorial(t[3]))
inA=lambda t:t[2]+t[3]==0
inN=lambda t:t[1]+t[3]==0
OCC=[e for e in P5 if not inA(e) and not inN(e)]; ext=lambda t:t[1]==t[2]==0
pred=lambda e,i:tuple(e[j]-(j==i) for j in range(4))
def con(x):
    x=Fr(x)
    return 'c %d %d'%(x.numerator,x.denominator) if x>=0 else 'm %d %d'%(-x.numerator,x.denominator)
def load(n):
    D=json.load(open('gen5/corner/region%d.json'%n)); D['values']={k:Fr(x) for k,x in D['values'].items()}; return D
def types():
    o='def tyL : List Ty := [%s]\n'%', '.join('⟨%d, %d, %d, %d, %d, %d⟩'%((i,)+t+(mult(t),)) for i,t in enumerate(P4))
    o+='def eyL : List Ey := [%s]\n'%', '.join('⟨%d, %d, %d, %d, %d, %d, %s⟩'%((i,)+e+(mult(e),', '.join(str(P4.index(pred(e,j)) if e[j] else 0) for j in range(4)))) for i,e in enumerate(OCC))
    return o
def lin(terms):
    """terms: (Lean name, value)"""
    T=[('(%s)'%con(v) if n is None else '%s * %s'%('('+con(v)+')',n)) for n,v in terms if v!=0]
    if not T: return 'z0'
    s=T[-1]
    for t in reversed(T[:-1]): s=t+' + ('+s+')'
    return s
def region(n,D=None):
    D=D or load(n); V=D['values']; k=Fr(D['k']); rho=Fr(D['rho']); cc=Fr(D['c']); lb=[Fr(x) for x in D['lam_box']]; W=Fr(D['W']) if D['W'] else None; m0=Fr(D['margin_m0']); E=n>=5; N='r%d'%n
    g=lambda *key:V.get('|'.join(''.join(map(str,x)) if isinstance(x,tuple) else str(x) for x in key),Fr(0))
    o='namespace R%d\n'%n
    o+='def q : Ex := c 1 100 * .v 0\n'
    if n<=2: o+='def d : Ex := %s * .v 1\ndef a : Ex := c 2 3 - d\ndef b : Ex := c 1 3 + d\ndef low : Ex := c 4 5 * d + c 1 10 * q\ndef sz : Ex := q + d + ze_\n'%con(W)
    elif n<=4: o+='def u : Ex := .v 1\ndef d : Ex := c 1 20 * (q * u)\ndef a : Ex := c 2 3 + d\ndef b : Ex := c 1 3 - d\ndef low : Ex := c 1 10 * q\ndef sz : Ex := q + d + ze_\n'
    else: o+='def d : Ex := c 1 20 * q + %s * .v 1\ndef a : Ex := c 2 3 + d\ndef b : Ex := c 1 3 - d\ndef low : Ex := c 1 5 * (q + d)\ndef sz : Ex := q + d + ze_\n'%con(W)
    o=o.replace('def sz : Ex := q + d + ze_\n','')
    o+='def ze : Ex := %s\n'%('.v 2 * low' if n%2 else 'low + %s * .v 2'%con(D['z1']))
    o+='def th : Ex := o1 + %s * .v 3\n'%con(1/k-1)
    o+='def lam : Ex := %s + %s * .v 4\n'%(con(lb[0]),con(lb[1]-lb[0]))
    if not E:
        s='-' if n<=2 else '+'; s2='+' if n<=2 else '-'
        o+='def A : Ex := o1 %s c 3 2 * (q * d)\ndef B : Ex := (o1 - q * lam) * (o1 %s c 3 1 * (q * d))\n'%(s,s2)
        o+='def T : Ex := c 40 81 * (o1 - c 1 3 * (q * lam)) + c 33 2000 * (q * q)\n'
    else:
        o+='def A : Ex := o1\ndef B : Ex := o1 - q * (lam + c 9 2 * d)\n'
        o+='def T : Ex := c 4 1 * (a * a) * b * (a * a + b * b) + (a * a) * (a * a + c 6 1 * (b * b)) * (b * B)\n'
    wt={1:'q * (q + d + ze)',3:'q * (q + d + ze)'}.get(n,'q + d + ze')
    if n==5: o+='def Xw : Ex := a - th * (ze * b)\ndef wt : Ex := c 1 1200 * q * (a * a * (a * a) * b - Xw * Xw * (Xw * Xw) * (b * (o1 - ze)))\n'
    else: o+='def wt : Ex := c %d %d * (%s)\n'%(m0.numerator,m0.denominator,wt)
    # monomials
    o+='def qd : Ex := q * d\ndef qz : Ex := q * ze\ndef qq : Ex := q * q\n'+('def qu : Ex := q * u\ndef qv : Ex := q * (o1 - u)\n' if n==3 else '')
    mv={'1':None,'q':'q','d':'d','z':'ze','qd':'qd','qz':'qz','qq':'qq','u':'qu','v':'qv'}
    sg=lambda m:-1 if n in (3,4) and m in ('d','qd') else 1; gs=lambda ms,*key:[(mv[m],sg(m)*g(*key,m)) for m in ms]; P=('1','q','d','u','v')
    mu=[gs(P,'mu',i) for i in range(4)]; nu=[gs(P,'nu',i) for i in (0,1)]
    addc=lambda L,x:[(None,x+sum(v for n_,v in L if n_ is None))]+[t for t in L if t[0] is not None]
    if n in (1,3): nu[0]=addc(nu[0],1)
    if n==5: nu[1]=addc(nu[1],1)
    if n==3: nu[0]=addc(nu[0],-g('kap','1'))+[('u',-g('kap','w'))]; nu[1]=addc(nu[1],g('kap','1'))+[('u',g('kap','w'))]
    for i in range(4): o+='def mu%d : Ex := %s\n'%(i,lin(mu[i]))
    o+='def nus : List Ex := [%s, %s]\n'%tuple(lin(x) for x in nu)
    lst=lambda nm,L:'def %s : List Ex := [%s]\n'%(nm,', '.join(L))
    o+=lst('xs',[lin(gs(P,'x',t)) for t in P4])+lst('ys',[lin(gs(P,'y',t)) for t in P4])
    VA=[];VB=[]
    for i,t in enumerate(P4):
        co=lambda extra='':'o1 + ('+' + '.join('c %d 1 * mu%d'%(t[j],j) for j in range(4) if t[j])+')'
        tl=lambda sd:gs(('q','qd','qz','qq','d','u'),'V',t,sd)
        z=lambda s:'' if s=='z0' else ' + ('+s+')'
        VA.append('z0' if inA(t) else co()+z(lin(tl('A'))))
        st=ext(t) and t[0]%2==0
        if st and n==5: VB.append('('+co()+') * B'+z(lin(tl('B'))))
        elif st and n in (1,3): VB.append(co()+z(lin(tl('B')))+' - q * lam')
        else: VB.append(co()+z(lin(tl('B'))))
    o+=lst('VAs',VA)+lst('VBs',VB)
    o+=lst('ss',[lin(gs(('1','q','d','z','qd','qz','qq','u'),'s',e)) for e in OCC])
    vh='a' if E else 'o1'; iro=1/rho if E else 1/(rho*Fr(2,3))
    o+='def reg : Reg := ⟨q, a, b, ze, th, A, B, T, %s, %s, %s, %s, %s, %s, wt, [mu0, mu1, mu2, mu3], nus, xs, ys, VAs, VBs, ss⟩\nend R%d\n'%(vh,con(cc),con(iro),con(k),con(1/k),con(1/(1-k)),n)
    return o
if __name__=='__main__':
    for n in map(int,sys.argv[1:]): print(region(n))
