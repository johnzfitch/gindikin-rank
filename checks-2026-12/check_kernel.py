"""The all-degree kernel in n variables at real rank (written 2026-12-22).
 1. The row inequalities used in the convergence proof, exactly.
 2. P_l(1^n) from the evaluation formula against Jack polynomials built from the definition.
 3. Partial sums of K(rho 1^n, rho 1^n)=sum rho^{2|l|} P_l(1^n)^2/pi_l(s) over pi_l(s)>0.
Convergence itself rests on the proof in the paper; part 3 only illustrates it."""
from fractions import Fraction as Q
from math import factorial
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from check_carrier import parts,hooks,F,Jack
def rising(u,m):
    o=Q(1)
    for q in range(m): o*=u+q
    return o
def one(l,n,D): return F(l,n*D,D)/hooks(l,D)[1]
def bounded(n,m): return (l for l in parts(m) if len(l)<=n)
if __name__=='__main__':
    c=0
    for D in (Q(1,2),Q(1),Q(3,2),Q(3),Q(4,3)):
        J=Jack(D,5)
        for l,v in J.P.items():
            for n in (1,2,3,4):
                assert sum(x*n**len(k) for k,x in v.items())==one(l,n,D); c+=1
        for n in (2,3,4):
            for m in range(0,15):
                for l in bounded(n,m):
                    Hp=hooks(l,D)[1]; up=lo=Q(1); f=1
                    for x in l: up*=rising(n*D,x); lo*=rising(D,x); f*=factorial(x)
                    assert lo<=Hp<=up and f*n**m>=factorial(m); c+=1
    print('evaluation formula and row inequalities:',c,'exact checks')
    for r,D,s in ((Q(3,2),Q(3),Q(9,2)),(Q(3,2),Q(3),Q(6)),(Q(3,2),Q(3),Q(3)),(Q(3,2),Q(3,2),Q(9,4)),(Q(1,6),Q(4),Q(1,2)),(Q(-3,2),Q(1,2),Q(-3,4))):
        for n in (2,3):
            T=[];tot=0
            for m in range(0,31):
                t=Q(0)
                for l in bounded(n,m):
                    p=F(l,r*D,D)*F(l,s,D)/hooks(l,D)[1]
                    assert p>=0,(r,D,s,l)
                    if p>0: t+=one(l,n,D)**2/p
                tot+=t; T.append(float(tot))
            print(f'r={r} D={D} s={s} n={n}: partial sums to degree 10,20,30:',*(f'{T[i]:.10g}' for i in (10,20,30)))
