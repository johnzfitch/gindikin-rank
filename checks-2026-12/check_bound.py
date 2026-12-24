"""Least stabilizing cutoff against the bound a(k+b), D=a/b, r>0 nonintegral (2026-12-22).
The cutoff is read off the signs of rectangle pivots, computed as products over cells; the
closed form is not used.  A stratum still retained beyond the search limit is taken as retained."""
from fractions import Fraction as Q
from math import gcd,floor
def sgn(v): return (v>0)-(v<0)
def least_cutoff(a,b,r):
    D=Q(a,b); k=floor(r)+1; x=r*D; M=a*(k+b)+2*(a+b)+6; N0=0
    for s in (Q(z,2*b) for z in range(-2,2*k*a+3)):      # lattice points and open cells
        full={}; best=None
        for i in range(1,M+1):
            row=1
            for j in range(1,M//i+1):
                xi=(i-1)*D-(j-1); row*=sgn((x-xi)*(s-xi))
                full[i,j]=row*full.get((i-1,j),1)
                if full[i,j]<0 and (best is None or i*j<best): best=i*j
        if best: N0=max(N0,best)
    return N0,a*(k+b)
if __name__=='__main__':
    n=tight=0
    for a in range(1,7):
        for b in range(1,6):
            if gcd(a,b)>1: continue
            for q in (2,3,4,5):
                for p in range(1,3*q):
                    if gcd(p,q)>1: continue
                    N0,B=least_cutoff(a,b,Q(p,q)); n+=1; tight+=N0==B
                    assert N0<=B,(a,b,p,q,N0,B)
                    if b==1 and a*p%q:                    # integral step, nonintegral defect
                        k=p//q+1; c=-((-(k*q-p)*a)//q); assert N0==(k+1)*min(c+1,a),(a,p,q,N0)
    print('pairs',n,': N_0<=a(k+b) throughout, equality in',tight,'; integral-step closed form of N_0 asserted')
