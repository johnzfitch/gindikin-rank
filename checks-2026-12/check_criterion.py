"""Consequences of the cell-domination criterion (see the findings file).
 A. rational D: exact W_infinity and exact N_0 from the finitely many minimal cells.
 B. D = sqrt 2, exact arithmetic in Q(sqrt 2): stabilization iff rD is in the content set."""
from fractions import Fraction as Q
from math import ceil,floor,gcd
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from check_loci import fmt,locus
def mincell(xi,D):
    """least (i-1,j-1) with (i-1)D-(j-1)=xi, xi in Z/b"""
    p=0
    while True:
        q=p*D-xi
        if q>=0 and q.denominator==1: return (p,int(q))
        p+=1
def Winf(r,d):
    D=Q(d)/2;x=Q(r)*D;b=D.denominator;k=ceil(r)
    mc={Q(m,b):mincell(Q(m,b),D) for m in range(0,int(b*k*D)+1)}
    base=sorted(set(mc)|{x}); pts=[]
    for u,v in zip(base,base[1:]): pts+=[u,(u+v)/2]
    pts.append(base[-1]); ok=[];N0=k+1
    for s in pts:
        nulls=[mc[z] for z in {x,s} if z in mc]
        bad=[c for z,c in mc.items() if min(x,s)<z<max(x,s) and not any(n[0]<=c[0] and n[1]<=c[1] for n in nulls)]
        ok.append(not bad)
        if bad: N0=max(N0,min((c[0]+1)*(c[1]+1) for c in bad))
    return fmt(pts+[base[-1]+1],ok+[False]),N0   # s>kD is excluded by the cap
if __name__=='__main__':
    for r,d in [(Q(3,2),6),(Q(3,2),10),(Q(3,2),3),(Q(3,2),8),(Q(5,2),8),(Q(1,4),8),(Q(1,6),8),(Q(3,4),4),(Q(2,3),3),(Q(4,3),3),(Q(3,2),2)]:
        print(f'r={r} d={d}: W_inf={Winf(r,d)[0]}  N_0={Winf(r,d)[1]}')
    n=0
    for r in {Q(a,q) for q in (2,3,4,5) for a in range(1,3*q) if a%q}:
        for d in (Q(1,2),1,Q(4,3),2,Q(5,2),3,4,5,6,7,8,10,14):
            D=Q(d)/2;k=ceil(r);nu=D*(k-r);w,N0=Winf(r,d)
            if N0<=16:
                assert locus(r,d,N0)==w,(r,d)
                if N0>k+1: assert locus(r,d,N0-1)!=w,(r,d)
                n+=1
            if nu.denominator==1: assert N0==nu*(k+1)          # paper's N_*
            if D.numerator==1: assert N0==k+1                   # unit numerator
            if D.denominator==1 and nu.denominator!=1:          # integer step, nonintegral defect
                f=floor(r*D); want={j*D for j in range(k)}|{Q(m) for m in range(f+1,int(k*D)+1)}
                S=sorted({Q(m,2) for m in range(0,2*int(k*D)+1)})
                got=[any((p.strip('{}')==str(s)) if p[0]=='{' else Q(p[1:-1].split(',')[0])<=s<=Q(p[1:-1].split(',')[1]) for p in w.split()) for s in S]
                assert got==[(s in want) or f<=s<=f+1 for s in S],(r,d,w)
    print('brute-force agreement of (W_inf, least N_0) on',n,'pairs; N_*, unit-numerator and integer-step closed forms asserted')
    # B: numbers u+v sqrt2 as pairs
    def sg(u,v):
        if u>=0 and v>=0: return int(u>0 or v>0)
        if u<=0 and v<=0: return -1
        return (1 if u*u>2*v*v else -1) if u>0 else (1 if 2*v*v>u*u else -1)
    r2=2**.5
    def comp(x,N):
        """component of W_N (rectangles of area<=N) containing x, by the criterion"""
        cells=[(i,j) for i in range(N) for j in range(N//(i+1))]
        null=[c for c in cells if (-c[1]-x[0],c[0]-x[1])==(0,0)]
        live=[c for c in cells if not any(n[0]<=c[0] and n[1]<=c[1] for n in null)]
        # nearest live roots on both sides bound the component
        up=[c[0]*r2-c[1] for c in live if sg(-c[1]-x[0],c[0]-x[1])>0]; lo=[c[0]*r2-c[1] for c in live if sg(-c[1]-x[0],c[0]-x[1])<0]
        return round(max(lo),5) if lo else None, round(min(up),5) if up else None
    for name,x in [('r=1/2, rD=sqrt2/2 NOT in the content set',(Q(0),Q(1,2))),('rD=3 sqrt2-4 in it, defect 4-2 sqrt2 not integral',(Q(-4),Q(3))),('rD=2 sqrt2-1 in it, defect 1',(Q(-1),Q(2)))]:
        print('D=sqrt2,',name,{N:comp(x,N) for N in (10,40,160,640)})
