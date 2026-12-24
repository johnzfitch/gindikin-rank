"""Exact loci, all partitions vs rectangles vs the cell-domination criterion.
Every decision is in Fraction arithmetic."""
from fractions import Fraction as Q
from math import ceil, floor
import sys
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for p in parts(n-a,a): yield (a,)+p
def sgn(x): return (x>0)-(x<0)
def piv(lam,D,x,s):
    t=1
    for i,l in enumerate(lam):
        for j in range(l):
            t*=sgn(x-i*D+j)*sgn(s-i*D+j)
            if t==0: return 0
    return t
def samples(D,x,N):
    roots=sorted({i*D-j for i in range(N) for j in range(N//(i+1))}|{Q(0),x})
    pts=[roots[0]-1]
    for a,b in zip(roots,roots[1:]): pts+=[a,(a+b)/2]
    return pts+[roots[-1],roots[-1]+1]
def dominated(D,x,s,N):
    """s in W_N iff each cell (i,j), ij<=N, with root strictly between x and s
    has a cell of root x or s weakly above-left of it."""
    lo,hi=min(x,s),max(x,s)
    for i in range(N):
        for j in range(N//(i+1)):
            if lo<i*D-j<hi and not any(p*D-q in (x,s) for p in range(i+1) for q in range(j+1)):
                return False
    return True
def fmt(P,ok):
    """closed-interval/point rendering from cell decomposition samples"""
    out=[];k=0;pts=P
    while k<len(pts):
        if ok[k]:
            m=k
            while m+1<len(pts) and ok[m+1]: m+=1
            a=pts[k]; b='oo' if m==len(pts)-1 else pts[m]
            out.append(f'{{{a}}}' if m==k else f'[{a},{b}]'); k=m+1
        else: k+=1
    return ' '.join(out)
def locus(r,d,N,parts_cache={}):
    D=Q(d)/2;x=Q(r)*D
    for n in range(N+1): parts_cache.setdefault(n,list(parts(n)))
    P=samples(D,x,N)
    full=[all(piv(l,D,x,s)>=0 for n in range(N+1) for l in parts_cache[n]) for s in P]
    rect=[all(piv((j,)*i,D,x,s)>=0 for i in range(1,N+1) for j in range(1,N//i+1)) for s in P]
    dom=[dominated(D,x,s,N) for s in P]
    assert full==rect==dom,(r,d,N)
    return fmt(P,full)
if __name__=='__main__':
    print('paper table and examples')
    for r,d,Ns in [(Q(3,2),2,(4,6,8,9,10)),(Q(3,2),4,(4,6,8,9,10)),(Q(3,2),6,(4,6,8,9,10,14)),(Q(3,2),8,(4,6,8,9,10)),
                   (Q(5,2),8,(4,6,7,8,9,10)),(Q(3,2),3,(5,6,11,12,14)),(Q(3,2),10,(11,12,14)),(Q(1,2),8,(3,4,12)),(Q(1,4),8,(5,6,12)),
                   (Q(1,6),8,(12,)),(Q(1,8),8,(12,)),(Q(1,12),8,(12,)),(Q(1,16),8,(12,)),(Q(3,4),8,(1,2,10)),(Q(4,3),3,(12,14)),(Q(3),8,(3,10)),(Q(3),6,(3,10)),(Q(2,3),3,(9,12)),(Q(-3,2),1,(4,9))]:
        for N in Ns: print(f'r={r} d={d} N={N}: {locus(r,d,N)}')
    c=0
    for den in range(1,6):
        for num in range(-9,14):
            r=Q(num,den)
            if r.denominator!=den: continue
            for d in (Q(1,2),Q(2,3),1,Q(4,3),Q(3,2),2,Q(5,2),3,4,5,6,7,8,10): locus(r,d,8); c+=1
    print('partitions = rectangles = domination criterion on',c,'pairs at N=8')
