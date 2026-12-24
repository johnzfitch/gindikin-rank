"""Exact checks for the fractional-rank carrier (written 2026-12-22).
Jack functions are built from the definition (triangular + orthogonal), so nothing
here reuses the formulas under test.  z=rD, z'=s, theta=D."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial
import sys
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for t in parts(n-k,k): yield (k,)+t
def conj(l): return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def hooks(l,D):
    c=conj(l); H=Hp=Q(1)
    for i,x in enumerate(l):
        for j in range(x):
            a=x-j-1; e=c[j]-i-1
            H*=a+e*D+1; Hp*=a+e*D+D
    return H,Hp
def F(l,x,D):
    o=Q(1)
    for i,k in enumerate(l):
        for j in range(k): o*=x-i*D+j
    return o
def skew(l,m,x,D):
    o=Q(1)
    for i,k in enumerate(l):
        for j in range(m[i] if i<len(m) else 0,k): o*=x-i*D+j
    return o
def inside(m,l): return len(m)<=len(l) and all(a<=b for a,b in zip(m,l))
def add(a,b,c=1):
    o=dict(a)
    for k,v in b.items():
        o[k]=o.get(k,0)+c*v
        if o[k]==0: del o[k]
    return o
def mulp(a,b):            # product in the power-sum basis
    o={}
    for x,u in a.items():
        for y,v in b.items():
            k=tuple(sorted(x+y,reverse=True)); o[k]=o.get(k,0)+u*v
    return {k:v for k,v in o.items() if v}
def p_in_m(l,n):          # coefficient of m_mu in p_l
    poly={(0,)*n:1}
    for k in l:
        new={}
        for e,c in poly.items():
            for i in range(n):
                f=list(e); f[i]+=k; f=tuple(f); new[f]=new.get(f,0)+c
        poly=new
    return {m:poly.get(m+(0,)*(n-len(m)),0) for m in parts(n)}
def solve(A,B):           # A X = B, Fractions, square
    n=len(A); M=[list(map(Q,A[i]))+list(map(Q,B[i])) for i in range(n)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[p]=M[p],M[c]
        v=M[c][c]; M[c]=[x/v for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return [r[n:] for r in M]
MB={}
def m_basis(n):           # m_mu in the p basis
    if n not in MB:
        P=list(parts(n)); T=[[0]*len(P) for _ in P]
        for i,l in enumerate(P):
            d=p_in_m(l,n)
            for j,m in enumerate(P): T[i][j]=d[m]
        I=[[int(i==j) for j in range(len(P))] for i in range(len(P))]
        X=solve(T,I)
        MB[n]={P[i]:{P[j]:X[i][j] for j in range(len(P)) if X[i][j]} for i in range(len(P))}
    return MB[n]
def z(l):
    o=1
    for k in set(l): o*=k**l.count(k)*factorial(l.count(k))
    return o
def ip(a,b,D): return sum(v*b[k]*z(k)/D**len(k) for k,v in a.items() if k in b)
class Jack:
    def __init__(s,D,n):
        s.D=D; s.P={():{():Q(1)}}; s.N={():Q(1)}
        for k in range(1,n+1):
            mb=m_basis(k); done=[]
            for l in sorted(parts(k)):
                v=dict(mb[l])
                for q in done: v=add(v,s.P[q],-ip(v,s.P[q],D)/s.N[q])
                s.P[l]=v; s.N[l]=ip(v,v,D); done.append(l)
    def expand(s,f):
        return {l:c for l in s.P if (c:=ip(f,s.P[l],s.D)/s.N[l])!=0}
def psd_rank(G):          # exact LDL; returns (is_psd, rank)
    G=[r[:] for r in G]; n=len(G); rk=0; live=list(range(n))
    while live:
        if any(G[i][i]<0 for i in live): return False,rk
        p=next((i for i in live if G[i][i]>0),None)
        if p is None: return all(G[i][j]==0 for i in live for j in live),rk
        live.remove(p); rk+=1
        for i in live:
            f=G[i][p]/G[p][p]
            for j in live: G[i][j]-=f*G[p][j]
    return True,rk
def main():
    TOP=6; half=TOP//2; cnt=0
    sets=[(Q(3,2),Q(3),[Q(3),Q(9,2),Q(5),Q(6),Q(11,2),Q(7,2),Q(1)]),
          (Q(3,2),Q(3,2),[Q(3,2),Q(9,4),Q(5,2),Q(3),Q(2)]),
          (Q(1,2),Q(4),[Q(1),Q(2),Q(5,2),Q(4),Q(7,2)]),
          (Q(3,2),Q(1),[Q(3,2),Q(5,4),Q(2),Q(1,2)]),
          (Q(-3,2),Q(1,2),[Q(-3,4),Q(-1),Q(-3,8)]),
          (Q(2),Q(1,2),[Q(3,4),Q(1,2),Q(1,4)])]
    for r,D,ss in sets:
        J=Jack(D,TOP)
        for l,nn in J.N.items():
            H,Hp=hooks(l,D); assert nn==H/Hp
        ones=[()]+[(1,)*n for n in range(1,TOP+1)]
        # dim(mu,lam): p1^k P_mu
        dim={}
        for m in J.P:
            if sum(m)>half: continue
            for k in range(half-sum(m)+1):
                for l,c in J.expand(mulp(J.P[m],{(1,)*k:Q(1)})).items(): dim[m,l]=c
        for s in ss:
            pi={l:F(l,r*D,D)*F(l,s,D)/hooks(l,D)[1] for l in J.P}
            phi=lambda f:sum(c*pi[l] for l,c in J.expand(f).items())
            # radial law: phi(p1^n) = (rs)_n
            t=Q(1)
            for n in range(TOP+1):
                assert phi({(1,)*n:Q(1)})==t; t*=r*s+n
            # monic Laguerre functions and their Gram matrix
            low=[l for l in J.P if sum(l)<=half]; Lag={}
            for l in low:
                b=1/J.N[l]; v={}
                for m in low:
                    if (m,l) in dim and inside(m,l):
                        k=sum(l)-sum(m)
                        v=add(v,J.P[m],(-1)**k*dim[m,l]/factorial(k)*skew(l,m,r*D,D)*skew(l,m,s,D)/J.N[m]/b)
                Lag[l]=v
            for l in low:
                for m in low:
                    want=hooks(l,D)[0]*pi[l] if l==m else 0
                    assert phi(mulp(Lag[l],Lag[m]))==want,(r,D,s,l,m); cnt+=1
            # moment positivity: phi(f^2)>=0 and phi(p1 f^2)>=0
            G=[[phi(mulp(J.P[a],J.P[b])) for b in low] for a in low]
            low2=[l for l in low if sum(l)<half]
            G1=[[phi(mulp(mulp(J.P[a],J.P[b]),{(1,):Q(1)})) for b in low2] for a in low2]
            ok=all(v>=0 for v in pi.values())
            print(f"r={r} D={D} s={s}: pivots>=0 to deg {TOP}: {ok}; moment form psd,rank: {psd_rank(G)}, with p1: {psd_rank(G1)}")
            if ok: assert psd_rank(G)[0] and psd_rank(G1)[0]
            # binomial series: sum (s)_l P_l / H_l = prod (1-x_i)^(-s) = exp(s sum p_k/k)
            for n in range(1,TOP+1):
                L={}
                for l in parts(n): L=add(L,J.P[l],F(l,s,D)/hooks(l,D)[0])
                R={l:s**len(l)/Q(z(l)) for l in parts(n)}
                assert add(L,R,-1)=={}
    print("Laguerre Gram entries checked exactly:",cnt)
if __name__=='__main__': main()
