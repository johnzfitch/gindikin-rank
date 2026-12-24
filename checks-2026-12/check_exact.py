"""The exact all-degree locus and the exact least cutoff N_0 (2026-12-22).
Prediction: records of roots mD-n above and below x=rD.  Test: signs of every rectangle pivot,
computed directly as products over cells.  Exact arithmetic in Q or Q(sqrt 2)."""
from fractions import Fraction as Q
from math import floor,sqrt,gcd
class R2:                                   # u+v*sqrt2
    __slots__=('u','v')
    def __init__(s,u,v=0): s.u=Q(u); s.v=Q(v)
    def __sub__(s,o): return R2(s.u-o.u,s.v-o.v)
    def __add__(s,o): return R2(s.u+o.u,s.v+o.v)
    def sg(s):
        u,v=s.u,s.v
        if u>=0 and v>=0: return int(u>0 or v>0)
        if u<=0 and v<=0: return -1
        return (1 if u*u>2*v*v else -1) if u>0 else (1 if 2*v*v>u*u else -1)
    def __lt__(s,o): return (s-o).sg()<0
    def __le__(s,o): return (s-o).sg()<=0
    def __eq__(s,o): return s.u==o.u and s.v==o.v
    def __hash__(s): return hash((s.u,s.v))
    def half(s,o): return R2((s.u+o.u)/2,(s.v+o.v)/2)
    def fl(s): return float(s.u)+float(s.v)*sqrt(2)
def root(m,n,D):
    return R2(m*D.u-n,m*D.v) if isinstance(D,R2) else m*D[0]-n*D[1]     # rational: integers, unit = D[1]
def sg(w): return w.sg() if isinstance(w,R2) else (w>0)-(w<0)
def fl(w): return w.fl() if isinstance(w,R2) else float(w)
def predict(x,D,M):
    """least cell of x (or None), interval ends with their least cells, record test; roots with m,n<M"""
    cells=[(m,n,root(m,n,D)) for m in range(M) for n in range(M)]
    least={}
    for m,n,z in cells:
        if z not in least: least[z]=(m,n)       # m increasing => least cell of the chain
    c0=least.get(x)
    A=[(m,n,z) for m,n,z in cells if x<z and (c0 is None or n<c0[1])]
    B=[(m,n,z) for m,n,z in cells if z<x and (c0 is None or m<c0[0])]
    ep=min((z for _,_,z in A),default=None); em=max((z for _,_,z in B),default=None)
    # running extremes: records of s in A need no smaller root in an earlier row (columns for B)
    up=set(); low=set()
    for key,src,out,lt in ((0,A,up,1),(1,B,low,-1)):
        cur=None
        for k in sorted({c[key] for c in src}):
            zs=[c[2] for c in src if c[key]==k]
            out.update(z for z in zs if cur is None or (z<=cur if lt>0 else cur<=z))
            e=min(zs) if lt>0 else max(zs)
            if cur is None or (e<cur if lt>0 else cur<e): cur=e
    def member(s):
        if s==x: return True
        if x<s:
            if ep is None or s<=ep: return True
            return s in up
        if em is None or em<=s: return True
        return s in low
    N0=max([(least[e][0]+1)*(least[e][1]+1) for e in (ep,em) if e is not None],default=0)
    return c0,ep,em,member,N0
def firstbad(x,s,D,N):
    """least area ij<=N of a rectangle with negative pivot, by direct cell products"""
    T={};best=None
    for i in range(1,N+1):
        for j in range(1,N//i+1):
            z=root(i-1,j-1,D); c=sg(x-z)*sg(s-z)
            row=c*(T[i,j-1][1] if j>1 else 1); full=row*(T[i-1,j][0] if i>1 else 1)
            T[i,j]=(full,row)
            if full<0 and (best is None or i*j<best): best=i*j
    return best
def test(x,D,M,cap,lo,hi):
    c0,ep,em,mem,N0=predict(x,D,M)
    assert N0<=cap,(N0,cap)
    pts=sorted({z for m in range(M) for n in range(M) if lo<=fl(z:=root(m,n,D))<=hi}|{x},key=fl)
    one=R2(1) if isinstance(D,R2) else 2
    S=[pts[0]-one]+pts+[p.half(q) if isinstance(D,R2) else (p+q)//2 for p,q in zip(pts,pts[1:])]+[pts[-1]+one]
    worst=0
    for s in S:
        b=firstbad(x,s,D,N0+6)
        assert (b is None)==mem(s),(x,D,s,b,mem(s))
        if b: worst=max(worst,b)
    assert worst==N0,(x,D,worst,N0)
    return len(S)
if __name__=='__main__':
    n=p=0
    for a in range(1,7):
        for b in range(1,6):
            if gcd(a,b)>1: continue
            D=Q(a,b)
            for r in sorted({Q(u,q) for q in (1,2,3,5) for u in range(-2*q,3*q)}|{t/a for t in map(Q,range(-2*a,3*a))}):
                if r==0: continue
                x=r*D; lim=int(3*a+3*b+abs(x)*b)+6; M=min(lim,40)
                q=2*b*r.denominator; dd=(int(D*q),q); w=(3+2*float(D))*q
                p+=test(int(x*q),dd,M,1000,float(x)*q-w,float(x)*q+w); n+=1
    print('rational steps:',n,'pairs,',p,'test points: locus and least cutoff exact')
    n=p=0
    for D in (R2(0,1),R2(-1,1),R2(3,-1),R2(Q(1,2),1),R2(0,Q(1,2))):
        for m in range(0,6):
            for k in range(0,6):
                if (m,k)==(0,0): continue
                x=root(m,k,D); p+=test(x,D,16,1000,x.fl()-3,x.fl()+3); n+=1
    print('irrational steps, rD in the content set:',n,'pairs,',p,'test points')
    # rD outside the content set, irrational step: compare W_N with prediction on roots of small cells
    for D,x in ((R2(0,1),R2(1)),(R2(0,1),R2(0,Q(1,2))),(R2(-1,1),R2(1))):
        c0,ep,em,mem,_=predict(x,D,45); assert c0 is None
        got=[z for z in {root(m,n,D) for m in range(12) for n in range(12)} if firstbad(x,z,D,900) is None]
        want=[z for z in {root(m,n,D) for m in range(12) for n in range(12)} if mem(z)]
        assert set(got)==set(want); print('D=%.5f x=%.5f isolated points from cells m,n<12:'%(D.fl(),x.fl()),[round(z.fl(),5) for z in sorted(got,key=lambda z:z.fl())])
    for r,d in [(Q(3,2),6),(Q(3,2),10),(Q(3,2),3),(Q(3,2),8),(Q(5,2),8),(Q(1,4),8),(Q(1,6),8),(Q(3,4),4),(Q(2,3),3),(Q(4,3),3),(Q(-3,2),1)]:
        D=R2(Q(d)/2); x=R2(r*D.u); c0,ep,em,mem,N0=predict(x,D,30)
        L=sorted({root(m,n,D).u for m in range(30) for n in range(30)})
        print('r=%s d=%s: interval [%s,%s], isolated %s, N_0=%d'%(r,d,em and em.u,ep and ep.u,[str(z) for z in L if mem(R2(z)) and not ((em is None or em.u<=z) and (ep is None or z<=ep.u))],N0))
