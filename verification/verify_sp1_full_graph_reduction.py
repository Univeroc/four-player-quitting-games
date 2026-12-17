"""SP1. Exact sign enumeration, lexicographic LCP degree and drift checks."""
from itertools import permutations, product, combinations
from pathlib import Path
import json
from math import prod
import z3 as z
N=range(4)
E=[(i,j) for i in N for j in N if i!=j]
P=list(permutations(N))
bad=[596,598,630,659,669,674,678,686,742,758,1782]
data=json.loads(Path(__file__).with_name('sp1_full_graph_lcp_degree_audit.json').read_text())['4']
good=[a['code'] for a in data['survivors']]
def adj(c):
    return {e for k,e in enumerate(E) if c>>k&1}
def parity(p):
    return (-1)**sum(i>j for i,j in combinations(p,2))
def terms(A,R,C):
    return [parity(p)*prod(A[i][j] for i,j in zip(R,p)) for p in permutations(C)]
def minus(i):
    return [j for j in N if j!=i]
def degree_test(c,drift=False):
    # independent positive row and column scaling on a spanning tree
    a=adj(c)
    V=z.Reals('a b c d e')
    m=dict(zip(Vpos,V))
    A=[[0 if i==j else (1 if (i,j) in a else -1)*m.get((i,j),1)
        for j in N] for i in N]
    s=z.SolverFor("QF_NRA")
    s.add(*[v>0 for v in V])
    if drift:
        for i,j,k in permutations(N,3):
            if i!=min(i,j,k) or not all((x,y) in a and (y,x) not in a for x,y in [(i,j),(j,k),(k,i)]):continue
            l,=set(N)-{i,j,k}
            fail=[A[i][j]*A[j][k]*A[k][i]<=-A[j][i]*A[k][j]*A[i][k]]
            for _ in range(3):
                fail.append(A[l][i]*A[k][j]*A[i][k]-A[l][j]*A[k][i]*A[i][k]+A[l][k]*A[k][i]*A[i][j]<0)
                i,j,k=j,k,i
            s.add(z.Or(fail))
        a1,b1,c1,d1,e1=V
        if c in (675,683):
            sig=1 if c==683 else -1
            U=a1-b1-d1
            W=e1*(a1-b1)+b1*d1
            # at t=U/W need F>0 ; lower F<0
            s.add(z.Not(z.And(U>0,U>sig*W,
                d1*(U-sig*W)>c1*(W+(d1-e1)*U),
                z.Or(sig==1,a1-b1<c1))))
        if c in (819,883):
            sig=1 if c==883 else -1
            L=1+c1-e1
            R=c1-d1
            fl=-sig*(1+c1)-b1
            fr=c1*(a1-sig*d1)-b1*d1
            # crossing F sign from weighted interpolation of y2' - y2
            cross=R*(-sig*e1-b1)-L*(a1-sig*d1-b1)
            s.add(L!=0,R!=0,fl!=0,fr!=0,cross!=0)
            s.add(z.Not(z.Or(z.And(L>0,R>0,fl<0,fr>0),
                z.And(L>0,R<0,fl<0,cross<0),
                z.And(L<0,R>0,fr>0,cross<0))))
    def sign(t):
        f=z.simplify(z.RealVal(0)+z.Sum(t),som=True)
        if z.is_rational_value(f) and f.as_fraction()==0:return None
        def sg(x):
            if z.is_rational_value(x):return 1 if x.as_fraction()>0 else -1
            if z.is_mul(x):return prod(sg(y) for y in x.children())
            assert any(x.eq(v) for v in V),x
            return 1
        signs=set(map(sg,f.children() if z.is_add(f) else [f]))
        if len(signs)==1:return z.BoolVal(1 in signs)
        s.add(f!=0)
        return f>0
    B=[]
    for mask in range(16):
        S=[i for i in N if mask>>i&1]
        if len(S)==1:continue
        H=[[A[i][j] if j in S else -int(i==j) for j in N] for i in N]
        d=sign(terms(H,N,N))
        inv=[[sign([(-1)**(i+j)*x for x in terms(H,minus(i),minus(j))])
              for i in N] for j in N]
        B.append((d,inv,len(S)))
    def eq(p,eps):
        L=[]
        for d,inv,k in B:
            cond=[]
            for row in inv:
                i=next(i for i in p if row[i] is not None)
                cond.append(row[i]==(d if eps[i]>0 else z.Not(d)))
            L.append(z.If(z.And(cond),z.If(d,1,-1)*(-1)**k,0))
        return z.simplify(z.Sum(L)==1)
    for p in P:
        for eps in [(1,)*4,(-1,)*4,tuple(1 if i==p[0] else -1 for i in N)]:
            s.add(eq(p,eps))
    s.set(timeout=120000)
    if c in (819,883) and drift:
        for x,y in product([1,-1],repeat=2):
            sub=z.SolverFor('QF_NRA')
            sub.set(timeout=120000)
            sub.add(*s.assertions(),x*L>0,y*R>0)
            ans=sub.check()
            print(c,x,y,ans,sub.model() if ans==z.sat else '',flush=True)
            if ans!=z.unsat:return ans
        return z.unsat
    ans=s.check()
    print(c,ans,s.model() if ans==z.sat else '',flush=True)
    return ans

from fractions import Fraction as F
from math import lcm
Vpos=[(2,1),(2,3),(1,3),(3,1),(3,2)]
def mat(c,v):
    a=adj(c)
    m=dict(zip(Vpos,v))
    return [[0 if i==j else (1 if (i,j) in a else -1)*m.get((i,j),1)
        for j in N] for i in N]
def det(A):
    if len(A)==2:return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]]) for j,x in enumerate(A[0]) if x)
def deg(A):
    ans=0
    for k in (2,3,4):
        for S in combinations(N,k):
            B=[[A[i][j] for j in S] for i in S]
            d=det(B)
            if not d:return None
            if any(max(row)<=0 for row in B):continue
            X=[]
            for j in range(k):
                x=det([r[:j]+[1]+r[j+1:] for r in B])
                if not x:return None
                if x*d<0:break
                X.append(x)
            else:
                Y=[(sum(A[i][j]*x for j,x in zip(S,X))-d)*d for i in N if i not in S]
                if 0 in Y:return None
                if all(y>0 for y in Y):ans+=1 if d>0 else -1
    return ans

def obstruct(A,L):
    # unnormalized path with initial two free coordinates t,1-t
    def walk(i,U,V,den,lo,hi,left):
        if not left:
            return all(sum(U)*t+sum(V)*(1-t)<=den for t in (lo,hi))
        for j in N:
            if A[i][j]<=0 or A[j][i]>=0:continue
            h=-A[j][i]
            def step(X):return [h*X[k]+A[k][i]*X[j] for k in N]
            R,T=step(U),step(V)
            p,q=lo,hi
            for r,t in zip(R,T):
                if r<0 and t<0:p,q=1,0
                elif r<0:q=min(q,F(t,t-r))
                elif t<0:p=max(p,F(-t,r-t))
            if p<=q and max(U[j]*x+V[j]*(1-x) for x in (p,q))>0:
                if not walk(j,R,T,den*h,p,q,left-1):return False
        return True
    for h,i in E:
        if A[h][i]>0>A[i][h]:
            j,k=sorted(set(N)-{h,i})
            lo,hi=F(0),F(1)
            for b in N:
                def num(col):
                    return det([r[:b]+[int(x==col)]+r[b+1:] for x,r in enumerate(A)])*det(A)
                r,t=num(j),num(k)
                if r<0 and t<0:lo,hi=1,0
                elif r<0:hi=min(hi,F(t,t-r))
                elif t<0:lo=max(lo,F(-t,r-t))
            if lo<=hi and not walk(i,[int(x==j) for x in N],[int(x==k) for x in N],1,lo,hi,L):return False
    return True

def integer(A):
    return [[int(x*lcm(*(F(y).denominator for y in r))) for x in r] for r in A]

def escape(A,h,i):
    # t = first free coordinate, total 1
    j,k=sorted(set(N)-{h,i})
    signs=set()
    def walk(b,U,V,lo,hi,path):
        for g in N:
            if A[b][g]<=0 or A[g][b]>=0:continue
            w=-A[g][b]
            def step(X):return [w*X[l]+A[l][b]*X[g] for l in N]
            R,T=step(U),step(V)
            p,q=lo,hi
            for r,t in zip(R,T):
                if r<0 and t<0:p,q=1,0
                elif r<0:q=min(q,F(t,t-r))
                elif t<0:p=max(p,F(-t,r-t))
            if p>q:continue
            H=path+[(U[g],V[g])]
            def valid(x):return all(u*x+v*(1-x)>0 for u,v in H)
            if not valid((p+q)/2):continue
            if (b,g)!=(h,i):
                assert len(H)<6
                walk(g,R,T,p,q,H)
            else:
                a=sum(T)-sum(R)
                d=R[j]-T[j]-sum(T)
                xs=[p,q,(p+q)/2]
                if a and p<F(-d,2*a)<q:xs.append(F(-d,2*a))
                for x in xs:
                    y=a*x*x+d*x+T[j]
                    if y or valid(x):signs.add((y>0)-(y<0))
    walk(i,[int(x==j) for x in N],[int(x==k) for x in N],F(0),F(1),[])
    return len(signs)<=1 and 0 not in signs
W="""596 13/12 11/14 1/10 19 5/9
686 16/13 16 5/2 7/15 2/7
593 3/8 13 3/4 7/20 5/18
594 19/17 1/7 1/10 5/8 3/8
595 19/5 7/10 1/9 2/9 5/6
597 1/10 13/20 4/9 11/16 10/19
625 1/4 2/7 2/3 1/9 4/7
626 8 1/7 8/3 19/20 19/13
627 1 7/8 8/17 4/7 1
660 5 1 5/13 2/17 3/17
661 5/4 9/8 1 3/16 11/19
666 9 1/2 13/4 1/9 4/7
667 18 5/2 19/15 4/3 3/13
670 8 1/9 6/5 7/6 12/13
694 3/4 2/13 3/13 7/13 1/5
737 3/10 10/7 3 7/19 13/9
739 1/4 3/5 4/5 2/7 16
741 2 8/5 20 7/5 4/3
753 1/4 18 1/7 2/13 2/5
755 1/9 3/8 1/5 3/20 1/2
756 19/12 1 4/17 3/10 9/20
757 3/5 13/15 1/8 3/8 11/18
826 14/5 14/5 1/17 5/17 13/9
827 13/6 13/4 16/3 20/7 20/11
947 1 1/15 1/3 3/19 4
955 19/5 9/5 7/9 2/15 8/7
1907 9/19 1 17/2 5 15/14
675 3/4 1/16 3/4 1/2 1/4
683 17 17/6 1/16 9/5 1/6
819 11/4 3 1 1/2 5/2
883 1/2 5/8 2 1 1/4"""

closed={675,683,686,819,826,827,883,947,955,1907}
def enumerate_graphs():
    tree=set(E)-set(Vpos)
    visited={0}
    for _ in range(8):
        for i,j in tree:
            if i in visited or j+4 in visited:visited.update((i,j+4))
    assert len(tree)==7 and len(visited)==8
    seen=set()
    result=[]
    counts=[0]*3
    for c in range(4096):
        if c in seen:continue
        a=adj(c)
        seen.update(sum(1<<E.index((p[i],p[j])) for i,j in a) for p in P)
        if any(not any(r==i for r,j in a) for i in N):counts[0]+=1;continue
        if any(sum(j==k for i,j in a)==3 for k in N):counts[1]+=1;continue
        rem=set(N)
        while True:
            if any(not any((i,j) in a for j in rem) for i in rem):
                counts[2]+=1;break
            h=next((i for i in rem if all((i,j) in a for j in rem-{i})),None)
            if h is None:result.append(c);break
            rem.remove(h)
    assert counts==[92,76,10] and result==sorted(good+bad)
    for row in data['survivors']:
        a=adj(row['code'])
        assert a=={(i,j) for i,r in enumerate(row['pos_rows']) for j in r}
        assert row['der']==any(all((i,p[i]) in a for i in N) for p in P)
        for k in N:a |= {(i,j) for i in N for j in N if (i,k) in a and (k,j) in a}
        assert row['sc']==(len(a)==16)
    print('Tier 2 sign exclusions',counts)
def witnesses():
    checked=set()
    for line in W.splitlines():
        key,*v=line.split()
        c=int(key)
        A=integer(mat(c,list(map(F,v))))
        assert deg(A)==1,c
        checked.add(c)
        if c in closed:continue
        if c in (593,737,739):
            edge=(0,1) if c==593 else (3,0)
            D={(i,j) for i,j in E if A[i][j]>0>A[j][i]}-{edge}
            assert not any(all((p[i-1],p[i]) in D for i in range(k))
                for k in (3,4) for p in permutations(N,k))
            assert escape(A,*edge),c
        else:assert obstruct(A,20),c
    assert checked==set(good)|{596,686}
    print('Tier 2 degree-one witnesses',len(checked),'drift obstructions', sorted(checked-closed),flush=True)
if __name__=='__main__':
    assert __debug__
    enumerate_graphs()
    for code in (675,683,819,883,1907):
        s=1 if code in (683,883,1907) else -1
        T=mat(code,[2,3,4,5,6])
        if code in (675,683):
            assert T==[[0,1,1,-1],[s,0,-1,4],[-1,2,0,-3],[1,-5,-6,0]]
        else:
            assert T==[[0,1,1,-1],[-1,0,1,4],[s,-2,0,3],[1,5 if code==1907 else -5,-6,0]]
    witnesses()
    for c in sorted(set(bad)-{596,686}):assert degree_test(c)==z.unsat
    for c in sorted(closed-{1907}):assert degree_test(c,True)==z.unsat
    print('Tier 3 complete. 197 closed, 21 residual.')

