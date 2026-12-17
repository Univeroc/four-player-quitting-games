"""Wave 10A. In-memory exact checks only. Players follow cyclic order."""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import prod
from tempfile import TemporaryDirectory
import os
import sympy as sy
import z3

N = range(4)
R=[[0,0,0,0],
   [0,-1,3,-1],
   [-1,0,-1,3],
   [-5,1,-1,-1],
   [3,-1,0,-1],
   [4,-3,2,-3],
   [-1,-5,1,-1],
   [-1,-5,-1,0],
   [-1,3,-1,0],
   [1,-1,-1,-5],
   [4,2,-3,2],
   [-5,-2,0,-2],
   [-1,-1,-5,1],
   [-2,0,-2,-5],
   [0,-2,-5,-2],
   [-1,-1,-1,-1]]
# Empty row is zero padding. Perpetual payoff is separately -1.
def bit(i):
    return 1 << i

def mask(S):
    return sum(map(bit,S))

def subsets(S):
    for k in range(len(S)+1):
        yield from combinations(S,k)

def mass(p,S,A):
    return prod(p[j] if j in A else 1-p[j] for j in S)

def canonical():
    def code(P):
        return sum(int(R[bit(P[j])][P[i]]>0) << (3*i+j-int(j>i))
                   for i in N for j in N if i!=j)
    assert min(map(code,permutations(N)))==660
    for i in N:
        assert R[bit(i)][i]==0
        assert [R[bit((i+j)%4)][i] for j in (1,2,3)]==[-1,3,-1]
    for S in list(subsets(N))[1:-1]:
        assert any(R[bit(j)][i]<0 for i in set(N)-set(S) for j in S)
    for c in (593,594,660):
        M=[[0 if i==j else 2*((c>>(3*i+j-int(j>i)))&1)-1
            for j in N] for i in N]
        assert all(row.count(1)==1 for row in M)
    print("Graph, 14 lifting failures, three obstruction patterns PASS")

def unsat(*args):
    s=z3.SolverFor("QF_NRA")
    s.add(*args)
    assert s.check()==z3.unsat

def obstruction():
    x,y,t=z3.Reals("x y t")
    unsat(x>0,x<1,y>0,y<1,t>=x,t>=y,t<1,
          t >= 0, t <= (1-t)*(x*(1-y)-y*(1-x)-x*y))
    unsat(x>0,x<1,y>0,y<1,t>0,t<1,-t>=(1-t)*x*y)

def phase(i,p):
    a,b,j=[(i+k)%4 for k in (1,3,2)]
    x,y,t=p[a],p[b],p[j]
    B=R[bit(i)+bit(j)][i]
    C=-x*(1-y)-y*(1-x)+x*y*R[bit(a)+bit(b)][i]
    Q=x*(1-y)*R[bit(i)+bit(a)][i]+y*(1-x)*R[bit(i)+bit(b)][i]+x*y*R[15-bit(j)][i]
    H=(B-3)*t/(1-t)
    return H-C-(1-x)*(1-y)*B*t,H-Q

def boxes():
    h=F(1,2)
    for i in N:
        d,w=phase(i,[h]*4)
        assert d==0 and w>0
    lo,hi=h-F(1,100),h+F(1,100)
    for p in product((lo,hi),repeat=4):
        for i in N:
            d,w=phase(i,p)
            assert w>0 and d*(p[i^2]-h)*(1 if i==0 else -1)>0
    print("Exact cycle and strict Miranda box PASS")

def floors():
    for i in N:
        a,b=(i+1)%4,(i+2)%4
        assert max(R[bit(a)][i],R[bit(a)+bit(i)][i])==-1
        z=[F(0)]*4
        z[a],z[b]=F(1,4),F(1,100)
        H=[]
        for j in N:
            S=set((a,b))-{j}
            H.append(sum((R[mask(A)|bit(j)][j]-R[mask(A)][j])*prod(z[k] for k in A)
                         for A in subsets(S) if A))
        assert H[a]==-4*z[b] and H[b]==2*z[a]
        assert all(H[j]<=max(r[j] for r in R) for j in N)
        C=sum(R[mask(A)][i]*prod(z[k] for k in A) for A in subsets((a,b)))
        Q=sum(R[mask(A)|bit(i)][i]*prod(z[k] for k in A) for A in subsets((a,b)))
        assert C<-(z[a]+z[b]+z[a]*z[b])/10
        assert Q<-(1+z[a])*(1+z[b])/10
    assert R[5][0]==4 and R[5][2]==2
    assert [R[10|bit(i)][i] for i in N]==[-5,2,-5,2]
    assert all(max(r[i] for r in R)>=3 for i in N)
    print("Floor traps and half-space domination PASS")

def extinction():
    p=z3.Reals("p0 p1 p2 p3")
    cond=[]
    for i in N:
        S=set(N)-{i}
        d=sum((R[mask(A)|bit(i)][i]-R[mask(A)][i])*mass(p,S,A)
              for A in subsets(S) if A)
        cond.append((d,mass(p,S,())))
    for k in N:
        ds=[d+5*e if i==k else d for i,(d,e) in enumerate(cond)]
        unsat(p[k]==1,*[z3.And(x>=0,x<=1,x*d>=0,(1-x)*d<=0)
                        for x,d in zip(p,ds)])
        i=(k+1)%4
        assert R[bit(k)][i]<0<R[bit(k)+bit(i)][i]
    print("Four extinction systems UNSAT and lone actors excluded")

def stationary(S):
    # Degree-two tensor Bernstein controls, common denominator 2^len(S).
    M=sy.Matrix([[R[bit(j)][i] for j in S] for i in S])
    w=sy.ones(1,len(S))*M.inv()
    grid=list(product(range(3),repeat=len(S)))
    ids={u:k for k,u in enumerate(grid)}
    rows=[[0]*len(grid) for i in N]
    for A,B in product(subsets(S),repeat=2):
        u=tuple(int(j in A)+int(j in B) for j in S)
        for i in N:
            rows[i][ids[u]]+=(R[mask(A)|bit(i)][i]*int(bool(set(B)-{i}))-R[mask(A)&~bit(i)][i]) << (len(S)-u.count(1))
    lines=[]
    for j in range(len(S)):
        lines.append([[ids[u[:j]+(k,)+u[j+1:]] for k in range(3)] for u in grid if u[j]==0])
    def walk(T,d,origin):
        assert d<80
        if any(min(T[i])>0 or (i in S and max(T[i])<0) for i in N):
            return 1
        if origin and all(sum(w[k]*T[i][j] for k,i in enumerate(S))<0 for j in range(1,len(grid))):
            return 1
        L,U=([r[:] for r in T] for _ in range(2))
        for i in N:
            for a,b,c in lines[d%len(S)]:
                x,y,z=T[i][a],T[i][b],T[i][c]
                L[i][a],L[i][b],L[i][c]=4*x,2*(x+y),x+2*y+z
                U[i][a],U[i][b],U[i][c]=x+2*y+z,2*(y+z),4*z
        return 1+walk(L,d+1,origin)+walk(U,d+1,False)
    return walk(rows,0,True)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as tmp:
        old=os.getcwd()
        try:
            os.chdir(tmp)
            canonical()
            obstruction()
            boxes()
            floors()
            extinction()
            counts=[stationary(S) for S in subsets(N) if len(S)>=2]
            assert len(counts)==11
            print("Stationary exclusion nodes",counts)
        finally:
            os.chdir(old)
    print("Wave 10A PASS")

