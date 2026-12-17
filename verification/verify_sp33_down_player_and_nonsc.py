from verify_sp1_full_graph_reduction import W, mat, deg, integer, adj, N, E, F
from verify_sp1_full_graph_reduction import obstruct, escape
import numpy as np
import z3
from itertools import product, combinations, permutations
from functools import lru_cache
from math import prod
codes=[593,594,595,596,626,660,661,666,667,737,741,756]
def matrix(c):
    v=next(row.split()[1:] for row in W.splitlines() if row.startswith(str(c)+' '))
    return integer(mat(c,list(map(F,v))))
@lru_cache(None)
def layout(S):
    bits=list(product(range(2),repeat=len(S)))
    ix=[sum(3**k*(x+y) for k,(x,y) in enumerate(zip(a[::-1],b[::-1]))) for a in bits for b in bits]
    masks=[sum(x<<i for i,x in zip(S,a)) for a in bits]
    return masks,np.array(ix),np.bincount(ix)
def coeff(R,S):
    masks,ix,count=layout(S)
    A=[]
    for i in N:
        u=[m&~(1<<i) for m in masks]
        Q=np.array([R[m|1<<i][i] for m in u],dtype=R.dtype)
        C=np.array([R[m][i] for m in u],dtype=R.dtype)
        V=Q[:,None]*np.array([int(m!=0) for m in u],dtype=object)-C[:,None]
        row=np.zeros(len(count),dtype=R.dtype)
        np.add.at(row,ix,V.ravel())
        A.append(row*np.array([2**len(S)//int(k) for k in count],dtype=object))
    return np.array(A).reshape((4,)+(3,)*len(S))
def check(R,S,limit=4000):
    A=coeff(R,S)
    # linear combination negative to first order at origin
    import sympy as sy
    M=sy.Matrix([[R[1<<j,i] for j in S] for i in S])
    w=sy.ones(1,len(S))*M.inv()
    w=[int(x*sy.ilcm(*[a.q for a in w])) for x in w]
    stack=[(A,0,True)]
    n=0
    while stack:
        B,d,o=stack.pop()
        n+=1
        if n>limit or d>100:return -n
        flat=B.reshape(4,-1)
        if any(flat[i].min()>0 or (i in S and flat[i].max()<0) for i in N):continue
        if o and (np.array(w,dtype=R.dtype)@flat[list(S),1:]).max()<0:continue
        k=1+d%len(S)
        a,b,c=np.moveaxis(B,k,0)
        m=a+2*b+c
        stack.append((np.stack([m,2*(b+c),4*c],axis=k),d+1,False))
        stack.append((np.stack([4*a,2*(a+b),m],axis=k),d+1,o))
    return n
def game(c,p,x,y,h,l,dtype=object):
    M=matrix(c)
    R=np.zeros((16,4),dtype=dtype)
    for i in N:
        for m in range(1,16):
            if m>>i&1:continue
            if m.bit_count()==1:
                j=m.bit_length()-1
                R[m,i]=F(M[i][j],max(map(abs,M[i])))
                L=x if p[j]==i else -y
            else:
                R[m,i]=h
                L=-l
            if c==667 and m.bit_count()==1:
                L=[[0,10,-10,-1],[-1,0,-1,10],[1,-1,0,F(-1,10)],[-1,F(-1,10),1,0]][i][j]
            R[m|1<<i,i]=R[m,i]+L
    return R
supports=[S for k in (2,3,4) for S in combinations(N,k)]

def unsat(*args):
    s=z3.SolverFor('QF_NRA')
    s.add(*args)
    assert s.check()==z3.unsat
def star():
    import sympy as sy
    R=[[0]*4 for _ in range(16)]
    K=10**9
    for i in N:
        for m in range(1,16):
            if m>>i&1:continue
            R[m][i]=2 if i==0 else -1
            R[m|1<<i][i]=R[m][i]+((-1 if i==0 else K+1 if m==1 else 0) if m.bit_count()==1 else 0)
    assert all(R[m][0]>=0 for m in range(1,16) if m&1)
    u=sy.symbols('x:4')
    pairs=[]
    for S in supports:
        H=[];G=[]
        for i in S:
            h=g=0
            for k in range(1,len(S)):
                for U in combinations(set(S)-{i},k):
                    m=sum(1<<j for j in U)
                    v=prod(u[j] for j in U)
                    g+=R[m|1<<i][i]*v
                    h+=(R[m|1<<i][i]-R[m][i])*v
            H.append(h);G.append(g)
        D=(-sy.Matrix(H).jacobian([u[i] for i in S])).det()
        if D:
            assert D==K+1 and all(g.subs(dict.fromkeys(u,1))>0 for g in G)
            pairs.append(S)
    assert pairs==[(0,j) for j in (1,2,3)]
    w=z3.Reals('w0 w1 w2 w3')
    for a in range(1,16):
        unsat(*[w[i]>0 if a>>i&1 else w[i]==0 for i in N],
              *[sum(w[i]*R[(1<<j)|1][i] for i in (0,j))<=0 for j in (1,2,3)])
    z,e,B,L=z3.Reals('z e B L')
    unsat(z>0,e>0,B>0,L>0,L*z<=e,B*z*L>B*e*(1+z))
    print('Star: 3 positive determinants, 15 weight exclusions + pair bound UNSAT')
def audit():
    for c,digits in zip(codes,'1200 1230 1230 1302 1230 1302 1302 2010 2031 1230 1302 1302'.split()):
        p=list(map(int,digits))
        A=matrix(c)
        assert deg(A)==1
        a=adj(c)
        edges={(i,j) for i,j in a if (j,i) not in a}
        cycles=[P for k in (3,4) for P in permutations(N,k) if P[0]==min(P)
                and all((P[i-1],P[i]) in edges for i in range(k))]
        for P in cycles:
            assert len(P)==3 and prod(A[P[i-1]][P[i]] for i in range(3))>prod(-A[P[i]][P[i-1]] for i in range(3))
        if cycles:
            edge={593:(0,1),737:(3,0)}[c]
            assert escape(A,*edge)
        else:assert obstruct(A,20)
        reach=a|{(i,i) for i in N}
        for k in N:reach|={(i,j) for i in N for j in N if (i,k) in reach and (k,j) in reach}
        sinks=sorted({tuple(j for j in N if (i,j) in reach) for i in N if all((j,i) in reach for j in N if (i,j) in reach)})
        R=game(c,p,1,10 if c==596 else 1,0,1)
        for j in N:
            x=z3.Real("lone")
            unsat(x>0,x<=1,*[x*R[(1<<i)|(1<<j),i]<=R[1<<j,i] for i in N if i!=j])
            assert p[j]!=j and p[p[j]]!=j
            for i in N:
                if i==j:continue
                for m in range(1,16):
                    if m>>j&1 and not m>>i&1:
                        diff=R[m|1<<i,i]-R[m,i]
                        assert diff>0 if m==1<<j and p[j]==i else diff<0
        # C(empty)=0 in the polynomial. Perpetual payoff is separately -1.
        counts=[check(R,S,20000) for S in supports]
        assert min(counts)>0,(c,counts)
        print(c,sinks,sum(counts),flush=True)
if __name__=='__main__':
    assert __debug__
    star()
    audit()
    print('48 lone-actor systems UNSAT. PASS')

