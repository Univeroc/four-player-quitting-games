"""HF5 exact lift and validated tail checks. Numbers are the replayed binary64 payoffs."""
from verify_core4_middle import Q,I,Jet,const,dot,require,np,root
from fractions import Fraction as F
import json
from pathlib import Path
from itertools import permutations

def load_data():
    return json.loads(Path(__file__).with_name("hf5_replay.json").read_text(),parse_float=lambda x:F(float(x)))

def lifts(R):
    for i,j,k in permutations(range(4),3):
        if i>j or i>k:
            continue
        a,b,c = R[i][j],R[j][k],R[k][i]
        u,v,w = -R[i][k],-R[j][i],-R[k][j]
        if min(a,b,c,u,v,w)<=0 or a*b*c<=u*v*w:
            continue
        y=(a*b*c-u*v*w)/(a*c+u*(c+w))
        z=c*y/(y+v)
        x=a*z/(z+w)
        require(b*x/(x+u)==y,'return')
        S=[v/(y+v),w/(z+w),u/(x+u)]
        o=6-i-j-k
        def step(r,p,l):
            return [p*t+(1-p)*row[l] for t,row in zip(r,R)]
        r=[F(0)]*4
        for p,l in zip(S,(i,j,k)): r=step(r,p,l)
        r0=[t/(1-S[0]*S[1]*S[2]) for t in r]
        r=r0
        mins=[]
        for p,l in zip(S,(i,j,k)):
            require(0<p<1 and r[l]==0 and min(r[q] for q in (i,j,k))>=0,'drift')
            mins.append(r[o])
            r=step(r,p,l)
        require(r==r0,'cycle')
        yield (i,j,k),S,min(mins)

players=(0,2,3)

def point(f):
    v=F(f)*Q
    require(v.denominator==1,'dyadic')
    return I(int(v),int(v))


def params(t):
    R=[[t[1<<j][i]-1 for j in range(4)] for i in range(4)]
    B=[[t[(1<<j)|(1<<i)][i]-1 for j in range(4)] for i in range(4)]
    for mask in range(1,16):
        for i in range(4):
            if mask.bit_count()>=2 and not mask>>i&1:
                require(t[mask][i]==0,'bystander')
            if mask.bit_count()>=3 and mask>>i&1:
                require(t[mask][i]==-10,'triple')
    return R,B


def basis(R,B):
    H=np.array([[float(B[i][j]-R[i][j]) for j in players] for i in players])
    G=np.array([[float(B[i][j]) for j in players] for i in players])
    w,V=np.linalg.eig(np.linalg.solve(H,G))
    order=np.argsort(abs(w))
    V=V[:,order[[1,0,2]]]
    if V[0,0]<0: V[:,0]*=-1
    return V,w[order[1]]


def stage(R,B,L,m=1):
    h=[];g=[];d=[]
    for k,i in enumerate(players):
        u,v=[a for j,a in enumerate(L) if j!=k]
        h.append(sum((B[i][j]-R[i][j])*a for j,a in zip(players,L))-10*m*u*v)
        g.append(sum(B[i][j]*a for j,a in zip(players,L))-11*m*u*v)
        d.append((1+m*u)*(1+m*v))
    return h,g,d


def jet(center,radii):
    return [Jet(I(a-b,a+b),{i:const(1)}) for i,(a,b) in enumerate(zip(center,radii))]


def inverse(F):
    J=np.zeros((len(F),len(F)))
    for i,w in enumerate(F):
        for k,a in w.g.items():
            if k<len(F):
                J[i,k]=a.mid()/Q
    return [[int(x*Q) for x in row] for row in np.linalg.inv(J)]


def need(F,A,box,radii,ext):
    # sparse exact dyadic bound on I-AJ, including external input columns
    cols=[[] for r in radii]
    e=[]
    for i,row in enumerate(box):
        err=0
        for k,v in row.g.items():
            cols[k].append((i,v.mid()))
            err+=v.rad()*radii[k]
        e.append(err+Q*(F[i].v.mag()+ext[i]))
    out=[]
    for i,row in enumerate(A):
        total=sum(abs(a)*b for a,b in zip(row,e))
        for k,col in enumerate(cols):
            total+=abs((Q*Q if k==i else 0)-sum(row[j]*a for j,a in col))*radii[k]
        out.append((total+Q*Q-1)//(Q*Q))
    return out


def block(R,B,V,lam,debug):
    def ev(rad):
        w,q,Z,z,W,m=jet(center,rad)
        Y=[dot(row,(1,z,w)) for row in V]
        N=[q*dot(row,(1,Z,W)) for row in V]
        _,g,d=stage(R,B,Y,m)
        h,_,_=stage(R,B,N,m)
        return [p*a-b for p,a,b in zip(d,h,g)],Y,q
    center=[0,int(lam*Q),0,0,0,0]
    rad=[Q//128,Q//500,Q//64,Q//64,Q//128,Q//32768]
    F,_,_=ev([0]*6)
    box,Y,q=ev(rad)
    bounds=need(F,inverse(F),box,rad,[0]*3)
    if debug:print('block',[a/b for a,b in zip(bounds,rad)])
    require(all(a<b for a,b in zip(bounds,rad)),'tail box')
    require(min(w.v.l for w in Y)>0 and sum(w.v.h for w in Y)<2*Q
            and q.v.l>0 and 100*q.v.h<92*Q,'tail positivity')


def drift(R,P,extra=None):
    v=[0,P,0,0]
    for i,k in [(0,1),(1,3),(3,2)]:
        q=v[k]/(v[k]-R[k][i])
        if extra is not None:
            extra.extend([q,1-q])
        v=[(1-q)*a+q*r[i] for a,r in zip(v,R)]
        v[k]=v[i]=0
    if extra is not None:extra.extend([v[0],v[1]])
    return v


def start(R,B,P,b,j,count,checks=None):
    v=drift(R,P,checks)
    # count equal increments in unnormalised survival mass; the last is tightest for losses
    for k in range(1,count+1):
        if checks is not None:
            for i in range(4):
                if i!=j:checks.append(v[i]*count+b*(k*R[i][j]-B[i][j]))
    return [(a+b*r[j])/(1+b) for a,r in zip(v,R)]


def finite(y,R,B,V,j,count):
    P,b=y[:2]
    checks=[P,b]
    v=start(R,B,P,b,j,count,checks)
    s=v[1]
    prev=[v[i] for i in players]
    den=[1]*3
    eq=[]
    for k in range(2,len(y),3):
        L=y[k:k+3]
        if k+3==len(y):
            S,Z,X=L
            L=[dot(row,L) for row in V]
        checks.extend(L)
        h,g,d=stage(R,B,L)
        eq.extend([a*p-r for a,p,r in zip(h,den,prev)])
        if k+3==len(y):break
        prev,den=g,d
        a,u,w=L
        other=a*u+a*w+u*w+a*u*w
        num=s+sum(R[1][i]*p for i,p in zip(players,L))-other
        checks.append(num-sum(B[1][i]*p for i,p in zip(players,L))+11*other)
        s=num/((1+a)*(1+u)*(1+w))
    return eq+[X,P-s],checks,(S,Z,s)


def propose(R,B,V,lam,j,count,n):
    R=np.array(R,float);B=np.array(B,float)
    H=(B-R)[np.ix_(players,players)]
    G=B[np.ix_(players,players)]
    inv=np.linalg.inv(V)
    def fun(y):
        P,b=y[:2]
        v=start(R,B,P,b,j,count)
        L=y[2:].reshape(-1,3)
        a,u,w=L.T
        cross=np.array([u*w,a*w,a*u]).T
        h=L@H.T-10*cross
        den=np.prod(1+L,axis=1)
        g=(L@G.T-11*cross)*(1+L)/den[:,None]
        s=v[1]
        num=L@R[1,list(players)]-cross.sum(axis=1)-a*u*w
        for x,d in zip(num[:-1],den[:-1]):s=(s+x)/d
        return np.r_[h[0]-np.array(v)[list(players)],(h[1:]-g[:-1]).flatten(),inv[2]@L[-1],P-s]
    guess=np.r_[2,.02,np.outer(lam**np.arange(n),[.01,.01,.02]).flatten()]
    sol=root(fun,guess,tol=1e-11)
    y=sol.x.copy()
    y[-3:]=inv@y[-3:]
    return [int(w*Q) for w in y]


def check(C,n,debug=False):
    R,B=params(C[n]['R'])
    j,count={1:(2,10),2:(2,6),4:(3,2)}[n]
    require(all(-2<=R[1][i]<=4 and B[1][i]<=10 for i in players),'observer bound')
    V,lam=basis(R,B)
    y=propose(R,B,V,lam,j,count,76)
    R,B,V=[[[point(x) for x in row] for row in mat] for mat in (R,B,V)]
    block(R,B,V,lam,debug)
    M=y[-3]
    require(M>0 and 11*M*32768<10*Q,'scale')
    def ev(rad):return finite(jet(y,rad),R,B,V,j,count)
    F,_,_=ev([0]*len(y))
    A=inverse(F)
    ext=[0]*len(y)
    ext[-2]=(11*M+1279)//1280
    ext[-1]=170*M
    bounds=need(F,A,F,[0]*len(y),ext)
    rad=[2*b+Q//10**16 for b in bounds]
    for it in range(8):
        box,checks,(S,Z,s)=ev(rad)
        require(min(a.v.l for a in checks)>0,'finite positivity')
        require(10*S.v.h<=11*M and 64*Z.v.mag()<S.v.l and Q<s.v.l and s.v.h<3*Q,'boundary')
        bounds=need(F,A,box,rad,ext)
        if debug:print(it,max(a/b for a,b in zip(bounds,rad)),y[0]/Q,M/Q,rad[0]/Q)
        if all(a<b for a,b in zip(bounds,rad)):
            print('PASS',n,'P enclosure in units 1/10000:',(y[0]-rad[0])*10000//Q,
                  -(-(y[0]+rad[0])*10000//Q),flush=True)
            return
        rad=[max(b,a*3//2+1) for a,b in zip(bounds,rad)]
    raise ArithmeticError('finite box')

def run():
    data=load_data()
    require([c['sample'] for c in data]==[13,18,39,64,101,110,111,132],'replay order')
    for n,C in enumerate(data):
        R,B=params(C['R'])
        require(all(q>0 for q in C['w']),'weights')
        require(all(sum(C['w'][i]*(C['R'][m][i]-1) for i in range(4) if m>>i&1)<0
                    for m in range(16) if m.bit_count()>=2),'pure hypothesis 1')
        require(all(R[i][i]==0 for i in range(4)),'centering')
        cycles=list(lifts(R))
        require(len(cycles)==1 and cycles[0][0]==(0,1,3),'cycle')
        margin=cycles[0][-1]
        require((margin>0)==(n in (0,3,5,6)),'lift margin')
        print('candidate',n,'lift margin x 10000 rounded down:',margin*10000//1)
        if n in (1,2,4):
            # The three solo segments go 0 until 1 binds, 1 until 3 binds,
            # 3 until 2 binds. Other coordinates must have the stated signs.
            require(R[1][0]<0<R[3][0] and R[2][0]>0 and R[3][1]<0<R[0][1]
                    and R[2][1]>0 and R[2][3]<0,'drift conditions')
            check(data,n)
    print('7/8 covered. #7 remains open for this construction.')


if __name__=='__main__':
    run()
