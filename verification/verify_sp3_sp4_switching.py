"""Run with venv python -B. Floating point only proposes a box and preconditioner."""
from verify_hf5_returns import load_data, params, point, jet, inverse, need, Q, I, Jet, require, np, root
from fractions import Fraction as F
import z3 as z
import sympy as sp

R,B=params(load_data()[7]['R'])
M=[[b-r for b,r in zip(bb,rr)] for bb,rr in zip(B,R)]
S=(0,2,3)
N=360

def evaluate(t, collect=False, check=False):
    exact=isinstance(t[0],Jet)
    r,b,m=([list(map(point,row)) for row in a] for a in (R,B,M)) if exact else (R,B,M)
    def pos(a):
        if check: require(a.v.l>0,'nonpositive odds or slack')
    # Two seam variables, then 23 triples in backward insertion order.
    p,q=t[:2]
    zero=p*0
    h=[zero,zero,p,q]
    def solo(j,y):
        pos(y)
        return [(a+y*row[j])/(1+y) for a,row in zip(h,r)]
    h=solo(1,q/(-r[3][1]))
    pos(h[0]);pos(h[2])
    h[3]=zero
    h=solo(3,h[2]/(-r[2][3]))
    pos(h[0]);pos(h[1])
    h[2]=zero
    # Choose the overshoot so that both observers tie in the next solo round.
    t3=h[0]/(m[0][3]*((-r[2][3])/(-m[2][3]))-r[0][3])
    for k in range(10):
        for i in (0,1,2):
            pos(10*h[i]+t3*(k*r[i][3]-m[i][3]))
    h=solo(3,t3)
    pos(h[0]);pos(h[1])
    h=solo(3,h[0]/m[0][3])
    pos(h[1])
    eq=[]; seed=[p,q]
    for l in range(23):
        def residual(Y):
            return [sum(Y[k]*m[i][j] for k,j in enumerate(S))-10*Y[a-1]*Y[a-2]-h[i] for a,i in enumerate(S)]
        if collect:
            Y=root(residual,[0.,0.,0.],tol=1e-12).x
            seed.extend(Y)
        else:
            Y=t[2+3*l:5+3*l]
        eq.extend(residual(Y))
        x,v,w=Y
        for y in Y: pos(y)
        L=x*v+x*w+v*w+x*v*w
        pos(h[1]-sum(y*m[1][j] for y,j in zip(Y,S))+10*L)
        h[1]=(h[1]+sum(y*r[1][j] for y,j in zip(Y,S))-L)/((1+x)*(1+v)*(1+w))
        for a,i in enumerate(S):
            h[i]=(sum(y*b[i][j] for y,j in zip(Y,S))-11*Y[a-1]*Y[a-2])/((1+Y[a-1])*(1+Y[a-2]))
    for j,count in [(2,11),(1,N)]:
        for _ in range(count):
            x=h[j]/m[j][0]; y=(-h[0])/(-m[0][j])
            pos(x);pos(y)
            for k in (3-j,3):
                pos(h[k]-x*m[k][0]-y*m[k][j]+10*x*y)
                h[k]=(h[k]+x*r[k][0]+y*r[k][j]-x*y)/((1+x)*(1+y))
            h[0]=y*b[0][j]/(1+y)
            h[j]=x*b[j][0]/(1+x)
    if check:
        require((x+y).v.h*10**13<Q and all(a.v.within(1,3) for a in h[2:]),'tail')
    seam=[h[2]-p,h[3]-q]
    return (seam,seed) if collect else eq+seam

def hf():
    for i,j in ((0,1),(1,0)):
        require(0<B[i][j]/M[i][j]<F(92,100),'ratio')
    require(all(abs(a)<10 for row in B for a in row if a>0),'bonus')
    require(all(abs(a)<4 for row in R for a in row),'range')
    require(load_data()[7]['sample']==132 and all(R[i][i]==0 for i in range(4)),'data')
    require(R[0][1]>0 and R[2][1]>1 and M[0][1]<0 and 0<M[2][1]<2
            and M[3][1]>7 and R[1][3]>0 and R[0][3]<0,'exact solo subdivision')
    require(M[1][0]>0 and M[0][2]<0<M[2][0],'pair signs')
    require(M[0][3]>0>M[2][3] and M[1][3]<0 and R[2][3]<0 and R[3][1]<0,'solo')
    z0=root(lambda t:evaluate(t,True)[0],[1.495,2.418],tol=1e-12).x
    center=[int(a*Q) for a in evaluate(z0,True)[1]]
    rad=[Q//10**8]*len(center)
    f=evaluate(jet(center,[0]*len(rad)))
    box=evaluate(jet(center,rad),check=True)
    bounds=need(f,inverse(f),box,rad,[0]*69+[Q//10**10+1]*2)
    require(max(bounds)*50<rad[0],'ratio below 1/50')

    for a,v in zip(center,(1494656,2418485)):
        require(abs(a*10**6-v*Q)+rad[0]*10**6<Q,'target')
    print('HF5 #7 PASS')

def core():
    from pathlib import Path
    x,y,u,v,a,e=sp.symbols('x y u v a e')
    Y=1-y
    V=(1+3*x)*Y+x*y*v
    n=2-3*x+x*y*u
    h=1+(a-1)*y
    Z=1+(3-e)*x
    A=n/(2*(1-x)*Y)
    E=h*(2*(1-x)*V-n)-4*(V-1)*n
    J=8*x*Y*V-Z*(2*Y*V-n)
    L=1-(1+17*e/18)*x
    D=2*L+x
    W=((1+3*x)*D-(1+2*x)*x*(1-17*e/9))*(Z-4*x)-Z*L*D
    for f in [
        h-Y*A*(4+(h-4)/V)-E/(2*(1-x)*V),
        3*(1-x)*y+u*x*y+(1-x)*Y*(3-2*A)-1,
        (1-x)*A*Z/V-(Z-4*x)-J/(2*Y*V),
        2*Y*((1-x)*A-L)+x*(1-17*e/9)-y*(2*L+u*x),
        E.subs(y,0)-x*(30*x-17),J.subs(y,0)-x*((9*e-3)*x-1),
        J.diff(x).subs({x:0,y:0})+1,J.diff(y).subs({x:0,y:0})-4,
        E.subs(x,2*y/(1+(2-u)*y)).diff(y).subs(y,0)+28,
        E.diff(x).subs({x:0,y:0})+17]:
        require(sp.cancel(f)==0,'identity')
    print('Core4 identities PASS',sp.factor(W))
    for name in ('top_edge','player4_at_2','no_interior_branch_at_a6'):
        s=z.SolverFor('QF_NRA')
        s.from_file(str(Path(__file__).with_name('core4_period3_smt')/(name+'.smt2')))
        require(s.check()==z.unsat,name)
        print(name,'unsat')
    x,e=z.Reals('x e')
    L=1-(1+17*e/18)*x
    D=2*L+x
    Z=1+(3-e)*x
    s=z.SolverFor('QF_NRA')
    s.add(x>0,x<1,e>0,34*e<=9,L>0,Z>4*x,
          ((1+3*x)*D-(1+2*x)*x*(1-17*e/9))*(Z-4*x)>=Z*L*D)
    replay=z.SolverFor('QF_NRA')
    replay.from_string(s.to_smt2())
    require(replay.check()==z.unsat,'unbounded')
    print('unbounded a obstruction to slack bound unsat')

if __name__=='__main__':
    hf()
    core()

