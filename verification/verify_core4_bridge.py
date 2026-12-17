"""Exact finite checks for the two-parameter family and prefix lemma in CORE4_BRIDGE.md."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod, lcm
from pathlib import Path
import numpy as np
import sympy as sp
import z3
from verify_core4_loss import table, action_value


A = table("join")
B = [(-1,)*4, (0,-1,3,3), (3,0,-1,-1), (1,1,0,0),
     (-1,2,0,-1), (1,F(5,4),1,0), (1,1,0,0), (2,1,1,-F(3,2)),
     (-1,2,-1,0), (1,F(5,4),0,1), (1,1,0,0), (2,1,-F(3,2),1),
     (0,0,-1,-1), (1,0,-4,-4), (0,0,-4,-4), (-4,)*4]
t = sp.Symbol("t")
penalty = sp.Symbol("k")
X = sp.symbols("x z y w")
R = [[a+t*(b-a) for a,b in zip(u,v)] for u,v in zip(A,B)]
R[13][1] = -penalty


def residuals(q):
    return [sp.expand(action_value(R, [0]*4, q, i, 0) -
                      (1-prod(1-p for j,p in enumerate(q) if i != j)) *
                      action_value(R, [0]*4, q, i, 1)) for i in range(4)]


def coefficients(rows, variables, lo, hi):
    shape = (2,)+(3,)*len(variables)
    out = np.zeros((len(rows),)+shape, dtype=object)
    for i, row in enumerate(rows):
        poly = sp.Poly(row.subs(t, lo+(hi-lo)*t), t, *variables)
        for powers, c in poly.terms():
            term = F(c)
            for n, k in zip(shape, powers):
                assert k < n
                term = np.multiply.outer(term, np.array(
                    [F(comb(j,k),comb(n-1,k)) for j in range(n)],dtype=object))
            out[i] += term
    scale = lcm(*(v.denominator for v in out.flat))
    return np.array([int(v*scale) for v in out.flat],dtype=object).reshape(out.shape)


def split(a, axis):
    b = np.moveaxis(a, axis+1, 0)
    if len(b)==2:
        mid=b[0]+b[1]
        left,right=[2*b[0],mid],[mid,2*b[1]]
    else:
        mid=b[0]+2*b[1]+b[2]
        left=[4*b[0],2*(b[0]+b[1]),mid]
        right=[mid,2*(b[1]+b[2]),4*b[2]]
    return tuple(np.moveaxis(np.stack(c),0,axis+1) for c in (left,right))


def positive(a, flags):
    # The relative interior is open only at original domain faces.
    if a.min()<0:
        return False
    # Reducing a closed dimension by min is conservative if another
    # dimension is still open. Sums commute with scaling by positive factors.
    for flag in flags[::-1]:
        if flag == 0:
            a=a.sum(axis=-1)
        elif flag == 1:
            a=a[...,0]
        elif flag == 2:
            a=a[...,-1]
        else:
            a=a.min(axis=-1)
    return np.min(a)>0


L, H, U = F(1,5), F(69,100), F(691,1000)
local = [(F(99,100),F(1)), (F(941,1000),F(96,100)), (F(898,1000),F(917,1000))]


def run(pattern, lo=L, hi=U, near=False, depth=80):
    q = [x if k==2 else k for x,k in zip(X,pattern)]
    variables = [x for x,k in zip(X,pattern) if k==2]
    f = residuals(q)
    # Each listed expression must be <= 0.
    rows = [v for v,k in zip(f,pattern) if k!=0]+[-v for v,k in zip(f,pattern) if k!=1]
    rows.append(sum(2*v if i<2 else v for i,v in enumerate(f) if pattern[i]!=0))
    a=np.stack([coefficients([v.subs(penalty,c) for v in rows],variables,lo,hi)
                for c in (0,1)],axis=-1)
    d=1+len(variables)
    stack=[(a,(0,)*d,0,[0]*d)]
    count=0
    while stack:
        a, flags, k, loc = stack.pop()
        count+=1
        if any(positive(v[...,0],flags) and positive(v[...,1],flags) for v in a):
            continue
        if near and all(loc[j] >= a0*2**((k+d-1-j)//(d-1)) and
                        loc[j]+1 <= b0*2**((k+d-1-j)//(d-1))
                        for j,(a0,b0) in enumerate(local,1)):
            continue
        if k==depth or count>20000:
            raise AssertionError(("undecided",pattern,count,k,loc))
        axis=1+k%(d-1) if near else k%d
        for side,child in enumerate(split(a,axis)):
            nf=list(flags)
            nf[axis]|=2-side
            nl=loc.copy()
            nl[axis]=nl[axis]*2+side
            stack.append((child,tuple(nf),k+1,nl))
    return count


def analytic():
    x,z,y,w=X
    left=residuals([0,z,1,1])
    assert left == [sp.expand(p) for p in [
        ((11*t+9)*z-3*t-1)/4,0,2*(t+2*z-1),((3*t+5)*z+t-1)/2]]
    assert sp.expand((1+3*t)*(5+3*t)-(1-t)*(9+11*t)-4*(t+1)*(5*t-1))==0
    P=18432*t**5-514011*t**4-482475*t**3+468604*t**2+265664*t-133920
    assert P.subs(t,H)>0>P.subs(t,U)
    assert P.subs(t,F(6908418,10**7))>0>P.subs(t,F(6908419,10**7))
    # certify strict decrease on [2/3,1] by a change of variable
    base=F(2,3)
    assert all(c<0 for c in sp.Poly(sp.cancel(
        (1+x)**4*sp.diff(P,t).subs(t,(base+x)/(1+x))),x).all_coeffs())
    z0=(45*t+1)/(114*t-45)
    y0=(4*t+4)/(5*t+4)
    right=residuals([1,z0,y0,0])
    raw=residuals([1,z,y,0])
    assert sp.expand(raw[1]-((5*t+4)*y-4*(t+1))/4)==0
    assert sp.expand(raw[2]-((45*t+1)-(114*t-45)*z)/23)==0
    assert sp.cancel(right[0]-P/(9*(5*t+4)**2*(38*t-15)**2))==0
    assert sp.cancel(right[1])==0 and sp.cancel(right[2])==0
    assert sp.cancel(right[3]-2*(t+1)*(107*t**2+91*t-60)/((5*t+4)*(38*t-15)))==0
    f=residuals([x,z,y,0])[:3]
    assert f==[residuals([x,z,0,y])[j] for j in (0,1,3)]
    for f0,slot in [(z0,1),(y0,2)]:
        assert sp.cancel(sp.diff(f0,t)).as_numer_denom()[0]<0
        assert local[slot][0]<f0.subs(t,U)<f0.subs(t,H)<local[slot][1]
    # Enclose derivatives by a direct power expansion on the unit cube.
    sub={v:a+(b-a)*v for v,(a,b) in zip((x,z,y),local)}
    sub[t]=H+(U-H)*t
    bounds=[]
    for i,j in [(0,z),(0,y),(1,x),(1,y),(2,x),(2,z)]:
        poly=sp.Poly(sp.diff(f[i],j).subs(sub),t,x,z,y)
        c0=poly.coeff_monomial(1)
        rest=[c for m,c in poly.terms() if sum(m)>0]
        bounds.append((c0+sum(min(c,0) for c in rest),c0+sum(max(c,0) for c in rest)))
    for a,b,c,d,e,h in product(*bounds):
        assert -d*h>0 and a*d*e+b*c*h < 0
    print("Tier 2: both endpoint formulas, quintic monotonicity, 64 determinant corners.")


def two_rounds():
    p=(1+3*t)/(9+11*t)
    D=(2-t)*(1+3*t)/(4*(1+t))
    q=(0,1,p,p)
    # Best after the first round, including joining the three opponents.
    assert sp.expand(R[13][1]+penalty)==0 and R[15][1]==-2-2*t
    delta=[sp.cancel(action_value(R,R[13],q,i,0)-action_value(R,R[13],q,i,1))
           for i in range(4)]
    assert delta[2:]==[0,0]
    assert sp.cancel(delta[0]-2*(t+1)*(-63*t*t+94*t+81)/(11*t+9)**2)==0
    assert sp.cancel(delta[1]-(D-penalty)*(1-p)**2)==0
    assert sp.cancel(action_value(R,[0,t,0,0],q,1,0)-action_value(R,R[13],q,1,1)
                     -(D+t)*(1-p)**2)==0
    assert sp.cancel(sp.diff(D,t)+3*(t*t+2*t-1)/(4*(1+t)**2))==0
    assert sp.simplify(D.subs(t,sp.sqrt(2)-1)-(11-6*sp.sqrt(2))/4)==0
    y=(4*t+4)/(5*t+4)
    z=(45*t+1)/(114*t-45)
    q=(1,z,y,0)
    gain=action_value(R,R[14],q,0,1)-action_value(R,R[14],q,0,0)
    P=6*t**3-511*t**2-189*t+372
    assert sp.cancel(gain+2*P/(3*(5*t+4)*(38*t-15)))==0
    assert P.subs(t,F(6903092,10**7))>0>P.subs(t,F(6903093,10**7))
    x,z,u,v=X
    Q=action_value(R,[0]*4,X,1,1)
    C=action_value(R,[0,-D,0,0],X,1,0)
    assert sp.expand(Q-(1-x)*t*(u+v-2*u*v)-x*(t-(2+3*t)*u*v))==0
    assert sp.cancel(C-(1-x)*(2*(u+v-2*u*v)-D*(1-u)*(1-v))
                     -x*(-(1-u)*(1-v)+5*t*(u+v-2*u*v)/4-penalty*u*v))==0
    print("Tier 2: off-path best responses, failed candidate, threshold and punishment formulas.")


def player_one_boundary():
    x,z,u,v = X
    alpha=(3-2*t)*(1-z)+(4*t-2)*z
    beta=1-(1+t)*z
    gamma=2*(1+t)*z-(1+3*t)*(1-z)/4
    T=alpha+beta+gamma
    n=(1-u)*(1-v)
    ell=u*(1-v)+v*(1-u)
    assert sp.expand(action_value(R,[0]*4,X,0,1)-z*n-alpha*ell+gamma*u*v)==0
    assert sp.expand(action_value(R,[0]*4,X,0,0)-3*z*n+beta*ell)==0
    assert sp.expand(4*T-((31*t-15)*z+15-11*t))==0
    punishment=-beta*gamma/T
    for move in [0,1]:
        assert sp.cancel(action_value(R,[0]*4,[0,z,1,1-gamma/T],0,move)-punishment)==0
    Z=(45*t+1)/(114*t-45)
    Y=(4*t+4)/(5*t+4)
    q=[1,Z,Y,0]
    gain=action_value(R,[0]*4,q,0,1)-action_value(R,[punishment,0,0,0],q,0,0)
    N=sp.cancel(gain*12*(5*t+4)*(38*t-15)*T)
    A2,B2,C2=sp.Poly(N,z).all_coeffs()
    disc=sp.expand(B2**2-4*A2*C2)
    lo,hi=F(6902347,10**7),F(6902348,10**7)
    assert disc.subs(t,lo)<0<disc.subs(t,hi)
    assert sp.Poly(disc,t).count_roots(lo,hi)==1
    def positive(F0,a,b):
        degree=sp.degree(F0,t)
        assert all(c>0 for c in sp.Poly(sp.cancel(
            F0.subs(t,(a+b*x)/(1+x))*(1+x)**degree),x).all_coeffs())
    positive(-A2,lo,hi)
    positive(B2+2*F(37,100)*A2,lo,hi)
    positive(-B2-2*F(38,100)*A2,lo,hi)
    deriv=sp.cancel(sp.diff(N,t).subs({t:(F(2,3)+x)/(1+x),z:v/(1+v)})*(1+x)**3*(1+v)**2)
    assert all(c>0 for c in sp.Poly(deriv,x,v).coeffs())
    assert len(sp.Poly(deriv,x,v).coeffs())==12
    assert sp.expand(N.subs(t,F(2,3))).subs(z,0)<0
    print("Tier 2: punishment value, isolated double root, derivative sign for player 1.")


def safety_checks():
    root=Path(__file__).resolve().parent/"core4_bridge_smt"
    root.mkdir(exist_ok=True)
    def check(name,*conditions):
        path=root/(name+".smt2")
        s=z3.SolverFor("QF_NRA")
        s.add(*conditions)
        path.write_text(s.to_smt2(),encoding="ascii")
        replay=z3.SolverFor("QF_NRA")
        replay.set(timeout=10000)
        replay.from_file(str(path))
        assert replay.check()==z3.unsat, name
        print("Tier 3: UNSAT",name)
    a,d,u,v,k=z3.Reals("a d u v k")
    check("trigger_margin",a>=0,a<=1,4*d*(1+a)==(2-a)*(1+3*a),
          z3.Or(2*d<1,3*d>2,5*(a+d)<=2+3*a,81+94*a-63*a*a<=0))
    check("pair_survival",u>=0,u<=1,v>=0,v<=1,5*u*v>=1,
          5*(1-u)*(1-v)>2*(1-u*v))
    check("continuation",u>=0,u<=1,v>=0,v<=1,5*u*v>=1,d*2>=1,
          k>=0,k<d,5*(1-u)*(1-v)<=2*(1-u*v),
          (1-u)*(1-v)+k*u*v>=d)
    check("threshold_order",a>=0,a<=1,5*a<=1,
          (1+3*a)*(5+3*a)>(1-a)*(9+11*a))
    # Limits of vanishing stationary probabilities. M p >= 0, p.(M p) = 0.
    x,z,y,w=z3.Reals("x z y w")
    prob=(x,z,y,w)
    value=(3*z-y-w,-x+2*y+2*w,3*x-z-w,3*x-z-y)
    check("zero_limit",sum(prob)==1,*[a>=0 for a in prob+value],
          *[a*b==0 for a,b in zip(prob,value)])
    n=(1-u)*(1-v)
    ell=u*(1-v)+v*(1-u)
    check("two_mixing_leaves",3*a>=2,a<=1,0<=u,3*u<=1,0<=v,3*v<=1,
          z3.Or((1+a)*n-a*ell/4-2*(1+a)*u*v<=0,-2*n+(3*a-2)*ell>=0))
    check("punishment_range",3*a>=2,a<=1,100*z>=37,100*z<=38,
          z3.Or(1-(1+a)*z<=0,8*(1+a)*z-(1+3*a)*(1-z)<=0))
    Q,C,h,b,m=z3.Reals("Q C h b m")
    best=z3.If(Q>C+(1-h)*b,Q,C+(1-h)*b)
    check("prefix_lower",h>=0,h<=1,b>=m,z3.Or(Q>=m,C>=h*m),best<m)
    check("prefix_exact",h>0,h<=1,b>best,z3.Or(Q>best,C>h*best))
    p,eta,span=z3.Reals("p eta span")
    check("prefix_near_face",p>=0,p<=1,eta>0,span>=eta,4*span*(1-p)<=eta,
          2*(eta-2*span*(1-p))<eta)


def stationary():
    # Pattern 2 denotes strict mixing. 0 = continue, 1 = quit.
    special={(0,2,1,1),(1,2,0,2),(1,2,2,0),(2,2,2,0),(2,2,0,2)}
    cases=[p for p in product(range(3),repeat=4) if any(p) and p not in special]
    results=[run(p) for p in cases]
    for p in [(2,2,2,0),(2,2,0,2)]:
        results += [run(p,L,H),run(p,F(6899,10000),U,near=True)]
    print("Tier 2:",len(cases),"ordinary patterns, 2 localized patterns,",sum(results),"boxes.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    analytic()
    stationary()
    two_rounds()
    player_one_boundary()
    safety_checks()
