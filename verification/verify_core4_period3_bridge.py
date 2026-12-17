"""Period-three bridge on Core4. Emit and reload native QF_NRA obligations."""
from pathlib import Path
import z3 as z
import sympy as sp

def verify(label, constraints):
    path=Path(__file__).with_name('core4_period3_smt')
    path.mkdir(exist_ok=True)
    out=path/(label+'.smt2')
    gen=z.SolverFor('QF_NRA')
    gen.add(*constraints)
    out.write_text(gen.to_smt2(),encoding='ascii')
    s=z.SolverFor('QF_NRA')
    s.set(timeout=30000)
    s.from_file(str(out))
    res=s.check()
    print(label,res,flush=True)
    if res!=z.unsat:
        raise ArithmeticError(label)


def main():
    x,y,N,V,r,a=z.Reals('x y N V r a')
    Y=1-y
    D=2*Y*V-N
    U=8*x*Y*V-(1-x)*D
    T=17*N*(8*x*Y-D)+(2*(1-x)*Y-N)*D
    K=17*(8*x*Y*V-D)-14*(V-1)*D
    Vhi=Y+(3-2*y)*x
    Vlo=Y*(1+3*x)
    base=[x>0,x<1,y>0,5*y<3,N>=2-3*x,N<=2-3*x+x*y,N>0,N<2*(1-x)*Y,
          V>1,V>=Vlo,V<=Vhi]
    verify('top_edge',[5*y==3,x>0,x<1,N>=2-3*x,N<=2-3*x+x*y,N>=0,N<=2*(1-x)*Y,
                       V>=Vlo,V<=Vhi,2*(1-x)*V-N<=4*(V-1)*N])
    verify('player4_at_2',base+[17*U>59*x*D,K<=0])
    L=68*r*x*Y+(18*r-Y)*(1-x)*r
    H=(18*r-Y)*Y
    hmax=1+3*y
    verify('player4_at_3',[x>0,x<1,y>0,5*y<3,2*(1-x)*r>=2-3*x,2*(1-x)*r<=2-3*x+x*y,
          r>0,r<Y,Vlo>1,18*r>Y,L<=Vhi*H,(4*r-hmax)*L<=(4-hmax)*r*H,
          (4*r-hmax)*Vlo<=(4-hmax)*r])
    # u=v=0: sharper range, direct IVT along the right-hand root.
    h=1+(a-1)*y
    canonical=[x>0,y>0,(3*a+13)*y<7,x*(1+2*y)>2*y,3*x<2,
               a>1,68*a<=395,N==2-3*x,V==Vlo,h*(2*(1-x)*V-N)==4*(V-1)*N]
    verify('larger_a_zero_bystanders',canonical+[T<=0])
    verify('no_interior_branch_at_a6',[a==6,x>0,x<1,y>0,y<1,N==2-3*x,V==Vlo,
            N>0,N<2*(1-x)*Y,V>1,h*(2*(1-x)*V-N)==4*(V-1)*N,
            U==(z.Q(59,17)+z.Q(1,1000))*x*D,T>=0])

    x,y,u,v,a,d=sp.symbols('x y u v a d')
    Y=1-y
    h=1+(a-1)*y
    V=(1+3*x)*Y+x*y*v
    N=2-3*x+x*y*u
    D=2*Y*V-N
    E=h*(2*(1-x)*V-N)-4*(V-1)*N
    J=8*x*Y*V-(1-x+d*x)*D
    l=2*y/(1+(2-u)*y)
    g=2/(3-u*y)
    A=N/(2*(1-x)*Y)
    B=1/V
    Z=1+(d-1)*x
    def zero(w):
        if sp.cancel(w)!=0:raise ArithmeticError(w)
    zero(E.subs(y,0)-x*(30*x-17))
    zero(J.subs(y,0)-x*((33-9*d)*x-1))
    zero(E.subs(x,l).diff(y).subs(y,0)+28)
    zero((N-2*(1-x)*Y).subs(x,l))
    zero(N.subs(x,g))
    zero(3*(1-x)*y+u*x*y+(1-x)*Y*(3-2*A)-1)
    zero(h-Y*A*(4*(1-B)+B*h)-E/(2*(1-x)*V))
    zero(4*x+(1-x)*A*B*Z-Z-J/(2*Y*V))
    zero(E.subs({u:0,v:0}).subs(x,2*y/(1+2*y))-4*y*Y*((3*a+13)*y-7)/(1+2*y)**2)
    print('PASS symbolic branch identities')


if __name__=='__main__':
    main()
