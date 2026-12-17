"""Symbolic comparison against the original payoff table, independent of root finding."""
from math import prod
import sympy as sp
from verify_core4_bridge import t, R, penalty
from verify_core4_upper import ACTIVE, step
from verify_core4_middle import coeff


def equal(a, b):
    if sp.cancel(a-b) != 0:
        raise AssertionError(sp.cancel(a-b))


def run():
    Y = sp.symbols('Y:3')
    m, s = sp.symbols('m s')
    for ch, active in ACTIVE.items():
        H, num, den, (x, u, v) = step(t, m, ch, Y)
        odds = [m*x, 0, m*u, m*v]
        vals = [m*H[0], s, m*H[1], m*H[2]]
        L = s + m*(2*(u+v)-x) + 5*t*m**2*x*(u+v)/4
        for i in range(4):
            cont = vals[i]
            quit_pay = 0
            mass = 0
            for mask in range(16):
                if (1 << i) & mask:
                    continue
                w = prod(a for j,a in enumerate(odds) if mask & (1 << j))
                mass += w
                if mask:
                    cont += w*sp.sympify(R[mask][i]).subs(penalty,0)
                quit_pay += w*sp.sympify(R[mask | (1 << i)][i]).subs(penalty,0)
            if i == 1:
                equal(cont,L)
                equal(mass,(1+m*x)*(1+m*u)*(1+m*v))
                equal(quit_pay,t*m*(x+u+v+m*x*(u+v))-(2+2*t)*m**3*x*u*v)
            else:
                k = [0,2,3].index(i)
                equal(cont,m*num[k])
                equal(mass,den[k])
                equal(cont-quit_pay,0 if str(i+1) in active else m*Y[k])
    a, B, b, g, h, j, d, la, mu, r, e, f = coeff(t)
    H = sp.Matrix([[0, 1+a, 1+a], [-d, 0, h], [-d, j, 0]])
    G = sp.Matrix([[0, a, a], [B, 0, b], [B, g, 0]])
    T = sp.Matrix([[e,f,1],[r,1,0],[1-r,-1,0]])
    for entry in G*T-H*T*sp.diag(la,mu,-B/d):
        equal(entry,0)
    print('PASS: 6 support formulas, 4 players each, and 9 linearization identities')


if __name__ == '__main__':
    run()
