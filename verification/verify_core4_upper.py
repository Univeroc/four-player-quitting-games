"""Single-player transitions for CORE4_MIDDLE.md. Run from this directory."""
from verify_core4_middle import Q, I, Jet, const, dot, require, np, root, Fraction

ACTIVE = {'A':'134', 'B':'34', 'C':'14', 'D':'13', 'S':'3', 'T':'4'}


def step(t, m, ch, Y):
    # All variables scaled by m. Inactive coordinates hold continuation slacks.
    x, u, v = [a if k in ACTIVE[ch] else 0 for k, a in zip('134', Y)]
    l, p, r = [0 if k in ACTIVE[ch] else a for k, a in zip('134', Y)]
    a, B, b, g = 3-2*t, (68-45*t)/23, 1-2*t, -(1+t)/2
    D, c, d = 2+2*t, (1+3*t)/4, 3-B
    H = [(1+a)*(u+v)+c*m*u*v+l, (1+b-D*m*x)*v-d*x+p, (1+g-D*m*x)*u-d*x+r]
    num = [a*(u+v)+c*m*u*v+l, B*x+(b-D*m*x)*v+p, B*x+(g-D*m*x)*u+r]
    den = [(1+m*u)*(1+m*v), (1+m*x)*(1+m*v), (1+m*x)*(1+m*u)]
    return H, num, den, (x, u, v)


def link(num, den, H):
    return [w*a-b for a, b, w in zip(den, num, H)]


def tail_system(y, word):
    q, Rnext, R, m, t = y[-5:]
    eq = []
    size = 0
    for i, ch in enumerate(word):
        H, num, den, odds = step(t, m, ch, y[3*i:3*i+3])
        size += sum(odds)
        if i == 0:
            eq.extend([H[0]-1, H[2]-R])
        else:
            eq.extend(link(oldnum, oldden, H))
        oldnum, oldden = num, den
    return eq+link(num, den, [q, 0, q*Rnext]), size


def box_tail(tl, th, word, debug=False):
    require(word[0] == 'S', 'tail entry')
    tc, dt = (tl+th)//2, (th-tl+1)//2
    t = tc/Q
    def residual(y):
        return tail_system([*y, y[-1], 0., t], word)[0]
    n = 3*len(word)+2
    z = root(residual, [0.1]*(n-2)+[0.3, 0.06], tol=1e-11).x
    center = [int(a*Q) for a in z]+[int(z[-1]*Q), 0, tc]
    dr = Q//400
    radius = [Q//10000]*(n-2)+[Q//100, dr, dr, Q//8192, dt]
    def ev(rad):
        args = [Jet(I(a-b, a+b), {i: const(1)})
                for i, (a,b) in enumerate(zip(center,rad))]
        return tail_system(args,word)
    F, _ = ev([0]*len(center))
    J = np.array([[row.g.get(k, const(0)).mid()/Q for k in range(n)] for row in F])
    A = [[I(int(a*Q), int(a*Q)) for a in row] for row in np.linalg.inv(J)]
    for it in range(7):
        box, size = ev(radius)
        need = []
        for i, row in enumerate(A):
            v = dot(row, [a.v for a in F]).mag()
            for k in range(n+3):
                d = int(i==k)-dot(row, [a.g.get(k,const(0)) for a in box])
                v += (d.mag()*radius[k]+Q-1)//Q
            need.append(v)
        if debug:
            print('block', it, max(a/b for a,b in zip(need,radius)),
                  (center[-4]-dr)/Q, need[-1]/dr, min((a-b)/Q for a,b in zip(center[:n-1],radius)))
        if all(a<b for a,b in zip(need,radius)):
            require(all(a>b for a,b in zip(center[:n-1],radius))
                    and 2*(center[-5]+radius[-5])<Q and size.v.h<2*Q,'block domain')
            return I(center[-4]-dr, center[-4]+dr)
        for i in range(n-1):
            radius[i] = max(radius[i], 6*need[i]//5+1)
    raise ArithmeticError('tail inclusion')

def propose(t, word):
    a,B,b,g=3-2*t,(68-45*t)/23,1-2*t,-(1+t)/2
    D,c,h,j,d=2+2*t,(1+3*t)/4,1+b,1+g,3-B
    n=len(word)
    mask=np.array([[k not in s for k in '134'] for s in ['34']+[ACTIVE[i] for i in word]])
    def fun(Y,out=False):
        L=Y.reshape(-1,3)
        x,u,v=(L*~mask).T
        slack=L*mask
        z=L[0,0]
        H=np.array([(1+a)*(u+v)+c*u*v,(h-D*x)*v-d*x,(j-D*x)*u-d*x]).T +slack
        G=(np.array([a*(u+v)+c*u*v,B*x+(b-D*x)*v,B*x+(g-D*x)*u]).T+slack)/np.array([(1+u)*(1+v),(1+x)*(1+v),(1+x)*(1+u)]).T
        G[0,0]=(3*z-u[0]-v[0])/((1+u[0])*(1+v[0]))
        ds=(1+x)*(1+u)*(1+v)
        b2=2*(u+v)-x+5*t/4*x*(u+v)
        ss=[0.]
        for i,k in zip(b2,ds):ss.append((ss[-1]+i)/k)
        P=ss[-1];w=3*P/(1+P)*(1-z)-z
        if out:
            sl=np.array(ss[:-1])+b2-t*(x+u+v+x*(u+v))+D*x*u*v
            return L,H,G,P,z,w,sl,ss
        return np.r_[H[0,1:]-w,(H[1:]-G[:-1]).ravel(),G[-1,1]]
    guess=np.outer((a/(1+a))**np.arange(n+1),[.04,.126,.16])
    guess[:min(n+1,3)]=[[.59,.15,.05],[.1,.2,.2],[.03,.08,.11]][:min(n+1,3)]
    guess[mask[:,0],0]=.5*(a/(1+a))**np.where(mask[:,0])[0]
    sol=root(fun,guess,tol=1e-10)
    L,H,G,P,z,w,sl,ss=fun(sol.x,True)
    return [int(round(a*Q)) for a in np.r_[P,z,L[0,1:],ss[1],np.column_stack((L[1:],ss[2:])).ravel()]]

def finite(y, t, word):
    P,z,u,v,s = y[:5]
    a, b, g, c = 3-2*t, 1-2*t, -(1+t)/2, (1+3*t)/4
    W = 3*P*(1-z)-(1+P)*z
    eq = [(1+P)*(1+g)*u-W, (1+P)*(1+b)*v-W, s*(1+u)*(1+v)-2*(u+v)]
    checks = [P,z,1-z,u,v,3*z-(1+a)*(u+v)-c*u*v,(2-t)*(u+v)]
    num, den = [3*z-u-v,b*v,g*u], [(1+u)*(1+v),1+v,1+u]
    for i,ch in enumerate(word):
        Y = y[5+4*i:8+4*i]
        H, nn, dd, (x,u,v) = step(t, 1, ch, Y)
        eq.extend(link(num,den,H))
        num, den = nn, dd
        L = s+2*(u+v)-x+5*t*x*(u+v)/4
        checks.extend([*Y,L-t*(x+u+v+x*(u+v))+(2+2*t)*x*u*v])
        s = y[8+4*i]
        eq.append(s*(1+x)*(1+u)*(1+v)-L)
    return eq+[num[1],P-s],checks,(num[0]/den[0],num[2]/den[2],s)



def evaluate(y, rad, tc, dt, word):
    jets = [Jet(I(w-rad[i], w+rad[i]), {i: const(1)}) for i, w in enumerate(y)]
    return finite(jets, Jet(I(tc-dt, tc+dt), {len(y): const(1)}), word)


def certify(tl, th, pre, tail, verbose=False):
    tc, dt = (tl+th)//2, (th-tl+1)//2
    bound = box_tail(tl,th,tail,verbose)
    word = pre+tail*(5 if tail=='SAAAC' else 9)
    y = propose(tc/Q,word)
    n = len(y)
    F, _, (S, _, _) = evaluate(y, [0]*n, tc, 0, word)
    M = S.v.mid()
    require(0 < M and M*10000 < Q, 'scale')
    J = np.zeros((n, n+1))
    for i, row in enumerate(F):
        for k, a in row.g.items():
            J[i, k] = a.mid()/Q
    A = np.linalg.inv(J[:, :-1])
    slope = [int(round(a*Q)) for a in -A@J[:, -1]]
    A = [[int(round(a*Q)) for a in row] for row in A]
    # Bounds for |A F(center)|, including the external input.
    values = [row.v.mag() for row in F]
    values[-1] += 20*M
    base = [(sum(abs(a)*v for a, v in zip(row, values))+Q-1)//Q for row in A]
    drift = [(abs(a)*dt+Q-1)//Q for a in slope]
    R = [2*v+drift[i]//12+Q//10**15 for i, v in enumerate(base)]
    for it in range(9):
        rad = [a+b for a, b in zip(R, drift)]
        box, checks, (S, Z, s) = evaluate(y, rad, tc, dt, word)
        if S.v.l <= 0:
            return False
        rat = Z.v/S.v
        if not (all(w.v.l > 0 for w in checks)
                and 100*S.v.h <= 110*M
                and bound.l <= rat.l and rat.h <= bound.h
                and Q <= s.v.l and 10*s.v.h <= 11*Q):
            if verbose:
                print('domain', it, min(w.v.l/Q for w in checks), S.v.l/M, S.v.h/M,
                      (rat.l-bound.l)/Q,(bound.h-rat.h)/Q, s.v.l/Q, s.v.h/Q)
            return False
        # Jmid * [I slope; 0 1] with a common denominator Q^2 in last column.
        cols = [[] for _ in range(n)]
        jd, err = [], []
        for i, row in enumerate(box):
            w = b = 0
            for k, a in row.g.items():
                if k == n:
                    w += Q*a.mid()
                    b += a.rad()*dt
                else:
                    cols[k].append((i, a.mid()))
                    w += slope[k]*a.mid()
                    b += a.rad()*rad[k]
            jd.append(w)
            err.append(b)
        need = []
        for i, row in enumerate(A):
            mid = sum(abs((Q*Q if i == k else 0)-sum(row[j]*a for j, a in col))*R[k]
                      for k, col in enumerate(cols))
            # Units 1/Q^3. Round up the parameter contribution.
            mid += (abs(sum(a*w for a, w in zip(row, jd)))*dt+Q-1)//Q
            mid += sum(abs(a)*b for a, b in zip(row, err))
            need.append(base[i]+(mid+Q*Q-1)//(Q*Q))
        ratio = max(Fraction(a, b) for a, b in zip(need, R))
        if verbose:
            print(it, float(ratio), max(need)/Q)
        if ratio < 1:
            return True
        if ratio > 100:
            return False
        R = [max(b, 5*a//4+1) for a, b in zip(need, R)]
    return False

def run():
    count = 0
    for lo, hi, prefix, tail, parts in [
            (570,585,'ABAA','SAAAC',1),
            (585,630,'ABAA','SAA',1),
            (630,634,'ABAA','SAA',4),
            (634,637,'AAAAAAAAC','SAA',4),
            (637,647,'ADAAC','SAA',4),
            (647,691,'ADC','SAA',4)]:
        for k in range(lo*parts,hi*parts):
            tl = (k*Q)//(1000*parts)
            th = -(-(k+1)*Q//(1000*parts))
            require(certify(tl,th,prefix,tail),('failed',k,parts))
            count += 1
        print('PASS', lo, hi, prefix, tail, count,flush=True)


if __name__ == '__main__':
    run()
