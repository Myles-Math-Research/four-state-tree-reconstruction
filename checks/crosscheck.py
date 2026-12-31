"""Independent likelihood, moment and sampling tests. Standard library, no network."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, fsum, log, log1p, sqrt
from reproduce import contrast, four_state

STATES = list(product((1, -1), repeat=2))
CH = [(u, v, u*v) for u, v in STATES]
S = range(4)


def edge(t, s, x):
    # Denominator 12. State index s is the parent, x is the child.
    return 3-t+4*t*(s == x)


def pair_branch(t, a, b):
    return [tuple(sum(edge(t,s,k)*edge(a,k,i)*edge(b,k,j) for k in S)
                  for s in S) for i,j in product(S,repeat=2)]


def likelihood_grid():
    """Sum over both hidden states, then pool the 256 complete outcomes by response."""
    triples = list(product(S,repeat=3))
    blocks = {k: pair_branch(*k) for k in triples}
    designs = [tuple(1 if i in subset else 2 for i in S) for subset in combinations(S,2)]
    designs += [(3,)*4, (1,)*4, (2,)*4]
    pools = [[sum((1<<i) for i,s in enumerate(word) if CH[s][d[i]-1] == -1)
              for word in product(S,repeat=4)] for d in designs]
    zero = ties = 0
    for (i,k,l),(j,m,n) in product(triples,repeat=2):
        levels = [(i,j),(k,l,m,n)]
        data = []
        norm = four = 0
        for a,b in product(blocks[i,k,l],blocks[j,m,n]):
            w,x,y,z = (a[s]*b[s] for s in S)
            norm += w+x+y+z
            four += max(w,x,y,z)
            data.append(w-x-y+z)
            zero += (w+x+y+z == 0)
            ties += (w+x+y+z > 0 and w+z == x+y)
        assert norm == 4*12**6
        f,g = four_state(levels)
        # Correlation is mean absolute posterior. g counts four-way excess.
        assert sum(map(abs,data)) * 256*3**6 == f*norm
        assert (four-12**6) * 256*3**6 == g*12**6
        for d,idx in zip(designs,pools):
            msg = [0]*16
            for v,r in zip(data,idx):
                msg[r] += v
            assert sum(map(abs,msg))*16*3**6 == norm*contrast(d,levels,3)
            if len(set(d)) == 1 and d[0] != 3:
                assert not any(msg)
    assert zero > 0 and ties > 0
    print("4096 exact likelihood tests x 9 one-bit designs + full data, zero rows, nonzero ties",zero,ties)


def coords(w):
    return tuple(sum(p*c[i] for p,c in zip(w,CH)) for i in range(3))


def posteriors():
    """All fixed-denominator probability vectors, including disjoint supports."""
    laws = [tuple(Q(i,4) for i in a) for a in product(range(5),repeat=4) if sum(a)==4]
    zeros = 0
    for p,q in product(laws,repeat=2):
        x,y = coords(p),coords(q)
        A,B = (sum(t*t for t in u) for u in (x,y))
        h,g = (u[0]*u[1]*u[2] for u in (x,y))
        score = [Q(0)]*3
        for shifts in S:
            q0 = [q[j ^ shifts] for j in S]
            v = coords(q0)
            raw = [4*a*b for a,b in zip(p,q0)]
            den = sum(raw)
            zeros += den==0
            s = sum(a*b for a,b in zip(x,v))
            assert den == 1+s
            z = coords([t/den if den else Q(0) for t in raw])
            for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
                num = x[i]+v[i]+x[j]*v[k]+x[k]*v[j]
                assert den*z[i] == num
                assert (z[i]-x[i]-v[i])**2 <= 4*A*B
                first = num**2*(1-s)
                tail = den*z[i]**2 - first
                assert tail == den*z[i]**2*s*s
                assert 0 <= tail <= 64*A*B*(A+B)
                score[i] += first/4
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
            a,b,c = x[i]**2,x[j]**2,x[k]**2
            d,e,f = y[i]**2,y[j]**2,y[k]**2
            assert score[i] == a+d+b*f+c*e-2*a*d-2*(h*(e+f)+(b+c)*g+h*g)
    assert zeros>0
    print("exact posterior pairs x 4 sign orbits, zero likelihoods",len(laws)**2, zeros)


def labels():
    """Enumerate the two-stage construction, even when the first answers all coincide."""
    for n in range(1,10):
        h = (n+1)//2
        counts = Counter()
        for mask in combinations(range(n),h):
            rest = [i for i in range(n) if i not in mask]
            for choices in product((0,1), repeat=h):
                complete = [x for x in product((0,1), repeat=len(rest))
                            if abs(2*(sum(x)+sum(choices))-n)<=1]
                assert complete
                for x in complete:
                    word = tuple(sorted(i for i,s in list(zip(mask,choices))+list(zip(rest,x)) if s))
                    counts[word] += Q(1,len(complete)*comb(n,h)*2**h)
        assert len(counts) == comb(n,h)*(1+n%2)
        assert sum(counts.values()) == 1 and len(set(counts.values())) == 1
        if n==6:
            assert sum(v for k,v in counts.items() if len(set(k)&{0,1,2}) in (0,3)) == Q(1,10)
    print("uniform completion for N=1..9, failure probability for three useful leaves out of six = 1/10")


def original_likelihood():
    """Direct scalar likelihood recursion. Likelihoods are conditional on a parent state."""
    def channel(u,t):
        m=(1-t)*fsum(u)/4
        return tuple(t*x+m for x in u)

    def pair(a,b):
        return [tuple(x*y for x,y in zip(l,r)) for l,r in product(a,b)]

    def answers(which):
        return [tuple(float(c[which]==a) for c in CH) for a in (1,-1)]

    target = [(0.933012702,0.784056623),(0.893098857,0.761369649),
              (0.872903440,0.765748696),(0.856928364,0.766465491)]
    for n in range(1,5):
        a,b = answers(0),answers(2)
        for k in range(n+3,3,-1):
            l,r = sqrt(1-1/k),sqrt((1+1/log(k))/k)
            swapped = [(w,y,x,z) for w,x,y,z in a]
            a,b = [pair([channel(p,l) for p in i],[channel(p,r) for p in j])
                   for i,j in ((a,swapped),(b,b))]
        for data,ref in zip((b,a),target[n-1]):
            win=fsum(max(w+z,x+y) for w,x,y,z in data)/4
            assert abs(win-ref)<5.1e-10
    print("direct likelihood recursion agrees with all eight depth 1..4 values")


def recursion():
    for theta in (0,.499999,.5,.500001,.75,.999999,1,1.000001,2):
        for d in (1,2):
            n=4096
            inv=cap=1.
            for k in range(n,3,-1):
                a,b=1-1/k,(1+theta/log(k))/k
                u,v=a*cap,b*cap
                z=u/(1-u**d)**(1/d)+v/(1-v**d)**(1/d)
                cap=z/(1+z**d)**(1/d)
                err=cap**(-d)-inv/(a+b)**d
                assert .5/k-1e-12 <= err <= 9/k+1e-12
                inv=cap**(-d)
                gap=theta*(log(log(k))-log(log(k-1)))-log1p(theta/(k*log(k)))
                assert -1e-14<=gap<=8/(k*(k-1))+1e-14
    print("both capacity powers through split 4096 at nine parameters including endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    labels()
    original_likelihood()
    posteriors()
    recursion()
    likelihood_grid()
