"""Exhaustive checks by character inversion, using only the Python standard library."""
from itertools import combinations, product
from math import fsum, log, sqrt
from decimal import Decimal as Dec, getcontext
from functools import lru_cache

U, V, X = 1, 2, 3

def inverse(a):
    """Unnormalised Walsh-Hadamard transform."""
    a = list(a)
    w = 1
    while w < len(a):
        for j in range(0, len(a), 2*w):
            for i in range(j,j+w):
                a[i], a[i+w] = a[i]+a[i+w], a[i]-a[i+w]
        w *= 2
    return a

def character(marks, levels, scale):
    """Bottom-up XOR. An empty character contributes scale instead of an edge numerator."""
    v = 1
    for weights in reversed(levels):
        assert len(marks) == len(weights)
        for mark, t in zip(marks, weights):
            v *= t if mark else scale
        marks = [i^j for i,j in zip(marks[::2], marks[1::2])]
    return marks[0],v

def contrast(questions, levels, scale):
    coeff = []
    for subset in range(1 << len(questions)):
        a,z = character([v if (subset >> i) & 1 else 0 for i,v in enumerate(questions)],levels,scale)
        coeff.append(z if a == X else 0)
    return sum(map(abs,inverse(coeff)))

def original():
    for n in range(1,5):
        levels = [[sqrt(1-1/k),sqrt((1+1/log(k))/k)]*2**(k-4) for k in range(4,4+n)]
        questions = [U if i.bit_count()%2 == 0 else V for i in range(2**n)]
        a = [0.] * (2**(2**n))
        for i, q in enumerate(([X]*(2**n), questions)):
            for j in range(len(a)):
                t,z = character([v if (j>>h)&1 else 0 for h,v in enumerate(q)],levels,1)
                a[j] = z if t == X else 0.
            if i==0: print("depth",n,end=" ")
            print(format(.5+fsum(map(abs,inverse(a)))/(2*len(a)),'.9f'),end=" ")
        print()

def four_state(levels):
    # Each observed leaf supplies two bits. For each of 256 words compute four likelihoods.
    coeff = [[0]*256 for _ in range(4)]
    for j in range(256):
        a,z = character([(j>>(2*i)) & 3 for i in range(4)],levels,3)
        coeff[a][j]=z
    vals = [inverse(c) for c in coeff]
    f=g=0
    for m,u,v,w in zip(*vals):
        options = [u+v+w, u-v-w, -u+v-w, -u-v+w]
        assert m + min(options) >= 0
        f+=abs(w)
        g+=max(options)
    assert sum(vals[0])==256*3**6
    return f, g

@lru_cache(None)
def combine(x,y):
    if x==1 or y==1: return Dec(1)
    z=sum(t/(1-t*t).sqrt() for t in (x,y))
    return z/(1+z*z).sqrt()

def grid():
    getcontext().prec=70
    a,b,c,d,e,f,g=[0]*7
    lo,hi,worst=Dec(1),Dec(0),Dec(1)
    max_direct_gap = 0
    qs=[[U if k in s else V for k in range(4)] for s in combinations(range(4),2)]
    a2=[Dec(k*k)/9 for k in range(4)]
    for i,j,k,l,m,n in product(range(4), repeat=6):
        levels = [(i,j),(k,l,m,n)]
        cap=combine(a2[i]*combine(a2[k],a2[l]), a2[j]*combine(a2[m],a2[n]))
        r=Dec(max(i*k,i*l,j*m,j*n)**2)/81
        ps=[contrast(q,levels,3) for q in qs]
        direct=contrast([X]*4,levels,3)
        full,four=four_state(levels)
        # The bit denominators are 2*16*3^6 or 2*256*3^6.
        assert 16*max(max(ps),direct) <= full
        assert (four == 0) == (full == 0) == (cap == 0)
        paths=sum(x>0 for x in (i*k,i*l,j*m,j*n))
        assert (max(ps)>0)==(paths>=2)
        assert (min(ps)==0<max(ps))==(paths==2)
        if cap:
            a+=1
            t=Dec(four)/(4*256*3**6*cap.sqrt())
            lo,hi=min(lo,t),max(hi,t)
            b+=max(ps)==0
            if 2*r<=cap+Dec("1e-60"):
                c+=1
                d+=max(ps)==0
                worst=min(worst,Dec(max(ps))/(2*16*3**6*cap))
                g+=abs(2*r-cap)<Dec("1e-60")
        e+=max(ps)>direct
        f+=min(ps)==0<max(ps)
        max_direct_gap=max(max_direct_gap,max(ps)-direct)
    print("positive, one, diffuse, failed diffuse, wins, assignment sensitive, near tie",a,b,c,d,e,f,g)
    print("min B/C in diffuse grid and range for (four-way success - 1/4)/sqrt(C)",*[format(x,'.12f') for x in (worst,lo,hi)])
    assert (a,b,c,d,e,f)==(3735,684,148,0,0,1350)
    assert max_direct_gap == 0

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    original()
    grid()
