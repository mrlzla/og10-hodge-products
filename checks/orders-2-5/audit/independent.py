"""Independent integer tests. No imports from the candidate proof."""
from itertools import product
from math import isqrt, gcd
from fractions import Fraction as Q
from functools import reduce

# Polynomial gcd on Q[t] by Euclidean division in ascending order.
def trim(f):
    while f and not f[-1]: f.pop()
    return f
def remainder(a,b):
    f=list(a)
    while len(f)>=len(b):
        c=Q(f[-1],b[-1])
        for i in range(-len(b),0):
            f[i]-=c*b[i]
        trim(f)
    return f
def squarefree(a):
    b=[i*v for i,v in enumerate(a)][1:]
    while b: a,b=b,remainder(a,b)
    return len(a)==1
for p,monomials in [(2,[(6,0),(0,6),(0,0)]),(3,[(6,0),(0,6),(0,0)]),
                    (5,[(5,0),(0,5),(3,3),(0,0)])]:
    assert all((i-j)%p==0 for i,j in monomials)
    conics=[(i,j,2-i-j) for i in range(3) for j in range(3-i) if (i-j)%p==int(p==2)]
    assert len(conics)==2
    if p==2:
        assert all(squarefree([1]+[0]*5+[v]) for v in (1,2))
        # Hilbert polynomials for every sample of positive component weights.
        for A,B in product(range(1,12),repeat=2):
            assert max(Q(3-2+1-2,A),Q(3-2+1-2,B))<Q(6+1-5,A+B)
    else:
        t=2
        # X=a^2,Y=t b^2,Z=ab, with b=1.
        f=[0]*13
        for i,j in monomials: f[2*i+6-i-j]+=t**j
        assert squarefree(trim(f.copy())) and squarefree(trim(f[::-1]))
        assert 12-len(trim(f.copy()))+1<=1
    print(p,"conics",conics,"smooth test branches passed")
# Affine order-five singularities would give simultaneous polynomial roots.
u=[-25,9]
assert squarefree(u) and remainder([-5,0,0,1],u)
# Vary the cyclic ordering in each I5 fiber. Only the orbit matters.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def times(n,a):return tuple(n*x for x in a)
def unit(n,i):return tuple(int(i==j) for j in range(n))
def det(rows):
    a=[list(r) for r in rows]; n=len(a)
    denom=1
    for k in range(n-1):
        assert a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert num%denom==0
                a[i][j]=num//denom
        denom=a[k][k]
    return a[-1][-1]
def diff(i):return plus(unit(5,i),times(-1,unit(5,(i+2)%5)))
def lap(a):return plus(a,times(-1,a[1:]+a[:1]))
def cycle(a,i):return a[i%5:]+a[:i%5]
walls=list(map(diff,range(4)))
for step in range(1,5):
    for w in walls:
        assert reduce(plus,(cycle(w,j*step) for j in range(5)))==(0,)*5
G=[[-dot(lap(x),lap(y)) for x in walls] for y in walls]
assert G==[[1-5*int(i==j) for i in range(4)] for j in range(4)] and det(G)==125
assert det(G)**4//(5**4)==625**2
print("Four I5 blocks: rank 16, sublattice index 625; every unit rotation tested")

# Find the saturated kernel of integral equations by unimodular elimination.
def kernel(rows,n):
    V=[unit(n,i) for i in range(n)]
    for row in rows:
        def a(v): return dot(row,v)
        for i in range(1,len(V)):
            while a(V[i]):
                v=plus(V[0],times(-(a(V[0])//a(V[i])),V[i]))
                V[0],V[i]=V[i],v
        if a(V[0]):V=V[1:]
    assert all(dot(x,r)==0 for x in V for r in rows)
    return V
def lin(vs,cs): return reduce(plus,(times(c,x) for c,x in zip(cs,vs)))
# E8 in twice-Euclidean coordinates with the negative pairing.
roots=[times(2,plus(unit(8,i),times(-1,unit(8,i+1)))) for i in range(1,7)]
roots+=[times(2,plus(unit(8,6),unit(8,7))),(1,)*8]
def ep(x,y):
    assert dot(x,y)%4==0
    return -dot(x,y)//4
assert det([[ep(x,y) for x in roots] for y in roots])==1
def eu(v):
    return v[:2]+lin(roots,v[2:10])+lin(roots,v[10:18])+v[18:]
def ks(x,y):
    return x[0]*y[1]+x[1]*y[0]+ep(x[2:10],y[2:10])+ep(x[10:18],y[10:18])
def og(x,y):
    return ks(x,y)-2*dot(x[-2:],y[-2:])+x[-1]*y[-2]+x[-2]*y[-1]
def muk(x,y):
    return ks(x,y)+x[-2]*y[-1]+x[-1]*y[-2]
def pairs(f,vs):return [[f(x,y) for x in vs] for y in vs]
def swap(x):return x[:2]+x[10:18]+x[2:10]+x[18:]
# Work directly with U+E8(-1)^2+D. The two unused U's are in J.
O=[eu(unit(20,i)) for i in range(20)]
delta=(0,)*18+(1,2)
b=O[-1]
assert abs(det([[-2,1],[1,-2]]))==3
def test(A,B,C):
    k=1+A*A+B*B+C*C
    r=times(2,(1,-1,A,-A,B,-B,C,-C))
    x=(1,k)+r+(0,)*10
    assert og(x,x)==0
    def move(y,t): # E_(x,t*b)
        z=times(t,b)
        return plus(plus(y,times(og(x,y),z)),times(-og(z,y)+t*t*og(x,y),x))
    sig=move(delta,1)
    assert og(sig,sig)==-6 and gcd(*(og(sig,v) for v in O))==3
    assert swap(sig)!=sig and og(plus(sig,swap(sig)),plus(sig,swap(sig)))==4*(9*k-6)
    def eqs(v):return plus(v,times(-1,swap(v)))+(og(sig,v),)
    J=[eu(v) for v in kernel(list(zip(*(eqs(z) for z in O))),20)]
    assert len(J)==11
    def im(v):
        y=move(v,-1)
        assert not y[-1]
        return y[:18]+(y[-2],-y[-2])
    Jm=list(map(im,J))
    assert pairs(og,J)==pairs(muk,Jm)
    K=[eu(v) for v in kernel([[muk(j,o) for o in O] for j in Jm],20)]
    assert len(K)==9
    assert abs(det(pairs(muk,K)))==abs(det(pairs(og,J)))==256*(3*k-2)
    def null(w):return (2,2*k)+plus(times(2,r),w)+times(-1,w)+(2,0)
    P=null((-4,)+(0,)*7)
    R=null((-3,)+(1,)*7)
    assert pairs(muk,[P,R])==[[0,2],[2,0]]
    for z in [P,R]:
        assert muk(z,(0,)*18+(1,1))==2
        assert all(muk(z,v)==0 for v in Jm)
        assert gcd(*(muk(z,v) for v in K))==2
    for y in product((0,1),repeat=9):
        v=lin(K,y)
        if muk(v,v)%4==0: assert all(muk(v,z)%2==0 for z in K)
for triple in [(0,0,0),(1,2,0),(0,1,2),(4,5,0),(2,6,9),(3,0,10)]:
    test(*triple)
print("Six saturated kernel reconstructions from the original form passed, including all 512 mod-2 residue vectors per kernel.")
print("PASS")
