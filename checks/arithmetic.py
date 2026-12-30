"""Exact square classes and local embedding tests. Python standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
import check as c

# Mukai normalization. Change H to a coordinate of square 2 for the test.
def mukai(x,y):
    r,a,t=x
    s,b,u=y
    return 2*a*b-r*u-s*t
u1=(-1,0,0)
u2=(1,1,1)
image=(2,1,0)
assert [[mukai(x,y) for x in (u1,u2,image)] for y in (u1,u2,image)]==[[0,1,0],[1,0,0],[0,0,2]]
assert mukai(u1,(0,1,2))==2
print("Corrected Mukai orthogonal complement passed")

def three(n):
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):
            t=n-a*a-b*b
            d=isqrt(t)
            if d*d==t:
                return a,b,d
    raise AssertionError(n)

def d5(v):
    assert sum(v)%2==0
    a,b,d,g,l=v
    q=a+b+d+g
    coeff=[a,a+b,a+b+d,(q-l)//2,(q+l)//2]
    return c.sumv(*(c.scaled(t,c.e(4+i)) for t,i in zip(coeff,(4,3,2,1,5))))
def make(k):
    j=int((2*k-1)%8==7)
    a,b,d=three(2*k-1-2*j*(j+1))
    r=d5((j+1,j,a,b,d))
    w=d5((1,-1,0,0,0))
    assert c.sq(r)==-2*k and c.sq(w)==-2 and c.dot(r,w)==-1
    x=c.sumv(c.e(0), c.scaled(k+1,c.e(1)), r, c.s(w))
    assert c.sq(x)==0 and c.dot(x,c.s(x))==2*k+1
    sig=c.sumv(c.delta,c.scaled(3,x))
    h=c.proj(sig)
    assert c.trans(x,c.e(23),c.delta)==sig
    assert c.sq(sig)==-6 and c.sq(h)==12*k
    assert c.dot(h,sig)==12*k and gcd(*(int(c.dot(sig,c.e(i))) for i in range(24)))==3
    return h
for k in range(1,601):
    make(k)
for m in range(1,201):
    assert c.sq(make(3*m))==36*m
print("Two E6 blocks: exact h^2=12k for k=1..600, including 36m for m=1..200")

def primes(n):
    n=abs(n)
    out=set()
    p=2
    while p*p<=n:
        if n%p==0:
            out.add(p)
            while n%p==0:
                n//=p
        p+=1
    if n>1: out.add(n)
    return out

def support(*forms):
    places={2}
    for V in forms:
        for v in V:
            assert v
            places.update(primes(F(v).numerator))
            places.update(primes(F(v).denominator))
    return sorted(places)

def unit(v,p):
    q=F(v)
    n,m=q.numerator,q.denominator
    assert n
    e=0
    while n%p==0:
        n//=p
        e+=1
    while m%p==0:
        m//=p
        e-=1
    mod=8 if p==2 else p
    return e,(n*pow(m,-1,mod))%mod
def square(v,p):
    e,t=unit(v,p)
    return e%2==0 and (t==1 if p==2 else pow(t,(p-1)//2,p)==1)
def symbol(a,b,p):
    if p=='inf':
        return -1 if a<0 and b<0 else 1
    i,u=unit(a,p)
    j,v=unit(b,p)
    if p==2:
        e=((u-1)//2)*((v-1)//2)+i*((v*v-1)//8)+j*((u*u-1)//8)
        return (-1)**(e%2)
    s=(-1)**((i*j*((p-1)//2))%2)
    if j%2 and not square(u,p): s=-s
    if i%2 and not square(v,p): s=-s
    return s
def hasse(V,p):
    return prod(symbol(a,b,p) for a,b in combinations(V,2))
def signature(V):
    return sum(x>0 for x in V),sum(x<0 for x in V)
def bad(T,B):
    # Return precisely the finite local failures in codimension one or two.
    delta=F(prod(B),prod(T))
    c=len(B)-len(T)
    assert c in (1,2)
    assert tuple(a-b for a,b in zip(signature(B),signature(T)))==(1,c-1)
    return [p for p in support(T,B)
            if (c==1 or square(-delta,p)) and
            hasse(T,p)*symbol(prod(T),delta,p)!=hasse(B,p)]
U=[1,-1]
D=[-2,-6]
B=U*3+D*3
V=U*2+D*3
W=U*2+D*5
D3=D*6
K3=U*3+[-1]*16
def old_bad(T):
    # The rStation 88 rank-12 Picard test via the orthogonal complement in Lambda.
    assert len(T)==10
    dn=F(prod(K3),prod(T))
    return [p for p in support(K3,T,D3) if square(dn,p) and
            hasse(K3,p)*hasse(T,p)*symbol(prod(T),dn,p)!=hasse(D3,p)]
for m in range(1,151):
    assert bad(V+[-m],B)==[]
for a in range(-10,11):
    for b in range(-10,11):
        if a*b:
            assert prod(symbol(a,b,p) for p in support([a,b])+['inf'])==1
print("Hilbert reciprocity checked on 400 signed pairs. All 150 sampled hyperplanes passed.")
good=U*2+[-1,-1,-1,-2,-5,-10]
miss=U*2+[-1,-1,-1,-3,-7,-7]
older=U*2+[-1]*4+[-5,-15]
cases=[V,good,older,miss]
for T in cases:
    assert prod(hasse(T,p) for p in support(T)+['inf'])==1
    print("T =",T,"det",prod(T),"OG10 bad",bad(T,B),"r88 bad",old_bad(T))
assert bad(good,B)==[] and old_bad(good)==[5]
assert bad(older,B)==[3,5] and old_bad(older)==[]
assert bad(miss,B)==[2,7] and old_bad(miss)==[7]
for m in (1,2,3,5,7,21,49,98):
    assert 7 in bad([a*m for a in miss],B)
assert square(-3,7) and hasse(miss,7)==-1 and hasse(B,7)==1
# W = U^2 + <-1>^8 + D, explicit rank-ten obstruction embedded in W.
g0=[[int(i==j)*(-1) for i in range(8)] for j in range(8)]
G=c.block(g0,c.D)
def v(i):
    return [int(i==j) for j in range(10)]
rows=[v(i) for i in range(3)]+[c.sumv(v(3),v(4),v(5))]
rows.append(c.sumv(v(6),v(8),c.scaled(-1,v(9))))
rows.append(c.sumv(v(7),v(3),v(4),c.scaled(-2,v(5))))
assert c.pull(G,rows)==[[a*int(i==j) for j in range(6)] for i,a in enumerate(miss[4:])]
print('Explicit obstructed rank-ten space embeds into W.')
assert 7 in bad(miss+[-1],B)
assert bad(V+[-1],B)==[]
print('Rank-eleven negative and positive controls passed.')
print('PASS')
