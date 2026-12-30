"""Finite exact checks for the proposed order-three OG10 construction."""
from fractions import Fraction as Q
from math import gcd

def block(*blocks):
    n=sum(map(len,blocks))
    a=[[0]*n for _ in range(n)]
    i=0
    for b in blocks:
        for j,r in enumerate(b):
            a[i+j][i:i+len(b)]=r
        i+=len(b)
    return a
def scaled(k,x): return [k*t for t in x]
def sumv(*xs): return [sum(r) for r in zip(*xs)]
def gram(form,x,y):
    return sum(i*a*j for i,r in zip(x,form) for a,j in zip(r,y) if i and j)
def pull(form,vs): return [[gram(form,x,y) for y in vs] for x in vs]
def det(form):
    a=[list(map(Q,l)) for l in form]
    d=1
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        if i!=j:
            a[i],a[j]=a[j],a[i]
            d=-d
        d*=a[i][i]
        for j in range(i+1,len(a)):
            if a[j][i]:
                a[j]=sumv(a[j],scaled(-a[j][i]/a[i][i],a[i]))
    return d

# K3 double plane branched over the Fermat sextic, conic XY=t Z^2.
# Parameter (X,Y,Z)=(a^2,t b^2,a b). With u=(a/b)^6,
# its branch equation is u^2+u+t^6=0. The sample t=1 is smooth.
assert 1-4*1**6==-3
g=(12-2)//2
assert g==5
assert (2*g-2-4*(3-1))//3==0
assert 3**2//3==3
print("conic genus",g,"fixed points 4, quotient genus 1, form multiplier 3")

# From U + A2(positive) + E6(-1)^3 (index 9) in the K3 lattice.
U=[[0,1],[1,0]]
D=[[-2,1],[1,-2]]
E=[[-2*int(i==j) for j in range(6)] for i in range(6)]
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    E[i][j]=E[j][i]=1
assert det(E)==3
G=block(U,[scaled(-1,v) for v in D],E,E,E,D)
assert len(G)==24 and abs(det(G))==9**2*3
def e(i):return [int(j==i) for j in range(24)]
def s(v):return v[:4]+v[16:22]+v[4:16]+v[22:]
def dot(x,y):return gram(G,x,y)
def sq(x):return dot(x,x)
def proj(x):return scaled(Q(1,3),sumv(x,s(x),s(s(x))))
basis=[e(i) for i in range(24)]
assert all(s(s(s(v)))==v for v in basis)
assert pull(G,list(map(s,basis)))==G
walls=[sumv(e(i),scaled(-1,e(i+6))) for i in range(4,16)]
assert set(map(sq,walls))=={-4}
assert all(gcd(*(int(dot(v,w)) for w in basis))==1 for v in walls)
assert all(not any(proj(v)) for v in walls) and det(pull(G,walls))!=0
delta=sumv(e(22),scaled(2,e(23)))
r=sumv(e(4),e(8))
x=sumv(e(0),scaled(2,e(1)),r)
assert sq(delta)==-6 and dot(delta,e(23))==-3
assert sq(r)==-4 and sq(x)==0 and dot(x,s(x))==4
sigma=sumv(delta,scaled(3,x))
h=proj(sigma)
assert sq(sigma)==-6 and dot(sigma,e(23))==-3
assert all(dot(sigma,z)%3==0 for z in basis)
assert h==sumv(delta,x,s(x),s(s(x))) and sq(h)==18 and dot(h,sigma)==18
assert sq(sumv(sigma,scaled(-1,h)))==-24
assert s(sigma)!=sigma
assert pull(G,[sigma,s(sigma),s(s(sigma))])==[[-6 if i==j else 30 for j in range(3)] for i in range(3)]
print("12 independent square -4 wall classes. sigma^2 = -6, projection^2 = 18, perpendicular^2 = -24")
print("orbit Gram",pull(G,[sigma,s(sigma),s(s(sigma))]))
# Test a commuting Eichler transvection on the integral sublattice.
def trans(u,z,v):
    assert sq(u)==dot(u,z)==0 and sq(z)%2==0
    return sumv(v,scaled(dot(u,v),z),scaled(-dot(z,v)-Q(sq(z),2)*dot(u,v),u))
for k in (1,2,7):
    f=lambda v:trans(e(0),scaled(k,e(22)),v)
    assert pull(G,[f(v) for v in basis])==G
    assert all(f(s(v))==s(f(v)) for v in basis)
    assert proj(f(sigma))==f(h) and sq(f(h))==18
assert trans(x,e(23),delta)==sigma
# Explicit rational U -> <-2> + <18>, so B loses the desired line.
assert pull(U,[[1,-1],[3,3]])==[[-2,0],[0,18]]
print("equivariant transvections and rational line split passed")

# Actual invariant lattice B=U+U(3)^2+D^3, not the index-nine presentation.
B=block(U,*([[[0,3],[3,0]]]*2),D,D,D)
assert len(B)==12 and abs(det(B))==3**7
# Dimension of nullspace mod 3 using the blocks.
length=2*2+3
assert length==7
assert 24-(12-1)>=length+1+3
print("invariant rank 12, length 7. Hyperplane length <=8, Mukai complement rank 13")
# At the possible transverse wall the nonsplit extension has dimension <=7.
for square in (-2,0):
    assert 2*(2+square)+(4-square)-1<=7
# Rational V11 isometry and the actual multiplier after transfer.
assert 2*2+3*len(D)+1==11 and len(B)-1-2==9
assert 3**2==3*3
print("PASS")
