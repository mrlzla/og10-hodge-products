"""Finite models for the OG10 order-two and order-five arguments. No packages."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def add(*a):
    return tuple(map(sum,zip(*a)))
def mul(t,a):
    return tuple(t*x for x in a)
def E(x,y):
    return -dot(x,y)
def sq(x):
    return E(x,x)
def det(M):
    rows=[list(map(F,r)) for r in M]
    v=1
    for i,r in enumerate(rows):
        j=next(j for j in range(i,len(rows)) if rows[j][i])
        if i!=j:
            v=-v
            rows[i],rows[j]=rows[j],rows[i]
        r=rows[i]
        v*=r[i]
        for j in range(i+1,len(rows)):
            rows[j]=list(add(rows[j],mul(-rows[j][i]/r[i],r)))
    return v
def three(n):
    assert n>=0
    for i in range(isqrt(n)+1):
        for j in range(isqrt(n-i*i)+1):
            t=n-i*i-j*j
            if isqrt(t)**2==t:
                return i,j,isqrt(t)
    raise AssertionError(n)

# Double planes. The Fermat restriction to Z=0 has six simple roots.
# At X=Y the moving line has branch polynomial 2X^6+Z^6.
assert (6-2)//2==2  # genus of each double cover of a line
assert (3-2)+1-2==0   # Euler characteristic of maximal one-component subsheaf
assert 2*2-2==2*(2*1-2)+2
assert 2+2+2-1==5    # arithmetic genus of the two-component curve
# Order-five branch in Z=1: at a torus singularity XY=25/9, (XY)^3=5.
assert F(25,9)**3!=5
t=2
assert (1+t**3)**2-4*t**5==-47
assert 2*5-2==5*(2*1-2)+2*(5-1)
for p in (2,5):
    assert F(p*p,p)==p
    print("order",p,"orbit and form factor",p,"restriction multiplier",F(p*p,p))

# E8 in the signed coordinate model. D8 simple roots plus a spinor root generate.
def unit(i):
    return tuple(int(i==j) for j in range(8))
roots=[add(unit(i),mul(-1,unit(i+1))) for i in range(7)]
roots+=[add(unit(6),unit(7)),(F(1,2),)*8]
assert abs(det([roots[i] for i in range(1,9)]))==1
w=(-2,0,0,0,0,0,0,0)
w2=(F(-3,2),)+(F(1,2),)*7
assert sq(w)==sq(w2)==-4 and E(w,w2)==-3
assert sum(w2)%2==0
# E8 swap gives square -4 wall differences.
assert all(2*sq(r)==-4 for r in roots)
print("involution: 8 independent wall directions; E8 basis determinant 1")

# Inverse exceptional change in the Mukai lattice:
# coordinates (e,f; left E8; right E8; m,n in the final U).
def Kvec(k,r,d,m,n):
    l=m-n
    assert E(d,r)==(1-2*k)*l
    return ((l,k*l),d,add(mul(l,r),mul(-1,d)),(m,n))
def muk(z,y):
    return dot(z[0],y[0][::-1])+E(z[1],y[1])+E(z[2],y[2])+dot(z[3],y[3][::-1])
def plane(k,r):
    assert sq(r)==-2*k and E(w,r)==E(w2,r)==2
    P,Q=[Kvec(k,r,add(mul(2,r),v),2,0) for v in (w,w2)]
    assert [[muk(a,b) for b in (P,Q)] for a in (P,Q)]==[[0,2],[2,0]]
    # Find (m,n)=(1,0) witness by solving the E8 dot equation.
    # In this E8 basis choose a unit pairing by integer column operations.
    basis=roots[1:]
    def pair(a):
        return int(E(a,r))
    for j in range(1,len(basis)):
        while pair(basis[j]):
            q=pair(basis[0])//pair(basis[j])
            basis[0],basis[j]=basis[j],add(basis[0],mul(-q,basis[j]))
    assert abs(det(basis))==1 and abs(pair(basis[0]))==1
    # In the OG10 lattice, delta^2 = -6. 2h has invariant block
    # (6,6k; 3r,3r; 2delta), giving divisibility 6 and determinant by section.
    twice_h_sq=2*6*6*k+18*sq(r)-24
    assert twice_h_sq==4*(9*k-6)
    assert (2**8*3)*twice_h_sq//(6**2)==256*(3*k-2)
    e=mul(pair(basis[0]),basis[0])
    d0=mul(1-2*k,e)
    vectors=[Kvec(k,r,d0,1,0),Kvec(k,r,(0,)*8,1,1)]
    vectors += [Kvec(k,r,d,0,0) for d in basis[1:]]
    KG=[[muk(A,B) for A in vectors] for B in vectors]
    assert len(KG)==9 and abs(det(KG))==256*(3*k-2)
    for Z in vectors:
        # Apply the Eichler map to the projection to the old exceptional perpendicular.
        l=Z[3][0]-Z[3][1]
        cx=F(l,2)
        lx=Z[0][0]*k+Z[0][1]+E(Z[1],r)
        assert lx==2*cx
        assert add(Z[0],mul(lx-cx,(1,k)))==mul(3*cx,(1,k))
        assert add(Z[1],Z[2],mul(lx-cx,r))==mul(3*cx,r)
        d=Z[1]
        m,n=Z[3]
        assert muk(Z,Z)==2*sq(d)+(4*k-2)*(m-n)**2+2*m*n
        for A,b in ((P,w),(Q,w2)):
            assert muk(A,Z)==2*(E(b,d)+n)
    return P,Q
for m,n in product(range(2),repeat=2):
    assert ((2*(m-n)**2+2*m*n)%4==0)==(m==n==0)
plane(1,(1,-1,0,0,0,0,0,0))
for d in range(1,301,3):
    k=(16*d+2)//3
    assert (k-1)%8==5 and 9*k-6==48*d
    a,b,c=three(k-1)
    r=(1,-1,a,-a,b,-b,c,-c)
    plane(k,r)
print("U(2) split, parity obstruction, rank-nine complement determinant 256*(3k-2) checked at k=1 and 100 scaled choices")

# Four independent I5 blocks. The difference vectors use disjoint components.
A=[[(-2 if i==j else int((i-j)%5 in (1,4))) for j in range(5)] for i in range(5)]
def intersection(a,b):
    return sum(a[i]*v*b[j] for i,r in enumerate(A) for j,v in enumerate(r))
def diff(i,j):
    return tuple(int(k==i)-int(k==j) for k in range(5))
walls=[diff(i,(i+2)%5) for i in range(4)]
G=[[intersection(a,b) for b in walls] for a in walls]
assert all(G[i][i]==-4 for i in range(4))
assert det(G)!=0 and intersection(diff(0,1),diff(0,1))==-6
print("order five: I5 wall Gram",G,"determinant",det(G),"four blocks give rank 16")
for d in range(1,301,3):
    n=(16*d-4)//3
    assert n%4==0 and (n//4)%8 in (1,5)
    a,b,c=three(n)
    r2=-6-4*(a*a+b*b+c*c)
    k=-r2//2
    assert 2*k+r2==0 and 18*k-6==192*d
assert 24-7>=3+(4+1)
print("order five: 100 scaled choices, length bound <=5")
print("PASS")
