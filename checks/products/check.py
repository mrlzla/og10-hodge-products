"""Small exact checks for the mixed product corollary. Standard library only."""
from fractions import Fraction as Q
from math import comb

# Weighted pair partitions for q(eta)=-6, q(y)=1, (eta,y)=0.
# One insertion of q inverse with 2k other slots either pairs internally
# (24 choices) or splices into an ordered edge (2k choices).
def double(n):
    assert n%2==0
    return 1 if n==0 else (n-1)*double(n-2)
def int10(a,b,q):
    assert a+b+2*q<=10 and (a+b)%2==0
    if q: return (24+a+b+2*(q-1))*int10(a,b,q-1)
    if a%2: return 0
    return (-6)**(a//2)*double(a)*double(b)
assert double(10)==945
c=Q(3*(-6),24+8)
assert int10(4,6,0)-c*int10(2,6,1)==0
P3=comb(7,3)*(int10(6,4,0)-c*int10(4,4,1))
assert P3==630*(-6)**3
ratio=Q(comb(7,3)*(-16)*3,P3)
assert ratio==Q(1,81)
P2=int10(6,4,0)-2*c*int10(4,4,1)+c*c*int10(2,4,2)
assert P2==Q(261,16)*(-6)**3
forced=Q(-12,1)/(ratio**2*P2)
assert forced==Q(648,29) and forced.numerator%29
print("Deepest stratum: forced square",forced,"has 29-valuation -1")
# Check dimensions of the harmonic symmetric and curvature representations
# on the 26-dimensional extended space.
m=26
h5=comb(m+4,5)-comb(m+2,3)
curvature=m*(m+1)*(m+2)*(m-3)//12
assert h5+curvature==176904
print("LLV dimensions",h5,curvature,"sum",h5+curvature)
for r in [15,11,7]:
    # possible placements into a blocks of capacity 2, b blocks of capacity 1
    a=(r-1)//2;b=r-1
    assert 4<r and 2*a<r<=2*(a+1) and b<r<=b+1
    print("r",r,"max OG10 alone",a,"max cubics alone",b,"one OG10 + cubics",(r-3))
