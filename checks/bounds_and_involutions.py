"""Exact local-global checks for the unconditional Picard-number corollary
and LLV / Fujiki checks for the non-induced OG10 involutions (Cases 1 and 3)."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb


def hilbert(a, b, p):
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1

    def vp(x):
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c, x

    va, ua = vp(a)
    vb, ub = vp(b)
    if p > 2:
        leg = lambda x: -1 if pow(x % p, (p - 1) // 2, p) == p - 1 else pow(x % p, (p - 1) // 2, p)
        res = (-1) ** (va * vb * ((p - 1) // 2))
        if vb % 2 == 1:
            res *= leg(ua)
        if va % 2 == 1:
            res *= leg(ub)
        return res
    eps = lambda u: ((u % 4) - 1) // 2
    omega = lambda u: ((u % 8) ** 2 - 1) // 8
    return -1 if ((eps(ua) * eps(ub) + va * omega(ub) + vb * omega(ua)) % 2) else 1


def hasse(diag, p):
    res = 1
    for i in range(len(diag)):
        for j in range(i + 1, len(diag)):
            res *= hilbert(diag[i], diag[j], p)
    return res


def reps_qp(p):
    if p == 2:
        return [1, -1, 3, -3, 2, -2, 6, -6]
    nr = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    return [1, nr, p, nr * p]


def sq_class(x, p):
    for r in reps_qp(p):
        val = x * r
        c = 0
        while val % p == 0:
            val //= p
            c += 1
        if c % 2 != 0:
            continue
        if p > 2:
            if pow(val % p, (p - 1) // 2, p) == 1:
                return r
        elif val % 8 == 1:
            return r
    raise ValueError((x, p))


# Check A: local invariants over Q_2, Q_3, Q_5, Q_7
for p in [2, 3, 5, 7]:
    reps = reps_qp(p)
    seen3 = set()
    for diag in combinations_with_replacement(reps, 3):
        d = 1
        for x in diag:
            d = sq_class(d * x, p)
        seen3.add((d, hasse(diag, p)))
    assert len(seen3) == 2 * len(reps)
    print(f"Q_{p} k=3 achieved {len(seen3)}/{2 * len(reps)} pairs")

reps3 = reps_qp(3)
prev2 = set()
for diag in combinations_with_replacement(reps3, 2):
    d = 1
    for x in diag:
        d = sq_class(d * x, 3)
    prev2.add((d, hasse(diag, 3)))
prev3 = {(sq_class(a * b * c, 3), hasse([a, b, c], 3)) for a, b, c in combinations_with_replacement(reps3, 3)}
fail_k3 = set()
for d in reps3:
    for h in [1, -1]:
        dp = sq_class(d * 3, 3)
        hp = h * hilbert(3, dp, 3)
        if (dp, hp) not in prev2:
            fail_k3.add((d, h))
assert fail_k3 == {(6, 1)}
print("Q_3 k=3 failing (det, Hasse) for representing 3:", sorted(fail_k3))

# Explicit k=4 universality over Q_2, Q_3, Q_5
for p in [2, 3, 5]:
    reps = reps_qp(p)
    prev = {(sq_class(a * b * c, p), hasse([a, b, c], p)) for a, b, c in combinations_with_replacement(reps, 3)}
    assert len(prev) == 2 * len(reps)
print("Q_2, Q_3, Q_5 k=4 universally represent 3")

# Verify B_2 and explicit r=13 (rho=9) counterexample
B2 = [1, -1] * 3 + [-2] * 8 + [-2, -6]
B3 = [1, -1] * 3 + [-2, -6] * 3
B5 = [1, -1] * 3 + [-2, -6]
assert hasse(B2, 3) == -1 and hasse(B3, 3) == 1 and hasse(B5, 3) == -1
T_fail = [1, -1] * 2 + [-1] * 6 + [-3, -3, -2]
det_T = 1
for x in T_fail:
    det_T *= x
assert sq_class(det_T, 3) == 1
assert hasse(T_fail, 3) == -1
W3_hasse = hasse(B2, 3) * hasse(T_fail, 3) * hilbert(1, 6, 3)
assert W3_hasse == 1
print("r=13 counterexample det =", det_T, "det_3 =", sq_class(det_T, 3), "h_3(T) =", hasse(T_fail, 3), "h_3(W) =", W3_hasse)

# Check B: LLV graded Betti numbers for OG10 and Cases (1), (2), (3)
def poly_mul(A, B):
    res = defaultdict(int)
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            res[k1 + k2] += v1 * v2
    return res


def poly_sub(A, B):
    res = defaultdict(int, A)
    for k, v in B.items():
        res[k] -= v
    return res


def h_k_graded(k, p2, q2):
    coeffs = [{0: 1}] + [{} for _ in range(k)]

    def mul_inv(c, e):
        for d in range(1, k + 1):
            cur = defaultdict(int, coeffs[d])
            for te, val in coeffs[d - 1].items():
                cur[te + e] += c * val
            coeffs[d] = dict(cur)

    mul_inv(1, 1)
    mul_inv(1, -1)
    for _ in range(p2):
        mul_inv(1, 0)
    for _ in range(q2):
        mul_inv(-1, 0)
    return coeffs[k]


def graded_traces(p2, q2):
    h0, h1, h2, h3, h5 = [h_k_graded(k, p2, q2) for k in [0, 1, 2, 3, 5]]
    v5 = poly_sub(h5, h3)
    s22 = poly_sub(poly_mul(h2, h2), poly_mul(h1, h3))
    v2 = poly_sub(h2, h0)
    v22 = poly_sub(poly_sub(s22, v2), h0)
    return v5, v22


v5_id, v22_id = graded_traces(24, 0)
b_id = [v5_id.get(j, 0) + v22_id.get(j, 0) for j in range(-5, 1)]
assert b_id == [1, 24, 300, 2899, 22150, 126156]
print("OG10 b_{2k}:", b_id)

for label, p2, q2, expect_plus in [
    ("Case1 E6(-2)", 18, 6, ([1, 18, 192, 1709, 12288, 67422], 14772)),
    ("Case2 E8(-2)", 16, 8, ([1, 16, 172, 1563, 11486, 64340], 4728)),
    ("Case3 M(-1)", 14, 10, ([1, 14, 160, 1489, 11180, 63394], 1260)),
]:
    v5, v22 = graded_traces(p2, q2)
    inv_p = [(b_id[i] + v5.get(i - 5, 0) + v22.get(i - 5, 0)) // 2 for i in range(6)]
    tr_p = [v5.get(i - 5, 0) + v22.get(i - 5, 0) for i in range(6)]
    L_p = 2 * sum(tr_p[:-1]) + tr_p[-1]
    assert (inv_p, L_p) == expect_plus
    print(f"{label} eps=+1: {inv_p} L={L_p}")

# Fujiki comparisons for F_8 (Case 1) and F_4 (Case 3)
assert comb(8, 4) * 24 * 2 == 3360 and 3360 == 210 * 2**4
assert comb(4, 2) * 2 * 4 == 48 and 48 == 12 * 2**2 and 12 == 3 * 2**2
print("Fujiki F_8 = 210*(2xy)^4 vs c(K3^[4]) = 105; F_4 = 12*(2xy)^2 = 3*2^2*(2xy)^2")
