"""Checks for the proposed American put counterexample, 20 December 2026.

Run with Python 3.9+ and the standard library. Constants are transcribed.
These tests do not parse LaTeX or verify the continuous proof.
"""
import cmath
import math
from fractions import Fraction as Q
from itertools import product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def stopping_tree():
    """Check the algebra behind (4) on every history-dependent stopping rule.

    This is a discrete analogue, with a unit strike and positive one-step rate.
    Compare k times the cost with the exercise cash to remove division by k.
    """
    up, down, bank = Q(3, 2), Q(2, 3), Q(21, 20)
    p = (bank - down) / (up - down)
    steps = 4

    def european(spot, n, sign):
        return sum(
            math.comb(n, j) * p**j * (1 - p)**(n - j)
            * max(0, sign * (spot * up**j * down**(n - j) - 1))
            for j in range(n + 1)
        ) / bank**n

    def rules(spot, i):
        # Each pair is (discounted exercise cash, discounted stopping cost).
        disc = bank**(-i)
        b = european(spot, steps - i, 1) - max(spot - 1, 0)
        check(b >= 0, "negative call time value")
        yield disc * max(1 - spot, 0), 1 - disc + disc * b
        if i < steps:
            for (a, b), (c, d) in product(rules(spot * up, i+1), rules(spot * down, i+1)):
                yield p*a + (1-p)*c, p*b + (1-p)*d

    for spot in (Q(1, 2), Q(1), Q(3, 2)):
        results = list(rules(spot, 0))
        check(len(results) == 677, "incomplete enumeration")
        fixed = 1 - bank**(-steps) + european(spot, steps, -1)
        check(all(v + cost == fixed for v, cost in results), "parity at a stopping rule")
        check(max(v for v, _ in results) + min(c for _, c in results) == fixed, "infimum")
    print("PASS  (4) discrete analogue, 677 stopping rules at each of 3 spots, exact")


def constants():
    """Rational sufficient conditions, valid for every log L >= ell.

    We use 8/3 < e < 3, pi < 22/7, and 2/3 < log 2 < 1.
    The last follows by integrating 2/(1-x^2) from 0 to 1/3.
    """
    ell, M, S, R = 10**12, 10**8, 8192, 5200

    def below(c, power, label, exponent=0):
        # c exp(exponent) < L**power since log(c) < bit_length(c).
        check(c > 0 and power > 0 and c.bit_length() + exponent < ell * power, label)

    below(24, 1, "L > 24")  # hence exp(L) >= L^4/24 >= L^3, so k <= L^-3
    below(M, Q(1, 3), "H_0 > M")
    below(4, Q(1, 7), "delta < 1/4")
    below(2, 2-Q(1, 7), "kt and ku below delta")
    check(2*Q(22, 7) < Q(8, 3)**2, "sqrt(2 pi) < e")
    check((S+1)**2 + 2 < M, "unit interval lower bound for Phi(-8192)")
    C = 2*S + 1  # |ell-L| <= C sqrt(L) for the call estimate
    below(2*C, Q(1, 2), "L/2 < ell,t < 3L/2")
    # |sqrt(L/ell)-1| <= 2C/sqrt(L), k ell <= 1, u+|y| <= 2 H_0.
    below(2*C*S, Q(1, 3), "time rescaling error below L^(-1/6)")
    check(1 + 3 <= 10, "bound for |d_1-s| in units of L^(-1/6)")
    below(2*(S+10), Q(1, 2), "d_2 < -sqrt(L)/2")
    below(2, 2-Q(1, 6), "discount error below L^(-1/6)")
    check(10 + 2 + 1 <= 20, "call error including tail and discount")
    below(20, Q(1, 6)-Q(1, 7), "relative call error", M//2)
    below(2*M, 3-Q(1, 7), "d/m - d below delta")
    below(2*M, Q(1, 3)-Q(1, 7), "late hit contribution", M//2)
    check(3*M > 1+M+3 and M*M >= 8*M, "long stops and moment bound")
    below(20*M*(1+M), Q(1, 3)-Q(1, 7), "first omitted tail term below delta/2")
    below(18*M, Q(1, 6)-Q(1, 7), "second omitted tail term below delta/2")
    below(M+3, Q(1, 7)-Q(1, 8), "uniform stopping error")
    # (1-delta) exp(d) >= exp(M/2)/2 >= M^2/16
    check(M*M > 16*(1+M+3), "strict continuation")
    print("PASS  Lemma 2, sufficient inequalities including both stopping tails, exact")

    below(4*R*R, Q(1, 2), "w* shift fits inside the real interval")
    check(S > R+1 and R > 5120, "nested domains")
    # |w| <= 2L and Re(w) >= L/2 imply sqrt(w*/|w|) <= 2.
    check(4*R*R + 3 < 2*M, "7 exp(4R^2) < exp(2M)")
    check(5120**2//2 + 14 < M, "Phi and phi on the large disk")
    below(10**5, 1, "bound for J on the large disk", 3*M)
    below(6, Q(1, 8)-Q(1, 9), "real bound for J, even with double error")
    check(90**2//2 + 8 < 90**2, "bound for log |2 Phi|")
    c = Q(79, 100)
    check(Q(1, 2) < c*c < Q(7, 11), "lower bound for sqrt(2/pi)")
    check(c**3/3-c/6 > Q(3, 100) > Q(2, 90), "cubic obstruction")
    check(2048*(2+Q(1, 2)) == 5120, "outer ellipse")
    check(32*Q(2, 3) > 21, "interpolation weight")
    check(-Q(1, 9) + Q(19, 9*21) == -Q(2, 189), "interpolated exponent")
    check(4096*Q(1, 32) == 128 > 100+1, "inner ellipse via sinh(x) > x")
    check(100**2//2 + 1 == 5001, "density lower bound using sqrt(2 pi) < e")
    check(ell*Q(2, 189) > 5001, "Cauchy upper bound below density lower bound")
    print("PASS  Proposition 3 and Lemma 4, selected complex inequalities, exact")


def zero_certificate():
    """Alternative Rouche check on a small disk using rational arithmetic."""
    # Machin's identity and consecutive alternating partial sums enclose pi.
    def atan_sum(q, n):
        return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))

    lo = 16*atan_sum(5, 8) - 4*atan_sum(239, 9)
    hi = 16*atan_sum(5, 9) - 4*atan_sum(239, 8)
    c0, c1 = Q(7978, 10000), Q(7980, 10000)
    check(c0*c0 < 2/hi < 2/lo < c1*c1, "normalization bracket")
    a, b, r = Q(1916, 1000), Q(2816, 1000), Q(1, 100)
    check(a*a+b*b < (4-r)**2, "disk within radius 4")
    check((b*b-a*a)/2 > 2 and ((b+r)**2-(a-r)**2)/2 < 3, "exponent bounds")
    # Approximate integral_0^z exp(-w^2/2) dw by 40 terms at z=a+ib.
    u, v = (b*b-a*a)/2, -a*b
    x, y, re, im = a, b, Q(0), Q(0)
    for n in range(40):
        re, im = re+x/(2*n+1), im+y/(2*n+1)
        x, y = (u*x-v*y)/(n+1), (u*y+v*x)/(n+1)
    tail = Q(4*8**40, math.factorial(40)) / (1-Q(8, 41))
    # By convexity it suffices to bound the two endpoints for c=sqrt(2/pi).
    for c in (c0, c1):
        check(abs(1+c*re)+abs(c*im)+tail < Q(1, 100), "residual at center")
    # F=2 Phi. |F'(center)| > 4 c0 and sup |F''| < 4 e^3 < 108.
    check(Q(1, 100) + 108*r*r/2 < 4*c0*r, "linear term dominates on circle")
    print("PASS  alternative zero certificate, |z - (1.916 + 2.816i)| < 0.01, exact")


def kernel_samples():
    """Floating-point spot checks of (10) from the unexpanded transition law."""
    errors = []
    for k, w, dy in product((0.0001, 0.2, 0.75), (1+2j, 5-0.7j, 11+4j), (-4, 0, 3, 9)):
        def kernel(t):
            return cmath.exp(-k*t-(dy-(1-k)*t)**2/(4*t))/cmath.sqrt(4*math.pi*t)
        t = w.real + w.imag**2/w.real
        ratio = math.sqrt(t/abs(w))*math.exp(((1+k)**2/4)*(t-w.real))
        errors.append(abs(abs(kernel(w))/(ratio*abs(kernel(t)))-1))
    check(max(errors) < 1e-12, "complex kernel")
    print(f"PASS  (10) at {len(errors)} sample points, max relative error {max(errors):.2g}")


def atomic_samples():
    """Section 3.1, a reference-density conversion and an adjoint test.

    Strike K=2, volatility sqrt(2), rate k and unit reference horizon.
    Use two atoms, so a density-only implementation would miss both.
    """
    k, strike, start = 0.75, 2., math.log(3.)
    atoms = [(math.log(1.2), 0.4), (math.log(3.5), 0.6)]

    def density(t, center, z):
        return math.exp(-(z-center)**2 / (4*t)) / math.sqrt(4*math.pi*t)

    def reference(z):
        return density(1, start+k-1, z)

    normalized = [(math.log(strike)-z, mass/(strike*reference(z))) for z, mass in atoms]
    for t, spot in product((0.025, 0.25, 1.), (1., 2., 3.)):
        center = math.log(spot)+(k-1)*t
        original = sum(mass*density(t, center, z)/reference(z) for z, mass in atoms)
        x = math.log(strike/spot)
        reflected = sum(mass*density(t, x+(1-k)*t, y) for y, mass in normalized)
        # Common discount cancels.
        check(math.isclose(original/strike, reflected, rel_tol=1e-12), "atom normalization")

    # Integrate psi(x)=max(1-|x|,0) against the adjoint kernel in
    # standard-normal coordinates. Its Lipschitz constant is one.
    psi = lambda x: max(1-abs(x), 0.)
    mass = sum(a for y, a in normalized)
    limit = sum(a*psi(y) for y, a in normalized)
    n = 4096
    step = 18/n
    grid = [-9+(i+0.5)*step for i in range(n)]
    weights = [step*math.exp(-z*z/2)/math.sqrt(2*math.pi) for z in grid]
    for t in (1e-2, 1e-4, 1e-6):
        value = math.exp(-k*t)*math.fsum(
            a*w*psi(y-(1-k)*t+math.sqrt(2*t)*z)
            for y, a in normalized for z, w in zip(grid, weights)
        )
        bound = mass*((k+abs(1-k))*t+math.sqrt(2*t))
        check(abs(value-limit) <= bound+1e-10, "atomic test function")
    print("PASS  Section 3.1, two atoms, 9 price comparisons and 3 expiry samples")


def jump_samples():
    """Check the sign in (14) with the full K_z on a nonlinear test curve.

    Here t=1, b(1)-b(1-v)=0.3 v+0.1 v^2. This tests a local kernel
    identity. The curve is synthetic and need not be an exercise boundary.
    """
    def integral(h, n):
        # Logarithmic quadrature, v=exp(s), truncated at s=-64.
        def integrand(s):
            v = math.exp(s)
            k = 0.2
            z = h + 0.3*v + 0.1*v*v
            w = z + (1-k)*v
            return -w/2 * math.exp(-k*v-w*w/(4*v)) / math.sqrt(4*math.pi*v)

        return math.fsum(integrand(-64+(j+0.5)*64/n) for j in range(n))*64/n

    for n in (4096, 8192):
        base = integral(0, n)
        for h in (1e-2, 1e-4, 1e-6, 1e-8):
            right, left = integral(h, n)-base, integral(-h, n)-base
            check(abs(right+0.5) < 2*h and abs(left-0.5) < 2*h, "one-sided jump")
    print(f"PASS  (14) model kernel jumps at h=1e-8, right {right:.9f}, left {left:.9f}")


if __name__ == "__main__":
    stopping_tree()
    constants()
    zero_certificate()
    kernel_samples()
    atomic_samples()
    jump_samples()
