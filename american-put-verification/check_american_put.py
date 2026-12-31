"""Checks for the American put counterexample, v0.3.0.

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

    The elementary inputs are e > 8/3 and 25/8 < pi < 22/7.
    Write ell = log L, H = 64 ell, N = L^(1/4), eps = L^(-1/6).
    """
    ell, M, S, R = 10**12, 10**8, 8192, 5200

    def below(c, power, label, exponent=0):
        # c exp(exponent) < L**power since log(c) < bit_length(c).
        check(c > 0 and power > 0 and c.bit_length() + exponent < ell * power, label)

    below(24, 1, "L > 24")  # exp(L) >= L^4/24 >= L^3
    below(2, 2, "2 k L < 1")
    check(ell >= 32*1000*64, "N >= ell^2/32 >= 1000 H")
    check(64*ell > 4*(M+1), "d <= u/4 past the cutoff")
    below(100, Q(1, 6), "eps < 1/100")
    below((M+2)**2, 3-Q(1, 6), "resolvent loss")
    below(16, 4-Q(1, 6), "discarded tail")
    below(10, Q(1, 12), "relative call error", M//2)
    below(20, Q(1, 24), "final stopping error")
    check(2*Q(22, 7) < Q(8, 3)**2, "sqrt(2 pi) < e")
    check((S+1)**2+2 < M, "unit interval lower bound for Phi(-8192)")
    # |q-L| <= (S+1) sqrt(2L) and |sqrt(2q)-sqrt(2L)| <= 2(S+1).
    below(4*(S+1), Q(1, 2), "q between L/2 and 2L")
    check(2*(S+1) < 20000, "square root difference")
    check(S*20000+M+2 <= 64*ell, "call numerator at most 2 H")
    check(S+1 < 64*ell, "d2 <= -N since N^2 >= N + S + 1")
    # Use exp(10 eps) >= 1+10 eps. Divide both margins by eps.
    check(9-10*Q(1,100) > 0, "lower boundary comparison")
    check(7-20*Q(1,100) > 0, "upper boundary comparison")
    check(Q(M,2)-Q(1,10)>0, "strict continuation at x0")
    print("PASS  Lemma 2, occupation bounds, call error and boundary comparisons, exact")

    below(4*R*R, Q(1, 2), "comparison time in the real interval")
    check(S > R+1 and R > 5120 > 4096, "nested domains")
    check(4*R*R+3 < 2*M, "kernel multiplier")
    check(5120**2//2 + 14 < M, "Phi and phi on the large disk")
    below(10**5, 1, "complex bound for J", 3*M)
    below(4098, Q(1, 8)-Q(1, 9), "real bound for J")
    check(202 < 5000, "real part of log(2 Phi) below 10000")
    check(2*75*10000 == 60000*(100-75), "Borel-Caratheodory bound")
    check(Q(24*60000,75**4) < Q(1,20) < Q(1,2)*(4-6*Q(16,25)),
          "fourth derivative contradiction")
    check(Q(101,4096)**2+Q(202,4096) <= Q(1,20), "half-disk barrier")
    check(-Q(1,9)+Q(19,9*20) == -Q(1,180), "interpolated exponent")
    check(ell*Q(1,180) > 5002, "Cauchy upper bound below density lower bound")
    print("PASS  Proposition 3 and Lemma 4, half-disks and fourth derivative, exact")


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


def occupation_samples():
    """Compare fixed-level occupation integrals with the spatial resolvent.

    Use u = r^2 and composite Simpson quadrature up to u = 625.
    These are numerical samples at ordinary parameters, without enclosures.
    """
    n, end = 16384, 25.
    step = end/n
    errors = []
    for k, d in product((0.2, 0.75, 1.5), (0., 1., 4.)):
        def integrand(j):
            r = j*step
            if j == 0:
                return 0.
            return r*math.exp(-k*r*r)*math.erfc(((1-k)*r*r-d)/(2*r))
        approx = step/3 * (integrand(n) + math.fsum(
            (4 if j%2 else 2)*integrand(j) for j in range(1,n)))
        exact = (1-math.expm1(-k*d)/k)/(1+k)
        errors.append(abs(approx-exact))
    check(max(errors) < 1e-9, "occupation integral")
    print(f"PASS  9 occupation integrals, max absolute error {max(errors):.2g}")


if __name__ == "__main__":
    stopping_tree()
    constants()
    zero_certificate()
    kernel_samples()
    atomic_samples()
    occupation_samples()
