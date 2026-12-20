"""Exploratory strike test, Section 4. Python 3.9+, standard library.

Normalized strike and spot are 1. In each Cox-Ross-Rubinstein tree
subtract a European put on the same tree to reduce lattice bias.
No error enclosures or claims about continuous-time derivatives.
"""
from math import exp, expm1, pi, sqrt


def premium(t, n, k):
    dt = t / n
    dx = sqrt(2 * dt)
    prob = expm1(k * dt + dx) / expm1(2 * dx)
    if not 0 < prob < 1:
        raise ValueError("Invalid risk-neutral probability")
    up = exp(-k * dt) * prob
    down = exp(-k * dt) * (1 - prob)
    payoff = [max(0., -expm1(j * dx)) for j in range(-n, n + 1)]
    american = payoff[::2]
    european = american.copy()
    for i in range(n - 1, -1, -1):
        for j in range(i + 1):
            wait = down * american[j] + up * american[j + 1]
            american[j] = max(wait, payoff[n - i + 2*j])
            european[j] = down * european[j] + up * european[j + 1]
    return american[0] - european[0]


def transform(p, n, k=0.75):
    t = 1 / (4*p)
    gamma = (1+k)**2 / 4
    return sqrt(pi/p) * exp(gamma*t) * premium(t, n, k)


def differences(values):
    """Successive unscaled (-1)^j Delta^j on an equally spaced grid."""
    while values:
        yield values
        values = [a - b for a, b in zip(values, values[1:])]


if __name__ == "__main__":
    print("k=0.75, p=i/8 for i=1,...,8. No discretization error bounds.")
    for steps in (512, 1024, 2048):
        sample = [transform(i/8, steps) for i in range(1, 9)]
        print(f"{steps} steps, transformed premiums", *(f"{a:.9g}" for a in sample))
        print("minima, orders 0 to 7", *(f"{min(row):.9g}" for row in differences(sample)))
