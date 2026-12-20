# Mathematical review notes

**v0.2.0 · 20 December 2026** · [Manuscript](american-put.pdf) · [Source](american-put.tex) · [Checks](check_american_put.py)

These AI-assisted notes record the calculations behind the revised draft and identify assumptions worth challenging. Independent human review is still needed. Equation and proposition numbers refer to the accompanying PDF.

## What depends on what

| Claim | Required arguments | Most useful challenge |
| --- | --- | --- |
| One finite example | Lemma 2, Proposition 3 and Lemma 4, pp. 3–8 | Find a stopping rule missed by the uniform estimate or a gap in the complex bound for a rough payoff. |
| Every positive maturity at the same extremely small ratio | The finite result plus Section 4 and Appendix A, pp. 8–12 | Check the analytic extension, especially the jump and inversion in (14). |
| Further implications below | Separate arguments using the indicated results | Check the additional steps independently. They play no role in the proof of either claim. |

### Changes since [v0.1.0](https://github.com/k-farrell/research/tree/v0.1.0/american-put-verification)

The finite example now follows Proposition 3 on page 8. The new figure plots the explicit cost proxy, and the table on page 7 maps the domains of the complex argument. Section 3.1 treats the generalized payoffs of [Christensen, Kallsen and Lenga, (3.5)–(3.8)](https://arxiv.org/pdf/2002.05571#page=19). Section 4 states the propagation result separately, and Appendix A expands the estimates at the moving endpoint and in the function space. The economic upper bound now appears on page 3.

## 1. Stopping cost and strict continuation

With log inverse spot $x=\log(K/S)$ the time change gives drift $m=1-k$, variance rate 2 and discount rate $k$. The discounted European put is a bounded martingale up to expiry. Optional sampling and put–call parity give, for each bounded stopping rule,

$$
1-e^{-kt}+P(t,x)-\mathbb E_x[e^{-k\tau}g(X_\tau)]
=\mathbb E_x[1-e^{-k\tau}+e^{-k\tau}B(t-\tau,X_\tau)].
$$

Taking the infimum yields (4). The identity $A-g=B-kD$ explains why beating the cost of immediate exercise proves strict continuation. One hitting rule gives an upper bound on the infimum. The lower bound must cover every stopping rule.

The term $\log\Phi(s)$ comes from minimizing the approximate cost $M+y+\Phi(s)e^{-y}$ with respect to a stopping level $L+y$. Three estimates make that heuristic testable.

- **Relative error in (7).** Even at $s=-8192$, integration over a unit interval gives $\Phi(s)\ge e^{-M/2}$. The absolute error $20L^{-1/6}$ gives the required relative error since $20e^{M/2}\le L^{1/42}$.
- **A capped hitting rule.** There is no overshoot, and $\mathbb E\tau\le d/m$. The drift correction is at most $2ML^{-3}$ and the contribution from late hits is at most $2Me^{M/2}L^{-1/3}$. Both are below $\delta$.
- **All competing rules.** For $\mathbb E\tau\le4M$, discarding only the positive part of the tangent on the bad event costs at most $10M(1+M)L^{-1/3}+\sqrt{80}\,M L^{-1/6}$. This uses Cauchy–Schwarz and $\mathbb E W_\tau^2=\mathbb E\tau$. The stopping rule may depend on the path. Longer expected waits are excluded by the first cost alone.

## 2. Why the complex bound matters

For functions the expiry condition gives pointwise domination. For a measure, first divide the measure in (3.6) of Christensen, Kallsen and Lenga by its Gaussian reference density and by the strike, then reflect and shift log spot. This conversion preserves atoms. At the strike, equality guarantees one finite Gaussian integral. Test positive-time coverage against a nonnegative continuous function of compact support. For small times the adjoint Gaussian convolution converges to the test function, with its tails dominated by that finite kernel up to a constant. This yields $\mu\ge g(y)\,dy$ as measures.

Dividing the price of this excess by $k$ gives a nonnegative function $H$ bounded by $2L$ on the real test interval. Dividing the entire payoff price by $k$ would give a bound of order $e^L$, too large for the argument.

For complex $w$ the quadratic coefficient of the log modulus of the Gaussian kernel is $-\operatorname{Re}(1/w)/4$. In (10) the linear term is unchanged. The ratio to the real kernel at $w_\ast=(\operatorname{Re}(1/w))^{-1}$ is independent of terminal spot. On the chosen disk $w_\ast$ stays in the real test interval. For holomorphy, the single kernel at the largest real test time supplies an integrable majorant up to a constant. For the sharper magnitude estimate, use the kernel at $w_\ast$ itself.

Real approximation alone gives no bound on the derivative of the error. The primitive $J$ on p. 7 instead has the exact derivative $J'=\Phi F'-\varphi$. The ellipse has minor semiaxis greater than 128. The three-circles weight is about 0.04508422 and the resulting exponent is about −0.01593331, below $-2/189$. Cauchy's estimate on the unit circle around a zero of $\Phi$ inside radius 100 would give $|J'(\zeta)|<e^{-5001}$, whereas the exact identity gives $|J'(\zeta)|=|\varphi(\zeta)|>e^{-5001}$.

## 3. Extending the result beyond the original horizon

A candidate payoff could initially be integrable only for short horizons. At $x=0$ its Gaussian integral is a Laplace transform of a positive measure in $y^2$. At a putative positive abscissa of convergence, the Taylor expansion of the analytic continuation toward smaller real arguments has nonnegative integrated terms. Monotone convergence would extend finiteness past the abscissa. Only after this step does the draft propagate equality in time and space. It does not extend the coverage assumption to longer horizons.

[Peskir, §2, (2.7) and (2.18)](https://personalpages.manchester.ac.uk/staff/goran.peskir/american.pdf#page=3) gives smooth fit and the early exercise premium formula. [Chen and Chadam, Remark 2.2 and the following paragraph](https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf#page=7) treat positive-time smoothness at zero dividends. The [Reddel, Sukkar and Shublaq manuscript](https://github.com/alexreddel/american-put-transcendence/blob/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a/paper/american-put-transcendence.tex) describes another route to analyticity under “Inputs from the formalisation”. We did not compile that project. Smoothness alone does not give the analyticity needed here.

**Lemma 5 is the main request for specialist review.** Please check each of the following.

1. At fixed $v=t-s$ the change of variables makes $q_t=O(v^{-1})$ for a $C^1$ perturbation. Does the factor $v$ in the exponent give a uniform, integrable derivative bound in the stated Banach space?
2. Approaching from $x=b(t)+h$ with $h>0$ gives a singular contribution of $-1/2$. Moving it to the other side of the smooth-fit identity gives the diagonal $+k/2$ in (14). Does the one-sided limiting calculation justify this sign and coefficient?
3. Does $u(\alpha)=0$ eliminate the endpoint contribution when differentiating the linear integral operator? The draft uses bounded $b''$ away from zero to obtain a weighted operator norm $O(N^{-1/2})$.
4. The implicit solution agrees with the real time change for small real parameters. For complex parameters the final premium integral uses that implicit solution directly. Is the sector bound for the normal distribution function uniform near the endpoint?

### The strike test

[The experiment](explore_monotonicity.py) uses normalized spot and strike 1, volatility $\sqrt{2}$ and rate $k=0.75$. On each lattice it subtracts the European put computed by backward induction from the American put computed on the very same nodes. It then applies the Section 4 transform at $p=i/8$ for $i=1,\ldots,8$. For each order $j$ the table shows the minimum of the $8-j$ available values of $(-1)^j\Delta_{1/8}^j\mathcal L$ without division by powers of the step.

| Steps | Order 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 512 | .054825 | .015679 | .008375 | .007478 | .010925 | .027360 | .134121 | 2.196543 |
| 1024 | .054752 | .015669 | .008371 | .007481 | .010926 | .027324 | .134499 | 2.199199 |
| 2048 | .054714 | .015663 | .008371 | .007479 | .010934 | .027291 | .134543 | 2.201086 |

A rigorous negative difference for the continuous model would contradict the positive-measure formula. These approximations have no error enclosures. All the sampled signs agree with the necessary condition. This leaves complete monotonicity, and representation itself, undecided.

## 4. Further deductions outside the manuscript

These proposed consequences concern ordinary payoff functions. Each needs separate review.

### An error bound on the long window

For $S_\ast=K e^{M-L}$ and $v_s=2t(s)/\sigma^2$, the argument of Proposition 3 would also imply

$$
\sup_{|s|\le8192}|E_f(v_s,S_\ast)-V(v_s,S_\ast)|>KkL^{-1/8}
$$

for any finite-price $f\ge G$ at expiry on a horizon containing the window. Otherwise $0\le H\le t(s)+L^{-1/8}<2L$ and the real error in (11) at most doubles. Then $\max |J|$ on the real segment is at most $6L^{-1/8}\le L^{-1/9}$, leaving the contradiction unchanged. This very small bound does not transfer to short maturities by analytic continuation.

### Strict overpayment with coverage everywhere

Assume the full Theorem 1 and a finite-price European payoff covering immediate exercise at every time and spot. Its normalized value $Y$ satisfies $Y\ge A$ by optional sampling, as in [Christensen, Kallsen and Lenga, Proposition 2.2](https://arxiv.org/pdf/2002.05571#page=6).

Suppose equality holds at a strict continuation point $(t_0,x_0)$. In a small closed rectangle inside continuation with top time $t_0$, stop at exit from its spatial interval or at a small elapsed time $u$, whichever comes first. Both discounted values are martingales until then, the American one by its continuation equation. Their nonnegative stopped difference has mean zero. Conditional on survival, Brownian motion with drift has support throughout the open interval, so continuity gives equality on the interior slice at $t_0-u$. Varying $u$ gives an open rectangle of equality.

For $0<t<t_0$ both prices are real analytic in continuation by Lemma 5 and Gaussian domination using integrability at $t_0$. Connectedness propagates equality throughout that region. Restricting to horizon $t_0/2$ contradicts Theorem 1. This would give strict overpayment for each covering payoff separately, without a uniform lower bound at any chosen point.

## 5. What the code adds

The [seven checks](check_american_put.py) run without constructing the extremely large $L$ or the extremely small $r$. In particular, the script tests sufficient inequalities in $\log L$ with rational arithmetic. A separate Rouché calculation uses 40 terms plus a geometric tail. On a circle of radius 0.01 centered at $1.916+2.816i$, the linear term of $2\Phi$ exceeds 0.0319 in magnitude and the constant plus the Taylor remainder is bounded by 0.0154. This gives an alternative route to the zero used in Lemma 4.

The finite tree tests a discrete identity. The three floating-point groups test a kernel formula, an atomic measure example and the jump on a synthetic smooth curve. They do not simulate the proposed counterexample or validate the free-boundary argument. See the [reproduction instructions](README.md#reproduce-the-checks) for commands and limitations.

### Results for this revision

All seven groups passed normally and with Python optimization enabled. The largest sampled kernel error was about $3.1\times10^{-15}$ relative. The right and left jump estimates at offset $10^{-8}$ were $-0.499999989$ and $+0.500000000$. A separate Tectonic 0.17.0 build reproduced the 12-page PDF byte for byte. The manifest covers the LaTeX, PDF and both Python files.
