# Mathematical review notes

**v0.3.0 · 31 December 2026** · [Manuscript](american-put.pdf) · [Source](american-put.tex) · [Proof guide](lean/README.md) · [Checks](check_american_put.py)

The headline claim is [`PutVerification.theorem_one`](lean/PutVerification/Stock.lean#L152). The [proof files at revision 7f2b71e](https://github.com/k-farrell/research/tree/7f2b71e6411ae2234c2af0a18ff7e742f9faf815/american-put-verification/lean) establish the result stated in v0.2.0. The revised paper now follows that argument. These AI-assisted notes describe what to check when comparing the formal statements to the financial question. Independent human review is pending.

## 1. What is being represented?

| Paper | Definition to inspect | Review question |
| --- | --- | --- |
| Stock dynamics and exercise, p. 1 | [`Market`](lean/PutVerification/Brownian.lean) and [the stopping supremum](https://github.com/alexreddel/american-put-transcendence/blob/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a/AmericanPut/Stochastic/Bridge.lean) | Do the natural filtration, time bound and discount agree with the problem? |
| Equation (1), p. 1 | [`StockRepresentation`](lean/PutVerification/Stock.lean) | Does the same measurable payoff cover exercise at all stock prices and times, including expiry, with equality in strict continuation? |
| Positive measures, p. 6 | [`Represents`](lean/PutVerification/Finite.lean) | Can the candidate have atoms or infinite prices outside continuation? Is integrability explicit wherever equality is required? |
| Price normalization, pp. 3 and 6 | [`normalize_representation`](lean/PutVerification/Stock.lean) | Does the law of the terminal log inverse spot give the density with drift $1-k$, variance rate 2 and discount rate $k$? |

The formal theorem quantifies over a probability space equipped with a jointly measurable Brownian motion, as in the manuscript. [`Market.same_stopping`](lean/PutVerification/Brownian.lean) transfers the value from a continuous version via the common limit of Bermudan prices. This step matters because path continuity in the input holds almost surely.

## 2. Where the proof could be misunderstood

**Stopping cost, pp. 3–6.** Figure 1 motivates the logarithm. The proof uses equation (5) and monotonicity of the boundary to compare the cost with occupation integrals at two fixed levels. The lower bracket uses the call at $t-H$, the upper bracket the call at $t+H$. This locates the boundary at $t$ and puts $x_0$ strictly in continuation. [`Model.estimate`](lean/PutVerification/Stopping.lean) is instantiated for the Brownian value by [`Market.model`](lean/PutVerification/Brownian.lean).

**Expiry, pp. 6–7.** A measure has no required pointwise value at expiry. Integration over compact sets, with an off-neighborhood bound from a single finite price, gives [`expiry_dominance`](lean/PutVerification/Expiry.lean). The ordinary put measure can then be split off, leaving a positive excess.

**Complex analysis, pp. 7–9.** The [kernel comparison](lean/PutVerification/Kernel.lean) keeps the Gaussian integrable after extending time to a complex disk. A primitive avoids differentiating approximation errors on the real interval. The [half-disk argument](lean/PutVerification/Barrier.lean) makes the residual uniformly small on radius 101. A unit circle around a [zero inside radius 100](lean/PutVerification/Zero.lean) then gives the contradiction. The auxiliary Python zero calculation uses a different method.

**Maturity extension, pp. 9–11.** The candidate may initially have finite prices only on a short horizon. [`positive_transform_continuation`](lean/PutVerification/Laplace.lean) uses positivity of the integrated Taylor coefficients to rule out a finite obstruction. [`agreement_all`](lean/PutVerification/Theorem.lean) extends equality in time above the strike and then in space at each maturity. It makes no assertion of coverage outside continuation beyond the original horizon.

**Appendix A.** Time analyticity uses the [regularity library by Reddel, Sukkar and Shublaq](https://github.com/alexreddel/american-put-transcendence/tree/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a). Spatial analyticity follows from the [complex normal CDF bounds](lean/PutVerification/Strip.lean) and [holomorphic integration](lean/PutVerification/Moving.lean). The former jump calculation in [v0.2.0](https://github.com/k-farrell/research/releases/tag/v0.2.0) plays no role here. Separate analyticity suffices.

**Checks.** [The script](lean/verify.sh) checks axiom dependencies for 26 declarations and replays each of the 27 local proof modules with Lean’s kernel. All seven [supplementary Python groups](check_american_put.py) passed with and without optimization. The largest relative error among 36 sampled complex kernels was about $3.1\times10^{-15}$. The largest absolute error in nine numerical occupation integrals was about $5.4\times10^{-13}$. These sample errors are observations on the build machine.

## 3. The strike test

[The experiment](explore_monotonicity.py) uses normalized spot and strike 1, volatility $\sqrt{2}$ and rate $k=0.75$. On each lattice it subtracts the European put computed by backward induction from the American put computed on the very same nodes. It then applies the Section 4 transform at $p=i/8$ for $i=1,\ldots,8$. For each order $j$ the table shows the minimum of the $8-j$ available values of $(-1)^j\Delta_{1/8}^j\mathcal L$ without division by powers of the step.

| Steps | Order 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 512 | .054825 | .015679 | .008375 | .007478 | .010925 | .027360 | .134121 | 2.196543 |
| 1024 | .054752 | .015669 | .008371 | .007481 | .010926 | .027324 | .134499 | 2.199199 |
| 2048 | .054714 | .015663 | .008371 | .007479 | .010934 | .027291 | .134543 | 2.201086 |

A rigorous negative difference for the continuous model would contradict the positive-measure formula. These approximations have no error enclosures. All the sampled signs agree with the necessary condition. This leaves complete monotonicity, and representation itself, undecided.

## 4. Further deductions outside the manuscript

These proposed consequences concern ordinary payoff functions. Neither is a conclusion of the Lean project. Each needs separate review.

### An error bound on the long window

For $S_\ast=K e^{M-L}$ and $v_s=2t(s)/\sigma^2$, the argument of Proposition 3 would also imply

$$
\sup_{|s|\le8192}|E_f(v_s,S_\ast)-V(v_s,S_\ast)|>KkL^{-1/8}
$$

for any finite-price $f\ge G$ at expiry on a horizon containing the window. Otherwise $0\le H\le t(s)+L^{-1/8}<2L$ and the real error in (11) at most doubles. Then $\max |J|$ on the real segment is at most $6L^{-1/8}\le L^{-1/9}$, leaving the contradiction unchanged. This very small bound does not transfer to short maturities by analytic continuation.

### Strict overpayment with coverage everywhere

Assume the full Theorem 1 and a finite-price European payoff covering immediate exercise at every time and spot. Its normalized value $Y$ satisfies $Y\ge A$ by optional sampling, as in [Christensen, Kallsen and Lenga, Proposition 2.2](https://arxiv.org/pdf/2002.05571#page=6).

Suppose equality holds at a strict continuation point $(t_0,x_0)$. In a small closed rectangle inside continuation with top time $t_0$, stop at exit from its spatial interval or at a small elapsed time $u$, whichever comes first. Both discounted values are martingales until then, the American one by its continuation equation. Their nonnegative stopped difference has mean zero. Conditional on survival, Brownian motion with drift has support throughout the open interval, so continuity gives equality on the interior slice at $t_0-u$. Varying $u$ gives an open rectangle of equality.

For each time in the rectangle, spatial analyticity extends equality to the full continuation slice. In particular this gives equality at every $x\le0$ for an open time interval. At each such $x$, time analyticity extends equality to $0<t<t_0$ by Lemma 5 and Gaussian domination using integrability at $t_0$. Spatial analyticity then gives equality on each continuation slice for those times. Restricting to horizon $t_0/2$ contradicts Theorem 1. This would give strict overpayment for each covering payoff separately, without a uniform lower bound at any chosen point.
