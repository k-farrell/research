# A Lean proof of the American put counterexample

[`PutVerification.theorem_one`](PutVerification/Stock.lean) proves both nonexistence claims in Theorem 1 of [the v0.3.0 manuscript](../american-put.tex). In the Black–Scholes model with no dividends, fix positive strike $K$, maturity $T$, rate $r$ and volatility $\sigma$. Write $k=2r/\sigma^2$. If

$$
\log(1/k) \geq \exp(10^{12}),
$$

no single terminal payoff can cover immediate exercise everywhere and match the American price wherever waiting is strictly better. This holds for measurable payoff functions with finite prices and for positive measures, including atoms. The result concerns exact representation. The case $k=0.75$ remains open.

The v0.3.0 paper follows the formal argument, including the stopping estimate and the two analyticity steps. The proof files are unchanged from [revision 7f2b71e](https://github.com/k-farrell/research/tree/7f2b71e6411ae2234c2af0a18ff7e742f9faf815/american-put-verification/lean), which proved the result stated in v0.2.0. Independent review of the correspondence between the definitions and the financial question is welcome.

## Where to start

| Result | Lean declaration |
| --- | --- |
| Fixed finite interval at a single log spot | [`finite_window`](PutVerification/Payoffs.lean) |
| Explicit counterexample for a stock payoff | [`finite_counterexample_stock`](PutVerification/Stock.lean) |
| Explicit counterexample for a positive measure | [`finite_counterexample_measure`](PutVerification/Expiry.lean) |
| Finiteness at every spot and maturity for any $k>0$ under the initial equality hypothesis | [`all_prices_finite`](PutVerification/Propagation.lean) |
| Propagation of equality to all of strict continuation | [`agreement_all`](PutVerification/Theorem.lean) |
| All positive strikes and maturities at the stated threshold | [`theorem_one`](PutVerification/Stock.lean) |

The [explicit parameters](PutVerification/Finite.lean) are $K=1$, $\sigma=\sqrt{2}$, $L=\exp(10^{12})$, $r=\exp(-L)$ and $T=2L$. Lean uses exact real numbers throughout. The finite proof does not depend on the extension to all maturities.

## Reproduce the proof

Use Git, a POSIX shell and [Elan](https://github.com/leanprover/elan) with `lean` and `lake` on the path. From this directory run

```sh
lake exe cache get
./verify.sh
```

The first command downloads precompiled mathlib files. The [toolchain](lean-toolchain) pins Lean 4.36.0 and the [manifest](lake-manifest.json) locks the dependencies. Keep the manifest when reproducing the check. The first build also compiles the imported American put library. Allow several gigabytes of disk space.

[`verify.sh`](verify.sh) builds the library, runs [the axiom audit](Audit.lean) and replays each local proof module with Lean’s `leanchecker` in a separate process. The audit prints the three headline statements and checks 26 declarations, including both finite examples and the main theorem. It expects exactly `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof using `sorry` would introduce `sorryAx` and fail the audit. Replay checks local declarations against their imports using Lean’s own kernel.

To inspect the statements and axiom reports again after building, run `lake env lean Audit.lean`. To inspect the definitions in the editor, open [Stock.lean](PutVerification/Stock.lean), [Finite.lean](PutVerification/Finite.lean) and [Brownian.lean](PutVerification/Brownian.lean).

## What the statement means

* **Brownian model.** [`Market`](PutVerification/Brownian.lean) takes a probability space and a jointly measurable real Brownian motion with almost surely continuous paths. The theorem is universal over these inputs. The library defines the [American price](https://github.com/alexreddel/american-put-transcendence/blob/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a/AmericanPut/Stochastic/Bridge.lean) as a supremum over stopping times bounded by maturity in the natural filtration. We transfer boundary properties from a continuous version by proving equality of the stopping values through convergent Bermudan prices.
* **Functions.** [`StockRepresentation`](PutVerification/Stock.lean) takes a measurable real function of the terminal stock price. Only positive stock prices are used. At expiry the function must dominate the put payoff. For positive remaining time its discounted expectation must be finite, cover exercise and match the American value in strict continuation. The Gaussian law of the terminal stock establishes the price and integrability identities used by `normalize_representation`.
* **Measures.** [`Represents`](PutVerification/Finite.lean) uses $x=\log(K/S)$, $t=\sigma^2v/2$ and prices divided by $K$. A candidate is any positive Borel measure on the real line. At positive times coverage is required whenever the [kernel](PutVerification/Kernel.lean) is integrable. A nonintegrable positive kernel has infinite price, which is allowed outside strict continuation. Matching explicitly requires integrability. No density, finite total mass or expiry domination is assumed for the measure.
* **Propagation.** [`MatchesAboveStrike`](PutVerification/Propagation.lean) only requires finite prices and equality for $x\leq0$ and $0<t<U$. For this step there is no small-rate condition. Equality extends to strict continuation for all positive maturities. The conclusion makes no claim about coverage beyond $U$.

## How the proof relates to the manuscript

1. **Stopping estimate.** [Pricing](PutVerification/Pricing.lean) and [Brownian](PutVerification/Brownian.lean) connect the early exercise premium formula and exercise boundary to the stopping supremum. [Occupation](PutVerification/Occupation.lean), [Scale](PutVerification/Scale.lean), [Call](PutVerification/Call.lean) and [Stopping](PutVerification/Stopping.lean) compare the moving exercise level with two fixed levels. This proves the estimate and strict continuation in Lemma 2 using the occupation integral in equation (5).
2. **Positive excess.** [ExpiryKernel](PutVerification/ExpiryKernel.lean) and [Expiry](PutVerification/Expiry.lean) recover domination of the ordinary put measure from positive-time coverage. The proof integrates over compact sets and controls contributions outside a neighborhood using one finite price. [Payoffs](PutVerification/Payoffs.lean) splits off the ordinary put measure.
3. **Complex obstruction.** [Kernel](PutVerification/Kernel.lean), [Window](PutVerification/Window.lean), [Holomorphic](PutVerification/Holomorphic.lean) and [Approximation](PutVerification/Approximation.lean) yield the incompatible bounds in equation (11). [Gaussian](PutVerification/Gaussian.lean) and [Zero](PutVerification/Zero.lean) locate a zero inside radius 100 using a fourth derivative and Borel–Carathéodory. [Barrier](PutVerification/Barrier.lean) uses the maximum principle on two half-disks of radius 4096. [Obstruction](PutVerification/Obstruction.lean), [Contradiction](PutVerification/Contradiction.lean) and [Normal](PutVerification/Normal.lean) obtain the derivative contradiction for the normal CDF.
4. **All maturities.** [Laplace](PutVerification/Laplace.lean) proves the positive-transform continuation argument. [Transform](PutVerification/Transform.lean) and [Propagation](PutVerification/Propagation.lean) establish finiteness everywhere and propagate equality in time. [Strip](PutVerification/Strip.lean), [Moving](PutVerification/Moving.lean) and [Theorem](PutVerification/Theorem.lean) prove spatial analyticity and extend equality across the continuation interval at each maturity. Only separate analyticity in time and space is needed.

The formalization uses the [Lean project by Alex Reddel, Anthony Sukkar and Zachariah Shublaq](https://github.com/alexreddel/american-put-transcendence/tree/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a) for the Brownian stopping problem, early exercise premium formula, boundary theory and time analyticity. In particular, [`Market.time_analytic`](PutVerification/Brownian.lean) applies their regularity results. Appendix A of v0.3.0 uses those results for time analyticity. The former implicit-function argument and jump calculation in [v0.2.0](https://github.com/k-farrell/research/blob/v0.2.0/american-put-verification/american-put.tex) are outside this formal proof.

This Lean code was developed with AI assistance. Reports about the mathematical statement, the proof or reproducibility are welcome through [GitHub Issues](https://github.com/k-farrell/research/issues).
