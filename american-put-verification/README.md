# Can a single European payoff represent an American put?

**Proposed counterexample · 17 December 2026 · Open for mathematical review**

[Read the paper](american-put.pdf) · [LaTeX source](american-put.tex) · [Review notes](REVIEW.md) · [Python checks](check_american_put.py)

An American put lets you sell a stock at a fixed strike before or at expiry. Suppose you replace it with one payment based only on the final stock price. Can the replacement cover immediate exercise at every price and date and match the put's value exactly wherever waiting is strictly better?

The draft proposes a negative answer to the **universal** question in the Black–Scholes model without dividends. It allows any measurable terminal payoff with finite prices. The direct example uses a positive interest rate extraordinarily close to zero and an extraordinarily long but finite horizon. It holds the stock price fixed and varies the time left to expiry.

The reported model, GPT-6.3 Astra (OpenAI), developed the proposed argument, drafted the manuscript and assisted with the checks and review. **Independent human verification is still needed.** The checks cover selected calculations. They do not establish the theorem.

## Two claims to review

1. **A finite counterexample.** Sections 2–3 use $K=1$, $\sigma=\sqrt{2}$, $L=\exp(10^{12})$, $r=e^{-L}$ and $T=2L$ as an explicit instance. Lemma 2 places the entire test interval in strict continuation. Proposition 3 argues that no single payoff covering the put at expiry can match the American price throughout that interval. This part uses no exercise-boundary regularity.
2. **An extension to all positive maturities.** Theorem 1 proposes the conclusion for any positive strike and maturity whenever $k=2r/\sigma^2$ satisfies $\log(1/k)\ge\exp(10^{12})$. This additional claim depends on Section 4 and Lemma 5 in Appendix A.

The condition is sufficient. No sharp threshold is proposed. The argument leaves open the $k=0.75$ example in [Christensen, Kallsen and Lenga (2022), Sections 4–5](https://arxiv.org/pdf/2002.05571#page=38). It concerns exact representation. Accurate approximations, dynamic hedges and path-dependent payments lie outside the claim.

## Where scrutiny would help

- **Optimal stopping, pp. 3–4.** Does the lower bound in Lemma 2 hold uniformly over all stopping rules, including those correlated with the discarded tail?
- **Complex analysis, pp. 4–6.** Do both estimates in (11) follow for an arbitrary measurable payoff, and does the interpolation argument control the derivative at a complex zero?
- **Free boundaries, pp. 7–8.** Does the derivative in (14) have diagonal coefficient $+k/2$? Does the implicit function argument work in the stated function space?

Please open a GitHub issue with the relevant equation and your reasoning, a correction, or a reference. Reports checking just one step are welcome. The [review notes](REVIEW.md) give intermediate calculations and separate the additional deductions from the manuscript.

## Reproduce the checks

From this directory, run Python 3.9 or newer. The script uses only the standard library.

```sh
python3 check_american_put.py
```

Expect six `PASS` lines and exit status zero. The first four groups use rational arithmetic. The last two use floating point.

| Group | What is checked |
| --- | --- |
| Stopping tree | The discrete analogue of (4) for 677 stopping rules at each of three starting prices |
| Stopping estimates | Sufficient inequalities for both tails, the relative call error and strict continuation in Lemma 2 |
| Complex bounds | Selected disk, ellipse, interpolation and Cauchy inequalities for Proposition 3 and Lemma 4 |
| Zero of the normal distribution function | A separate series and Rouché argument locating a zero within 0.01 of $1.916+2.816i$ |
| Complex kernel | The modulus identity (10) at 36 sample points |
| One-sided jumps | The jump signs in (14) on a synthetic smooth curve |

The script uses transcribed constants and does not read the LaTeX. To detect changes to the circulated source, PDF or checker, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. A matching checksum confirms file identity only.

## Rebuild the paper

The bibliography is embedded. With Tectonic installed, build into a separate directory to keep the supplied PDF intact. The first build may download TeX resources.

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1797508800 tectonic --outdir build american-put.tex
cmp american-put.pdf build/american-put.pdf
```

The supplied PDF was built with Tectonic 0.17.0 and the timestamp above. An identical build produces no output from `cmp`. Other TeX or font versions can change the bytes. If they differ, compare the rendered pages, equation numbering and reference links.
