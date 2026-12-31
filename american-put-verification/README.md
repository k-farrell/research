# A Counterexample to European Representation of the American Put

**v0.3.0 · 31 December 2026 · Theorem 1 verified in Lean 4 · Independent human review pending**

[Paper](american-put.pdf) · [LaTeX](american-put.tex) · [Lean proof](lean/README.md) · [Review notes](REVIEW.md) · [Python checks](check_american_put.py)

A single European payoff must cover the amount available from immediate exercise at every date and stock price. Can it also match the American put’s value wherever waiting is strictly better? In the dividend-free Black–Scholes model, Theorem 1 rules this out for any positive strike and maturity when $\log(\sigma^2/(2r))\geq\exp(10^{12})$, with $r,\sigma>0$. The theorem includes positive payoff measures, even with atoms. It leaves open the case $2r/\sigma^2=0.75$.

## Reading the proof

- **Pages 1–2** define representation and give the threshold.
- **Pages 3–6** derive Lemma 2 by bounding the occupation integral on either side of the exercise boundary.
- **Pages 6–9** recover the positive excess measure and prove the obstruction at one stock price. The finite example on page 9 has $K=1$, $\sigma=\sqrt{2}$, $L=\exp(10^{12})$, $r=e^{-L}$ and $T=2L$.
- **Pages 9–11** propagate equality to every positive maturity. Appendix A uses the formal boundary theory of Reddel, Sukkar and Shublaq and gives the spatial analyticity argument.
- **Page 12** maps the results to the Lean declarations and records the scope of the verification. References are on page 13.

## Reproduce the checks

For the formal proof use [the Lean instructions](lean/README.md#reproduce-the-proof). The proof sources match [revision 7f2b71e](https://github.com/k-farrell/research/tree/7f2b71e6411ae2234c2af0a18ff7e742f9faf815/american-put-verification/lean). The project pins Lean 4.36.0 and the library revisions.

```sh
cd lean
lake exe cache get
./verify.sh
```

The verification script builds the project, checks the axiom reports for 26 declarations and replays all 27 local proof modules using Lean’s kernel. The two finite examples and [the main theorem](lean/PutVerification/Stock.lean#L152) depend only on propositional extensionality, classical choice and quotient soundness.

### Supplementary calculations

From the directory containing this README, run the following with Python 3.9 or newer and the standard library.

```sh
python3 check_american_put.py
python3 explore_monotonicity.py
```

The first script prints seven `PASS` lines. It uses transcribed constants and does not read the LaTeX.

| Group | Scope |
| --- | --- |
| Stopping tree | Equation (4) on a tree with 677 stopping rules at each of three starting prices |
| Stopping comparisons | Rational inequalities for Lemma 2, including the call estimate and both boundary comparisons |
| Complex bounds | Rational inequalities for the fourth derivative, half-disks and Cauchy estimate |
| Normal CDF zero | A separate rational series and Rouché calculation locating a zero within 0.01 of $1.916+2.816i$ |
| Complex kernel | Equation (10) at 36 sample points |
| Payoff measures | Reference-density conversion and the expiry limit for two atoms |
| Occupation integral | Numerical quadrature against the closed expression at nine parameter pairs |

The first four groups use exact arithmetic. The last three use floating point. The second script runs the [exploratory strike test](REVIEW.md#3-the-strike-test). Its finite grid has no error enclosures for the continuous problem.

## Rebuild the paper

The bibliography and TikZ figure are embedded. With Tectonic 0.17.0 installed, run

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1798675200 tectonic --outdir build american-put.tex
cmp american-put.pdf build/american-put.pdf
```

The first build may download TeX resources. An exact match produces no output from `cmp`. Different TeX or font versions may change the bytes. Check the package files with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

## Review and disclosure

Generative AI contributed to the argument, manuscript, Lean formalization, numerical experiments and review. The verification applies to the statements encoded in Lean. Independent review of their correspondence with the financial question and the printed derivations is welcome. Please [open an issue](https://github.com/k-farrell/research/issues/new) with the relevant page, equation or declaration.
