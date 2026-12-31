# A Counterexample to European Representation of the American Put

**v0.3.0 · 31 December 2026 · Theorem 1 verified in Lean 4 · Independent human review pending**

[Read the paper](american-put-verification/american-put.pdf) · [Formal theorem](american-put-verification/lean/PutVerification/Stock.lean#L152) · [Reproduce the proof](american-put-verification/lean/README.md#reproduce-the-proof) · [Review notes](american-put-verification/REVIEW.md)

Can a single payment based on the final stock price cover immediate exercise at every date and stock price, yet match the American put’s value wherever waiting is strictly better?

**No, in an explicit range of the dividend-free Black–Scholes model.** For any positive strike and maturity, if $r>0$, $\sigma>0$ and

$$
\log\!\left(\frac{\sigma^2}{2r}\right)\geq\exp(10^{12}),
$$

no measurable terminal payoff with finite prices has both properties. The same obstruction holds for positive measures, including atoms. The condition requires an extremely small interest rate relative to variance. The case $2r/\sigma^2=0.75$ remains open. The result concerns exact equality and allows close approximations.

## Two steps in the proof

1. **A finite counterexample.** Sections 2–3 fix one stock price and vary the time to expiry. Positivity forces a complex approximation that is incompatible with a zero of the normal distribution function. Lean checks the finite example separately for [function payoffs](american-put-verification/lean/PutVerification/Stock.lean#L145) and [positive measures](american-put-verification/lean/PutVerification/Expiry.lean#L78).
2. **Every positive maturity.** Section 4 shows that initial equality at and above the strike forces equality throughout strict continuation at all maturities. This implication holds for any positive rate ratio. Applying it to the finite example gives Theorem 1.

## Changes since [v0.2.0](https://github.com/k-farrell/research/releases/tag/v0.2.0)

The statement and threshold are unchanged. The [revised paper](american-put-verification/american-put.tex) follows the [Lean proof](american-put-verification/lean/README.md) through the stopping estimate, the complex argument and the extension across maturities. Appendix A uses regularity results from [Reddel, Sukkar and Shublaq](https://github.com/alexreddel/american-put-transcendence/tree/3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a). Appendix B connects the results to the Lean declarations.

Generative AI contributed to the original argument, manuscript, formalization and checks. Independent review of the financial definitions and the written mathematics is welcome. Please [open an issue](https://github.com/k-farrell/research/issues/new) with a page, equation or Lean declaration and your reasoning.
