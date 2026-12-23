# Can a single European payoff represent an American put?

**Draft for mathematical review · v0.2.0 · 20 December 2026**

[Read the paper (PDF)](american-put-verification/american-put.pdf) · [Review notes](american-put-verification/REVIEW.md) · [LaTeX source](american-put-verification/american-put.tex) · [Reproduce the checks](american-put-verification/README.md#reproduce-the-checks)

An American put lets its holder sell a stock at a fixed price before or at expiry. Could a single payment based only on the final stock price cover immediate exercise at every date and stock price, while matching the American put’s value exactly wherever waiting is better?

The [manuscript](american-put-verification/american-put.pdf) proposes a counterexample in the Black–Scholes model without dividends. It uses an extremely small positive interest rate relative to variance. The question remains open for ordinary market parameters. The argument concerns exact representation and does not rule out close approximations or dynamic hedging.

[**Lean proof of Theorem 1**](american-put-verification/lean/README.md) · [Formal statement](american-put-verification/lean/PutVerification/Stock.lean) · [Verification script](american-put-verification/lean/verify.sh)

The Lean proof covers the explicit finite counterexample and the extension to all positive maturities under the stated rate condition. It uses alternative arguments for several steps, including the analyticity needed for Section 4. The separate derivation in Appendix A remains open for review.

## Changes since [v0.1.0](https://github.com/k-farrell/research/releases/tag/v0.1.0)

The draft now treats positive payoff measures, including atoms. Figure 1 explains the stopping estimate. Section 4 separates a general result about equality across maturities from the extreme-rate example. A new [numerical experiment](american-put-verification/REVIEW.md#the-strike-test) found no sign violation at $k=0.75$ on its finite grid. That case remains open.

## Where to start

- **The finite example** in Sections 2–3 stands on its own. Lemma 2 estimates the cost of stopping, and Proposition 3 uses that estimate to rule out a matching payoff on a finite interval.
- **The extension to every positive maturity** at the same extreme parameter ratio relies on an additional argument. See Section 4 and Lemma 5 in Appendix A, especially equation (14).

Generative AI developed the proposed argument and drafted the manuscript. **Independent mathematical verification is still needed.** The [Python checks](american-put-verification/check_american_put.py) test selected calculations and examples. They do not establish the theorem.

To review one step, [open an issue](https://github.com/k-farrell/research/issues/new) with the page, lemma or equation number and your reasoning. Corrections, counterexamples and relevant references are welcome.
