# Can a single European payoff represent an American put?

**Draft for mathematical review · 17 December 2026**

[Read the paper (PDF)](american-put-verification/american-put.pdf) · [Review notes](american-put-verification/REVIEW.md) · [LaTeX source](american-put-verification/american-put.tex) · [Reproduce the checks](american-put-verification/README.md#reproduce-the-checks)

An American put lets its holder sell a stock at a fixed price before or at expiry. Could a single payment based only on the final stock price cover immediate exercise at every date and stock price, while matching the American put’s value exactly wherever waiting is better?

The [manuscript](american-put-verification/american-put.pdf) proposes a counterexample in the Black–Scholes model without dividends. It uses an extremely small positive interest rate relative to variance. The question remains open for ordinary market parameters. The argument concerns exact representation and does not rule out close approximations or dynamic hedging.

## Where to start

- **The finite example** in Sections 2–3 stands on its own. Lemma 2 estimates the cost of stopping, and Proposition 3 uses that estimate to rule out a matching payoff on a finite interval.
- **The extension to every positive maturity** at the same extreme parameter ratio relies on an additional argument. See Section 4 and Lemma 5 in Appendix A, especially equation (14).

Generative AI developed the proposed argument and drafted the manuscript. **Independent mathematical verification is still needed.** The [Python checks](american-put-verification/check_american_put.py) test selected calculations and examples. They do not establish the theorem.

To review one step, [open an issue](https://github.com/k-farrell/research/issues/new) with the page, lemma or equation number and your reasoning. Corrections, counterexamples and relevant references are welcome.
