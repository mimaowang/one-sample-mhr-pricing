# Optimal posted pricing from one sample under monotone hazard rates

**Han Wu** · [Lean proof](Pricing/PublicAnswer.lean) · [Mathematical argument](PROOF.md) · [Verification](#how-to-check-the-proof)

A seller observes one independent sample from the unknown distribution of a buyer's value. If the distribution has a monotone hazard rate (MHR), the seller can guarantee **about 64.7216% of monopoly revenue** by posting a price of **about 0.76316 times the sample**. Monopoly revenue is the expected revenue from the best fixed price a seller could choose if the distribution were known. No posted-price rule based on one sample can guarantee a larger share across all MHR distributions, even if the seller can choose a different lottery over prices for each sample.

[Allouah, Bahamou and Besbes](https://doi.org/10.1287/opre.2021.2200) placed the optimal share between 64.4% and 64.8%. Their [Table 5](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=2) reports a multiplier of 0.76 for the lower bound and a distribution with two hazard rates for the upper bound. We identify a member of that family for which the revenue-maximizing multiplier also solves the worst-case problem. It earns at least as large a share of monopoly revenue on every other MHR distribution as it does on this one. We then show that no posted-price rule can guarantee more, even if it only has to handle rescaled copies of this one distribution.

This settles the [truthful pricing question in Jason Hartline's EconCSBench problem](https://github.com/aieconcs/econcs-bench/blob/main/revelation-gap-mhr-pricing/PROBLEM.md#research-goal). The benchmark asks for the reciprocal of the guaranteed share, an approximation factor of about **1.545078727886**. The broader question compares this factor with the best one achievable when the buyer can take a strategic action, such as submitting a bid. The strategic factor remains undetermined here, and so does the ratio of the two factors, known as the revelation gap.

## What the guarantee means

If the sample is 100, the rule quotes a price of about 76.32. A buyer with a value of 70 walks away. The guarantee concerns expected revenue over independent draws of the sample and the buyer's value. It holds separately for each distribution in the class.

Let $X$ and $V$ be independent draws from the same unknown distribution $F$ on the nonnegative real line. The seller observes $X$ and draws a price $P$ from a distribution $K(X,\cdot)$. The buyer purchases when $V\ge P$, including at equality. We assume that the survival function $S_F(p)=\Pr(V\ge p)$ is log-concave and that monopoly revenue is finite. This definition of MHR allows a point mass at the top of the support.

Write $O(F)$ for monopoly revenue and $R(K,F)$ for the expected revenue of the pricing rule. Since the buyer's value is independent of the sample and the seller's randomization, a price $p$ produces expected revenue $pS_F(p)$. Thus

$$
O(F)=\sup_{p\ge 0}pS_F(p),\qquad
R(K,F)=\mathbb E[P S_F(P)].
$$

Let $\mathcal F_+$ denote the MHR distributions with $0<O(F)<\infty$. The seller chooses a single measurable rule $K$ that assigns a distribution over nonnegative prices to each sample. The largest worst-case share the seller can guarantee is

$$
\max_K \inf_{F\in\mathcal F_+}\frac{R(K,F)}{O(F)}
=r_\ast \approx 0.647216211026488.
$$

The maximum is attained by $P=a_\ast X$, where $a_\ast\approx 0.763159414455333$. The [exact constants](Pricing/SaddleTarget.lean) come from the unique solution of three equations in a specified box. The decimals above are rounded. Lean proves the following strict bounds in [`explicit_bounds`](Pricing/ExactPrice.lean).

| Quantity | Lower bound | Upper bound |
| --- | ---: | ---: |
| Price multiplier $a_\ast$ | 0.763159414455332 | 0.763159414455334 |
| Revenue share $r_\ast$ | 0.6472162110264 | 0.6472162110266 |
| Approximation factor $1/r_\ast$ | 1.545078727885 | 1.545078727887 |

## Why the bounds meet

The distribution that gives equality has monopoly price 1. Its hazard rate is about 0.796 below 1 and about 1.772 above 1. Among prices of the form $aX$, the seller earns the most on this distribution at $a=a_\ast$. Randomizing the multiplier averages the revenues from fixed multipliers, so it cannot improve on this choice.

It remains to show that $a_\ast X$ earns at least the same share on every MHR distribution. Take any distribution with positive monopoly revenue and use its monopoly price as the unit of value. Replacing two portions of the log survival curve by straight lines preserves monopoly revenue and can only lower the revenue of our rule. We can generate the resulting value by drawing from a distribution with two hazard rates and capping the draw at an independent random threshold. If the original survival probability is already zero at $1/a_\ast$, a single cap at the monopoly price suffices.

The sample and the buyer's value each have their own independent cap. A low cap on the buyer's value can rule out a sale. The same cap on the sample can bring an overpriced offer closer to the monopoly price. To compare these effects, we hold the two cap values fixed and exchange their roles. If the higher cap on the sample keeps the offer at or below the lower cap on the buyer, neither assignment costs a sale. Otherwise, the loss in one assignment can be compared directly with the gain in the other.

This comparison lets us bound the loss without specifying the distribution of caps. We split the possible cap values into intervals and minimize a quadratic in the probability of landing in each interval. After two steps the bound covers every distribution of caps at or above $1/a_\ast$. Near the two hazard rates that give equality, the comparison shows that capping cannot lower expected revenue at all. Here the revenue share is convex along each line from the candidate minimum, so the zero derivative at that point proves the exact bound. Elsewhere, interval arithmetic bounds the possible loss and shows that the remaining revenue still covers the guarantee.

One distribution alone cannot rule out a better guarantee for a seller who may use the absolute size of the sample. The constant price 1, for instance, earns full monopoly revenue on the two-rate distribution above. But if we multiply every value by a positive number, the monopoly price changes by the same factor. A single rule must perform well at every scale. Averaging its revenue over an expanding interval of log scales reduces the comparison to random multipliers, with an error that tends to zero. The [proof guide](PROOF.md) gives the calculation and links each step to its Lean proof.

## How to check the proof

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). From the root of this repository, run

```sh
lake exe cache get
lake build
```

The toolchain is Lean 4.36.0. The [manifest](lake-manifest.json) pins the dependencies. The first build downloads mathlib's cache and checks the interval calculations in Lean. If memory is limited, set `LEAN_NUM_THREADS` to `2` before building.

[`Pricing/PublicAnswer.lean`](Pricing/PublicAnswer.lean) imports [EconCSLib's definitions](https://github.com/gametheoryinlean/EconCSLib/blob/50ce658e1eee1931350e7b8595312f76ef2487c9/EconCSLib/OpenProblem/New/RevelationGapMHRPricing/Supporting.lean#L415-L435) and proves both statements below.

```lean
theorem truthful_factor_answer : TruthfulMHRFactorQuestion optimalFactor
theorem unrestricted_factor_answer :
    IsTightFactor (FamilyUnrestrictedTruthfulGuarantee mhrFamily) optimalFactor
```

The first statement concerns the benchmark's scale-invariant rules. For example, doubling the sample under such a rule has the same effect on the price distribution as doubling every price in the original lottery. The second allows any measurable choice of a price distribution on the nonnegative real line. In [PricingTheorem.lean](Pricing/PricingTheorem.lean), `posted_frontier` shows that both classes attain the optimal factor itself.

The build prints the axioms of the final theorems. Each uses only `propext`, `Classical.choice` and `Quot.sound`. EconCSLib includes a placeholder for the [broader question](https://github.com/gametheoryinlean/EconCSLib/blob/50ce658e1eee1931350e7b8595312f76ef2487c9/EconCSLib/OpenProblem/New/RevelationGapMHRPricing/Problem.lean#L320-L345), which may produce a warning during the build. A proof that relied on that placeholder would list `sorryAx` among its axioms. The [verification guide](VERIFY.md) explains how to replay the proof in an empty environment and run the optional numerical checks.

## References and attribution

[Prior work and software](REFERENCES.md) identifies the earlier pricing bounds, the two-rate construction, the scale-averaging argument and the formal libraries used here. OpenAI Codex assisted with the mathematical derivation, numerical experiments and Lean proofs.

To cite this work, use [Han Wu, *Optimal posted pricing from one sample under monotone hazard rates* (2026)](CITATION.cff). The code and documentation are available under the [Apache License 2.0](LICENSE).
