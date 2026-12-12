# Prior work and software

## Where the earlier bounds came from

Peerapong Dhangwatnotai, Tim Roughgarden and Qiqi Yan studied the revenue available from a single sample in [*Revenue maximization with a single sample*](https://doi.org/10.1016/j.geb.2014.03.011) (2015). Zhiyi Huang, Yishay Mansour and Tim Roughgarden then studied fixed discounts for MHR distributions in [*Making the Most of Your Samples*](https://doi.org/10.1137/16M1065719) (2018). [Theorem 5.2 of the journal version](https://www.timroughgarden.org/papers/few.pdf#page=16) gives a guarantee of 0.589 for the price $0.85X$.

The closest comparison is Amine Allouah, Achraf Bahamou and Omar Besbes, [*Pricing with Samples*](https://doi.org/10.1287/opre.2021.2200), *Operations Research* 70(2), 1088–1104 (2022). For a single sample, [Table 5 of the electronic companion](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=2) reports the following MHR results, rounded as in the table.

| Multiplier | Guaranteed revenue share | Upper bound | Parameters of the upper-bound distribution |
| ---: | ---: | ---: | --- |
| 0.76 | 64.4% | 64.8% | Infinite support, $q_0=0.450$ and $q_1=0.077$ |

The [proof of Proposition 5](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=15) explains the distribution used for the upper bound. In the MHR case, write $q_0=S(1)$ and $q_1=S(2)$. Their parameters correspond to the two hazard rates in [our proof](PROOF.md) by

$$
k=-\log q_0,\qquad 1/u=-\log(q_1/q_0).
$$

The distribution at which our bounds meet has $q_0\approx 0.45121129$ and $q_1\approx 0.07671423$. These are close to the parameters in Table 5. Optimizing the multiplier on a distribution in this family gives an upper bound on what a fixed multiplier can guarantee across all markets. To obtain equality, we also have to show that the maximizing multiplier earns at least that share on every MHR distribution. The [comparison of the two caps](PROOF.md#exchange-the-sample-cap-and-the-buyer-cap) supplies the bound on the remaining tail that makes this possible.

An earlier two-author manuscript by Amine Allouah and Omar Besbes, [*Sample-Based Optimal Pricing*](https://www.researchgate.net/publication/331898966_Sample-Based_Optimal_Pricing) (July 9, 2019), already gives this family in equation (9) and Proposition 5. Its Table 1 lists a 63.5% lower bound. We use the updated figures from the three-author journal article throughout the README.

## Comparing the tails of two distributions

The [proof of Lemma 2](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=10) in the same electronic companion gives the single-crossing comparison for survival functions. It credits Barlow and Proschan (1975, Chapter 4, Theorem 2.18) in the MHR case. [Propositions D-4 and D-6](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=13) split the sample range at the monopoly price and at that price divided by the discount, then use a recursion over geometrically spaced thresholds. Allouah, Bahamou and Besbes also apply the comparison on two adjacent intervals in [*Optimal Pricing with a Single Point*, Lemma 1](https://arxiv.org/pdf/2103.05611#page=17), where the seller has information about the probability of a sale at a historical price.

The monotonicity of a ratio of survival functions characterizes the hazard rate order. See Moshe Shaked and J. George Shanthikumar, [*Stochastic Orders*, Section 1.B](https://link.springer.com/chapter/10.1007/978-0-387-34675-5_1). Since taking an independent minimum multiplies survival probabilities, we can represent the tail beyond the second chord by an independent random cap. We compare the revenue from the two ways of assigning a pair of caps to the sample and the buyer. In the resulting recursion, the variable to optimize is the probability that a cap falls between successive thresholds. At the proposed discount, [two steps](PROOF.md#bound-the-loss-from-all-cap-distributions) suffice for every cap distribution allowed by the reduction.

## Scale invariance and the revelation gap

The [proof of Proposition 1 in the electronic companion](https://pubsonline.informs.org/doi/suppl/10.1287/opre.2021.2200/suppl_file/opre.2021.2200.sm1.pdf#page=4) uses a limit of rescaled pricing rules at the origin. Jason Hartline, Aleck Johnsen and Yingkai Li use averaging over the logarithm of scale in their two-agent auction analysis, [*Scale-robust Auctions*, Theorem 1 and Appendix A, Step 2](https://arxiv.org/html/2510.21231v2#A1). Jason Hartline's survey [*Robustness in Mechanism Design*, Section 6.4 and Theorem 6.8](https://arxiv.org/html/2610.01805v2#S6.SS4) discusses scale invariance for one-sample pricing and reports the interval $[0.644,0.648]$. Here [a finite-interval estimate](Pricing/ScaleAverage.lean) applied to scaled copies of a single market proves the upper bound for arbitrary measurable pricing rules, including those with no limit at zero.

Yiding Feng, Jason D. Hartline and Yingkai Li relate truthful sample pricing to mechanisms that let the buyer take a strategic action in [*Revelation Gap for Pricing from Samples*, Section 7](https://arxiv.org/pdf/2102.13496#page=30) (2021). Their factor interval $[1.543,1.575]$ appears in [Jason Hartline's question on EconCSBench](https://github.com/aieconcs/econcs-bench/blob/main/revelation-gap-mhr-pricing/PROBLEM.md#research-goal). The interval reflects earlier bounds. The exact reciprocal of the revenue share proved here answers the truthful part of that question.

Two nearby models change the comparison. Zhihao Gavin Tang, Yixin Tao and Shixin Wang study what the seller can learn from a buyer who knows the distribution in [*Pricing with an Informed Buyer*](https://arxiv.org/abs/2602.18038). Pieter Kleer, Johan van Leeuwaarden and Daan Noordenbos use mean valuation as the benchmark in [*Personalised versus Posted Pricing from Samples*, Section 1.1](https://arxiv.org/html/2609.28181#S1.SS1). The benchmark here is the revenue from the best fixed price when the seller knows the distribution.

## Formal statement and proof tools

Xiaohui Bei and Jiajun Ma's [EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/50ce658e1eee1931350e7b8595312f76ef2487c9) supplies the market model, mechanism classes and target predicates. The [MHR formalization](https://github.com/gametheoryinlean/EconCSLib/pull/63) was contributed by [hhh1234-ggg](https://github.com/hhh1234-ggg). [TruthfulMHRTarget.lean](TruthfulMHRTarget.lean) specializes the [unrestricted guarantee and inclusion lemma](https://github.com/gametheoryinlean/EconCSLib/blob/50ce658e1eee1931350e7b8595312f76ef2487c9/EconCSLib/OpenProblem/New/RevelationGapMHRPricing/Supporting.lean#L164-L174) to the MHR family. See [NOTICE](NOTICE) for attribution.

The proof uses Leonardo de Moura and Sebastian Ullrich's [Lean 4](https://doi.org/10.1007/978-3-030-79876-5_37) and the mathlib Community's [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824). Alejandro Radisic's [*LeanCert*](https://github.com/alerad/leancert/tree/fe6aa4903b16e9b27209deac8a64302abd62e030) supplies interval arithmetic and the [verified Krawczyk test](https://github.com/alerad/leancert/blob/fe6aa4903b16e9b27209deac8a64302abd62e030/LeanCert/Validity/Krawczyk.lean) used to isolate the root. The underlying method is due to [R. Krawczyk (1969)](https://doi.org/10.1007/BF02234767). The [manifest](lake-manifest.json) gives the exact software revisions.

The optional numerical checks use [Arb in FLINT](https://flintlib.org/doc/arb.html) through [python-flint](https://python-flint.readthedocs.io/) and [mpmath](https://mpmath.org/).
