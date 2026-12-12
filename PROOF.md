# Why one discount is optimal

Fix a rule before observing the distribution. The [theorem](Pricing/PricingTheorem.lean) says that a deterministic rule $P=a_\ast X$ maximizes the worst-case share of monopoly revenue. We first identify the candidate discount and the distribution where equality holds. Then we show that the discount earns at least that share in every market and that no rule can guarantee more.

## A two-rate market identifies the constants

Normalize the monopoly price to 1. Consider the [two-rate family](Pricing/TwoRateMarket.lean) used in [earlier upper bounds](REFERENCES.md). For $0\le k\le 1$ and $0<u\le 1$ its survival function is

$$
S_{k,u}(x)=
\begin{cases}
e^{-kx} & 0\le x\le 1,\\
e^{-k-(x-1)/u} & x>1.
\end{cases}
$$

The hazard changes from $k$ to $b=1/u$. The revenue $xS_{k,u}(x)$ increases up to 1 and decreases thereafter. Monopoly revenue is therefore $e^{-k}$. We use $u=0$ for the distribution capped at 1, which has mass $e^{-k}$ at that point.

For $0<a\le 1$ let $B(a,k,u)$ be the expected revenue of the price $aX$ divided by $e^{-k}$. Write $d=1+a$, $v=1+aku$ and $I(q)=\int_0^1 xe^{-qx}\,dx$. Splitting the expectation at sample values $1$ and $1/a$ gives

$$
\begin{aligned}
B(a,k,u)={}&ae^k k I(dk)+ae^{-ak}\left(\frac1v+\frac{u}{v^2}\right)\\
&+ae^{-k-(1/a-1)/u}
\left(\frac1{ad}+\frac{u}{d^2}-\frac1{av}-\frac{u}{v^2}\right).
\end{aligned}
$$

At $u=0$ omit the last line. Keeping the integral in $I$ also covers $k=0$. [ExactMarketRevenue.lean](Pricing/ExactMarketRevenue.lean) connects the revenue formula to the probability model.

The seller wants to maximize over $a$, while the choice of market minimizes over $(k,u)$. An interior saddle point must satisfy $\nabla B=0$. Define $(a_\ast,k_\ast,u_\ast)$ to be the unique solution in the closed box of radius $10^{-16}$ in each coordinate about

$$
(0.76315941445533285452,\quad
 0.79581955948621351923,\quad
 0.56438234537348982499).
$$

The answer is $r_\ast=B(a_\ast,k_\ast,u_\ast)$, with approximation factor $1/r_\ast$. [SaddleTarget.lean](Pricing/SaddleTarget.lean) specifies the equations and the box. To verify the root, [StationaryCertificate.lean](Pricing/StationaryCertificate.lean) introduces $b=1/u$ and $c=1/a$, clears positive denominators in the three derivative equations, and adds $ac=1$. A Krawczyk test isolates a root of the four equations. [RootCoordinates.lean](Pricing/RootCoordinates.lean) and [RootIsUnique.lean](Pricing/RootIsUnique.lean) transfer the result to the original box. Establishing global optimality still requires both inequalities below.

## Why the discount works in every market

Throughout this part, $a=a_\ast$ and $c=1/a$. For a market with positive monopoly revenue, [MonopolyNormalization.lean](Pricing/MonopolyNormalization.lean) gives an optimal price we can use as the unit of value. Write $S$ for survival in those units and let $k=-\log S(1)$. Thus $S(1)$ is still the monopoly revenue in the new units. The zero-revenue case satisfies the guarantee directly.

### Replace the log survival curve by chords

We use the [single-crossing comparison of Allouah, Bahamou and Besbes](REFERENCES.md#comparing-the-tails-of-two-distributions) in its MHR form. Suppose first that $S(c)>0$. Draw the chords of $\log S$ over $[0,1]$ and $[1,c]$, leaving the curve unchanged above $c$. The slopes are $-k$ and $-b$ with $b=(\log S(1)-\log S(c))/(c-1)$. Concavity and optimality of price 1 imply $0\le k\le1\le b$. Indeed, to the left of 1 the chord and optimality give $xe^{-kx}\le e^{-k}$. To the right, the second chord gives $xe^{-b(x-1)}\le1$ up to $c$. Taking one-sided limits at 1 gives the stated bounds.

The chords lie below the original curve. Hence at any fixed price the sale probability weakly falls. There is also a change to the distribution of the sample. Couple the two samples by a common quantile. Samples above $c$ are unchanged, and a smaller sample below $c$ gives a lower price in $[0,1]$, where $pe^{-kp}$ is increasing. These two comparisons show that the replacement can only reduce expected revenue. It preserves monopoly revenue because it keeps $S(1)$ unchanged. If $S(c)=0$, the same comparison with the market capped at 1 suffices. See the [quantile argument](Pricing/QuantileReduction.lean) and [both cases of the reduction](Pricing/PublicReduction.lean).

For $S(c)>0$ let $S_0=S_{k,1/b}$. Beyond $c$, the ratio $S/S_0$ is nonincreasing by concavity of $\log S$. It equals 1 at $c$. We can use this ratio as the survival function of a cap $Z\ge c$, allowing $Z=\infty$. If $Y$ has survival $S_0$ and is independent of $Z$, the modified valuation has the law of $\min(Y,Z)$. The sample and the buyer each get an independent copy of this pair. [CensorLaw.lean](Pricing/CensorLaw.lean) constructs the cap law and [CutLimit.lean](Pricing/CutLimit.lean) handles the limiting comparison.

### Exchange the sample cap and the buyer cap

Put $h(p)=pS_0(p)$ and $R_0=\mathbb E[h(aY)]$. For a threshold $z\ge c$ define

$$
J(z)=\mathbb E[(h(az)-h(aY))\mathbf 1_{\{Y>z\}}],
\qquad
T(z)=\mathbb E[h(aY)\mathbf 1_{\{Y>z/a\}}].
$$

Capping the sample alone gains $J(z)\ge0$ because $az\ge1$ and $h$ decreases beyond 1. Capping the buyer can instead eliminate high-price sales. To see the net effect, fix two cap values $z\le w$. Add expected revenues for the two assignments of these caps to sample and buyer, then subtract $2R_0$.

* When $aw\le z$, neither assignment eliminates a sale through the buyer's cap. The gain is $J(z)+J(w)$. Equality belongs in this case because a buyer accepts a price equal to her value.
* When $aw>z$, the smaller sample cap gains $J(z)$. In the reversed assignment the buyer's cap eliminates precisely the sales from $Y>z/a$. The net change is $J(z)-T(z)$.

The two assignments have the same weight under independent identically distributed caps. To bound their average, let $j=e^{2k}J$ and $t=e^{2k}T$. Integrating over the exponential tail gives

$$
\begin{aligned}
j(z)&=e^{b(2-dz)}\left(\frac{a^2z}{d}-\frac{a}{bd^2}\right),\\
t(z)&=e^{b(2-(1+1/a)z)}\left(\frac{z}{d}+\frac{a}{bd^2}\right).
\end{aligned}
$$

Both expressions vanish at infinity. For finite $z\ge c$, $t$ decreases and $j/t$ increases. Once $j(z)\ge t(z)$, any distribution of caps above $z$ can only improve revenue. The [pairwise comparison](Pricing/CensorComparison.lean), [gain and loss formulas](Pricing/CensorGainLoss.lean) and [threshold bounds](Pricing/CensorThreshold.lean) make these comparisons precise.

### Bound the loss from all cap distributions

As in [the earlier tail recursion](REFERENCES.md#comparing-the-tails-of-two-distributions), adjacent thresholds differ by a factor of $1/a$. Here the variable we optimize over at each step is the probability that a cap falls in the interval between those thresholds.

Write $L(s)\le0$ for a lower bound on the change in revenue multiplied by $e^{2k}$ when all caps are at least $s$. Suppose the cap distribution puts probability $p$ in $[s,s/a]$. Two caps in this interval always satisfy the first case above. For a pair split across the two intervals use the second case as a lower bound. For two caps above $s/a$ use the bound $L(s/a)$. For a lower cap $z$ in the first interval the relevant difference is $j(z)-(1-p)t(z)$. Since $j/t$ increases and $t$ decreases, this difference is bounded below by $\min\{0,j(s)-(1-p)t(s)\}$. Weighting the three events by their probabilities yields

$$
p\min\{0,j(s)-(1-p)t(s)\}+(1-p)^2L(s/a).
$$

Where the minimum picks zero, the expression is at least $L(s/a)$. In the other case it is a quadratic in $p$. Minimizing that quadratic over $p\ge0$ gives a valid bound for every $p\in[0,1]$. With $\ell=L(s/a)$ and $[x]_+=\max(x,0)$, we may take

$$
L(s)=\ell-\frac{[t(s)-j(s)+2\ell]_+^2}{4(t(s)+\ell)}.
$$

For our discount, $j\ge t$ at $c/a^2$ for every $b\ge1$. We start there with zero and apply the formula at $c/a$ and $c$. The first step yields $L(c/a)\ge-t(c/a)/4$, so the second denominator is positive as well. For $u\le0.601$ the comparison $j(c)\ge t(c)$ already holds and we may use $L(c)=0$ directly. See [LayerStep.lean](Pricing/LayerStep.lean) and [TwoLayers.lean](Pricing/TwoLayers.lean).

### Prove the minimum on the whole parameter square

After dividing by monopoly revenue the required bound is

$$
B(a_\ast,k,u)+e^{-k}L(c)\ge r_\ast,\qquad 0\le k,u\le1.
$$

Here the capped market $u=0$ uses the zero correction. [ScalarCriterion.lean](Pricing/ScalarCriterion.lean) explains how this inequality implies the original guarantee.

The point of equality needs special care. On $[0.70,0.90]\times[0.50,0.60]$ the correction is zero. [CentralTable.lean](Pricing/CentralTable.lean) certifies the curvature bounds needed for convexity along each line from $(k_\ast,u_\ast)$ to a point of this rectangle. The directional derivative at the starting point is exactly zero. Convexity therefore proves the inequality even arbitrarily close to equality.

Outside this rectangle the proof has room for strict estimates. [SmallTail.lean](Pricing/SmallTail.lean) covers $u\le1/24$ and [LowRateMarket.lean](Pricing/LowRateMarket.lean) covers small $k$. On the remaining rectangles, interval bounds control the value at the center and the change across the entire rectangle, including the possible loss from caps. [MarketDomains.lean](Pricing/MarketDomains.lean) requires both halves of every subdivision. [MarketProof.lean](Pricing/MarketProof.lean) combines the bounds on the closed square.

## Why a different pricing rule cannot do better

Take $F_\ast$ to be the continuous two-rate market at $(k_\ast,u_\ast)$. First consider a price $mX$ with fixed $m\ge0$. For $m\le1/5$, the revenue is at most $m\mathbb E[X]$. Here $e^{k_\ast}\mathbb E[X]\le e^{k_\ast}+u_\ast<3$ by integrating the tail above 1 and using the root box. The revenue share is therefore at most $3/5$. For $1/5\le m\le1$ the derivative of the revenue share has a positive denominator. Its numerator is positive up to $0.71$, nonincreasing on $[0.71,0.82]$ with a zero at $a_\ast$, and negative from $0.82$ to 1. Thus $a_\ast$ maximizes revenue on this interval. See [SmallDiscount.lean](Pricing/SmallDiscount.lean) and [DiscountOptimal.lean](Pricing/DiscountOptimal.lean).

For $m>1$, write $S$ and $\lambda$ for survival and hazard in this market and $R(m)$ for revenue at multiplier $m$. A change of variables gives

$$
R(1/m)-R(m)=\frac1m\int_0^\infty xS(x/m)S(x)
\bigl[\lambda(x)-\lambda(x/m)\bigr]\,dx\ge0.
$$

The inequality follows from the increasing hazard. [ReciprocalPrice.lean](Pricing/ReciprocalPrice.lean) proves the comparison. A [scale-invariant rule](ScaleInvariant.lean) is a random multiplier, so its revenue is an average of revenues bounded by $r_\ast O(F_\ast)$. This proves the matching bound for that class.

Finally, a general rule may use the absolute sample value. We adapt the [log-scale averaging argument of Hartline, Johnsen and Li](REFERENCES.md#scale-invariance-and-the-revelation-gap). Suppose it guarantees a share $r$ on every market. Put $O=O(F_\ast)$ and let $\mu_t$ be the distribution of the price divided by the sample when the sample equals $e^t$. For a base sample $s>0$, define

$$
f(t,s)=\int (sm)S(sm)\,d\mu_t(m).
$$

For fixed $t$ this is the payoff from using the same multiplier distribution at every sample. Thus $\mathbb E_s f(t,s)\le r_\ast O$. In the market scaled by $e^t$, the rule observes $e^ts$. Expressing revenue in the original units gives $\mathbb E_s f(t+\log s,s)\ge rO$.

Integrate the latter inequality over $[-A,A]$. For $|\log s|\le n$ the shifted interval lies in $[-A-n,A+n]$. For the remaining samples use $0\le f\le O$. After dividing by $2AO$ we get

$$
r\le(1+n/A)r_\ast+\Pr(|\log s|>n).
$$

First let $A$ grow with $n$ fixed. Then let $n$ tend to infinity. The base sample is positive and finite almost surely, so $r\le r_\ast$. [ScaleAverage.lean](Pricing/ScaleAverage.lean) proves the integral estimate and [UnrestrictedBound.lean](Pricing/UnrestrictedBound.lean) applies it to the price kernel. Together with the attainable discount, this proves [both exact factors](Pricing/PublicAnswer.lean).
