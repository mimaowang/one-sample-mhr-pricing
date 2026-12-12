# Why one discount is optimal

The sample $X$ and the buyer's value are independent draws from an unknown distribution $F$ on the nonnegative real line with log-concave survival and finite monopoly revenue. Write $O(F)$ for its monopoly revenue, as in the [pricing model](README.md#what-the-guarantee-means). The [theorem](Pricing/PricingTheorem.lean) gives a multiplier $a_\ast$ and a share $r_\ast$ such that the price $a_\ast X$ earns at least $r_\ast O(F)$ in expectation for every such distribution. Conversely, for any posted-price rule based on $X$, even a randomized one, the infimum of its revenue share over markets with $O(F)>0$ is at most $r_\ast$.

The same distribution helps prove both statements. It is a worst case for the proposed multiplier, and the proposed multiplier earns as much on it as any other multiplier. To handle rules that also use the absolute size of the sample, we will need all rescalings of this distribution.

## A two-rate market identifies the constants

Normalize the monopoly price to 1. Consider the [two-rate family](Pricing/TwoRateMarket.lean) used in [earlier upper bounds](REFERENCES.md). For $0\le k\le 1$ and $0<u\le 1$ its survival function on the nonnegative real line is

```math
S_{k,u}(x)=
\begin{cases}
e^{-kx} & 0\le x\le 1,\\[2pt]
e^{-k-(x-1)/u} & x>1.
\end{cases}
```

The hazard changes from $k$ to $b=1/u$. Since $k\le1\le b$, the revenue $xS_{k,u}(x)$ increases up to 1 and decreases thereafter. Monopoly revenue is therefore $e^{-k}$. We use $u=0$ for the distribution capped at 1, which has mass $e^{-k}$ at that point.

For $0<a\le 1$ let $B(a,k,u)$ be the expected revenue of the price $aX$ divided by $e^{-k}$. Write $d=1+a$, $v=1+aku$ and $`I(q)=\int_0^1 xe^{-qx}\,\mathrm{d}x`$. The sample density changes at 1, while the price $aX$ crosses 1 when the sample reaches $1/a$. Splitting the expectation at those two sample values gives

```math
\begin{aligned}
B(a,k,u)={}&ae^k k I(dk)+ae^{-ak}\left(\frac1v+\frac{u}{v^2}\right)\\[2pt]
&+ae^{-k-(1/a-1)/u}
\left(\frac1{ad}+\frac{u}{d^2}-\frac1{av}-\frac{u}{v^2}\right).
\end{aligned}
```

At $u=0$ omit the last line. The contribution from the atom at 1 is then $ae^{-ak}$ after normalization. Keeping the integral in $I$ also covers $k=0$. [ExactMarketRevenue.lean](Pricing/ExactMarketRevenue.lean) and [CappedPrice.lean](Pricing/CappedPrice.lean) derive the two formulas from the probability model.

We seek a multiplier $a$ that maximizes the share for a given market and a pair $(k,u)$ that minimizes it for that same multiplier. An interior saddle point must satisfy $\nabla B=0$. Define $(a_\ast,k_\ast,u_\ast)$ to be the unique solution in the closed box of radius $10^{-16}$ in each coordinate around $(a_0,k_0,u_0)$, where

```math
\begin{aligned}
a_0&=0.76315941445533285452,\\[2pt]
k_0&=0.79581955948621351923,\\[2pt]
u_0&=0.56438234537348982499.
\end{aligned}
```

The answer is $r_\ast=B(a_\ast,k_\ast,u_\ast)$, with approximation factor $1/r_\ast$. [SaddleTarget.lean](Pricing/SaddleTarget.lean) specifies the equations and the box. To verify the root, [StationaryCertificate.lean](Pricing/StationaryCertificate.lean) introduces $b=1/u$ and $c=1/a$, clears positive denominators in the three derivative equations, and adds $ac=1$. A Krawczyk test isolates a root of the four equations. [RootCoordinates.lean](Pricing/RootCoordinates.lean) and [RootIsUnique.lean](Pricing/RootIsUnique.lean) transfer the result to the original box. The stationary equations identify a candidate. The next two sections prove the guarantee over all MHR markets and the matching upper bound over all posted prices.

## Why the discount works in every market

Throughout this part, $a=a_\ast$ and $c=1/a$. Every MHR market with positive monopoly revenue [has an optimal price](Pricing/MonopolyNormalization.lean). Use that price as the unit of value. Write $S$ for survival in those units and let $k=-\log S(1)$. Monopoly revenue in these units is $S(1)=e^{-k}$. The zero-revenue case satisfies the guarantee directly.

### Replace the log survival curve by chords

We use the [single-crossing comparison of Allouah, Bahamou and Besbes](REFERENCES.md#comparing-the-tails-of-two-distributions) in its MHR form. Suppose first that $S(c)>0$. Replace $\log S$ by its chords on $[0,1]$ and $[1,c]$, leaving it unchanged above $c$. The first chord has slope $-k$ and the second has slope $-b$, where $b=(\log S(1)-\log S(c))/(c-1)$.

Both chords lie below the original curve by concavity. Since price 1 maximizes revenue, $xS(x)\le S(1)=e^{-k}$. Substituting the lower bounds on survival from the chords and dividing by $S(1)$ gives $xe^{-k(x-1)}\le 1$ for $0<x<1$ and $xe^{-b(x-1)}\le 1$ for $1<x\le c$. Take logarithms and divide by $x-1$. The divisor is negative on the left of 1 and positive on the right, so

$$
k\le\frac{\log x}{x-1}\quad\text{for }x\in(0,1),\qquad
b\ge\frac{\log x}{x-1}\quad\text{for }x\in(1,c].
$$

Both quotients tend to 1 as $x$ approaches 1. Since $S(1)\le1$, we obtain $0\le k\le1\le b$. [MarketShape.lean](Pricing/MarketShape.lean) gives the two one-sided arguments.

Replacing the buyer's survival curve by the two chords in log scale can only lower the sale probability at each fixed price. To see what happens when we also change the sample distribution, couple the old and new samples by using the same quantile. Samples above $c$ are unchanged. At smaller samples the replacement can only lower the quoted price, and both prices lie in $[0,1]$. On that interval the new revenue curve $pe^{-kp}$ is increasing because $k\le1$. Thus changing the sample can only lower revenue further. Monopoly revenue stays the same because the replacement preserves $S(1)$.

If $S(c)=0$, the sample is already below $c$ almost surely. We can use the first chord alone and cap the resulting distribution at 1. The same [quantile comparison](Pricing/QuantileReduction.lean) applies, and the resulting market is the case $u=0$ above. [PublicReduction.lean](Pricing/PublicReduction.lean) proves both reductions.

When $S(c)>0$, let $S_0=S_{k,1/b}$. Beyond $c$ the ratio $S/S_0$ starts at 1 and is nonincreasing, since the slope of $\log S$ beyond $c$ cannot exceed the slope of the second chord. We can therefore use the ratio as the survival function of a random cap $Z\ge c$, allowing $Z=\infty$. For a draw $Y$ with survival $S_0$ independent of $Z$, the survival of $\min(Y,Z)$ is the product of their survival functions. It agrees with the two chords in log scale up to $c$ and with $S$ above $c$. The sample and the buyer each get an independent copy of this pair.

The Lean proof first [constructs the cap law](Pricing/CensorLaw.lean) after imposing a finite upper cutoff on the original distribution. Once the cutoff exceeds a given sample and its discounted price, the conditional revenue for that sample agrees with its untruncated value. [CutLimit.lean](Pricing/CutLimit.lean) passes the uniform bound to the limit, including when the distribution has an atom.

### Exchange the sample cap and the buyer cap

Put $h(p)=pS_0(p)$ and $R_0=\mathbb E[h(aY)]$, the revenue before either draw is capped. For a threshold $z\ge c$ define

```math
\begin{aligned}
J(z)&=\mathbb E\bigl[(h(az)-h(aY))\mathbf 1_{Y>z}\bigr],\\[2pt]
T(z)&=\mathbb E\bigl[h(aY)\mathbf 1_{Y>z/a}\bigr].
\end{aligned}
```

Capping the sample alone gains $J(z)\ge0$. Whenever the cap binds, it lowers the offer from $aY$ to $az$, and $h$ decreases on this range because $aY>az\ge1$. Capping the buyer alone costs $T(z)$, the revenue from offers strictly above $z$.

Now fix two cap values $z\le w$. Add expected revenues for the two assignments of these caps to sample and buyer, then subtract $2R_0$. With the smaller cap on the sample, the offer cannot exceed $az\le w$, so this assignment always contributes a gain of $J(z)$. The other assignment depends on the size of $aw$.

* If $aw\le z$, the buyer's cap never prevents a sale. The combined gain is $J(z)+J(w)$. Equality belongs in this case because the buyer accepts an offer equal to the capped value.
* If $aw>z$, the reversed assignment loses all sales from $Y>z/a$. For $Y\le z/a<w$, the sample cap leaves the offer unchanged. The combined change is therefore $J(z)-T(z)$.

Because the caps are independent draws from the same law, the expected change in revenue is half the expected sum over the two assignments. Write $j=e^{2k}J$ and $t=e^{2k}T$ to remove a common factor from the tail integrals. Integrating over the exponential tail gives

```math
\begin{aligned}
j(z)&=e^{b(2-dz)}\left(\frac{a^2z}{d}-\frac{a}{bd^2}\right),\\[2pt]
t(z)&=e^{b(2-(1+1/a)z)}\left(\frac{z}{d}+\frac{a}{bd^2}\right).
\end{aligned}
```

Both expressions vanish at infinity. For finite $z\ge c$, $t$ decreases and $j/t$ increases. Once $j(z)\ge t(z)$, both cases give a nonnegative combined change for any pair of caps at least $z$. Thus capping cannot reduce expected revenue for any law supported on that range. See the [pairwise comparison](Pricing/CensorComparison.lean), [gain and loss formulas](Pricing/CensorGainLoss.lean) and [threshold bounds](Pricing/CensorThreshold.lean).

### Bound the loss from all cap distributions

As in [the earlier tail recursion](REFERENCES.md#comparing-the-tails-of-two-distributions), successive thresholds differ by a factor of $1/a$. The comparison above reduces the search for a lower bound to a minimization over a single probability at each step.

Fix a finite threshold $s\ge c$. Write $L(s)\le0$ for a lower bound on the change in expected revenue multiplied by $e^{2k}$, valid for every cap law supported on $[s,\infty]$. Suppose we already have such a bound $\ell=L(s/a)$ for the higher threshold. Let $p$ be the probability that a cap lies in $[s,s/a]$, including the upper endpoint, and put $q=1-p$. Write $\mathbb E_L$ for expectation over a cap $Z$ in this lower interval. If an interval has zero probability, its terms below vanish.

Both caps fall in the lower interval with probability $p^2$. Even the larger of the two, multiplied by $a$, is at most $s$, so the first case of the comparison applies. Averaging over both assignments gives a contribution of $p^2\mathbb E_L[j(Z)]$.

A pair with one lower and one higher cap has probability $2pq$. The combined change for the two assignments is at least $j(Z)-t(Z)$ in the scaled units, even when the first case applies. The average divides this sum by two, so the contribution is at least $pq\mathbb E_L[j(Z)-t(Z)]$. Finally, two higher caps contribute at least $q^2\ell$. Adding the three contributions gives the lower bound

```math
\begin{aligned}
&p^2\mathbb E_L[j(Z)]+pq\mathbb E_L[j(Z)-t(Z)]+q^2\ell\\[2pt]
&\qquad=p\mathbb E_L[j(Z)-q t(Z)]+q^2\ell.
\end{aligned}
```

For $z$ in the lower interval, write $j(z)-qt(z)=t(z)(j(z)/t(z)-q)$. If the second factor is negative, then $j(s)/t(s)-q\le j(z)/t(z)-q<0$ and $t(s)\ge t(z)>0$. The product at $z$ is therefore at least the product at $s$. If the second factor is nonnegative, zero is already a lower bound. This removes the last dependence on the conditional law and gives the lower bound

$$
p\min\bigl(0,j(s)-q t(s)\bigr)+q^2\ell,\qquad q=1-p.
$$

When the minimum is zero, the expression is at least $\ell$ because $\ell\le0$. When it is negative, expanding in $p$ gives

$$
\ell-\bigl(t(s)-j(s)+2\ell\bigr)p+\bigl(t(s)+\ell\bigr)p^2.
$$

Provided $t(s)+\ell>0$, we can complete the square and minimize over $p\ge0$. Enlarging the range from $[0,1]$ can only lower the minimum. With $[x]_+=\max(x,0)$, the following bound holds in both cases.

$$
L(s)=\ell-\frac{[t(s)-j(s)+2\ell]_+^2}{4(t(s)+\ell)}.
$$

For $a=a_\ast$ the inequality $j\ge t$ holds at $c/a^2$ for every $b\ge1$. We can therefore start with $L(c/a^2)=0$. At $s=c/a$ the quadratic coefficient is $t(c/a)>0$, and the formula gives $L(c/a)\ge-t(c/a)/4$ because $j$ is nonnegative. At $s=c$ the coefficient is at least $t(c)-t(c/a)/4>0$ since $t$ decreases. These two steps cover every admissible cap law. For $0<u\le0.601$, we already have $j(c)\ge t(c)$ and can take $L(c)=0$ directly. See [LayerStep.lean](Pricing/LayerStep.lean) and [TwoLayers.lean](Pricing/TwoLayers.lean).

### Prove the minimum on the whole parameter square

The revenue change before rescaling is at least $e^{-2k}L(c)$. Dividing by monopoly revenue $e^{-k}$ gives the correction $e^{-k}L(c)$ to the share. It remains to prove

$$
B(a_\ast,k,u)+e^{-k}L(c)\ge r_\ast,\qquad 0\le k,u\le1.
$$

At $u=0$ we use the formula for the market capped at 1 and set the correction to zero. [ScalarCriterion.lean](Pricing/ScalarCriterion.lean) shows how the inequality implies the original guarantee.

Equality holds at $(k_\ast,u_\ast)$ in the rectangle $[0.70,0.90]\times[0.50,0.60]$. The correction is zero throughout this rectangle. Join the stationary point to any other point of the rectangle by a line segment. Along the segment, the derivative of $B$ starts at zero because the partial derivatives in $k$ and $u$ vanish at the root. The [bounds on the Hessian](Pricing/CentralTable.lean) show that the second derivative along the segment is nonnegative. The share therefore cannot fall below its starting value $r_\ast$, even arbitrarily close to the stationary point.

Away from the stationary point we can bound the share by interval arithmetic. [SmallTail.lean](Pricing/SmallTail.lean) covers $u\le1/24$ and [LowRateMarket.lean](Pricing/LowRateMarket.lean) covers small $k$. On the remaining rectangles, interval bounds control the value at the center and the change across the entire rectangle, including the possible loss from caps. [MarketDomains.lean](Pricing/MarketDomains.lean) requires both halves of every subdivision. [MarketProof.lean](Pricing/MarketProof.lean) combines the bounds on the closed square.

## Why a different pricing rule cannot do better

Take $F_\ast$ to be the continuous two-rate distribution at $(k_\ast,u_\ast)$. First consider prices of the form $mX$ with a fixed multiplier $m\ge0$ on this one distribution.

For $m\le1/5$, revenue is at most $m\mathbb E[X]$. The integral of the survival function up to 1 is at most 1, and the integral above 1 is $e^{-k_\ast}u_\ast$. Thus $e^{k_\ast}\mathbb E[X]\le e^{k_\ast}+u_\ast<3$ by the bounds on the root. The revenue share is at most $3/5$, strictly below $r_\ast$. See [SmallDiscount.lean](Pricing/SmallDiscount.lean).

For $1/5\le m\le1$, put $b_\ast=1/u_\ast$ and use the [common denominator](Pricing/RevenueFormula.lean) $D(m)=k_\ast(1+m)^2 b_\ast(b_\ast+mk_\ast)^2$. Writing $N(m)=D(m)B(m,k_\ast,u_\ast)$, we have

$$
\frac{\mathrm{d}}{\mathrm{d}m}B(m,k_\ast,u_\ast)
=\frac{D(m)N'(m)-N(m)D'(m)}{D(m)^2}.
$$

Since $D(m)>0$, the numerator determines the sign. [DiscountOptimal.lean](Pricing/DiscountOptimal.lean) proves that this numerator is positive on $[0.2,0.71]$, nonincreasing on $[0.71,0.82]$, and negative on $[0.82,1]$. The stationary equation makes it zero at $a_\ast$ in the middle interval. The revenue share thus reaches its maximum on $[1/5,1]$ at $a_\ast$.

For $m>1$, write $S$ and $\lambda$ for survival and hazard in this market and $R(m)$ for revenue at multiplier $m$. In the integral for $R(m)$, change variables from the sample to the price $x=mX$. Subtracting it from the revenue at the reciprocal multiplier gives

```math
R(1/m)-R(m)=\frac1m\int_0^\infty xS(x/m)S(x)
\bigl[\lambda(x)-\lambda(x/m)\bigr]\,\mathrm{d}x\ge0.
```

The integrand is nonnegative because the hazard is nondecreasing. By [this comparison](Pricing/ReciprocalPrice.lean), the bound for multipliers below 1 also covers all larger multipliers. A [scale-invariant rule](ScaleInvariant.lean) uses the same distribution over multipliers at every positive sample. Its expected revenue is an average of revenues bounded by $r_\ast O(F_\ast)$.

### Allow the rule to depend on the size of the sample

A rule that always posts 1 earns full monopoly revenue on $F_\ast$. To bound the guarantee of an arbitrary rule, we must also consider what it earns when all values change scale. We adapt the [log-scale averaging argument of Hartline, Johnsen and Li](REFERENCES.md#scale-invariance-and-the-revelation-gap).

Suppose the rule guarantees a share $r$ on every MHR distribution. Put $O=O(F_\ast)$ and let $\mu_t$ be the distribution of the price divided by the sample when the sample equals $e^t$. For a base sample $s>0$ drawn from $F_\ast$, define

```math
f(t,s)=\int (sm)S(sm)\,\mathrm{d}\mu_t(m).
```

Holding $t$ fixed uses the same multiplier law for every base sample. The bound for random multipliers then gives $\mathbb E_s f(t,s)\le r_\ast O$. In the market scaled by $e^t$, the rule observes $e^t s$ and uses the multiplier law indexed by $t+\log s$. An offer of $e^t sm$ in that market earns $e^t sm S(sm)$ in expectation, and monopoly revenue is $e^t O$. Cancelling the common factor $e^t$ gives $\mathbb E_s f(t+\log s,s)\ge rO$ in base units.

Fix $n>0$ and integrate this last inequality over $[-A,A]$ for $A>0$. For samples with $|\log s|\le n$, the shifted interval lies inside $[-A-n,A+n]$. Since $f$ is nonnegative, we can extend the integral for these samples to the larger interval and then average over all samples using the bound for a common multiplier distribution. For the remaining samples, use $f\le O$, since no posted price earns more in expectation than the monopoly price. This gives

$$
2A rO\le 2(A+n)r_\ast O+2AO\Pr(|\log s|>n).
$$

Dividing by $2AO$ yields

$$
r\le(1+n/A)r_\ast+\Pr(|\log s|>n).
$$

First let $A$ grow with $n$ fixed. Then let $n$ tend to infinity. The base sample is positive and finite almost surely, so $r\le r_\ast$. [ScaleAverage.lean](Pricing/ScaleAverage.lean) proves the integral estimate and [UnrestrictedBound.lean](Pricing/UnrestrictedBound.lean) applies it to the price kernel. Together with the attainable discount, this proves [both exact factors](Pricing/PublicAnswer.lean).
