import Pricing.LowRateMarket
import Pricing.MarketCheckSound
import Pricing.CentralTable

namespace OneSamplePricing.MarketCheck.Fixed

open LeanCert.Core LeanCert.Engine StationaryCertificate
open Set Real

private theorem between {x y t : ℝ} {I : IntervalRat}
    (hx : x ∈ I) (hy : y ∈ I) (ht : t ∈ Icc (0:ℝ) 1) : x+t*(y-x) ∈ I := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.1)
  have h₂ := mul_nonneg ht.1 (sub_nonneg.mpr hy.1)
  have h₃ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)
  have h₄ := mul_nonneg ht.1 (sub_nonneg.mpr hy.2)
  exact ⟨by linarith only [h₁,h₂],by linarith only [h₃,h₄]⟩

/-- Convexity along the segment starting exactly at the isolated root.
No numerical tolerance is used for comparing the two equal payoffs there. -/
theorem central_minimum {a k₀ u₀ k u : ℝ} (ha : a ∈ discountRange)
    (hroot : IsPricingRoot (a,k₀,u₀)) (hk : k ∈ centralRate) (hu : u ∈ centralTail) :
    twoRateRatio a k₀ u₀ ≤ twoRateRatio a k u := by
  obtain ⟨_,h₁,h₂,_,dk,du⟩ := hroot
  dsimp only at h₁ h₂ dk du
  have hk₀ : k₀ ∈ centralRate := by
    norm_num [IntervalRat.mem_def,centralRate]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hu₀ : u₀ ∈ centralTail := by
    norm_num [IntervalRat.mem_def,centralTail]
    constructor <;> linarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have ap : 0 < a := lt_of_lt_of_le (by norm_num [discountRange]) ha.1
  have kp {y : ℝ} (hy : y ∈ centralRate) : 0 ≤ y :=
    le_trans (by norm_num [centralRate]) hy.1
  have up {z : ℝ} (hz : z ∈ centralTail) : 0 < z :=
    lt_of_lt_of_le (by norm_num [centralTail]) hz.1
  have partials := partials_revenue ap (kp hk₀) (up hu₀)
  rw [← revenue_eq _ _ _ (up hu₀).ne',← revenue_eq _ _ _ (up hu).ne']
  apply line_minimum _ _ _ _ _ _ (partials.1.unique dk) (partials.2.unique du)
  intro t ht
  have hy := between hk₀ hk ht
  have hz := between hu₀ hu ht
  exact ⟨revenue_regular ap (kp hy) (up hz),
    central_table.sound (fun y z => curvature revenue (inputs a y z))
      (fun _ _ h _ hky _ huz => hessian_sound ha hky huz h) hy hz⟩

theorem discount_in_range {x : Fin 4 → ℝ} (hx : FinBoxMem x box) : x 0 ∈ discountRange :=
  ⟨le_trans (by norm_num [discountRange,box,StationaryCertificate.center]) (hx 0).1,
    (hx 0).2.trans (by norm_num [discountRange,box,StationaryCertificate.center])⟩

private theorem exterior {a k u : ℝ} {K U : IntervalRat} {m : Bool}
    (table : Checked (centerCheck m) K U) (ha : a ∈ discountRange) (hk : k ∈ K) (hu : u ∈ U) :
    (targetUpper:ℝ) ≤ value (inputs a k u) (adjusted m) :=
  table.sound (fun y z => (targetUpper:ℝ) ≤ value (inputs a y z) (adjusted m))
    (fun _ _ h _ hy _ hz => center_sound ha hy hz h) hk hu

/-- The two branches agree with the stated choice of the penalty at the
switch. The six closed rectangles cover all remaining market parameters. -/
theorem square_of_tables
    (left : Checked (centerCheck false) leftRate safeTail)
    (right : Checked (centerCheck false) rightRate safeTail)
    (below : Checked (centerCheck false) centralRate belowCentral)
    (above : Checked (centerCheck false) centralRate aboveCentral)
    (penalized : Checked (centerCheck true) wholeRate penalizedTail)
    {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x) :
    MarketInequality (x 0) (evalFin ratioExpression x) := by
  have ha := discount_in_range hx
  have hr : evalFin ratioExpression x ≤ (targetUpper:ℝ) :=
    (boxed_ratio hx).2.le.trans (by norm_num [targetUpper])
  intro k hk u hu
  obtain ⟨hk₀,hk₁⟩ := hk
  obtain ⟨hu₀,hu₁⟩ := hu
  rcases le_total u (1/24) with hthin | hl
  · have h₁ : 763/1000 ≤ x 0 := le_trans (by norm_num [discountRange]) ha.1
    have h₂ : x 0 ≤ 764/1000 := ha.2.trans (by norm_num [discountRange])
    have hz : u ≤ 601/1000 := hthin.trans (by norm_num)
    have he : evalFin ratioExpression x ≤ 81/125 := hr.trans (by norm_num [targetUpper])
    simpa only [marketLoss,ite_eq_left hz,mul_zero,add_zero] using
      he.trans (TwoRate.small_tail_lower h₁ h₂ hk₀ hk₁ hu₀ hthin)
  rcases le_total k (1/8) with hkLow | hkHigh
  · exact hr.trans (low_rate_lower ha ⟨hk₀,hkLow⟩ ⟨hl,hu₁⟩)
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hl
  by_cases h : 601/1000 < u
  · rw [← adjusted_eq _ _ _ hp,decide_eq_true h]
    exact hr.trans (exterior penalized ha
      (by simpa [IntervalRat.mem_def,wholeRate] using And.intro hkHigh hk₁)
      (by simpa [IntervalRat.mem_def,penalizedTail] using And.intro h.le hu₁))
  have hmax := le_of_not_gt h
  have hz : u ∈ safeTail := by simpa [IntervalRat.mem_def,safeTail] using And.intro hl hmax
  rw [← adjusted_eq _ _ _ hp,decide_eq_false h]
  rcases le_total k (7/10) with hleft | hmid
  · exact hr.trans (exterior left ha
      (by simpa [IntervalRat.mem_def,leftRate] using And.intro hkHigh hleft) hz)
  rcases le_total (9/10) k with hright | hmid'
  · exact hr.trans (exterior right ha
      (by simpa [IntervalRat.mem_def,rightRate] using And.intro hright hk₁) hz)
  have hy : k ∈ centralRate := by simpa [IntervalRat.mem_def,centralRate] using And.intro hmid hmid'
  rcases le_total u (1/2) with hbelow | hinner
  · exact hr.trans (exterior below ha hy
      (by simpa [IntervalRat.mem_def,belowCentral] using And.intro hl hbelow))
  rcases le_total (3/5) u with habove | hinner'
  · exact hr.trans (exterior above ha hy
      (by simpa [IntervalRat.mem_def,aboveCentral] using And.intro habove hmax))
  have hz' : u ∈ centralTail := by simpa [IntervalRat.mem_def,centralTail] using And.intro hinner hinner'
  change _ ≤ value (inputs (x 0) k u) revenue
  rw [revenue_eq _ _ _ hp.ne',← RootMeaning.certificate_ratio hx hs]
  exact central_minimum ha (RootMeaning.projection_root hx hs) hy hz'

#print axioms central_minimum
#print axioms square_of_tables

end OneSamplePricing.MarketCheck.Fixed
