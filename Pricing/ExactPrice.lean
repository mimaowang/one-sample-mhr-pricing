import Pricing.MarketProof

namespace OneSamplePricing

open LeanCert.Core LeanCert.Engine MeasureTheory
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open StationaryCertificate RootMeaning HardMarket
open scoped ENNReal
noncomputable section

/-- An independently specified zero of three partial derivatives, defined
before choosing any market or optimizing over any class of price kernels. -/
def pricingRoot : ℝ × ℝ × ℝ := Classical.choose unique_pricing_root.exists
theorem pricingRoot_spec : IsPricingRoot pricingRoot := Classical.choose_spec unique_pricing_root.exists
def optimalDiscount : ℝ := pricingRoot.1
def optimalShare : ℝ := twoRateRatio pricingRoot.1 pricingRoot.2.1 pricingRoot.2.2
def optimalFactor : ℝ := 1/optimalShare

theorem pricing_coordinates {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x) :
    optimalDiscount = x 0 ∧ optimalShare = evalFin ratioExpression x := by
  unfold optimalDiscount optimalShare
  rw [all_pricing_roots_eq hx hs pricingRoot_spec]
  exact ⟨rfl,certificate_ratio hx hs⟩

theorem explicit_bounds :
    0.763159414455332 < optimalDiscount ∧ optimalDiscount < 0.763159414455334 ∧
    0.6472162110264 < optimalShare ∧ optimalShare < 0.6472162110266 ∧
    1.545078727885 < optimalFactor ∧ optimalFactor < 1.545078727887 := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  obtain ⟨ha,hv⟩ := pricing_coordinates hx hs
  have han := hx 0
  have hvn := boxed_ratio hx
  norm_num [IntervalRat.mem_def,box,StationaryCertificate.center] at han hvn
  have pos : 0 < optimalShare := by linarith only [hv,hvn.1]
  refine ⟨?_,?_,?_,?_,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
    linarith only [ha,hv,han.1,han.2,hvn.1,hvn.2]

theorem discount_pos : 0 < optimalDiscount := lt_trans (by norm_num) explicit_bounds.1
theorem share_pos : 0 < optimalShare := lt_trans (by norm_num) explicit_bounds.2.2.1

def optimalRule : ExtendedSamplePricing :=
  pricingOfMultiplier (Measure.dirac optimalDiscount)
    (by simp [Measure.dirac_apply' _ measurableSet_Iio,not_lt.mpr discount_pos.le])

theorem optimalRule_price (s : ℝ) (hs : 0 ≤ s) :
    optimalRule.price s = Measure.dirac (s*optimalDiscount) := by
  change (Measure.dirac optimalDiscount).map (fun u : ℝ => max s 0 * u) = _
  rw [max_eq_left hs]
  exact Measure.map_dirac' (f := fun u : ℝ => s * u) (measurable_const.mul measurable_id) _

theorem optimalRule_revenue (F : ValueDistribution) :
    optimalRule.revenue F = fixedRevenue F optimalDiscount := by
  rw [revenue_eq_multiplier,optimalRule_price 1 zero_le_one,one_mul]
  simp [fixedRevenue]

theorem all_posted_floor (β : ℝ) (h : AllPostedGuarantee β) : optimalFactor ≤ β := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  rw [optimalFactor,(pricing_coordinates hx hs).2]
  exact all_kernel_factor_lower hx hs h

/-- A single admissible market attains equality for the displayed posted
price and bounds every scale-invariant random price simultaneously. -/
theorem matching_market :
    ∃ F ∈ mhrFamily, 0 < F.monopolyRevenue ∧
      optimalRule.revenue F = ENNReal.ofReal (F.monopolyRevenue*optimalShare) ∧
      ∀ P : ExtendedSamplePricing, P.revenue F ≤ optimalRule.revenue F := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  obtain ⟨F,hF,hpos,_,he,hmax⟩ := one_sided_saddle hx hs
  obtain ⟨ha,hv⟩ := pricing_coordinates hx hs
  refine ⟨F,hF,hpos,?_,?_⟩
  · rw [optimalRule_revenue,ha,hv,he]
  · rw [optimalRule_revenue,ha,he]
    exact randomized_le_of_fixed _ _ hmax

theorem exact_factor_of_share
    (lower : ∀ F ∈ mhrFamily, ENNReal.ofReal (F.monopolyRevenue*optimalShare) ≤ optimalRule.revenue F)
    (β : ℝ) (h : optimalFactor ≤ β) : FamilyTruthfulGuarantee mhrFamily β := by
  have h₁ : 1 ≤ optimalFactor := le_trans (by norm_num) explicit_bounds.2.2.2.2.1.le
  refine ⟨h₁.trans h,optimalRule,?_⟩
  intro F hF
  apply le_trans _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)
  apply le_trans _ (mul_le_mul_right (lower F hF) (ENNReal.ofReal optimalFactor))
  rw [← ENNReal.ofReal_mul (zero_le_one.trans h₁),optimalFactor]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [share_pos.ne']))

#print axioms explicit_bounds
#print axioms optimalRule_price
#print axioms matching_market
#print axioms all_posted_floor
#print axioms exact_factor_of_share

end
end OneSamplePricing
