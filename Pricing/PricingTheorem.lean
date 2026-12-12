import Pricing.ExactPrice
import Pricing.LeftTable
import Pricing.RightTable
import Pricing.BelowTable
import Pricing.PenaltyFirst
import Pricing.PenaltyMiddle
import Pricing.PenaltyHigh
import Pricing.PenaltyTail
import Pricing.PenaltyFine

namespace OneSamplePricing

open LeanCert.Core LeanCert.Engine
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open StationaryCertificate RootMeaning MarketCheck.Fixed
open scoped ENNReal

/-- Both descendants of each bisection are needed. The last, most finely
split group is close to the boundary where the cap penalty turns on. -/
theorem penalty_table : Checked (centerCheck true) wholeRate penalizedTail := by
  apply Checked.splitK
  · exact penalty_low_rates
  · apply Checked.splitK
    · exact .splitU penalty_mid_lower penalty_mid_upper
    · apply Checked.splitU
      · exact penalty_high_lower
      · exact .splitK (.splitU penalty_tail_first penalty_tail_middle) penalty_tail_last

/-- The complete inequality on the closed unit square, including the capped
market, the loss switch, and exact equality at the interior minimum. -/
theorem full_market_inequality : MarketInequality optimalDiscount optimalShare := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  obtain ⟨ha,hv⟩ := pricing_coordinates hx hs
  rw [ha,hv]
  exact square_of_tables left_table right_table below_table above_table penalty_table hx hs

/-- This same posted price attains the optimum uniformly over the original
MHR family, with the actual monopoly-revenue supremum in the benchmark. -/
theorem optimalRule_guarantee :
    ∀ F ∈ mhrFamily, ENNReal.ofReal (F.monopolyRevenue*optimalShare) ≤ optimalRule.revenue F := by
  intro F hF
  rw [optimalRule_revenue]
  exact lower_of_market_inequality (by linarith [explicit_bounds.1])
    (by linarith [explicit_bounds.2.1]) share_pos full_market_inequality F hF

/-- Exact frontier, including attainment. Both directions quantify over
the entire posted-price classes defined using the upstream economic model. -/
theorem posted_frontier (β : ℝ) :
    (FamilyTruthfulGuarantee mhrFamily β ↔ optimalFactor ≤ β) ∧
    (AllPostedGuarantee β ↔ optimalFactor ≤ β) := by
  have truth := exact_factor_of_share optimalRule_guarantee β
  exact ⟨⟨fun h => all_posted_floor β (allPosted_of_scaleInvariant h),truth⟩,
    ⟨all_posted_floor β,fun h => allPosted_of_scaleInvariant (truth h)⟩⟩

/-- The truthful component of EconCSBench, with its original factor definition. -/
theorem truthful_mhr_pricing :
    IsTightFactor (FamilyTruthfulGuarantee mhrFamily) optimalFactor := by
  refine ⟨le_trans (by norm_num) explicit_bounds.2.2.2.2.1.le,?_,?_⟩
  · exact fun γ h => (posted_frontier γ).1.mpr h.le
  · exact fun γ _ h hγ => h.not_ge ((posted_frontier γ).1.mp hγ)

/-- Allowing any nonnegative sample-dependent price kernel gives the same factor. -/
theorem general_mhr_pricing : GeneralPostedAnswer optimalFactor := by
  refine ⟨truthful_mhr_pricing.1,?_,?_⟩
  · exact fun γ h => (posted_frontier γ).2.mpr h.le
  · exact fun γ _ h hγ => h.not_ge ((posted_frontier γ).2.mp hγ)

/-- The original three-coordinate target. No assumptions on a candidate
root, an interval calculation, or an economic reduction remain. -/
theorem exact_pricing : ExactPricingStatement := by
  refine ⟨unique_pricing_root,?_⟩
  intro y hy
  rw [unique_pricing_root.unique hy pricingRoot_spec]
  exact ⟨truthful_mhr_pricing,general_mhr_pricing⟩

#check exact_pricing
#print axioms penalty_table
#print axioms full_market_inequality
#print axioms optimalRule_guarantee
#print axioms matching_market
#print axioms posted_frontier
#print axioms truthful_mhr_pricing
#print axioms general_mhr_pricing
#print axioms exact_pricing

end OneSamplePricing
