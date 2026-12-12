import Pricing.UnrestrictedBound
import Pricing.ScalarCriterion
import Pricing.RootIsUnique
import Pricing.CappedLower
import Pricing.SmallTail

namespace OneSamplePricing.HardMarket

open LeanCert.Core LeanCert.Engine
open OneSamplePricing.StationaryCertificate
noncomputable section

/-- The scalar square inequality delivers the public truthful pricing
predicate and its unrestricted posted-price extension at the isolated root. -/
theorem answers_of_square {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    (h : MarketInequality (x 0) (evalFin ratioExpression x)) :
    IsAnswer (1/evalFin ratioExpression x) ∧ GeneralPostedAnswer (1/evalFin ratioExpression x) := by
  apply answers_of_market_lower hx hs
  apply lower_of_market_inequality _ _ _ h
  · exact le_trans (by norm_num [box,StationaryCertificate.center]) (hx 0).1
  · exact (hx 0).2.trans (by norm_num [box,StationaryCertificate.center])
  · exact lt_trans (by norm_num) (boxed_ratio hx).1

#print axioms answers_of_square

/-- The u=0 edge already strictly exceeds the saddle value throughout its
length. Only positive u needs to be provided to finish the original exact
statement, whose three-coordinate representation is also verified here. -/
theorem exact_of_positive_square {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    (h : ∀ k ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Ioc (0:ℝ) 1,
      evalFin ratioExpression x ≤ twoRateRatio (x 0) k u + Real.exp (-k)*marketLoss (x 0) u) :
    ExactPricingStatement := by
  have ha : 763/1000 ≤ x 0 := le_trans (by norm_num [box,StationaryCertificate.center]) (hx 0).1
  have ha' : x 0 ≤ 764/1000 := (hx 0).2.trans (by norm_num [box,StationaryCertificate.center])
  have square : MarketInequality (x 0) (evalFin ratioExpression x) := by
    intro k hk u hu
    rcases hu.1.eq_or_lt with e | hp
    · subst u
      have he : evalFin ratioExpression x ≤ 13/20 := (boxed_ratio hx).2.le.trans (by norm_num)
      simpa [marketLoss,show (0:ℝ) ≤ 601/1000 by norm_num] using
        he.trans (TwoRate.capped_edge_lower ha ha' hk.1 hk.2)
    · exact h k hk u ⟨hp,hu.2⟩
  refine ⟨RootMeaning.unique_pricing_root,?_⟩
  intro y hy
  rw [RootMeaning.all_pricing_roots_eq hx hs hy]
  dsimp only [RootMeaning.projection]
  rw [RootMeaning.certificate_ratio hx hs]
  exact answers_of_square hx hs square

#print axioms exact_of_positive_square

/-- The only remaining region is a closed rectangle with u bounded away
from zero. The small-u tail and the atom at u=0 have independent proofs. -/
theorem exact_of_compact_rectangle {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    (h : ∀ k ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (1/24:ℝ) 1,
      evalFin ratioExpression x ≤ twoRateRatio (x 0) k u + Real.exp (-k)*marketLoss (x 0) u) :
    ExactPricingStatement := by
  apply exact_of_positive_square hx hs
  intro k hk u hu
  rcases le_total u (1/24) with hlow | hrest
  · have ha : 763/1000 ≤ x 0 := le_trans (by norm_num [box,StationaryCertificate.center]) (hx 0).1
    have ha' : x 0 ≤ 764/1000 := (hx 0).2.trans (by norm_num [box,StationaryCertificate.center])
    have he : evalFin ratioExpression x ≤ 81/125 := (boxed_ratio hx).2.le.trans (by norm_num)
    have hzero : u ≤ 601/1000 := hlow.trans (by norm_num)
    simpa only [marketLoss,ite_eq_left hzero,mul_zero,add_zero] using
      he.trans (TwoRate.small_tail_lower ha ha' hk.1 hk.2 hu.1.le hlow)
  · exact h k hk u ⟨hrest,hu.2⟩

#print axioms exact_of_compact_rectangle

end
end OneSamplePricing.HardMarket
