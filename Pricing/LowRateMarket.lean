import Pricing.LowRateCertificate
import Pricing.MarketPayoffCells
import Pricing.FinalCriterion

namespace OneSamplePricing.MarketCheck

open LeanCert.Core LeanCert.Engine StationaryCertificate

theorem low_rate_lower {a k u : ℝ} (ha : a ∈ discountRange) (hk : k ∈ Set.Icc (0:ℝ) (1/8))
    (hu : u ∈ Set.Icc (1/24:ℝ) 1) :
    (targetUpper:ℝ) ≤ twoRateRatio a k u + Real.exp (-k)*marketLoss a u := by
  have hk' : k ∈ lowRate := by simpa [IntervalRat.mem_def,lowRate] using hk
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  rw [← adjusted_eq a k u hp]
  by_cases h : 601/1000 < u
  · simp only [decide_eq_true h]
    apply cover_sound (directCheck true) (fun y z => (targetUpper:ℝ) ≤ value (inputs a y z) (adjusted true))
      (fun _ _ hh _ hy _ hz => directCheck_sound ha hy hz hh) 20 low_rate_with_loss hk'
    simpa [IntervalRat.mem_def,upperTailBlock] using And.intro h.le hu.2
  · simp only [decide_eq_false h]
    apply cover_sound (directCheck false) (fun y z => (targetUpper:ℝ) ≤ value (inputs a y z) (adjusted false))
      (fun _ _ hh _ hy _ hz => directCheck_sound ha hy hz hh) 20 low_rate_without_loss hk'
    simpa [IntervalRat.mem_def,lowerTailBlock] using And.intro hu.1 (le_of_not_gt h)

theorem exact_of_remaining_rectangle {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    (h : ∀ k ∈ Set.Icc (1/8:ℝ) 1, ∀ u ∈ Set.Icc (1/24:ℝ) 1,
      evalFin ratioExpression x ≤ twoRateRatio (x 0) k u + Real.exp (-k)*marketLoss (x 0) u) :
    ExactPricingStatement := by
  apply HardMarket.exact_of_compact_rectangle hx hs
  intro k hk u hu
  rcases le_total k (1/8) with hlow | hrest
  · have ha : x 0 ∈ discountRange := ⟨le_trans (by norm_num [discountRange,box,StationaryCertificate.center]) (hx 0).1,
      (hx 0).2.trans (by norm_num [discountRange,box,StationaryCertificate.center])⟩
    have hr : evalFin ratioExpression x ≤ (targetUpper:ℝ) :=
      (boxed_ratio hx).2.le.trans (by norm_num [targetUpper])
    exact hr.trans (low_rate_lower ha ⟨hk.1,hlow⟩ hu)
  · exact h k ⟨hrest,hk.2⟩ u hu

#print axioms low_rate_lower
#print axioms exact_of_remaining_rectangle

end OneSamplePricing.MarketCheck
