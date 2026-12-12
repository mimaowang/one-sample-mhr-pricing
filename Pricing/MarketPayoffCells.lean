import Pricing.MarketFormula
import Pricing.ScalarCriterion
import Pricing.CenteredMarket

namespace OneSamplePricing.MarketCheck

theorem revenue_eq (a k u : ℝ) (hu : u ≠ 0) : value (inputs a k u) revenue = twoRateRatio a k u := by
  rw [TwoRate.smooth_ratio_eq hu]
  simp [revenue,TwoRate.smoothRatio,value,inputs,pow_two]

theorem penalty_eq (s : Nat → ℝ) (a b z ell : Term) : value s (penalty a b z ell) =
    Censor.layerPenalty (Censor.gainTerm (value s a) (value s b) (value s z))
      (Censor.lossTerm (value s a) (value s b) (value s z)) (value s ell) := by
  simp [penalty,Censor.layerPenalty,Censor.gainTerm,Censor.lossTerm,value,pow_two]

theorem adjusted_eq (a k u : ℝ) (hu : 0 < u) :
    value (inputs a k u) (adjusted (decide (601/1000 < u))) =
      twoRateRatio a k u + Real.exp (-k)*marketLoss a u := by
  by_cases h : 601/1000 < u
  · simp [adjusted,h,marketLoss,not_le.mpr h,penalty_eq,revenue_eq a k u hu.ne',
      Censor.outerLoss,Censor.innerLoss,value,inputs,pow_two]
  · simp [adjusted,h,marketLoss,le_of_not_gt h,revenue_eq a k u hu.ne']

#print axioms adjusted_eq

end OneSamplePricing.MarketCheck
