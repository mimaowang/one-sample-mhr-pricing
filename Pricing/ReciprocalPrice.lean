import Pricing.PayoffIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OneSamplePricing.TwoRate

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

theorem rate_monotone {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) : Monotone (rate k b) := by
  intro x y hxy
  unfold rate
  split_ifs <;> first | assumption | rfl | linarith

/-- In a two-rate market, the reciprocal of a multiplier a ≥ 1 earns at
least as much as a. Changing variables in the revenue integral reduces the
comparison to monotonicity of the hazard rate. -/
theorem reciprocal_dominates {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 1 ≤ a) : fixedRevenue (market k b hk hk' hb) a ≤
      fixedRevenue (market k b hk hk' hb) (1/a) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let g := fun x : ℝ => ENNReal.ofReal (density k b (x/a) * (x*exp (-(H k b x))))
  have hg : Measurable g :=
    (((density_measurable k b).comp (measurable_id.div_const a)).mul
      (measurable_id.mul (H_continuous k b).neg.rexp.measurable)).ennreal_ofReal
  have hh (s : ℝ) : ENNReal.ofReal (payoffDensity a k b s) = g (a*s) := by
    dsimp [g,payoffDensity]
    rw [show a*s/a=s by field_simp, mul_comm a s]
  simp only [fixed_as_density]
  simp_rw [hh]
  rw [← lintegral_map hg (measurable_const_mul a), map_volume_mul_left ha₀.ne',
    lintegral_smul_measure,smul_eq_mul, abs_of_pos (inv_pos.mpr ha₀),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp [g]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha₀.le)]
  apply ENNReal.ofReal_le_ofReal
  unfold payoffDensity density
  rw [show x*(1/a)=x/a by ring]
  by_cases hx : 0 ≤ x
  · have hxa : x/a ≤ x := div_le_self hx ha
    have hrate := rate_monotone hk (hk'.trans hb) hxa
    have hfac : 0 ≤ x/a * exp (-(H k b x)) * exp (-(H k b (x/a))) := by positivity
    calc
      _ = rate k b (x/a) * (x/a * exp (-(H k b x)) * exp (-(H k b (x/a)))) := by ring
      _ ≤ rate k b x * (x/a * exp (-(H k b x)) * exp (-(H k b (x/a)))) :=
        mul_le_mul_of_nonneg_right hrate hfac
      _ = _ := by ring
  · have hxn := lt_of_not_ge hx
    simp [rate,hxn,div_neg_of_neg_of_pos hxn ha₀]

#print axioms reciprocal_dominates

end
end OneSamplePricing.TwoRate
