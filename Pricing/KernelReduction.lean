import Pricing.ScaleAverage
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

namespace OneSamplePricing.Normalization

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open Censor
open scoped ENNReal
noncomputable section

private theorem pi_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hb)

private theorem pos_ofreal (F : ValueDistribution) (p : ℝ) :
    ENNReal.ofReal (positivePrice F p) = ENNReal.ofReal (p*F.saleProbability p) := by
  rcases le_total 0 (p*F.saleProbability p) with h | h
  · simp [positivePrice,max_eq_right h]
  · simp [positivePrice,max_eq_left h,ENNReal.ofReal_eq_zero.mpr h]

theorem fixed_real (F : ValueDistribution) (u : ℝ) : fixedRevenue F u =
    ENNReal.ofReal (∫ s, positivePrice F (s*u) ∂F.measure) := by
  let _ := F.probability
  have hi : Integrable (fun s : ℝ => positivePrice F (s*u)) F.measure := pi_bound F.measure
    ((positivePrice_measurable F).comp (measurable_id.mul_const u))
    (fun s => positivePrice_bounded F (s*u))
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => le_max_left _ _)]
  simp only [fixedRevenue,pos_ofreal]

private theorem price_expect_meas (P : GeneralSamplePricing) (F : ValueDistribution) :
    Measurable (fun s => ∫ p, positivePrice F p ∂P.price s) := by
  let _ := P.price_isProbability
  exact ((positivePrice_measurable F).comp (measurable_snd (α := ℝ))).stronglyMeasurable.integral_kernel_prod_right'.measurable

theorem general_real (P : GeneralSamplePricing) (F : ValueDistribution) : P.revenue F =
    ENNReal.ofReal (∫ s, (∫ p, positivePrice F p ∂P.price s) ∂F.measure) := by
  let _ := F.probability
  let _ := P.price_isProbability
  have hp (p : ℝ) : 0 ≤ positivePrice F p := le_max_left _ _
  have hb (s : ℝ) : |∫ p, positivePrice F p ∂P.price s| ≤ F.monopolyRevenue := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P.price s)
      (.of_forall (fun p => show ‖positivePrice F p‖ ≤ F.monopolyRevenue from positivePrice_bounded F p))
  rw [ofReal_integral_eq_lintegral_ofReal (pi_bound F.measure (price_expect_meas P F) hb)
    (.of_forall fun _ => integral_nonneg hp)]
  apply lintegral_congr
  intro s
  rw [ofReal_integral_eq_lintegral_ofReal (pi_bound (P.price s) (positivePrice_measurable F)
    (positivePrice_bounded F)) (.of_forall hp)]
  simp only [pos_ofreal]

def normalizedPay (P : GeneralSamplePricing) (F : ValueDistribution) (ts : ℝ × ℝ) :=
  ∫ p, positivePrice F (ts.2*p/exp ts.1) ∂P.price (exp ts.1)

theorem normalizedPay_measurable (P : GeneralSamplePricing) (F : ValueDistribution) :
    Measurable (normalizedPay P F) := by
  let _ := P.price_isProbability
  let κ : Kernel (ℝ × ℝ) ℝ := P.price.comap (fun t : ℝ × ℝ => exp t.1)
    (show Measurable (fun t : ℝ × ℝ => exp t.1) from continuous_exp.measurable.comp measurable_fst)
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ => positivePrice F (z.1.2*z.2/exp z.1.1)) :=
    (positivePrice_measurable F).comp (((measurable_snd.comp measurable_fst).mul measurable_snd).div
      (continuous_exp.measurable.comp (measurable_fst.comp measurable_fst)))
  exact h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ) |>.measurable

theorem positivePrice_scale (F : ValueDistribution) {d : ℝ} (hd : 0 < d) (p : ℝ) :
    positivePrice (scale F d hd) p = d*positivePrice F (p/d) := by
  rw [positivePrice,scale_sale,positivePrice,mul_max_of_nonneg _ _ hd.le,mul_zero,
    ← mul_assoc,show d*(p/d)=p by field_simp]

theorem revenue_log_scale (P : GeneralSamplePricing) (F : ValueDistribution)
    (hspos : ∀ᵐ s ∂F.measure, 0 < s) (t : ℝ) :
    P.revenue (scale F (exp t) (exp_pos t)) = ENNReal.ofReal
      (exp t*∫ s, normalizedPay P F (t+log s,s) ∂F.measure) := by
  let _ := F.probability
  let _ := P.price_isProbability
  let G := scale F (exp t) (exp_pos t)
  rw [general_real]
  congr 1
  change (∫ s, (∫ p, positivePrice G p ∂P.price s) ∂F.measure.map (fun s => exp t*s)) = _
  rw [integral_map (measurable_const_mul _).aemeasurable (price_expect_meas P G).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hspos] with s hs
  dsimp [normalizedPay]
  rw [exp_add,exp_log hs,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only [G]
  rw [positivePrice_scale]
  congr 2
  field_simp

theorem unrestricted_upper (P : GeneralSamplePricing) (F : ValueDistribution)
    (hspos : ∀ᵐ s ∂F.measure, 0 < s) (r R : ℝ) (hR₀ : 0 ≤ R)
    (hr : ∀ t, ENNReal.ofReal (exp t*r) ≤ P.revenue (scale F (exp t) (exp_pos t)))
    (hR : ∀ u, 0 ≤ u → fixedRevenue F u ≤ ENNReal.ofReal R) : r ≤ R := by
  let _ := P.price_isProbability
  let _ := F.probability
  apply scale_average_upper F.measure (normalizedPay P F) log (normalizedPay_measurable P F)
    measurable_log (B := F.monopolyRevenue)
  · intro z
    exact integral_nonneg fun _ => le_max_left _ _
  · intro z
    have h := norm_integral_le_of_norm_le_const (μ := P.price (exp z.1))
      (.of_forall fun p => show ‖positivePrice F (z.2*p/exp z.1)‖ ≤ F.monopolyRevenue from
        positivePrice_bounded F _)
    exact (le_abs_self _).trans (by simpa [normalizedPay,Real.norm_eq_abs] using h)
  · intro t
    have h := hr t
    rw [revenue_log_scale P F hspos] at h
    have hpos : 0 ≤ exp t*(∫ s, normalizedPay P F (t+log s,s) ∂F.measure) :=
      mul_nonneg (exp_pos t).le (integral_nonneg fun _ => integral_nonneg fun _ => le_max_left _ _)
    exact (mul_le_mul_iff_right₀ (exp_pos t)).mp ((ENNReal.ofReal_le_ofReal_iff hpos).mp h)
  · intro t
    let ν := P.price (exp t)
    let f := fun z : ℝ × ℝ => positivePrice F (z.1*z.2/exp t)
    have hf : Measurable f := (positivePrice_measurable F).comp
      ((measurable_fst.mul measurable_snd).div_const _)
    have hi := pi_bound (F.measure.prod ν) hf (fun z => positivePrice_bounded F _)
    change (∫ s, (∫ p, f (s,p) ∂ν) ∂F.measure) ≤ R
    rw [integral_integral_swap hi]
    have hconst : (∫ _ : ℝ, R ∂ν) = R := by simp [ν]
    rw [← hconst]
    apply integral_mono_ae hi.swap.integral_prod_left (integrable_const _)
    have hν : ∀ᵐ p ∂ν, 0 ≤ p := by simpa only [ae_iff,not_le,Iio] using P.price_nonnegative (exp t)
    filter_upwards [hν] with p hp
    have h := hR (p/exp t) (div_nonneg hp (exp_pos _).le)
    rw [fixed_real] at h
    change (∫ s, positivePrice F (s*p/exp t) ∂F.measure) ≤ R
    simpa only [mul_div_assoc] using (ENNReal.ofReal_le_ofReal_iff hR₀).mp h

#print axioms revenue_log_scale
#print axioms unrestricted_upper

end
end OneSamplePricing.Normalization
