import Pricing.CensorComparison

namespace OneSamplePricing.Censor

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

def cappedExpected (μ : Measure ℝ) (a : ℝ) (h : ℝ → ℝ) (z w : ℝ) :=
  ∫ s, pay a h s z w ∂μ

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

private theorem pay_measurable {Ω : Type*} [MeasurableSpace Ω] {s z w : Ω → ℝ} (a : ℝ)
    {h : ℝ → ℝ} (hh : Measurable h) (hs : Measurable s) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x => pay a h (s x) (z x) (w x)) := by
  have hp : Measurable (fun x => a*min (s x) (z x)) := measurable_const.mul (hs.min hz)
  exact Measurable.ite (measurableSet_le hp hw) (hh.comp hp) measurable_const

private theorem pay_bound {a : ℝ} {h : ℝ → ℝ} {B : ℝ}
    (hb : ∀ x, |h x| ≤ B) (s z w : ℝ) : |pay a h s z w| ≤ B := by
  unfold pay
  split_ifs
  · exact hb _
  · simpa only [abs_zero] using (abs_nonneg _).trans (hb 0)

theorem averaged_pair_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] {a z w : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hzw : z ≤ w)
    {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ} (hb : ∀ x, |h x| ≤ B) :
    cappedExpected μ a h z w + cappedExpected μ a h w z - 2*(∫ s, h (a*s) ∂μ) =
      if a*w ≤ z then (∫ s, gain a h s z ∂μ) + (∫ s, gain a h s w ∂μ)
      else (∫ s, gain a h s z ∂μ) - ∫ s, lost a h s z ∂μ := by
  have ip (x y : ℝ) : Integrable (fun s => pay a h s x y) μ :=
    bounded_integrable (pay_measurable a hh measurable_id measurable_const measurable_const)
      (fun s => pay_bound hb s x y)
  have base : Integrable (fun s : ℝ => h (a*s)) μ :=
    bounded_integrable (hh.comp (measurable_const.mul measurable_id)) (fun s => hb _)
  have ig (z : ℝ) : Integrable (fun s => gain a h s z) μ :=
    (bounded_integrable (hh.comp (measurable_const.mul (measurable_id.min measurable_const)))
      (fun s => hb (a*min s z))).sub base
  have il (z : ℝ) : Integrable (fun s => lost a h s z) μ := by
    apply bounded_integrable (B := B)
    · exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
        (hh.comp (measurable_const.mul measurable_id)) measurable_const
    · intro s
      unfold lost
      split_ifs
      · exact hb _
      · simpa only [abs_zero] using (abs_nonneg _).trans (hb 0)
  have heq : (∫ s, pay a h s z w + pay a h s w z - 2*h (a*s) ∂μ) =
      ∫ s, (if a*w ≤ z then gain a h s z + gain a h s w else gain a h s z - lost a h s z) ∂μ :=
    integral_congr_ae (.of_forall fun s => pair_identity (s := s) h ha ha' hz hzw)
  have hs : (∫ s, pay a h s z w + pay a h s w z - 2*h (a*s) ∂μ) =
      (∫ s, pay a h s z w + pay a h s w z ∂μ) - ∫ s, 2*h (a*s) ∂μ :=
    integral_sub ((ip z w).add (ip w z)) (base.const_mul 2)
  rw [hs, integral_add (ip z w) (ip w z), integral_const_mul] at heq
  unfold cappedExpected
  by_cases hw : a*w ≤ z
  · simpa only [ite_eq_left hw, integral_add (ig z) (ig w)] using heq
  · simpa only [ite_eq_right hw, integral_sub (ig z) (il z)] using heq

theorem capped_measurable (μ : Measure ℝ) [SFinite μ] {a : ℝ}
    {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (fun zw : ℝ × ℝ => cappedExpected μ a h zw.1 zw.2) := by
  have hm : Measurable (fun x : (ℝ × ℝ) × ℝ => pay a h x.2 x.1.1 x.1.2) :=
    pay_measurable a hh measurable_snd (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Suppose every cap at or above c gives a nonnegative expected gain on the
sample side that covers the expected loss on the buyer side. Drawing the
two caps independently from the same law on [c, ∞) then preserves or
increases expected revenue. -/
theorem no_loss_for_all_caps (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c) (hsupp : ∀ᵐ z ∂ν, c ≤ z)
    {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ} (hb : ∀ x, |h x| ≤ B)
    (hj : ∀ z ≥ c, 0 ≤ ∫ s, gain a h s z ∂μ)
    (hjt : ∀ z ≥ c, (∫ s, lost a h s z ∂μ) ≤ ∫ s, gain a h s z ∂μ) :
    (∫ s, h (a*s) ∂μ) ≤ ∫ zw : ℝ × ℝ, cappedExpected μ a h zw.1 zw.2 ∂ν.prod ν := by
  have hi : Integrable (fun zw : ℝ × ℝ => cappedExpected μ a h zw.1 zw.2) (ν.prod ν) := by
    apply bounded_integrable (capped_measurable μ hh) (B := B)
    intro zw
    have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
      (.of_forall fun s => show ‖pay a h s zw.1 zw.2‖ ≤ B from (Real.norm_eq_abs _).symm ▸ pay_bound hb _ _ _)
    simpa [cappedExpected, Real.norm_eq_abs] using hnorm
  apply average_pair_lower (fun zw : ℝ × ℝ => cappedExpected μ a h zw.1 zw.2) _ hi
  have ordered (z w : ℝ) (hz : c ≤ z) (hzw : z ≤ w) :
      2*(∫ s, h (a*s) ∂μ) ≤ cappedExpected μ a h z w+cappedExpected μ a h w z := by
    have he := averaged_pair_identity μ ha ha' (hc.trans hz) hzw hh hb
    split_ifs at he
    · linarith [hj z hz, hj w (hz.trans hzw)]
    · linarith [hjt z hz]
  have hboth : ∀ᵐ zw : ℝ × ℝ ∂ν.prod ν, c ≤ zw.1 ∧ c ≤ zw.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))).mpr
    exact hsupp.mono fun z hz => hsupp.mono fun w hw => ⟨hz,hw⟩
  filter_upwards [hboth] with zw hzw
  change _ ≤ cappedExpected μ a h zw.1 zw.2 + cappedExpected μ a h zw.2 zw.1
  rcases le_total zw.1 zw.2 with h | h
  · exact ordered _ _ hzw.1 h
  · simpa only [add_comm] using ordered _ _ hzw.2 h

#print axioms averaged_pair_identity
#print axioms no_loss_for_all_caps

end
end OneSamplePricing.Censor
