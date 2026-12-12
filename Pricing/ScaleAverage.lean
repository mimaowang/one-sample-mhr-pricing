import Pricing.MarketScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OneSamplePricing.Normalization

open MeasureTheory Set Real Filter
open scoped Topology Interval ENNReal
noncomputable section

private theorem bound_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    Integrable f μ := (integrable_const B).mono' hm.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (h0 x)).trans_le (hB x)))

/-- Uniform averaging over log scales. Translating a window by g(s) costs
only a larger window on |g(s)| ≤ J and the probability of its complement.
Neither continuity of the pricing rule nor a finite log moment is assumed. -/
theorem window_estimate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    {B r R L J : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ B)
    (hL : 0 < L) (hJ : 0 ≤ J)
    (hr : ∀ t, r ≤ ∫ s, f (t+g s,s) ∂μ) (hR : ∀ t, (∫ s, f (t,s) ∂μ) ≤ R) :
    (2*L)*r ≤ (2*(L+J))*R + (2*L)*B*(∫ s, (if J < |g s| then (1:ℝ) else 0) ∂μ) := by
  let A := Ioc (-L) L
  let D := Ioc (-(L+J)) (L+J)
  let m := volume.restrict A
  let n := volume.restrict D
  have hm : IsFiniteMeasure m := ⟨by dsimp [m,A]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hn : IsFiniteMeasure n := ⟨by dsimp [n,D]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have vA : m.real univ = 2*L := by
    rw [measureReal_def,show m=volume.restrict (Ioc (-L) L) by rfl,Measure.restrict_apply_univ,
      Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ L- -L)]; ring
  have vD : n.real univ = 2*(L+J) := by
    rw [measureReal_def,show n=volume.restrict (Ioc (-(L+J)) (L+J)) by rfl,Measure.restrict_apply_univ,
      Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ L+J- -(L+J))]; ring
  let F (z : ℝ × ℝ) := f (z.1+g z.2,z.2)
  have hF : Measurable F := hf.comp ((measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd)
  have hi := bound_int (m.prod μ) hF (fun z => hf0 _) (fun z => hfB _)
  have hnint := bound_int (n.prod μ) hf hf0 hfB
  let bad (s : ℝ) := if J < |g s| then (1:ℝ) else 0
  have hbad : Integrable bad μ := by
    apply bound_int μ (B := 1) (Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg))
      measurable_const measurable_const)
    all_goals intro s; split <;> norm_num
  have hpoint (s : ℝ) : (∫ t, F (t,s) ∂m) ≤ (∫ t, f (t,s) ∂n) + (2*L*B)*bad s := by
    have hsec (M : Measure ℝ) [IsFiniteMeasure M] :
        Integrable (fun t : ℝ => f (t,s)) M :=
      bound_int M (hf.comp (measurable_id.prodMk measurable_const)) (fun _ => hf0 _) (fun _ => hfB _)
    rcases le_or_gt |g s| J with h | h
    · rw [show bad s=0 by simp [bad,not_lt.mpr h],mul_zero,add_zero]
      change ∫ t in Ioc (-L) L, f (t+g s,s) ≤ ∫ t in D, f (t,s)
      rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
        intervalIntegral.integral_comp_add_right (fun t => f (t,s)),
        intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_mono_set (hsec n) (.of_forall fun t => hf0 _)
      exact Filter.Eventually.of_forall fun t ht =>
        ⟨by linarith [(abs_le.mp h).1,ht.1],
         by linarith [(abs_le.mp h).2,ht.2]⟩
    · have hnon := integral_nonneg (μ := n) (fun t : ℝ => hf0 (t,s))
      rw [show bad s=1 by simp [bad,h],mul_one]
      have hiF : Integrable (fun t => F (t,s)) m :=
        bound_int m (hF.comp (measurable_id.prodMk measurable_const)) (fun _ => hf0 _) (fun _ => hfB _)
      have hupper := integral_mono hiF (integrable_const B) (fun t => hfB _)
      rw [integral_const,vA,smul_eq_mul] at hupper
      linarith
  have hlower := integral_mono (integrable_const (μ := m) r) hi.integral_prod_left
    (show (fun _ : ℝ => r) ≤ fun t => ∫ s, F (t,s) ∂μ from hr)
  have hupper := integral_mono hnint.integral_prod_left (integrable_const (μ := n) R) hR
  have hmid := integral_mono hi.swap.integral_prod_left
    (hnint.swap.integral_prod_left.add (hbad.const_mul (2*L*B))) hpoint
  rw [integral_const,vA,smul_eq_mul] at hlower
  rw [integral_const,vD,smul_eq_mul] at hupper
  have hs₁ := integral_integral_swap (f := fun t s => F (t,s)) hi
  have hs₂ := integral_integral_swap (f := fun t s => f (t,s)) hnint
  change (∫ s, (∫ t, F (t,s) ∂m) ∂μ) ≤ ∫ s, (∫ t, f (t,s) ∂n) + (2*L*B)*bad s ∂μ at hmid
  rw [integral_add (show Integrable (fun s => ∫ t, f (t,s) ∂n) μ from hnint.swap.integral_prod_left)
    (hbad.const_mul (2*L*B)),integral_const_mul,← hs₂] at hmid
  rw [hs₁] at hlower
  exact hlower.trans (hmid.trans (add_le_add hupper le_rfl))

theorem scale_average_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    {B r R : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ B)
    (hr : ∀ t, r ≤ ∫ s, f (t+g s,s) ∂μ) (hR : ∀ t, (∫ s, f (t,s) ∂μ) ≤ R) : r ≤ R := by
  let bad (n : ℕ) (s : ℝ) := if (n:ℝ) < |g s| then (1:ℝ) else 0
  have fixJ (n : ℕ) : r ≤ R+B*(∫ s, bad n s ∂μ) := by
    by_contra! h
    let d := r - (R+B*(∫ s, bad n s ∂μ))
    have hd : 0 < d := sub_pos.mpr h
    let L := (|n*R|+1)/d
    have hL : 0 < L := div_pos (by positivity) hd
    have hh := window_estimate μ f g hf hg hf0 hfB hL (Nat.cast_nonneg n) hr hR
    change 2*L*r ≤ 2*(L+n)*R+2*L*B*(∫ s, bad n s ∂μ) at hh
    have he : L*d=|n*R|+1 := div_mul_cancel₀ _ hd.ne'
    dsimp only [d] at he
    nlinarith [le_abs_self ((n:ℝ)*R)]
  have lim : Tendsto (fun n : ℕ => ∫ s, bad n s ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := bad) (f := fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun n => (Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hg)) measurable_const measurable_const).aestronglyMeasurable)
      (integrable_const 1)
    apply (by simpa using h : _ → _ → Tendsto (fun n : ℕ => ∫ s, bad n s ∂μ) atTop (𝓝 0))
    · intro n
      exact .of_forall fun s => by dsimp [bad]; split <;> norm_num
    · apply Filter.Eventually.of_forall
      intro s
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
        (eventually_ge_atTop |g s|)] with n hn
      change |g s| ≤ (n:ℝ) at hn
      simp [bad,not_lt.mpr hn]
  have hlim := (lim.const_mul B).const_add R
  simp only [mul_zero,add_zero] at hlim
  exact ge_of_tendsto hlim (.of_forall fixJ)

#print axioms window_estimate
#print axioms scale_average_upper

end
end OneSamplePricing.Normalization
