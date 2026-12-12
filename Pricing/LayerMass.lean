import Pricing.CensorExpectation
import Mathlib.MeasureTheory.Measure.WithDensity

namespace OneSamplePricing.Censor

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

def pairMean (C : ℝ × ℝ → ℝ) (L H : Measure ℝ) := ∫ z, C z ∂L.prod H

private theorem bounded_pair (C : ℝ × ℝ → ℝ) (hm : Measurable C) {B : ℝ}
    (hb : ∀ z, |C z| ≤ B) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] : Integrable C μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun z => hb z)

theorem mix_pair (C : ℝ × ℝ → ℝ) (hm : Measurable C) {B : ℝ} (hb : ∀ z, |C z| ≤ B)
    (L H : Measure ℝ) [IsProbabilityMeasure L] [IsProbabilityMeasure H] (p q : ℝ≥0) :
    pairMean C (p • L+q • H) (p • L+q • H) =
      (p:ℝ)^2*pairMean C L L + (p:ℝ)*q*(pairMean C L H+pairMean C H L) + (q:ℝ)^2*pairMean C H H := by
  unfold pairMean
  simp only [Measure.add_prod,Measure.prod_add]
  rw [integral_add_measure (bounded_pair _ hm hb _) (bounded_pair _ hm hb _),
    integral_add_measure (bounded_pair _ hm hb _) (bounded_pair _ hm hb _),
    integral_add_measure (bounded_pair _ hm hb _) (bounded_pair _ hm hb _)]
  simp only [Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_nnreal_measure,
    NNReal.smul_def,smul_eq_mul]
  ring

private theorem integrated_pair (C : ℝ × ℝ → ℝ) (L H : Measure ℝ)
    [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    (hi : Integrable C (L.prod H)) (hs : Integrable C (H.prod L)) :
    ∫ z, C z + C z.swap ∂L.prod H = pairMean C L H + pairMean C H L := by
  rw [integral_add hi (show Integrable (fun z : ℝ × ℝ => C z.swap) (L.prod H) from hs.swap),
    integral_prod_swap]
  rfl

/-- The precise two-layer bound for the mixed independent-cap law. L and H
are its low and high conditional cap distributions; the first two hypotheses
are the symmetrized capped-payment inequalities, including the equality case. -/
theorem mix_lower (C : ℝ × ℝ → ℝ) (hm : Measurable C) {B : ℝ} (hb : ∀ z, |C z| ≤ B)
    (L H : Measure ℝ) [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    (p q : ℝ≥0) (hpq : (p:ℝ)+q=1) (base ell j t : ℝ) (J T : ℝ → ℝ)
    (hiJ : Integrable J L) (hiT : Integrable T L)
    (hll : ∀ᵐ z ∂L.prod L, 2*base + J z.1 + J z.2 ≤ C z+C z.swap)
    (hlh : ∀ᵐ z ∂L.prod H, 2*base + J z.1 - T z.1 ≤ C z+C z.swap)
    (hhh : base+ell ≤ pairMean C H H)
    (hpoint : ∀ᵐ z ∂L, min 0 (j-(q:ℝ)*t) ≤ J z-(q:ℝ)*T z) :
    base + (p:ℝ)*min 0 (j-(q:ℝ)*t)+(q:ℝ)^2*ell ≤ pairMean C (p • L+q • H) (p • L+q • H) := by
  have hi (A D : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure D] :=
    bounded_pair C hm hb (A.prod D)
  have h₁ := integral_mono_ae
    (((integrable_const (2*base)).add (hiJ.comp_fst L)).add (hiJ.comp_snd L))
    ((hi L L).add (hi L L).swap) hll
  have h₂ := integral_mono_ae
    (((integrable_const (2*base)).add (hiJ.comp_fst H)).sub (hiT.comp_fst H))
    ((hi L H).add (hi H L).swap) hlh
  have h₃ := integral_mono_ae (integrable_const (min 0 (j-(q:ℝ)*t)))
    (hiJ.sub (hiT.const_mul (q:ℝ))) hpoint
  have hi₁ (A : Measure ℝ) [IsProbabilityMeasure A] :
      Integrable (fun z : ℝ × ℝ => 2*base+J z.1) (L.prod A) :=
    (integrable_const (2*base)).add (hiJ.comp_fst A)
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply] at h₁ h₂ h₃
  rw [integrated_pair C L L (hi L L) (hi L L),integral_add
    (hi₁ L) (hiJ.comp_snd L),
    integral_add (integrable_const (2*base)) (hiJ.comp_fst L),
    integral_fun_fst,integral_fun_snd,integral_const] at h₁
  rw [integrated_pair C L H (hi L H) (hi H L),integral_sub
    (hi₁ H) (hiT.comp_fst H),
    integral_add (integrable_const (2*base)) (hiJ.comp_fst H),integral_fun_fst,integral_fun_fst,integral_const] at h₂
  rw [integral_sub hiJ (hiT.const_mul (q:ℝ)),integral_const_mul,integral_const] at h₃
  simp only [probReal_univ,one_smul] at h₁ h₂ h₃
  rw [mix_pair C hm hb L H p q]
  have hll' : base + (∫ z, J z ∂L) ≤ pairMean C L L := by linarith
  calc
    _ ≤ base + (p:ℝ)*((∫ z, J z ∂L)-(q:ℝ)*∫ z, T z ∂L)+(q:ℝ)^2*ell := by
      gcongr
    _ = (p:ℝ)^2*(base+∫ z, J z ∂L) + (p:ℝ)*q*(2*base+(∫ z, J z ∂L)-(∫ z, T z ∂L)) +
        (q:ℝ)^2*(base+ell) := by
      have eq : (q:ℝ)=1-(p:ℝ) := by linarith
      rw [eq]; ring
    _ ≤ _ := by gcongr

theorem layer_pointwise {J T j t q : ℝ} (hT : 0 < T) (ht : 0 < t) (hdec : T ≤ t)
    (hinc : j/t ≤ J/T) : min 0 (j-q*t) ≤ J-q*T := by
  have hcross := (div_le_div_iff₀ ht hT).mp hinc
  rcases le_or_gt q (j/t) with hq | hq
  · exact (min_le_left _ _).trans (sub_nonneg.mpr ((le_div_iff₀ hT).mp (hq.trans hinc)))
  · apply (min_le_right _ _).trans
    have hn := (div_lt_iff₀ ht).mp hq
    have hx := mul_nonneg (sub_nonneg.mpr hdec) (sub_nonneg.mpr hn.le)
    nlinarith [mul_pos ht (show 0 < 1 by norm_num)]

#print axioms mix_lower
#print axioms layer_pointwise

end
end OneSamplePricing.Censor
