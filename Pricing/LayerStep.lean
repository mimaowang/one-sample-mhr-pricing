import Pricing.LayerSplit

namespace OneSamplePricing.Censor

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

def layerPenalty (j t ell : ℝ) := ell-(max 0 (t-j+2*ell))^2/(4*(t+ell))

/-- One full descent step for arbitrary independent cap distributions.
The recursive assumption is needed only for laws supported on the upper
layer. Equal cap-price pairs are explicitly included in the sale branch. -/
theorem descend_layer (C : ℝ × ℝ → ℝ) (J T : ℝ → ℝ) (hm : Measurable C)
    {B a u w base ell : ℝ} (hb : ∀ z, |C z| ≤ B)
    (ha : 0 ≤ a) (huw : u ≤ w) (hcut : a*w ≤ u) (hell : ell ≤ 0)
    (hden : 0 < T u+ell) (hcJ : Continuous J) (hcT : Continuous T)
    (hnJ : ∀ z ≥ u, 0 ≤ J z) (hpT : ∀ z ≥ u, 0 < T z)
    (hdT : ∀ z ≥ u, T z ≤ T u) (hrel : ∀ z ≥ u, J u/T u ≤ J z/T z)
    (hpair : ∀ z ≥ u, ∀ v ≥ z, C (z,v)+C (v,z)-2*base =
      if a*v ≤ z then J z + J v else J z - T z)
    (hhigh : ∀ (H : Measure ℝ) [IsProbabilityMeasure H], (∀ᵐ z ∂H, w ≤ z) →
      base+ell ≤ pairMean C H H)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hs : ∀ᵐ z ∂ν, u ≤ z) :
    base+layerPenalty (J u) (T u) ell ≤ pairMean C ν ν := by
  obtain ⟨L,H,p,q,hL,hH,he,hmix,hl,hh⟩ := split_cap_law ν huw hs
  let _ : IsProbabilityMeasure L := hL
  let _ : IsProbabilityMeasure H := hH
  have hlleft (D : Measure ℝ) [IsProbabilityMeasure D] :
      ∀ᵐ z : ℝ × ℝ ∂L.prod D, z.1 ∈ Icc u w :=
    (Measure.quasiMeasurePreserving_fst (μ := L) (ν := D)).tendsto_ae hl
  have hlright : ∀ᵐ z : ℝ × ℝ ∂L.prod L, z.2 ∈ Icc u w :=
    (Measure.quasiMeasurePreserving_snd (μ := L) (ν := L)).tendsto_ae hl
  have hhright : ∀ᵐ z : ℝ × ℝ ∂L.prod H, w ≤ z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := L) (ν := H)).tendsto_ae hh
  have il (f : ℝ → ℝ) (hf : Continuous f) : Integrable f L := by
    have h := hf.continuousOn.integrableOn_Icc (μ := L) (a := u) (b := w)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hl] at h
  have ordered (z v : ℝ) (hz : z ∈ Icc u w) (hv : v ∈ Icc u w) (hzv : z ≤ v) :
      2*base+J z+J v ≤ C (z,v)+C (v,z) := by
    have h := hpair z hz.1 v hzv
    rw [ite_eq_left ((mul_le_mul_of_nonneg_left hv.2 ha).trans (hcut.trans hz.1))] at h
    linarith
  have h₁ : ∀ᵐ z ∂L.prod L, 2*base+J z.1+J z.2 ≤ C z+C z.swap := by
    filter_upwards [hlleft L,hlright] with z hz hv
    change _ ≤ C (z.1,z.2)+C (z.2,z.1)
    rcases le_total z.1 z.2 with h | h
    · exact ordered _ _ hz hv h
    · linarith [ordered _ _ hv hz h]
  have h₂ : ∀ᵐ z ∂L.prod H, 2*base+J z.1-T z.1 ≤ C z+C z.swap := by
    filter_upwards [hlleft H,hhright] with z hz hv
    have h := hpair z.1 hz.1 z.2 (hz.2.trans hv)
    change _ ≤ C (z.1,z.2)+C (z.2,z.1)
    split_ifs at h
    · linarith [hnJ _ (huw.trans hv),hpT _ hz.1]
    · linarith
  have point : ∀ᵐ z ∂L, min 0 (J u-(q:ℝ)*T u) ≤ J z-(q:ℝ)*T z :=
    hl.mono fun z hz => layer_pointwise (hpT z hz.1) (hpT u le_rfl) (hdT z hz.1) (hrel z hz.1)
  have h := mix_lower C hm hb L H p q he base ell (J u) (T u) J T (il _ hcJ) (il _ hcT)
    h₁ h₂ (hhigh H hh) point
  have hq : (1:ℝ)-p=q := by linarith
  have hp₁ : (p:ℝ) ≤ 1 := by linarith [show 0 ≤ (q:ℝ) from q.2]
  have hquad := layer_quadratic (p := (p:ℝ)) (j := J u) (t := T u) p.2 hp₁ hell hden
  rw [hq] at hquad
  rw [hmix]
  unfold layerPenalty
  linarith

#print axioms descend_layer

end
end OneSamplePricing.Censor
