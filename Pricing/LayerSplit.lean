import Pricing.LayerMass

namespace OneSamplePricing.Censor

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

private theorem normalized_piece (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : Set ℝ)
    (d : ℝ) {P : ℝ → Prop} (hd : P d) (h : ∀ᵐ x ∂ν.restrict s, P x) :
    ∃ L : Measure ℝ, IsProbabilityMeasure L ∧ (ν s).toNNReal • L = ν.restrict s ∧
      ∀ᵐ x ∂L, P x := by
  by_cases hz : ν s=0
  · refine ⟨Measure.dirac d,inferInstance,?_,?_⟩
    · simp [hz,Measure.restrict_eq_zero.mpr hz]
    · simpa [ae_dirac_eq] using hd
  · let L := (ν s)⁻¹ • ν.restrict s
    have hp : IsProbabilityMeasure L := ⟨by
      simp [L,ENNReal.inv_mul_cancel hz (measure_ne_top ν s)]⟩
    refine ⟨L,hp,?_,Measure.ae_smul_measure h _⟩
    change ((ν s).toNNReal : ℝ≥0∞) • ((ν s)⁻¹ • ν.restrict s)=_
    rw [ENNReal.coe_toNNReal (measure_ne_top _ _),smul_smul,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]

/-- Split the cap law at w, assigning any atom at w to the lower interval.
For an interval of zero mass we use a point mass with mixture weight zero. -/
theorem split_cap_law (ν : Measure ℝ) [IsProbabilityMeasure ν] {u w : ℝ} (huw : u ≤ w)
    (hu : ∀ᵐ x ∂ν, u ≤ x) :
    ∃ (L H : Measure ℝ) (p q : ℝ≥0), IsProbabilityMeasure L ∧ IsProbabilityMeasure H ∧
      (p:ℝ)+q=1 ∧ ν=p • L+q • H ∧ (∀ᵐ x ∂L, x ∈ Icc u w) ∧ (∀ᵐ x ∂H, w ≤ x) := by
  have hl : ∀ᵐ x ∂ν.restrict (Iic w), x ∈ Icc u w := by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Iic] with x hx hw
    exact ⟨hx,hw⟩
  have hh : ∀ᵐ x ∂ν.restrict (Iic w)ᶜ, w ≤ x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
    exact (lt_of_not_ge (show ¬ x ≤ w from hx)).le
  obtain ⟨L,hL,eL,sL⟩ := normalized_piece ν (Iic w) u ⟨le_rfl,huw⟩ hl
  obtain ⟨H,hH,eH,sH⟩ := normalized_piece ν (Iic w)ᶜ w le_rfl hh
  refine ⟨L,H,(ν (Iic w)).toNNReal,(ν (Iic w)ᶜ).toNNReal,hL,hH,?_,?_,sL,sH⟩
  · change (ν (Iic w)).toReal+(ν (Iic w)ᶜ).toReal=1
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl measurableSet_Iic,measure_univ,ENNReal.toReal_one]
  · rw [eL,eH,Measure.restrict_add_restrict_compl measurableSet_Iic]

#print axioms split_cap_law

end
end OneSamplePricing.Censor
