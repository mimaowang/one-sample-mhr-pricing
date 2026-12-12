import Pricing.PostedCensor

namespace OneSamplePricing.Normalization

open MeasureTheory ProbabilityTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

theorem scaled_tail (μ : Measure ℝ) {d : ℝ} (hd : 0 < d) (p : ℝ) :
    (μ.map (fun s => d*s)) (Ici p) = μ (Ici (p/d)) := by
  rw [Measure.map_apply (show Measurable (fun s : ℝ => d*s) from measurable_const.mul measurable_id)
    measurableSet_Ici]
  congr 1
  ext s
  change p ≤ d*s ↔ p/d ≤ s
  rw [div_le_iff₀ hd, mul_comm d s]

def scale (F : ValueDistribution) (d : ℝ) (hd : 0 < d) : ValueDistribution where
  measure := F.measure.map (fun s => d*s)
  probability := by
    let _ := F.probability
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const.mul measurable_id).aemeasurable).mpr inferInstance
  nonnegative_support := by
    rw [Measure.map_apply (show Measurable (fun s : ℝ => d*s) from measurable_const.mul measurable_id)
      measurableSet_Iio]
    have he : (fun s : ℝ => d*s) ⁻¹' Iio 0 = Iio 0 := by
      ext x
      change d*x < 0 ↔ x < 0
      constructor
      · intro h
        by_contra! hx
        exact h.not_ge (mul_nonneg hd.le hx)
      · exact mul_neg_of_pos_of_neg hd
    rw [he]
    exact F.nonnegative_support
  monopoly_bounded := by
    refine ⟨d*F.monopolyRevenue,?_⟩
    rintro _ ⟨p,rfl⟩
    dsimp only
    rw [scaled_tail F.measure hd]
    have h := le_ciSup F.monopoly_bounded (⟨(p:ℝ)/d,div_nonneg p.property hd.le⟩ : {q : ℝ // 0 ≤ q})
    change (p:ℝ)/d*F.saleProbability ((p:ℝ)/d) ≤ F.monopolyRevenue at h
    calc
      _ = d*((p:ℝ)/d*F.saleProbability ((p:ℝ)/d)) := by
        unfold ValueDistribution.saleProbability
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le

theorem scale_sale (F : ValueDistribution) {d : ℝ} (hd : 0 < d) (p : ℝ) :
    (scale F d hd).saleProbability p = F.saleProbability (p/d) := by
  simp only [scale, ValueDistribution.saleProbability, scaled_tail _ hd]

theorem scale_mhr (F : ValueDistribution) (hm : F.IsMHR) {d : ℝ} (hd : 0 < d) :
    (scale F d hd).IsMHR := by
  intro x y t ht ht'
  simp only [scale_sale]
  rw [show (t*x+(1-t)*y)/d=t*(x/d)+(1-t)*(y/d) by ring]
  exact hm _ _ _ ht ht'

theorem scale_monopoly (F : ValueDistribution) {d : ℝ} (hd : 0 < d) :
    (scale F d hd).monopolyRevenue = d*F.monopolyRevenue := by
  let G := scale F d hd
  apply le_antisymm
  · apply ciSup_le
    intro p
    rw [scale_sale]
    have h := le_ciSup F.monopoly_bounded (⟨(p:ℝ)/d,div_nonneg p.property hd.le⟩ : {q : ℝ // 0 ≤ q})
    change (p:ℝ)/d*F.saleProbability ((p:ℝ)/d) ≤ _ at h
    calc
      _ = d*((p:ℝ)/d*F.saleProbability ((p:ℝ)/d)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le
  · apply (le_div_iff₀' hd).mp
    apply ciSup_le
    intro p
    apply (le_div_iff₀ hd).mpr
    have h := le_ciSup G.monopoly_bounded (⟨d*p.val,mul_nonneg hd.le p.property⟩ : {q : ℝ // 0 ≤ q})
    change d*p.val*(scale F d hd).saleProbability (d*p.val) ≤ (scale F d hd).monopolyRevenue at h
    rw [scale_sale, show d*p.val/d=p.val by field_simp] at h
    calc
      _ = d*p.val*F.saleProbability p.val := by ring
      _ ≤ _ := h

theorem scale_fixedRevenue (F : ValueDistribution) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    fixedRevenue (scale F d hd) a = ENNReal.ofReal d * fixedRevenue F a := by
  let G := scale F d hd
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal ((s*a)*G.saleProbability (s*a))) :=
    ((measurable_id.mul_const a).mul ((Shape.sale_antitone G).measurable.comp
      (measurable_id.mul_const a))).ennreal_ofReal
  change ∫⁻ s, ENNReal.ofReal ((s*a)*G.saleProbability (s*a)) ∂F.measure.map (fun s => d*s) = _
  rw [lintegral_map hm (show Measurable (fun s : ℝ => d*s) from measurable_const.mul measurable_id)]
  have h (s : ℝ) : ENNReal.ofReal ((d*s*a)*G.saleProbability (d*s*a)) =
      ENNReal.ofReal d * ENNReal.ofReal ((s*a)*F.saleProbability (s*a)) := by
    change ENNReal.ofReal ((d*s*a)*(scale F d hd).saleProbability (d*s*a)) = _
    rw [scale_sale,show d*s*a/d=s*a by field_simp, ← ENNReal.ofReal_mul hd.le]
    congr 1
    ring
  simp_rw [h]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

#print axioms scale_mhr
#print axioms scale_monopoly
#print axioms scale_fixedRevenue

end
end OneSamplePricing.Normalization
