import Pricing.SaddleTarget
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace OneSamplePricing.Quantile

open MeasureTheory ProbabilityTheory Set Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped Topology ENNReal
noncomputable section

private theorem anti (F : ValueDistribution) : Antitone F.saleProbability := by
  let _ := F.probability
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr h))

private theorem tail_le_one (F : ValueDistribution) (x : ℝ) : F.saleProbability x ≤ 1 := by
  let _ := F.probability
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact prob_le_one

private def mirror (F : ValueDistribution) := F.measure.map (fun x : ℝ => -x)

theorem reflected_cdf (F : ValueDistribution) (x : ℝ) :
    ProbabilityTheory.cdf (mirror F) (-x) = F.saleProbability x := by
  let _ := F.probability
  have : IsProbabilityMeasure (mirror F) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, measureReal_def, mirror, Measure.map_apply measurable_neg measurableSet_Iic]
  congr 1
  change F.measure ((fun x : ℝ => -x) ⁻¹' Iic (-x)) = F.measure (Ici x)
  congr 1
  ext s
  simp

theorem sale_left_continuous (F : ValueDistribution) (x : ℝ) :
    ContinuousWithinAt F.saleProbability (Iic x) x := by
  have h := (ProbabilityTheory.cdf (mirror F)).right_continuous (-x)
  have heq : F.saleProbability = fun y => ProbabilityTheory.cdf (mirror F) (-y) :=
    funext fun y => (reflected_cdf F y).symm
  rw [heq]
  exact h.comp continuous_neg.continuousWithinAt
    (fun y hy => show -x ≤ -y from neg_le_neg (show y ≤ x from hy))

theorem sale_atTop (F : ValueDistribution) : Tendsto F.saleProbability atTop (𝓝 0) := by
  have h := (tendsto_cdf_atBot (mirror F)).comp tendsto_neg_atTop_atBot
  exact h.congr (fun x => reflected_cdf F x)

def raw (F : ValueDistribution) (t : ℝ) : ℝ := sSup {x | t ≤ F.saleProbability x}

theorem le_raw_iff (F : ValueDistribution) {t : ℝ} (ht : t ∈ Ioc 0 1) (x : ℝ) :
    x ≤ raw F t ↔ t ≤ F.saleProbability x := by
  let A := {y | t ≤ F.saleProbability y}
  have hnon : A.Nonempty := ⟨0, by simpa [A, sale_zero] using ht.2⟩
  obtain ⟨B, hb⟩ := ((sale_atTop F).eventually_lt_const ht.1).exists
  have hbd : BddAbove A := by
    refine ⟨B, ?_⟩
    intro y hy
    by_contra! h
    exact hb.not_ge ((show t ≤ F.saleProbability y from hy).trans (anti F h.le))
  have hq : t ≤ F.saleProbability (raw F t) := by
    have hcont := (sale_left_continuous F (raw F t)).mono Iio_subset_Iic_self
    apply ge_of_tendsto hcont
    apply eventually_nhdsWithin_of_forall
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (lt_csSup_iff hbd hnon).mp (show y < sSup A from hy)
    exact (show t ≤ F.saleProbability z from hz).trans (anti F hyz.le)
  exact ⟨fun h => hq.trans (anti F h), fun h => le_csSup hbd (show x ∈ A from h)⟩

def value (F : ValueDistribution) (t : ℝ) : ℝ := if t ∈ Ioc 0 1 then raw F t else 0

theorem le_value_iff (F : ValueDistribution) {t : ℝ} (ht : t ∈ Ioc 0 1) (x : ℝ) :
    x ≤ value F t ↔ t ≤ F.saleProbability x := by simp [value, ht, le_raw_iff F ht]

theorem value_measurable (F : ValueDistribution) : Measurable (value F) := by
  refine measurable_of_Ici fun x => ?_
  have heq : value F ⁻¹' Ici x =
      (Ioc 0 1 ∩ Iic (F.saleProbability x)) ∪ ((Ioc 0 1)ᶜ ∩ {t : ℝ | x ≤ 0}) := by
    ext t
    change x ≤ value F t ↔ ((t ∈ Ioc 0 1 ∧ t ≤ F.saleProbability x) ∨
      (t ∉ Ioc 0 1 ∧ x ≤ 0))
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · simp only [ht, true_and, not_true_eq_false, false_and, or_false]
      exact le_value_iff F ht x
    · simp only [ht, false_and, not_false_eq_true, true_and, false_or,
        value, ite_false]
  rw [heq]
  exact (measurableSet_Ioc.inter measurableSet_Iic).union
    (measurableSet_Ioc.compl.inter (MeasurableSet.const _))

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

theorem value_law (F : ValueDistribution) : uniform.map (value F) = F.measure := by
  let _ := F.probability
  have : IsProbabilityMeasure (uniform.map (value F)) :=
    (Measure.isProbabilityMeasure_map_iff (value_measurable F).aemeasurable).mpr inferInstance
  apply Measure.ext_of_Ici
  intro x
  rw [Measure.map_apply (value_measurable F) measurableSet_Ici, uniform,
    Measure.restrict_apply ((value_measurable F) measurableSet_Ici)]
  have heq : value F ⁻¹' Ici x ∩ Ioc 0 1 = Ioc 0 (F.saleProbability x) := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.2.1, (le_value_iff F ht.2 x).mp ht.1⟩
    · intro ht
      have h : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1, ht.2.trans (tail_le_one F x)⟩
      exact ⟨(le_value_iff F h x).mpr ht.2, h⟩
  rw [heq, Real.volume_Ioc, sub_zero, ValueDistribution.saleProbability,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Suppose G has lower survival than F up to c and the same survival above c.
If the revenue from a sample in [0, c] is nondecreasing in that sample under
G, the rule with multiplier a earns at most as much under G as under F. -/
theorem lower_body_revenue (F G : ValueDistribution) (a c : ℝ) (ha : 0 ≤ a)
    (hdom : ∀ x, G.saleProbability x ≤ F.saleProbability x)
    (htail : ∀ x, c < x → G.saleProbability x = F.saleProbability x)
    (hmono : MonotoneOn (fun s => (s*a)*G.saleProbability (s*a)) (Icc 0 c)) :
    fixedRevenue G a ≤ fixedRevenue F a := by
  have hm (D : ValueDistribution) :
      Measurable (fun s : ℝ => ENNReal.ofReal ((s*a)*D.saleProbability (s*a))) :=
    ((measurable_id.mul_const a).mul ((anti D).measurable.comp (measurable_id.mul_const a))).ennreal_ofReal
  unfold fixedRevenue
  rw [← value_law G, ← value_law F, lintegral_map (hm G) (value_measurable G),
    lintegral_map (hm F) (value_measurable F)]
  apply lintegral_mono_ae
  have hgood : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hgood] with t ht
  have hv (D : ValueDistribution) : t ≤ D.saleProbability (value D t) :=
    (le_value_iff D ht _).mp le_rfl
  have hcmp : value G t ≤ value F t := (le_value_iff F ht _).mpr ((hv G).trans (hdom _))
  have hpos (D : ValueDistribution) : 0 ≤ value D t :=
    (le_value_iff D ht 0).mpr (by simpa [sale_zero] using ht.2)
  apply ENNReal.ofReal_le_ofReal
  have hex : value G t*a*G.saleProbability (value G t*a) ≤ value F t*a*G.saleProbability (value F t*a) := by
    rcases le_or_gt (value F t) c with h | h
    · exact hmono ⟨hpos G, hcmp.trans h⟩ ⟨hpos F, h⟩ hcmp
    · have he : value G t = value F t := le_antisymm hcmp ((le_value_iff G ht _).mpr
        (by rw [htail _ h]; exact hv F))
      rw [he]
  exact hex.trans (mul_le_mul_of_nonneg_left (hdom _) (mul_nonneg (hpos F) ha))

#print axioms value_law
#print axioms lower_body_revenue

end
end OneSamplePricing.Quantile
