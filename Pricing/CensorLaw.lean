import Pricing.QuantileReduction
import Pricing.CensorComparison
import Pricing.MarketShape

namespace OneSamplePricing.Censor

open MeasureTheory ProbabilityTheory Set Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped Topology ENNReal
noncomputable section

/-- A left-continuous survival specification, with the endpoint included in
the sale probability. Reflection constructs its probability measure. -/
structure TailLaw where
  S : ℝ → ℝ
  nonnegative : ∀ x, 0 ≤ S x
  anti : Antitone S
  left : ∀ x, ContinuousWithinAt S (Iic x) x
  atBot_one : Tendsto S atBot (𝓝 1)
  atTop_zero : Tendsto S atTop (𝓝 0)

def TailLaw.reflected (L : TailLaw) : StieltjesFunction ℝ where
  toFun x := L.S (-x)
  mono' := fun _ _ h => L.anti (neg_le_neg h)
  right_continuous' x := (L.left (-x)).comp continuous_neg.continuousWithinAt
    (fun y hy => show -y ≤ -x from neg_le_neg (show x ≤ y from hy))

def TailLaw.law (L : TailLaw) := L.reflected.measure.map (fun x : ℝ => -x)

private theorem TailLaw.refl_atBot (L : TailLaw) : Tendsto L.reflected atBot (𝓝 0) :=
  L.atTop_zero.comp tendsto_neg_atBot_atTop

private theorem TailLaw.refl_atTop (L : TailLaw) : Tendsto L.reflected atTop (𝓝 1) :=
  L.atBot_one.comp tendsto_neg_atTop_atBot

instance (L : TailLaw) : IsProbabilityMeasure L.law := by
  have : IsProbabilityMeasure L.reflected.measure :=
    ⟨by rw [StieltjesFunction.measure_univ _ L.refl_atBot L.refl_atTop, sub_zero, ENNReal.ofReal_one]⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr this

theorem TailLaw.realize (L : TailLaw) (x : ℝ) :
    L.law (Ici x) = ENNReal.ofReal (L.S x) := by
  rw [TailLaw.law, Measure.map_apply measurable_neg measurableSet_Ici,
    show (fun v : ℝ => -v) ⁻¹' Ici x = Iic (-x) by ext; simp,
    StieltjesFunction.measure_Iic _ L.refl_atBot, sub_zero]
  simp [TailLaw.reflected]

/-- Truncating a residual survival at a finite cap realizes it with all
remaining probability at that cap. The residual is read only to the right of c. -/
def boundedTail (Q : ℝ → ℝ) (c M : ℝ) (hcM : c ≤ M) (hQc : Q c = 1)
    (hQ : ∀ x ∈ Ici c, 0 ≤ Q x) (hanti : AntitoneOn Q (Ici c))
    (hleft : ∀ x, ContinuousWithinAt Q (Iic x) x) : TailLaw where
  S x := if x ≤ M then Q (max x c) else 0
  nonnegative x := by split_ifs <;> first | exact hQ _ (le_max_right x c) | exact le_rfl
  anti := by
    intro x y hxy
    change (if y ≤ M then Q (max y c) else 0) ≤ (if x ≤ M then Q (max x c) else 0)
    by_cases hy : y ≤ M
    · simp only [ite_eq_left hy, ite_eq_left (hxy.trans hy)]
      exact hanti (le_max_right x c) (le_max_right y c) (max_le_max_right c hxy)
    · rw [ite_eq_right hy]
      split_ifs <;> first | exact hQ _ (le_max_right x c) | exact le_rfl
  left x := by
    by_cases hx : x ≤ M
    · have hm : ContinuousWithinAt (fun z => Q (max z c)) (Iic x) x :=
        (hleft (max x c)).comp (f := fun z : ℝ => max z c) (x := x) (s := Iic x)
          (show ContinuousWithinAt (fun z : ℝ => max z c) (Iic x) x from
            (continuous_id.max continuous_const).continuousWithinAt)
          (fun y hy => show max y c ≤ max x c from max_le_max_right _ (show y ≤ x from hy))
      apply hm.congr
      · intro y hy
        exact ite_eq_left (le_trans hy hx)
      · exact ite_eq_left hx
    · have hnear : ∀ᶠ y in 𝓝[Iic x] x, ¬ y ≤ M :=
        ((eventually_gt_nhds (lt_of_not_ge hx)).filter_mono nhdsWithin_le_nhds).mono
          fun _ h => not_le.mpr h
      apply continuousWithinAt_const.congr_of_eventuallyEq
      · exact hnear.mono fun _ hy => ite_eq_right hy
      · exact ite_eq_right hx
  atBot_one := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot c] with x hx
    simp [hx.trans hcM, max_eq_right hx, hQc]
  atTop_zero := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop M] with x hx
    simp [not_le.mpr hx]

def minMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun z => min z.1 z.2)

instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (minMeasure μ ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr inferInstance

theorem minMeasure_tail (μ ν : Measure ℝ) [SFinite ν] (p : ℝ) :
    minMeasure μ ν (Ici p) = μ (Ici p)*ν (Ici p) := by
  rw [minMeasure, Measure.map_apply (measurable_fst.min measurable_snd) measurableSet_Ici,
    show (fun z : ℝ × ℝ => min z.1 z.2) ⁻¹' Ici p = Ici p ×ˢ Ici p by
      ext z
      change p ≤ min z.1 z.2 ↔ p ≤ z.1 ∧ p ≤ z.2
      exact le_min_iff,
    Measure.prod_prod]

def minMarket (F : ValueDistribution) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ν (Ici 0) = 1) : ValueDistribution where
  measure := minMeasure F.measure ν
  probability := by let _ := F.probability; infer_instance
  nonnegative_support := by
    let _ := F.probability
    have hF : F.measure (Ici 0) = 1 := by
      rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), F.nonnegative_support]
      simp
    rw [← compl_Ici, measure_compl measurableSet_Ici (measure_ne_top _ _), minMeasure_tail, hF, hn]
    simp
  monopoly_bounded := by
    let _ := F.probability
    refine ⟨F.monopolyRevenue, ?_⟩
    rintro _ ⟨p, rfl⟩
    change (p : ℝ) * (minMeasure F.measure ν (Ici ↑p)).toReal ≤ _
    rw [minMeasure_tail, ENNReal.toReal_mul]
    have hν : (ν (Ici ↑p)).toReal ≤ 1 := by
      apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
      rw [ENNReal.ofReal_one]
      exact prob_le_one
    apply le_trans _ (le_ciSup F.monopoly_bounded p)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ENNReal.toReal_nonneg hν) p.property

theorem minMarket_sale (F : ValueDistribution) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ν (Ici 0) = 1) (p : ℝ) :
    (minMarket F ν hn).saleProbability p = F.saleProbability p*(ν (Ici p)).toReal := by
  simp only [ValueDistribution.saleProbability, minMarket, minMeasure_tail, ENNReal.toReal_mul]

#print axioms TailLaw.realize
#print axioms minMarket_sale

end
end OneSamplePricing.Censor
