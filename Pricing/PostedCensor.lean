import Pricing.CensorLaw
import Pricing.CensorExpectation

namespace OneSamplePricing.Censor

open MeasureTheory ProbabilityTheory Set Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

def positivePrice (F : ValueDistribution) (p : ℝ) := max 0 (p*F.saleProbability p)

theorem positivePrice_measurable (F : ValueDistribution) : Measurable (positivePrice F) :=
  measurable_const.max (measurable_id.mul (Shape.sale_antitone F).measurable)

theorem opt_nonnegative (F : ValueDistribution) : 0 ≤ F.monopolyRevenue := by
  have hh := le_ciSup F.monopoly_bounded (⟨0, le_rfl⟩ : {p : ℝ // 0 ≤ p})
  change 0 * F.saleProbability 0 ≤ F.monopolyRevenue at hh
  simpa using hh

theorem positivePrice_bounded (F : ValueDistribution) (p : ℝ) :
    |positivePrice F p| ≤ F.monopolyRevenue := by
  have h : 0 ≤ positivePrice F p := le_max_left _ _
  rw [abs_of_nonneg h, positivePrice]
  apply max_le (opt_nonnegative F)
  by_cases hp : 0 ≤ p
  · exact le_ciSup F.monopoly_bounded (⟨p,hp⟩ : {p : ℝ // 0 ≤ p})
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) ENNReal.toReal_nonneg).trans
      (opt_nonnegative F)

private theorem positive_ofReal (F : ValueDistribution) (p : ℝ) :
    ENNReal.ofReal (positivePrice F p) = ENNReal.ofReal (p*F.saleProbability p) := by
  rcases le_total 0 (p*F.saleProbability p) with h | h
  · simp [positivePrice, max_eq_right h]
  · simp [positivePrice, max_eq_left h, ENNReal.ofReal_eq_zero.mpr h]

private theorem buyer_cap_integral (F : ValueDistribution) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ν (Ici 0)=1) (p : ℝ) :
    ENNReal.ofReal (p*(minMarket F ν hn).saleProbability p) =
      ∫⁻ w, ENNReal.ofReal (if p ≤ w then positivePrice F p else 0) ∂ν := by
  rw [minMarket_sale, ← mul_assoc, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have heq : (fun w : ℝ => ENNReal.ofReal (if p ≤ w then positivePrice F p else 0)) =
      (Ici p).indicator (fun _ => ENNReal.ofReal (positivePrice F p)) := by
    funext w
    by_cases hw : p ≤ w <;> simp [Set.indicator, hw]
  rw [heq, lintegral_indicator measurableSet_Ici, setLIntegral_const, positive_ofReal]

private theorem measurable_three {Ω : Type*} [MeasurableSpace Ω] (F : ValueDistribution)
    (a : ℝ) {s z w : Ω → ℝ} (hs : Measurable s) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x => pay a (positivePrice F) (s x) (z x) (w x)) := by
  have hp : Measurable (fun x => a*min (s x) (z x)) := measurable_const.mul (hs.min hz)
  exact Measurable.ite (measurableSet_le hp hw) ((positivePrice_measurable F).comp hp) measurable_const

/-- Compute revenue in the capped market by averaging the payoff for fixed
sample and buyer caps over two independent draws from the cap law. -/
theorem minMarket_fixedRevenue (F : ValueDistribution) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ν (Ici 0)=1) (a : ℝ) :
    fixedRevenue (minMarket F ν hn) a =
      ∫⁻ zw : ℝ × ℝ, (∫⁻ s, ENNReal.ofReal (pay a (positivePrice F) s zw.1 zw.2) ∂F.measure)
        ∂ν.prod ν := by
  let _ := F.probability
  let G := minMarket F ν hn
  let f (s z w : ℝ) := ENNReal.ofReal (pay a (positivePrice F) s z w)
  have mg : Measurable (fun s : ℝ => ENNReal.ofReal ((s*a)*G.saleProbability (s*a))) :=
    ((measurable_id.mul_const a).mul ((Shape.sale_antitone G).measurable.comp
      (measurable_id.mul_const a))).ennreal_ofReal
  have hm₁ : Measurable (fun x : (ℝ × ℝ) × ℝ => f x.1.1 x.1.2 x.2) :=
    (measurable_three F a (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd).ennreal_ofReal
  have hm₂ : Measurable (fun x : (ℝ × ℝ) × ℝ => f x.2 x.1.1 x.1.2) :=
    (measurable_three F a measurable_snd (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)).ennreal_ofReal
  change ∫⁻ s, ENNReal.ofReal ((s*a)*G.saleProbability (s*a))
    ∂(F.measure.prod ν).map (fun x : ℝ × ℝ => min x.1 x.2) = _
  rw [lintegral_map mg (measurable_fst.min measurable_snd)]
  have he (s z : ℝ) : ENNReal.ofReal ((min s z*a)*G.saleProbability (min s z*a)) =
      ∫⁻ w, f s z w ∂ν := by
    rw [mul_comm (min s z) a]
    exact buyer_cap_integral F ν hn _
  simp_rw [he]
  rw [lintegral_prod _ hm₁.lintegral_prod_right'.aemeasurable,
    lintegral_lintegral_swap hm₁.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hm₂.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro z
  exact lintegral_lintegral_swap
    (measurable_three F a measurable_fst measurable_const measurable_snd).ennreal_ofReal.aemeasurable

theorem minMarket_real_revenue (F : ValueDistribution) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ν (Ici 0)=1) (a : ℝ) :
    fixedRevenue (minMarket F ν hn) a = ENNReal.ofReal
      (∫ zw : ℝ × ℝ, cappedExpected F.measure a (positivePrice F) zw.1 zw.2 ∂ν.prod ν) := by
  let _ := F.probability
  let C (zw : ℝ × ℝ) := cappedExpected F.measure a (positivePrice F) zw.1 zw.2
  have hp (s z w : ℝ) : 0 ≤ pay a (positivePrice F) s z w := by
    unfold pay; split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
  have hb (s z w : ℝ) : |pay a (positivePrice F) s z w| ≤ F.monopolyRevenue := by
    unfold pay
    split_ifs
    · exact positivePrice_bounded F _
    · simpa only [abs_zero] using opt_nonnegative F
  have hbound (zw : ℝ × ℝ) : ‖C zw‖ ≤ F.monopolyRevenue := by
    have h := norm_integral_le_of_norm_le_const (μ := F.measure)
      (.of_forall fun s => show ‖pay a (positivePrice F) s zw.1 zw.2‖ ≤ _ from hb _ _ _)
    simpa [C, cappedExpected] using h
  have hi : Integrable C (ν.prod ν) := (integrable_const F.monopolyRevenue).mono'
    (capped_measurable F.measure (positivePrice_measurable F)).aestronglyMeasurable (.of_forall hbound)
  rw [minMarket_fixedRevenue, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun zw => integral_nonneg fun s => hp s zw.1 zw.2)]
  apply lintegral_congr
  intro zw
  apply Eq.symm
  apply ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun s => hp s zw.1 zw.2)
  exact (integrable_const F.monopolyRevenue).mono'
    (measurable_three F a measurable_id measurable_const measurable_const).aestronglyMeasurable
    (.of_forall fun s => hb s zw.1 zw.2)

#print axioms minMarket_fixedRevenue
#print axioms minMarket_real_revenue

end
end OneSamplePricing.Censor
