import EconCSLib.OpenProblem.New.RevelationGapMHRPricing.Problem

namespace OneSamplePricing

open MeasureTheory ProbabilityTheory
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal

noncomputable section

/-- For a positive observed value, the price is distributed as the observation
times a random multiplier whose law is the price distribution at sample one. -/
theorem priceLaw_of_pos (P : ExtendedSamplePricing) {s : ℝ} (hs : 0 < s) :
    P.price s = Measure.map (fun u : ℝ => s * u) (P.price 1) := by
  simpa using (P.scale_invariant s hs 1 zero_le_one).symm

private theorem measurablePostedRevenue (F : ValueDistribution) :
    Measurable (fun p : ℝ => ENNReal.ofReal (p * F.saleProbability p)) := by
  let _ := F.probability
  have h : Antitone F.saleProbability := by
    intro a b hab
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))
  exact (measurable_id.mul h.measurable).ennreal_ofReal

/-- At a positive sample, compute expected revenue using the multiplier law at
sample 1. The sale probability includes buyers whose value equals the price. -/
theorem conditionalRevenue_of_pos (P : ExtendedSamplePricing) (F : ValueDistribution)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ p, ENNReal.ofReal (p * F.saleProbability p) ∂P.price s) =
      ∫⁻ u, ENNReal.ofReal ((s * u) * F.saleProbability (s * u)) ∂P.price 1 := by
  rw [priceLaw_of_pos P hs]
  exact lintegral_map (measurablePostedRevenue F) (measurable_const.mul measurable_id)

/-- A scale-invariant finite price law at sample zero must concentrate at zero.
All its positive tails have the same mass; the tails tending to infinity have mass zero. -/
theorem priceAtZero_ae (P : ExtendedSamplePricing) : ∀ᵐ p ∂P.price 0, p = 0 := by
  let _ := P.price_isProbability
  have tail (x : ℝ) (hx : 0 < x) : P.price 0 (Set.Ici x) = P.price 0 (Set.Ici 1) := by
    have h := P.scale_invariant x hx 0 (le_refl _)
    rw [mul_zero] at h
    have hm : Measurable (fun p : ℝ => x * p) := measurable_const.mul measurable_id
    conv_lhs => rw [← h, Measure.map_apply hm measurableSet_Ici]
    congr 1
    ext p
    change x ≤ x * p ↔ 1 ≤ p
    simpa using (mul_le_mul_iff_right₀ hx (b := (1 : ℝ)) (c := p))
  let sets (n : ℕ) := Set.Ici ((n : ℝ) + 1)
  have hanti : Antitone sets := by
    intro i j hij
    exact Set.Ici_subset_Ici.mpr (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hempty : (⋂ n, sets n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hnx : (n : ℝ) + 1 ≤ x := Set.mem_iInter.mp h n
    linarith
  have hzero : P.price 0 (Set.Ici 1) = 0 := by
    have hint := hanti.measure_iInter (μ := P.price 0)
      (fun _ => measurableSet_Ici.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
    have htail (n : ℕ) : P.price 0 (sets n) = P.price 0 (Set.Ici 1) :=
      tail _ (by positivity)
    simpa [hempty, htail] using hint.symm
  have hall : ∀ᵐ p ∂P.price 0, ∀ n : ℕ, p < 1 / ((n : ℝ) + 1) := by
    refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
    simpa only [not_lt, Set.Ici] using (tail (1 / ((n : ℝ) + 1)) (by positivity)).trans hzero
  have hpos : ∀ᵐ p ∂P.price 0, 0 ≤ p := by
    simpa only [ae_iff, not_le, Set.Iio] using P.price_nonnegative 0
  filter_upwards [hall, hpos] with p hp hp₀
  apply le_antisymm _ hp₀
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact (hp n).asymm hn

/-- Expected revenue for every admissible distribution, allowing a zero or endpoint
atom. The same multiplier law is used under every observed sample and every prior. -/
theorem revenue_eq_multiplier (P : ExtendedSamplePricing) (F : ValueDistribution) :
    P.revenue F = ∫⁻ s, (∫⁻ u, ENNReal.ofReal ((s * u) * F.saleProbability (s * u))
      ∂P.price 1) ∂F.measure := by
  have hnonnegative : ∀ᵐ s ∂F.measure, 0 ≤ s := by
    simpa only [ae_iff, not_le, Set.Iio] using F.nonnegative_support
  apply lintegral_congr_ae
  filter_upwards [hnonnegative] with s hs
  rcases hs.eq_or_lt with h | h
  · subst s
    have hzero : (∫⁻ p, ENNReal.ofReal (p * F.saleProbability p) ∂P.price 0) = 0 := by
      calc
        _ = ∫⁻ _, (0 : ℝ≥0∞) ∂P.price 0 := by
          apply lintegral_congr_ae
          filter_upwards [priceAtZero_ae P] with p hp
          simp [hp]
        _ = 0 := by simp
    simpa using hzero
  · exact conditionalRevenue_of_pos P F h

/-- A distribution over nonnegative multipliers defines a scale-invariant
pricing rule. It assigns price zero to negative samples, which have probability
zero under every admissible prior. -/
def pricingOfMultiplier (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    ExtendedSamplePricing := by
  let k : Kernel ℝ ℝ := {
    toFun := fun s => μ.map (fun u : ℝ => max s 0 * u)
    measurable' := by
      apply Measure.measurable_of_measurable_coe
      intro t ht
      have hf (s : ℝ) : Measurable (fun u : ℝ => max s 0 * u) := measurable_const.mul measurable_id
      simp_rw [Measure.map_apply (hf _) ht]
      have hj : Measurable (fun z : ℝ × ℝ => max z.1 0 * z.2) :=
        (measurable_fst.max measurable_const).mul measurable_snd
      exact measurable_measure_prodMk_left (ν := μ) (hj ht) }
  exact {
    price := k
    price_isProbability := ⟨fun s => Measure.isProbabilityMeasure_map_iff
      (f := fun u : ℝ => max s 0 * u) (measurable_const.mul measurable_id).aemeasurable |>.mpr inferInstance⟩
    price_nonnegative := by
      intro s
      change μ.map (fun u : ℝ => max s 0 * u) (Set.Iio 0) = 0
      have hf : Measurable (fun u : ℝ => max s 0 * u) := measurable_const.mul measurable_id
      rw [Measure.map_apply hf measurableSet_Iio]
      apply measure_mono_null _ hμ
      intro u hu
      change max s 0 * u < 0 at hu
      exact lt_of_not_ge fun hu₀ => hu.not_ge (mul_nonneg (le_max_right _ _) hu₀)
    scale_invariant := by
      intro c hc s hs
      change (μ.map (fun u : ℝ => max s 0 * u)).map (fun p : ℝ => c * p) =
        μ.map (fun u : ℝ => max (c * s) 0 * u)
      rw [max_eq_left hs, max_eq_left (mul_nonneg hc.le hs)]
      have hc' : Measurable (fun p : ℝ => c * p) := measurable_const.mul measurable_id
      have hs' : Measurable (fun u : ℝ => s * u) := measurable_const.mul measurable_id
      rw [Measure.map_map hc' hs']
      simp only [Function.comp_def, mul_assoc] }

/-- A factor β ≥ 1 is achievable by scale-invariant sample pricing on D exactly
when one distribution over nonnegative multipliers meets the revenue bound
for every prior in D. -/
theorem truthfulGuarantee_iff_multiplier (D : DistributionFamily) (β : ℝ) :
    FamilyTruthfulGuarantee D β ↔ 1 ≤ β ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ∀ F ∈ D,
        ENNReal.ofReal F.monopolyRevenue ≤ ENNReal.ofReal β *
          ∫⁻ s, (∫⁻ u, ENNReal.ofReal ((s * u) * F.saleProbability (s * u)) ∂μ) ∂F.measure := by
  constructor
  · rintro ⟨hβ, P, hP⟩
    let _ := P.price_isProbability
    refine ⟨hβ, P.price 1, inferInstance, P.price_nonnegative 1, ?_⟩
    intro F hF
    rw [← revenue_eq_multiplier]
    exact hP F hF
  · rintro ⟨hβ, μ, hprob, hμ, hbound⟩
    let P := pricingOfMultiplier μ hμ
    have hunit : P.price 1 = μ := by
      change μ.map (fun u : ℝ => max 1 0 * u) = μ
      simp
    refine ⟨hβ, P, fun F hF => ?_⟩
    simpa only [revenue_eq_multiplier, hunit] using hbound F hF

#print axioms truthfulGuarantee_iff_multiplier

end

end OneSamplePricing
