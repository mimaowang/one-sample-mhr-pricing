import Pricing.PayoffIntegral

namespace OneSamplePricing.TwoRate

open MeasureTheory Real Set Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

theorem excess_mean {k b : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) :
    (∫⁻ s, ENNReal.ofReal (max 0 (s-1)) ∂(market k b hk hk' hb).measure) =
      ENNReal.ofReal (exp (-k)/b) := by
  let F := market k b hk hk' hb
  have hb₀ : 0 < b := by linarith
  have hm : Measurable (fun x : ℝ => max 0 (x-1)) := measurable_const.max (measurable_id.sub_const 1)
  rw [lintegral_eq_lintegral_meas_le F.measure (.of_forall fun s => le_max_left 0 (s-1)) hm.aemeasurable]
  have htail (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : F.measure {x : ℝ | t ≤ max 0 (x-1)} =
      ENNReal.ofReal (exp (-k)*exp (-b*t)) := by
    have he : {x : ℝ | t ≤ max 0 (x-1)} = Ici (1+t) := by
      ext x
      change t ≤ max 0 (x-1) ↔ 1+t ≤ x
      rw [le_max_iff, or_iff_right (not_le.mpr (show 0<t from ht))]
      constructor <;> intro h <;> linarith
    rw [he]
    change (cdf k b hk _).measure _ = _
    rw [tail_measure hk (hk'.trans hb) hb₀, H_tail hk (hk'.trans hb) (by linarith [show 0<t from ht]),
      ← exp_add]
    congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi htail,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb₀) 0).const_mul (exp (-k)))
      (.of_forall (fun t => mul_nonneg (exp_pos _).le (exp_pos _).le)),
    integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hb₀) 0]
  congr 1
  simp [div_eq_mul_inv]

/-- An input law with an exponential tail yields a uniform upper bound for
all small multipliers, including the zero price. -/
theorem small_discount {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) (ha : 0 ≤ a) :
    fixedRevenue (market k b hk hk' hb) a ≤ ENNReal.ofReal (a*(1+exp (-k)/b)) := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have hn : 0 ≤ exp (-k)/b := div_nonneg (exp_pos _).le (zero_le_one.trans hb)
  calc
    fixedRevenue F a ≤ ∫⁻ s, ENNReal.ofReal a*(1+ENNReal.ofReal (max 0 (s-1))) ∂F.measure := by
      apply lintegral_mono
      intro s
      dsimp only
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (le_max_left 0 _),
        ← ENNReal.ofReal_mul ha]
      apply ENNReal.ofReal_le_ofReal
      have hsp : F.saleProbability (s*a) ≤ 1 := by
        change (market k b hk hk' hb).saleProbability _ ≤ 1
        rw [market_sale,exp_le_one_iff]
        exact neg_nonpos.mpr (le_max_left 0 _)
      by_cases hs : 0 ≤ s
      · have h := mul_le_of_le_one_right (mul_nonneg hs ha) hsp
        exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (s-1)) ha])
      · exact (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) ha) ENNReal.toReal_nonneg).trans
          (mul_nonneg ha (by linarith [le_max_left 0 (s-1)]))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one,excess_mean hk hk' hb,← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one hn, ← ENNReal.ofReal_mul ha]

#print axioms excess_mean
#print axioms small_discount

end
end OneSamplePricing.TwoRate
