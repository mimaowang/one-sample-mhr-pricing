import Pricing.MarketScale
import Pricing.MonopolyNormalization
import Pricing.CutLimit

namespace OneSamplePricing.Normalization

open MeasureTheory ProbabilityTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

/-- For a fixed multiplier, a lower bound proved after normalizing the
monopoly price to one covers the entire public MHR family, including a
degenerate market at zero and arbitrary finite-endpoint atoms. -/
theorem all_markets_of_normalized (a β : ℝ)
    (h : ∀ G : ValueDistribution, G.IsMHR → 0 < G.saleProbability 1 →
      (∀ p : ℝ, 0 ≤ p → p*G.saleProbability p ≤ G.saleProbability 1) →
      ENNReal.ofReal (G.saleProbability 1) ≤ ENNReal.ofReal β * fixedRevenue G a) :
    ∀ F ∈ mhrFamily, ENNReal.ofReal F.monopolyRevenue ≤ ENNReal.ofReal β * fixedRevenue F a := by
  intro F hF
  by_cases hpos : 0 < F.monopolyRevenue
  · obtain ⟨p,hp,he⟩ := positive_monopoly_attained F hF hpos
    let d := 1/p
    have hd : 0 < d := one_div_pos.mpr hp
    let G := scale F d hd
    have hunit : G.saleProbability 1 = F.saleProbability p := by
      rw [show G = scale F d hd by rfl, scale_sale, show 1/d=p by dsimp [d]; field_simp]
    have hopt : G.monopolyRevenue = G.saleProbability 1 := by
      rw [hunit,show G = scale F d hd by rfl, scale_monopoly, ← he]
      dsimp [d]; field_simp
    have hs : 0 < G.saleProbability 1 := by
      rw [← hopt, show G = scale F d hd by rfl, scale_monopoly]
      exact mul_pos hd hpos
    have hn := h G (scale_mhr F hF hd) hs (fun q hq => hopt ▸
      le_ciSup G.monopoly_bounded (⟨q,hq⟩ : {v : ℝ // 0 ≤ v}))
    rw [← hopt, show G = scale F d hd by rfl, scale_monopoly, scale_fixedRevenue,
      ENNReal.ofReal_mul hd.le, mul_left_comm (ENNReal.ofReal β)] at hn
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hd)
      ENNReal.ofReal_ne_top).mp hn
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)]
    exact zero_le

#print axioms all_markets_of_normalized

end
end OneSamplePricing.Normalization
