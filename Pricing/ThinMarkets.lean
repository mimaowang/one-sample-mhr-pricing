import Pricing.SmallTail
import Pricing.CensorGainLoss

namespace OneSamplePricing.Chord

open MeasureTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate Censor
open scoped ENNReal
noncomputable section

/-- Normalize the monopoly price to 1 and take 0.763 ≤ a ≤ 0.764. The price aX
earns at least 81/125 of monopoly revenue if survival vanishes at 1/a or if
the chord of log survival on [1, 1/a] has slope at most −24. -/
theorem genuine_thin_market_lower (F : ValueDistribution) (hm : F.IsMHR) {a : ℝ}
    (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000) (hs : 0 < F.saleProbability 1)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1)
    (hthin : F.saleProbability (1/a)=0 ∨ 24 ≤ tail F (1/a)) :
    ENNReal.ofReal (F.saleProbability 1*(81/125)) ≤ fixedRevenue F a := by
  have ha : 0 < a := by linarith
  have ha' : a < 1 := by linarith
  have hc : 1 < 1/a := (lt_div_iff₀ ha).mpr (by simpa using ha')
  have hac : 1/a*a=1 := div_mul_cancel₀ _ ha.ne'
  let k := initial F
  have hk := initial_nonneg F
  have he : F.saleProbability 1 = exp (-k) := by simp [k,initial,Shape.logSale,exp_log hs]
  have cap (hk' : initial F ≤ 1) :
      ENNReal.ofReal (F.saleProbability 1*(81/125)) ≤
        fixedRevenue (cut (market (initial F) 1 hk hk' le_rfl) 1 zero_le_one) a := by
    rw [he,capped_revenue_exact hk hk' le_rfl ha.le ha'.le]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left ((by norm_num : (81:ℝ)/125 ≤ 13/20).trans
      (capped_edge_lower h₁ h₂ hk hk')) (exp_pos _).le
  rcases hthin with hzero | htail
  · obtain ⟨hk',h⟩ := zero_tail_reduction F hm hc ha.le hac hs hzero hopt
    exact (cap hk').trans h
  · apply normalized_lower_of_censors F hm ha ha'.le hc hac hs hopt cap
    intro hk' hb ν _ hn hcν
    let b := tail F (1/a)
    have hb₀ : 0 < b := zero_lt_one.trans_le hb
    have hu : 1/b ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) htail
    have h := safe_region_actual hk hk' hb h₁ h₂ (hu.trans (by norm_num)) ν hn hcν
    dsimp only at h
    rw [fixed_revenue_exact hk hk' hb ha ha'.le] at h
    rw [he]
    apply le_trans _ h
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (small_tail_lower h₁ h₂ hk hk' (one_div_nonneg.mpr hb₀.le) hu) (exp_pos _).le)

#print axioms genuine_thin_market_lower

end
end OneSamplePricing.Chord
