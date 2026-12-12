import Pricing.TwoLayers
import Pricing.CappedPrice
import Pricing.NormalizedBridge

namespace OneSamplePricing

open MeasureTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate Censor Chord Normalization
open scoped ENNReal
noncomputable section

def marketLoss (a u : ℝ) := if u ≤ 601/1000 then 0 else outerLoss a (1/u)

/-- The share after accounting for possible losses from caps must be at
least r on the closed unit square. The edge u = 0 represents markets with
an atom at the monopoly price 1. -/
def MarketInequality (a r : ℝ) : Prop := ∀ k ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
  r ≤ twoRateRatio a k u + exp (-k)*marketLoss a u

theorem lower_of_market_inequality {a r : ℝ} (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000)
    (hr : 0 < r) (hscalar : MarketInequality a r) :
    ∀ F ∈ mhrFamily, ENNReal.ofReal (F.monopolyRevenue*r) ≤ fixedRevenue F a := by
  have ha : 0 < a := by linarith
  have ha' : a < 1 := by linarith
  have hc : 1 < 1/a := (lt_div_iff₀ ha).mpr (by simpa using ha')
  have normalized (F : ValueDistribution) (hm : F.IsMHR) (hs : 0 < F.saleProbability 1)
      (hp : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1) :
      ENNReal.ofReal (F.saleProbability 1*r) ≤ fixedRevenue F a := by
    let k := initial F
    have hk := initial_nonneg F
    have he : F.saleProbability 1 = exp (-k) := by
      simp [k,initial,Shape.logSale,exp_log hs]
    apply normalized_lower_of_censors F hm ha ha'.le hc (div_mul_cancel₀ _ ha.ne') hs hp
    · intro hk'
      rw [capped_revenue_exact hk hk' le_rfl ha.le ha'.le,he]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa [marketLoss,show (0:ℝ) ≤ 601/1000 by norm_num] using
        hscalar k ⟨hk,hk'⟩ 0 ⟨le_rfl,zero_le_one⟩
    · intro hk' hb ν hν hn hcν
      let b := tail F (1/a)
      have hb₀ : 0 < b := zero_lt_one.trans_le hb
      have ih := hscalar k ⟨hk,hk'⟩ (1/b) ⟨(one_div_pos.mpr hb₀).le,(div_le_one hb₀).mpr hb⟩
      rw [he]
      by_cases hz : 1/b ≤ 601/1000
      · have h := safe_region_actual hk hk' hb h₁ h₂ hz ν hn hcν
        dsimp only at h
        rw [fixed_revenue_exact hk hk' hb ha ha'.le] at h
        apply le_trans _ h
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa only [marketLoss,ite_eq_left hz,mul_zero,add_zero] using ih
      · apply le_trans _ (two_layer_revenue hk hk' hb h₁ h₂ ν hn hcν)
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa only [marketLoss,ite_eq_right hz,one_div_one_div] using ih
  have factor := all_markets_of_normalized a (1/r) (fun F hm hs hp => calc
    _ = ENNReal.ofReal (1/r)*ENNReal.ofReal (F.saleProbability 1*r) := by
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hr.le)]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul_right (normalized F hm hs hp) _)
  intro F hF
  calc
    _ = ENNReal.ofReal r*ENNReal.ofReal F.monopolyRevenue := by rw [← ENNReal.ofReal_mul hr.le,mul_comm]
    _ ≤ ENNReal.ofReal r*(ENNReal.ofReal (1/r)*fixedRevenue F a) := mul_le_mul_right (factor F hF) _
    _ = _ := by rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_one_div_cancel hr.ne',ENNReal.ofReal_one,one_mul]

#print axioms lower_of_market_inequality

end
end OneSamplePricing
