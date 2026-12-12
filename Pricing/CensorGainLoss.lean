import Pricing.CensorMoments
import Pricing.CensorThreshold

namespace OneSamplePricing.Censor

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate
open scoped ENNReal
noncomputable section

def gainTerm (a b z : ℝ) := exp (b*(2-(1+a)*z))*(a^2*z/(1+a)-a/(b*(1+a)^2))
def lossTerm (a b z : ℝ) := exp (b*(2-(1+1/a)*z))*(z/(1+a)+a/(b*(1+a)^2))

private theorem tail_factor (a k b l : ℝ) :
    a*b*exp (2*(b-k))*momentTail (b*(1+a)) l =
    exp (-2*k)*exp (b*(2-(1+a)*l))*(a*b*(1+b*(1+a)*l)/(b*(1+a))^2) := by
  have h : exp (2*(b-k))*exp (-(b*(1+a)*l)) = exp (-2*k)*exp (b*(2-(1+a)*l)) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  rw [← h,momentTail,Formula.primitive]
  ring

theorem gain_formula {k b a z : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (hz : 1 ≤ z) (haz : 1 ≤ a*z) :
    let F := market k b hk hk' hb
    (∫ s, gain a (positivePrice F) s z ∂F.measure) = exp (-2*k)*gainTerm a b z := by
  dsimp only
  rw [expected_gain hk hk' hb ha hz haz,tail_factor,gainTerm]
  have h : exp (-(k+b*(a*z-1)))*exp (-(k+b*(z-1))) = exp (-2*k)*exp (b*(2-(1+a)*z)) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  rw [mul_assoc (a*z),h]
  have hb₀ : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hd : 1+a ≠ 0 := (by linarith : 0 < 1+a).ne'
  field_simp [hb₀,hd]
  ring

theorem loss_formula {k b a z : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 1 ≤ z) :
    let F := market k b hk hk' hb
    (∫ s, lost a (positivePrice F) s z ∂F.measure) = exp (-2*k)*lossTerm a b z := by
  dsimp only
  rw [expected_lost hk hk' hb ha ha' hz,tail_factor,lossTerm,
    show (1+a)*(z/a)=(1+1/a)*z by field_simp; ring]
  have hb₀ : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hd : 1+a ≠ 0 := (by linarith : 0 < 1+a).ne'
  field_simp [ha.ne',hb₀,hd]
  ring

theorem gain_from_loss {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) :
    gainTerm a b z = lossTerm a b z*gainRatio a (b*z) := by
  have h : exp (b*(2-(1+a)*z)) = exp (b*(2-(1+1/a)*z))*exp ((1/a-a)*(b*z)) := by
    rw [← exp_add]; congr 1; ring
  rw [gainTerm,lossTerm,gainRatio,h]
  have hd : 0 < 1+a := by linarith
  have hden : 0 < (1+a)*(b*z)+a := add_pos_of_nonneg_of_pos (by positivity) ha
  field_simp [ha.ne',hb.ne',hd.ne',hden.ne']

theorem loss_nonnegative {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z) :
    0 ≤ lossTerm a b z := by unfold lossTerm; positivity

/-- In a two-rate market with 1/b ≤ 0.601 and 0.763 ≤ a ≤ 0.764, capping
the two draws cannot lower expected revenue at multiplier a. The caps are
independent draws from the same law and are at least 1/a almost surely. -/
theorem safe_region_actual {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha₁ : 763/1000 ≤ a) (ha₂ : a ≤ 764/1000) (hb' : 1/b ≤ 601/1000)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : ν (Ici 0)=1) (hs : ν (Ici (1/a))=1) :
    let F := market k b hk hk' hb
    fixedRevenue F a ≤ fixedRevenue (minMarket F ν hn) a := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have ha : 0 < a := by linarith
  have ha' : a ≤ 1 := by linarith
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hc : 1 ≤ 1/a := (le_div_iff₀ ha).mpr (by simpa using ha')
  have supp : ∀ᵐ z ∂ν, 1/a ≤ z := by
    rw [ae_iff]
    change ν {z : ℝ | ¬ 1/a ≤ z}=0
    rw [show {z : ℝ | ¬ 1/a ≤ z}=(Ici (1/a))ᶜ by rfl,
      measure_compl measurableSet_Ici (measure_ne_top _ _),hs]; simp
  have dom (z : ℝ) (hz : 1/a ≤ z) : lossTerm a b z ≤ gainTerm a b z := by
    have hs₀ := all_layers_safe ha₁ ha₂ (one_div_pos.mpr hb₀) hb'
    rw [show (1/a)/(1/b) = b*(1/a) by field_simp] at hs₀
    have hbw : 1/a ≤ b*(1/a) := le_mul_of_one_le_left (one_div_nonneg.mpr ha.le) hb
    have hr := hs₀.trans (gainRatio_mono ha ha' hbw (mul_le_mul_of_nonneg_left hz hb₀.le))
    rw [gain_from_loss ha hb₀ ((one_div_nonneg.mpr ha.le).trans hz)]
    exact le_mul_of_one_le_right (loss_nonnegative ha.le hb₀ ((one_div_nonneg.mpr ha.le).trans hz)) hr
  have haz (z : ℝ) (hz : 1/a ≤ z) : 1 ≤ a*z := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp hz
  have hgain (z : ℝ) (hz : 1/a ≤ z) : 0 ≤ ∫ s, gain a (positivePrice F) s z ∂F.measure := by
    rw [gain_formula hk hk' hb ha (hc.trans hz) (haz z hz)]
    exact mul_nonneg (exp_pos _).le ((loss_nonnegative ha.le hb₀ ((one_div_nonneg.mpr ha.le).trans hz)).trans (dom z hz))
  have hboth (z : ℝ) (hz : 1/a ≤ z) :
      (∫ s, lost a (positivePrice F) s z ∂F.measure) ≤ ∫ s, gain a (positivePrice F) s z ∂F.measure := by
    rw [loss_formula hk hk' hb ha ha' (hc.trans hz),gain_formula hk hk' hb ha (hc.trans hz) (haz z hz)]
    exact mul_le_mul_of_nonneg_left (dom z hz) (exp_pos _).le
  have H := no_loss_for_all_caps F.measure ν ha.le ha' (one_div_nonneg.mpr ha.le) supp
    (positivePrice_measurable F) (positivePrice_bounded F) hgain hboth
  change fixedRevenue F a ≤ fixedRevenue (minMarket F ν hn) a
  rw [minMarket_real_revenue]
  apply le_trans _ (ENNReal.ofReal_le_ofReal H)
  have hi : Integrable (fun s : ℝ => positivePrice F (a*s)) F.measure :=
    (integrable_const F.monopolyRevenue).mono'
      ((positivePrice_measurable F).comp (measurable_const_mul a)).aestronglyMeasurable
      (.of_forall fun s => positivePrice_bounded F (a*s))
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => le_max_left _ _)]
  apply lintegral_mono
  intro s
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm s a]
  exact le_max_right _ _

#print axioms gain_formula
#print axioms loss_formula
#print axioms safe_region_actual

end
end OneSamplePricing.Censor
