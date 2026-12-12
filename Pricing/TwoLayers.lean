import Pricing.MarketLayer
import Pricing.KernelReduction
import Pricing.ExactMarketRevenue

namespace OneSamplePricing.Censor

open MeasureTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate
open scoped ENNReal
noncomputable section

def innerLoss (a b : ℝ) := layerPenalty (gainTerm a b (1/a^2)) (lossTerm a b (1/a^2)) 0
def outerLoss (a b : ℝ) := layerPenalty (gainTerm a b (1/a)) (lossTerm a b (1/a)) (innerLoss a b)

private theorem first_layer_bound {j t : ℝ} (hj : 0 ≤ j) (ht : 0 < t) :
    -(t/4) ≤ layerPenalty j t 0 := by
  have hm : max 0 (t-j) ≤ t := max_le ht.le (sub_le_self _ hj)
  have hs := pow_le_pow_left₀ (le_max_left 0 (t-j)) hm 2
  simp only [layerPenalty,mul_zero,add_zero,zero_sub,neg_le_neg_iff]
  apply (div_le_iff₀ (mul_pos (by norm_num) ht)).mpr
  nlinarith only [hs]

private theorem gain_nonneg_above {a b z : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hz : 1/a ≤ z) :
    0 ≤ gainTerm a b z := by
  have hb₀ := zero_lt_one.trans_le hb
  have hd : 0 < 1+a := by linarith
  have haz := (div_le_iff₀ ha).mp hz
  have hbz := le_mul_of_one_le_left ((one_div_nonneg.mpr ha.le).trans hz) hb
  have hba : 1 ≤ (b*z)*a := haz.trans (mul_le_mul_of_nonneg_right hbz ha.le)
  have hnum : 0 ≤ a^2*b*z*(1+a)-a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (mul_nonneg ha.le hd.le),sq_nonneg a]
  unfold gainTerm
  apply mul_nonneg (exp_pos _).le
  rw [show a^2*z/(1+a)-a/(b*(1+a)^2)=(a^2*b*z*(1+a)-a)/(b*(1+a)^2) by
    field_simp [hd.ne',hb₀.ne']]
  exact div_nonneg hnum (by positivity)

theorem deep_cap_mean {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ z ∂ν, 1/a^3 ≤ z) :
    let F := market k b hk hk' hb
    baseMean F a ≤ pairMean (capMean F a) ν ν := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have ha : 0 < a := by linarith
  have ha' : a ≤ 1 := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have h₃ : 1/a ≤ 1/a^3 := one_div_le_one_div_of_le (pow_pos ha 3)
    (by nlinarith [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha')) (by linarith : 0 ≤ 1+a)])
  have h₀ : 1 ≤ 1/a := (le_div_iff₀ ha).mpr (by simpa using ha')
  have scaled : 1/a ≤ b*(1/a^3) := h₃.trans (le_mul_of_one_le_left (by positivity) hb)
  have thresh := deep_layer_safe h₁ h₂ (one_div_pos.mpr hb₀)
    ((div_le_one hb₀).mpr hb)
  rw [show (1/a^3)/(1/b) = b*(1/a^3) by field_simp] at thresh
  have hr (z : ℝ) (hz : 1/a^3 ≤ z) : lossTerm a b z ≤ gainTerm a b z := by
    rw [gain_from_loss ha hb₀ ((by positivity : 0 ≤ 1/a^3).trans hz)]
    exact le_mul_of_one_le_right (loss_nonnegative ha.le hb₀ ((by positivity : 0 ≤ 1/a^3).trans hz))
      (thresh.trans (gainRatio_mono ha ha' scaled (mul_le_mul_of_nonneg_left hz hb₀.le)))
  have hz₁ (z : ℝ) (hz : 1/a^3 ≤ z) := h₀.trans (h₃.trans hz)
  have az (z : ℝ) (hz : 1/a^3 ≤ z) : 1 ≤ a*z := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp (h₃.trans hz)
  apply no_loss_for_all_caps F.measure ν ha.le ha' (by positivity) hs
    (positivePrice_measurable F) (positivePrice_bounded F)
  · intro z hz
    rw [gain_formula hk hk' hb ha (hz₁ z hz) (az z hz)]
    exact mul_nonneg (exp_pos _).le ((loss_nonnegative ha.le hb₀ ((by positivity : 0 ≤ 1/a^3).trans hz)).trans (hr z hz))
  · intro z hz
    rw [gain_formula hk hk' hb ha (hz₁ z hz) (az z hz),loss_formula hk hk' hb ha ha' (hz₁ z hz)]
    exact mul_le_mul_of_nonneg_left (hr z hz) (exp_pos _).le

/-- Every censored two-rate market satisfies the explicit two-layer bound.
After this step the remaining positivity and market comparisons have only
ordinary real parameters and contain no quantifiers over probability laws. -/
theorem two_layer_revenue {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : ν (Ici 0)=1) (hs : ν (Ici (1/a))=1) :
    let F := market k b hk hk' hb
    ENNReal.ofReal (exp (-k)*(twoRateRatio a k (1/b)+exp (-k)*outerLoss a b)) ≤
      fixedRevenue (minMarket F ν hn) a := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have ha : 0 < a := by linarith
  have ha' : a ≤ 1 := by linarith
  have h12 : 1/a ≤ 1/a^2 := one_div_le_one_div_of_le (pow_pos ha 2)
    (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])
  have h23 : 1/a^2 ≤ 1/a^3 := one_div_le_one_div_of_le (pow_pos ha 3)
    (by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')])
  have ht : 0 < lossTerm a b (1/a^2) := by
    have hb₀ := zero_lt_one.trans_le hb
    unfold lossTerm
    positivity
  have bound₁ := first_layer_bound (gain_nonneg_above ha hb h12) ht
  have mono := loss_antitone ha (zero_lt_one.trans_le hb)
    (show (1/a) ∈ Ici 0 from one_div_nonneg.mpr ha.le)
    (show (1/a^2) ∈ Ici 0 from one_div_nonneg.mpr (sq_nonneg a)) h12
  have hden : 0 < lossTerm a b (1/a)+innerLoss a b := by
    unfold innerLoss
    linarith
  have hneg : innerLoss a b ≤ 0 := by
    unfold innerLoss layerPenalty
    simpa only [add_zero,zero_sub,neg_nonpos] using (div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ht.le))
  have deeper (H : Measure ℝ) [IsProbabilityMeasure H] (h : ∀ᵐ z ∂H, 1/a^2 ≤ z) :
      baseMean F a+exp (-2*k)*innerLoss a b ≤ pairMean (capMean F a) H H := by
    apply descend_market hk hk' hb ha ha' h12 h23 (le_of_eq (by field_simp)) le_rfl
      (by simpa only [add_zero] using ht) _ H h
    intro D _ hD
    simpa only [mul_zero,add_zero] using deep_cap_mean hk hk' hb h₁ h₂ D hD
  have supp : ∀ᵐ z ∂ν, 1/a ≤ z := by
    rw [ae_iff]
    change ν (Ici (1/a))ᶜ=0
    rw [measure_compl measurableSet_Ici (measure_ne_top _ _),hs]; simp
  have bound := descend_market hk hk' hb ha ha' le_rfl h12 (le_of_eq (by field_simp))
    hneg hden deeper ν supp
  have base : exp (-k)*twoRateRatio a k (1/b) ≤ baseMean F a := by
    have eqn := fixed_revenue_exact hk hk' hb ha ha'
    rw [Normalization.fixed_real] at eqn
    have nat : 0 ≤ baseMean F a := integral_nonneg fun _ => le_max_left _ _
    apply (ENNReal.ofReal_le_ofReal_iff nat).mp
    simpa only [baseMean,F,mul_comm a] using eqn.ge
  change _ ≤ fixedRevenue (minMarket F ν hn) a
  rw [minMarket_real_revenue]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ pairMean (capMean F a) ν ν
  have he : exp (-2*k)=exp (-k)*exp (-k) := by rw [← exp_add]; congr 1; ring
  change baseMean F a+exp (-2*k)*outerLoss a b ≤ _ at bound
  rw [he] at bound
  linarith only [bound,base,show exp (-k)*(twoRateRatio a k (1/b)+exp (-k)*outerLoss a b) =
    exp (-k)*twoRateRatio a k (1/b)+(exp (-k)*exp (-k))*outerLoss a b by ring]

#print axioms deep_cap_mean
#print axioms two_layer_revenue

end
end OneSamplePricing.Censor
