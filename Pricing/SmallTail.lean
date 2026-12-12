import Pricing.CappedLower

namespace OneSamplePricing.TwoRate

open Real
noncomputable section

/-- A strictly separated neighborhood of the entire u=0 edge. In
particular the remaining numerical problem is compact and bounded away from
the reciprocal singularity u=0. -/
theorem small_tail_lower {a k u : ℝ} (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1/24) :
    81/125 ≤ twoRateRatio a k u := by
  have edge := capped_edge_lower h₁ h₂ hk hk'
  rcases hu.eq_or_lt with e | hup
  · subst u
    exact le_trans (by norm_num) edge
  let d := 1+a
  let v := 1+a*k*u
  let fade := exp (-k-(1/a-1)/u)
  let t := 1/(a*d)+u/d^2-1/(a*v)-u/v^2
  have ha : 0 < a := by linarith
  have ha' : a ≤ 1 := by linarith
  have ak : a*k ≤ 764/1000 := (mul_le_of_le_one_right ha.le hk').trans h₂
  have v₁ : 1 ≤ v := by dsimp [v]; linarith [mul_nonneg (mul_nonneg ha.le hk) hu]
  have vp := zero_lt_one.trans_le v₁
  have vmax : v ≤ 21/20 := by
    dsimp [v]
    linarith [mul_le_mul ak hu' hu (by norm_num : (0:ℝ) ≤ 764/1000)]
  have av : a*k*v ≤ 1 := le_trans (mul_le_mul ak vmax vp.le (by norm_num)) (by norm_num)
  have bracket : 1 ≤ 1/v+u/v^2 := by
    apply (le_of_sub_nonneg ?_)
    rw [show 1/v+u/v^2-1 = u*(1-a*k*v)/v^2 by
      field_simp [vp.ne']; dsimp [v]; ring]
    exact div_nonneg (mul_nonneg hu (sub_nonneg.mpr av)) (sq_nonneg _)
  have m₁ : 1/(a*v) ≤ 1/a := one_div_le_one_div_of_le ha (le_mul_of_one_le_right ha.le v₁)
  have m₂ : u/v^2 ≤ u := div_le_self hu (one_le_pow₀ v₁)
  have tn : -(1/a+u) ≤ t := by
    have hd : 0 < d := by dsimp [d]; linarith
    dsimp [t]
    linarith [show 0 ≤ 1/(a*d) by positivity,show 0 ≤ u/d^2 by positivity]
  have ta : -2 ≤ a*t := by
    have one := mul_one_div_cancel ha.ne'
    have au : a*u ≤ 1 := (mul_le_mul_of_nonneg_right ha' hu).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left tn ha.le]
  have level : 31/24 ≤ 1/a := (le_div_iff₀ ha).mpr (by linarith)
  have seven : 7 ≤ (1/a-1)/u := (le_div_iff₀ hup).mpr (by linarith)
  have e₁ : (27:ℝ)/10 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have e₇ : 1000 ≤ exp (7:ℝ) := by
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) e₁ 7
    have e : exp (7:ℝ) = (exp 1)^7 := by simp
    rw [e]
    linarith
  have fade' : fade ≤ 1/1000 := by
    apply le_trans (exp_le_exp.mpr (show -k-(1/a-1)/u ≤ -7 by linarith))
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) e₇
  have fade₀ : 0 ≤ fade := (exp_pos _).le
  have corr : -(2/1000) ≤ a*fade*t := by
    nlinarith only [fade',mul_nonneg fade₀ (show 0 ≤ a*t+2 by linarith)]
  have head := mul_le_mul_of_nonneg_left bracket (mul_nonneg ha.le (exp_pos (-a*k)).le)
  simp only [twoRateRatio,mul_zero,add_zero,one_div_one,one_pow,zero_div,ite_true,mul_one] at edge
  simp only [twoRateRatio,ite_eq_right hup.ne']
  change _ ≤ _ + a*exp (-a*k)*(1/v+u/v^2)+a*fade*t
  linarith

#print axioms small_tail_lower

end
end OneSamplePricing.TwoRate
