import Pricing.PayoffIntegral

namespace OneSamplePricing.TwoRate

open MeasureTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

/-- Integrating the public pricing kernel against the public probability law
gives exactly the three-variable expression used in the saddle computation. -/
theorem fixed_revenue_exact {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (ha' : a ≤ 1) :
    fixedRevenue (market k b hk hk' hb) a =
      ENNReal.ofReal (exp (-k)*twoRateRatio a k (1/b)) := by
  let c := 1/a
  have hc : 1 ≤ c := (le_div_iff₀ ha).mpr (by simpa using ha')
  have hac : c*a=1 := div_mul_cancel₀ _ ha.ne'
  have hb₀ : 0 < b := by linarith
  have hd : 0 < 1+a := by linarith
  have hv : 0 < b+a*k := add_pos_of_pos_of_nonneg hb₀ (mul_nonneg ha.le hk)
  have mpos (q l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) : 0 ≤ momentMass q l r :=
    intervalIntegral.integral_nonneg hlr (fun x hx => mul_nonneg (hl.trans hx.1) (exp_pos _).le)
  have h₁ : 0 ≤ a*k*momentMass ((1+a)*k) 0 1 := mul_nonneg (mul_nonneg ha.le hk) (mpos _ _ _ le_rfl zero_le_one)
  have h₂ : 0 ≤ a*b*exp (b-k)*momentMass (b+a*k) 1 c := by
    exact mul_nonneg (by positivity) (mpos _ _ _ zero_le_one hc)
  rw [actual_revenue_pieces hk hk' hb ha ha' hc hac,
    ← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (add_nonneg h₁ h₂)
      (show 0 ≤ a*b*exp (2*(b-k))*momentTail (b*(1+a)) c by
        have hc₀ : 0 ≤ c := zero_le_one.trans hc
        have ht : 0 ≤ momentTail (b*(1+a)) c := by
          rw [← integral_tail (mul_pos hb₀ hd) hc₀]
          apply integral_nonneg_of_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (hc₀.trans (show c < x from hx).le) (exp_pos _).le
        positivity)]
  congr 1
  rw [momentMass_eq hv.ne']
  have e₁ : exp (-(b+a*k)*1) = exp (-a*k)*exp (-k)/exp (b-k) := by
    rw [← exp_add,← exp_sub]; congr 1; ring
  have e₂ : exp (-((b+a*k)*c)) = exp (-k)*exp (-k-b*(c-1))/exp (b-k) := by
    rw [← exp_add,← exp_sub]; congr 1; nlinarith [congrArg (fun z => z*k) hac]
  have e₃ : exp (-(b*(1+a)*c)) = exp (-k)*exp (-k-b*(c-1))/exp (2*(b-k)) := by
    rw [← exp_add,← exp_sub]; congr 1; nlinarith [congrArg (fun z => z*b) hac]
  have haexp : exp k = (exp (-k))⁻¹ := by rw [← exp_neg,neg_neg]
  unfold twoRateRatio
  simp only [ite_eq_right (one_div_pos.mpr hb₀).ne']
  have ev : 1+a*k*(1/b)=(b+a*k)/b := by field_simp
  rw [ev,show (1/a-1)/(1/b)=b*(c-1) by dsimp [c]; field_simp]
  unfold momentTail Formula.primitive
  rw [show exp (-((b+a*k)*1))=exp (-a*k)*exp (-k)/exp (b-k) by simpa only [mul_one] using e₁,
      e₂,e₃,haexp]
  unfold momentMass
  dsimp [c]
  field_simp [ha.ne',hb₀.ne',hd.ne',hv.ne',(exp_pos (-k)).ne',(exp_pos (b-k)).ne',
    (exp_pos (2*(b-k))).ne']
  ring

#print axioms fixed_revenue_exact

end
end OneSamplePricing.TwoRate
