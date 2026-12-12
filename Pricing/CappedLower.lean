import Pricing.CappedPrice
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OneSamplePricing.TwoRate

open MeasureTheory Real Set
open scoped Interval
noncomputable section

/-- An elementary uniform bound on the entire singular edge of the
two-dimensional market domain. This includes the k=0 point mass. -/
theorem capped_edge_lower {a k : ℝ} (h₁ : 763/1000 ≤ a) (h₂ : a ≤ 764/1000)
    (hk : 0 ≤ k) (hk' : k ≤ 1) : 13/20 ≤ twoRateRatio a k 0 := by
  have ha : 0 ≤ a := by linarith
  let f := fun x : ℝ => (1+k)*x-k*(1+a)*x^2
  let g := fun x : ℝ => exp k*(x*exp (-((1+a)*k*x)))
  let G := fun x : ℝ => (1+k)/2*x^2-k*(1+a)/3*x^3
  have dg (x : ℝ) : HasDerivAt G (f x) x := by
    convert (((hasDerivAt_pow 2 x).const_mul ((1+k)/2)).sub
      ((hasDerivAt_pow 3 x).const_mul (k*(1+a)/3))) using 1
    dsimp [G,f]
    ring
  have hfi := (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable (μ := volume) 0 1
  have hgi := (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable (μ := volume) 0 1
  have hl := intervalIntegral.integral_mono_on zero_le_one hfi hgi (fun x hx => by
    change (1+k)*x-k*(1+a)*x^2 ≤ exp k*(x*exp (-((1+a)*k*x)))
    rw [mul_left_comm,← exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k + -((1+a)*k*x))) hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dg z) hfi] at hl
  change G 1-G 0 ≤ ∫ x in (0:ℝ)..1, exp k*(x*exp (-((1+a)*k*x))) at hl
  rw [intervalIntegral.integral_const_mul] at hl
  simp only [G,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),mul_zero,
    sub_zero] at hl
  have hsq : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
  have hplus : exp (1/2) ≤ 5/3 := by nlinarith [Real.exp_one_lt_d9]
  have hinv : 3/5 ≤ exp (-(1/2)) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    norm_num
    linarith
  have hak := (mul_le_mul_of_nonneg_right h₂ hk).trans (mul_le_of_le_one_right (by norm_num) hk')
  have hq : 0 ≤ 3/2-a*k := by linarith
  have htail : (3/5)*(3/2-a*k) ≤ exp (-a*k) := by
    calc
      _ ≤ exp (-(1/2))*exp (1/2-a*k) := mul_le_mul hinv (by linarith [Real.add_one_le_exp (1/2-a*k)]) hq (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have coeff : (1+k)/2-k*(1+a)/3 ≥ 1/2-(88/1000)*k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hk]
  have body := mul_le_mul_of_nonneg_left (coeff.trans hl) hk
  have low : 853/1000 ≤ k*(exp k*(∫ x in (0:ℝ)..1, x*exp (-((1+a)*k*x)))) + exp (-a*k) := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hk'),mul_nonneg hk (sub_nonneg.mpr h₂)]
  have HH := mul_le_mul h₁ low (by norm_num : (0:ℝ) ≤ 853/1000) ha
  simp only [twoRateRatio,mul_zero,add_zero,one_div_one,one_pow,zero_div,ite_true,mul_one]
  nlinarith only [HH]

#print axioms capped_edge_lower

end
end OneSamplePricing.TwoRate
