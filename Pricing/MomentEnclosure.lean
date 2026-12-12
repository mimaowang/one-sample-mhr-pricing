import Pricing.PayoffIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OneSamplePricing.TwoRate

open MeasureTheory Set Real Finset Filter
open scoped Interval Nat Topology
noncomputable section

def expPolynomial (d : ℕ) (t : ℝ) := ∑ j ∈ range (d+1), t^j/(j.factorial:ℝ)
def momentPolynomial (n d : ℕ) (q : ℝ) :=
  ∑ j ∈ range (d+1), (-q)^j/((j.factorial:ℝ)*(n+j+1:ℕ))
def unitMoment (n : ℕ) (q : ℝ) := ∫ x in (0:ℝ)..1, x^n*exp (-(q*x))

theorem negative_exp_remainder (d : ℕ) {t : ℝ} (ht : t ≤ 0) :
    |exp t-expPolynomial d t| ≤ |t|^(d+1)/(d+1).factorial := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [expPolynomial,zero_pow_eq,ite_div]
  have der (j : ℕ) : iteratedDeriv j exp=exp := by rw [iteratedDeriv_eq_iterate,Real.iter_deriv_exp]
  have coeff (j : ℕ) : iteratedDerivWithin j exp (uIcc 0 t) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h.ne.symm) contDiff_exp.contDiffAt left_mem_uIcc,
      der,exp_zero]
  have eqn : taylorWithinEval exp d (uIcc 0 t) 0 t = expPolynomial d t := by
    rw [taylor_within_apply,expPolynomial]
    apply sum_congr rfl
    intro j _
    rw [coeff,smul_eq_mul,mul_one,sub_zero,div_eq_inv_mul]
  obtain ⟨v,hv,ev⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := d) h.ne.symm
    (f := exp) contDiff_exp.contDiffOn
  have hv' : v < 0 := (show v ∈ Ioo t 0 by simpa [uIoo,ht] using hv).2
  rw [eqn,der,sub_zero] at ev
  rw [ev,abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),abs_of_nonneg (by positivity : 0 ≤ ((d+1).factorial:ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    ((exp_le_one_iff).mpr hv'.le)) (by positivity)

private theorem integrated_polynomial (n d : ℕ) (q : ℝ) :
    (∫ x in (0:ℝ)..1, x^n*expPolynomial d (-(q*x))) = momentPolynomial n d q := by
  let c := fun j : ℕ => (-q)^j/(j.factorial:ℝ)
  have sum_eq (x : ℝ) : x^n*expPolynomial d (-(q*x)) =
      ∑ j ∈ range (d+1), c j*x^(n+j) := by
    rw [expPolynomial,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [c]
    rw [← neg_mul,mul_pow,pow_add]
    ring
  simp_rw [sum_eq]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (show Continuous (fun x : ℝ => c j*x^(n+j))
    by fun_prop).intervalIntegrable _ _),momentPolynomial]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [c,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
  ac_rfl

/-- The complete moment enclosure used for the integer checker. It applies
also to I₂ and I₃, which provide the first two derivatives of I₁. -/
theorem moment_error (n d : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3) :
    |unitMoment n q - momentPolynomial n d q| ≤ (3:ℝ)^(d+1)/(d+1).factorial := by
  let f := fun x : ℝ => x^n*exp (-(q*x))
  let g := fun x : ℝ => x^n*expPolynomial d (-(q*x))
  have hg : Continuous g := by unfold g expPolynomial; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => f x-g x) (C := (3:ℝ)^(d+1)/(d+1).factorial) (fun x hx => by
      have hx' : x ∈ Ioc (0:ℝ) 1 := by simpa using hx
      have hp := mul_nonneg hq hx'.1.le
      have hpx : q*x ≤ 3 := (mul_le_of_le_one_right hq hx'.2).trans hq'
      rw [Real.norm_eq_abs,show f x-g x=x^n*(exp (-(q*x))-expPolynomial d (-(q*x))) by dsimp [f,g]; ring,
        abs_mul,abs_pow,abs_of_nonneg hx'.1.le]
      have hrem := negative_exp_remainder d (neg_nonpos.mpr hp)
      rw [abs_neg,abs_of_nonneg hp] at hrem
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx'.1.le hx'.2)).trans
        (hrem.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hpx _) (by positivity))))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at h
  simpa only [Real.norm_eq_abs,f,g,integrated_polynomial,unitMoment,sub_zero,abs_one,mul_one] using h

set_option maxRecDepth 8000 in
theorem moment_48_dyadic (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3) :
    |unitMoment n q - momentPolynomial n 48 q| < 1/2^96 :=
  (moment_error n 48 hq hq').trans_lt (by norm_num [Nat.factorial])

theorem moment_antitone (n : ℕ) : Antitone (unitMoment n) := by
  intro p q hpq
  apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous (fun x : ℝ => x^n*exp (-(q*x)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => x^n*exp (-(p*x)))).intervalIntegrable _ _)
  intro x hx
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hpq hx.1)))
    (pow_nonneg hx.1 _)

theorem moment_derivative (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (unitMoment n) (-(unitMoment (n+1) q)) q := by
  let F := fun r x : ℝ => x^n*exp (-(r*x))
  let D := fun r x : ℝ => -(x^(n+1)*exp (-(r*x)))
  have cF (r : ℝ) : Continuous (F r) := by dsimp [F]; fun_prop
  have cD (r : ℝ) : Continuous (D r) := by dsimp [D]; fun_prop
  have hd (r x : ℝ) : HasDerivAt (fun t => F t x) (D r x) r := by
    convert ((((hasDerivAt_id r).mul_const x).neg.exp).const_mul (x^n)) using 1
    · rfl
    · change -(x^(n+1)*exp (-(r*x))) = x^n*(exp (-(r*x))*(-(1*x)))
      rw [pow_succ]
      ring
  have hbound (x r : ℝ) (hx : x ∈ Ι (0:ℝ) 1) (hr : r ∈ Ioi (-1:ℝ)) : ‖D r x‖ ≤ exp 1 := by
    have h : x ∈ Ioc (0:ℝ) 1 := by simpa using hx
    have hx' : -(r*x) ≤ 1 := by nlinarith [h.2,mul_nonneg h.1.le (sub_nonneg.mpr (show -1 ≤ r from hr.le))]
    simp only [D,Real.norm_eq_abs,abs_neg,abs_mul,abs_pow,abs_of_nonneg h.1.le,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ h.1.le h.2)).trans (exp_le_exp.mpr hx')
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (a := (0:ℝ)) (b := 1) (μ := volume) (bound := fun _ => exp 1)
    (Ioi_mem_nhds (show -1 < q by linarith))
    (.of_forall fun r => (cF r).aestronglyMeasurable) ((cF q).intervalIntegrable _ _)
    (cD q).aestronglyMeasurable (.of_forall fun x hx r hr => hbound x r hx hr)
    intervalIntegrable_const (.of_forall fun x _ r _ => hd r x)
  change HasDerivAt (fun r : ℝ => ∫ x in (0:ℝ)..1, x^n*exp (-(r*x))) _ q
  simpa only [D,F,unitMoment,intervalIntegral.integral_neg] using h.2

set_option maxRecDepth 8000 in
/-- The integral is decreasing in q. Bounding just the two endpoint Taylor
polynomials suffices for an entire interval, including an endpoint at zero. -/
theorem moment_interval (n : ℕ) {l q h : ℝ} (hl : 0 ≤ l) (hlq : l ≤ q)
    (hqh : q ≤ h) (hh : h ≤ 3) :
    momentPolynomial n 48 h - 1/2^96 ≤ unitMoment n q ∧
      unitMoment n q ≤ momentPolynomial n 48 l + 1/2^96 := by
  have low := (abs_lt.mp (moment_48_dyadic n (hl.trans (hlq.trans hqh)) hh)).1
  have high := (abs_lt.mp (moment_48_dyadic n hl (hlq.trans (hqh.trans hh)))).2
  constructor
  · apply le_trans _ (moment_antitone n hqh)
    simpa only [sub_eq_add_neg,add_comm] using ((lt_sub_iff_add_lt).mp low).le
  · apply (moment_antitone n hlq).trans
    simpa only [add_comm] using ((sub_lt_iff_lt_add).mp high).le

#print axioms moment_48_dyadic
#print axioms moment_derivative
#print axioms moment_interval

end
end OneSamplePricing.TwoRate
