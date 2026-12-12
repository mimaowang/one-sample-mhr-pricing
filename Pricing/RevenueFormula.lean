import Pricing.SaddleTarget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace OneSamplePricing.Formula

open MeasureTheory Real Set Filter
open scoped Topology Interval
noncomputable section

def primitive (q x : ℝ) := -(1+q*x)*exp (-(q*x))/q^2

theorem primitive_derivative (q x : ℝ) (hq : q ≠ 0) :
    HasDerivAt (primitive q) (x*exp (-(q*x))) x := by
  have hx := (hasDerivAt_id x).const_mul q
  have hh := (((((hasDerivAt_const x (1:ℝ)).add hx).neg).mul hx.neg.exp).div_const (q^2))
  change HasDerivAt (primitive q) ((-(0+q*1)*exp (-(q*x)) +
    -(1+q*x)*(exp (-(q*x)) * -(q*1)))/q^2) x at hh
  apply hh.congr_deriv
  field_simp [hq]
  ring

theorem first_moment (q : ℝ) (hq : q ≠ 0) :
    (∫ x in (0:ℝ)..1, x*exp (-(q*x))) = (1-(1+q)*exp (-q))/q^2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => primitive_derivative q x hq)
    (show IntervalIntegrable (fun x : ℝ => x*exp (-(q*x))) volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ => x*exp (-(q*x)))).intervalIntegrable _ _)
  rw [h]
  simp only [primitive, mul_one, mul_zero, add_zero, neg_zero, exp_zero, neg_mul]
  ring

def numerator (a k b c : ℝ) :=
  let d := 1+a
  let v := b+a*k
  a*b*v*v*(exp k-(1+d*k)*exp (-a*k)) + a*exp (-a*k)*k*d*d*b*b*(v+1) +
    a*exp (-k-b*(c-1))*k*(c*d*b*v*v+v*v-d*d*b*b*(c*v+1))

def denominator (a k b : ℝ) :=
  let d := 1+a
  let v := b+a*k
  k*d*d*b*v*v

theorem denominator_pos {a k b : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    0 < denominator a k b := by unfold denominator; positivity

/-- Clearing the denominators and substituting b = 1/u produces the
elementary ratio used in the four-variable kernel certificate. -/
theorem ratio_eq {a k b : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    twoRateRatio a k (1/b) = numerator a k b (1/a) / denominator a k b := by
  have hd : 0 < 1+a := by linarith
  have hv : 0 < b+a*k := by positivity
  have he : exp (-((1+a)*k)) = exp (-a*k)/exp k := by
    rw [← exp_sub]
    congr 1
    ring
  have hb' : (1:ℝ)/b ≠ 0 := (one_div_pos.mpr hb).ne'
  unfold twoRateRatio numerator denominator
  simp only [ite_eq_right hb', first_moment _ (mul_pos hd hk).ne', he]
  rw [show (1/a-1)/(1/b)=b*(1/a-1) by field_simp,
    show 1+a*k*(1/b)=(b+a*k)/b by field_simp]
  field_simp [ha.ne', hk.ne', hb.ne', hd.ne', hv.ne', (exp_pos k).ne']
  ring

#print axioms first_moment
#print axioms ratio_eq

end
end OneSamplePricing.Formula
