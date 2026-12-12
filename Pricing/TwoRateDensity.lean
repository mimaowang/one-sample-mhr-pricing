import Pricing.TwoRateMarket
import Pricing.SaddleTarget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OneSamplePricing.TwoRate

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal Topology Interval
noncomputable section

def rate (k b x : ℝ) : ℝ := if x < 0 then 0 else if x < 1 then k else b
def density (k b x : ℝ) : ℝ := rate k b x * exp (-(H k b x))

theorem rate_measurable (k b : ℝ) : Measurable (rate k b) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem density_measurable (k b : ℝ) : Measurable (density k b) :=
  (rate_measurable k b).mul (H_continuous k b).neg.rexp.measurable

theorem rate_nonneg {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (x : ℝ) : 0 ≤ rate k b x := by
  unfold rate
  split_ifs <;> first | assumption | rfl

theorem density_nonneg {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (x : ℝ) : 0 ≤ density k b x :=
  mul_nonneg (rate_nonneg hk hb x) (exp_pos _).le

theorem right_density {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (x : ℝ) :
    HasDerivWithinAt (cdf k b hk (hk.trans hkb)) (density k b x) (Ioi x) x := by
  by_cases h₀ : x < 0
  · rw [density, rate, ite_eq_left h₀, zero_mul]
    apply (hasDerivWithinAt_const x (Ioi x) (0:ℝ)).congr_of_eventuallyEq
    · filter_upwards [(eventually_lt_nhds h₀).filter_mono (nhdsWithin_le_nhds (s := Ioi x))]
        with y hy
      simp [cdf, H_left hk hkb hy.le]
    · simp [cdf, H_left hk hkb h₀.le]
  have hx : 0 ≤ x := le_of_not_gt h₀
  by_cases h₁ : x < 1
  · have hx' := (hasDerivAt_id x).const_mul k
    have hd := (hasDerivAt_const x (1:ℝ)).sub hx'.neg.exp
    change HasDerivAt (fun y : ℝ => 1-exp (-(k*y))) (0-exp (-(k*x))*(-(k*1))) x at hd
    have he : 0-exp (-(k*x))*(-(k*1)) = density k b x := by
      rw [density,rate,ite_eq_right h₀,ite_eq_left h₁,H_body hk hkb hx h₁.le]; ring
    rw [he] at hd
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [(eventually_lt_nhds h₁).filter_mono (nhdsWithin_le_nhds (s := Ioi x)),
        self_mem_nhdsWithin] with y hy hy'
      exact congrArg (fun z => 1-exp (-z)) (H_body hk hkb (hx.trans (show x < y from hy').le) hy.le)
    · exact congrArg (fun z => 1-exp (-z)) (H_body hk hkb hx h₁.le)
  have h₁' : 1 ≤ x := le_of_not_gt h₁
  have hh := (hasDerivAt_const x k).add (((hasDerivAt_id x).sub_const 1).const_mul b)
  have hd := (hasDerivAt_const x (1:ℝ)).sub hh.neg.exp
  change HasDerivAt (fun y : ℝ => 1-exp (-(k+b*(y-1))))
    (0-exp (-(k+b*(x-1)))*(-(0+b*1))) x at hd
  have he : 0-exp (-(k+b*(x-1)))*(-(0+b*1)) = density k b x := by
    rw [density,rate,ite_eq_right h₀,ite_eq_right h₁,H_tail hk hkb h₁']; ring
  rw [he] at hd
  apply hd.hasDerivWithinAt.congr
  · intro y hy
    exact congrArg (fun z => 1-exp (-z)) (H_tail hk hkb (h₁'.trans (show x < y from hy).le))
  · exact congrArg (fun z => 1-exp (-z)) (H_tail hk hkb h₁')

theorem density_integrableOn {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (l r : ℝ) :
    IntegrableOn (density k b) (Ioc l r) volume := by
  apply (integrableOn_const (C := b) (measure_Ioc_lt_top.ne : volume (Ioc l r) ≠ ∞)).mono'
    (density_measurable k b).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg hk (hk.trans hkb) x)]
  have hr : rate k b x ≤ b := by unfold rate; split_ifs <;> first | exact hkb | exact hk.trans hkb | rfl
  exact (mul_le_of_le_one_right (rate_nonneg hk (hk.trans hkb) x) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_max_left 0 _)))).trans hr

/-- The actual public two-rate market equals the ordinary Lebesgue law with
the stated piecewise exponential density. No positive initial rate is needed. -/
theorem market_density {k b : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) :
    (market k b hk hk' hb).measure = volume.withDensity (fun x => ENNReal.ofReal (density k b x)) := by
  let F := market k b hk hk' hb
  let _ := F.probability
  apply Measure.ext_of_Ioc' _ _ (fun _ _ _ => measure_ne_top F.measure _)
  intro l r hlr
  change (cdf k b hk _).measure (Ioc l r) = _
  rw [StieltjesFunction.measure_Ioc,withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrableOn hk (hk'.trans hb) l r)
      (.of_forall (density_nonneg hk (hk.trans (hk'.trans hb)))),
    ← intervalIntegral.integral_of_le hlr.le]
  congr 1
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlr.le
  · exact (continuous_const.sub (H_continuous k b).neg.rexp).continuousOn
  · exact fun x _ => right_density hk (hk'.trans hb) x
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).mpr (density_integrableOn hk (hk'.trans hb) l r)

#print axioms market_density

end
end OneSamplePricing.TwoRate
