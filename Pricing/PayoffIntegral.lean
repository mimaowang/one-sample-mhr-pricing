import Pricing.TwoRateDensity
import Pricing.RevenueFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OneSamplePricing.TwoRate

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal Topology Interval
noncomputable section

def momentMass (q l r : ℝ) := ∫ x in l..r, x*exp (-(q*x))
def momentTail (q l : ℝ) := -Formula.primitive q l

theorem momentMass_eq {q : ℝ} (hq : q ≠ 0) (l r : ℝ) :
    momentMass q l r = momentTail q l-momentTail q r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun x _ => Formula.primitive_derivative q x hq)
    ((by fun_prop : Continuous (fun x : ℝ => x*exp (-(q*x)))).intervalIntegrable _ _)
  rw [momentMass,h,momentTail,momentTail]
  ring

theorem atTop_primitive {q : ℝ} (hq : 0 < q) : Tendsto (Formula.primitive q) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => exp (-(q*x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)
  have hx : Tendsto (fun x : ℝ => x*exp (-(q*x))) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) q hq
  have hh := ((he.add (hx.const_mul q)).neg).div_const (q^2)
  simp only [mul_zero,add_zero,neg_zero,zero_div] at hh
  refine hh.congr fun x => ?_
  dsimp [Formula.primitive]
  ring

theorem tail_integrable {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    IntegrableOn (fun x : ℝ => x*exp (-(q*x))) (Ioi l) := by
  apply integrableOn_Ioi_deriv_of_nonneg (g := Formula.primitive q)
  · exact (Formula.primitive_derivative q l hq.ne').continuousAt.continuousWithinAt
  · exact fun x _ => Formula.primitive_derivative q x hq.ne'
  · exact fun x hx => mul_nonneg (hl.trans (show l < x from hx).le) (exp_pos _).le
  · exact atTop_primitive hq

theorem integral_tail {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    (∫ x in Ioi l, x*exp (-(q*x))) = momentTail q l := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => Formula.primitive_derivative q x hq.ne')
    (tail_integrable hq hl) (atTop_primitive hq), zero_sub,momentTail]

theorem finite_positive_moment {A q l r : ℝ} (hA : 0 ≤ A) (hl : 0 ≤ l) (hlr : l ≤ r) :
    (∫⁻ x in Ico l r, ENNReal.ofReal (A*(x*exp (-(q*x))))) =
      ENNReal.ofReal (A*momentMass q l r) := by
  have hi : IntegrableOn (fun x : ℝ => A*(x*exp (-(q*x)))) (Ico l r) := by
    exact (by fun_prop : Continuous (fun x : ℝ => A*(x*exp (-(q*x))))).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_const_mul]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact mul_nonneg hA (mul_nonneg (hl.trans hx.1) (exp_pos _).le)

theorem infinite_positive_moment {A q l : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hl : 0 ≤ l) :
    (∫⁻ x in Ici l, ENNReal.ofReal (A*(x*exp (-(q*x))))) =
      ENNReal.ofReal (A*momentTail q l) := by
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := l)).symm,
    ← ofReal_integral_eq_lintegral_ofReal ((tail_integrable hq hl).const_mul A)]
  · rw [integral_const_mul,integral_tail hq hl]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hA (mul_nonneg (hl.trans (show l < x from hx).le) (exp_pos _).le)

def payoffDensity (a k b x : ℝ) := density k b x * (x*a*exp (-(H k b (x*a))))

theorem fixed_as_density {k b : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) (a : ℝ) :
    fixedRevenue (market k b hk hk' hb) a = ∫⁻ x, ENNReal.ofReal (payoffDensity a k b x) := by
  unfold fixedRevenue
  simp only [market_sale,market_density hk hk' hb]
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s*a*exp (-(H k b (s*a))))) :=
    ((measurable_id.mul_const a).mul
      ((H_continuous k b).neg.rexp.measurable.comp (measurable_id.mul_const a))).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume ((density_measurable k b).ennreal_ofReal) hm]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul (density_nonneg hk (hk.trans (hk'.trans hb)) x)).symm

theorem actual_revenue_pieces {k b a c : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 1 ≤ c) (hac : c*a=1) :
    fixedRevenue (market k b hk hk' hb) a =
      ENNReal.ofReal (a*k*momentMass ((1+a)*k) 0 1) +
      ENNReal.ofReal (a*b*exp (b-k)*momentMass (b+a*k) 1 c) +
      ENNReal.ofReal (a*b*exp (2*(b-k))*momentTail (b*(1+a)) c) := by
  let f := fun x => ENNReal.ofReal (payoffDensity a k b x)
  have hn : (∫⁻ x in Iio (0:ℝ), f x) = 0 := by
    apply setLIntegral_eq_zero measurableSet_Iio
    intro x hx
    simp [f,payoffDensity,density,rate, show x<0 from hx]
  have hbody (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      payoffDensity a k b x = a*k*(x*exp (-((1+a)*k*x))) := by
    have hxa : x*a ≤ 1 := (mul_le_of_le_one_right hx.1 ha').trans hx.2.le
    rw [payoffDensity,density,rate,ite_eq_right (not_lt.mpr hx.1),ite_eq_left hx.2,
      H_body hk (hk'.trans hb) hx.1 hx.2.le,H_body hk (hk'.trans hb) (mul_nonneg hx.1 ha.le) hxa,
      show -((1+a)*k*x) = -(k*x) + -(k*(x*a)) by ring, exp_add]
    ring
  have hmiddle (x : ℝ) (hx : x ∈ Ico 1 c) :
      payoffDensity a k b x = a*b*exp (b-k)*(x*exp (-((b+a*k)*x))) := by
    have hxa : x*a ≤ 1 := (mul_le_mul_of_nonneg_right hx.2.le ha.le).trans_eq hac
    have hx₀ := zero_le_one.trans hx.1
    rw [payoffDensity,density,rate,ite_eq_right (not_lt.mpr hx₀),ite_eq_right (not_lt.mpr hx.1),
      H_tail hk (hk'.trans hb) hx.1,H_body hk (hk'.trans hb) (mul_nonneg hx₀ ha.le) hxa]
    calc
      _ = a*b*x*exp (-(k+b*(x-1)) + -(k*(x*a))) := by rw [exp_add]; ring
      _ = a*b*x*exp ((b-k)+ -((b+a*k)*x)) := by congr 2; ring
      _ = _ := by rw [exp_add]; ring
  have hlast (x : ℝ) (hx : x ∈ Ici c) :
      payoffDensity a k b x = a*b*exp (2*(b-k))*(x*exp (-(b*(1+a)*x))) := by
    have hx₁ := hc.trans hx
    have hx₀ := zero_le_one.trans hx₁
    have hxa : 1 ≤ x*a := hac ▸ mul_le_mul_of_nonneg_right (show c ≤ x from hx) ha.le
    rw [payoffDensity,density,rate,ite_eq_right (not_lt.mpr hx₀),ite_eq_right (not_lt.mpr hx₁),
      H_tail hk (hk'.trans hb) hx₁,H_tail hk (hk'.trans hb) hxa]
    calc
      _ = a*b*x*exp (-(k+b*(x-1)) + -(k+b*(x*a-1))) := by rw [exp_add]; ring
      _ = a*b*x*exp (2*(b-k)+ -(b*(1+a)*x)) := by congr 2; ring
      _ = _ := by rw [exp_add]; ring
  rw [fixed_as_density]
  change (∫⁻ x, f x) = _
  have disj (l r : ℝ) : Disjoint (Ico l r) (Ici r) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy
  rw [← lintegral_add_compl f measurableSet_Iio, hn,zero_add,compl_Iio,
    ← Ico_union_Ici_eq_Ici (a := (0:ℝ)) zero_le_one,
    lintegral_union measurableSet_Ici (disj 0 1),
    ← Ico_union_Ici_eq_Ici hc,lintegral_union measurableSet_Ici (disj 1 c)]
  rw [setLIntegral_congr_fun measurableSet_Ico (fun x hx => congrArg ENNReal.ofReal (hbody x hx)),
    setLIntegral_congr_fun measurableSet_Ico (fun x hx => congrArg ENNReal.ofReal (hmiddle x hx)),
    setLIntegral_congr_fun measurableSet_Ici (fun x hx => congrArg ENNReal.ofReal (hlast x hx)),
    finite_positive_moment (mul_nonneg ha.le hk) le_rfl zero_le_one,
    finite_positive_moment (by positivity) zero_le_one hc,
    infinite_positive_moment (by positivity) (by positivity) (zero_le_one.trans hc),add_assoc]

#print axioms actual_revenue_pieces

end
end OneSamplePricing.TwoRate
