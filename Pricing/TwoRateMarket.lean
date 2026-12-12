import Pricing.PricingStructure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Exp

namespace OneSamplePricing.TwoRate

open MeasureTheory Set Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped Topology ENNReal
noncomputable section

/-- Cumulative hazard on the whole real line, including the zero-hazard
region before the support. The two positive-side affine pieces meet at one. -/
def H (k b x : ℝ) := max 0 (max (k*x) (k+b*(x-1)))

theorem H_continuous (k b : ℝ) : Continuous (H k b) := by unfold H; fun_prop

theorem H_mono {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) : Monotone (H k b) := by
  intro x y hxy
  unfold H
  exact max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_left hxy hk)
    (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hb) _))

theorem H_left {k b x : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (hx : x ≤ 0) : H k b x = 0 := by
  unfold H
  apply max_eq_left
  apply max_le
  · exact mul_nonpos_of_nonneg_of_nonpos hk hx
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (hk.trans hkb) hx]

theorem H_body {k b x : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    H k b x = k*x := by
  simp only [H, max_eq_left (show k+b*(x-1) ≤ k*x by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hkb) (sub_nonpos.mpr hx')]),
    max_eq_right (mul_nonneg hk hx)]

theorem H_tail {k b x : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (hx : 1 ≤ x) :
    H k b x = k+b*(x-1) := by
  simp only [H, max_eq_right (show k*x ≤ k+b*(x-1) by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkb) (sub_nonneg.mpr hx)]),
    max_eq_right (add_nonneg hk (mul_nonneg (hk.trans hkb) (sub_nonneg.mpr hx)))]

theorem H_convex (k b x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    H k b (t*x+(1-t)*y) ≤ t*H k b x+(1-t)*H k b y := by
  have h₀ (z : ℝ) : 0 ≤ H k b z := le_max_left _ _
  have h₁ (z : ℝ) : k*z ≤ H k b z := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ (z : ℝ) : k+b*(z-1) ≤ H k b z := (le_max_right _ _).trans (le_max_right _ _)
  have hs : 0 ≤ 1-t := by linarith
  change max 0 (max (k*(t*x+(1-t)*y)) (k+b*((t*x+(1-t)*y)-1))) ≤ t*H k b x+(1-t)*H k b y
  apply max_le
  · exact add_nonneg (mul_nonneg ht (h₀ x)) (mul_nonneg hs (h₀ y))
  · apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (h₁ x) ht, mul_le_mul_of_nonneg_left (h₁ y) hs]
    · nlinarith [mul_le_mul_of_nonneg_left (h₂ x) ht, mul_le_mul_of_nonneg_left (h₂ y) hs]

def cdf (k b : ℝ) (hk : 0 ≤ k) (hb : 0 ≤ b) : StieltjesFunction ℝ where
  toFun x := 1 - Real.exp (-(H k b x))
  mono' := by
    intro x y hxy
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (H_mono hk hb hxy))) _
  right_continuous' := fun _ =>
    (continuous_const.sub (H_continuous k b).neg.rexp).continuousAt.continuousWithinAt

theorem cdf_bot {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) :
    Tendsto (cdf k b hk (hk.trans hkb)) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  simp [cdf, H_left hk hkb hx]

theorem cdf_top {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (hb : 0 < b) :
    Tendsto (cdf k b hk (hk.trans hkb)) atTop (𝓝 1) := by
  have hh : Tendsto (H k b) atTop atTop := by
    rw [tendsto_atTop]
    intro y
    filter_upwards [eventually_ge_atTop ((y-k)/b+1)] with x hx
    have ht : (y-k)/b ≤ x-1 := by linarith
    have h := (div_le_iff₀ hb).mp ht
    exact (show y ≤ k+b*(x-1) by linarith [mul_comm (x-1) b]).trans ((le_max_right _ _).trans (le_max_right _ _))
  simpa [cdf, Function.comp_def] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh)

private theorem left_limit {k b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (x : ℝ) :
    Function.leftLim (cdf k b hk hb) x = cdf k b hk hb x := by
  apply ContinuousWithinAt.leftLim_eq
  exact (continuous_const.sub (H_continuous k b).neg.rexp).continuousAt.continuousWithinAt

theorem tail_measure {k b : ℝ} (hk : 0 ≤ k) (hkb : k ≤ b) (hb : 0 < b) (x : ℝ) :
    (cdf k b hk (hk.trans hkb)).measure (Ici x) = ENNReal.ofReal (Real.exp (-(H k b x))) := by
  rw [StieltjesFunction.measure_Ici _ (cdf_top hk hkb hb), left_limit]
  simp [cdf]

theorem monopoly_pointwise {k b p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hb : 1 ≤ b) (hp : 0 ≤ p) :
    p*Real.exp (-(H k b p)) ≤ Real.exp (-k) := by
  have hs : p-1 ≤ H k b p-k := by
    rcases le_total p 1 with h | h
    · rw [H_body hk (hk'.trans hb) hp h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h)]
    · rw [H_tail hk (hk'.trans hb) h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  have h₁ := Real.add_one_le_exp (p-1)
  have h₂ : p ≤ Real.exp (H k b p-k) := by linarith [Real.exp_le_exp.mpr hs]
  calc
    _ ≤ Real.exp (H k b p-k) * Real.exp (-(H k b p)) :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The exact hard instance belongs to the very same public market type. -/
def market (k b : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) : ValueDistribution where
  measure := (cdf k b hk (hk.trans (hk'.trans hb))).measure
  probability := ⟨by rw [StieltjesFunction.measure_univ _ (cdf_bot hk (hk'.trans hb))
    (cdf_top hk (hk'.trans hb) (by linarith)), sub_zero, ENNReal.ofReal_one]⟩
  nonnegative_support := by
    rw [StieltjesFunction.measure_Iio _ (cdf_bot hk (hk'.trans hb)), left_limit]
    simp [cdf, H_left hk (hk'.trans hb) (le_refl 0)]
  monopoly_bounded := by
    refine ⟨Real.exp (-k), ?_⟩
    rintro _ ⟨p, rfl⟩
    change (p : ℝ) * ((cdf k b hk _).measure (Ici ↑p)).toReal ≤ _
    rw [tail_measure hk (hk'.trans hb) (by linarith), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact monopoly_pointwise hk hk' hb p.property

theorem market_sale (k b : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) (x : ℝ) :
    (market k b hk hk' hb).saleProbability x = Real.exp (-(H k b x)) := by
  change ((cdf _ _ _ _).measure (Ici x)).toReal = _
  rw [tail_measure hk (hk'.trans hb) (by linarith), ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem market_mhr (k b : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) :
    (market k b hk hk' hb).IsMHR := by
  intro x y t ht ht'
  simp only [market_sale, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith [H_convex k b x y t ht ht', mul_comm (-(H k b x)) t,
    mul_comm (-(H k b y)) (1-t)]

theorem market_monopoly (k b : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b) :
    (market k b hk hk' hb).monopolyRevenue = Real.exp (-k) := by
  let F := market k b hk hk' hb
  apply le_antisymm
  · apply ciSup_le
    intro p
    rw [market_sale]
    exact monopoly_pointwise hk hk' hb p.property
  · have h := le_ciSup F.monopoly_bounded (⟨1, zero_le_one⟩ : {p : ℝ // 0 ≤ p})
    change 1 * F.saleProbability 1 ≤ F.monopolyRevenue at h
    have h₁ : F.saleProbability 1 = Real.exp (-k) := by
      dsimp only [F]
      rw [market_sale, H_body hk (hk'.trans hb) zero_le_one (le_refl 1), mul_one]
    simpa only [one_mul, h₁] using h

#print axioms market_mhr
#print axioms market_monopoly

end
end OneSamplePricing.TwoRate
