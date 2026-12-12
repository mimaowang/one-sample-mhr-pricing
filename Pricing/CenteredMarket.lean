import Pricing.MomentEnclosure
import Pricing.SaddleTarget

namespace OneSamplePricing.TwoRate

open Real Set Filter
open scoped Topology
noncomputable section

def smoothRatio (a k u : ℝ) := a*exp k*k*unitMoment 1 ((1+a)*k) +
  a*exp (-a*k)*(1/(1+a*k*u)+u/(1+a*k*u)^2) +
  a*exp (-k-(1/a-1)/u)*(1/(a*(1+a))+u/(1+a)^2-1/(a*(1+a*k*u))-u/(1+a*k*u)^2)

theorem smooth_ratio_eq {a k u : ℝ} (hu : u ≠ 0) : twoRateRatio a k u = smoothRatio a k u := by
  simp [twoRateRatio,smoothRatio,unitMoment,hu]

theorem market_partial_smooth {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    DifferentiableAt ℝ (fun t => twoRateRatio a t u) k ∧
    DifferentiableAt ℝ (fun t => twoRateRatio a k t) u := by
  have hd : 0 < 1+a := by linarith
  have hv : 0 < 1+a*k*u := by positivity
  have hm : DifferentiableAt ℝ (fun t => unitMoment 1 ((1+a)*t)) k :=
    (moment_derivative 1 (mul_nonneg hd.le hk)).differentiableAt.comp k
      ((hasDerivAt_id k).const_mul (1+a)).differentiableAt
  constructor
  · simp_rw [smooth_ratio_eq hu.ne']
    unfold smoothRatio
    fun_prop (disch := positivity)
  · have he : (fun t => twoRateRatio a k t) =ᶠ[𝓝 u] smoothRatio a k := by
      filter_upwards [lt_mem_nhds hu] with t ht
      exact smooth_ratio_eq ht.ne'
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    unfold smoothRatio
    fun_prop (disch := positivity)

/-- A center evaluation with certified absolute first-derivative bounds
covers the full rectangle. The independently bounded censor adjustment can
be added after this comparison, including across its switching boundary. -/
theorem center_rectangle_lower {a k u k₀ u₀ l h s t Dk Du : ℝ} (ha : 0 < a)
    (hl : 0 ≤ l) (hs : 0 < s) (hk : k ∈ Icc l h) (hu : u ∈ Icc s t)
    (hk₀ : k₀ ∈ Icc l h) (hu₀ : u₀ ∈ Icc s t)
    (hDk : ∀ y ∈ Icc l h, ∀ z ∈ Icc s t, |deriv (fun j => twoRateRatio a j z) y| ≤ Dk)
    (hDu : ∀ y ∈ Icc l h, ∀ z ∈ Icc s t, |deriv (fun j => twoRateRatio a y j) z| ≤ Du) :
    twoRateRatio a k₀ u₀-Dk*|k-k₀|-Du*|u-u₀| ≤ twoRateRatio a k u := by
  have hkstep := (convex_Icc l h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => twoRateRatio a y u)
    (fun y (hy : y ∈ Icc l h) => (market_partial_smooth ha (hl.trans hy.1) (hs.trans_le hu.1)).1.hasDerivAt.hasDerivWithinAt)
    (fun y hy => show ‖deriv (fun j => twoRateRatio a j u) y‖ ≤ Dk from hDk y hy u hu) hk₀ hk
  have hustep := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => twoRateRatio a k₀ z)
    (fun z (hz : z ∈ Icc s t) => (market_partial_smooth ha (hl.trans hk₀.1) (hs.trans_le hz.1)).2.hasDerivAt.hasDerivWithinAt)
    (fun z hz => show ‖deriv (fun j => twoRateRatio a k₀ j) z‖ ≤ Du from hDu k₀ hk₀ z hz) hu₀ hu
  simp only [Real.norm_eq_abs] at hkstep hustep
  linarith only [(abs_le.mp hkstep).1,(abs_le.mp hustep).1]

#print axioms center_rectangle_lower

end
end OneSamplePricing.TwoRate
