import Pricing.MarketCurvature
import Pricing.MarketFixedEval

namespace OneSamplePricing.MarketCheck.Fixed

open LeanCert.Core
open Real

private theorem sp : (0:ℝ) < scale := by norm_num [scale]

theorem hessian_sound {a k u : ℝ} {K U : IntervalRat} (ha : a ∈ discountRange)
    (hk : k ∈ K) (hu : u ∈ U) (h : hessianCheck K U = true) :
    curvature revenue (inputs a k u) := by
  simp only [hessianCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨aOk,bOk⟩,cOk⟩,dOk⟩,hp⟩,hdet⟩ := h
  have A := enclose_sound ha hk hu _ aOk
  have B := enclose_sound ha hk hu _ bOk
  have C := enclose_sound ha hk hu _ cOk
  have D := enclose_sound ha hk hu _ dOk
  have E := add_fits B C
  have F := mul_fits E E
  have G := mul_fits A D
  constructor
  · apply pos_of_mul_pos_left _ sp.le
    exact lt_of_lt_of_le (by exact_mod_cast hp) A.1
  · rw [pow_two]
    apply le_of_mul_le_mul_right _ sp
    have h₁ := F.2
    have h₂ := G.1
    have h₃ := (Int.cast_le (R := ℝ)).mpr hdet
    rw [Int.cast_mul,Int.cast_ofNat] at h₃
    apply le_trans (h₁.trans h₃)
    exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by simp only [second,mul_assoc])

theorem magnitude {I : Box} {x : ℝ} (hx : Fits I x) : |x| ≤ unscale (absoluteBound I) := by
  apply (le_div_iff₀ sp).mpr
  rw [show |x| * (scale:ℝ) = |x*scale| by rw [abs_mul,abs_of_pos sp]]
  unfold absoluteBound
  push_cast
  exact abs_le.mpr ⟨by linarith [hx.1,le_max_left (-(I.lo:ℝ)) (I.hi:ℝ)],
    hx.2.trans (le_max_right _ _)⟩

theorem deviation {I : IntervalRat} {x : ℝ} (hx : x ∈ I) :
    |x-(I.midpoint:ℝ)| ≤ ((I.width/2:ℚ):ℝ) := by
  simp only [IntervalRat.width,IntervalRat.midpoint,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem movement_bound {I : IntervalRat} {x v : ℝ} {J : Box} (hx : x ∈ I) (hv : Fits J v) :
    unscale (absoluteBound J)*|x-(I.midpoint:ℝ)| * scale ≤ ((movement I J).hi:ℝ) := by
  have hm := mul_fits (exactInt_fits (absoluteBound J)) (point_fits (I.width/2))
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (deviation hx)
    ((abs_nonneg v).trans (magnitude hv))) sp.le) hm.2

theorem adjusted_value (useLoss : Bool) (s : Nat → ℝ) :
    value s (adjusted useLoss) = value s revenue + value s (correction useLoss) := by
  cases useLoss <;> simp [adjusted,correction]
  exact_mod_cast (show value s (.rat 0) = 0 by simp [value])

set_option maxHeartbeats 1200000 in
theorem center_sound {a k u : ℝ} {K U : IntervalRat} {m : Bool} (ha : a ∈ discountRange)
    (hk : k ∈ K) (hu : u ∈ U) (h : centerCheck m K U = true) :
    (targetUpper:ℝ) ≤ value (inputs a k u) (adjusted m) := by
  simp only [centerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨bOk,cOk⟩,kOk⟩,uOk⟩,⟨hkl,hul⟩⟩,limit⟩ := h
  have ap : 0 < a := lt_of_lt_of_le (by norm_num [discountRange]) ha.1
  have kl : (0:ℝ) ≤ K.lo := by exact_mod_cast hkl
  have ul : (0:ℝ) < U.lo := by exact_mod_cast hul
  have Dk {y z : ℝ} (hy : y ∈ K) (hz : z ∈ U) := enclose_sound ha hy hz _ kOk
  have Du {y z : ℝ} (hy : y ∈ K) (hz : z ∈ U) := enclose_sound ha hy hz _ uOk
  have d₁ (y : ℝ) (hy : y ∈ K) (z : ℝ) (hz : z ∈ U) :
      |deriv (fun t => twoRateRatio a t z) y| ≤
        unscale (absoluteBound (enclose K U (partialTerm false revenue)).range) := by
    rw [(partials_revenue ap (kl.trans hy.1) (ul.trans_le hz.1)).1.deriv]
    exact magnitude (Dk hy hz)
  have d₂ (y : ℝ) (hy : y ∈ K) (z : ℝ) (hz : z ∈ U) :
      |deriv (fun t => twoRateRatio a y t) z| ≤
        unscale (absoluteBound (enclose K U (partialTerm true revenue)).range) := by
    rw [(partials_revenue ap (kl.trans hy.1) (ul.trans_le hz.1)).2.deriv]
    exact magnitude (Du hy hz)
  have v := TwoRate.center_rectangle_lower ap kl ul hk hu K.midpoint_mem U.midpoint_mem d₁ d₂
  have B := enclose_sound ha (IntervalRat.mem_singleton K.midpoint) (IntervalRat.mem_singleton U.midpoint) _ bOk
  have C := enclose_sound ha hk hu _ cOk
  have hkB := movement_bound hk (Dk hk hu)
  have huB := movement_bound hu (Du hk hu)
  have upper := (point_fits targetUpper).2
  rw [adjusted_value,revenue_eq _ _ _ (ul.trans_le hu.1).ne']
  rw [revenue_eq _ _ _ (ul.trans_le U.midpoint_mem.1).ne'] at B
  have step := (Int.cast_le (R := ℝ)).mpr limit
  simp only [Int.cast_sub,Int.cast_add] at step
  apply le_of_mul_le_mul_right _ sp
  linarith only [upper,step,B.1,C.1,hkB,huB,mul_le_mul_of_nonneg_right v sp.le]

#print axioms center_sound
#print axioms hessian_sound

end OneSamplePricing.MarketCheck.Fixed
