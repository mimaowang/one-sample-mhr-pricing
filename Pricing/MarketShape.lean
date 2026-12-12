import Pricing.TwoRateMarket
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OneSamplePricing.Shape

open MeasureTheory Set Filter Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped Topology
noncomputable section

def logSale (F : ValueDistribution) (x : ℝ) := log (F.saleProbability x)

theorem sale_antitone (F : ValueDistribution) : Antitone F.saleProbability := by
  let _ := F.probability
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr h))

theorem log_chord (F : ValueDistribution) (hm : F.IsMHR)
    {x y t : ℝ} (hx : 0 < F.saleProbability x) (hy : 0 < F.saleProbability y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*logSale F x + (1-t)*logSale F y ≤ logSale F (t*x+(1-t)*y) := by
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
    (hm x y t ht ht')
  simpa only [logSale, Real.log_mul (Real.rpow_pos_of_pos hx _).ne'
    (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hx, Real.log_rpow hy] using h

/-- The negative log survival has ordered successive secants on its finite
part. This proof needs no density. -/
theorem secants (F : ValueDistribution) (hm : F.IsMHR) {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hz : 0 < F.saleProbability z) :
    (logSale F x-logSale F y)/(y-x) ≤ (logSale F y-logSale F z)/(z-y) := by
  have hx := hz.trans_le (sale_antitone F (hxy.trans hyz).le)
  let t := (z-y)/(z-x)
  have hd : 0 < z-x := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have htval : t*(z-x) = z-y := by dsimp [t]; field_simp
  have h := log_chord F hm hx hz ht ht'
  rw [show t*x+(1-t)*z=y by linarith [htval]] at h
  have h' := mul_le_mul_of_nonneg_right h hd.le
  dsimp only [t] at h'
  field_simp [ne_of_gt hd] at h'
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- Monotonicity of the cumulative hazard in excess of the [1,c] chord.
It supplies the survival order of the independent censor at all later prices. -/
theorem excess_tail (F : ValueDistribution) (hm : F.IsMHR) {c x y : ℝ}
    (hc : 1 < c) (hcx : c ≤ x) (hxy : x ≤ y) (hy : 0 < F.saleProbability y) :
    ((logSale F 1-logSale F c)/(c-1))*(y-x) ≤ logSale F x-logSale F y := by
  rcases hxy.eq_or_lt with h | hxy
  · simp [h]
  have hden : 0 < y-x := by linarith
  apply (le_div_iff₀ hden).mp
  rcases hcx.eq_or_lt with rfl | hcx
  · exact secants F hm hc hxy hy
  · have h₁ := secants F hm hc hcx (hy.trans_le (sale_antitone F hxy.le))
    exact h₁.trans (secants F hm hcx hxy hy)

theorem body_log_bound (F : ValueDistribution) (hm : F.IsMHR)
    (hq : 0 < F.saleProbability 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x*logSale F 1 ≤ logSale F x := by
  have hz : 0 < F.saleProbability 0 := by rw [sale_zero]; norm_num
  have h := log_chord F hm hq hz hx hx'
  simpa [logSale, sale_zero] using h

theorem tail_chord_bound (F : ValueDistribution) (hm : F.IsMHR)
    {c x : ℝ} (hc : 1 < c) (hsc : 0 < F.saleProbability c) (hx : 1 ≤ x) (hx' : x ≤ c) :
    logSale F 1 - ((logSale F 1-logSale F c)/(c-1))*(x-1) ≤ logSale F x := by
  let t := (x-1)/(c-1)
  have hd : 0 < c-1 := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have htval : t*(c-1) = x-1 := by dsimp [t]; field_simp
  have h := log_chord F hm hsc (hsc.trans_le (sale_antitone F hc.le)) ht ht'
  rw [show t*c+(1-t)*1=x by linarith [htval]] at h
  calc
    _ = t*logSale F c+(1-t)*logSale F 1 := by dsimp [t]; ring
    _ ≤ _ := h

theorem normalized_log_cap (F : ValueDistribution)
    (hopt : ∀ p : ℝ, 0 ≤ p → p * F.saleProbability p ≤ F.saleProbability 1)
    {x : ℝ} (hx : 0 < x) (hs : 0 < F.saleProbability x) :
    log x + logSale F x ≤ logSale F 1 := by
  simpa [logSale, Real.log_mul hx.ne' hs.ne'] using Real.log_le_log (mul_pos hx hs) (hopt x hx.le)

private theorem unit_log_slope : slope log 1 = (fun x : ℝ => log x/(x-1)) := by
  funext x
  simp [slope_def_field]

private theorem log_slope_left : Tendsto (fun x : ℝ => log x/(x-1)) (𝓝[<] 1) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).hasDerivWithinAt (s := Iio 1)
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1:ℝ) ∉ Iio 1)).mp h
  simpa [unit_log_slope] using hh

private theorem log_slope_right : Tendsto (fun x : ℝ => log x/(x-1)) (𝓝[>] 1) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).hasDerivWithinAt (s := Ioi 1)
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1:ℝ) ∉ Ioi 1)).mp h
  simpa [unit_log_slope] using hh

theorem initial_hazard_le_one (F : ValueDistribution) (hm : F.IsMHR)
    (hq : 0 < F.saleProbability 1)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1) :
    -logSale F 1 ≤ 1 := by
  apply ge_of_tendsto log_slope_left
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s := Iio 1))] with x hlt hpos
  have hlt' : x < 1 := hlt
  have h := normalized_log_cap F hopt hpos (hq.trans_le (sale_antitone F hlt'.le))
  have hb := body_log_bound F hm hq hpos.le hlt'.le
  apply (le_div_iff_of_neg (by linarith : x-1<0)).mpr
  nlinarith

theorem tail_hazard_ge_one (F : ValueDistribution) (hm : F.IsMHR)
    {c : ℝ} (hc : 1 < c) (hsc : 0 < F.saleProbability c)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1) :
    1 ≤ (logSale F 1-logSale F c)/(c-1) := by
  apply le_of_tendsto log_slope_right
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hc).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))] with x hlt hxc
  have hlt' : 1 < x := hlt
  have h := normalized_log_cap F hopt (by linarith : 0 < x) (hsc.trans_le (sale_antitone F hxc.le))
  have hb := tail_chord_bound F hm hc hsc hlt'.le hxc.le
  apply (div_le_iff₀ (by linarith : 0<x-1)).mpr
  linarith

#print axioms excess_tail
#print axioms initial_hazard_le_one
#print axioms tail_hazard_ge_one

end
end OneSamplePricing.Shape
