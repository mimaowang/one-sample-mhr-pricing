import Pricing.CensorComparison
import Mathlib.Analysis.Complex.Exponential

namespace OneSamplePricing.Censor

open Real
noncomputable section

def gainRatio (a w : ℝ) :=
  exp ((1/a-a)*w) * ((a^2*(1+a)*w-a)/((1+a)*w+a))

theorem gainRatio_mono {a w v : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 1/a ≤ w) (hwv : w ≤ v) : gainRatio a w ≤ gainRatio a v := by
  have hapos : 0 < 1+a := by linarith
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity : 0 < 1/a) hw
  have hvpos := hwpos.trans_le hwv
  have hden (x : ℝ) (hx : 0 < x) : 0 < (1+a)*x+a := by positivity
  have ident (x : ℝ) (hx : 0 < x) :
      (a^2*(1+a)*x-a)/((1+a)*x+a) = a^2 - (a+a^3)/((1+a)*x+a) := by
    field_simp [(hden x hx).ne']; ring
  have hr : (a^2*(1+a)*w-a)/((1+a)*w+a) ≤ (a^2*(1+a)*v-a)/((1+a)*v+a) := by
    rw [ident w hwpos, ident v hvpos]
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by positivity) (hden _ hwpos)
      (add_le_add_left (mul_le_mul_of_nonneg_left hwv hapos.le) _)
  have haw : 1 ≤ w*a := (div_le_iff₀ ha).mp hw
  have hnum : 0 ≤ a^2*(1+a)*w-a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haw) (mul_nonneg ha.le hapos.le), sq_nonneg a]
  have haa : a ≤ 1/a := (le_div_iff₀ ha).mpr (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')])
  unfold gainRatio
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwv (sub_nonneg.mpr haa)))
    hr (div_nonneg hnum (hden _ hwpos).le) (exp_pos _).le

private theorem exp_lower : (16 : ℝ)/5 ≤ exp (59/50) := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 59/50) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith

/-- A rational lower certificate for the two zero-penalty regions. The
proof uses the five terms 0 through 4 of the exponential power series. -/
theorem no_loss_of_large_scaled_cap {a w : ℝ} (ha : 763/1000 ≤ a)
    (ha' : a ≤ 764/1000) (hw : 217/100 ≤ w) : 1 ≤ gainRatio a w := by
  have ha0 : 0 < a := by linarith
  have hw0 : 0 < w := by linarith
  have hdiv : (1308:ℝ)/1000 ≤ 1/a := (le_div_iff₀ ha0).mpr (by linarith)
  have hex : 59/50 ≤ (1/a-a)*w := by
    have hsub : (544:ℝ)/1000 ≤ 1/a-a := by linarith
    nlinarith [mul_le_mul hsub hw (by norm_num : (0:ℝ) ≤ 217/100) (by linarith : 0 ≤ 1/a-a)]
  have hsq : (582:ℝ)/1000 ≤ a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+763/1000 by linarith)]
  have hd : 0 < (1+a)*w+a := by positivity
  have hl : 3200/1000*a^2-1 ≥ 862/1000 := by linarith
  have hw' : (1763:ℝ)/1000 * (217/100) ≤ (1+a)*w :=
    mul_le_mul (by linarith) hw (by norm_num) (by linarith)
  have hres : (1+a)*w+a ≤ (16/5)*(a^2*(1+a)*w-a) := by
    nlinarith [mul_le_mul hl hw' (by norm_num : (0:ℝ) ≤ 1763/1000*(217/100))
      (by linarith : 0 ≤ 3200/1000*a^2-1)]
  have hn : 0 ≤ a^2*(1+a)*w-a := by linarith
  unfold gainRatio
  rw [← mul_div_assoc, one_le_div hd]
  exact hres.trans (mul_le_mul_of_nonneg_right (exp_lower.trans (exp_le_exp.mpr hex)) hn)

theorem deep_layer_safe {a u : ℝ} (ha : 763/1000 ≤ a) (ha' : a ≤ 764/1000)
    (hu : 0 < u) (hu' : u ≤ 1) : 1 ≤ gainRatio a ((1/a^3)/u) := by
  have ha0 : 0 < a := by linarith
  apply no_loss_of_large_scaled_cap ha ha'
  have hpow := pow_le_pow_left₀ ha0.le ha' 3
  apply (le_div_iff₀ hu).mpr
  apply (le_div_iff₀ (pow_pos ha0 3)).mpr
  nlinarith [mul_le_mul hu' hpow (pow_nonneg ha0.le 3) zero_le_one]

theorem all_layers_safe {a u : ℝ} (ha : 763/1000 ≤ a) (ha' : a ≤ 764/1000)
    (hu : 0 < u) (hu' : u ≤ 601/1000) : 1 ≤ gainRatio a ((1/a)/u) := by
  have ha0 : 0 < a := by linarith
  apply no_loss_of_large_scaled_cap ha ha'
  apply (le_div_iff₀ hu).mpr
  apply (le_div_iff₀ ha0).mpr
  nlinarith [mul_le_mul hu' ha' ha0.le (by norm_num : (0:ℝ) ≤ 601/1000)]

#print axioms gainRatio_mono
#print axioms deep_layer_safe
#print axioms all_layers_safe

end
end OneSamplePricing.Censor
