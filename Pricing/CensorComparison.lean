import Pricing.PricingStructure
import Mathlib.MeasureTheory.Integral.Prod

namespace OneSamplePricing.Censor

open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- With sample cap z and buyer cap w, the seller offers a times the capped
sample. A price equal to w still earns the revenue given by h at that price. -/
def pay (a : ℝ) (h : ℝ → ℝ) (s z w : ℝ) : ℝ :=
  if a * min s z ≤ w then h (a * min s z) else 0

def gain (a : ℝ) (h : ℝ → ℝ) (s z : ℝ) : ℝ :=
  h (a * min s z) - h (a * s)

def lost (a : ℝ) (h : ℝ → ℝ) (s z : ℝ) : ℝ :=
  if z < a * s then h (a * s) else 0

/-- Add the payoffs from the two assignments of z and w before averaging
over samples. At a*w = z neither buyer cap eliminates a sale. -/
theorem pair_identity {a s z w : ℝ} (h : ℝ → ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hz : 0 ≤ z) (hzw : z ≤ w) :
    pay a h s z w + pay a h s w z - 2 * h (a*s) =
      if a*w ≤ z then gain a h s z + gain a h s w else gain a h s z - lost a h s z := by
  have haz : a * min s z ≤ w :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans
      ((mul_le_of_le_one_left hz ha').trans hzw)
  unfold pay gain lost
  rw [ite_eq_left haz]
  by_cases haw : a*w ≤ z
  · rw [ite_eq_left haw, ite_eq_left ((mul_le_mul_of_nonneg_left (min_le_right s w) ha).trans haw)]
    ring
  · rw [ite_eq_right haw]
    by_cases has : a*s ≤ z
    · have hsw : s ≤ w := by
        by_contra! hw
        exact haw ((mul_le_mul_of_nonneg_left hw.le ha).trans has)
      rw [min_eq_left hsw, ite_eq_left has, ite_eq_right (not_lt_of_ge has)]
      ring
    · have hmin : ¬ a*min s w ≤ z := by
        rw [mul_min_of_nonneg _ _ ha]
        exact not_le_of_gt (lt_min (lt_of_not_ge has) (lt_of_not_ge haw))
      rw [ite_eq_right hmin, ite_eq_left (lt_of_not_ge has)]
      ring

theorem gain_nonnegative {a p s z : ℝ} {h : ℝ → ℝ} (ha : 0 ≤ a)
    (hpz : p ≤ a*z) (hdec : AntitoneOn h (Ici p)) : 0 ≤ gain a h s z := by
  by_cases hsz : s ≤ z
  · simp [gain, min_eq_left hsz]
  · have hz' := mul_le_mul_of_nonneg_left (le_of_not_ge hsz) ha
    simpa [gain, min_eq_right (le_of_not_ge hsz)] using hdec hpz (hpz.trans hz') hz'

/-- The paired comparison gives a revenue bound for independent identically
distributed caps, even if their common distribution has atoms. -/
theorem average_pair_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (C : ℝ × ℝ → ℝ) (base : ℝ) (hint : Integrable C (μ.prod μ))
    (hbound : ∀ᵐ x ∂μ.prod μ, 2*base ≤ C x + C x.swap) :
    base ≤ ∫ x, C x ∂μ.prod μ := by
  have hswap : Integrable (fun x : ℝ × ℝ => C x.swap) (μ.prod μ) :=
    hint.swap
  have h := integral_mono_ae (integrable_const (2*base)) (hint.add hswap) hbound
  simp only [Pi.add_apply, integral_const, integral_add hint hswap] at h
  have heq : (∫ x : ℝ × ℝ, C x.swap ∂μ.prod μ) = ∫ x, C x ∂μ.prod μ :=
    integral_prod_swap C
  simp only [probReal_univ, one_smul, heq] at h
  linarith

/-- The low-cap interval has conditional mass p. A bound for the high-cap
part gives a quadratic in p. This is the square-completion used on each layer. -/
theorem layer_quadratic {p j t ell : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hell : ell ≤ 0)
    (hpos : 0 < t + ell) :
    ell - (max 0 (t-j+2*ell))^2 / (4*(t+ell)) ≤
      p * min 0 (j - (1-p)*t) + (1-p)^2 * ell := by
  have den : 0 < 4 * (t+ell) := by positivity
  by_cases hs : j-(1-p)*t ≤ 0
  · rw [min_eq_right hs, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ den]
    have hm : t-j+2*ell ≤ max 0 (t-j+2*ell) := le_max_right _ _
    have hprod := mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg (by linarith : 0 ≤ 4*(t+ell)) hp)
    nlinarith [sq_nonneg (2*(t+ell)*p - max 0 (t-j+2*ell))]
  · rw [min_eq_left (le_of_not_ge hs), mul_zero, zero_add]
    have h₁ : 0 ≤ (max 0 (t-j+2*ell))^2 / (4*(t+ell)) := by positivity
    have h₂ : (1-p)^2 ≤ 1 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp')]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (neg_nonneg.mpr hell)]

#print axioms pair_identity
#print axioms average_pair_lower
#print axioms layer_quadratic

end
end OneSamplePricing.Censor
