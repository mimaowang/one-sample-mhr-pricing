import Pricing.MomentEnclosure
import LeanCert.Core.IntervalRat.Basic

namespace OneSamplePricing.TwoRate

open LeanCert.Core Finset

/-- Rational coefficients allow the smaller market boxes to be checked by
the kernel without evaluating a real integral. -/
def rationalMoment (n d : ℕ) (q : ℚ) : ℚ :=
  ∑ j ∈ range (d+1), (-q)^j/((j.factorial:ℚ)*(n+j+1:ℕ))

theorem cast_rationalMoment (n d : ℕ) (q : ℚ) :
    (rationalMoment n d q : ℝ) = momentPolynomial n d (q:ℝ) := by
  simp [rationalMoment,momentPolynomial]

def momentRadius (d : ℕ) : ℚ := 3^(d+1)/(d+1).factorial

/-- Endpoints can be evaluated separately because the underlying integral
is decreasing. An inexpensive degree is enough away from the isolated root. -/
def momentBox (n d : ℕ) (I : IntervalRat) : IntervalRat :=
  let l := rationalMoment n d I.hi - momentRadius d
  let h := rationalMoment n d I.lo + momentRadius d
  ⟨min l h,max l h,min_le_max⟩

theorem momentBox_sound {q : ℝ} {I : IntervalRat} (hq : q ∈ I)
    (hl : 0 ≤ I.lo) (hh : I.hi ≤ 3) (n d : ℕ) : unitMoment n q ∈ momentBox n d I := by
  have hlr : (0:ℝ) ≤ I.lo := by exact_mod_cast hl
  have hhr : (I.hi:ℝ) ≤ 3 := by exact_mod_cast hh
  have order : (I.lo:ℝ) ≤ I.hi := by exact_mod_cast I.le
  have er₀ := abs_le.mp (moment_error n d hlr (order.trans hhr))
  have er₁ := abs_le.mp (moment_error n d (hlr.trans order) hhr)
  have radius : (momentRadius d : ℝ) = (3:ℝ)^(d+1)/(d+1).factorial := by simp [momentRadius]
  rw [IntervalRat.mem_def]
  simp only [momentBox,Rat.cast_min,Rat.cast_max,Rat.cast_add,Rat.cast_sub,cast_rationalMoment,radius]
  exact ⟨(min_le_left _ _).trans ((by linarith only [er₁.1] : _ ≤ unitMoment n (I.hi:ℝ)).trans
    (moment_antitone n hq.2)),(moment_antitone n hq.1).trans
      ((by linarith only [er₀.2] : unitMoment n (I.lo:ℝ) ≤ _).trans (le_max_right _ _))⟩

#print axioms momentBox_sound

end OneSamplePricing.TwoRate
