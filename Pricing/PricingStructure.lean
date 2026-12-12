import ScaleInvariant
import TruthfulMHRTarget
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OneSamplePricing

open MeasureTheory ProbabilityTheory Set
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal NNReal
noncomputable section

private theorem sale_nonneg (F : ValueDistribution) (p : ℝ) : 0 ≤ F.saleProbability p :=
  ENNReal.toReal_nonneg

theorem sale_zero (F : ValueDistribution) : F.saleProbability 0 = 1 := by
  let _ := F.probability
  have h : F.measure (Ici 0) = 1 := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
      F.nonnegative_support]
    simp
  simp [ValueDistribution.saleProbability, h]

/-- A four-point consequence of MHR. This includes zero values of survival
and terminal atoms. Later (equal-length) increments of cumulative hazard
are at least as large as earlier increments wherever both ratios exist. -/
theorem sale_four_points (F : ValueDistribution) (hF : F.IsMHR)
    {x y d : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) :
    F.saleProbability x * F.saleProbability (y + d) ≤
      F.saleProbability (x + d) * F.saleProbability y := by
  rcases hd.eq_or_lt with hd | hd
  · simp [← hd]
  let t := d / (y + d - x)
  have hden : 0 < y + d - x := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := by dsimp [t]; apply (div_le_one hden).2; linarith
  have htd : t * (y + d - x) = d := by
    dsimp [t]; field_simp
  have e₁ : (1 - t) * x + (1 - (1 - t)) * (y + d) = x + d := by nlinarith [htd]
  have e₂ : t * x + (1 - t) * (y + d) = y := by nlinarith [htd]
  have h₁ := hF x (y + d) (1 - t) (by linarith) (by linarith)
  have h₂ := hF x (y + d) t ht ht'
  rw [e₁, sub_sub_cancel] at h₁
  rw [e₂] at h₂
  calc
    _ = (F.saleProbability x ^ (1-t) * F.saleProbability (y+d) ^ t) *
        (F.saleProbability x ^ t * F.saleProbability (y+d) ^ (1-t)) := by
      rw [show F.saleProbability x ^ (1-t) * F.saleProbability (y+d) ^ t *
        (F.saleProbability x ^ t * F.saleProbability (y+d) ^ (1-t)) =
        (F.saleProbability x ^ (1-t) * F.saleProbability x ^ t) *
        (F.saleProbability (y+d) ^ t * F.saleProbability (y+d) ^ (1-t)) by ring]
      rw [← Real.rpow_add_of_nonneg (sale_nonneg F _) (by linarith) ht,
        ← Real.rpow_add_of_nonneg (sale_nonneg F _) ht (by linarith)]
      simp
    _ ≤ _ := mul_le_mul h₁ h₂
      (mul_nonneg (Real.rpow_nonneg (sale_nonneg F _) _) (Real.rpow_nonneg (sale_nonneg F _) _))
      (sale_nonneg F _)

theorem sale_reflection_bound (F : ValueDistribution) (hF : F.IsMHR)
    {x p : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) :
    2 * F.saleProbability p ≤ F.saleProbability x ^ 2 + F.saleProbability (p - x) ^ 2 := by
  have h := sale_four_points F hF (x := 0) (y := p-x) (d := x) (by linarith) hx
  rw [sale_zero, one_mul, sub_add_cancel, zero_add] at h
  nlinarith [sq_nonneg (F.saleProbability x - F.saleProbability (p-x))]

private theorem sale_antitone (F : ValueDistribution) : Antitone F.saleProbability := by
  let _ := F.probability
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr hxy))

/-- A market's cumulative sale probabilities on a uniform grid satisfy the
quadratic inequalities used by the finite approximation. -/
theorem grid_logConcave (F : ValueDistribution) (hF : F.IsMHR)
    {x d : ℝ} (hd : 0 ≤ d) :
    F.saleProbability x * F.saleProbability (x + 2*d) ≤ F.saleProbability (x+d)^2 := by
  convert sale_four_points F hF (x := x) (y := x+d) (d := d) (by linarith) hd using 1 <;> ring_nf

#print axioms sale_four_points
#print axioms grid_logConcave

end
end OneSamplePricing
