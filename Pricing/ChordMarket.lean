import Pricing.CensorLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace OneSamplePricing.Chord

open MeasureTheory ProbabilityTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open Shape TwoRate Censor
noncomputable section

def initial (F : ValueDistribution) := -logSale F 1
def tail (F : ValueDistribution) (c : ℝ) := (logSale F 1-logSale F c)/(c-1)
def residual (F : ValueDistribution) (c x : ℝ) :=
  F.saleProbability x / exp (-(H (initial F) (tail F c) x))

theorem initial_nonneg (F : ValueDistribution) : 0 ≤ initial F := by
  let _ := F.probability
  apply neg_nonneg.mpr
  apply Real.log_nonpos ENNReal.toReal_nonneg
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact prob_le_one

theorem matched_at_c (F : ValueDistribution) {c : ℝ} (hc : 1 < c)
    (hk : initial F ≤ tail F c) (hsc : 0 < F.saleProbability c) :
    exp (-(H (initial F) (tail F c) c)) = F.saleProbability c := by
  rw [H_tail (initial_nonneg F) hk hc.le]
  have h : tail F c*(c-1) = logSale F 1-logSale F c := by
    unfold tail; field_simp
  rw [h, initial, show -(-logSale F 1+(logSale F 1-logSale F c)) = logSale F c by ring]
  exact Real.exp_log hsc

theorem residual_left (F : ValueDistribution) (c x : ℝ) :
    ContinuousWithinAt (residual F c) (Iic x) x :=
  (Quantile.sale_left_continuous F x).div (H_continuous _ _).neg.rexp.continuousAt.continuousWithinAt
    (exp_pos _).ne'

theorem residual_antitone (F : ValueDistribution) (hm : F.IsMHR) {c : ℝ} (hc : 1 < c)
    (hk : initial F ≤ tail F c) : AntitoneOn (residual F c) (Ici c) := by
  intro x hx y hy hxy
  have hs : 0 ≤ F.saleProbability y := ENNReal.toReal_nonneg
  rcases hs.eq_or_lt with hz | hsy
  · simp [residual, ← hz, div_nonneg (show 0 ≤ F.saleProbability x from ENNReal.toReal_nonneg) (exp_pos _).le]
  have hsx := hsy.trans_le (Shape.sale_antitone F hxy)
  have hx' : 1 ≤ x := hc.le.trans hx
  have hy' : 1 ≤ y := hc.le.trans hy
  apply (Real.log_le_log_iff (div_pos hsy (exp_pos _)) (div_pos hsx (exp_pos _))).mp
  simp only [Real.log_div hsy.ne' (exp_pos _).ne', Real.log_div hsx.ne' (exp_pos _).ne',
    Real.log_exp, H_tail (initial_nonneg F) hk hx', H_tail (initial_nonneg F) hk hy']
  have hh := excess_tail F hm hc hx hxy hsy
  change tail F c * (y-x) ≤ Real.log (F.saleProbability x)-Real.log (F.saleProbability y) at hh
  linarith

theorem capLaw (F : ValueDistribution) (hm : F.IsMHR) {c M : ℝ} (hc : 1 < c)
    (hcM : c ≤ M) (hk : initial F ≤ tail F c) (hsc : 0 < F.saleProbability c) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ x, ν (Ici x) =
      ENNReal.ofReal (if x ≤ M then residual F c (max x c) else 0) := by
  have eqone : residual F c c = 1 := by rw [residual, matched_at_c F hc hk hsc, div_self hsc.ne']
  let L := boundedTail (residual F c) c M hcM eqone
    (fun x _ => div_nonneg ENNReal.toReal_nonneg (exp_pos _).le)
    (residual_antitone F hm hc hk) (residual_left F c)
  exact ⟨L.law, inferInstance, L.realize⟩

theorem two_chords_below (F : ValueDistribution) (hm : F.IsMHR) {c : ℝ}
    (hc : 1 < c) (hk : initial F ≤ tail F c) (hsc : 0 < F.saleProbability c)
    {x : ℝ} (hx : x ≤ c) :
    exp (-(H (initial F) (tail F c) x)) ≤ F.saleProbability x := by
  have hsx := hsc.trans_le (Shape.sale_antitone F hx)
  have hsone := hsc.trans_le (Shape.sale_antitone F hc.le)
  by_cases h₀ : x ≤ 0
  · rw [H_left (initial_nonneg F) hk h₀, neg_zero, exp_zero, ← sale_zero F]
    exact Shape.sale_antitone F h₀
  apply le_trans _ (le_of_eq (Real.exp_log hsx))
  apply Real.exp_le_exp.mpr
  rcases le_total x 1 with h | h
  · rw [H_body (initial_nonneg F) hk (le_of_not_ge h₀) h, initial]
    have hh := body_log_bound F hm hsone (le_of_not_ge h₀) h
    change _ ≤ logSale F x
    linarith
  · rw [H_tail (initial_nonneg F) hk h, initial]
    exact le_trans (le_of_eq (by unfold tail; ring)) (tail_chord_bound F hm hc hsc h hx)

theorem body_price_monotone {k : ℝ} (hk' : k ≤ 1) :
    MonotoneOn (fun x : ℝ => x*exp (-k*x)) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · fun_prop
  · intro x _
    fun_prop
  · intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := interior_subset hx
    have hd := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul (-k)).exp)
    simp only [id_eq, one_mul, mul_one] at hd
    change 0 ≤ deriv (id * fun x : ℝ => exp (-k*x)) x
    rw [hd.deriv]
    nlinarith [mul_nonneg (Real.exp_pos (-k*x)).le
      (sub_nonneg.mpr (show k*x ≤ 1 by nlinarith [mul_le_mul hk' hx'.2 hx'.1 zero_le_one]))]

#print axioms capLaw
#print axioms two_chords_below

end
end OneSamplePricing.Chord
