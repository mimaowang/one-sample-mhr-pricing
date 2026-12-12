import Pricing.PostedCensor
import Mathlib.Topology.Semicontinuity.Basic

namespace OneSamplePricing.Normalization

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open Shape
open scoped Topology ENNReal
noncomputable section

/-- A finite monopoly benchmark and MHR force even an unbounded tail's
posted revenue to zero. At x, its survival is at most the square at x/2. -/
theorem price_atTop (F : ValueDistribution) (hm : F.IsMHR) :
    Tendsto (fun x : ℝ => x*F.saleProbability x) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun x : ℝ => (2*F.monopolyRevenue)*F.saleProbability (x/2))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have hx₂ : 0 ≤ x/2 := by linarith
    have h := grid_logConcave F hm (x := 0) (d := x/2) hx₂
    rw [sale_zero, one_mul, zero_add, zero_add, show 2*(x/2)=x by ring] at h
    have hr := le_ciSup F.monopoly_bounded (⟨x/2,hx₂⟩ : {p : ℝ // 0 ≤ p})
    change x/2*F.saleProbability (x/2) ≤ F.monopolyRevenue at hr
    calc
      _ ≤ x*F.saleProbability (x/2)^2 := mul_le_mul_of_nonneg_left h hx
      _ = 2*(x/2*F.saleProbability (x/2))*F.saleProbability (x/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  · have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    simpa using (Quantile.sale_atTop F).comp hh |>.const_mul (2*F.monopolyRevenue)

theorem price_upper_semicontinuous (F : ValueDistribution) {p : ℝ} (hp : 0 ≤ p) :
    UpperSemicontinuousAt (fun x : ℝ => x*F.saleProbability x) p := by
  intro y hy
  rw [← nhdsLE_sup_nhdsGE p, Filter.eventually_sup]
  constructor
  · exact (continuousWithinAt_id.mul (Quantile.sale_left_continuous F p)).eventually_lt_const hy
  · have hlim : Tendsto (fun x : ℝ => x*F.saleProbability p) (𝓝[≥] p) (𝓝 (p*F.saleProbability p)) :=
      (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    filter_upwards [hlim.eventually_lt_const hy, self_mem_nhdsWithin] with x hxy hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sale_antitone F (show p ≤ x from hx))
      (hp.trans hx)) hxy

theorem positive_monopoly_attained (F : ValueDistribution) (hm : F.IsMHR)
    (hpos : 0 < F.monopolyRevenue) :
    ∃ p : ℝ, 0 < p ∧ p*F.saleProbability p = F.monopolyRevenue := by
  obtain ⟨q,hq⟩ : ∃ q : {q : ℝ // 0 ≤ q}, 0 < (q:ℝ)*F.saleProbability q := by
    by_contra! h
    exact hpos.not_ge (ciSup_le h)
  obtain ⟨m,hm'⟩ := eventually_atTop.mp ((price_atTop F hm).eventually_lt_const hq)
  let M := max m q.val
  have hqM : q.val ≤ M := le_max_right _ _
  have hM : 0 ≤ M := q.property.trans hqM
  have hsc : UpperSemicontinuousOn (fun x : ℝ => x*F.saleProbability x) (Icc 0 M) :=
    fun x hx => (price_upper_semicontinuous F hx.1).upperSemicontinuousWithinAt _
  obtain ⟨p,hp,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (s := Icc (0:ℝ) M) ⟨q.val, q.property,hqM⟩ isCompact_Icc hsc
  have hqp : q.val*F.saleProbability q ≤ p*F.saleProbability p := hmax ⟨q.property,hqM⟩
  have hpp : 0 < p := by
    by_contra! hn
    rw [le_antisymm hn hp.1, zero_mul] at hqp
    exact hq.not_ge hqp
  refine ⟨p,hpp,le_antisymm (le_ciSup F.monopoly_bounded (⟨p,hp.1⟩ : {p : ℝ // 0 ≤ p})) ?_⟩
  apply ciSup_le
  intro x
  rcases le_or_gt x.val M with hx | hx
  · exact hmax ⟨x.property,hx⟩
  · exact (hm' x ((le_max_left m q.val).trans hx.le)).le.trans hqp

#print axioms price_atTop
#print axioms positive_monopoly_attained

end
end OneSamplePricing.Normalization
