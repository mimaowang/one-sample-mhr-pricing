import Pricing.DiscountOuter
import Pricing.RootDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace OneSamplePricing.DiscountCertificate

open LeanCert.Core LeanCert.Engine OneSamplePricing.StationaryCertificate
open OneSamplePricing.RootMeaning
open Set Real Filter
open scoped Topology
noncomputable section

inductive SmoothCode : Expr → Prop where
  | C (q) : SmoothCode (.const q)
  | V (i) : SmoothCode (.var i)
  | A {e f} : SmoothCode e → SmoothCode f → SmoothCode (.add e f)
  | M {e f} : SmoothCode e → SmoothCode f → SmoothCode (.mul e f)
  | N {e} : SmoothCode e → SmoothCode (.neg e)
  | E {e} : SmoothCode e → SmoothCode (.exp e)

def supported : Expr → Bool
  | .const _ | .var _ => true
  | .add e f | .mul e f => supported e && supported f
  | .neg e | .exp e => supported e
  | _ => false

private theorem smooth_of_supported (e : Expr) (h : supported e=true) : SmoothCode e := by
  induction e <;> simp only [supported,Bool.and_eq_true] at h
  all_goals first
    | contradiction
    | exact .C _
    | exact .V _
    | apply SmoothCode.A <;> solve_by_elim [h.1,h.2]
    | apply SmoothCode.M <;> solve_by_elim [h.1,h.2]
    | apply SmoothCode.N; solve_by_elim
    | apply SmoothCode.E; solve_by_elim

def curve (e : Expr) (k b a : ℝ) := evalFin e ![a,k,b,1/a]

theorem differentiate_curve {e : Expr} (he : SmoothCode e) (k b a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (curve e k b) (curve (diffA e) k b a) a := by
  induction he with
  | C q =>
    change HasDerivAt (fun _ : ℝ => (q:ℝ)) ((0:ℚ):ℝ) a
    simpa using hasDerivAt_const a (q:ℝ)
  | V j =>
    change HasDerivAt (fun t : ℝ => evalFin (.var j) ![t,k,b,1/t]) _ a
    by_cases hj : j<4
    · interval_cases j <;> simp [curve,evalFin,finEnv,Expr.eval,diffA,negE,mulE,one_div]
      <;> first | exact hasDerivAt_id _ | exact hasDerivAt_const _ _ |
        simpa [pow_two] using hasDerivAt_inv ha
    · have h₀ : j ≠ 0 := by omega
      have h₃ : j ≠ 3 := by omega
      simpa [curve,evalFin,finEnv,Expr.eval,diffA,hj,h₀,h₃] using hasDerivAt_const a (0:ℝ)
  | A _ _ ie iy =>
    convert ie.add iy using 1
    · rfl
    · exact add_eval _ _ _
  | M _ _ ie iy =>
    convert ie.mul iy using 1
    · rfl
    · simp only [curve,evalFin,diffA,add_eval,mul_eval]
  | N _ ie =>
    convert ie.neg using 1
    · rfl
    · exact neg_eval _ _
  | E _ ie =>
    convert ie.exp using 1
    · rfl
    · exact mul_eval _ _ _

private theorem ratio_deriv {a k b : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    HasDerivAt (curve ratioExpression k b)
      (curve (system 0) k b a/(Formula.denominator a k b)^2) a := by
  let x : Fin 3 → ℝ := ![a,k,b]
  have eqline (t : ℝ) : line x 0 t = ![t,k,b,1/t] := by
    ext i; fin_cases i <;> simp [line,lift,x,Function.update]
  have h := derivative_ratio x ha hk hb 0
  simp only [eqline] at h
  exact h

private theorem score_smooth : SmoothCode (system 0) :=
  smooth_of_supported _ (by decide +kernel)

private theorem central_antitone {k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2) :
    AntitoneOn (curve (system 0) k b) (Icc ((71/100:ℚ):ℝ) ((82/100:ℚ):ℝ)) := by
  have hD (a : ℝ) (ha : a ∈ Icc ((71/100:ℚ):ℝ) ((82/100:ℚ):ℝ)) :=
    differentiate_curve score_smooth k b a (show a ≠ 0 by have := ha.1; norm_num at this; linarith)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun a ha => (hD a ha).continuousAt.continuousWithinAt
  · exact fun a ha => (hD a (interior_subset ha)).differentiableAt.differentiableWithinAt
  · intro a hi
    have ha := interior_subset hi
    have h := cover_sound _ _ hk hb (by norm_num) ha.1 ha.2 central_slope_table
    change 0 < Expr.eval _ (negE _) at h
    rw [neg_eval] at h
    rw [(hD a ha).deriv]
    exact (neg_pos.mp h).le

/-- The single stationary discount globally maximizes the actual elementary
ratio on [1/5,1] at the certified hard-market parameters. -/
theorem optimal_on_interval {α k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2)
    (hα : α ∈ Icc ((71/100:ℚ):ℝ) ((82/100:ℚ):ℝ)) (hz : curve (system 0) k b α = 0)
    {a : ℝ} (ha : ((1/5:ℚ):ℝ) ≤ a) (ha' : a ≤ 1) :
    curve ratioExpression k b a ≤ curve ratioExpression k b α := by
  have hkp : 0 < k := lt_of_lt_of_le (by norm_num [box,StationaryCertificate.center]) hk.1
  have hbp : 0 < b := lt_of_lt_of_le (by norm_num [box,StationaryCertificate.center]) hb.1
  have hα₁ : ((1/5:ℚ):ℝ) ≤ α := le_trans (by norm_num) hα.1
  have hα₂ : α ≤ 1 := hα.2.trans (by norm_num)
  have hd (x : ℝ) (hx : ((1/5:ℚ):ℝ) ≤ x) :=
    ratio_deriv (k := k) (b := b) (lt_of_lt_of_le (by norm_num) hx) hkp hbp
  rcases le_total a α with h | h
  · have hm : MonotoneOn (curve ratioExpression k b) (Icc ((1/5:ℚ):ℝ) α) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        rw [(hd x hxi.1).deriv]
        apply div_nonneg _ (sq_nonneg _)
        rcases le_total x ((71/100:ℚ):ℝ) with hx₁ | hx₁
        · exact (increasing_score hk hb hxi.1 hx₁).le
        · exact hz ▸ central_antitone hk hb ⟨hx₁,hxi.2.trans hα.2⟩ hα hxi.2
    exact hm ⟨ha,h⟩ ⟨hα₁,le_rfl⟩ h
  · have hm : AntitoneOn (curve ratioExpression k b) (Icc α 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hd x (hα₁.trans hx.1)).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (hα₁.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        rw [(hd x (hα₁.trans hxi.1)).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        rcases le_total x ((82/100:ℚ):ℝ) with hx₂ | hx₂
        · exact hz ▸ central_antitone hk hb hα ⟨hα.1.trans hxi.1,hx₂⟩ hxi.1
        · have hm := decreasing_score hk hb hx₂ hxi.2
          change 0 < Expr.eval _ (negE _) at hm
          rw [neg_eval] at hm
          exact (neg_pos.mp hm).le
    exact hm ⟨le_rfl,hα₂⟩ ⟨h,ha'⟩ h

#print axioms optimal_on_interval

end
end OneSamplePricing.DiscountCertificate
