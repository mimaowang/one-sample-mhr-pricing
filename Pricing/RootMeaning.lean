import Pricing.StationaryCertificate
import Pricing.RevenueFormula

namespace OneSamplePricing.RootMeaning

open LeanCert.Core LeanCert.Engine
open OneSamplePricing.StationaryCertificate
open Real Filter
open scoped Topology
noncomputable section

theorem add_eval (ρ : Nat → ℝ) (e f : Expr) :
    Expr.eval ρ (addE e f) = Expr.eval ρ e + Expr.eval ρ f := by
  unfold addE
  split
  · simp [Expr.eval]
  · split <;> simp_all [Expr.eval]
  · split <;> simp_all [Expr.eval]
  · rfl

theorem mul_eval (ρ : Nat → ℝ) (e f : Expr) :
    Expr.eval ρ (mulE e f) = Expr.eval ρ e * Expr.eval ρ f := by
  unfold mulE
  split
  · simp [Expr.eval]
  · split
    · simp_all [Expr.eval]
    · split <;> simp_all [Expr.eval]
  · split
    · simp_all [Expr.eval]
    · split <;> simp_all [Expr.eval]
  · rfl

theorem neg_eval (ρ : Nat → ℝ) (e : Expr) :
    Expr.eval ρ (negE e) = -Expr.eval ρ e := by
  unfold negE
  split <;> simp [Expr.eval]

theorem add_value (J K : Jet) : (J+K).v = addE J.v K.v := rfl
theorem mul_value (J K : Jet) : (J*K).v = mulE J.v K.v := rfl
theorem sub_value (J K : Jet) : (J-K).v = addE J.v (negE K.v) := rfl
theorem neg_value (J : Jet) : (-J).v = negE J.v := rfl

theorem value_num (x : Fin 4 → ℝ) : evalFin numeratorDenominator.1.v x =
    Formula.numerator (x 0) (x 1) (x 2) (x 3) := by
  simp [evalFin,numeratorDenominator,coord,cn,add_value,mul_value,sub_value,neg_value,
    expJ,add_eval,mul_eval,neg_eval,Expr.eval,finEnv,Formula.numerator,sub_eq_add_neg]

theorem value_den (x : Fin 4 → ℝ) : evalFin numeratorDenominator.2.v x =
    Formula.denominator (x 0) (x 1) (x 2) := by
  simp [evalFin,numeratorDenominator,coord,cn,add_value,mul_value,add_eval,mul_eval,Expr.eval,
    finEnv,Formula.denominator]

theorem clearing (x : Fin 4 → ℝ) (hs : SystemZero system x) : x 0*x 3=1 := by
  have h := hs 3
  change x 0*x 3 + ((-1:ℚ):ℝ) = 0 at h
  norm_num at h
  linarith

theorem certificate_ratio {x : Fin 4 → ℝ} (h : FinBoxMem x box) (hs : SystemZero system x) :
    twoRateRatio (x 0) (x 1) (1/(x 2)) = evalFin ratioExpression x := by
  have pos (i : Fin 3) : 0 < x i.castSucc := by
    have hh := (h i.castSucc).1
    apply lt_of_lt_of_le _ hh
    fin_cases i <;> norm_num [box,center]
  have ha := pos 0
  have hk := pos 1
  have hb := pos 2
  have hc : x 3 = 1/x 0 := (eq_div_iff (show x 0 ≠ 0 from ha.ne')).mpr
    (by rw [mul_comm]; exact clearing x hs)
  rw [Formula.ratio_eq (a := x 0) (k := x 1) (b := x 2) ha hk hb, ← hc]
  change _ = evalFin numeratorDenominator.1.v x / evalFin numeratorDenominator.2.v x
  rw [value_num,value_den]

#print axioms certificate_ratio

end
end OneSamplePricing.RootMeaning
