import Pricing.RootMeaning
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OneSamplePricing.RootMeaning

open LeanCert.Core LeanCert.Engine
open OneSamplePricing.StationaryCertificate
open Real Filter
open scoped Topology
noncomputable section

def Valid (ρ : ℝ → Fin 4 → ℝ) (t : ℝ) (i : Fin 3) (J : Jet) : Prop :=
  HasDerivAt (fun s => evalFin J.v (ρ s)) (evalFin (J.der i) (ρ t)) t

private theorem vadd {ρ t i J K} (hj : Valid ρ t i J) (hk : Valid ρ t i K) :
    Valid ρ t i (J+K) := by
  unfold Valid at *
  convert hj.add hk using 1
  · funext s; exact add_eval _ _ _
  · exact add_eval _ _ _

private theorem vneg {ρ t i J} (hj : Valid ρ t i J) : Valid ρ t i (-J) := by
  unfold Valid at *
  convert hj.neg using 1
  · funext s; exact neg_eval _ _
  · exact neg_eval _ _

private theorem vsub {ρ t i J K} (hj : Valid ρ t i J) (hk : Valid ρ t i K) :
    Valid ρ t i (J-K) := vadd hj (vneg hk)

private theorem vmul {ρ t i J K} (hj : Valid ρ t i J) (hk : Valid ρ t i K) :
    Valid ρ t i (J*K) := by
  unfold Valid at *
  convert hj.mul hk using 1
  · funext s; exact mul_eval _ _ _
  · change Expr.eval _ (addE (mulE _ _) (mulE _ _)) = _
    simp only [add_eval,mul_eval,evalFin]

private theorem vexp {ρ t i J} (hj : Valid ρ t i J) : Valid ρ t i (expJ J) := by
  unfold Valid at *
  convert hj.exp using 1
  · rfl
  · exact mul_eval _ _ _

def reciproc : Jet := ⟨.var 3, ![negE (mulE (.var 3) (.var 3)), .const 0, .const 0]⟩
def lift (x : Fin 3 → ℝ) : Fin 4 → ℝ := ![x 0,x 1,x 2,1/x 0]
def line (x : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) := lift (Function.update x i s)

private theorem coordinate (x : Fin 3 → ℝ) (i j : Fin 3) :
    Valid (line x i) (x i) i (coord j) := by
  fin_cases i <;> fin_cases j <;> simp [Valid,line,lift,coord,evalFin,finEnv,
    Function.update] <;> first | exact hasDerivAt_id _ | exact hasDerivAt_const _ _

private theorem recip_valid (x : Fin 3 → ℝ) (hx : x 0 ≠ 0) (i : Fin 3) :
    Valid (line x i) (x i) i reciproc := by
  fin_cases i <;> simp [Valid,line,lift,reciproc,evalFin,Expr.eval,finEnv,Function.update,
    negE,mulE,one_div] <;> first | exact hasDerivAt_const _ _ |
      simpa [pow_two] using hasDerivAt_inv hx

theorem numerator_denominator_valid (x : Fin 3 → ℝ) (hx : x 0 ≠ 0) (i : Fin 3) :
    Valid (line x i) (x i) i numeratorDenominator.1 ∧
    Valid (line x i) (x i) i numeratorDenominator.2 := by
  have hc (q : ℚ) : Valid (line x i) (x i) i (cn q) := by
    simpa [Valid,cn,evalFin,Expr.eval] using hasDerivAt_const (x i) (q:ℝ)
  have x₀ := coordinate x i 0
  have x₁ := coordinate x i 1
  have x₂ := coordinate x i 2
  have xr := recip_valid x hx i
  have one := hc 1
  have d := vadd one x₀
  have v := vadd x₂ (vmul x₀ x₁)
  have em := vexp (vmul (vneg x₀) x₁)
  have den := vmul (vmul (vmul (vmul (vmul x₁ d) d) x₂) v) v
  have p₁ := vmul (vmul (vmul (vmul x₀ x₂) v) v)
    (vsub (vexp x₁) (vmul (vadd one (vmul d x₁)) em))
  have p₂ := vmul (vmul (vmul (vmul (vmul (vmul (vmul x₀ em) x₁) d) d) x₂) x₂) (vadd v one)
  have inside := vsub (vadd (vmul (vmul (vmul (vmul xr d) x₂) v) v) (vmul v v))
    (vmul (vmul (vmul (vmul d d) x₂) x₂) (vadd (vmul xr v) one))
  have p₃ := vmul (vmul (vmul x₀ (vexp (vsub (vneg x₁) (vmul x₂ (vsub xr one))))) x₁) inside
  exact ⟨vadd (vadd p₁ p₂) p₃,den⟩

theorem derivative_ratio (x : Fin 3 → ℝ) (ha : 0 < x 0) (hk : 0 < x 1) (hb : 0 < x 2)
    (i : Fin 3) : HasDerivAt (fun t => evalFin ratioExpression (line x i t))
      (evalFin (system i.castSucc) (lift x) / (Formula.denominator (x 0) (x 1) (x 2))^2) (x i) := by
  obtain ⟨hN,hD⟩ := numerator_denominator_valid x ha.ne' i
  have hx : line x i (x i) = lift x := by simp [line]
  have hd : evalFin numeratorDenominator.2.v (line x i (x i)) ≠ 0 := by
    rw [hx,value_den]
    exact (Formula.denominator_pos ha hk hb).ne'
  have h := HasDerivAt.div hN hD hd
  convert h using 1
  · rfl
  rw [hx,value_den]
  have score : evalFin (system i.castSucc) (lift x) =
      evalFin numeratorDenominator.2.v (lift x)*evalFin (numeratorDenominator.1.der i) (lift x) -
      evalFin numeratorDenominator.1.v (lift x)*evalFin (numeratorDenominator.2.der i) (lift x) := by
    fin_cases i <;> change Expr.eval _ (addE (mulE _ _) (negE (mulE _ _))) = _ <;>
      simp only [evalFin,add_eval,mul_eval,neg_eval,sub_eq_add_neg] <;> rfl
  rw [score,value_den]
  dsimp [lift]
  ring

#print axioms derivative_ratio

end
end OneSamplePricing.RootMeaning
