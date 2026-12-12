import Pricing.StationaryCertificate
import LeanCert.Engine.IntervalEvalDyadic

namespace OneSamplePricing.DiscountCertificate

open LeanCert.Core LeanCert.Engine
open OneSamplePricing.StationaryCertificate

/-- Derivative along (a,k,b,1/a) for the arithmetic/exponential fragment. -/
def diffA : Expr → Expr
  | .const _ => .const 0
  | .var i => if i=0 then .const 1 else if i=3 then negE (mulE (.var 3) (.var 3)) else .const 0
  | .add e f => addE (diffA e) (diffA f)
  | .mul e f => addE (mulE (diffA e) f) (mulE e (diffA f))
  | .neg e => negE (diffA e)
  | .exp e => mulE (.exp e) (diffA e)
  | _ => .const 0

def farGap := addE (mulE (.const 0.6472162110264) numeratorDenominator.2.v)
  (negE numeratorDenominator.1.v)
def localSlope := negE (diffA (system 0))

def interval (l r : ℚ) : IntervalRat := ⟨min l r, max l r, min_le_max⟩
def ranges (l r : ℚ) : Fin 4 → IntervalRat :=
  ![interval l r, box 1, box 2, interval (1/r) (1/l)]
def cfg : DyadicConfig := {precision := -56, taylorDepth := 13}
def env (l r : ℚ) (i : Nat) := IntervalDyadic.ofIntervalRat (finBoxEnv (ranges l r) i) cfg.precision

def positiveBox (e : Expr) (l r : ℚ) : Bool :=
  match evalIntervalDyadicChecked e (env l r) cfg with
  | .ok I => decide (0 < I.lo.toRat)
  | .error _ => false

def cover (e : Expr) (l r : ℚ) : Nat → Bool
  | 0 => positiveBox e l r
  | n+1 => if positiveBox e l r then true else
      cover e l ((l+r)/2) n && cover e ((l+r)/2) r n

private theorem interval_mem {q s : ℚ} {x : ℝ} (hqx : (q:ℝ) ≤ x) (hxs : x ≤ (s:ℝ)) :
    x ∈ interval q s := by
  have hqs : q ≤ s := by exact_mod_cast hqx.trans hxs
  exact ⟨by simpa [interval, min_eq_left hqs] using hqx,
    by simpa [interval, max_eq_right hqs] using hxs⟩

private theorem positiveBox_sound (e : Expr) {k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2)
    {l r : ℚ} (hl : 0 < l) {a : ℝ} (hla : (l:ℝ) ≤ a) (har : a ≤ (r:ℝ))
    (hbox : positiveBox e l r = true) : 0 < evalFin e ![a,k,b,1/a] := by
    have ha : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl) hla
    have hmem : FinBoxMem ![a,k,b,1/a] (ranges l r) := by
      intro i
      fin_cases i
      · exact interval_mem hla har
      · exact hk
      · exact hb
      · apply interval_mem
        · push_cast
          exact one_div_le_one_div_of_le ha har
        · push_cast
          exact one_div_le_one_div_of_le (by exact_mod_cast hl) hla
    unfold positiveBox at hbox
    split at hbox
    next I hI =>
      have pos : 0 < I.lo.toRat := of_decide_eq_true hbox
      have hm := evalIntervalDyadicChecked_correct e (finEnv ![a,k,b,1/a]) (env l r)
        (fun i => IntervalDyadic.mem_ofIntervalRat (finEnv_mem_finBoxEnv hmem i) cfg.precision (by decide))
        cfg (by decide) I hI
      exact lt_of_lt_of_le (by exact_mod_cast pos) hm.1
    next => contradiction
theorem cover_sound (e : Expr) (n : Nat) {k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2)
    {l r : ℚ} (hl : 0 < l) {a : ℝ} (hla : (l:ℝ) ≤ a) (har : a ≤ (r:ℝ))
    (h : cover e l r n = true) : 0 < evalFin e ![a,k,b,1/a] := by
  induction n generalizing l r with
  | zero => exact positiveBox_sound e hk hb hl hla har h
  | succ n ih =>
    simp only [cover] at h
    split at h
    next hp => exact positiveBox_sound e hk hb hl hla har hp
    next =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      let m := (l+r)/2
      rcases le_total a (m:ℝ) with hm | hm
      · exact ih hl hla hm h₁
      · have hlr : l ≤ r := by exact_mod_cast hla.trans har
        exact ih (by dsimp [m]; linarith) hm har h₂

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem central_slope_table : cover localSlope (71/100) (82/100) 15 = true := by decide +kernel

#print axioms cover_sound
#print axioms central_slope_table

end OneSamplePricing.DiscountCertificate
