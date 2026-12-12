import Pricing.MarketFixedFunctions
import Pricing.MarketSlopes

namespace OneSamplePricing.MarketCheck.Fixed

open LeanCert.Core

structure Result where
  range : Box
  ok : Bool

def evaluate (ρ : Nat → Box) : Term → Result
  | .rat q => ⟨point q,true⟩
  | .var i => ⟨ρ i,true⟩
  | .plus x y =>
    let X := evaluate ρ x
    let Y := evaluate ρ y
    ⟨add X.range Y.range,X.ok && Y.ok⟩
  | .times x y =>
    let X := evaluate ρ x
    let Y := evaluate ρ y
    ⟨mul X.range Y.range,X.ok && Y.ok⟩
  | .neg x => let X := evaluate ρ x; ⟨neg X.range,X.ok⟩
  | .recip x => let X := evaluate ρ x; ⟨inv X.range,X.ok && decide (0 < X.range.lo)⟩
  | .exp x =>
    let X := evaluate ρ x
    ⟨exponential X.range,X.ok && expPointOK X.range.lo && expPointOK X.range.hi⟩
  | .moment n x =>
    let X := evaluate ρ x
    ⟨moment n X.range,X.ok && decide (0 ≤ X.range.lo ∧ X.range.hi ≤ 3*scale)⟩
  | .pos x => let X := evaluate ρ x; ⟨posPart X.range,X.ok⟩

theorem evaluate_sound (e : Term) {s : Nat → ℝ} {ρ : Nat → Box} (hs : ∀ i, Fits (ρ i) (s i))
    (h : (evaluate ρ e).ok = true) : Fits (evaluate ρ e).range (value s e) := by
  induction e with
  | rat q => exact point_fits q
  | var i => exact hs i
  | plus x y ix iy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    exact add_fits (ix hx) (iy hy)
  | times x y ix iy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    exact mul_fits (ix hx) (iy hy)
  | neg x ix => exact neg_fits (ix h)
  | recip x ix =>
    obtain ⟨hx,hp⟩ := Bool.and_eq_true_iff.mp h
    exact inv_fits (ix hx) (of_decide_eq_true hp)
  | exp x ix =>
    obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,hl⟩ := Bool.and_eq_true_iff.mp hh
    exact exponential_fits (ix hx) hl hr
  | moment n x ix =>
    obtain ⟨hx,hd⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hr⟩ := of_decide_eq_true hd
    exact moment_fits n (ix hx) hl hr
  | pos x ix => exact pos_fits (ix h)

def enclose (K U : IntervalRat) := evaluate (inputs (boxOf discountRange) (boxOf K) (boxOf U))

theorem enclose_sound {a k u : ℝ} {K U : IntervalRat} (ha : a ∈ discountRange)
    (hk : k ∈ K) (hu : u ∈ U) (e : Term) (h : (enclose K U e).ok = true) :
    Fits (enclose K U e).range (value (inputs a k u) e) := by
  apply evaluate_sound e _ h
  rintro (_ | i)
  · exact boxOf_fits ha
  · cases i with
    | zero => exact boxOf_fits hk
    | succ => exact boxOf_fits hu

def second (i j : Bool) := partialTerm j (partialTerm i revenue)

def hessianCheck (K U : IntervalRat) : Bool :=
  let A := enclose K U (second false false)
  let B := enclose K U (second false true)
  let C := enclose K U (second true false)
  let D := enclose K U (second true true)
  let M := add B.range C.range
  A.ok && B.ok && C.ok && D.ok && decide (0 < A.range.lo) &&
    decide ((mul M M).hi ≤ 4*(mul A.range D.range).lo)

def correction (useLoss : Bool) : Term :=
  let a := Term.var 0
  let k := Term.var 1
  let b := 1/Term.var 2
  if useLoss then (-k).exp*penalty a b (1/a) (penalty a b (1/(a*a)) 0) else 0

def absoluteBound (I : Box) : ℤ := max (-I.lo) I.hi
def radius (I : IntervalRat) : Box := point (I.width/2)
def movement (I : IntervalRat) (d : Box) := mul (exactInt (absoluteBound d)) (radius I)

def centerCheck (useLoss : Bool) (K U : IntervalRat) : Bool :=
  let B := enclose (.singleton K.midpoint) (.singleton U.midpoint) revenue
  let C := enclose K U (correction useLoss)
  let Dk := enclose K U (partialTerm false revenue)
  let Du := enclose K U (partialTerm true revenue)
  B.ok && C.ok && Dk.ok && Du.ok && decide (0 ≤ K.lo ∧ 0 < U.lo) &&
    decide ((point targetUpper).hi ≤ B.range.lo+C.range.lo-
      (movement K Dk.range).hi-(movement U Du.range).hi)

#print axioms enclose_sound

end OneSamplePricing.MarketCheck.Fixed
