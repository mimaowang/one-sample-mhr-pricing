import Pricing.MarketMomentBounds
import LeanCert.Engine.IntervalEvalDyadic

namespace OneSamplePricing.MarketCheck

open LeanCert.Core LeanCert.Engine

inductive Term where
  | rat (q : ℚ) | var (i : Nat)
  | plus (x y : Term) | neg (x : Term) | times (x y : Term)
  | recip (x : Term) | exp (x : Term) | moment (n : Nat) (x : Term)
  | pos (x : Term)
  deriving Inhabited

instance : Add Term := ⟨.plus⟩
instance : Neg Term := ⟨.neg⟩
instance : Sub Term := ⟨fun x y => x+(-y)⟩
instance : Mul Term := ⟨.times⟩
instance : Div Term := ⟨fun x y => x*y.recip⟩
instance (n : Nat) : OfNat Term n := ⟨.rat n⟩

noncomputable def value (ρ : Nat → ℝ) : Term → ℝ
  | .rat q => q | .var i => ρ i
  | .plus x y => value ρ x + value ρ y | .neg x => -(value ρ x)
  | .times x y => value ρ x * value ρ y | .recip x => (value ρ x)⁻¹
  | .exp x => Real.exp (value ρ x) | .moment n x => TwoRate.unitMoment n (value ρ x)
  | .pos x => max 0 (value ρ x)

def outward (I : IntervalRat) : IntervalRat := (IntervalDyadic.ofIntervalRat I (-44)).toIntervalRat

theorem mem_outward {r : ℝ} {I : IntervalRat} (h : r ∈ I) : r ∈ outward I :=
  IntervalDyadic.mem_toIntervalRat.mpr (IntervalDyadic.mem_ofIntervalRat h _ (by decide))

def maxZero (I : IntervalRat) : IntervalRat :=
  ⟨max 0 I.lo,max 0 I.hi,max_le_max le_rfl I.le⟩

theorem mem_maxZero {r : ℝ} {I : IntervalRat} (h : r ∈ I) : max 0 r ∈ maxZero I := by
  simpa only [IntervalRat.mem_def,maxZero,Rat.cast_max,Rat.cast_zero] using
    And.intro (max_le_max (le_refl (0:ℝ)) h.1) (max_le_max (le_refl (0:ℝ)) h.2)

/-- The validity bit records precisely the positivity checks needed for a
reciprocal and the Taylor domain needed for a moment. -/
structure Bound where
  range : IntervalRat
  ok : Bool := true

def compute (ρ : Nat → IntervalRat) : Term → Bound
  | .rat q => ⟨IntervalRat.singleton q,true⟩
  | .var i => ⟨ρ i,true⟩
  | .plus x y => let X := compute ρ x; let Y := compute ρ y
                 ⟨X.range.add Y.range,X.ok && Y.ok⟩
  | .times x y => let X := compute ρ x; let Y := compute ρ y
                  ⟨outward (X.range.mulFast Y.range),X.ok && Y.ok⟩
  | .neg x => let X := compute ρ x; ⟨X.range.neg,X.ok⟩
  | .recip x => let X := compute ρ x
                ⟨outward (invInterval X.range),X.ok && decide (0 < X.range.lo)⟩
  | .exp x => let X := compute ρ x; ⟨outward (X.range.expComputable 12),X.ok⟩
  | .moment n x => let X := compute ρ x
                   ⟨outward (TwoRate.momentBox n 18 X.range),
                     X.ok && decide (0 ≤ X.range.lo ∧ X.range.hi ≤ 3)⟩
  | .pos x => let X := compute ρ x; ⟨maxZero X.range,X.ok⟩

theorem compute_sound (e : Term) {s : Nat → ℝ} {ρ : Nat → IntervalRat} (hs : ∀ i, s i ∈ ρ i)
    (h : (compute ρ e).ok = true) : value s e ∈ (compute ρ e).range := by
  induction e with
  | rat q => exact IntervalRat.mem_singleton q
  | var i => exact hs i
  | plus x y ix iy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    exact IntervalRat.mem_add (ix hx) (iy hy)
  | neg x ix => exact IntervalRat.mem_neg (ix h)
  | times x y ix iy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    exact mem_outward (IntervalRat.mem_mulFast (ix hx) (iy hy))
  | recip x ix =>
    obtain ⟨hx,hp⟩ := Bool.and_eq_true_iff.mp h
    exact mem_outward (mem_invInterval_pos (ix hx) (of_decide_eq_true hp))
  | exp x ix => exact mem_outward (IntervalRat.mem_expComputable (ix h) _)
  | moment n x ix =>
    obtain ⟨hx,hd⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hh⟩ := of_decide_eq_true hd
    exact mem_outward (TwoRate.momentBox_sound (ix hx) hl hh _ _)
  | pos x ix => exact mem_maxZero (ix h)

#print axioms compute_sound

end OneSamplePricing.MarketCheck
