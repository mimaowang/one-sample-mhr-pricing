import Pricing.MarketArithmetic

namespace OneSamplePricing.MarketCheck

open LeanCert.Core

def inputs {α : Type} (a k u : α) : Nat → α
  | 0 => a | 1 => k | _ => u

def revenue : Term :=
  let a := Term.var 0; let k := Term.var 1; let u := Term.var 2
  let d := 1+a; let v := 1+a*k*u
  a*k.exp*k*((d*k).moment 1) + a*(-a*k).exp*(1/v+u/(v*v)) +
    a*(-k-(1/a-1)/u).exp*(1/(a*d)+u/(d*d)-1/(a*v)-u/(v*v))

def penalty (a b z ell : Term) : Term :=
  let d := 1+a
  let j := (b*(2-d*z)).exp*(a*a*z/d-a/(b*(d*d)))
  let t := (b*(2-(1+1/a)*z)).exp*(z/d+a/(b*(d*d)))
  let p := (t-j+2*ell).pos
  ell-p*p/(4*(t+ell))

def adjusted (withLoss : Bool) : Term :=
  let a := Term.var 0; let k := Term.var 1; let u := Term.var 2
  let b := 1/u
  if withLoss then revenue+(-k).exp*penalty a b (1/a) (penalty a b (1/(a*a)) 0)
  else revenue

@[simp] theorem value_add (s : Nat → ℝ) (x y : Term) : value s (x+y) = value s x+value s y := rfl
@[simp] theorem value_mul (s : Nat → ℝ) (x y : Term) : value s (x*y) = value s x*value s y := rfl
@[simp] theorem value_neg (s : Nat → ℝ) (x : Term) : value s (-x) = -value s x := rfl
@[simp] theorem value_sub (s : Nat → ℝ) (x y : Term) : value s (x-y) = value s x-value s y := rfl
@[simp] theorem value_div (s : Nat → ℝ) (x y : Term) : value s (x/y) = value s x/value s y := by
  change _*(_⁻¹)=_; rw [div_eq_mul_inv]
@[simp] theorem value_num (s : Nat → ℝ) (n : Nat) : value s (OfNat.ofNat n) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = _; norm_cast

def discountRange : IntervalRat := ⟨76315941445533/10^14,76315941445534/10^14,by norm_num⟩
def targetUpper : ℚ := 6472162110266/10^13

def directCheck (withLoss : Bool) (K U : IntervalRat) : Bool :=
  let result := compute (inputs discountRange K U) (adjusted withLoss)
  result.ok && decide (targetUpper ≤ result.range.lo)

theorem directCheck_sound {a k u : ℝ} {K U : IntervalRat} {m : Bool}
    (ha : a ∈ discountRange) (hk : k ∈ K) (hu : u ∈ U) (h : directCheck m K U = true) :
    (targetUpper:ℝ) ≤ value (inputs a k u) (adjusted m) := by
  obtain ⟨hok,hl⟩ := Bool.and_eq_true_iff.mp h
  have hs : ∀ i, inputs a k u i ∈ inputs discountRange K U i := by
    rintro (_ | i)
    · exact ha
    · cases i with
      | zero => exact hk
      | succ => exact hu
  have hm := compute_sound (adjusted m) hs hok
  exact le_trans (by exact_mod_cast of_decide_eq_true hl) hm.1

/-- Subdivision tracks the full rectangle, including all shared edges. -/
def cover (check : IntervalRat → IntervalRat → Bool) (K U : IntervalRat) : Nat → Bool
  | 0 => check K U
  | n+1 => if check K U then true else if U.width ≤ K.width then
      cover check K.bisect.1 U n && cover check K.bisect.2 U n else
      cover check K U.bisect.1 n && cover check K U.bisect.2 n

theorem cover_sound (check : IntervalRat → IntervalRat → Bool) (P : ℝ → ℝ → Prop)
    (hc : ∀ K U, check K U = true → ∀ k ∈ K, ∀ u ∈ U, P k u) (n : Nat)
    {K U : IntervalRat} (h : cover check K U n = true) {k u : ℝ} (hk : k ∈ K) (hu : u ∈ U) : P k u := by
  induction n generalizing K U with
  | zero => exact hc K U h k hk u hu
  | succ n ih =>
    simp only [cover] at h
    split at h
    next hp => exact hc K U hp k hk u hu
    next =>
      split at h
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases IntervalRat.mem_bisect_or hk with hl | hr
        · exact ih h₁ hl hu
        · exact ih h₂ hr hu
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases IntervalRat.mem_bisect_or hu with hl | hr
        · exact ih h₁ hk hl
        · exact ih h₂ hk hr

#print axioms directCheck_sound
#print axioms cover_sound

end OneSamplePricing.MarketCheck
