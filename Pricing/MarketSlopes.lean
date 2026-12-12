import Pricing.MarketFormula

namespace OneSamplePricing.MarketCheck

open Real

def plusS : Term → Term → Term
  | .rat p,.rat q => .rat (p+q)
  | .rat p,y => if p=0 then y else .plus (.rat p) y
  | x,.rat q => if q=0 then x else .plus x (.rat q)
  | x,y => .plus x y

def timesS : Term → Term → Term
  | .rat p,.rat q => .rat (p*q)
  | .rat p,y => if p=0 then .rat 0 else if p=1 then y else .times (.rat p) y
  | x,.rat q => if q=0 then .rat 0 else if q=1 then x else .times x (.rat q)
  | x,y => .times x y

def negS : Term → Term
  | .rat q => .rat (-q) | .neg x => x | x => .neg x

@[simp] theorem value_plusS (s : Nat → ℝ) (x y : Term) :
    value s (plusS x y) = value s x+value s y := by
  unfold plusS; split
  · simp [value]
  · split <;> simp_all [value]
  · split <;> simp_all [value]
  · rfl

@[simp] theorem value_timesS (s : Nat → ℝ) (x y : Term) :
    value s (timesS x y) = value s x*value s y := by
  unfold timesS; split
  · simp [value]
  · split
    · simp_all [value]
    · split <;> simp_all [value]
  · split
    · simp_all [value]
    · split <;> simp_all [value]
  · rfl

@[simp] theorem value_negS (s : Nat → ℝ) (x : Term) : value s (negS x) = -value s x := by
  unfold negS; split <;> simp [value]

/-- `true` differentiates in the tail parameter, `false` in the initial rate. -/
def partialTerm (tail : Bool) : Term → Term
  | .rat _ => .rat 0
  | .var i => .rat (if i=0 then 0 else if decide (i=1) == !tail then 1 else 0)
  | .plus x y => plusS (partialTerm tail x) (partialTerm tail y)
  | .neg x => negS (partialTerm tail x)
  | .times x y => plusS (timesS (partialTerm tail x) y) (timesS x (partialTerm tail y))
  | .recip x => timesS (negS (timesS x.recip x.recip)) (partialTerm tail x)
  | .exp x => timesS x.exp (partialTerm tail x)
  | .moment n x => timesS (negS (x.moment (n+1))) (partialTerm tail x)
  | .pos _ => .rat 0

def Regular (s : Nat → ℝ) : Term → Prop
  | .rat _ | .var _ => True
  | .plus x y | .times x y => Regular s x ∧ Regular s y
  | .neg x | .exp x => Regular s x
  | .recip x => Regular s x ∧ value s x ≠ 0
  | .moment _ x => Regular s x ∧ 0 ≤ value s x
  | .pos _ => False

private theorem regular_plusS {s x y} (hx : Regular s x) (hy : Regular s y) :
    Regular s (plusS x y) := by
  unfold plusS; split
  · trivial
  · split <;> simp_all [Regular]
  · split <;> simp_all [Regular]
  · exact ⟨hx,hy⟩

private theorem regular_timesS {s x y} (hx : Regular s x) (hy : Regular s y) :
    Regular s (timesS x y) := by
  unfold timesS; split
  · trivial
  · split_ifs <;> simp_all [Regular]
  · split_ifs <;> simp_all [Regular]
  · exact ⟨hx,hy⟩

private theorem regular_negS {s x} (hx : Regular s x) : Regular s (negS x) := by
  unfold negS; split <;> simp_all [Regular]

theorem regular_partial (s : Nat → ℝ) (e : Term) (tail : Bool) (h : Regular s e) :
    Regular s (partialTerm tail e) := by
  induction e with
  | rat | var => trivial
  | plus x y ix iy => exact regular_plusS (ix h.1) (iy h.2)
  | neg x ix => exact regular_negS (ix h)
  | times x y ix iy => exact regular_plusS (regular_timesS (ix h.1) h.2) (regular_timesS h.1 (iy h.2))
  | recip x ix => exact regular_timesS (regular_negS (regular_timesS h h)) (ix h.1)
  | exp x ix => exact regular_timesS h (ix h)
  | moment n x ix => exact regular_timesS (regular_negS (show Regular s (.moment (n+1) x) from h)) (ix h.1)
  | pos => trivial

set_option linter.unusedSimpArgs false in
/-- The chain rule combines the partial derivatives in k and u along a
differentiable path. Applying it twice gives the second derivatives. -/
theorem market_chain (e : Term) {a t dk du : ℝ} {k u : ℝ → ℝ}
    (hk : HasDerivAt k dk t) (hu : HasDerivAt u du t) (h : Regular (inputs a (k t) (u t)) e) :
    HasDerivAt (fun z => value (inputs a (k z) (u z)) e)
      (value (inputs a (k t) (u t)) (partialTerm false e)*dk +
       value (inputs a (k t) (u t)) (partialTerm true e)*du) t := by
  induction e with
  | rat q => simpa [partialTerm,value] using hasDerivAt_const t (q:ℝ)
  | var i =>
    rcases i with _|i
    · simpa [partialTerm,value,inputs] using hasDerivAt_const t a
    · cases i with
      | zero => simpa [partialTerm,value,inputs] using hk
      | succ i => simpa [partialTerm,value,inputs] using hu
  | plus x y ix iy =>
    convert (ix h.1).add (iy h.2) using 1 <;> first | rfl | (simp [partialTerm,value]; ring)
  | neg x ix =>
    convert (ix h).neg using 1 <;> first | rfl | (simp [partialTerm,value]; ring)
  | times x y ix iy =>
    convert (ix h.1).mul (iy h.2) using 1 <;> first | rfl | (simp [partialTerm,value]; ring)
  | recip x ix =>
    convert (ix h.1).inv h.2 using 1 <;> first | rfl | (simp [partialTerm,value,div_eq_mul_inv,pow_two]; ring)
  | exp x ix =>
    convert (ix h).exp using 1 <;> first | rfl | (simp [partialTerm,value]; ring)
  | moment n x ix =>
    convert (TwoRate.moment_derivative n h.2).comp t (ix h.1) using 1 <;> first | rfl | (simp [partialTerm,value]; ring)
  | pos => exact False.elim h

theorem revenue_regular {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    Regular (inputs a k u) revenue := by
  have hv : 0 < 1+a*k*u := by positivity
  have hd : 0 < 1+a := by linarith
  simp [revenue,HAdd.hAdd,HMul.hMul,HSub.hSub,HDiv.hDiv,Add.add,Mul.mul,Sub.sub,Div.div,
    Neg.neg,Regular,inputs,value,OfNat.ofNat]
  repeat' apply And.intro
  all_goals solve_by_elim only [mul_nonneg hd.le hk,hv.ne',(mul_pos hv hv).ne',ha.ne',hu.ne',
    (mul_pos ha hd).ne',(mul_pos hd hd).ne',(mul_pos ha hv).ne']

#print axioms market_chain
#print axioms regular_partial
#print axioms revenue_regular

end OneSamplePricing.MarketCheck
