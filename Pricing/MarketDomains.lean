import Pricing.MarketFixedEval

namespace OneSamplePricing.MarketCheck.Fixed

open LeanCert.Core

def centralRate : IntervalRat := ⟨7/10,9/10,by norm_num⟩
def centralTail : IntervalRat := ⟨1/2,3/5,by norm_num⟩
def leftRate : IntervalRat := ⟨1/8,7/10,by norm_num⟩
def rightRate : IntervalRat := ⟨9/10,1,by norm_num⟩
def wholeRate : IntervalRat := ⟨1/8,1,by norm_num⟩
def safeTail : IntervalRat := ⟨1/24,601/1000,by norm_num⟩
def belowCentral : IntervalRat := ⟨1/24,1/2,by norm_num⟩
def aboveCentral : IntervalRat := ⟨3/5,601/1000,by norm_num⟩
def penalizedTail : IntervalRat := ⟨601/1000,1,by norm_num⟩

/-- Independent subproofs can be compiled in smaller groups. Both children
are required at every split. The intervals overlap at their midpoint. -/
inductive Checked (check : IntervalRat → IntervalRat → Bool) : IntervalRat → IntervalRat → Prop
  | cells {K U} (n : Nat) (proof : cover check K U n = true) : Checked check K U
  | splitK {K U : IntervalRat} (a : Checked check K.bisect.1 U)
      (b : Checked check K.bisect.2 U) : Checked check K U
  | splitU {K U : IntervalRat} (a : Checked check K U.bisect.1)
      (b : Checked check K U.bisect.2) : Checked check K U

theorem Checked.sound {check : IntervalRat → IntervalRat → Bool} {K U : IntervalRat}
    (h : Checked check K U) (P : ℝ → ℝ → Prop)
    (hc : ∀ I J, check I J = true → ∀ k ∈ I, ∀ u ∈ J, P k u)
    {k u : ℝ} (hk : k ∈ K) (hu : u ∈ U) : P k u := by
  induction h with
  | cells n pr => exact cover_sound check P hc n pr hk hu
  | splitK _ _ hl hr =>
    rcases IntervalRat.mem_bisect_or hk with h₁ | h₂
    · exact hl h₁ hu
    · exact hr h₂ hu
  | splitU _ _ hl hr =>
    rcases IntervalRat.mem_bisect_or hu with h₁ | h₂
    · exact hl hk h₁
    · exact hr hk h₂

#print axioms Checked.sound

end OneSamplePricing.MarketCheck.Fixed
