/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under the Apache 2.0 license as described in LICENSE.

Modified by mimaowang. AllPostedGuarantee and allPosted_of_scaleInvariant
specialize the unrestricted guarantee and inclusion lemma in EconCSLib,
OpenProblem/New/RevelationGapMHRPricing/Supporting.lean, to mhrFamily.
The two answer predicates below state the pricing questions separately.
-/
import EconCSLib.OpenProblem.New.RevelationGapMHRPricing.Problem

namespace OneSamplePricing

open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal

/-- The truthful component of the public MHR revelation-gap question.
A proposed numerical or analytic answer must come with a proof of this predicate. -/
abbrev IsAnswer (candidate : ℝ) : Prop :=
  IsTightFactor (FamilyTruthfulGuarantee mhrFamily) candidate

/-- The seller may use any nonnegative Markov price kernel on the sample. -/
def AllPostedGuarantee (β : ℝ) : Prop :=
  1 ≤ β ∧ ∃ P : GeneralSamplePricing, ∀ F ∈ mhrFamily,
    ENNReal.ofReal F.monopolyRevenue ≤ ENNReal.ofReal β * P.revenue F

/-- Independent one-sample pricing question for all sample-dependent posted prices. -/
abbrev GeneralPostedAnswer (candidate : ℝ) : Prop :=
  IsTightFactor AllPostedGuarantee candidate

/-- Every scale-invariant rule is available to the unrestricted seller. -/
theorem allPosted_of_scaleInvariant {β : ℝ}
    (h : FamilyTruthfulGuarantee mhrFamily β) : AllPostedGuarantee β := by
  obtain ⟨hβ, P, hP⟩ := h
  exact ⟨hβ, P.toGeneralSamplePricing, hP⟩

#check IsAnswer
#print axioms IsAnswer
#check GeneralPostedAnswer
#print axioms allPosted_of_scaleInvariant

end OneSamplePricing
