import Pricing.MarketFormula

namespace OneSamplePricing.MarketCheck

open LeanCert.Core

def lowRate : IntervalRat := ⟨0,1/8,by norm_num⟩
def lowerTailBlock : IntervalRat := ⟨1/24,601/1000,by norm_num⟩
def upperTailBlock : IntervalRat := ⟨601/1000,1,by norm_num⟩

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem low_rate_without_loss : cover (directCheck false) lowRate lowerTailBlock 20 = true := by
  decide +kernel

private theorem joinRate {n} {K U : IntervalRat} (hw : U.width ≤ K.width)
    (a : cover (directCheck true) K.bisect.1 U n = true)
    (b : cover (directCheck true) K.bisect.2 U n = true) :
    cover (directCheck true) K U (n+1) = true := by simp [cover,hw,a,b]

private theorem joinTail {n} {K U : IntervalRat} (hw : ¬U.width ≤ K.width)
    (a : cover (directCheck true) K U.bisect.1 n = true)
    (b : cover (directCheck true) K U.bisect.2 n = true) :
    cover (directCheck true) K U (n+1) = true := by simp [cover,hw,a,b]

private theorem upper₀₀ : cover (directCheck true) lowRate.bisect.1 upperTailBlock.bisect.1.bisect.1 17 = true := by decide +kernel
private theorem upper₀₁ : cover (directCheck true) lowRate.bisect.2 upperTailBlock.bisect.1.bisect.1 17 = true := by decide +kernel
private theorem upper₁₀ : cover (directCheck true) lowRate.bisect.1 upperTailBlock.bisect.1.bisect.2 17 = true := by decide +kernel
private theorem upper₁₁ : cover (directCheck true) lowRate.bisect.2 upperTailBlock.bisect.1.bisect.2 17 = true := by decide +kernel
private theorem upper₂₀ : cover (directCheck true) lowRate.bisect.1 upperTailBlock.bisect.2.bisect.1 17 = true := by decide +kernel
private theorem upper₂₁ : cover (directCheck true) lowRate.bisect.2 upperTailBlock.bisect.2.bisect.1 17 = true := by decide +kernel
private theorem upper₃₀ : cover (directCheck true) lowRate.bisect.1 upperTailBlock.bisect.2.bisect.2 17 = true := by decide +kernel
private theorem upper₃₁ : cover (directCheck true) lowRate.bisect.2 upperTailBlock.bisect.2.bisect.2 17 = true := by decide +kernel

theorem low_rate_with_loss : cover (directCheck true) lowRate upperTailBlock 20 = true := by
  apply joinTail (by decide +kernel)
  · apply joinTail (by decide +kernel)
    · exact joinRate (by decide +kernel) upper₀₀ upper₀₁
    · exact joinRate (by decide +kernel) upper₁₀ upper₁₁
  · apply joinTail (by decide +kernel)
    · exact joinRate (by decide +kernel) upper₂₀ upper₂₁
    · exact joinRate (by decide +kernel) upper₃₀ upper₃₁

#print axioms low_rate_without_loss
#print axioms low_rate_with_loss

end OneSamplePricing.MarketCheck
