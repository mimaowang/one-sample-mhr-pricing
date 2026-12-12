import Pricing.MarketDomains

namespace OneSamplePricing.MarketCheck.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Strict positivity of the first diagonal and a nonnegative quadratic form
on the full central rectangle, including both mixed second derivatives. -/
theorem central_table : Checked hessianCheck centralRate centralTail := by
  apply Checked.splitK
  · apply Checked.splitU
    · exact .cells 16 (by decide +kernel)
    · exact .cells 16 (by decide +kernel)
  · apply Checked.splitU
    · exact .cells 16 (by decide +kernel)
    · exact .cells 16 (by decide +kernel)

#print axioms central_table

end OneSamplePricing.MarketCheck.Fixed
