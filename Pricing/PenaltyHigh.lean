import Pricing.MarketDomains

namespace OneSamplePricing.MarketCheck.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem penalty_high_lower : Checked (centerCheck true)
    wholeRate.bisect.2.bisect.2 penalizedTail.bisect.1 := by
  apply Checked.splitK
  · apply Checked.splitU
    · apply Checked.splitK
      · apply Checked.splitU
        · apply Checked.splitK
          · apply Checked.splitU
            · exact .cells 20 (by decide +kernel)
            · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · exact .cells 20 (by decide +kernel)
    · apply Checked.splitK
      · apply Checked.splitU
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · exact .cells 20 (by decide +kernel)
  · apply Checked.splitU
    · exact .cells 20 (by decide +kernel)
    · exact .cells 20 (by decide +kernel)

#print axioms penalty_high_lower

end OneSamplePricing.MarketCheck.Fixed
