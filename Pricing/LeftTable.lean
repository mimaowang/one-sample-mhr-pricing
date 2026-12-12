import Pricing.MarketDomains

namespace OneSamplePricing.MarketCheck.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem left_table : Checked (centerCheck false)
    leftRate safeTail := by
  apply Checked.splitK
  · apply Checked.splitU
    · apply Checked.splitK
      · exact .cells 20 (by decide +kernel)
      · exact .cells 20 (by decide +kernel)
    · exact .cells 20 (by decide +kernel)
  · apply Checked.splitU
    · apply Checked.splitK
      · exact .cells 20 (by decide +kernel)
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · exact .cells 20 (by decide +kernel)
    · apply Checked.splitK
      · exact .cells 20 (by decide +kernel)
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)

#print axioms left_table

end OneSamplePricing.MarketCheck.Fixed
