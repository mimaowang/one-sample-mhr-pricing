import Pricing.MarketDomains

namespace OneSamplePricing.MarketCheck.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem below_table : Checked (centerCheck false)
    centralRate belowCentral := by
  apply Checked.splitU
  · exact .cells 20 (by decide +kernel)
  · apply Checked.splitU
    · exact .cells 20 (by decide +kernel)
    · apply Checked.splitK
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)
      · apply Checked.splitU
        · exact .cells 20 (by decide +kernel)
        · apply Checked.splitK
          · exact .cells 20 (by decide +kernel)
          · exact .cells 20 (by decide +kernel)

#print axioms below_table

end OneSamplePricing.MarketCheck.Fixed
