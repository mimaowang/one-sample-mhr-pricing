import Pricing.MarketDomains

namespace OneSamplePricing.MarketCheck.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem right_table : Checked (centerCheck false) rightRate safeTail :=
  .cells 20 (by decide +kernel)

theorem above_table : Checked (centerCheck false) centralRate aboveCentral :=
  .cells 20 (by decide +kernel)

#print axioms right_table
#print axioms above_table

end OneSamplePricing.MarketCheck.Fixed
