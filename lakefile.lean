import Lake
open Lake DSL

package mhrpricing

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"
require EconCSLib from git "https://github.com/gametheoryinlean/EconCSLib.git" @ "50ce658e1eee1931350e7b8595312f76ef2487c9"
require LeanCert from git "https://github.com/alerad/leancert.git" @ "fe6aa4903b16e9b27209deac8a64302abd62e030"

@[default_target]
lean_lib OneSamplePricing where
  roots := #[`TruthfulMHRTarget, `ScaleInvariant, `Pricing]
  globs := #[`TruthfulMHRTarget, `ScaleInvariant, `Pricing.+]
  moreLeanArgs := #["-M8000", "-j2", "-DwarningAsError=true"]
