# Verifying the one-sample pricing theorem

The proof is in Lean. The four Python programs provide separate numerical checks and can be run independently of the build.

## Build from source

Install [elan](https://github.com/leanprover/elan) and Git. In a shell with `lake` on the path, run

```sh
git clone https://github.com/mimaowang/one-sample-mhr-pricing.git
cd one-sample-mhr-pricing
lake exe cache get
lake build
```

[lean-toolchain](lean-toolchain) selects Lean 4.36.0. Keep [lake-manifest.json](lake-manifest.json) at the revision being checked. The cache command downloads compiled mathlib dependencies. The proof itself includes interval calculations that Lean evaluates during compilation, so the first build can take a while. To reduce peak memory, run `export LEAN_NUM_THREADS=2` in a POSIX shell or `$env:LEAN_NUM_THREADS = '2'` in PowerShell before building.

## Check the theorem statements

[PricingTheorem.lean](Pricing/PricingTheorem.lean) proves `exact_pricing` with no hypotheses. Its [statement](Pricing/SaddleTarget.lean) gives a unique root inside an explicit rational box and the tight factor for both pricing classes. Two further results explain why the value is attained.

* `optimalRule_guarantee` gives the expected revenue inequality for every MHR market, including markets with zero monopoly revenue.
* [`matching_market`](Pricing/ExactPrice.lean) constructs a positive-revenue market where the proposed price attains equality and dominates every scale-invariant pricing rule. [UnrestrictedBound.lean](Pricing/UnrestrictedBound.lean) uses scaled copies of that market to bound arbitrary price kernels.

[PublicAnswer.lean](Pricing/PublicAnswer.lean) states the answers using EconCSLib's own definitions. Its `truthful_guarantee_bridge` reconciles the real-valued integral in `Supporting.lean` with the extended nonnegative integral in `Problem.lean`. For each nonnegative price the conditional revenue lies between zero and the finite monopoly revenue. This supplies the required integrability.

The build prints `#print axioms` results for the final theorems. The expected list is `[propext, Classical.choice, Quot.sound]`. The upstream [`mhrRevelationGap` declaration](https://github.com/gametheoryinlean/EconCSLib/blob/50ce658e1eee1931350e7b8595312f76ef2487c9/EconCSLib/OpenProblem/New/RevelationGapMHRPricing/Problem.lean#L352-L365) for the full problem generates a `sorry` warning. A dependency on that placeholder would show up as `sorryAx` in the axiom list.

To check the local proof sources for placeholders with EconCSLib's own script, run

```sh
python -X utf8 .lake/packages/EconCSLib/scripts/check_lean_placeholders.py TruthfulMHRTarget.lean ScaleInvariant.lean Pricing
```

## Replay the proof terms

After the build, export the three final declarations and their dependencies. Use a POSIX shell or PowerShell 7.4 or newer so that redirection preserves the output bytes.

```sh
lake env leanexport Pricing.PublicAnswer -- OneSamplePricing.exact_pricing OneSamplePricing.truthful_factor_answer OneSamplePricing.unrestricted_factor_answer > .lake/PricingTheorem.export
lake env leanchecker --from-export .lake/PricingTheorem.export
```

The second command replays the exported declarations in an empty environment with Lean's default kernel. Allow several hundred megabytes of disk space for the export. The replay uses the same kernel as the build.

## Reproduce the numerical checks

These commands work with the Python standard library alone.

```sh
python Pricing/verify_integer.py
python Pricing/verify_cleared_market.py
```

The first program uses integer interval arithmetic for the reduced inequalities. The second imports the first program's arithmetic and checks the curvature near the minimum in alternative coordinates.

For a second interval calculation with Arb and a direct numerical integration of selected markets, install the optional dependencies in a Python environment and run

```sh
python -m pip install python-flint==0.9.0 mpmath==1.3.0
python Pricing/verify_saddle.py
python Pricing/audit_model.py
```

The quadrature checks include six examples with caps. They help track the treatment of ties at the cap. The universal statements about all distributions and all pricing rules are proved in Lean.
