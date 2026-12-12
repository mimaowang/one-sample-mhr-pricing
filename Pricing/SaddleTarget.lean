import Pricing.PricingStructure
import Mathlib.MeasureTheory.Integral.Prod

namespace OneSamplePricing

open MeasureTheory ProbabilityTheory Set
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal Interval
noncomputable section

/-- Independent elementary expression for the two-rate revenue. The body
integral has a removable singularity at k=0; the u=0 tail is capped at one. -/
def twoRateRatio (a k u : ℝ) : ℝ :=
  let d := 1+a
  let v := 1+a*k*u
  let body := a*Real.exp k*k*(∫ x in (0:ℝ)..1, x*Real.exp (-(d*k*x)))
  body + a*Real.exp (-a*k)*(1/v+u/v^2) +
    (if u=0 then 0 else a*Real.exp (-k-(1/a-1)/u)*
      (1/(a*d)+u/d^2-1/(a*v)-u/v^2))

/-- The equations locating the solution independently of the economic game. -/
def IsPricingRoot (x : ℝ × ℝ × ℝ) : Prop :=
  let a := x.1
  let k := x.2.1
  let u := x.2.2
  |a - 0.76315941445533285452| ≤ 1/10^16 ∧
  |k - 0.79581955948621351923| ≤ 1/10^16 ∧
  |u - 0.56438234537348982499| ≤ 1/10^16 ∧
  HasDerivAt (fun t => twoRateRatio t k u) 0 a ∧
  HasDerivAt (fun t => twoRateRatio a t u) 0 k ∧
  HasDerivAt (fun t => twoRateRatio a k t) 0 u

/-- The unique root in the specified box determines the tight factor for both
scale-invariant and unrestricted pricing. -/
def ExactPricingStatement : Prop :=
  (∃! x, IsPricingRoot x) ∧ ∀ x, IsPricingRoot x →
    let β := 1 / twoRateRatio x.1 x.2.1 x.2.2
    IsAnswer β ∧ GeneralPostedAnswer β

def fixedRevenue (F : ValueDistribution) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal ((s*u)*F.saleProbability (s*u)) ∂F.measure

private theorem measurable_payoff (F : ValueDistribution) :
    Measurable fun x : ℝ × ℝ => ENNReal.ofReal ((x.1*x.2)*F.saleProbability (x.1*x.2)) := by
  let _ := F.probability
  have ha : Antitone F.saleProbability := by
    intro s t h
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr h))
  exact ((measurable_fst.mul measurable_snd).mul
    (ha.measurable.comp (measurable_fst.mul measurable_snd))).ennreal_ofReal

/-- The same worst market bounds every random multiplier once it bounds
every deterministic multiplier. Applies directly to the public revenue. -/
theorem randomized_le_of_fixed (F : ValueDistribution) (r : ℝ≥0∞)
    (hr : ∀ u, 0 ≤ u → fixedRevenue F u ≤ r) (P : ExtendedSamplePricing) :
    P.revenue F ≤ r := by
  let _ := F.probability
  let _ := P.price_isProbability
  have hpos : ∀ᵐ u ∂P.price 1, 0 ≤ u := by
    simpa only [ae_iff, not_le, Iio] using P.price_nonnegative 1
  rw [revenue_eq_multiplier, lintegral_lintegral_swap (measurable_payoff F).aemeasurable]
  calc
    _ ≤ ∫⁻ _, r ∂P.price 1 := lintegral_mono_ae (hpos.mono fun u hu => hr u hu)
    _ = r := by simp

/-- A concrete fixed-discount lower bound and a matching concrete market
upper bound suffice for the benchmark's tight-factor predicate. -/
theorem tightFactor_of_saddle (β a : ℝ) (hβ : 1 ≤ β) (ha : 0 ≤ a)
    (lower : ∀ F ∈ mhrFamily, ENNReal.ofReal F.monopolyRevenue ≤
      ENNReal.ofReal β * fixedRevenue F a)
    (F₀ : ValueDistribution) (hF₀ : F₀ ∈ mhrFamily)
    (hO : 0 < F₀.monopolyRevenue)
    (upper : ∀ u, 0 ≤ u → fixedRevenue F₀ u ≤
      ENNReal.ofReal (F₀.monopolyRevenue / β)) : IsAnswer β := by
  refine ⟨hβ, ?_, ?_⟩
  · intro γ hγ
    rw [truthfulGuarantee_iff_multiplier]
    refine ⟨hβ.trans hγ.le, Measure.dirac a, inferInstance, ?_, ?_⟩
    · simp [Measure.dirac_apply' _ measurableSet_Iio,
        not_lt.mpr ha]
    · intro F hF
      have hle := (lower F hF).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hγ.le) (fixedRevenue F a))
      simpa [fixedRevenue] using hle
  · rintro γ hγ hγβ ⟨_, P, hP⟩
    have hβpos : 0 < β := by linarith
    have hγpos : 0 ≤ γ := by linarith
    have hu := (hP F₀ hF₀).trans (mul_le_mul_right
      (randomized_le_of_fixed F₀ _ upper P) (ENNReal.ofReal γ))
    rw [← ENNReal.ofReal_mul hγpos, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hγpos (div_nonneg hO.le hβpos.le))] at hu
    have hh : γ * (F₀.monopolyRevenue / β) < F₀.monopolyRevenue := by
      rw [← mul_div_assoc, div_lt_iff₀ hβpos]
      nlinarith [mul_pos (sub_pos.mpr hγβ) hO]
    exact hh.not_ge hu

#print axioms randomized_le_of_fixed
#print axioms tightFactor_of_saddle

end
end OneSamplePricing
