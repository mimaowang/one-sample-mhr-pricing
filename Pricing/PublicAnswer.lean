import Pricing.PricingTheorem
import EconCSLib.OpenProblem.New.RevelationGapMHRPricing.Supporting

namespace OneSamplePricing

open MeasureTheory ProbabilityTheory
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

/-- The price is nonnegative almost surely, even if the observed sample has
zero probability under a particular prior. -/
private theorem payoff_nonnegative (P : GeneralSamplePricing) (F : ValueDistribution) (s : ℝ) :
    ∀ᵐ p ∂P.price s, 0 ≤ p * F.saleProbability p := by
  have hp : ∀ᵐ p ∂P.price s, 0 ≤ p := by
    simpa only [ae_iff, not_le, Set.Iio] using P.price_nonnegative s
  exact hp.mono fun p h => mul_nonneg h ENNReal.toReal_nonneg

/-- The extra Bochner integrability fields in the supporting formulation
follow from the finite monopoly benchmark and the price support constraint. -/
def integrablePricing (P : ExtendedSamplePricing) : TruthfulSamplePricing where
  price := P.price
  price_isProbability := P.price_isProbability
  price_nonnegative := P.price_nonnegative
  scale_invariant := P.scale_invariant
  revenue_integrable := by
    intro F
    let _ := F.1.probability
    let _ := P.price_isProbability
    have hm : Measurable (fun p : ℝ => p * F.1.saleProbability p) :=
      measurable_id.mul (Shape.sale_antitone F.1).measurable
    have hb (s : ℝ) : ∀ᵐ p ∂P.price s, ‖p * F.1.saleProbability p‖ ≤ F.1.monopolyRevenue := by
      filter_upwards [payoff_nonnegative P.toGeneralSamplePricing F.1 s] with p hp
      simpa only [Censor.positivePrice, max_eq_right hp, Real.norm_eq_abs] using
        Censor.positivePrice_bounded F.1 p
    constructor
    · exact .of_forall fun s => (integrable_const _).mono' hm.aestronglyMeasurable (hb s)
    · apply (integrable_const F.1.monopolyRevenue).mono'
        (hm.stronglyMeasurable.integral_kernel (κ := P.price)).aestronglyMeasurable
      exact .of_forall fun s => by
        simpa using norm_integral_le_of_norm_le_const (hb s)

def extendedPricing (P : TruthfulSamplePricing) : ExtendedSamplePricing where
  price := P.price
  price_isProbability := P.price_isProbability
  price_nonnegative := P.price_nonnegative
  scale_invariant := P.scale_invariant

theorem truthful_revenue_nonnegative (P : TruthfulSamplePricing) (F : MHRDistribution) :
    0 ≤ P.revenue F := by
  apply integral_nonneg
  exact fun s => integral_nonneg_of_ae
    (payoff_nonnegative (extendedPricing P).toGeneralSamplePricing F.1 s)

theorem truthful_revenue_bridge (P : TruthfulSamplePricing) (F : MHRDistribution) :
    (extendedPricing P).revenue F.1 = ENNReal.ofReal (P.revenue F) := by
  have hp := payoff_nonnegative (extendedPricing P).toGeneralSamplePricing F.1
  obtain ⟨hi,ho⟩ := P.revenue_integrable F
  rw [TruthfulSamplePricing.revenue, ofReal_integral_eq_lintegral_ofReal ho
    (.of_forall fun s => integral_nonneg_of_ae (hp s))]
  apply lintegral_congr_ae
  filter_upwards [hi] with s hs
  exact (ofReal_integral_eq_lintegral_ofReal hs (hp s)).symm

private theorem factor_bridge (P : TruthfulSamplePricing) (F : MHRDistribution)
    {β : ℝ} (hβ : 1 ≤ β) :
    ENNReal.ofReal F.1.monopolyRevenue ≤ ENNReal.ofReal β * (extendedPricing P).revenue F.1 ↔
      F.1.monopolyRevenue ≤ β * P.revenue F := by
  have hn := zero_le_one.trans hβ
  rw [truthful_revenue_bridge, ← ENNReal.ofReal_mul hn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn (truthful_revenue_nonnegative P F))]

/-- Equivalence for every factor, including the optimum itself. -/
theorem truthful_guarantee_bridge (β : ℝ) :
    TruthfulMHRGuarantee β ↔ FamilyTruthfulGuarantee mhrFamily β := by
  constructor
  · rintro ⟨hβ,P,hP⟩
    exact ⟨hβ, extendedPricing P, fun F hF => (factor_bridge P ⟨F,hF⟩ hβ).mpr (hP ⟨F,hF⟩)⟩
  · rintro ⟨hβ,P,hP⟩
    exact ⟨hβ, integrablePricing P, fun F =>
      (factor_bridge (integrablePricing P) F hβ).mp (hP F.1 F.2)⟩

theorem truthful_factor_answer : TruthfulMHRFactorQuestion optimalFactor := by
  have he : TruthfulMHRGuarantee = FamilyTruthfulGuarantee mhrFamily :=
    funext fun β => propext (truthful_guarantee_bridge β)
  rw [TruthfulMHRFactorQuestion, he]
  exact truthful_mhr_pricing

theorem unrestricted_factor_answer :
    IsTightFactor (FamilyUnrestrictedTruthfulGuarantee mhrFamily) optimalFactor :=
  general_mhr_pricing

#check truthful_factor_answer
#check unrestricted_factor_answer
#print axioms truthful_guarantee_bridge
#print axioms truthful_factor_answer
#print axioms unrestricted_factor_answer

end
end OneSamplePricing
