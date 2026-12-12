import Pricing.ExactMarketRevenue
import Pricing.CutLimit

namespace OneSamplePricing.TwoRate

open MeasureTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open scoped ENNReal
noncomputable section

/-- Capping the market at 1 puts mass exp (−k) at the endpoint. The revenue
calculation includes sales at that price, even when k = 0 and the entire
distribution is concentrated at 1. -/
theorem capped_revenue_exact {k b a : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fixedRevenue (Chord.cut (market k b hk hk' hb) 1 zero_le_one) a =
      ENNReal.ofReal (exp (-k)*twoRateRatio a k 0) := by
  let F := market k b hk hk' hb
  let f := fun s : ℝ => ENNReal.ofReal ((min s 1*a)*F.saleProbability (min s 1*a))
  have hn : (∫⁻ s in Iio (0:ℝ), f s ∂F.measure)=0 := by
    apply setLIntegral_eq_zero measurableSet_Iio
    intro s hs
    apply ENNReal.ofReal_of_nonpos
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ((min_le_left s 1).trans (show s<0 from hs).le) ha)
      ENNReal.toReal_nonneg
  have hm : Measurable (fun s : ℝ => f s) := by
    have hg : Measurable (fun s : ℝ => min s 1*a) := (measurable_id.min measurable_const).mul_const a
    exact (hg.mul ((Shape.sale_antitone F).measurable.comp hg)).ennreal_ofReal
  have hbody : (∫⁻ s in Ico (0:ℝ) 1, f s ∂F.measure) =
      ENNReal.ofReal (a*k*momentMass ((1+a)*k) 0 1) := by
    change (∫⁻ s in Ico (0:ℝ) 1, f s ∂(market k b hk hk' hb).measure) = _
    rw [market_density hk hk' hb,setLIntegral_withDensity_eq_setLIntegral_mul volume
      (density_measurable _ _).ennreal_ofReal hm measurableSet_Ico]
    simp only [Pi.mul_apply]
    refine (setLIntegral_congr_fun measurableSet_Ico (g := fun s : ℝ =>
      ENNReal.ofReal (a*k*(s*exp (-((1+a)*k*s))))) ?_).trans
      (finite_positive_moment (mul_nonneg ha hk) le_rfl zero_le_one)
    intro s hs
    have hsa : s*a ≤ 1 := (mul_le_of_le_one_right hs.1 ha').trans hs.2.le
    dsimp only [f,F]
    rw [min_eq_left hs.2.le,market_sale,← ENNReal.ofReal_mul (density_nonneg hk (hk.trans (hk'.trans hb)) s),
      density,rate,ite_eq_right (not_lt.mpr hs.1),ite_eq_left hs.2,
      H_body hk (hk'.trans hb) hs.1 hs.2.le,H_body hk (hk'.trans hb) (mul_nonneg hs.1 ha) hsa,
      show -((1+a)*k*s) = -(k*s) + -(k*(s*a)) by ring,exp_add]
    congr 1
    ring
  have htail : (∫⁻ s in Ici (1:ℝ), f s ∂F.measure) = ENNReal.ofReal (a*exp (-a*k)*exp (-k)) := by
    have h (s : ℝ) (hs : s ∈ Ici (1:ℝ)) : f s = ENNReal.ofReal (a*exp (-a*k)) := by
      dsimp only [f,F]
      rw [min_eq_right hs,one_mul,market_sale,H_body hk (hk'.trans hb) ha ha',neg_mul,mul_comm k a]
    rw [setLIntegral_congr_fun measurableSet_Ici h,setLIntegral_const]
    change ENNReal.ofReal (a*exp (-a*k))*(cdf k b hk _).measure (Ici 1) = _
    rw [tail_measure hk (hk'.trans hb) (zero_lt_one.trans_le hb),H_body hk (hk'.trans hb) zero_le_one le_rfl,
      mul_one,← ENNReal.ofReal_mul (mul_nonneg ha (exp_pos _).le)]
  rw [Chord.cut_revenue _ _ _ ha ha']
  change (∫⁻ s, f s ∂F.measure) = _
  have disj : Disjoint (Ico (0:ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂
  rw [← lintegral_add_compl f (measurableSet_Iio (a := (0:ℝ))),hn,zero_add,compl_Iio,
    ← Ico_union_Ici_eq_Ici (a := (0:ℝ)) zero_le_one,lintegral_union measurableSet_Ici disj,hbody,htail]
  have hm₀ : 0 ≤ momentMass ((1+a)*k) 0 1 := intervalIntegral.integral_nonneg zero_le_one
    (fun s hs => mul_nonneg hs.1 (exp_pos _).le)
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg ha hk) hm₀) (by positivity)]
  congr 1
  simp only [twoRateRatio,mul_zero,add_zero,one_div_one,one_pow,zero_div,ite_true]
  rw [exp_neg k]
  unfold momentMass
  field_simp [(exp_pos k).ne']
  ring

#print axioms capped_revenue_exact

end
end OneSamplePricing.TwoRate
