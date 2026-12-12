import Pricing.PayoffIntegral
import Pricing.PostedCensor

namespace OneSamplePricing.Censor

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate
open scoped ENNReal
noncomputable section

private theorem h_integrable (F : ValueDistribution) (a : ℝ) :
    Integrable (fun s : ℝ => positivePrice F (a*s)) F.measure := by
  let _ := F.probability
  exact (integrable_const F.monopolyRevenue).mono'
    ((positivePrice_measurable F).comp (measurable_const_mul a)).aestronglyMeasurable
    (.of_forall fun x => positivePrice_bounded F _)

theorem tail_expected {k b a z : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (hz : 1 ≤ z) (haz : 1 ≤ a*z) :
    let F := market k b hk hk' hb
    (∫ s in Ioi z, positivePrice F (a*s) ∂F.measure) =
      a*b*exp (2*(b-k))*momentTail (b*(1+a)) z := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have h₀ : 0 ≤ z := zero_le_one.trans hz
  have hq : 0 < b*(1+a) := mul_pos (zero_lt_one.trans_le hb) (by linarith)
  have hT : 0 ≤ momentTail (b*(1+a)) z := by
    rw [← integral_tail hq h₀]
    apply integral_nonneg_of_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      mul_nonneg (h₀.trans (show z<s from hs).le) (exp_pos _).le
  have hi := (h_integrable F a).integrableOn (s := Ioi z)
  have hp (s : ℝ) : 0 ≤ positivePrice F (a*s) := le_max_left _ _
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp) (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp)]
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (positivePrice F (a*s))) :=
    ((positivePrice_measurable F).comp (measurable_const_mul a)).ennreal_ofReal
  change (∫⁻ s in Ioi z, ENNReal.ofReal (positivePrice F (a*s)) ∂(market k b hk hk' hb).measure) = _
  rw [market_density hk hk' hb,setLIntegral_withDensity_eq_setLIntegral_mul volume
    (density_measurable _ _).ennreal_ofReal hm measurableSet_Ioi]
  have he (s : ℝ) (hs : s ∈ Ioi z) :
      ENNReal.ofReal (density k b s)*ENNReal.ofReal (positivePrice F (a*s)) =
      ENNReal.ofReal (a*b*exp (2*(b-k))*(s*exp (-(b*(1+a)*s)))) := by
    have hs₁ := hz.trans (show z<s from hs).le
    have hs₀ := zero_le_one.trans hs₁
    have has := haz.trans (mul_le_mul_of_nonneg_left (show z<s from hs).le ha.le)
    rw [← ENNReal.ofReal_mul (density_nonneg hk (hk.trans (hk'.trans hb)) s),positivePrice,
      max_eq_right (mul_nonneg (mul_nonneg ha.le hs₀) (show 0 ≤ F.saleProbability (a*s) from ENNReal.toReal_nonneg))]
    change ENNReal.ofReal (density k b s*(a*s*(market k b hk hk' hb).saleProbability (a*s))) = _
    rw [market_sale,density,rate,ite_eq_right (not_lt.mpr hs₀),ite_eq_right (not_lt.mpr hs₁),
      H_tail hk (hk'.trans hb) hs₁, H_tail hk (hk'.trans hb) has]
    congr 1
    calc
      _ = a*b*s*exp (-(k+b*(s-1)) + -(k+b*(a*s-1))) := by rw [exp_add]; ring
      _ = a*b*s*exp (2*(b-k) + -(b*(1+a)*s)) := by congr 2; ring
      _ = _ := by rw [exp_add]; ring
  simp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioi he,Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact infinite_positive_moment (by positivity) hq h₀

theorem expected_lost {k b a z : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 1 ≤ z) :
    let F := market k b hk hk' hb
    (∫ s, lost a (positivePrice F) s z ∂F.measure) =
      a*b*exp (2*(b-k))*momentTail (b*(1+a)) (z/a) := by
  let F := market k b hk hk' hb
  have he (s : ℝ) : lost a (positivePrice F) s z =
      (Ioi (z/a)).indicator (fun s => positivePrice F (a*s)) s := by
    simp only [lost,Set.indicator,Set.mem_Ioi,div_lt_iff₀ ha,mul_comm s a]
  change (∫ s, lost a (positivePrice F) s z ∂F.measure) = _
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  apply tail_expected hk hk' hb ha
  · apply (le_div_iff₀ ha).mpr; linarith
  · rwa [show a*(z/a)=z by field_simp]

theorem expected_gain {k b a z : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (hz : 1 ≤ z) (haz : 1 ≤ a*z) :
    let F := market k b hk hk' hb
    (∫ s, gain a (positivePrice F) s z ∂F.measure) =
      (a*z*exp (-(k+b*(a*z-1)))) * exp (-(k+b*(z-1))) -
      a*b*exp (2*(b-k))*momentTail (b*(1+a)) z := by
  let F := market k b hk hk' hb
  let _ := F.probability
  have he (s : ℝ) : gain a (positivePrice F) s z =
      (Ioi z).indicator (fun s => positivePrice F (a*z)-positivePrice F (a*s)) s := by
    by_cases h : s ≤ z
    · simp [gain,min_eq_left h,Set.indicator,not_lt.mpr h]
    · simp [gain,min_eq_right (le_of_not_ge h),Set.indicator,lt_of_not_ge h]
  have hno : F.measure {z} = 0 := by
    change (market k b hk hk' hb).measure {z} = _
    rw [market_density hk hk' hb]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton z)
  have hz₀ := zero_le_one.trans haz
  have htail : F.measure.real (Ioi z) = exp (-(k+b*(z-1))) := by
    rw [measureReal_def,measure_congr (Ioi_ae_eq_Ici' hno)]
    change F.saleProbability z = _
    rw [show F=market k b hk hk' hb by rfl,market_sale,H_tail hk (hk'.trans hb) hz]
  have hprice : positivePrice F (a*z) = a*z*exp (-(k+b*(a*z-1))) := by
    rw [positivePrice,max_eq_right (mul_nonneg hz₀ (show 0 ≤ F.saleProbability (a*z) from ENNReal.toReal_nonneg)),
      show F=market k b hk hk' hb by rfl,market_sale,H_tail hk (hk'.trans hb) haz]
  change (∫ s, gain a (positivePrice F) s z ∂F.measure) = _
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_sub (integrable_const _)
    (h_integrable F a).integrableOn, setIntegral_const, htail,smul_eq_mul,hprice,
    tail_expected hk hk' hb ha hz haz,mul_comm (exp (-(k+b*(z-1))))]

#print axioms expected_lost
#print axioms expected_gain

end
end OneSamplePricing.Censor
