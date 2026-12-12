import Pricing.DiscountOptimal
import Pricing.ExactMarketRevenue
import Pricing.ReciprocalPrice
import Pricing.SmallDiscount

namespace OneSamplePricing.HardMarket

open LeanCert.Core LeanCert.Engine MeasureTheory Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open OneSamplePricing.StationaryCertificate OneSamplePricing.RootMeaning
open OneSamplePricing.DiscountCertificate TwoRate
open scoped ENNReal
noncomputable section

private def excessGap : Expr := .add (.mul (.var 2) (.add (.const 3) (.neg (.exp (.var 1))))) (.const (-1))

private theorem small_gap {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hb : 0 < x 2) :
    exp (x 1)+1/(x 2) < 3 := by
  let cfg : EvalConfig := {taylorDepth := 20}
  have hs : ADSupported excessGap := (Expr.checkADSupported_eq_true_iff _).mp (by decide +kernel)
  have hh := evalIntervalCore_correct excessGap hs.toCore (finEnv x) (finBoxEnv box)
    (finEnv_mem_finBoxEnv hx) cfg (ADSupported.domainValid hs _ cfg)
  have pos : 0 < (LeanCert.Internal.Rational.evalTotalCore excessGap (finBoxEnv box) cfg).lo := by decide +kernel
  have hpos := lt_of_lt_of_le (by exact_mod_cast pos : (0:ℝ)<_) hh.1
  change 0 < x 2 * (((3:ℚ):ℝ) + -exp (x 1)) + ((-1:ℚ):ℝ) at hpos
  norm_num at hpos
  have hdiv : 1/(x 2) < 3-exp (x 1) := (div_lt_iff₀ hb).mpr (by nlinarith)
  linarith

theorem one_sided_saddle {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x) :
    ∃ F : ValueDistribution, F ∈ mhrFamily ∧ 0 < F.monopolyRevenue ∧
      (∀ᵐ s ∂F.measure, 0 < s) ∧
      fixedRevenue F (x 0) = ENNReal.ofReal (F.monopolyRevenue * evalFin ratioExpression x) ∧
      ∀ a, 0 ≤ a → fixedRevenue F a ≤ ENNReal.ofReal (F.monopolyRevenue * evalFin ratioExpression x) := by
  have hak : ((71/100:ℚ):ℝ) ≤ x 0 := le_trans (by norm_num [box,StationaryCertificate.center]) (hx 0).1
  have hak' : x 0 ≤ ((82/100:ℚ):ℝ) := (hx 0).2.trans (by norm_num [box,StationaryCertificate.center])
  have hap : 0 < x 0 := lt_of_lt_of_le (by norm_num) hak
  have ha' : x 0 ≤ 1 := hak'.trans (by norm_num)
  have hkp : 0 < x 1 := lt_of_lt_of_le (by norm_num [box,StationaryCertificate.center]) (hx 1).1
  have hk' : x 1 ≤ 1 := (hx 1).2.trans (by norm_num [box,StationaryCertificate.center])
  have hb : 1 ≤ x 2 := le_trans (by norm_num [box,StationaryCertificate.center]) (hx 2).1
  have hbp : 0 < x 2 := zero_lt_one.trans_le hb
  let F := market (x 1) (x 2) hkp.le hk' hb
  have ho : F.monopolyRevenue = exp (-(x 1)) := market_monopoly _ _ _ _ _
  have hxvec : ![x 0,x 1,x 2,1/x 0] = x := by
    ext i
    fin_cases i <;> first | rfl |
      exact (div_eq_iff hap.ne').mpr (by rw [mul_comm]; exact (clearing x hs).symm)
  have hz : curve (system 0) (x 1) (x 2) (x 0) = 0 := by rw [curve,hxvec]; exact hs 0
  have hratio {a : ℝ} (ha : 0 < a) :
      twoRateRatio a (x 1) (1/(x 2)) = curve ratioExpression (x 1) (x 2) a := by
    rw [Formula.ratio_eq ha hkp hbp]
    change _ = evalFin numeratorDenominator.1.v ![a,x 1,x 2,1/a] /
      evalFin numeratorDenominator.2.v ![a,x 1,x 2,1/a]
    rw [value_num,value_den]
    rfl
  have hw (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ 1) :
      fixedRevenue F a ≤ ENNReal.ofReal (F.monopolyRevenue*evalFin ratioExpression x) := by
    rw [ho]
    by_cases hal : ((1/5:ℚ):ℝ) ≤ a
    · have hp : 0 < a := lt_of_lt_of_le (by norm_num) hal
      have hu := optimal_on_interval (hx 1) (hx 2) ⟨hak,hak'⟩ hz hal hle
      have hv : curve ratioExpression (x 1) (x 2) (x 0) = evalFin ratioExpression x := by rw [curve,hxvec]
      rw [hv] at hu
      exact (fixed_revenue_exact hkp.le hk' hb hp hle).le.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hratio hp).le.trans hu) (exp_pos _).le))
    · have hgap := small_gap hx hbp
      have h₁ : a*(exp (x 1)+1/(x 2)) ≤ 3/5 := by
        have hl : a ≤ 1/5 := by simpa using (le_of_not_ge hal)
        nlinarith [mul_le_mul_of_nonneg_left hgap.le ha]
      have h₂ : 3/5 < evalFin ratioExpression x := lt_trans (by norm_num) (boxed_ratio hx).1
      have he : exp (-(x 1))*exp (x 1) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
      apply (small_discount hkp.le hk' hb ha).trans (ENNReal.ofReal_le_ofReal ?_)
      have hh := mul_le_mul_of_nonneg_left (h₁.trans h₂.le) (exp_pos (-(x 1))).le
      calc
        _ = exp (-(x 1))*(a*(exp (x 1)+1/(x 2))) := by
          rw [mul_add, mul_add]
          linear_combination -a * he
        _ ≤ _ := hh
  have hpositive : ∀ᵐ s ∂F.measure, 0 < s := by
    rw [ae_iff]
    change F.measure {s : ℝ | ¬ 0 < s}=0
    rw [show {s : ℝ | ¬0<s}=Set.Iic 0 by ext; simp]
    change (TwoRate.cdf (x 1) (x 2) _ _).measure (Set.Iic 0)=0
    rw [StieltjesFunction.measure_Iic _ (cdf_bot hkp.le (hk'.trans hb))]
    simp [TwoRate.cdf,H_left hkp.le (hk'.trans hb) (le_refl 0)]
  refine ⟨F,market_mhr _ _ _ _ _,ho ▸ exp_pos _,hpositive,?_,?_⟩
  · rw [ho,fixed_revenue_exact hkp.le hk' hb hap ha',certificate_ratio hx hs]
  · intro a ha
    rcases le_or_gt a 1 with hl | hl
    · exact hw _ ha hl
    · exact (reciprocal_dominates hkp.le hk' hb hl.le).trans
        (hw _ (one_div_nonneg.mpr ha) ((div_le_one (zero_lt_one.trans hl)).mpr hl.le))

/-- Unconditional benchmark upper bound for every randomized multiplier,
attained on this public MHR market by the certified deterministic price. -/
theorem actual_randomized_upper : ∃ x : Fin 4 → ℝ, FinBoxMem x box ∧ SystemZero system x ∧
    ∃ F : ValueDistribution, F ∈ mhrFamily ∧ 0 < F.monopolyRevenue ∧
      fixedRevenue F (x 0) = ENNReal.ofReal (F.monopolyRevenue * evalFin ratioExpression x) ∧
      ∀ P : ExtendedSamplePricing, P.revenue F ≤
        ENNReal.ofReal (F.monopolyRevenue * evalFin ratioExpression x) := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  obtain ⟨F,hF,hp,_,hits,bound⟩ := one_sided_saddle hx hs
  exact ⟨x,hx,hs,F,hF,hp,hits,randomized_le_of_fixed F _ bound⟩

#print axioms actual_randomized_upper

end
end OneSamplePricing.HardMarket
