import Pricing.HardMarketBound
import Pricing.KernelReduction

namespace OneSamplePricing.HardMarket

open LeanCert.Core LeanCert.Engine MeasureTheory Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open OneSamplePricing.StationaryCertificate Normalization
open scoped ENNReal
noncomputable section

/-- If a measurable posted-price rule guarantees factor β on every MHR
market, then β is at least the reciprocal of the share at the isolated root. -/
theorem all_kernel_factor_lower {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    {β : ℝ} (h : AllPostedGuarantee β) : 1/evalFin ratioExpression x ≤ β := by
  obtain ⟨hβ,P,hP⟩ := h
  obtain ⟨F,hF,hO,hpos,_,hupper⟩ := one_sided_saddle hx hs
  let v := evalFin ratioExpression x
  have hv : 0 < v := lt_trans (by norm_num) (boxed_ratio hx).1
  have hb : 0 < β := zero_lt_one.trans_le hβ
  have hsc (t : ℝ) : ENNReal.ofReal (exp t*(F.monopolyRevenue/β)) ≤
      P.revenue (scale F (exp t) (exp_pos t)) := by
    have h := hP (scale F (exp t) (exp_pos t)) (scale_mhr F hF (exp_pos t))
    rw [scale_monopoly] at h
    calc
      _ = ENNReal.ofReal (1/β)*ENNReal.ofReal (exp t*F.monopolyRevenue) := by
        rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hb.le)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (1/β)*(ENNReal.ofReal β*P.revenue (scale F (exp t) (exp_pos t))) :=
        mul_le_mul_right h _
      _ = _ := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (one_div_nonneg.mpr hb.le),div_mul_cancel₀ _ hb.ne',
          ENNReal.ofReal_one,one_mul]
  have hu := unrestricted_upper P F hpos (F.monopolyRevenue/β) (F.monopolyRevenue*v)
    (mul_nonneg hO.le hv.le) hsc hupper
  apply (div_le_iff₀ hv).mpr
  have hu' := (div_le_iff₀ hb).mp hu
  by_contra! hcontra
  nlinarith [mul_pos hO (sub_pos.mpr hcontra)]

theorem verified_upper_for_all_posted : ∃ x : Fin 4 → ℝ, FinBoxMem x box ∧ SystemZero system x ∧
    ∀ β, AllPostedGuarantee β → 1/evalFin ratioExpression x ≤ β := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  exact ⟨x,hx,hs,fun _ h => all_kernel_factor_lower hx hs h⟩

/-- The upper bound on revenue share applies to both classes of posted prices.
A single multiplier that guarantees this share therefore settles both questions. -/
theorem answers_of_market_lower {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    (hlower : ∀ F ∈ mhrFamily, ENNReal.ofReal (F.monopolyRevenue*evalFin ratioExpression x) ≤
      fixedRevenue F (x 0)) :
    IsAnswer (1/evalFin ratioExpression x) ∧ GeneralPostedAnswer (1/evalFin ratioExpression x) := by
  let v := evalFin ratioExpression x
  have hv : 0 < v := lt_trans (by norm_num) (boxed_ratio hx).1
  have hv' : v ≤ 1 := (boxed_ratio hx).2.le.trans (by norm_num)
  have hβ : 1 ≤ 1/v := (le_div_iff₀ hv).mpr (by simpa using hv')
  have ha : 0 ≤ x 0 := le_trans (by norm_num [box,StationaryCertificate.center]) (hx 0).1
  obtain ⟨F₀,hF₀,hO,_,_,hupper⟩ := one_sided_saddle hx hs
  have h₁ : IsAnswer (1/v) := by
    apply tightFactor_of_saddle (1/v) (x 0) hβ ha _ F₀ hF₀ hO
    · intro a ha'
      simpa only [one_div,div_inv_eq_mul] using hupper a ha'
    · intro F hF
      calc
        _ = ENNReal.ofReal (1/v)*ENNReal.ofReal (F.monopolyRevenue*v) := by
          rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hv.le)]
          congr 1
          field_simp
        _ ≤ _ := mul_le_mul_right (hlower F hF) _
  exact ⟨h₁,hβ,fun _ hγ => allPosted_of_scaleInvariant (h₁.2.1 _ hγ),
    fun _ _ hγ h => hγ.not_ge (all_kernel_factor_lower hx hs h)⟩

#print axioms verified_upper_for_all_posted
#print axioms answers_of_market_lower

end
end OneSamplePricing.HardMarket
