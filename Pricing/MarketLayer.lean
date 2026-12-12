import Pricing.LayerStep
import Pricing.CensorGainLoss

namespace OneSamplePricing.Censor

open MeasureTheory Set Real
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open TwoRate
noncomputable section

theorem loss_antitone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AntitoneOn (lossTerm a b) (Ici 0) := by
  have hd : 0 < 1+a := by linarith
  have hdv (z : ℝ) : HasDerivAt (lossTerm a b)
      (exp (b*(2-(1+1/a)*z))*(-b*z/a)) z := by
    have hex := (((hasDerivAt_const z (2:ℝ)).sub ((hasDerivAt_id z).const_mul (1+1/a))).const_mul b).exp
    have hlin := ((hasDerivAt_id z).div_const (1+a)).add_const (a/(b*(1+a)^2))
    convert hex.mul hlin using 1
    · rfl
    · dsimp
      field_simp [ha.ne',hb.ne',hd.ne']
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z _ => (hdv z).continuousAt.continuousWithinAt)
    (fun z _ => (hdv z).differentiableAt.differentiableWithinAt)
  intro z hz
  have hz₀ : 0 ≤ z := interior_subset hz
  rw [(hdv z).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hz₀) ha.le)

def capMean (F : ValueDistribution) (a : ℝ) (z : ℝ × ℝ) :=
  cappedExpected F.measure a (positivePrice F) z.1 z.2

def baseMean (F : ValueDistribution) (a : ℝ) := ∫ s, positivePrice F (a*s) ∂F.measure

theorem capMean_bounded (F : ValueDistribution) (a : ℝ) (z : ℝ × ℝ) :
    |capMean F a z| ≤ F.monopolyRevenue := by
  let _ := F.probability
  have hb (s : ℝ) : ‖pay a (positivePrice F) s z.1 z.2‖ ≤ F.monopolyRevenue := by
    unfold pay
    split_ifs
    · exact positivePrice_bounded F _
    · simpa only [norm_zero] using opt_nonnegative F
  simpa [capMean,cappedExpected,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := F.measure) (.of_forall hb)

theorem penalty_scale {E : ℝ} (he : 0 < E) (j t ell : ℝ) :
    layerPenalty (E*j) (E*t) (E*ell) = E*layerPenalty j t ell := by
  unfold layerPenalty
  rw [show E*t-E*j+2*(E*ell)=E*(t-j+2*ell) by ring,
    show max 0 (E*(t-j+2*ell))=E*max 0 (t-j+2*ell) by rw [mul_max_of_nonneg _ _ he.le,mul_zero],
    ← mul_add]
  by_cases h : t+ell=0
  · simp [h]
  · field_simp [h,he.ne']

/-- Apply the recursive penalty to the actual two-rate market and arbitrary
independent censor law. The only recursive hypothesis concerns the next
threshold; shape and integrability of the gain/loss are proved here. -/
theorem descend_market {k b a u w ell : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hb : 1 ≤ b)
    (ha : 0 < a) (ha' : a ≤ 1) (hu : 1/a ≤ u) (huw : u ≤ w) (hcut : a*w ≤ u)
    (hell : ell ≤ 0) (hden : 0 < lossTerm a b u+ell)
    (high : ∀ (H : Measure ℝ) [IsProbabilityMeasure H], (∀ᵐ z ∂H, w ≤ z) →
      baseMean (market k b hk hk' hb) a+exp (-2*k)*ell ≤ pairMean (capMean (market k b hk hk' hb) a) H H)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hs : ∀ᵐ z ∂ν, u ≤ z) :
    baseMean (market k b hk hk' hb) a+exp (-2*k)*layerPenalty (gainTerm a b u) (lossTerm a b u) ell ≤
      pairMean (capMean (market k b hk hk' hb) a) ν ν := by
  let F := market k b hk hk' hb
  let _ := F.probability
  let E := exp (-2*k)
  let J := fun z => E*gainTerm a b z
  let T := fun z => E*lossTerm a b z
  have hE : 0 < E := exp_pos _
  have hb₀ := zero_lt_one.trans_le hb
  have hd : 0 < 1+a := by linarith
  have hu₁ : 1 ≤ u := ((le_div_iff₀ ha).mpr (by simpa using ha')).trans hu
  have ht (z : ℝ) (hz : u ≤ z) : 0 < lossTerm a b z := by
    have hz₀ := zero_lt_one.trans_le (hu₁.trans hz)
    unfold lossTerm
    positivity
  have scaled (z : ℝ) (hz : u ≤ z) : 1/a ≤ b*z :=
    (hu.trans hz).trans (le_mul_of_one_le_left (zero_le_one.trans (hu₁.trans hz)) hb)
  have hgain (z : ℝ) (hz : u ≤ z) : 0 ≤ J z := by
    have hw := (div_le_iff₀ ha).mp (scaled z hz)
    have hw' : 0 ≤ a^2*(1+a)*(b*z)-a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg ha.le hd.le),sq_nonneg a]
    rw [show J z = E*gainTerm a b z by rfl,gain_from_loss ha hb₀ (zero_le_one.trans (hu₁.trans hz))]
    unfold gainRatio
    have hz₀ := zero_le_one.trans (hu₁.trans hz)
    exact mul_nonneg hE.le (mul_nonneg (ht z hz).le (mul_nonneg (exp_pos _).le
      (div_nonneg hw' (by positivity))))
  have quotient (z : ℝ) (hz : u ≤ z) : J z/T z = gainRatio a (b*z) := by
    dsimp [J,T]
    rw [gain_from_loss ha hb₀ (zero_le_one.trans (hu₁.trans hz))]
    field_simp [(ht z hz).ne',hE.ne']
  have pair (z : ℝ) (hz : u ≤ z) (v : ℝ) (hzv : z ≤ v) :
      capMean F a (z,v)+capMean F a (v,z)-2*baseMean F a =
        if a*v ≤ z then J z+J v else J z-T z := by
    have g (q : ℝ) (hq : u ≤ q) : (∫ s, gain a (positivePrice F) s q ∂F.measure) = J q := by
      apply gain_formula hk hk' hb ha (hu₁.trans hq)
      rw [mul_comm]; exact (div_le_iff₀ ha).mp (hu.trans hq)
    have t : (∫ s, lost a (positivePrice F) s z ∂F.measure) = T z :=
      loss_formula hk hk' hb ha ha' (hu₁.trans hz)
    simpa only [capMean,baseMean,g _ hz,g _ (hz.trans hzv),t] using
      averaged_pair_identity F.measure ha.le ha' (zero_le_one.trans (hu₁.trans hz)) hzv
        (positivePrice_measurable F) (positivePrice_bounded F)
  have hrel (z : ℝ) (hz : u ≤ z) : J u/T u ≤ J z/T z := by
    rw [quotient _ le_rfl,quotient _ hz]
    exact gainRatio_mono ha ha' (scaled _ le_rfl) (mul_le_mul_of_nonneg_left hz hb₀.le)
  have H := descend_layer (a := a) (u := u) (w := w) (base := baseMean F a) (ell := E*ell)
    (capMean F a) J T (capped_measurable F.measure (positivePrice_measurable F))
    (capMean_bounded F a) ha.le huw hcut (mul_nonpos_of_nonneg_of_nonpos hE.le hell)
    (show 0 < T u+E*ell by dsimp only [T]; rw [← mul_add]; exact mul_pos hE hden)
    (by dsimp [J,gainTerm]; fun_prop) (by dsimp [T,lossTerm]; fun_prop)
    hgain (fun z hz => mul_pos hE (ht z hz))
    (fun z hz => mul_le_mul_of_nonneg_left (loss_antitone ha hb₀ (zero_le_one.trans hu₁)
      (zero_le_one.trans (hu₁.trans hz)) hz) hE.le)
    hrel pair high ν hs
  simpa only [J,T,penalty_scale hE] using H

#print axioms loss_antitone
#print axioms descend_market

end
end OneSamplePricing.Censor
