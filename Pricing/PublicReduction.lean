import Pricing.ChordMarket
import Pricing.PostedCensor

namespace OneSamplePricing.Chord

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open Shape TwoRate Censor
open scoped ENNReal Topology
noncomputable section

def cut (F : ValueDistribution) (M : ℝ) (hM : 0 ≤ M) :=
  minMarket F (Measure.dirac M) (by simp [Measure.dirac_apply' _ measurableSet_Ici, hM])

theorem cut_sale (F : ValueDistribution) (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    (cut F M hM).saleProbability x = if x ≤ M then F.saleProbability x else 0 := by
  rw [cut, minMarket_sale, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : x ≤ M <;> simp [Set.indicator, h]

private theorem monotone_discounted {G : ValueDistribution} {k a c : ℝ}
    (ha : 0 ≤ a) (hac : c*a = 1) (hk : k ≤ 1)
    (hbody : ∀ x, 0 ≤ x → x ≤ 1 → G.saleProbability x = exp (-k*x)) :
    MonotoneOn (fun s => s*a*G.saleProbability (s*a)) (Icc 0 c) := by
  intro x hx y hy hxy
  have bounds (z : ℝ) (hz : z ∈ Icc 0 c) : z*a ∈ Icc 0 1 :=
    ⟨mul_nonneg hz.1 ha, (mul_le_mul_of_nonneg_right hz.2 ha).trans_eq hac⟩
  have h₁ := bounds x hx
  have h₂ := bounds y hy
  dsimp only
  rw [hbody _ h₁.1 h₁.2, hbody _ h₂.1 h₂.2]
  exact body_price_monotone hk h₁ h₂ (mul_le_mul_of_nonneg_right hxy ha)

/-- When survival at c is positive, replace log survival by two chords and
represent the remaining tail by a cap. For each cutoff M ≥ c the resulting
two-rate market with a random cap earns at most the revenue of the original
market truncated at M, using the same multiplier in both markets. -/
theorem positive_tail_reduction (F : ValueDistribution) (hm : F.IsMHR) {c M a : ℝ}
    (hc : 1 < c) (hcM : c ≤ M) (ha : 0 ≤ a) (hac : c*a=1)
    (hsc : 0 < F.saleProbability c)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1) :
    ∃ (hk : initial F ≤ 1) (hb : 1 ≤ tail F c) (ν : Measure ℝ)
      (_ : IsProbabilityMeasure ν) (hn : ν (Ici 0)=1),
      ν (Ici c)=1 ∧ fixedRevenue
        (minMarket (market (initial F) (tail F c) (initial_nonneg F) hk hb) ν hn) a ≤
        fixedRevenue (cut F M ((zero_le_one.trans hc.le).trans hcM)) a := by
  have hk : initial F ≤ 1 := initial_hazard_le_one F hm (hsc.trans_le (sale_antitone F hc.le)) hopt
  have hb : 1 ≤ tail F c := tail_hazard_ge_one F hm hc hsc hopt
  have hkb : initial F ≤ tail F c := hk.trans hb
  obtain ⟨ν, hν, htail⟩ := capLaw F hm hc hcM hkb hsc
  let _ : IsProbabilityMeasure ν := hν
  have hc₀ : 0 ≤ c := zero_le_one.trans hc.le
  have hM := hc₀.trans hcM
  have hQ : residual F c c = 1 := by rw [residual, matched_at_c F hc hkb hsc,div_self hsc.ne']
  have hone (x : ℝ) (hx : x ≤ c) : ν (Ici x) = 1 := by
    simp [htail x, hx.trans hcM, max_eq_right hx, hQ]
  have hn := hone 0 hc₀
  refine ⟨hk,hb,ν,hν,hn,hone c le_rfl,?_⟩
  let B := market (initial F) (tail F c) (initial_nonneg F) hk hb
  let G := minMarket B ν hn
  have hbdy (x : ℝ) (hx : x ≤ c) :
      G.saleProbability x = exp (-(H (initial F) (tail F c) x)) := by
    change (minMarket B ν hn).saleProbability x = _
    rw [minMarket_sale, hone x hx, ENNReal.toReal_one, mul_one]
    exact market_sale _ _ _ _ _ _
  have heq (x : ℝ) (hx : c < x) : G.saleProbability x = (cut F M hM).saleProbability x := by
    change (minMarket B ν hn).saleProbability x = _
    rw [minMarket_sale, htail, cut_sale]
    by_cases hxM : x ≤ M
    · rw [ite_eq_left hxM, ite_eq_left hxM, max_eq_left hx.le, residual,
        ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ F.saleProbability x from ENNReal.toReal_nonneg) (exp_pos _).le)]
      dsimp only [B]
      rw [market_sale]
      field_simp
    · simp [hxM]
  refine Quantile.lower_body_revenue (cut F M hM) G a c ha ?_ heq ?_
  · intro x
    rcases le_or_gt x c with hx | hx
    · rw [hbdy x hx, cut_sale, ite_eq_left (hx.trans hcM)]
      exact two_chords_below F hm hc hkb hsc hx
    · exact (heq x hx).le
  · apply monotone_discounted ha hac hk
    intro x hx hx'
    rw [hbdy x (hx'.trans hc.le), H_body (initial_nonneg F) hkb hx hx', neg_mul]

/-- If the original survival has already vanished at c, a single atom at the
monopoly price, with the initial exponential body below it, suffices. -/
theorem zero_tail_reduction (F : ValueDistribution) (hm : F.IsMHR) {c a : ℝ}
    (hc : 1 < c) (ha : 0 ≤ a) (hac : c*a=1)
    (hsone : 0 < F.saleProbability 1) (hsc : F.saleProbability c=0)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1) :
    ∃ hk : initial F ≤ 1, fixedRevenue
      (cut (market (initial F) 1 (initial_nonneg F) hk le_rfl) 1 zero_le_one) a ≤
      fixedRevenue F a := by
  have hk : initial F ≤ 1 := initial_hazard_le_one F hm hsone hopt
  refine ⟨hk,?_⟩
  let B := market (initial F) 1 (initial_nonneg F) hk le_rfl
  let G := cut B 1 zero_le_one
  have body (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      G.saleProbability x = exp (-(initial F)*x) := by
    change (cut B 1 zero_le_one).saleProbability x = _
    rw [cut_sale, ite_eq_left hx']
    dsimp only [B]
    rw [market_sale, H_body (initial_nonneg F) hk hx hx', neg_mul]
  apply Quantile.lower_body_revenue F G a c ha
  · intro x
    by_cases hx : x ≤ 1
    · by_cases hx₀ : 0 ≤ x
      · rw [body x hx₀ hx]
        apply le_trans _ (le_of_eq (exp_log (hsone.trans_le (sale_antitone F hx))))
        apply exp_le_exp.mpr
        simpa [initial, logSale, mul_comm] using body_log_bound F hm hsone hx₀ hx
      · change (cut B 1 zero_le_one).saleProbability x ≤ _
        rw [cut_sale, ite_eq_left hx]
        dsimp only [B]
        rw [market_sale, H_left (initial_nonneg F) hk (le_of_not_ge hx₀), neg_zero, exp_zero,
          ← sale_zero F]
        exact sale_antitone F (le_of_not_ge hx₀)
    · change (cut B 1 zero_le_one).saleProbability x ≤ _
      rw [cut_sale, ite_eq_right hx]
      exact ENNReal.toReal_nonneg
  · intro x hx
    change (cut B 1 zero_le_one).saleProbability x = _
    rw [cut_sale, ite_eq_right (not_le.mpr (hc.trans hx))]
    exact le_antisymm ENNReal.toReal_nonneg ((sale_antitone F hx.le).trans_eq hsc)
  · exact monotone_discounted ha hac hk body

#print axioms positive_tail_reduction
#print axioms zero_tail_reduction

end
end OneSamplePricing.Chord
