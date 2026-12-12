import Pricing.PublicReduction
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

namespace OneSamplePricing.Chord

open MeasureTheory ProbabilityTheory Set Real Filter
open EconCSLib.OpenProblem.New.EconCSBench.RevelationGapMHROneSample
open Shape TwoRate Censor
open scoped Topology ENNReal
noncomputable section

theorem cut_measure (F : ValueDistribution) (M : ℝ) (hM : 0 ≤ M) :
    (cut F M hM).measure = F.measure.map (fun s => min s M) := by
  let _ := F.probability
  change ((F.measure.prod (Measure.dirac M)).map (fun x : ℝ × ℝ => min x.1 x.2)) = _
  rw [Measure.prod_dirac, Measure.map_map (measurable_fst.min measurable_snd)
    measurable_prodMk_right]
  rfl

theorem cut_revenue (F : ValueDistribution) (M : ℝ) (hM : 0 ≤ M) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fixedRevenue (cut F M hM) a = ∫⁻ s, ENNReal.ofReal
      ((min s M*a)*F.saleProbability (min s M*a)) ∂F.measure := by
  let G := cut F M hM
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal ((s*a)*G.saleProbability (s*a))) :=
    ((measurable_id.mul_const a).mul ((sale_antitone G).measurable.comp
      (measurable_id.mul_const a))).ennreal_ofReal
  have mmin : Measurable (fun s : ℝ => min s M) := measurable_id.min measurable_const
  rw [fixedRevenue, cut_measure]
  change ∫⁻ s, ENNReal.ofReal ((s*a)*G.saleProbability (s*a)) ∂F.measure.map (fun s => min s M) = _
  rw [lintegral_map hm mmin]
  apply lintegral_congr
  intro s
  have hs : min s M*a ≤ M := (mul_le_mul_of_nonneg_right (min_le_right _ _) ha).trans
    (mul_le_of_le_one_right hM ha')
  change ENNReal.ofReal ((min s M*a)*(cut F M hM).saleProbability (min s M*a)) = _
  simp only [cut_sale, ite_eq_left hs]

/-- Removing finite caps restores the public revenue, without any continuity
assumption on the market law. For each individual sample the integrands
eventually coincide, also when it is an atom. -/
theorem cut_revenue_tendsto (F : ValueDistribution) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun n : ℕ => fixedRevenue (cut F n (Nat.cast_nonneg n)) a)
      atTop (𝓝 (fixedRevenue F a)) := by
  let _ := F.probability
  simp_rw [cut_revenue _ _ _ ha ha']
  unfold fixedRevenue
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal F.monopolyRevenue)
  · intro n
    have hp := (measurable_id.min (measurable_const (a := (n:ℝ)))).mul_const a
    exact (hp.mul ((sale_antitone F).measurable.comp hp)).ennreal_ofReal
  · intro n
    apply Filter.Eventually.of_forall
    intro s
    apply ENNReal.ofReal_le_ofReal
    exact (le_max_right 0 _).trans ((le_abs_self (positivePrice F _)).trans (positivePrice_bounded F _))
  · simp
  · apply Filter.Eventually.of_forall
    intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
      (eventually_ge_atTop s))] with n hn
    rw [min_eq_left hn]

/-- One uniform lower bound over the two actual reduced-market families
implies the same bound for all MHR laws normalized at the price one. -/
theorem normalized_lower_of_censors (F : ValueDistribution) (hm : F.IsMHR)
    {a c : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : 1 < c) (hac : c*a=1)
    (hsone : 0 < F.saleProbability 1)
    (hopt : ∀ p : ℝ, 0 ≤ p → p*F.saleProbability p ≤ F.saleProbability 1)
    {v : ℝ≥0∞}
    (hcap : ∀ hk : initial F ≤ 1,
      v ≤ fixedRevenue (cut (market (initial F) 1 (initial_nonneg F) hk le_rfl) 1 zero_le_one) a)
    (hgeneral : ∀ (hk : initial F ≤ 1) (hb : 1 ≤ tail F c) (ν : Measure ℝ)
      [IsProbabilityMeasure ν] (hn : ν (Ici 0)=1), ν (Ici c)=1 →
      v ≤ fixedRevenue (minMarket (market (initial F) (tail F c) (initial_nonneg F) hk hb) ν hn) a) :
    v ≤ fixedRevenue F a := by
  rcases (show 0 ≤ F.saleProbability c from ENNReal.toReal_nonneg).eq_or_lt with h | h
  · obtain ⟨hk,hh⟩ := zero_tail_reduction F hm hc ha.le hac hsone h.symm hopt
    exact (hcap hk).trans hh
  · apply ge_of_tendsto (cut_revenue_tendsto F ha.le ha')
    filter_upwards [((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
      (eventually_ge_atTop c))] with n hn
    obtain ⟨hk,hb,ν,hν,hn₀,hνc,hh⟩ := positive_tail_reduction F hm hc hn ha.le hac h hopt
    exact (@hgeneral hk hb ν hν hn₀ hνc).trans hh

#print axioms cut_revenue_tendsto
#print axioms normalized_lower_of_censors

end
end OneSamplePricing.Chord
