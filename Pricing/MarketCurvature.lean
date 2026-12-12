import Pricing.MarketSlopes
import Pricing.MarketPayoffCells

namespace OneSamplePricing.MarketCheck

open Real Set Filter
open scoped Topology
noncomputable section

theorem partials_revenue {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    HasDerivAt (fun y => twoRateRatio a y u) (value (inputs a k u) (partialTerm false revenue)) k ∧
    HasDerivAt (fun z => twoRateRatio a k z) (value (inputs a k u) (partialTerm true revenue)) u := by
  have reg := revenue_regular ha hk hu
  have kD := market_chain revenue (a := a) (hasDerivAt_id k) (hasDerivAt_const k u) reg
  have uD := market_chain revenue (a := a) (hasDerivAt_const u k) (hasDerivAt_id u) reg
  simp only [id_eq,mul_one,mul_zero,zero_add,add_zero] at kD uD
  refine ⟨kD.congr_of_eventuallyEq (.of_forall fun s => (revenue_eq _ s _ hu.ne').symm),?_⟩
  apply uD.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with z hz
  exact (revenue_eq _ _ z hz.ne').symm

def curvature (e : Term) (s : Nat → ℝ) : Prop :=
  let w (i j : Bool) := value s (partialTerm j (partialTerm i e))
  0 < w false false ∧ (w false true+w true false)^2 ≤ 4*w false false*w true true

private theorem quadratic {a b c d : ℝ} (ha : 0 < a) (h : (b+c)^2 ≤ 4*a*d) (s t : ℝ) :
    0 ≤ (a*s+b*t)*s+(c*s+d*t)*t := by
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith only [sq_nonneg (2*a*s+(b+c)*t),mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)]

private theorem monotone_unit {f d : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t) (hd : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ d t) :
    MonotoneOn f (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(h t (interior_subset ht)).deriv]
    exact hd t (interior_subset ht)

/-- The central market proof uses both mixed derivatives, so no symmetry
assumption on a separately generated numerical expression is needed. -/
theorem line_minimum (e : Term) (a k₀ u₀ k u : ℝ)
    (zeroK : value (inputs a k₀ u₀) (partialTerm false e) = 0)
    (zeroU : value (inputs a k₀ u₀) (partialTerm true e) = 0)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1,
      let s := inputs a (k₀+t*(k-k₀)) (u₀+t*(u-u₀))
      Regular s e ∧ curvature e s) : value (inputs a k₀ u₀) e ≤ value (inputs a k u) e := by
  let K (t : ℝ) := k₀+t*(k-k₀)
  let U (t : ℝ) := u₀+t*(u-u₀)
  let s (t : ℝ) := inputs a (K t) (U t)
  let v (t : ℝ) (i : Bool) := value (s t) (partialTerm i e)
  let w (t : ℝ) (i j : Bool) := value (s t) (partialTerm j (partialTerm i e))
  let g (t : ℝ) := v t false*(k-k₀)+v t true*(u-u₀)
  let q (t : ℝ) := (w t false false*(k-k₀)+w t false true*(u-u₀))*(k-k₀) +
    (w t true false*(k-k₀)+w t true true*(u-u₀))*(u-u₀)
  have hK (t : ℝ) : HasDerivAt K (k-k₀) t := by simpa [K] using ((hasDerivAt_id t).mul_const (k-k₀)).const_add k₀
  have hU (t : ℝ) : HasDerivAt U (u-u₀) t := by simpa [U] using ((hasDerivAt_id t).mul_const (u-u₀)).const_add u₀
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun z => value (s z) e) (g t) t :=
    market_chain e (hK t) (hU t) (hseg t ht).1
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (q t) t := by
    have h (i : Bool) := market_chain (partialTerm i e) (a := a) (hK t) (hU t)
      (regular_partial _ _ _ (hseg t ht).1)
    exact ((h false).mul_const (k-k₀)).add ((h true).mul_const (u-u₀))
  have qpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ q t :=
    quadratic (hseg t ht).2.1 (hseg t ht).2.2 _ _
  have hg₀ : g 0 = 0 := by simp [g,v,s,K,U,zeroK,zeroU]
  have start : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have stop : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ g t :=
    hg₀ ▸ monotone_unit dg qpos start ht ht.1
  simpa [s,K,U] using monotone_unit df hpos start stop zero_le_one

#print axioms partials_revenue
#print axioms line_minimum

end
end OneSamplePricing.MarketCheck
