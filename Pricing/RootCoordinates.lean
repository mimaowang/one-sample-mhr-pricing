import Pricing.RootDerivatives

namespace OneSamplePricing.RootMeaning

open LeanCert.Core LeanCert.Engine
open StationaryCertificate Filter
open scoped Topology
noncomputable section

def packed (a k b : ℝ) : Fin 4 → ℝ := ![a,k,b,1/a]
def normalizedValue (a k b : ℝ) := evalFin ratioExpression (packed a k b)
def slope (a k b : ℝ) (i : Fin 3) :=
  evalFin (system i.castSucc) (packed a k b)/(Formula.denominator a k b)^2

theorem ratio_coordinates {a k b : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    twoRateRatio a k (1/b) = normalizedValue a k b := by
  rw [Formula.ratio_eq ha hk hb]
  change _ = evalFin numeratorDenominator.1.v (packed a k b) /
    evalFin numeratorDenominator.2.v (packed a k b)
  rw [value_num,value_den]
  rfl

theorem all_coordinate_derivatives {a k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) :
    HasDerivAt (fun t => twoRateRatio t k u) (slope a k (1/u) 0) a ∧
    HasDerivAt (fun t => twoRateRatio a t u) (slope a k (1/u) 1) k ∧
    HasDerivAt (fun t => twoRateRatio a k t) (slope a k (1/u) 2 * (-(u^2)⁻¹)) u := by
  let b := 1/u
  have hb : 0 < b := one_div_pos.mpr hu
  have hh (i : Fin 3) := derivative_ratio ![a,k,b] ha hk hb i
  have da : HasDerivAt (fun t => normalizedValue t k b) (slope a k b 0) a := by
    simpa [normalizedValue,slope,packed,line,lift,Function.update] using hh 0
  have dk : HasDerivAt (fun t => normalizedValue a t b) (slope a k b 1) k := by
    simpa [normalizedValue,slope,packed,line,lift,Function.update] using hh 1
  have db : HasDerivAt (fun t => normalizedValue a k t) (slope a k b 2) b := by
    simpa [normalizedValue,slope,packed,line,lift,Function.update] using hh 2
  have same : 1/b=u := by simp [b]
  refine ⟨da.congr_of_eventuallyEq ?_,dk.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds ha] with t ht
    simpa only [same] using ratio_coordinates ht hk hb
  · filter_upwards [lt_mem_nhds hk] with t ht
    simpa only [same] using ratio_coordinates ha ht hb
  · have inv : HasDerivAt (fun t : ℝ => 1/t) (-(u^2)⁻¹) u := by
      simpa [one_div] using hasDerivAt_inv hu.ne'
    have comp := db.comp u inv
    apply comp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu] with t ht
    simpa only [Function.comp_apply,one_div_one_div] using ratio_coordinates ha hk (one_div_pos.mpr ht)

theorem zero_score_iff {a k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) :
    SystemZero system (packed a k (1/u)) ↔
    HasDerivAt (fun t => twoRateRatio t k u) 0 a ∧
    HasDerivAt (fun t => twoRateRatio a t u) 0 k ∧ HasDerivAt (fun t => twoRateRatio a k t) 0 u := by
  obtain ⟨da,dk,du⟩ := all_coordinate_derivatives ha hk hu
  have hd : (Formula.denominator a k (1/u))^2 ≠ 0 :=
    pow_ne_zero _ (Formula.denominator_pos ha hk (one_div_pos.mpr hu)).ne'
  constructor
  · intro h
    have zero (i : Fin 3) : slope a k (1/u) i=0 := by rw [slope,h i.castSucc,zero_div]
    simpa only [zero,zero_mul] using And.intro da (And.intro dk du)
  · rintro ⟨pa,pk,pu⟩
    have za := da.unique pa
    have zk := dk.unique pk
    have zu := (mul_eq_zero.mp (du.unique pu)).resolve_right (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hu.ne')))
    have z (i : Fin 3) (h : slope a k (1/u) i=0) : evalFin (system i.castSucc) (packed a k (1/u))=0 :=
      (div_eq_zero_iff.mp h).resolve_right hd
    intro i
    fin_cases i
    · exact z 0 za
    · exact z 1 zk
    · exact z 2 zu
    · change a*(1/a)+((-1:ℚ):ℝ)=0
      rw [mul_one_div_cancel ha.ne']
      norm_num

#print axioms zero_score_iff

end
end OneSamplePricing.RootMeaning
