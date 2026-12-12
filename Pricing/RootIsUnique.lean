import Pricing.RootCoordinates

namespace OneSamplePricing.RootMeaning

open LeanCert.Core LeanCert.Engine LeanCert.Validity
open StationaryCertificate
noncomputable section

def wideBox (i : Fin 4) : IntervalRat := ⟨center i-1/10^15,center i+1/10^15,by linarith⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unique_wide : ∃! x, FinBoxMem x wideBox ∧ SystemZero system x := by
  apply verify_unique_system_root system wideBox cert {taylorDepth := 25}
  decide +kernel

private theorem small_in_wide {x : Fin 4 → ℝ} (h : FinBoxMem x box) : FinBoxMem x wideBox := by
  intro i
  constructor
  · exact le_trans (by dsimp [wideBox,box]; push_cast; linarith) (h i).1
  · exact (h i).2.trans (by dsimp [wideBox,box]; push_cast; linarith)

def projection (x : Fin 4 → ℝ) : ℝ × ℝ × ℝ := (x 0,x 1,1/x 2)

theorem projection_root {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x) :
    IsPricingRoot (projection x) := by
  have apos : 0 < x 0 := lt_of_lt_of_le (by norm_num [box,center]) (hx 0).1
  have kpos : 0 < x 1 := lt_of_lt_of_le (by norm_num [box,center]) (hx 1).1
  have bpos : 0 < x 2 := lt_of_lt_of_le (by norm_num [box,center]) (hx 2).1
  have unpack : packed (x 0) (x 1) (1/(1/x 2))=x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact one_div_one_div _
    · exact (div_eq_iff apos.ne').mpr (by rw [mul_comm]; exact (clearing x hs).symm)
  have score : SystemZero system (packed (x 0) (x 1) (1/(1/x 2))) := by rw [unpack]; exact hs
  have derivs := (zero_score_iff apos kpos (one_div_pos.mpr bpos)).mp score
  have ha := hx 0
  have hk := hx 1
  have hb := hx 2
  change _ ≤ _ ∧ _ ≤ _ at ha hk hb
  norm_num [box,center] at ha hk hb
  dsimp only [IsPricingRoot,projection]
  refine ⟨abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩,
    abs_le.mpr ⟨by linarith [hk.1],by linarith [hk.2]⟩,?_,derivs⟩
  change |1/x 2-0.56438234537348982499| ≤ 1/10^16
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  exact ⟨(le_div_iff₀ bpos).mpr (by linarith [hb.2]),
    (div_le_iff₀ bpos).mpr (by linarith [hb.1])⟩

theorem lift_pricing_root {y : ℝ × ℝ × ℝ} (hy : IsPricingRoot y) :
    FinBoxMem (packed y.1 y.2.1 (1/y.2.2)) wideBox ∧
    SystemZero system (packed y.1 y.2.1 (1/y.2.2)) := by
  rcases y with ⟨a,k,u⟩
  obtain ⟨aa,kk,uu,da,dk,du⟩ := hy
  dsimp only at aa kk uu da dk du ⊢
  have ha := abs_le.mp aa
  have hk := abs_le.mp kk
  have hu := abs_le.mp uu
  have apos : 0 < a := by linarith [ha.1]
  have kpos : 0 < k := by linarith [hk.1]
  have upos : 0 < u := by linarith [hu.1]
  refine ⟨?_,(zero_score_iff apos kpos upos).mpr ⟨da,dk,du⟩⟩
  intro i
  fin_cases i
  · constructor <;> norm_num [wideBox,center,packed] <;> linarith [ha.1,ha.2]
  · constructor <;> norm_num [wideBox,center,packed] <;> linarith [hk.1,hk.2]
  · constructor
    · apply (le_div_iff₀ upos).mpr
      norm_num [wideBox,center]
      linarith [hu.2]
    · apply (div_le_iff₀ upos).mpr
      norm_num [wideBox,center]
      linarith [hu.1]
  · constructor
    · apply (le_div_iff₀ apos).mpr
      norm_num [wideBox,center]
      linarith [ha.2]
    · apply (div_le_iff₀ apos).mpr
      norm_num [wideBox,center]
      linarith [ha.1]

theorem all_pricing_roots_eq {x : Fin 4 → ℝ} (hx : FinBoxMem x box) (hs : SystemZero system x)
    {y : ℝ × ℝ × ℝ} (hy : IsPricingRoot y) : y=projection x := by
  obtain ⟨w,_,hw⟩ := unique_wide
  have he := (hw _ (lift_pricing_root hy)).trans (hw x ⟨small_in_wide hx,hs⟩).symm
  rcases y with ⟨a,k,u⟩
  have hp := congrArg projection he
  simpa [projection,packed] using hp

theorem unique_pricing_root : ∃! y, IsPricingRoot y := by
  obtain ⟨x,⟨hx,hs⟩,_⟩ := isolated_score_root
  exact ⟨projection x,projection_root hx hs,fun _ h => all_pricing_roots_eq hx hs h⟩

#print axioms unique_pricing_root

end
end OneSamplePricing.RootMeaning
