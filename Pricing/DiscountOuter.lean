import Pricing.DiscountCertificate

namespace OneSamplePricing.DiscountCertificate

open LeanCert.Core LeanCert.Engine OneSamplePricing.StationaryCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem increasing₁ : cover (system 0) (1/5) (2/5) 8 = true := by decide +kernel
private theorem increasing₂ : cover (system 0) (2/5) (3/5) 8 = true := by decide +kernel
private theorem increasing₃ : cover (system 0) (3/5) (71/100) 8 = true := by decide +kernel
private theorem decreasing₁ : cover (negE (system 0)) (82/100) (9/10) 8 = true := by decide +kernel
private theorem decreasing₂ : cover (negE (system 0)) (9/10) 1 8 = true := by decide +kernel

theorem increasing_score {a k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2)
    (ha : ((1/5:ℚ):ℝ) ≤ a) (ha' : a ≤ ((71/100:ℚ):ℝ)) : 0 < evalFin (system 0) ![a,k,b,1/a] := by
  rcases le_total a ((2/5:ℚ):ℝ) with h | h
  · exact cover_sound _ _ hk hb (by norm_num) ha h increasing₁
  rcases le_total a ((3/5:ℚ):ℝ) with h' | h'
  · exact cover_sound _ _ hk hb (by norm_num) h h' increasing₂
  · exact cover_sound _ _ hk hb (by norm_num) h' ha' increasing₃

theorem decreasing_score {a k b : ℝ} (hk : k ∈ box 1) (hb : b ∈ box 2)
    (ha : ((82/100:ℚ):ℝ) ≤ a) (ha' : a ≤ 1) : 0 < evalFin (negE (system 0)) ![a,k,b,1/a] := by
  rcases le_total a ((9/10:ℚ):ℝ) with h | h
  · exact cover_sound _ _ hk hb (by norm_num) ha h decreasing₁
  · exact cover_sound _ _ hk hb (by norm_num) h (by simpa using ha') decreasing₂

#print axioms increasing_score
#print axioms decreasing_score

end OneSamplePricing.DiscountCertificate
