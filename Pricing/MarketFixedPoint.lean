import Pricing.MarketArithmetic

namespace OneSamplePricing.MarketCheck.Fixed

open LeanCert.Core

/-- Signed integers in units of 2⁻⁴⁰. All operations used in the repeated
market checks reduce to integer arithmetic at this fixed precision. -/
def scale : ℤ := 1099511627776

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, Repr

def Fits (I : Box) (x : ℝ) : Prop := (I.lo:ℝ) ≤ x*scale ∧ x*scale ≤ I.hi

def boxOf (I : IntervalRat) : Box := ⟨⌊I.lo*(scale:ℚ)⌋,⌈I.hi*(scale:ℚ)⌉⟩
def point (q : ℚ) := boxOf (IntervalRat.singleton q)
def whole (n : ℤ) : Box := ⟨n*scale,n*scale⟩
def add (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def neg (I : Box) : Box := ⟨-I.hi,-I.lo⟩
def ceild (n d : ℤ) := -((-n)/d)
def mul (I J : Box) : Box :=
  let ll := I.lo*J.lo; let lh := I.lo*J.hi
  let hl := I.hi*J.lo; let hh := I.hi*J.hi
  ⟨min (min ll lh) (min hl hh)/scale,ceild (max (max ll lh) (max hl hh)) scale⟩
def inv (I : Box) : Box := ⟨(scale*scale)/I.hi,ceild (scale*scale) I.lo⟩
def posPart (I : Box) : Box := ⟨max 0 I.lo,max 0 I.hi⟩

private theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
private theorem scale_pos_int : 0 < scale := by decide

theorem boxOf_fits {x : ℝ} {I : IntervalRat} (h : x ∈ I) : Fits (boxOf I) x := by
  have l : ((⌊I.lo*(scale:ℚ)⌋:ℤ):ℝ) ≤ (I.lo:ℝ)*scale := by exact_mod_cast Int.floor_le (I.lo*(scale:ℚ))
  have r : (I.hi:ℝ)*scale ≤ ((⌈I.hi*(scale:ℚ)⌉:ℤ):ℝ) := by exact_mod_cast Int.le_ceil (I.hi*(scale:ℚ))
  exact ⟨l.trans (mul_le_mul_of_nonneg_right h.1 scale_pos.le),
    (mul_le_mul_of_nonneg_right h.2 scale_pos.le).trans r⟩

theorem point_fits (q : ℚ) : Fits (point q) q := boxOf_fits (IntervalRat.mem_singleton _)
theorem whole_fits (n : ℤ) : Fits (whole n) n := by simp [Fits,whole]

theorem add_fits {I J x y} (hx : Fits I x) (hy : Fits J y) : Fits (add I J) (x+y) := by
  simpa only [Fits,add,Int.cast_add,add_mul] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem neg_fits {I x} (hx : Fits I x) : Fits (neg I) (-x) := by
  simpa only [Fits,neg,Int.cast_neg,neg_mul,neg_le_neg_iff,and_comm] using hx

theorem pos_fits {I x} (hx : Fits I x) : Fits (posPart I) (max 0 x) := by
  simpa only [Fits,posPart,Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ scale_pos.le,zero_mul] using
    And.intro (max_le_max (le_refl (0:ℝ)) hx.1) (max_le_max (le_refl (0:ℝ)) hx.2)

theorem round_down {n d : ℤ} (hd : 0 < d) {v : ℝ} (h : (n:ℝ) ≤ v*d) : ((n/d:ℤ):ℝ) ≤ v := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<d by exact_mod_cast hd)
  exact le_trans (by exact_mod_cast Int.ediv_mul_le n hd.ne') h

theorem round_up {n d : ℤ} (hd : 0 < d) {v : ℝ} (h : v*d ≤ (n:ℝ)) : v ≤ ((ceild n d:ℤ):ℝ) := by
  have hh : ((-n:ℤ):ℝ) ≤ (-v)*d := by push_cast; linarith
  unfold ceild
  push_cast
  linarith only [round_down hd hh]

theorem mul_fits {I J x y} (hx : Fits I x) (hy : Fits J y) : Fits (mul I J) (x*y) := by
  let A : IntervalRat := ⟨I.lo,I.hi,by exact_mod_cast hx.1.trans hx.2⟩
  let B : IntervalRat := ⟨J.lo,J.hi,by exact_mod_cast hy.1.trans hy.2⟩
  have hx' : x*scale ∈ A := by simpa only [IntervalRat.mem_def,A,Rat.cast_intCast,Fits] using hx
  have hy' : y*scale ∈ B := by simpa only [IntervalRat.mem_def,B,Rat.cast_intCast,Fits] using hy
  have h := IntervalRat.mem_mul hx' hy'
  simp only [IntervalRat.mem_def,IntervalRat.mul,IntervalRat.min4,IntervalRat.max4,A,B,
    Rat.cast_max,Rat.cast_min,Rat.cast_mul,Rat.cast_intCast] at h
  constructor
  · apply round_down scale_pos_int
    push_cast
    convert h.1 using 1; ring
  · apply round_up scale_pos_int
    push_cast
    convert h.2 using 1; ring

theorem inv_fits {I x} (hx : Fits I x) (hl : 0 < I.lo) : Fits (inv I) x⁻¹ := by
  have hl' : (0:ℝ)<I.lo := by exact_mod_cast hl
  have hp : 0 < x := pos_of_mul_pos_left (hl'.trans_le hx.1) scale_pos.le
  have hi : 0 < I.hi := by exact_mod_cast hl'.trans_le (hx.1.trans hx.2)
  constructor
  · apply round_down hi
    push_cast
    calc (scale:ℝ)*scale ≤ (I.hi/x)*scale := mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hp).mpr (by simpa [mul_comm] using hx.2)) scale_pos.le
      _ = _ := by ring
  · apply round_up hl
    push_cast
    calc x⁻¹*(scale:ℝ)*I.lo = (I.lo/x)*scale := by ring
      _ ≤ (scale:ℝ)*scale := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hp).mpr (by simpa [mul_comm] using hx.1)) scale_pos.le

#print axioms mul_fits
#print axioms inv_fits

end OneSamplePricing.MarketCheck.Fixed
