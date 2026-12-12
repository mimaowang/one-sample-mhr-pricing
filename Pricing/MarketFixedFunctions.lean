import Pricing.MarketFixedPoint

namespace OneSamplePricing.MarketCheck.Fixed

open Finset Real

def exactInt (j : ℤ) : Box := ⟨j,j⟩
noncomputable def unscale (j : ℤ) : ℝ := j/(scale:ℝ)
private theorem sp : (0:ℝ) < scale := by norm_num [scale]

theorem exactInt_fits (j : ℤ) : Fits (exactInt j) (unscale j) := by simp [Fits,exactInt,unscale,sp.ne']

def recipNat (m : ℕ) : Box := ⟨scale/(m:ℤ),ceild scale m⟩

theorem recipNat_fits {m : ℕ} (hm : 0 < m) : Fits (recipNat m) (1/(m:ℝ)) := by
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  have eqn : 1/(m:ℝ)*(scale:ℝ)*(m:ℤ) = scale := by push_cast; field_simp
  exact ⟨round_down hp eqn.ge,round_up hp eqn.le⟩

def horner (c : ℕ → Box) (v : Box) : ℕ → ℕ → Box
  | 0,j => c j
  | d+1,j => add (c j) (mul v (horner c v d (j+1)))

theorem horner_fits {c : ℕ → Box} {C : ℕ → ℝ} (hc : ∀ j, Fits (c j) (C j))
    {x : ℝ} {X : Box} (hx : Fits X x) (d j : ℕ) :
    Fits (horner c X d j) (∑ i ∈ range (d+1), C (j+i)*x^i) := by
  induction d generalizing j with
  | zero => simpa [horner] using hc j
  | succ d ih =>
    have fit := add_fits (hc j) (mul_fits hx (ih (j+1)))
    rw [sum_range_succ']
    simp only [Nat.add_zero,pow_zero,mul_one]
    convert fit using 1
    · rfl
    rw [mul_sum,add_comm]; congr 1
    apply sum_congr rfl; intro i _
    rw [show j+(i+1)=(j+1)+i by omega,pow_succ]; ring

def widen (I : Box) : Box := ⟨I.lo-1,I.hi+1⟩

theorem widen_fits {I x y} (hx : Fits I x) (he : |y-x| ≤ 1/(scale:ℝ)) : Fits (widen I) y := by
  obtain ⟨lo,hi⟩ := abs_le.mp he
  have h₀ := mul_le_mul_of_nonneg_right lo sp.le
  have h₁ := mul_le_mul_of_nonneg_right hi sp.le
  rw [neg_mul,one_div_mul_cancel sp.ne'] at h₀
  rw [one_div_mul_cancel sp.ne'] at h₁
  simp only [Fits,widen,Int.cast_sub,Int.cast_one,Int.cast_add]
  constructor <;> linarith only [hx.1,hx.2,h₀,h₁]

def momentPoint (n : ℕ) (j : ℤ) : Box :=
  widen (horner (fun i => recipNat (i.factorial*(n+i+1))) (exactInt (-j)) 24 0)

theorem momentPoint_fits (n : ℕ) {j : ℤ} (hl : 0 ≤ unscale j) (hh : unscale j ≤ 3) :
    Fits (momentPoint n j) (TwoRate.unitMoment n (unscale j)) := by
  have c (i : ℕ) := recipNat_fits (Nat.mul_pos (Nat.factorial_pos i) (Nat.zero_lt_succ (n+i)))
  have arg : Fits (exactInt (-j)) (-unscale j) := by simpa [unscale,neg_div] using exactInt_fits (-j)
  have pol := horner_fits c arg 24 0
  have hpol : Fits (horner (fun i => recipNat (i.factorial*(n+i+1))) (exactInt (-j)) 24 0)
      (TwoRate.momentPolynomial n 24 (unscale j)) := by
    simpa only [TwoRate.momentPolynomial,Nat.zero_add,Nat.cast_mul,div_eq_mul_inv,mul_comm,mul_one,one_mul,
      Nat.succ_eq_add_one] using pol
  apply widen_fits hpol
  exact (TwoRate.moment_error n 24 hl hh).trans (by norm_num [scale,Nat.factorial])

def moment (n : ℕ) (I : Box) : Box := ⟨(momentPoint n I.hi).lo,(momentPoint n I.lo).hi⟩

theorem endpoints {I x} (h : Fits I x) : unscale I.lo ≤ x ∧ x ≤ unscale I.hi := by
  exact ⟨(div_le_iff₀ sp).mpr h.1,(le_div_iff₀ sp).mpr h.2⟩

theorem moment_fits (n : ℕ) {I x} (h : Fits I x) (hl : 0 ≤ I.lo) (hh : I.hi ≤ 3*scale) :
    Fits (moment n I) (TwoRate.unitMoment n x) := by
  obtain ⟨h₁,h₂⟩ := endpoints h
  have l : 0 ≤ unscale I.lo := div_nonneg (by exact_mod_cast hl) sp.le
  have r : unscale I.hi ≤ 3 := (div_le_iff₀ sp).mpr (by exact_mod_cast hh)
  exact ⟨(momentPoint_fits n (l.trans (h₁.trans h₂)) r).1.trans
    (mul_le_mul_of_nonneg_right (TwoRate.moment_antitone n h₂) sp.le),
    (mul_le_mul_of_nonneg_right (TwoRate.moment_antitone n h₁) sp.le).trans
      (momentPoint_fits n l ((h₁.trans h₂).trans r)).2⟩

def divide16 (j : ℤ) : Box := ⟨j/16,ceild j 16⟩
def square4 (I : Box) := let a := mul I I; let b := mul a a; let c := mul b b; mul c c
def expNegative (j : ℤ) : Box :=
  square4 (widen (horner (fun i => recipNat i.factorial) (divide16 j) 16 0))

theorem expNegative_fits {j : ℤ} (hl : -(16*scale) ≤ j) (hh : j ≤ 0) :
    Fits (expNegative j) (exp (unscale j)) := by
  let v := unscale j/16
  have hv : v*(scale:ℝ)*16=j := by dsimp [v,unscale]; field_simp [sp.ne']
  have hdiv : Fits (divide16 j) v := ⟨round_down (by decide : (0:ℤ)<16) (by exact_mod_cast hv.ge),
    round_up (by decide : (0:ℤ)<16) (by exact_mod_cast hv.le)⟩
  have p := horner_fits (fun i => recipNat_fits (Nat.factorial_pos i)) hdiv 16 0
  have hpol : Fits (horner (fun i => recipNat i.factorial) (divide16 j) 16 0) (TwoRate.expPolynomial 16 v) := by
    simpa only [TwoRate.expPolynomial,Nat.zero_add,div_eq_mul_inv,mul_comm,mul_one,one_mul] using p
  have h₀ : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) sp.le) (by norm_num)
  have h₁ : -1 ≤ v := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    apply (le_div_iff₀ sp).mpr
    simpa using (show -(16*(scale:ℝ)) ≤ j by exact_mod_cast hl)
  have hmag : |v| ≤ 1 := abs_le.mpr ⟨h₁,h₀.trans zero_le_one⟩
  have her : |exp v-TwoRate.expPolynomial 16 v| ≤ 1/(scale:ℝ) :=
    (TwoRate.negative_exp_remainder 16 h₀).trans
      ((div_le_div_of_nonneg_right (show |v|^17 ≤ 1 from pow_le_one₀ (abs_nonneg _) hmag) (by positivity)).trans
        (by norm_num [scale,Nat.factorial]))
  have h := widen_fits hpol her
  have h₂ := mul_fits h h
  have h₄ := mul_fits h₂ h₂
  have h₈ := mul_fits h₄ h₄
  convert mul_fits h₈ h₈ using 1
  · rfl
  simp only [← exp_add]; congr 1; dsimp [v]; ring

def expPoint (j : ℤ) : Box := if j ≤ 0 then expNegative j else inv (expNegative (-j))
def expPointOK (j : ℤ) : Bool := decide (-(16*scale) ≤ j ∧ j ≤ 16*scale) &&
  (decide (j ≤ 0) || decide (0 < (expNegative (-j)).lo))

theorem expPoint_fits {j : ℤ} (h : expPointOK j = true) : Fits (expPoint j) (exp (unscale j)) := by
  simp only [expPointOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  rw [expPoint]; split
  next hh => exact expNegative_fits h.1.1 hh
  next hh =>
    have f := expNegative_fits (j := -j) (by omega) (by omega)
    have hi := inv_fits f (h.2.resolve_left hh)
    simpa [unscale,neg_div,exp_neg] using hi

def exponential (I : Box) : Box := ⟨(expPoint I.lo).lo,(expPoint I.hi).hi⟩

theorem exponential_fits {I x} (h : Fits I x) (hl : expPointOK I.lo = true) (hh : expPointOK I.hi = true) :
    Fits (exponential I) (exp x) := by
  obtain ⟨h₁,h₂⟩ := endpoints h
  exact ⟨(expPoint_fits hl).1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₁) sp.le),
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₂) sp.le).trans (expPoint_fits hh).2⟩

#print axioms moment_fits
#print axioms exponential_fits

end OneSamplePricing.MarketCheck.Fixed
