import LeanCert.Validity.Krawczyk
import LeanCert.Engine.RootFinding.Krawczyk

namespace OneSamplePricing.StationaryCertificate

open LeanCert.Core LeanCert.Engine LeanCert.Validity

def addE : Expr → Expr → Expr
  | .const q, .const r => .const (q+r)
  | .const q, x => if q=0 then x else .add (.const q) x
  | x, .const q => if q=0 then x else .add x (.const q)
  | x,y => .add x y

def mulE : Expr → Expr → Expr
  | .const q, .const r => .const (q*r)
  | .const q, x => if q=0 then .const 0 else if q=1 then x else .mul (.const q) x
  | x, .const q => if q=0 then .const 0 else if q=1 then x else .mul x (.const q)
  | x,y => .mul x y

def negE : Expr → Expr
  | .const q => .const (-q)
  | .neg x => x
  | x => .neg x

structure Jet where
  v : Expr
  der : Fin 3 → Expr

def cn (q : ℚ) : Jet := ⟨.const q, fun _ => .const 0⟩
instance : Add Jet := ⟨fun x y => ⟨addE x.v y.v, fun i => addE (x.der i) (y.der i)⟩⟩
instance : Neg Jet := ⟨fun x => ⟨negE x.v, fun i => negE (x.der i)⟩⟩
instance : Sub Jet := ⟨fun x y => x+(-y)⟩
instance : Mul Jet := ⟨fun x y => ⟨mulE x.v y.v,
  fun i => addE (mulE (x.der i) y.v) (mulE x.v (y.der i))⟩⟩
def expJ (x : Jet) : Jet := ⟨.exp x.v, fun i => mulE (.exp x.v) (x.der i)⟩
def coord (i : Fin 3) : Jet := ⟨.var i.val, fun j => .const (if i=j then 1 else 0)⟩

/-- Four globally smooth equations. The extra coordinate c clears 1/a in
the exponential. N/D is the two-rate ratio along a*c=1. -/
def numeratorDenominator : Jet × Jet :=
  let a := coord 0
  let k := coord 1
  let b := coord 2
  let c : Jet := ⟨.var 3, ![negE (mulE (.var 3) (.var 3)), .const 0, .const 0]⟩
  let one := cn 1
  let d := one+a
  let v := b+a*k
  let D := k*d*d*b*v*v
  let N := a*b*v*v*(expJ k-(one+d*k)*expJ (-a*k)) +
    a*expJ (-a*k)*k*d*d*b*b*(v+one) +
    a*expJ (-k-b*(c-one))*k*(c*d*b*v*v+v*v-d*d*b*b*(c*v+one))
  (N,D)

def system : Fin 4 → Expr :=
  let (N,D) := numeratorDenominator
  let score (i : Fin 3) := addE (mulE D.v (N.der i)) (negE (mulE N.v (D.der i)))
  ![score 0, score 1, score 2, addE (mulE (.var 0) (.var 3)) (.const (-1))]

def ratioExpression := Expr.div numeratorDenominator.1.v numeratorDenominator.2.v

def center : Fin 4 → ℚ := ![0.76315941445533285452,0.79581955948621351923,
  1.77184847860227204984,1.31034221822933332430]

def box (i : Fin 4) : IntervalRat :=
  ⟨center i-1/10^16,center i+1/10^16,by linarith⟩

def cert : KrawczykCert 4 where
  center := center
  preconditioner := !![
    -0.001033443855,0.000627577727,-0.002694279389,0.342231200820;
    0.000627577727,0.004175799484,-0.000098663676,0.732536839027;
    -0.002694279389,-0.000098663676,0.049924169055,-2.977177935434;
    0.001774419718,-0.001077548905,0.004626068897,0.722732365902]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem isolated_score_root : ∃! x, FinBoxMem x box ∧ SystemZero system x := by
  apply verify_unique_system_root system box cert {taylorDepth := 25}
  decide +kernel

#print axioms isolated_score_root

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem boxed_ratio {x : Fin 4 → ℝ} (hx : FinBoxMem x box) :
    ((0.6472162110264 : ℚ) : ℝ) < evalFin ratioExpression x ∧
      evalFin ratioExpression x < ((0.6472162110266 : ℚ) : ℝ) := by
  let cfg : EvalConfig := {taylorDepth := 25}
  let enclosure (e : Expr) := LeanCert.Internal.Rational.evalTotalCore e (finBoxEnv box) cfg
  have hN : ADSupported numeratorDenominator.1.v :=
    (Expr.checkADSupported_eq_true_iff _).mp (by decide +kernel)
  have hD : ADSupported numeratorDenominator.2.v :=
    (Expr.checkADSupported_eq_true_iff _).mp (by decide +kernel)
  have mem (e : Expr) (he : ADSupported e) : evalFin e x ∈ enclosure e :=
    evalIntervalCore_correct _ he.toCore _ _ (finEnv_mem_finBoxEnv hx) cfg
      (LeanCert.Engine.ADSupported.domainValid he _ cfg)
  let N := numeratorDenominator.1.v
  let D := numeratorDenominator.2.v
  have hn := mem N hN
  have hd := mem D hD
  have pos : 0 < (enclosure D).lo := by decide +kernel
  have lo : (0.6472162110264 : ℚ) * (enclosure D).hi < (enclosure N).lo := by decide +kernel
  have hi : (enclosure N).hi < (0.6472162110266 : ℚ)*(enclosure D).lo := by decide +kernel
  have hpos : 0 < evalFin D x := lt_of_lt_of_le (by exact_mod_cast pos) hd.1
  change _ < evalFin N x / evalFin D x ∧ evalFin N x / evalFin D x < _
  constructor
  · apply (lt_div_iff₀ hpos).mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
      (lt_of_lt_of_le (by exact_mod_cast lo) hn.1)
  · apply (div_lt_iff₀ hpos).mpr
    exact lt_of_le_of_lt hn.2 (lt_of_lt_of_le (by exact_mod_cast hi)
      (mul_le_mul_of_nonneg_left hd.1 (by norm_num)))

#print axioms boxed_ratio

end OneSamplePricing.StationaryCertificate
