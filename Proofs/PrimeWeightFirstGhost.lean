import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic
import Proofs.WittProductAndGhostLaws

set_option maxHeartbeats 2000000

namespace PrimeGhostLocal
open PowerSeries
noncomputable def linearFactor (a : Complex) : Polynomial Complex := 1 - Polynomial.C a * Polynomial.X
noncomputable def teich (a : Complex) : PowerSeries Complex := Polynomial.toPowerSeries (linearFactor a)
noncomputable def ghost (r : Nat) (F : PowerSeries Complex) : Complex :=
  PowerSeries.coeff r (-PowerSeries.X * PowerSeries.derivative F * PowerSeries.invOfUnit F 1)
noncomputable def expLinear (a : Complex) : PowerSeries Complex :=
  PowerSeries.rescale (-a) (PowerSeries.exp Complex)
noncomputable def ene (F G : PowerSeries Complex) : PowerSeries Complex :=
  let exponent : PowerSeries Complex := PowerSeries.mk (fun r =>
    match r with
    | 0 => 0
    | n + 1 => -(ghost (n + 1) F * ghost (n + 1) G) / ((n + 1 : Nat) : Complex))
  PowerSeries.subst (S := Complex) exponent (PowerSeries.exp Complex)
noncomputable def epsilon1 := expLinear 1
noncomputable def B (p : Nat.Primes) := teich ((p.val : Complex)⁻¹)
noncomputable def logPrime (p : Nat.Primes) : Complex := (Real.log (p.val : Real) : Complex)
noncomputable def weight (z : Complex) (p : Nat.Primes) : Complex :=
  logPrime p / Complex.cpow (p.val : Complex) (1 + z)
noncomputable def D (z : Complex) : Complex := tsum (weight z)
noncomputable def primePower (z : Complex) (p : Nat.Primes) := Complex.cpow (p.val : Complex) (-z)
noncomputable def projected (z : Complex) (p : Nat.Primes) :=
  ene (ene (B p) epsilon1) (teich (logPrime p * primePower z p))
end PrimeGhostLocal

namespace PrimeGhostLocal
open PowerSeries
noncomputable section

theorem teich_eq_elem (a : Complex) : teich a = EnePair.elem 1 a := by
  simp [teich,linearFactor,EnePair.elem]

theorem ghost_teich (a : Complex) (r : Nat) (hr : 0<r) : ghost r (teich a)=a^r := by
  rw [teich_eq_elem]
  change EnePair.ghost r (EnePair.elem 1 a)=a^r
  rw [EnePair.ghost_elem_pos 1 r (by decide) hr]
  simp

theorem constantCoeff_expLinear (a : Complex) : constantCoeff (expLinear a)=1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [expLinear,coeff_exp]

theorem derivative_expLinear (a : Complex) :
    derivative (expLinear a) = C (-a)*expLinear a := by
  ext n
  unfold expLinear
  rw [coeff_derivative,coeff_rescale,coeff_C_mul,coeff_rescale,pow_succ]
  have h := congrArg (coeff n) (derivative_exp Complex)
  rw [coeff_derivative] at h
  rw [← h]
  ring

theorem ghostSeries_expLinear (a : Complex) :
    -X * derivative (expLinear a) * invOfUnit (expLinear a) 1 = C a * X := by
  rw [derivative_expLinear]
  calc
    _ = (-X * C (-a)) * (expLinear a * invOfUnit (expLinear a) 1) := by ring
    _ = C a * X := by rw [mul_invOfUnit _ _ (by simpa using constantCoeff_expLinear a),mul_one]; simp; ring

theorem ghost_expLinear (a : Complex) (r : Nat) (_hr : 0<r) :
    ghost r (expLinear a) = if r=1 then a else 0 := by
  unfold ghost
  rw [ghostSeries_expLinear,coeff_C_mul,coeff_X]
  split <;> simp

theorem coefficient1_expLinear (a : Complex) : coeff 1 (expLinear a) = -a := by
  simp [expLinear,coeff_exp]

end
end PrimeGhostLocal

namespace PrimeGhostLocal
open PowerSeries

theorem ene_of_first_only (F G : PowerSeries Complex) (a : Complex)
    (hone : ghost 1 F * ghost 1 G = a)
    (hrest : ∀ r : Nat, 1 < r → ghost r F * ghost r G = 0) :
    ene F G = expLinear a := by
  unfold ene expLinear
  let E : PowerSeries Complex := PowerSeries.mk (fun r =>
    match r with
    | 0 => 0
    | n + 1 => -(ghost (n + 1) F * ghost (n + 1) G) / ((n + 1 : Nat) : Complex))
  change PowerSeries.subst E (PowerSeries.exp Complex) = _
  have hE : E = PowerSeries.C (-a) * PowerSeries.X := by
    ext r
    rw [show PowerSeries.coeff r E = _ from PowerSeries.coeff_mk _ _,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    cases r with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simpa [hone]
      | succ r =>
        have hh := hrest (r+1+1) (by omega)
        simp [hh]
  rw [hE, ← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst]

theorem ene_teich_exp (a b : Complex)
    (ht : ∀ r : Nat, 0 < r → ghost r (teich a) = a^r)
    (he : ∀ r : Nat, 0 < r → ghost r (expLinear b) = if r=1 then b else 0) :
    ene (teich a) (expLinear b) = expLinear (a*b) := by
  apply ene_of_first_only
  · simp [ht 1 (by decide),he 1 (by decide)]
  · intro r hr
    rw [he r (by omega),if_neg (by omega),mul_zero]

theorem ene_exp_teich (a b : Complex)
    (he : ∀ r : Nat, 0 < r → ghost r (expLinear a) = if r=1 then a else 0)
    (ht : ∀ r : Nat, 0 < r → ghost r (teich b) = b^r) :
    ene (expLinear a) (teich b) = expLinear (a*b) := by
  apply ene_of_first_only
  · simp [ht 1 (by decide),he 1 (by decide)]
  · intro r hr
    rw [he r (by omega),if_neg (by omega),zero_mul]

theorem expLinear_zero : expLinear 0 = 1 := by
  simp [expLinear,PowerSeries.rescale_zero_apply,PowerSeries.constantCoeff_exp]

theorem expLinear_add (a b : Complex) : expLinear a * expLinear b = expLinear (a+b) := by
  simp only [expLinear]
  rw [PowerSeries.exp_mul_exp_eq_exp_add,show -a + -b = -(a+b) by ring]

theorem expLinear_prod {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    (∏ i ∈ s, expLinear (a i)) = expLinear (∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expLinear_zero]
  | insert i s hi ih => simp [Finset.prod_insert hi,Finset.sum_insert hi,ih,expLinear_add]

end PrimeGhostLocal


namespace PrimeGhostLocal
open Complex
theorem prime_ne_zero (p : Nat.Primes) : (p.val : Complex) ≠ 0 := by
  exact_mod_cast p.property.ne_zero

theorem inv_mul_primePower (z : Complex) (p : Nat.Primes) :
    (p.val : Complex)⁻¹ * primePower z p = (Complex.cpow (p.val : Complex) (1+z))⁻¹ := by
  let q : ℂ := p.val
  have hq : q≠0 := prime_ne_zero p
  change q⁻¹ * q ^ (-z) = (q ^ (1+z))⁻¹
  rw [← Complex.cpow_neg_one q, ← Complex.cpow_add _ _ hq,← Complex.cpow_neg]
  congr 1
  ring

theorem inv_pow_ghost (p : Nat.Primes) (r : Nat) :
    ((p.val : Complex)⁻¹)^r = Complex.cpow (p.val : Complex) (-(r : Complex)) := by
  let q : ℂ := p.val
  change q⁻¹ ^ r = q ^ (-(r : ℂ))
  rw [Complex.cpow_neg,Complex.cpow_natCast,inv_pow]

theorem euler (z : Complex) (hz : 0<z.re) :
    HasProd (fun p : Nat.Primes => Polynomial.eval (primePower z p) (linearFactor ((p.val : Complex)⁻¹)))
      (riemannZeta (1+z))⁻¹ := by
  have hs : 1<(1+z).re := by simp [Complex.add_re,Complex.one_re,hz]
  have hprod := (riemannZeta_eulerProduct_hasProd hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  apply hprod.congr_fun
  intro p
  simp only [inv_inv,linearFactor,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  rw [inv_mul_primePower]
  change 1-((p.val : ℂ) ^ (1+z))⁻¹=1-((p.val : ℂ) ^ (-(1+z)))
  rw [Complex.cpow_neg]

theorem summable_norm_weight (z : Complex) (hz : 0<z.re) :
    Summable (fun p : Nat.Primes => ‖weight z p‖) := by
  have hs : 1<(1+z).re := by simp [Complex.add_re,Complex.one_re,hz]
  have hf := LSeriesSummable_logMul_of_lt_re
    (f := (1 : Nat → Complex)) (s := 1+z)
    (show LSeries.abscissaOfAbsConv (1 : Nat → Complex) < (1+z).re by
      rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  rw [LSeriesSummable,← summable_norm_iff] at hf
  have hprime := hf.comp_injective (f := fun n => ‖LSeries.term (LSeries.logMul (1 : Nat → Complex)) (1+z) n‖)
    (i := (fun p : Nat.Primes => p.val)) Subtype.coe_injective
  refine hprime.congr ?_
  intro p
  simp [Function.comp_def,weight,logPrime,LSeries.term_of_ne_zero p.property.ne_zero,LSeries.logMul,
    Complex.natCast_log]

end PrimeGhostLocal
namespace PrimeGhostLocal
theorem summable_norm_weight_direct (z : Complex) (hz : 0<z.re) :
    Summable (fun p : Nat.Primes => ‖weight z p‖) := by
  let δ := z.re/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hs : δ-(1+z.re)< -1 := by dsimp [δ]; linarith
  have hsum : Summable (fun n : Nat => (n : Real)^(δ-(1+z.re))/δ) :=
    ((Real.summable_nat_rpow.mpr hs).div_const δ)
  have hprime := hsum.comp_injective (i := (fun p : Nat.Primes => p.val)) Subtype.coe_injective
  refine hprime.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro p
  have hp : (0 : Real)<p.val := by exact_mod_cast p.property.pos
  have hlog : ‖logPrime p‖ ≤ (p.val : Real)^δ/δ := by
    unfold logPrime
    rw [Complex.natCast_log]
    exact Complex.norm_log_natCast_le_rpow_div p.val hδ
  change ‖logPrime p / (p.val : ℂ) ^ (1+z)‖ ≤ _
  rw [norm_div,Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.add_re,Complex.one_re]
  calc
    _ ≤ ((p.val : Real)^δ/δ)/(p.val : Real)^(1+z.re) :=
      div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hp.le _)
    _ = ((p.val : Real)^(δ-(1+z.re)))/δ := by
      rw [Real.rpow_sub hp,div_right_comm]
end PrimeGhostLocal


namespace PrimeGhostLocal
open PowerSeries Filter Topology
open scoped BigOperators
theorem expLinear_finset {ι : Type*} (f : ι → Complex) (s : Finset ι) :
    (∏ i ∈ s,expLinear (f i))=expLinear (∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expLinear_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,expLinear_add]

theorem expLinear_coeff (a : Complex) (n : Nat) :
    PowerSeries.coeff n (expLinear a) = (-a)^n * algebraMap ℚ Complex (1 / (n.factorial : ℚ)) := by
  simp [expLinear,PowerSeries.coeff_exp]

theorem expLinear_coeff_one (a : Complex) : PowerSeries.coeff 1 (expLinear a) = -a := by
  simp [expLinear_coeff]

theorem expLinear_coeff_continuous (n : Nat) :
    Continuous (fun a : Complex => PowerSeries.coeff n (expLinear a)) := by
  simp only [expLinear_coeff]
  fun_prop

theorem exp_hasProd {ι : Type*} {f : ι → Complex} {a : Complex} (h : HasSum f a) :
    letI : TopologicalSpace (PowerSeries Complex):=PowerSeries.WithPiTopology.instTopologicalSpace Complex
    HasProd (fun i => expLinear (f i)) (expLinear a) := by
  letI : TopologicalSpace (PowerSeries Complex):=PowerSeries.WithPiTopology.instTopologicalSpace Complex
  change Tendsto (fun s : Finset ι => ∏ i ∈ s,expLinear (f i)) atTop (𝓝 (expLinear a))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [expLinear_finset]
  exact (expLinear_coeff_continuous n).continuousAt.tendsto.comp h

theorem exp_coeff_summable {ι : Type*} {f : ι → Complex} (hf : Summable fun i => ‖f i‖) :
    Summable (fun i => ‖PowerSeries.coeff 1 (expLinear (f i))‖) := by
  simpa [expLinear_coeff_one] using hf

end PrimeGhostLocal

namespace PrimeGhostLocal
open PowerSeries
theorem prime_ghost (p : Nat.Primes) (r : Nat) (hr : 0<r) :
    ghost r (B p) = Complex.cpow (p.val : Complex) (-(r : Complex)) := by
  exact (ghost_teich _ r hr).trans (inv_pow_ghost p r)
theorem masked_prime (p : Nat.Primes) : ene (B p) epsilon1 = expLinear ((p.val : Complex)⁻¹) := by
  unfold B epsilon1
  simpa using ene_teich_exp ((p.val : Complex)⁻¹) 1 (ghost_teich _) (ghost_expLinear _)
theorem projected_exp (z : Complex) (p : Nat.Primes) :
    projected z p = expLinear (weight z p) := by
  unfold projected
  rw [masked_prime, ene_exp_teich _ _ (ghost_expLinear _) (ghost_teich _)]
  congr 1
  unfold weight
  rw [← mul_assoc, mul_comm ((p.val : Complex)⁻¹) (logPrime p), mul_assoc, inv_mul_primePower, div_eq_mul_inv]
theorem projected_ghost (z : Complex) (p : Nat.Primes) :
    logPrime p * ghost 1 (ene (ene (B p) epsilon1) (teich (primePower z p))) = weight z p := by
  rw [masked_prime, ene_exp_teich _ _ (ghost_expLinear _) (ghost_teich _), ghost_expLinear _ _ (by decide)]
  simp [inv_mul_primePower,weight,div_eq_mul_inv]
theorem whole (z : Complex) (hz : 0<z.re) :
    letI : TopologicalSpace (PowerSeries Complex) := PowerSeries.WithPiTopology.instTopologicalSpace Complex
    HasProd (fun p : Nat.Primes => Polynomial.eval (primePower z p) (linearFactor ((p.val : Complex)⁻¹))) (riemannZeta (1+z))⁻¹ ∧
    HasSum (weight z) (D z) ∧
    HasSum (fun p : Nat.Primes => logPrime p * ghost 1 (ene (ene (B p) epsilon1) (teich (primePower z p)))) (D z) ∧
    Summable (fun p : Nat.Primes => ‖PowerSeries.coeff 1 (projected z p)‖) ∧
    HasProd (projected z) (expLinear (D z)) := by
  letI : TopologicalSpace (PowerSeries Complex) := PowerSeries.WithPiTopology.instTopologicalSpace Complex
  have hn := summable_norm_weight_direct z hz
  have hsum : HasSum (weight z) (D z) := hn.of_norm.hasSum
  refine ⟨euler z hz,hsum,?_,?_,?_⟩
  · exact hsum.congr_fun (fun p => projected_ghost z p)
  · simpa only [projected_exp] using exp_coeff_summable hn
  · have h := exp_hasProd hsum
    exact h.congr_fun (fun p => projected_exp z p)
end PrimeGhostLocal

/- Source §3.2, equations (3.1), (3.2), https://hexagonmath.org/pdf/2612.02867v1#page=9, paper.tex lines 683–710. The formal first ghost calculation uses the already checked local EnePair.ghost_elem_pos at i=1 supplied transitively by Proofs.WittProductAndGhostLaws, and a direct formal derivative computation for expLinear. Absolute convergence follows the source via Real.summable_nat_rpow and Complex.norm_log_natCast_le_rpow_div, and the coefficientwise product by finite formal exponential addition followed by continuous coefficients. Pinned Mathlib repository https://github.com/leanprover-community/mathlib4 revision 6174942a3eb82a0cae809731eeda21bf09eece8c Apache-2.0. No mathematical source defect found. Actual archived author-cited OpenAI files inspected and locally Git-blob verified: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean (blob ddf062910c7a23d029ef8c76e172d69ebbb83e6c) HasResidues and PrimeAnalytic separate weighted sums from analytic continuation; https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Zeta.lean (blob d31ee98cffec339b3be00da2bafb9472408ba33a) zeta_hasResidues handles degree-one places, not this formal ghost identity. Their shift and weight convention differ (Dirichlet includes (p-1)/p^2 log p); relevant only as normalization/interface design inspiration. No such theorem imported or assumed. -/


theorem PrimeWeightFirstGhost : (
letI : TopologicalSpace (PowerSeries Complex) :=
  PowerSeries.WithPiTopology.instTopologicalSpace Complex
let linearFactor (a : Complex) : Polynomial Complex :=
  1 - Polynomial.C a * Polynomial.X
let teich (a : Complex) : PowerSeries Complex :=
  Polynomial.toPowerSeries (linearFactor a)
let ghost (r : Nat) (F : PowerSeries Complex) : Complex :=
  PowerSeries.coeff r
    (-PowerSeries.X * PowerSeries.derivative F * PowerSeries.invOfUnit F 1)
let expLinear (a : Complex) : PowerSeries Complex :=
  PowerSeries.rescale (-a) (PowerSeries.exp Complex)
let ene (F G : PowerSeries Complex) : PowerSeries Complex :=
  let exponent : PowerSeries Complex := PowerSeries.mk (fun r =>
    match r with
    | 0 => 0
    | n + 1 => -(ghost (n + 1) F * ghost (n + 1) G) / ((n + 1 : Nat) : Complex))
  PowerSeries.subst (S := Complex) exponent (PowerSeries.exp Complex)
let epsilon1 := expLinear 1
let B (p : Nat.Primes) := teich ((p.val : Complex)⁻¹)
let logPrime (p : Nat.Primes) : Complex := (Real.log (p.val : Real) : Complex)
let weight (z : Complex) (p : Nat.Primes) : Complex :=
  logPrime p / Complex.cpow (p.val : Complex) (1 + z)
let D (z : Complex) : Complex := tsum (weight z)
(∀ (p : Nat.Primes) (r : Nat), 0 < r →
  ghost r (B p) = Complex.cpow (p.val : Complex) (-(r : Complex))) ∧
(∀ p : Nat.Primes, ene (B p) epsilon1 = expLinear ((p.val : Complex)⁻¹)) ∧
(∀ z : Complex, 0 < Complex.re z →
  let primePower (p : Nat.Primes) := Complex.cpow (p.val : Complex) (-z)
  let projected (p : Nat.Primes) :=
    ene (ene (B p) epsilon1) (teich (logPrime p * primePower p))
  HasProd
    (fun p : Nat.Primes => Polynomial.eval (primePower p) (linearFactor ((p.val : Complex)⁻¹)))
    (riemannZeta (1 + z))⁻¹ ∧
  HasSum (weight z) (D z) ∧
  HasSum
    (fun p : Nat.Primes =>
      logPrime p * ghost 1 (ene (ene (B p) epsilon1) (teich (primePower p))))
    (D z) ∧
  Summable (fun p : Nat.Primes => Norm.norm (PowerSeries.coeff 1 (projected p))) ∧
  HasProd projected (expLinear (D z))) ∧
(∀ z : Complex,
  Complex.re (1 + z) = (1 / 2 : Real) ↔ Complex.re z = -(1 / 2 : Real))
) :=
(by
  change (∀ (p : Nat.Primes) (r : Nat), 0<r → PrimeGhostLocal.ghost r (PrimeGhostLocal.B p)=Complex.cpow (p.val : Complex) (-(r : Complex))) ∧
    (∀ p, PrimeGhostLocal.ene (PrimeGhostLocal.B p) PrimeGhostLocal.epsilon1=PrimeGhostLocal.expLinear ((p.val : Complex)⁻¹)) ∧ _ ∧ _
  exact ⟨PrimeGhostLocal.prime_ghost,PrimeGhostLocal.masked_prime,PrimeGhostLocal.whole,fun z => by simp only [Complex.add_re,Complex.one_re]; constructor <;> intro h <;> linarith⟩)
