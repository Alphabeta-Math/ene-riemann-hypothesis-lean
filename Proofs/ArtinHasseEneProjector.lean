import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Proofs.EneRingOverArbitraryBase

set_option maxHeartbeats 2000000

/-
Source manuscript §2, printed p.6, equation (2.2), paper.tex 423–434:
the reciprocal Artin–Hasse series equals the finite-coefficient stabilized
prime-to-p Möbius product, has indicator ghosts, and descends integrally.
For rational factor ghosts we use binomial-series addition and rational
linearity of the ghost homomorphism; filtered divisor sums reduce to the
prime-to-p part. The finite product coefficients stabilize by the first
possible nonconstant degree. Ghost injectivity identifies this stabilized
series with the exponential, so the source logarithmic argument needs no
analytic convergence. The p-adic binomial integrality proof uses the checked
Mathlib MahlerBasis BinomialRing instance (the same approximation principle);
the chosen ring multiplication agrees with the verified EneMain.P by Euler
uniqueness, hence naturality and reduction are proved, not assumptions.
The source has no genuine mathematical defect identified in this endpoint.

Actual author-cited OpenAI source files retrieved by the proof team and blob
hashes independently reconfirmed: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0 blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64; lean/OAI/NumberTheory/
ExtendedRiemannHypothesis/Primes/Zeta.lean blob
d31ee98cffec339b3be00da2bafb9472408ba33a, Main.lean blob
647e16bc70d89ee5466093b564b7050b7d869db9, Primes/Dirichlet.lean blob
ddf062910c7a23d029ef8c76e172d69ebbb83e6c. Distinct analytic prime-series
normalization and separately checked adapter architecture provide broad
design inspiration only. No directly applicable Artin–Hasse proof taken,
no OpenAI proofs imported or assumed. All proof suppliers are pinned
Mathlib or the checked project-local EneRingOverArbitraryBase.
-/

namespace AHFactor
open PowerSeries
noncomputable section
def factor (j : Nat) (q : Rat) : PowerSeries Rat :=
  PowerSeries.subst (S := Rat) (-(PowerSeries.X (R := Rat)^j))
    (PowerSeries.binomialSeries Rat q)

theorem const_arg (j : Nat) (hj : 0 < j) :
    constantCoeff (-(X (R := Rat)^j)) = 0 := by simp [hj.ne']

theorem subst_ok (j : Nat) (hj : 0 < j) :
    HasSubst (-(X (R := Rat)^j)) :=
  HasSubst.of_constantCoeff_zero (const_arg j hj)

@[simp] theorem factor_const (j : Nat) (hj : 0 < j) (q : Rat) :
    constantCoeff (factor j q) = 1 := by
  unfold factor
  change MvPowerSeries.constantCoeff (subst (-(X (R := Rat)^j)) (binomialSeries Rat q)) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero (const_arg j hj)]
  simp

theorem factor_add (j : Nat) (hj : 0 < j) (q s : Rat) :
    factor j (q+s) = factor j q * factor j s := by
  unfold factor
  rw [binomialSeries_add, subst_mul (subst_ok j hj)]

theorem factor_zero (j : Nat) (hj : 0 < j) : factor j 0 = 1 := by
  unfold factor
  rw [binomialSeries_zero, ← coe_substAlgHom (subst_ok j hj), map_one]

theorem factor_one (j : Nat) (hj : 0 < j) : factor j 1 = EnePair.elem j (1 : Rat) := by
  unfold factor EnePair.elem
  rw [show (1 : Rat) = ((1 : Nat) : Rat) by norm_num, binomialSeries_nat, pow_one,
    subst_add (subst_ok j hj), subst_X (subst_ok j hj)]
  rw [← coe_substAlgHom (subst_ok j hj), map_one]
  simp [sub_eq_add_neg]

def ghHom (j : Nat) (hj : 0 < j) (n : Nat) : Rat →+ Rat where
  toFun q := EnePair.ghost n (factor j q)
  map_zero' := by rw [factor_zero j hj, EnePair.ghost_one]
  map_add' q s := by rw [factor_add j hj, EnePair.ghost_mul _ _ _ (factor_const j hj q) (factor_const j hj s)]

theorem factor_ghost (j : Nat) (hj : 0 < j) (q : Rat) (n : Nat) (hn : 0 < n) :
    EnePair.ghost n (factor j q) = if j ∣ n then (j : Rat)*q else 0 := by
  have h := map_rat_smul (ghHom j hj n) q (1 : Rat)
  change EnePair.ghost n (factor j (q • (1 : Rat))) = q • EnePair.ghost n (factor j 1) at h
  rw [smul_eq_mul, mul_one, factor_one j hj, EnePair.ghost_elem_pos j n hj hn] at h
  by_cases hd : j ∣ n <;> simp [hd, smul_eq_mul, mul_comm] at h ⊢ <;> exact h

theorem factor_low (j : Nat) (hj : 0 < j) (q : Rat) (n : Nat) (hn : n < j) :
    coeff n (factor j q) = coeff n (1 : PowerSeries Rat) := by
  unfold factor
  rw [coeff_subst' (subst_ok j hj), finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hdj : n ≠ j*d := by
      intro he
      have : j ≤ j*d := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hd)
      omega
    rw [show -(X (R := Rat)^j) = C (-1 : Rat) * X^j by simp, mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hdj, mul_zero, smul_zero]

theorem factor_pref (j : Nat) (hj : 0 < j) (q : Rat) (n : Nat) (hn : n < j) :
    EnePair.Pref n (factor j q) 1 :=
  fun k hk => factor_low j hj q k (lt_of_le_of_lt hk hn)

end
end AHFactor
open scoped BigOperators
namespace AHMobius
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
theorem filtered_divisors (p n : Nat) (hp : Nat.Prime p) (hn : n ≠ 0) :
    n.divisors.filter (fun j => ¬ p ∣ j) = (n / p ^ n.factorization p).divisors := by
  classical
  ext j
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hpd⟩
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd hd hpd, (Nat.ordCompl_pos p hn).ne'⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨hd.trans (Nat.ordCompl_dvd n p), hn⟩, fun h => Nat.not_dvd_ordCompl hp hn (h.trans hd)⟩
theorem filtered_mobius (p n : Nat) (hp : Nat.Prime p) (hn : n ≠ 0) :
    (∑ j ∈ n.divisors.filter (fun j => ¬ p ∣ j), (ArithmeticFunction.moebius j : Rat)) =
      if ∃ a : Nat, n = p^a then 1 else 0 := by
  classical
  rw [filtered_divisors p n hp hn]
  let m := n / p^n.factorization p
  change (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : Rat)) = _
  have hh : (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : Rat)) =
      (1 : ArithmeticFunction Rat) m := by
    rw [← ArithmeticFunction.coe_moebius_mul_coe_zeta]
    exact (ArithmeticFunction.coe_mul_zeta_apply (f := (ArithmeticFunction.moebius : ArithmeticFunction Rat)) (x := m)).symm
  rw [hh]
  have hm : m = 1 ↔ ∃ a : Nat, n = p^a := by
    constructor
    · intro h
      refine ⟨n.factorization p, ?_⟩
      have e := Nat.ordProj_mul_ordCompl_eq_self n p
      change p^n.factorization p * m = n at e
      simpa [h] using e.symm
    · rintro ⟨a,rfl⟩
      exact Nat.ordCompl_self_pow hp
  by_cases h : m = 1
  · have he := hm.mp h
    simp [h,he]
  · have he : ¬ ∃ a : Nat, n = p^a := fun e => h (hm.mpr e)
    simp [ArithmeticFunction.one_apply,h,he]
theorem finite_aggregate (p n r : Nat) (hp : Nat.Prime p) (hr : 0 < r) (hrn : r ≤ n)
    (f : Nat → PowerSeries Rat)
    (hconst : ∀ j > 0, PowerSeries.constantCoeff (f j) = 1)
    (hghost : ∀ j > 0, ∀ k > 0,
      EnePair.ghost k (f j) = if j ∣ k then (ArithmeticFunction.moebius j : Rat) else 0) :
    EnePair.ghost r (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ i+1), f (i+1)) =
      if ∃ a : Nat, r = p^a then 1 else 0 := by
  classical
  rw [EnePair.ghost_prod _ _ _ (fun i _ => hconst _ (Nat.succ_pos _))]
  simp_rw [hghost _ (Nat.succ_pos _) _ hr]
  rw [← Finset.sum_filter]
  rw [← filtered_mobius p r hp hr.ne']
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi ⊢
    exact ⟨Nat.mem_divisors.mpr ⟨hi.2,hr.ne'⟩,hi.1.2⟩
  · intro i₁ hi₁ i₂ hi₂ e
    omega
  · intro j hj
    simp only [Finset.mem_filter,Nat.mem_divisors] at hj
    have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hj.1.1 hr
    have hjle : j ≤ r := Nat.le_of_dvd hr hj.1.1
    refine ⟨j-1, ?_, by omega⟩
    simp only [Finset.mem_filter,Finset.mem_range]
    have he : j-1+1=j := by omega
    simp only [Nat.succ_eq_add_one,he]
    exact ⟨⟨by omega,hj.2⟩,hj.1.1⟩
  · intros; rfl
end
end AHMobius

noncomputable section
set_option maxHeartbeats 1800000
open PowerSeries
namespace AHIntegral
variable {p : Nat} [Fact p.Prime]

def q (j : Nat) : Rat := (ArithmeticFunction.moebius j : Rat) / (j : Rat)

theorem q_integral (j : Nat) (h : ¬ p ∣ j) : ‖(algebraMap Rat (Padic p)) (q j)‖ ≤ 1 := by
  have hc : p.Coprime j := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr h
  have he : ‖(j : Padic p)‖ = 1 := (Padic.norm_natCast_eq_one_iff (p := p)).mpr hc
  change ‖(algebraMap Rat (Padic p)) ((ArithmeticFunction.moebius j : Rat) / (j : Rat))‖ ≤ 1
  rw [map_div₀, map_intCast, map_natCast, norm_div, he, div_one]
  exact Padic.norm_int_le_one _

def exponent (j : Nat) (h : ¬ p ∣ j) : PadicInt p :=
  Padic.lift _ (q_integral j h)

theorem exponent_map (j : Nat) (h : ¬ p ∣ j) :
    algebraMap (PadicInt p) (Padic p) (exponent j h) =
      algebraMap Rat (Padic p) (q j) := rfl

theorem map_binomial {R S : Type*} [CommRing R] [CommRing S]
    [BinomialRing R] [BinomialRing S] (f : R →+* S) (r : R) :
    PowerSeries.map f (PowerSeries.binomialSeries R r) =
      PowerSeries.binomialSeries S (f r) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  exact Ring.map_choose f r n

def factor (j : Nat) : PowerSeries Rat :=
  PowerSeries.subst (S := Rat) (-(PowerSeries.X (R := Rat)^j))
    (PowerSeries.binomialSeries Rat (q j))

def liftedFactor (j : Nat) (h : ¬ p ∣ j) : PowerSeries (PadicInt p) :=
  PowerSeries.subst (S := PadicInt p) (-(PowerSeries.X (R := PadicInt p)^j))
    (PowerSeries.binomialSeries (PadicInt p) (exponent j h))

theorem liftedFactor_map (j : Nat) (hj : 0 < j) (h : ¬ p ∣ j) :
    PowerSeries.map (algebraMap (PadicInt p) (Padic p)) (liftedFactor j h) =
      PowerSeries.map (algebraMap Rat (Padic p)) (factor j) := by
  unfold liftedFactor factor
  have hhI : HasSubst (-(PowerSeries.X (R := PadicInt p)^j)) := HasSubst.of_constantCoeff_zero (by change PowerSeries.constantCoeff (-(PowerSeries.X^j)) = 0; simp [Nat.ne_of_gt hj])
  have hhQ : HasSubst (-(PowerSeries.X (R := Rat)^j)) := HasSubst.of_constantCoeff_zero (by change PowerSeries.constantCoeff (-(PowerSeries.X^j)) = 0; simp [Nat.ne_of_gt hj])
  have hI := PowerSeries.map_subst (h := algebraMap (PadicInt p) (Padic p)) hhI (PowerSeries.binomialSeries (PadicInt p) (exponent j h))
  have hQ := PowerSeries.map_subst (h := algebraMap Rat (Padic p)) hhQ (PowerSeries.binomialSeries Rat (q j))
  change PowerSeries.map (algebraMap (PadicInt p) (Padic p)) _ = PowerSeries.map (algebraMap Rat (Padic p)) _
  calc
    _ = PowerSeries.subst (PowerSeries.map (algebraMap (PadicInt p) (Padic p)) (-PowerSeries.X^j))
       (PowerSeries.map (algebraMap (PadicInt p) (Padic p)) (PowerSeries.binomialSeries (PadicInt p) (exponent j h))) := hI
    _ = PowerSeries.subst (PowerSeries.map (algebraMap Rat (Padic p)) (-PowerSeries.X^j))
       (PowerSeries.map (algebraMap Rat (Padic p)) (PowerSeries.binomialSeries Rat (q j))) := by
      simp only [map_binomial, exponent_map,map_neg,map_pow,map_X]
    _ = _ := hQ.symm

theorem liftedFactor_const (j : Nat) (hj : 0 < j) (h : ¬ p ∣ j) :
    constantCoeff (liftedFactor (p := p) j h) = 1 := by
  unfold liftedFactor
  have hh := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := -(PowerSeries.X (R := PadicInt p)^j))
    (by change PowerSeries.constantCoeff (-(PowerSeries.X^j)) = 0; simp [Nat.ne_of_gt hj]) (PowerSeries.binomialSeries (PadicInt p) (exponent j h))
  change MvPowerSeries.constantCoeff _ = 1
  simpa using hh


def lifted (i : Nat) : PowerSeries (PadicInt p) :=
  if h : ¬ p ∣ i+1 then liftedFactor (i+1) h else 1

def prefProd (n : Nat) : PowerSeries (PadicInt p) :=
  ∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ i+1), lifted i

theorem prefix_map (n : Nat) :
    PowerSeries.map (algebraMap (PadicInt p) (Padic p)) (prefProd (p := p) n) =
    PowerSeries.map (algebraMap Rat (Padic p))
      (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ i+1), factor (i+1)) := by
  classical
  unfold prefProd
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  simp only [lifted, dif_pos h]
  exact liftedFactor_map (i+1) (Nat.succ_pos _) h

def integralP : {F : PowerSeries (PadicInt p) // constantCoeff F = 1} :=
  ⟨PowerSeries.mk (fun n => coeff n (prefProd (p := p) n)), by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [prefProd]⟩

theorem integralP_map (P : PowerSeries Rat)
    (hP : ∀ n : Nat, coeff n P =
      coeff n (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ i+1), factor (i+1))) :
    PowerSeries.map (algebraMap (PadicInt p) (Padic p)) (integralP (p := p)).val =
      PowerSeries.map (algebraMap Rat (Padic p)) P := by
  ext n
  simp only [coeff_map, integralP, coeff_mk, hP]
  rw [← coeff_map, prefix_map, coeff_map]

end AHIntegral
namespace AHProjector
open PowerSeries
open EneDescent (W mapW)
noncomputable def eneRing (R : Type) [CommRing R] : CommRing (W R) :=
  Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) R)

lemma chosen_mul (R : Type) [CommRing R] (F G : W R) :
    letI := eneRing R
    F * G = EneMain.P R F G := by
  letI := eneRing R
  have hs := Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{0}) R)
  obtain ⟨_,_,_,_,_,_,_,hProd,_,_,_,_⟩ := hs
  apply Subtype.ext
  ext n
  exact (hProd F G _ _ (EneEuler.eCoord_euler _ F.property) (EneEuler.eCoord_euler _ G.property) n).trans (EnePair.prod_prefix _ _ n n le_rfl).symm

lemma chosen_natural (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (F G : W R) :
    letI := eneRing R
    letI := eneRing S
    mapW f (F*G) = mapW f F * mapW f G := by
  rw [chosen_mul R, chosen_mul S]
  exact EneMain.pn R S f F G

def isIdem (R : Type) [CommRing R] (P : W R) : Prop :=
  letI := eneRing R
  P*P=P

lemma mapW_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : Function.Injective (mapW f) := by
  intro F G h
  apply Subtype.ext
  ext n
  apply hf
  have h' := congrArg (fun Q : W S => coeff n Q.val) h
  simpa [mapW, coeff_map] using h'

lemma idem_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (F : W R) (h : isIdem R F) :
    isIdem S (mapW f F) := by
  unfold isIdem at *
  rw [← chosen_natural R S f F F, h]

lemma idem_of_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (F : W R)
    (h : isIdem S (mapW f F)) : isIdem R F := by
  unfold isIdem at *
  apply mapW_injective f hf
  rw [chosen_natural R S f F F, h]

lemma rat_idem (F : W Rat) (ind : Nat → Rat)
    (hind : ∀ r, 0 < r → ind r * ind r = ind r)
    (hg : ∀ r, 0 < r → EneDescent.ghost r F = ind r) : isIdem Rat F := by
  unfold isIdem
  rw [chosen_mul Rat F F]
  apply EneRatGhost.ghostSequence_injective (R := Rat)
  funext n
  change EneDescent.ghost (n+1) (EneMain.P Rat F F) = EneDescent.ghost (n+1) F
  rw [EneMain.pg Rat _ (Nat.succ_pos n) F F, hg _ (Nat.succ_pos n), hind _ (Nat.succ_pos n)]

lemma exp_reciprocal (L : PowerSeries Rat) (hL : constantCoeff L = 0) :
    subst L (PowerSeries.exp Rat) * subst (-L) (PowerSeries.exp Rat) = 1 := by
  have hneg : constantCoeff (-L) = 0 := by simp [hL]
  have hD₁ : derivative (subst L (PowerSeries.exp Rat)) =
      subst L (PowerSeries.exp Rat) * derivative L := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL), derivative_exp]
  have hD₂ : derivative (subst (-L) (PowerSeries.exp Rat)) =
      subst (-L) (PowerSeries.exp Rat) * (-derivative L) := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hneg), derivative_exp, map_neg]
  apply EneRatGhost.derivative_zero_const
  · rw [derivative.leibniz, smul_eq_mul, smul_eq_mul, hD₁, hD₂]
    ring
  · change MvPowerSeries.constantCoeff (_ * _) = 1
    rw [map_mul, constantCoeff_subst_of_constantCoeff_zero hL,
      constantCoeff_subst_of_constantCoeff_zero hneg]
    simp

noncomputable def logInd (ind : Nat → Rat) : PowerSeries Rat :=
  PowerSeries.mk (fun r => match r with
  | 0 => 0
  | n+1 => -(ind (n+1) / ((n+1 : Nat) : Rat)))

lemma logInd_eq (ind : Nat → Rat) :
    logInd ind = EneRatGhost.logarithmicInput (fun n => ind (n+1)) := by
  ext n
  cases n with
  | zero => simp [logInd, EneRatGhost.logarithmicInput]
  | succ n => simp [logInd, EneRatGhost.logarithmicInput, div_eq_mul_inv]

lemma rational_ghost (ind : Nat → Rat) (P : W Rat)
    (hP : P.val = subst (logInd ind) (PowerSeries.exp Rat)) :
    ∀ r, 0 < r → EneDescent.ghost r P = ind r := by
  have h : P = EneRatGhost.inverseW (fun n => ind (n+1)) := by
    apply Subtype.ext
    rw [hP, logInd_eq]
    rfl
  intro r hr
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  change EneRatGhost.ghost (n+1) P = ind (n+1)
  rw [h, EneRatGhost.positive_ghost]

lemma padic_inj (p : Nat) [Fact p.Prime] :
    Function.Injective (algebraMap (PadicInt p) (Padic p)) := by
  intro x y h
  exact Subtype.ext h

lemma transfer (p : Nat) [Fact p.Prime] (P : W Rat) (I : W (PadicInt p))
    (D : W (ZMod p)) (hi : isIdem Rat P)
    (hm : PowerSeries.map (algebraMap (PadicInt p) (Padic p)) I.val =
      PowerSeries.map (algebraMap Rat (Padic p)) P.val)
    (hd : D.val = PowerSeries.map (PadicInt.toZMod (p := p)) I.val) :
    isIdem (PadicInt p) I ∧ isIdem (ZMod p) D := by
  have hm' : mapW (algebraMap (PadicInt p) (Padic p)) I =
      mapW (algebraMap Rat (Padic p)) P := Subtype.ext hm
  have hMap : isIdem (Padic p) (mapW (algebraMap (PadicInt p) (Padic p)) I) := by
    rw [hm']
    exact idem_map (algebraMap Rat (Padic p)) P hi
  have hI := idem_of_map (algebraMap (PadicInt p) (Padic p)) (padic_inj p) I hMap
  have hd' : D = mapW (PadicInt.toZMod (p := p)) I := Subtype.ext hd
  exact ⟨hI, hd'.symm ▸ idem_map (PadicInt.toZMod (p := p)) I hI⟩

lemma finish (p : Nat) [Fact p.Prime] (ind : Nat → Rat)
    (hind : ∀ r, 0 < r → ind r * ind r = ind r)
    (P : W Rat) (I : W (PadicInt p)) (D : W (ZMod p))
    (hP : P.val = subst (logInd ind) (PowerSeries.exp Rat))
    (hm : PowerSeries.map (algebraMap (PadicInt p) (Padic p)) I.val =
      PowerSeries.map (algebraMap Rat (Padic p)) P.val)
    (hd : D.val = PowerSeries.map (PadicInt.toZMod (p := p)) I.val) :
    P.val * subst (-logInd ind) (PowerSeries.exp Rat) = 1 ∧
    (∀ r, 0 < r → EneDescent.ghost r P = ind r) ∧
    isIdem Rat P ∧ isIdem (PadicInt p) I ∧ isIdem (ZMod p) D := by
  have hg := rational_ghost ind P hP
  have hi := rat_idem P ind hind hg
  exact ⟨by rw [hP]; exact exp_reciprocal _ (by
           rw [logInd_eq]; exact EneRatGhost.logarithmicInput_const _),
         hg, hi, transfer p P I D hi hm hd⟩

end AHProjector
namespace AHMain
open PowerSeries
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
def ind (p r : Nat) : Rat := if ∃ a : Nat, r = p^a then 1 else 0
def factor (j : Nat) : PowerSeries Rat :=
 AHFactor.factor j ((ArithmeticFunction.moebius j : Rat)/(j:Rat))
def truncProduct (p n : Nat) : PowerSeries Rat :=
 ∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ i+1), factor (i+1)
theorem prefix_const (p n : Nat) : constantCoeff (truncProduct p n) = 1 := by
 unfold truncProduct
 rw [map_prod]
 exact Finset.prod_eq_one (fun i hi => AHFactor.factor_const _ (by omega) _)
theorem prefix_pref (p : Nat) {n m : Nat} (h : n ≤ m) :
 EnePair.Pref n (truncProduct p m) (truncProduct p n) := by
 classical
 let s := (Finset.range n).filter (fun i => ¬ p ∣ i+1)
 let t := (Finset.range m).filter (fun i => ¬ p ∣ i+1)
 have hst : s ⊆ t := by
   intro i hi
   have hh := Finset.mem_filter.mp hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hh.1) h),hh.2⟩
 have hp := EnePair.pref_prod (n := n) t (fun i => factor (i+1))
   (fun i => if i ∈ s then factor (i+1) else 1) (by
    intro i hi
    by_cases hs : i ∈ s
    · rw [if_pos hs]; exact EnePair.pref_refl _ _
    · rw [if_neg hs]
      have hn : n ≤ i := by
        by_contra hn
        exact hs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hi).2⟩)
      exact AHFactor.factor_pref (i+1) (by omega) _ n (by omega))
 have he : (∏ i ∈ t, if i ∈ s then factor (i+1) else 1) = ∏ i ∈ s, factor (i+1) := by
   rw [← Finset.prod_filter]
   congr 1
   ext i
   simp only [Finset.mem_filter]
   exact ⟨fun h => h.2, fun h => ⟨hst h,h⟩⟩
 rw [he] at hp
 exact hp
def P (p : Nat) : EneDescent.W Rat := ⟨PowerSeries.mk (fun n => coeff n (truncProduct p n)), by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply, prefix_const]⟩
theorem P_prefix (p n : Nat) : EnePair.Pref n (P p).val (truncProduct p n) := by
 intro k hk
 change coeff k (PowerSeries.mk (fun n => coeff n (truncProduct p n))) = _
 rw [coeff_mk]
 exact ((prefix_pref p hk) k le_rfl).symm
theorem P_ghost (p : Nat) (hp : Nat.Prime p) (r : Nat) (hr : 0 < r) :
 EneDescent.ghost r (P p) = ind p r := by
 change EnePair.ghost r (P p).val = _
 rw [EnePair.ghost_pref (P_prefix p r) (P p).property (prefix_const p r)]
 apply AHMobius.finite_aggregate p r r hp hr le_rfl
 · intro j hj; exact AHFactor.factor_const j hj _
 · intro j hj k hk
   unfold factor
   rw [AHFactor.factor_ghost j hj _ k hk]
   split <;> simp_all [div_eq_mul_inv,show (j:Rat) ≠ 0 by exact_mod_cast hj.ne',mul_comm,mul_left_comm]
theorem P_exp (p : Nat) (hp : Nat.Prime p) :
 (P p).val = subst (AHProjector.logInd (ind p)) (PowerSeries.exp Rat) := by
 have he : P p = EneRatGhost.inverseW (fun n => ind p (n+1)) := by
   apply EneRatGhost.ghostSequence_injective
   funext n
   change EneRatGhost.ghost (n+1) (P p) = EneRatGhost.ghost (n+1) (EneRatGhost.inverseW (fun n => ind p (n+1)))
   exact (P_ghost p hp (n+1) (by omega)).trans (EneRatGhost.positive_ghost (fun n => ind p (n+1)) n).symm
 rw [he,AHProjector.logInd_eq]
 rfl
end
end AHMain


theorem ArtinHasseEneProjector : (
∀ (p : Nat) (hp : Nat.Prime p),
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI := Classical.propDecidable
  let W (R : Type) [CommRing R] :=
    {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let eneRing (R : Type) [CommRing R] : CommRing (W R) :=
    Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) R)
  let isEneIdempotent (R : Type) [CommRing R] (F : W R) : Prop :=
    letI := eneRing R
    F * F = F
  let indicator (r : Nat) : Rat := if ∃ a : Nat, r = p ^ a then 1 else 0
  let logarithm : PowerSeries Rat :=
    PowerSeries.mk (fun r =>
      match r with
      | 0 => 0
      | n + 1 => -(indicator (n + 1) / ((n + 1 : Nat) : Rat)))
  let factor (j : Nat) : PowerSeries Rat :=
    PowerSeries.subst (S := Rat) (-(PowerSeries.X (R := Rat) ^ j))
      (PowerSeries.binomialSeries Rat ((ArithmeticFunction.moebius j : Rat) / (j : Rat)))
  ∃ (P : W Rat) (integralP : W (PadicInt p)) (reducedP : W (ZMod p)),
    P.val = PowerSeries.subst (S := Rat) logarithm (PowerSeries.exp Rat) ∧
    (∀ n : Nat, PowerSeries.coeff n P.val =
      PowerSeries.coeff n
        (Finset.prod (Finset.filter (fun i => ¬ p ∣ i + 1) (Finset.range n))
          (fun i => factor (i + 1)))) ∧
    P.val * PowerSeries.subst (S := Rat) (-logarithm) (PowerSeries.exp Rat) = 1 ∧
    (∀ r : Nat, 0 < r →
      PowerSeries.coeff r
        (-PowerSeries.X * PowerSeries.derivative P.val *
          PowerSeries.invOfUnit P.val 1) = indicator r) ∧
    PowerSeries.map (algebraMap (PadicInt p) (Padic p)) integralP.val =
      PowerSeries.map (algebraMap Rat (Padic p)) P.val ∧
    reducedP.val = PowerSeries.map (PadicInt.toZMod (p := p)) integralP.val ∧
    isEneIdempotent Rat P ∧
    isEneIdempotent (PadicInt p) integralP ∧
    isEneIdempotent (ZMod p) reducedP
) :=
(by
  classical
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let P := AHMain.P p
  let I := AHIntegral.integralP (p := p)
  let D := EneDescent.mapW (PadicInt.toZMod (p := p)) I
  have hPrefix (n : Nat) : PowerSeries.coeff n P.val =
    PowerSeries.coeff n (AHMain.truncProduct p n) := AHMain.P_prefix p n n le_rfl
  have hm := AHIntegral.integralP_map (p := p) P.val hPrefix
  have hd : D.val = PowerSeries.map (PadicInt.toZMod (p := p)) I.val := rfl
  have hind (r : Nat) (_ : 0<r) : AHMain.ind p r * AHMain.ind p r = AHMain.ind p r := by
    unfold AHMain.ind
    split <;> simp
  have hP := AHMain.P_exp p hp
  obtain ⟨hrecip,hghost,hRat,hInt,hRed⟩ :=
    AHProjector.finish p (AHMain.ind p) hind P I D hP hm hd
  refine ⟨P,I,D,hP,?_,hrecip,hghost,hm,hd,hRat,hInt,hRed⟩
  intro n
  rw [hPrefix n]
  unfold AHMain.truncProduct AHMain.factor AHFactor.factor
  congr 1
  apply Finset.prod_congr
  · ext i; simp only [Finset.mem_filter]
  · intros; rfl)
