import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic
import Proofs.WittProductAndGhostLaws
import Proofs.ArtinHasseEneProjector
import Proofs.SlopeFiltration

set_option maxHeartbeats 2000000

/- Original source: Theorem 2.1, §2, p.7, Sources/paper.tex lines 495–521.
We follow the actual Artin–Hasse logarithm decomposition. Polynomial
coefficients lift to p-adic integers, then reduction and Frobenius prove the two
required difference congruences. The integral AH inverse uses the verified
native ArtinHasseEneProjector. SlopeFiltration supplies weighted product,
factorial and monomial exponential bounds. A coefficient prefix identity
replaces the infinite ordinary product by a finite one for each k, and finite
products yield the exact weighted bound, including k=0. No mathematical
source error found in this endpoint.
Owner-authorized inspiration only, checked actual openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0:
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean
blob 37b7e42d2e539c90ef4318692a4a08b0902fd55d, valuation adapters;
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean
blob 647e16bc70d89ee5466093b564b7050b7d869db9, separable normalization;
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean
blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, explicit algebraic interfaces.
Those sources supply structural inspiration only, not an applicable theorem
or imported proof. All actual proof suppliers are pinned Mathlib and verified
local native endpoints. -/

namespace TCGIntegral
open scoped BigOperators
noncomputable section
open Classical
variable (p : Nat) [Fact (Nat.Prime p)]
variable {Y L : Type*}
abbrev P (Y : Type*) := MvPolynomial Y Rat
def integral (f : P Y) := ∀ m, 0 ≤ SlopeValuation.rval p (f.coeff m)
def congruent (f : P Y) := ∀ m, 1 ≤ SlopeValuation.rval p (f.coeff m)
def emb (f : L → P Y) : SlopeValuation.R Y L := fun l => MvPolynomial.rename Option.some (f l)
def d (U : L→P Y) {h : Nat} (u : Fin h→L→P Y) (j : Nat) : L→P Y :=
  fun l => (if j≤2 then ∑ a, (u a l)^(p^(j-1)) else 0) - (U l)^(p^j)

theorem rval_nonneg (q : Rat) (h : 0 ≤ SlopeValuation.rval p q) :
    0 ≤ padicValRat p q := by
  by_cases hq : q=0
  · simp [hq]
  · simp only [SlopeValuation.rval, if_neg hq] at h
    exact_mod_cast h

theorem norm_le (q : Rat) (h : 0 ≤ SlopeValuation.rval p q) :
    ‖(q:Padic p)‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
  exact rval_nonneg p q h

def liftCoeff (q : Rat) : PadicInt p :=
  if h : ‖(q:Padic p)‖ ≤ 1 then Padic.lift _ h else 0

theorem liftCoeff_zero : liftCoeff p 0 = 0 := by
  unfold liftCoeff
  simp
  rfl

theorem liftCoeff_map (q : Rat) (h : 0 ≤ SlopeValuation.rval p q) :
    (algebraMap (PadicInt p) (Padic p)) (liftCoeff p q) = algebraMap Rat (Padic p) q := by
  unfold liftCoeff
  rw [dif_pos (norm_le p q h)]
  rfl

def liftPoly (f : P Y) : MvPolynomial Y (PadicInt p) :=
  AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (liftCoeff p) (liftCoeff_zero p))

theorem liftPoly_map (f : P Y) (hf : integral p f) :
    MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) (liftPoly p f) =
    MvPolynomial.map (algebraMap Rat (Padic p)) f := by
  apply AddMonoidAlgebra.coeff_injective
  ext m
  change (algebraMap (PadicInt p) (Padic p)) (liftCoeff p (f.coeff m)) = _
  exact liftCoeff_map p _ (hf m)

theorem val_of_map {q : Rat} {x : PadicInt p}
    (he : algebraMap (PadicInt p) (Padic p) x = algebraMap Rat (Padic p) q) :
    0 ≤ SlopeValuation.rval p q := by
  by_cases hq : q = 0
  · simp [SlopeValuation.rval,hq]
  have hn : ‖(q : Padic p)‖ ≤ 1 := by
    change (x : Padic p) = (q : Padic p) at he
    rw [← he, PadicInt.norm_coe]
    exact x.2
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast] at hn
  simp only [SlopeValuation.rval, if_neg hq]
  exact_mod_cast hn

theorem red_zero_iff {q : Rat} {x : PadicInt p}
    (he : algebraMap (PadicInt p) (Padic p) x = algebraMap Rat (Padic p) q) :
    PadicInt.toZMod x = 0 ↔ 1 ≤ SlopeValuation.rval p q := by
  have hz : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  rw [hz, ← PadicInt.norm_coe]
  change (x : Padic p) = (q : Padic p) at he
  rw [he]
  by_cases hq : q=0
  · simp [SlopeValuation.rval,hq]
  have hqn : (q : Padic p) ≠ 0 := by exact_mod_cast hq
  rw [Padic.norm_eq_zpow_neg_valuation hqn, Padic.valuation_ratCast, ← zpow_zero (p:Real)]
  rw [zpow_lt_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
  simp only [SlopeValuation.rval, if_neg hq, EReal.coe_le_coe_iff]
  norm_cast
  omega

theorem map_coeff_eq {a : P Y} {b : MvPolynomial Y (PadicInt p)}
    (he : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) b =
      MvPolynomial.map (algebraMap Rat (Padic p)) a) (m : Y →₀ Nat) :
    algebraMap (PadicInt p) (Padic p) (b.coeff m) = algebraMap Rat (Padic p) (a.coeff m) :=
  congrArg (fun f : MvPolynomial Y (Padic p) => f.coeff m) he

theorem integral_of_lift {a : P Y} {b : MvPolynomial Y (PadicInt p)}
    (he : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) b =
      MvPolynomial.map (algebraMap Rat (Padic p)) a) : integral p a :=
  fun m => val_of_map p (map_coeff_eq p he m)

theorem congruent_iff_map_zero {a : P Y} {b : MvPolynomial Y (PadicInt p)}
    (he : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) b =
      MvPolynomial.map (algebraMap Rat (Padic p)) a) :
    congruent p a ↔ MvPolynomial.map (PadicInt.toZMod (p:=p)) b = 0 := by
  constructor
  · intro h
    ext m
    exact (red_zero_iff p (map_coeff_eq p he m)).mpr (h m)
  · intro h m
    exact (red_zero_iff p (map_coeff_eq p he m)).mp (congrArg (fun f : MvPolynomial Y (ZMod p) => f.coeff m) h)

theorem embed_bound (f : L→P Y) (x : Real) (hx : 0≤ x)
    (hf : ∀ l m, (x:EReal) ≤ SlopeValuation.rval p ((f l).coeff m)) :
    (x:EReal) ≤ SlopeValuation.v p (emb f) := by
  rw [SlopeValuation.bound_iff]
  intro l m hm
  have hmn : (MvPolynomial.rename Option.some (f l)).coeff m ≠ 0 := hm
  obtain ⟨d, hd, hn⟩ := MvPolynomial.coeff_rename_ne_zero Option.some (f l) m hmn
  have hc : (MvPolynomial.rename Option.some (f l)).coeff m = (f l).coeff d := by
    rw [← hd, MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective Y)]
  have hh := hf l d
  simp only [SlopeValuation.rval, if_neg hn, EReal.coe_le_coe_iff] at hh
  change x ≤ (padicValRat p ((MvPolynomial.rename Option.some (f l)).coeff m):Real) + _
  rw [hc]
  have hw : 0 ≤ SlopeValuation.weight p := by
    unfold SlopeValuation.weight
    have hp : (1:Real) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    positivity
  linarith [mul_nonneg (Nat.cast_nonneg (m none) : (0:Real)≤m none) hw]

theorem embed_integral (f : L→P Y) (hf : ∀ l, integral p (f l)) :
    (0:EReal) ≤ SlopeValuation.v p (emb f) :=
  embed_bound p f 0 le_rfl (fun l m => hf l m)

theorem d_integral (U : L→P Y) {h : Nat} (u : Fin h→L→P Y)
    (hU : ∀ l, integral p (U l)) (hu : ∀ a l, integral p (u a l)) (j : Nat) :
    ∀ l, integral p (d p U u j l) := by
  intro l
  let A := liftPoly p (U l)
  let B := fun a : Fin h => liftPoly p (u a l)
  let D := (if j≤2 then ∑ a, (B a)^(p^(j-1)) else 0) - A^(p^j)
  refine integral_of_lift p (b:=D) ?_
  unfold D A B d
  split <;> simp_all [map_sub, map_pow, map_sum, liftPoly_map, hU, hu]

theorem d_congruent (U : L→P Y) {h : Nat} (u : Fin h→L→P Y)
    (hU : ∀ l, integral p (U l)) (hu : ∀ a l, integral p (u a l))
    (hc : ∀ l, congruent p (U l ^ p - ∑ a, u a l)) (j : Nat) (hj : j = 1 ∨ j = 2) :
    ∀ l, congruent p (d p U u j l) := by
  intro l
  let A := liftPoly p (U l)
  let B := fun a : Fin h => liftPoly p (u a l)
  have hA : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) A =
      MvPolynomial.map (algebraMap Rat (Padic p)) (U l) := liftPoly_map p _ (hU l)
  have hB : ∀ a, MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) (B a) =
      MvPolynomial.map (algebraMap Rat (Padic p)) (u a l) := fun a => liftPoly_map p _ (hu a l)
  have hmap : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) (A ^ p - ∑ a, B a) =
      MvPolynomial.map (algebraMap Rat (Padic p)) (U l ^ p - ∑ a, u a l) := by
    simp only [map_sub, map_pow, map_sum, hA, hB]
  have hred := (congruent_iff_map_zero p hmap).mp (hc l)
  let red : MvPolynomial Y (PadicInt p) →+* MvPolynomial Y (ZMod p) := MvPolynomial.map (PadicInt.toZMod (p:=p))
  change red (A ^ p - ∑ a, B a) = 0 at hred
  rw [map_sub, map_pow, map_sum, sub_eq_zero] at hred
  let D := (if j≤2 then ∑ a, (B a)^(p^(j-1)) else 0) - A^(p^j)
  have hD : MvPolynomial.map (algebraMap (PadicInt p) (Padic p)) D =
    MvPolynomial.map (algebraMap Rat (Padic p)) (d p U u j l) := by
    unfold D d
    split <;> simp_all [map_sub, map_pow, map_sum]
  apply (congruent_iff_map_zero p hD).mpr
  change red D = 0
  rcases hj with rfl|rfl
  · simp [D, map_sub, map_pow, map_sum, hred]
  · simp only [D, show 2≤2 by omega, if_pos, Nat.reduceSub, pow_one, map_sub, map_sum, map_pow]
    rw [show p^2 = p*p by ring, pow_mul, hred, sum_pow_char]
    simp

theorem d_v_nonneg (U : L→P Y) {h : Nat} (u : Fin h→L→P Y)
    (hU : ∀ l, integral p (U l)) (hu : ∀ a l, integral p (u a l)) (j : Nat) :
    (0:EReal) ≤ SlopeValuation.v p (emb (d p U u j)) :=
  embed_integral p _ (d_integral p U u hU hu j)

theorem d_v_ge_one (U : L→P Y) {h : Nat} (u : Fin h→L→P Y)
    (hU : ∀ l, integral p (U l)) (hu : ∀ a l, integral p (u a l))
    (hc : ∀ l, congruent p (U l ^ p - ∑ a, u a l)) (j : Nat) (hj : j = 1 ∨ j = 2) :
    (1:EReal) ≤ SlopeValuation.v p (emb (d p U u j)) :=
  embed_bound p _ 1 zero_le_one (fun l m => d_congruent p U u hU hu hc j hj l m)

end
end TCGIntegral

open PowerSeries
namespace TCGAH
noncomputable section
variable (p : Nat) [Fact (Nat.Prime p)]
variable {Y L : Type*}
def A : PowerSeries Rat := invOfUnit (AHMain.P p).val 1
theorem A_const : constantCoeff (A p) = 1 := by simp [A]
theorem A_exp : A p = subst (-AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat) := by
  have hp : (AHMain.P p).val * A p = 1 := mul_invOfUnit _ 1 (by simpa using (AHMain.P p).property)
  have h : (AHMain.P p).val * subst (-AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat) = 1 := by
    rw [AHMain.P_exp p (Fact.out : Nat.Prime p)]
    exact AHProjector.exp_reciprocal _ (by simp [AHProjector.logInd])
  calc
    A p = A p * 1 := by simp
    _ = A p * ((AHMain.P p).val * subst (-AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat)) := by rw [h]
    _ = _ := by rw [← mul_assoc, mul_comm (A p), hp,one_mul]
theorem map_inverse {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : PowerSeries R) (hF : constantCoeff F = 1) :
    PowerSeries.map f (invOfUnit F 1) = invOfUnit (PowerSeries.map f F) 1 := by
  have h : constantCoeff (PowerSeries.map f F) = 1 := by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hF,map_one]
  have h1 : PowerSeries.map f F * PowerSeries.map f (invOfUnit F 1) = 1 := by
    rw [← map_mul, mul_invOfUnit _ 1 (by simpa using hF), map_one]
  have h2 := invOfUnit_mul (PowerSeries.map f F) 1 (by simpa using h)
  calc
    _ = 1 * PowerSeries.map f (invOfUnit F 1) := by simp
    _ = (invOfUnit (PowerSeries.map f F) 1 * PowerSeries.map f F) * PowerSeries.map f (invOfUnit F 1) := by rw [h2]
    _ = _ := by rw [mul_assoc,h1,mul_one]
theorem A_integral_map :
    PowerSeries.map (algebraMap (PadicInt p) (Padic p))
      (invOfUnit (AHIntegral.integralP (p:=p)).val 1) =
    PowerSeries.map (algebraMap Rat (Padic p)) (A p) := by
  have h := AHIntegral.integralP_map (p:=p) ((AHMain.P p).val) (by intro n; simp only [AHMain.P, coeff_mk, AHMain.truncProduct, AHMain.factor, AHFactor.factor, AHIntegral.factor, AHIntegral.q])
  rw [map_inverse _ _ (AHIntegral.integralP (p:=p)).property, h, ← map_inverse _ _ (AHMain.P p).property]
  rfl
theorem A_integral (n : Nat) : 0 ≤ padicValRat p (coeff n (A p)) := by
  have hh := congrArg (coeff n) (A_integral_map p)
  simp only [coeff_map] at hh
  have h : ‖(algebraMap Rat (Padic p)) (coeff n (A p))‖ ≤ 1 := by
    rw [← hh]
    exact PadicInt.norm_le_one _
  have h' := (Padic.norm_le_one_iff_val_nonneg _).mp h
  change 0 ≤ Padic.valuation ((coeff n (A p) : Rat) : Padic p) at h'
  rw [Padic.valuation_ratCast] at h'
  exact h'
def varpi : SlopeValuation.R Y L := fun _ => MvPolynomial.X none
def embed (U : L → MvPolynomial Y Rat) : SlopeValuation.R Y L := fun l => MvPolynomial.rename Option.some (U l)
theorem varpi_bound : ((SlopeValuation.weight p:Real):EReal) ≤ SlopeValuation.v p (varpi : SlopeValuation.R Y L) := by
  rw [SlopeValuation.bound_iff]
  intro l m hm
  classical
  change (MvPolynomial.X (R:=Rat) (none : Option Y)).coeff m ≠ 0 at hm
  have he := MvPolynomial.coeff_X (R:=Rat) (none : Option Y) m
  rw [he] at hm
  split_ifs at hm with h
  · subst m
    simp [varpi,SlopeValuation.co,MvPolynomial.coeff_X]
  · exact (hm rfl).elim
theorem weight_ge : 1/(p:Real) ≤ SlopeValuation.weight p := by
  unfold SlopeValuation.weight
  have h : (2:Real) ≤ (p:Real) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)
def baseAH : PowerSeries (SlopeValuation.R Y L) :=
  PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L)) (A p)
def Adef (U : L → MvPolynomial Y Rat) : PowerSeries (SlopeValuation.R Y L) :=
  subst (S := SlopeValuation.R Y L) (C (varpi * embed U) * X) (baseAH (Y:=Y) (L:=L) p)
theorem Adef_rescale (U : L → MvPolynomial Y Rat) :
    Adef p U = rescale (varpi * embed U) (baseAH p) := by
  rw [Adef,rescale_eq_subst, PowerSeries.smul_eq_C_mul]
theorem Adef_const (U : L → MvPolynomial Y Rat) : constantCoeff (Adef p U) = 1 := by
  rw [Adef_rescale, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, baseAH,
    coeff_map, coeff_zero_eq_constantCoeff,A_const,map_one]
theorem Adef_good [Finite L] (U : L → MvPolynomial Y Rat)
    (hU : (0:EReal) ≤ SlopeValuation.v p (embed U)) :
    SlopeOrdinary.good (SlopeValuation.v p) (1/(p:Real)) (Adef p U) := by
  intro n hn
  rw [Adef_rescale,coeff_rescale,baseAH,coeff_map]
  rw [mul_comm ((varpi * embed U)^n) ((algebraMap Rat (SlopeValuation.R Y L)) (coeff n (A p)))]
  have hz : (((1/(p:Real)):Real):EReal) ≤ SlopeValuation.v p (varpi * embed U) := by
    have h := SlopeValuation.v_mul p _ _ _ _ (varpi_bound p (Y:=Y) (L:=L)) hU
    exact le_trans (EReal.coe_le_coe_iff.mpr (weight_ge p)) (by simpa using h)
  have hpw := SlopeValuation.v_pow p _ _ hz n
  by_cases hc : coeff n (A p)=0
  · simp [hc]
    exact SlopeValuation.v_zero p _
  · have hm : (algebraMap Rat (SlopeValuation.R Y L)) (coeff n (A p)) * (varpi*embed U)^n =
        fun l : L => MvPolynomial.C (coeff n (A p)) * (((varpi*embed U)^n : SlopeValuation.R Y L) l) := by
      rfl
    rw [hm,SlopeValuation.v_scalar p _ _ hc]
    have hval : 0 ≤ (((padicValRat p (coeff n (A p))):Real):EReal) := by exact_mod_cast A_integral p n
    exact hpw.trans (le_add_of_nonneg_right hval)
theorem Adef_exp (U : L → MvPolynomial Y Rat) :
    Adef p U =
      subst (subst (C (varpi * embed U) * X)
        (PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L))
          (-AHProjector.logInd (AHMain.ind p)))) (PowerSeries.exp (SlopeValuation.R Y L)) := by
  have hL : constantCoeff (-AHProjector.logInd (AHMain.ind p)) = 0 := by simp [AHProjector.logInd]
  have hm : constantCoeff (PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L))
          (-AHProjector.logInd (AHMain.ind p))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hL,map_zero]
  have harg : constantCoeff (C (varpi * embed U) * X : PowerSeries (SlopeValuation.R Y L)) = 0 := by simp
  have he := PowerSeries.map_subst (h := algebraMap Rat (SlopeValuation.R Y L))
    (HasSubst.of_constantCoeff_zero hL) (PowerSeries.exp Rat)
  change PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L))
    (subst (-AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat)) =
      subst (PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L)) (-AHProjector.logInd (AHMain.ind p)))
        (PowerSeries.map (algebraMap Rat (SlopeValuation.R Y L)) (PowerSeries.exp Rat)) at he
  rw [PowerSeries.map_exp] at he
  rw [Adef,baseAH,A_exp,he]
  exact PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hm)
    (HasSubst.of_constantCoeff_zero harg) _
end
end TCGAH


noncomputable section
open PowerSeries SlopeValuation
namespace TCGFactor
theorem pow_lower (r : Real) (hr : 2 ≤ r) (n : Nat) :
    1 + ((n:Real)+3)*(r-1) ≤ r^(n+2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,pow_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r-1 by linarith)]
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega,pow_succ]
    push_cast
    have h1 : 1 ≤ r^(n+2) := by
      have hh : 0 ≤ ((n:Real)+3)*(r-1) := mul_nonneg (by positivity) (by linarith)
      linarith
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr h1)]

theorem geometric (r : Real) (hr : 2 ≤ r) (j : Nat) (hj : 0 < j)
    (e : Real) (he : 0 ≤ e) (he2 : j≤2 → 1≤e) :
    (r^j-1)/(r-1) - (j:Real) + e ≥ r^j/r := by
  have hp : 0 < r-1 := by linarith
  have r0 : r ≠ 0 := by positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ, mul_div_cancel_right₀ _ r0]
  have hAux : 1 + ((k+1:Nat):Real)*(r-1) - e*(r-1) ≤ r^k := by
    cases k with
    | zero =>
      have hh := he2 (by decide)
      norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp.le]
    | succ k =>
      cases k with
      | zero =>
        have hh := he2 (by decide)
        norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp.le]
      | succ n =>
        have hh := pow_lower r hr n
        push_cast at *
        nlinarith [mul_nonneg he hp.le]
  have hdiv := (le_div_iff₀ hp).2 (show (r^k + ((k+1:Nat):Real) - e)*(r-1) ≤ r^k*r-1 by
    nlinarith [hAux])
  linarith

variable (p : Nat) [Fact p.Prime] {Y L : Type*} [Finite L]
def varpi : R Y L := fun _ => MvPolynomial.X (R:=Rat) (none : Option Y)

theorem varpi_bound : ((weight p : Real):EReal) ≤ v p (varpi (Y:=Y) (L:=L)) := by
  classical
  rw [bound_iff]
  intro l m hm
  change AddMonoidAlgebra.coeff (MvPolynomial.X (R:=Rat) (none : Option Y)) m ≠ 0 at hm
  change weight p ≤ (padicValRat p (AddMonoidAlgebra.coeff (MvPolynomial.X (R:=Rat) (none : Option Y)) m):Real) + (m none:Real)*weight p
  rw [MvPolynomial.coeff_X] at hm ⊢
  by_cases hh : m = Finsupp.single none 1
  · subst m
    simp
  · simp [hh] at hm

theorem scalar_val (j : Nat) : padicValRat p (1/(p:Rat)^j) = -(j:Int) := by
  rw [one_div,padicValRat.self_pow_inv]

def corrArg (D : R Y L) (j : Nat) : R Y L :=
  varpi (Y:=Y) (L:=L) ^ (p^j) * algebraMap Rat (R Y L) (1/(p:Rat)^j) * D

theorem arg_bound (D : R Y L) (j : Nat) (e : Real) (he : (e:EReal) ≤ v p D) :
    ((((p^j:Nat):Real)*weight p - j + e : Real):EReal) ≤ v p (corrArg p D j) := by
  have hV := v_pow p (varpi (Y:=Y) (L:=L)) (weight p) (varpi_bound (Y:=Y) (L:=L) p) (p^j)
  have hVD := v_mul p _ _ _ _ hV he
  have hpQ : (0:Rat) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : (1/(p:Rat)^j) ≠ 0 := by positivity
  have hs := SlopeExtendedBridge.v_scalar_exact p (1/(p:Rat)^j) hq (varpi ^ (p^j)*D)
  unfold corrArg
  rw [mul_comm (varpi ^ (p^j)),mul_assoc,hs,scalar_val]
  rw [Int.cast_neg,Int.cast_natCast]
  calc
    _ ≤ (((((p^j:Nat):Real)*weight p + e :Real):EReal) + ((-(j:Real)):EReal)) := by
      rw [← EReal.coe_neg,← EReal.coe_add,EReal.coe_le_coe_iff]
      ring_nf
      exact le_rfl
    _ ≤ _ := by rw [← EReal.coe_neg]; gcongr

theorem correction_good (D : R Y L) (j : Nat) (hj : 0 < j)
    (hD : (0:EReal) ≤ v p D) (hD2 : j ≤ 2 → (1:EReal) ≤ v p D) :
    constantCoeff (subst (C (corrArg p D j)*X^(p^j)) (PowerSeries.exp (R Y L))) = 1 ∧
    SlopeOrdinary.good (v p) (1/(p:Real)) (subst (C (corrArg p D j)*X^(p^j)) (PowerSeries.exp (R Y L))) := by
  have hd : 0 < p^j := pow_pos (Fact.out : p.Prime).pos _
  have heq : (2:Real) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  let e : Real := if j≤2 then 1 else 0
  have he : 0 ≤ e := by dsimp [e]; split <;> norm_num
  have he2 : j≤2 → 1 ≤ e := by intro h; simp [e,h]
  have hde : (e:EReal) ≤ v p D := by dsimp [e]; split <;> first | exact_mod_cast hD2 ‹_› | exact_mod_cast hD
  have heA := arg_bound p D j e hde
  have hnum := geometric (p:Real) heq j hj e he he2
  have hreal : ((1/(p:Real)) * ((p^j:Nat):Real) + weight p : Real) ≤
    ((p^j:Nat):Real)*weight p - j + e := by
    unfold weight
    push_cast
    have hden : (p:Real)-1 ≠ 0 := by linarith
    have heq' : ((p:Real)^j-1)/((p:Real)-1) =
      (p:Real)^j*(1/((p:Real)-1)) - 1/((p:Real)-1) := by field_simp
    rw [heq'] at hnum
    rw [one_div_mul_eq_div]
    linarith
  constructor
  · have hh := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (a := C (corrArg p D j) * X^(p^j))
      (by change PowerSeries.constantCoeff _ = 0; simp [zero_pow (Nat.ne_of_gt hd)])
      (PowerSeries.exp (R Y L))
    change MvPowerSeries.constantCoeff _ = 1
    simpa [PowerSeries.constantCoeff_exp] using hh
  · apply (SlopeOrdinary.slope_iff _ _).mp
    apply le_trans _ (SlopeExtendedBridge.slope_lower p (corrArg p D j) (p^j) hd)
    unfold SlopeExp.bound
    have hd' : (0:EReal) < (((p^j:Nat):Real):EReal) := by exact_mod_cast hd
    apply (EReal.le_div_iff_mul_le hd' (EReal.coe_ne_top _)).mpr
    rw [← EReal.coe_mul]
    have h := (EReal.coe_le_coe_iff.mpr hreal).trans heA
    have h' := EReal.sub_le_sub h (le_rfl (a := ((weight p:Real):EReal)))
    rw [← EReal.coe_sub,add_sub_cancel_right] at h'
    exact h'

end TCGFactor

namespace TCGIdentity
open PowerSeries
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {R : Type*} [CommRing R] [Algebra Rat R]
noncomputable def E (g : PowerSeries R) := subst g (PowerSeries.exp R)
lemma E_const {g : PowerSeries R} (h : constantCoeff g = 0) :
    constantCoeff (E g) = 1 := by
  change MvPowerSeries.constantCoeff _ = 1
  rw [show E g = subst g (PowerSeries.exp R) by rfl, constantCoeff_subst_of_constantCoeff_zero h]
  simp

lemma E_deriv {g : PowerSeries R} (h : constantCoeff g = 0) :
    derivative (E g) = E g * derivative g := by
  unfold E
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' h), derivative_exp]

lemma E_logD {g : PowerSeries R} (h : constantCoeff g = 0) :
    -X * derivative (E g) * invOfUnit (E g) 1 = -X * derivative g := by
  rw [E_deriv h]
  calc
    _ = (-X * derivative g) * (E g * invOfUnit (E g) 1) := by ring
    _ = _ := by rw [mul_invOfUnit _ _ (E_const h), mul_one]

lemma E_add {g t : PowerSeries R} (hg : constantCoeff g = 0) (ht : constantCoeff t = 0) :
    E (g+t) = E g * E t := by
  have hgt : constantCoeff (g+t) = 0 := by rw [map_add,hg,ht,add_zero]
  have hprod : constantCoeff (E g * E t) = 1 := by simp [E_const hg,E_const ht]
  let A : EneRatGhost.W R := ⟨E (g+t), E_const hgt⟩
  let B : EneRatGhost.W R := ⟨E g * E t, hprod⟩
  have he : A = B := by
    apply EneRatGhost.ghostSequence_injective
    funext n
    change EnePair.ghost (n+1) (E (g+t)) = EnePair.ghost (n+1) (E g * E t)
    rw [EnePair.ghost_mul _ _ _ (E_const hg) (E_const ht)]
    unfold EnePair.ghost EnePair.ghostSeries
    rw [E_logD hgt,E_logD hg,E_logD ht,map_add,mul_add,map_add]
  exact congrArg Subtype.val he

lemma E_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries R)
    (hg : ∀ i ∈ s, constantCoeff (g i) = 0) :
    E (∑ i ∈ s, g i) = ∏ i ∈ s, E (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E, subst_zero_eq_C_constantCoeff]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, E_add (hg i (by simp)) (by
      rw [map_sum]; exact Finset.sum_eq_zero (fun j hj => hg j (by simp [hj]))),
      ih (fun j hj => hg j (by simp [hj]))]

lemma E_pref {g t : PowerSeries R} {k : Nat} (hg : constantCoeff g = 0)
    (ht : constantCoeff t = 0) (h : EnePair.Pref k g t) : EnePair.Pref k (E g) (E t) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, E_const hg, E_const ht]
    | succ n =>
      have hEg : EnePair.Pref n (E g) (E t) := fun i hi => ih i (by omega) (by omega)
      have hD : EnePair.Pref n (derivative g) (derivative t) := by
        intro i hi
        rw [coeff_derivative,coeff_derivative,h _ (by omega)]
      have hm := EnePair.pref_mul hEg hD n le_rfl
      rw [← E_deriv hg, ← E_deriv ht, coeff_derivative,coeff_derivative] at hm
      have hm' := congrArg (fun x : R => x * algebraMap Rat R (1 / ((n+1 : Nat):Rat))) hm
      simpa only [mul_assoc, mul_comm ((n:R)+1), EneRatGhost.rat_cancel, mul_one] using hm'

lemma E_recip {g : PowerSeries R} (hg : constantCoeff g = 0) :
    E g * E (-g) = 1 := by
  exact (E_add hg (by simp [hg])).symm.trans (by simp [E,subst_zero_eq_C_constantCoeff])

noncomputable def posLog (p : Nat) (a : R) : PowerSeries R :=
  rescale a (map (algebraMap Rat R) (-AHProjector.logInd (AHMain.ind p)))

lemma log0 (p : Nat) : constantCoeff (AHProjector.logInd (AHMain.ind p)) = 0 := by
  rw [AHProjector.logInd_eq]
  exact EneRatGhost.logarithmicInput_const _

lemma posLog0 (p : Nat) (a : R) : constantCoeff (posLog p a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, posLog, coeff_rescale, coeff_map, map_neg,
    coeff_zero_eq_constantCoeff, log0, neg_zero, map_zero, mul_zero]

lemma ah_inv (p : Nat) (hp : p.Prime) :
    invOfUnit (AHMain.P p).val 1 = E (-AHProjector.logInd (AHMain.ind p)) := by
  have hmul := mul_invOfUnit (AHMain.P p).val 1 (AHMain.P p).property
  have h := E_recip (log0 p)
  change E (AHProjector.logInd (AHMain.ind p)) * _ = 1 at h
  rw [← show (AHMain.P p).val = E (AHProjector.logInd (AHMain.ind p)) from AHMain.P_exp p hp] at h
  calc
    _ = invOfUnit (AHMain.P p).val 1 * ((AHMain.P p).val * E (-AHProjector.logInd (AHMain.ind p))) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (invOfUnit (AHMain.P p).val 1), hmul, one_mul]

lemma ah_pos (p : Nat) (hp : p.Prime) (a : R) :
    subst (C a * X) (map (algebraMap Rat R) (invOfUnit (AHMain.P p).val 1)) =
       E (posLog p a) := by
  rw [ah_inv p hp]
  unfold E posLog
  have hz : constantCoeff (-AHProjector.logInd (AHMain.ind p)) = 0 := by simp [log0]
  have hm : map (algebraMap Rat R) (subst (-AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat)) =
      subst (map (algebraMap Rat R) (-AHProjector.logInd (AHMain.ind p))) (map (algebraMap Rat R) (PowerSeries.exp Rat)) :=
    map_subst (HasSubst.of_constantCoeff_zero' hz) (PowerSeries.exp Rat)
  rw [hm, map_exp]
  have hA : HasSubst (C a * X) := HasSubst.of_constantCoeff_zero' (by simp)
  have hLog : HasSubst (map (algebraMap Rat R) (-AHProjector.logInd (AHMain.ind p))) :=
    HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hz,map_zero])
  rw [subst_comp_subst_apply hLog hA]
  congr 1
  rw [rescale_eq_subst, Algebra.smul_def]
  rfl

lemma posLog_coeff (p : Nat) (a : R) (n : Nat) (hn : 0 < n) :
    coeff n (posLog p a) =
    if ∃ j : Nat, n = p^j then a^n * algebraMap Rat R (1 / (n:Rat)) else 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold posLog AHProjector.logInd AHMain.ind
  rw [coeff_rescale,coeff_map,map_neg,coeff_mk,neg_neg]
  by_cases h : ∃ j : Nat, m+1 = p^j <;> simp [h]

noncomputable def corrLog (p : Nat) (α u : R) : PowerSeries R :=
  C (α^p * algebraMap Rat R (1/(p:Rat))) * (C u * X^p) +
  C (α^(p^2) * algebraMap Rat R (1/(p:Rat)^2)) * (C u * X^p)^p

noncomputable def dVal {h : Nat} (p j : Nat) (U : R) (u : Fin h → R) :=
  (if j ≤ 2 then ∑ a, u a ^ (p^(j-1)) else 0) - U^(p^j)

noncomputable def tailLog {h : Nat} (p : Nat) (α U : R) (u : Fin h → R) (j : Nat) :
    PowerSeries R :=
  C (α^(p^j) * algebraMap Rat R (1 / ((p^j : Nat):Rat)) * dVal p j U u) * X^(p^j)

lemma corrLog_monomial (p : Nat) (α u : R) :
    corrLog p α u = C (α^p * algebraMap Rat R (1/(p:Rat))*u)*X^p +
      C (α^(p^2)*algebraMap Rat R (1/((p^2 : Nat):Rat))*u^p)*X^(p^2) := by
  unfold corrLog
  rw [mul_pow, ← map_pow, ← pow_mul, pow_two, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
  push_cast
  simp only [pow_two]

lemma corrLog_coeff (p n : Nat) (α u : R) :
    coeff n (corrLog p α u) =
      (if n = p then α^p * algebraMap Rat R (1/(p:Rat))*u else 0) +
      (if n = p^2 then α^(p^2)*algebraMap Rat R (1/((p^2 : Nat):Rat))*u^p else 0) := by
  rw [corrLog_monomial,map_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]

lemma corrLog0 (p : Nat) (hp : p.Prime) (α u : R) :
    constantCoeff (corrLog p α u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff,corrLog_coeff]
  simp only [if_neg (Ne.symm (Nat.ne_of_gt hp.pos)), if_neg (Ne.symm (Nat.ne_of_gt (pow_pos hp.pos 2))), zero_add]

lemma tailLog0 {h : Nat} (p : Nat) (hp : p.Prime) (α U : R) (u : Fin h → R) (j : Nat) :
    constantCoeff (tailLog p α U u j) = 0 := by
  unfold tailLog
  rw [← coeff_zero_eq_constantCoeff,coeff_C_mul_X_pow]
  rw [if_neg (Ne.symm (Nat.ne_of_gt (pow_pos hp.pos j)))]

lemma phaseLog0 (α U : R) : constantCoeff (C (α*U) * X : PowerSeries R) = 0 := by simp

lemma leftLogCoeff {h : Nat} (p n : Nat) (α U : R) (u : Fin h → R) :
    coeff n (C (α*U)*X + ∑ a, corrLog p α (u a)) =
    (if n = 1 then α*U else 0) +
    (if n = p then α^p * algebraMap Rat R (1/(p:Rat)) * ∑ a, u a else 0) +
    (if n = p^2 then α^(p^2)*algebraMap Rat R (1/((p^2 : Nat):Rat)) * ∑ a, (u a)^p else 0) := by
  rw [map_add, ← pow_one (X:PowerSeries R), coeff_C_mul_X_pow,map_sum]
  simp_rw [corrLog_coeff]
  by_cases h1 : n = p <;> by_cases h2 : n = p^2 <;>
    simp [h1,h2,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

lemma rightTailCoeff {h : Nat} (p k n : Nat) (hp : p.Prime) (α U : R) (u : Fin h → R)
    (j : Nat) (hj : j < k) (hn : n = p^(j+1)) :
    coeff n (∑ i ∈ Finset.range k, tailLog p α U u (i+1)) =
    α^(p^(j+1))*algebraMap Rat R (1/((p^(j+1):Nat):Rat))*dVal p (j+1) U u := by
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · rw [tailLog,coeff_C_mul_X_pow,if_pos hn]
  · intro i hi hij
    rw [tailLog,coeff_C_mul_X_pow,if_neg]
    intro he
    apply hij
    exact Nat.succ_inj.mp (Nat.pow_right_injective hp.two_le (he.symm.trans hn))
  · exact fun hj' => False.elim (hj' (Finset.mem_range.mpr hj))

lemma rightTailZero {h : Nat} (p k n : Nat) (α U : R) (u : Fin h → R)
    (hn : ∀ i : Nat, i < k → n ≠ p^(i+1)) :
    coeff n (∑ i ∈ Finset.range k, tailLog p α U u (i+1)) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [tailLog, coeff_C_mul_X_pow, if_neg (hn i (Finset.mem_range.mp hi))]

lemma log_prefix {h : Nat} (p k : Nat) (hp : p.Prime) (α U : R) (u : Fin h → R) :
    EnePair.Pref k (C (α*U)*X + ∑ a, corrLog p α (u a))
      (posLog p (α*U) + ∑ i ∈ Finset.range k, tailLog p α U u (i+1)) := by
  intro n hnk
  by_cases h0 : n = 0
  · subst n
    rw [coeff_zero_eq_constantCoeff,map_add,map_add,
      phaseLog0,posLog0,map_sum,map_sum]
    simp [corrLog0 p hp,tailLog0 p hp]
  have hn := Nat.pos_of_ne_zero h0
  rw [leftLogCoeff,map_add,posLog_coeff _ _ _ hn]
  by_cases hpow : ∃ j : Nat, n = p^j
  · obtain ⟨j,rfl⟩ := hpow
    rw [if_pos (show ∃ i : Nat, p^j = p^i from ⟨j,rfl⟩)]
    have hinj := Nat.pow_right_injective hp.two_le
    have h10 : ∀ j : Nat, j ≠ 0 → p^j ≠ 1 := by
      intro j hj he; exact hj (hinj (he.trans (pow_zero p).symm))
    have h11 : ∀ j : Nat, j ≠ 1 → p^j ≠ p := by
      intro j hj he; exact hj (hinj (he.trans (pow_one p).symm))
    have h12 : ∀ j : Nat, j ≠ 2 → p^j ≠ p^2 := fun j hj he => hj (hinj he)
    cases j with
    | zero =>
      rw [rightTailZero p k _ α U u (fun i _ he => Nat.succ_ne_zero i (hinj he).symm)]
      simp [hp.ne_one, Ne.symm hp.ne_one, (h10 2 (by decide)).symm]
    | succ j =>
      have hj : j < k := by
        have hh : j+1 < p^(j+1) := Nat.lt_pow_self hp.one_lt
        omega
      rw [rightTailCoeff p k _ hp α U u j hj rfl, if_neg (h10 (j+1) (by omega))]
      rw [mul_pow]
      cases j with
      | zero =>
        simp only [Nat.zero_add,pow_one,dVal,show (1:Nat)≤2 by decide,if_true,Nat.sub_self,
          if_neg (show p ≠ p^2 by simpa only [pow_one] using h12 1 (by decide)), add_zero,zero_add]
        simp only [pow_zero,pow_one]
        ring
      | succ j =>
        cases j with
        | zero =>
          simp only [Nat.zero_add, Nat.succ_eq_add_one, show (1+1:Nat)=2 by decide,
            if_neg (h11 2 (by decide)), if_pos rfl, zero_add, dVal, le_refl, if_true]
          norm_num only [show (2:Nat)-1=1 by decide,pow_one]
          ring
        | succ j =>
          rw [if_neg (h11 _ (by omega)),if_neg (h12 _ (by omega)),zero_add]
          unfold dVal
          rw [if_neg (by omega),zero_sub]
          ring
  · rw [if_neg (show ¬ ∃ i : Nat, n = p^i from hpow), rightTailZero p k n α U u (fun i _ he => hpow ⟨i+1,he⟩)]
    have h1 : n ≠ 1 := fun h => hpow ⟨0, h.trans (pow_zero p).symm⟩
    have hp1 : n ≠ p := fun h => hpow ⟨1,h.trans (pow_one p).symm⟩
    have hp2 : n ≠ p^2 := fun h => hpow ⟨2,h⟩
    simp [h1,hp1,hp2]

lemma decomposition {h : Nat} (p k : Nat) (hp : p.Prime) (α U : R) (u : Fin h → R) :
    EnePair.Pref k
      (E (C α * (C U * X)) * ∏ a : Fin h, E (corrLog p α (u a)))
      (subst (C (α*U) * X) (map (algebraMap Rat R) (invOfUnit (AHMain.P p).val 1)) *
        ∏ i ∈ Finset.range k, E (tailLog p α U u (i+1))) := by
  have hl0 : constantCoeff (C (α*U)*X + ∑ a, corrLog p α (u a)) = 0 := by
    rw [map_add, phaseLog0, map_sum]; simp [corrLog0 p hp]
  have hr0 : constantCoeff (posLog p (α*U) + ∑ i ∈ Finset.range k, tailLog p α U u (i+1)) = 0 := by
    rw [map_add, posLog0, map_sum]; simp [tailLog0 p hp]
  have hlSum : constantCoeff (∑ a, corrLog p α (u a)) = 0 := by
    rw [map_sum]; simp [corrLog0 p hp]
  have hrSum : constantCoeff (∑ i ∈ Finset.range k, tailLog p α U u (i+1)) = 0 := by
    rw [map_sum]; simp [tailLog0 p hp]
  have hs := E_pref hl0 hr0 (log_prefix p k hp α U u)
  rw [E_add (phaseLog0 α U) hlSum, E_sum _ _ (fun i _ => corrLog0 p hp α (u i)),
    E_add (posLog0 p (α*U)) hrSum, E_sum _ _ (fun i _ => tailLog0 p hp α U u (i+1)),
    ← ah_pos p hp (α*U)] at hs
  rw [← mul_assoc, ← map_mul]
  exact hs

lemma decomposition_coeff {h : Nat} (p k : Nat) (hp : p.Prime) (α U : R) (u : Fin h → R) :
    coeff k (E (C α * (C U * X)) * ∏ a : Fin h, E (corrLog p α (u a))) =
    coeff k (subst (C (α*U) * X) (map (algebraMap Rat R) (invOfUnit (AHMain.P p).val 1)) *
        ∏ i ∈ Finset.range k, E (tailLog p α U u (i+1))) :=
  decomposition p k hp α U u k le_rfl

end TCGIdentity
namespace TCGMain
open PowerSeries SlopeValuation
variable {Y L : Type*} [Finite L] (p : Nat) [Fact p.Prime]
lemma bounds : SlopeOrdinary.Bounds (v p (Y:=Y) (L:=L)) where
  zero := v_zero p
  one := v_one p
  neg := by intro a x ha; rwa [v_neg p]
  add := by intro a b x ha hb; exact v_add p a b x ha hb
  mul := by intro a b x y ha hb; exact v_mul p a b x y ha hb
lemma d_eq {h : Nat} (U : L → MvPolynomial Y Rat) (u : Fin h → L → MvPolynomial Y Rat) (j : Nat) :
    TCGIdentity.dVal p j (TCGIntegral.emb U) (fun a => TCGIntegral.emb (u a)) =
      TCGIntegral.emb (TCGIntegral.d p U u j) := by
  ext l m
  simp only [TCGIdentity.dVal,TCGIntegral.emb,TCGIntegral.d]
  split <;> simp [Pi.sub_apply,Pi.pow_apply,Finset.sum_apply,map_sub,map_sum,map_pow,TCGIntegral.emb]
lemma tail_eq {h : Nat} (U : L → MvPolynomial Y Rat) (u : Fin h → L → MvPolynomial Y Rat) (j : Nat) :
    TCGIdentity.E (TCGIdentity.tailLog p (TCGFactor.varpi (Y:=Y) (L:=L)) (TCGIntegral.emb U)
      (fun a => TCGIntegral.emb (u a)) j) =
      subst (C (TCGFactor.corrArg p (TCGIntegral.emb (TCGIntegral.d p U u j)) j)*X^(p^j)) (PowerSeries.exp (R Y L)) := by
  unfold TCGIdentity.E TCGIdentity.tailLog TCGFactor.corrArg
  rw [d_eq p]
  push_cast
  rfl
lemma prod_good (k : Nat) {h : Nat} (U : L → MvPolynomial Y Rat) (u : Fin h → L → MvPolynomial Y Rat)
    (hU : ∀ l, TCGIntegral.integral p (U l)) (hu : ∀ a l, TCGIntegral.integral p (u a l))
    (hc : ∀ l, TCGIntegral.congruent p (U l^p - ∑ a,u a l)) :
    let f := fun i : Nat => TCGIdentity.E (TCGIdentity.tailLog p (TCGFactor.varpi (Y:=Y) (L:=L))
        (TCGIntegral.emb U) (fun a => TCGIntegral.emb (u a)) (i+1))
    let F := TCGAH.Adef p U * ∏ i ∈ Finset.range k, f i
    constantCoeff F = 1 ∧ SlopeOrdinary.good (v p) (1/(p:Real)) F := by
  intro f F
  have hf (i : Nat) : constantCoeff (f i) = 1 ∧ SlopeOrdinary.good (v p) (1/(p:Real)) (f i) := by
    change constantCoeff (TCGIdentity.E _) = 1 ∧ _
    dsimp only [f]
    rw [tail_eq p]
    exact TCGFactor.correction_good p _ (i+1) (by omega)
      (TCGIntegral.d_v_nonneg p U u hU hu (i+1))
      (fun hi => TCGIntegral.d_v_ge_one p U u hU hu hc (i+1) (by omega))
  have hprod (s : Finset Nat) : constantCoeff (∏ i ∈ s, f i) = 1 ∧
      SlopeOrdinary.good (v p) (1/(p:Real)) (∏ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact SlopeOrdinary.good_one (bounds p) _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact ⟨by rw [map_mul, (hf i).1,ih.1,mul_one],
        SlopeOrdinary.good_mul (bounds p) (hf i).1 ih.1 (hf i).2 ih.2⟩
  exact ⟨by change constantCoeff (_*_) = 1; rw [map_mul,TCGAH.Adef_const,(hprod _).1,mul_one],
    SlopeOrdinary.good_mul (bounds p) (TCGAH.Adef_const p U) (hprod _).1
      (TCGAH.Adef_good p U (TCGIntegral.embed_integral p U hU)) (hprod _).2⟩
end TCGMain


theorem TwoCorrectionGhosts : (
∀ (p : Nat) [Fact (Nat.Prime p)] (Y L : Type*) [Finite L] (h : Nat)
    (U : L → MvPolynomial Y Rat) (u : Fin h → L → MvPolynomial Y Rat),
  let valuation (q : Rat) : EReal :=
    if q = 0 then ⊤ else ((padicValRat p q : Int) : Real)
  let integral (f : MvPolynomial Y Rat) : Prop :=
    ∀ m : Y →₀ Nat, 0 ≤ valuation (AddMonoidAlgebra.coeff f m)
  (∀ l : L, integral (U l)) →
  (∀ (a : Fin h) (l : L), integral (u a l)) →
  (∀ (l : L) (m : Y →₀ Nat),
    1 ≤ valuation (AddMonoidAlgebra.coeff
      (U l ^ p - Finset.sum Finset.univ (fun a : Fin h => u a l)) m)) →
  let P := MvPolynomial (Option Y) Rat
  let R := L → P
  let varpi : R := fun _ => MvPolynomial.X Option.none
  let embed (f : L → MvPolynomial Y Rat) : R :=
    fun l => MvPolynomial.rename Option.some (f l)
  let S : PowerSeries R := PowerSeries.X
  let exp (g : PowerSeries R) : PowerSeries R :=
    PowerSeries.subst (S := R) g (PowerSeries.exp R)
  let phase (g : PowerSeries R) : PowerSeries R := exp (PowerSeries.C varpi * g)
  let correction (T : PowerSeries R) : PowerSeries R :=
    exp
      (PowerSeries.C (varpi ^ p * (algebraMap Rat R (1 / (p : Rat)))) * T +
       PowerSeries.C (varpi ^ (p ^ 2) * (algebraMap Rat R (1 / (p : Rat) ^ 2))) * T ^ p)
  let W := phase (PowerSeries.C (embed U) * S) *
    Finset.prod Finset.univ (fun a : Fin h => correction (PowerSeries.C (embed (u a)) * S ^ p))
  PowerSeries.constantCoeff W = 1 ∧
    ∀ (k : Nat) (l : L) (m : Option Y →₀ Nat),
      (((k : Real) / (p : Real) - (m Option.none : Real) / ((p : Real) - 1) : Real) : EReal) ≤
        valuation (AddMonoidAlgebra.coeff (PowerSeries.coeff k W l) m)
) :=
(by
  intro p hp Y L hL h U u valuation integral hU hu hc P R varpi embed S exp phase correction W
  have hU' : ∀ l, TCGIntegral.integral p (U l) := hU
  have hu' : ∀ a l, TCGIntegral.integral p (u a l) := hu
  have hc' : ∀ l, TCGIntegral.congruent p (U l ^ p - ∑ a, u a l) := hc
  have he (k : Nat) : PowerSeries.coeff k W =
      PowerSeries.coeff k (TCGAH.Adef p U * ∏ i ∈ Finset.range k,
        TCGIdentity.E (TCGIdentity.tailLog p (TCGFactor.varpi (Y:=Y) (L:=L))
          (TCGIntegral.emb U) (fun a => TCGIntegral.emb (u a)) (i+1))) :=
    TCGIdentity.decomposition_coeff p k hp.out varpi (embed U) (fun a => embed (u a))
  have hk (k : Nat) :
      (((k:Real)*(1/(p:Real))):EReal) ≤ SlopeValuation.v p (PowerSeries.coeff k W) := by
    rw [he k]
    exact SlopeOrdinary.coeff_bound (TCGMain.bounds p)
      (TCGMain.prod_good p k U u hU' hu' hc').2 (TCGMain.prod_good p k U u hU' hu' hc').1 k
  constructor
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, he 0, PowerSeries.coeff_zero_eq_constantCoeff]
    exact (TCGMain.prod_good p 0 U u hU' hu' hc').1
  · intro k l m
    by_cases hm : AddMonoidAlgebra.coeff (PowerSeries.coeff k W l) m = 0
    · simp [valuation,hm]
    have hb := (SlopeValuation.bound_iff p _ _).mp (hk k) l m hm
    simp only [valuation, if_neg hm, EReal.coe_le_coe_iff]
    unfold SlopeValuation.weight at hb
    simp only [one_mul, ← div_eq_mul_inv] at hb
    rw [mul_one_div, mul_one_div] at hb
    change (k:Real) / (p:Real) ≤ (padicValRat p (AddMonoidAlgebra.coeff (PowerSeries.coeff k W l) m):Real) + (m none:Real) / ((p:Real)-1) at hb
    linarith
)
