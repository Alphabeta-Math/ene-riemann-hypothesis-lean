import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Proofs.WittProductAndGhostLaws

set_option maxHeartbeats 2000000

/- §1.1 p.2, original manuscript Sources/paper.tex lines 160–167.
The article uses triangularization over C and specialization of integer polynomial
identities. Here the checked formal resolvent and dual-number determinant formula
replace triangularization: this avoids assuming eigenvalues or an algebraically
closed base ring. Tensor multiplication descends from the universal matrix-entry
integer polynomial ring, preserving the article's integral specialization method.
The ghost injection and natural Witt product used in descent are checked local
dependencies, not assumed results. No source defect was identified for this theorem.
Author-cited OpenAI inspiration: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/OAI/NumberTheory/Transcendence/Tensor/Flat/Defs.lean
blob 680499b3c5a7b63b214ed3a867f943e9be0494ba, inspected by helper 4;
its explicit tensor-index conventions inspire separate universal variables for both
matrix index pairs. It supplies no determinant theorem, imported proof or axiom.
All proof suppliers are pinned Mathlib and previously checked local declarations. -/

namespace MDDet
open PowerSeries
noncomputable section
open Classical
variable {R S : Type*} [CommRing R] [CommRing S]

def detSeries {ι : Type*} [Fintype ι] (M : Matrix ι ι R) : PowerSeries R :=
  letI : DecidableEq ι := Classical.decEq ι
  Matrix.det (1 - X (R:=R) • Matrix.map M (C (R:=R)))

theorem detSeries_const {ι : Type*} [Fintype ι] (M : Matrix ι ι R) :
    constantCoeff (detSeries M) = 1 := by
  classical
  letI : DecidableEq ι := Classical.decEq ι
  unfold detSeries
  rw [RingHom.map_det]
  have h : (1 - X (R:=R) • Matrix.map M (C (R:=R))).map (constantCoeff (R:=R)) = 1 := by
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change ((1 - X (R:=R) • Matrix.map M (C (R:=R))).map (constantCoeff (R:=R))).det = 1
  rw [h, Matrix.det_one]

theorem detSeries_block {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι R) (N : Matrix κ κ R) :
    detSeries (Matrix.fromBlocks M 0 0 N) = detSeries M * detSeries N := by
  classical
  letI : DecidableEq ι := Classical.decEq ι
  letI : DecidableEq κ := Classical.decEq κ
  letI : DecidableEq (ι ⊕ κ) := Classical.decEq _
  unfold detSeries
  have h : (1 - X (R:=R) • Matrix.map (Matrix.fromBlocks M 0 0 N) (C (R:=R))) =
      Matrix.fromBlocks (1 - X (R:=R) • Matrix.map M C) 0 0 (1 - X (R:=R) • Matrix.map N C) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [h]
  convert Matrix.det_fromBlocks_zero₂₁ (1 - X (R:=R) • Matrix.map M C) (0 : Matrix ι κ (PowerSeries R)) (1 - X (R:=R) • Matrix.map N C) using 2 <;> try rfl <;> congr 1 <;> apply Subsingleton.elim

theorem detSeries_map {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (f : R →+* S) :
    PowerSeries.map f (detSeries M) = detSeries (Matrix.map M f) := by
  classical
  letI : DecidableEq ι := Classical.decEq ι
  unfold detSeries
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

def factor (i : Nat) (a : R) : PowerSeries R := 1 - C a * X^i
def eulerPrefix (F : PowerSeries R) (n : Nat) : PowerSeries R :=
  Nat.rec (motive := fun _ => PowerSeries R) 1
    (fun i P => P * factor (i + 1)
        (coeff (i + 1) P - coeff (i + 1) F)) n
def coordinate (F : PowerSeries R) (i : Nat) : R :=
  coeff (i+1) (eulerPrefix F i) - coeff (i+1) F

theorem eulerPrefix_eq (F : PowerSeries R) (n : Nat) :
    eulerPrefix F n = EneEuler.«partial» (EneEuler.eCoord F) n := by
  induction n with
  | zero => simp [eulerPrefix]
  | succ n ih =>
    change eulerPrefix F n * factor (n+1) (coeff (n+1) (eulerPrefix F n) - coeff (n+1) F) = _
    rw [EneEuler.partial_succ, ih, ← EneEuler.eCoord_eq F n]
    rfl

theorem coordinate_eq (F : PowerSeries R) (i : Nat) :
    coordinate F i = EneEuler.eCoord F i := by
  unfold coordinate
  rw [eulerPrefix_eq, ← EneEuler.eCoord_eq]

def eneProduct (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n =>
      coeff n
        (Finset.prod (Finset.product (Finset.range n) (Finset.range n)) (fun ij =>
          let i := ij.1 + 1
          let j := ij.2 + 1
          let g := Nat.gcd i j
          (factor (i * j / g)
            (coordinate F ij.1 ^ (j / g) * coordinate G ij.2 ^ (i / g))) ^ g)))

theorem eneProduct_eq (F G : PowerSeries R) :
    eneProduct F G = EnePair.prod (EneEuler.eCoord F) (EneEuler.eCoord G) := by
  unfold eneProduct EnePair.prod EnePair.partialProd EnePair.pair
  simp only [coordinate_eq]
  rfl

theorem eneProduct_map (f : R →+* S) (F G : PowerSeries R) :
    PowerSeries.map f (eneProduct F G) = eneProduct (PowerSeries.map f F) (PowerSeries.map f G) := by
  rw [eneProduct_eq, EnePair.prod_map, eneProduct_eq]
  congr 1 <;> funext n <;> exact (EneEuler.eCoord_map f _ n).symm

end
end MDDet

open Matrix PowerSeries
open scoped DualNumber
namespace MDJacobi
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def dHom : PowerSeries R →+* DualNumber (PowerSeries R) where
  toFun x := ⟨x, derivative x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change derivative (x+y) = derivative x + derivative y
      exact map_add _ _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change derivative (x*y) = x*derivative y + derivative x*y
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
def inlHom : PowerSeries R →+* DualNumber (PowerSeries R) :=
  TrivSqZeroExt.inlHom _ _
theorem dHom_matrix (A : Matrix ι ι (PowerSeries R)) :
    dHom.mapMatrix A = inlHom.mapMatrix A + (DualNumber.eps : DualNumber (PowerSeries R)) •
      inlHom.mapMatrix (A.map (fun x => derivative x)) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply,dHom,inlHom]
    rfl
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply,dHom,inlHom,DualNumber.snd_mul]
    rfl
theorem jacobi (A Ainv : Matrix ι ι (PowerSeries R)) (h : A*Ainv=1) :
    derivative A.det = A.det * trace (Ainv * A.map (fun x => derivative x)) := by
  let B := A.map (fun x => derivative x)
  let C := Ainv * B
  have hAB : A*C = B := by simp [C, ← Matrix.mul_assoc,h]
  have hf : dHom.mapMatrix A = inlHom.mapMatrix A *
      (1 + (DualNumber.eps : DualNumber (PowerSeries R)) • inlHom.mapMatrix C) := by
    rw [dHom_matrix, mul_add,mul_one]
    have hs := Matrix.mul_smul (inlHom.mapMatrix A) (DualNumber.eps : DualNumber (PowerSeries R)) (inlHom.mapMatrix C)
    rw [hs, ← map_mul,hAB]
  have hd := congrArg Matrix.det hf
  rw [Matrix.det_mul, Matrix.det_one_add_smul] at hd
  simp only [DualNumber.eps_pow_two,mul_zero,add_zero] at hd
  have he := congrArg TrivSqZeroExt.snd hd
  rw [← RingHom.map_det, ← RingHom.map_det] at he
  have ht : trace (inlHom.mapMatrix C) = inlHom (trace C) := by
    simp [Matrix.trace,RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]
  rw [ht] at he
  simp [dHom,inlHom,DualNumber.snd_mul] at he
  exact he
end
end MDJacobi


noncomputable section
open PowerSeries
namespace MDResolvent
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
abbrev PS := PowerSeries R
def A (M : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  1 - PowerSeries.X (R:=R) • M.map PowerSeries.C
def B (M : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  fun i j => PowerSeries.mk (fun n => (M^n) i j)

@[simp] theorem coeff_B (M : Matrix ι ι R) (n : Nat) (i j : ι) :
    coeff n (B M i j) = (M^n) i j := by simp [B]

theorem coeff_CB (M : Matrix ι ι R) (n : Nat) (i j : ι) :
    coeff n ((M.map PowerSeries.C * B M) i j) = (M^(n+1)) i j := by
  simp only [Matrix.mul_apply,map_sum,Matrix.map_apply, coeff_C_mul,coeff_B]
  rw [pow_succ',Matrix.mul_apply]

theorem coeff_BC (M : Matrix ι ι R) (n : Nat) (i j : ι) :
    coeff n ((B M * M.map PowerSeries.C) i j) = (M^(n+1)) i j := by
  simp only [Matrix.mul_apply,map_sum,Matrix.map_apply, coeff_mul_C,coeff_B]
  rw [pow_succ,Matrix.mul_apply]

theorem AB (M : Matrix ι ι R) : A M * B M = 1 := by
  rw [A,sub_mul,one_mul,smul_mul_assoc]
  ext i j n
  simp only [Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,coeff_B]
  cases n with
  | zero => simp [Matrix.one_apply,coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [coeff_succ_X_mul,coeff_CB,sub_self]; by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem BA (M : Matrix ι ι R) : B M * A M = 1 := by
  rw [A,mul_sub,mul_one,mul_smul_comm]
  ext i j n
  simp only [Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,coeff_B]
  cases n with
  | zero => simp [Matrix.one_apply,coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [coeff_succ_X_mul,coeff_BC,sub_self]; by_cases h : i = j <;> simp [Matrix.one_apply,h]

def derivativeMatrix (T : Matrix ι ι (PowerSeries R)) :=
  T.map PowerSeries.derivative

theorem derivative_A (M : Matrix ι ι R) :
    derivativeMatrix (A M) = -(M.map PowerSeries.C) := by
  ext i j
  simp only [derivativeMatrix,A,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,map_sub]
  rw [Derivation.leibniz]
  simp [Matrix.one_apply,apply_ite,Algebra.smul_def]

theorem trace_B_derivative (M : Matrix ι ι R) (n : Nat) :
    coeff n (Matrix.trace (B M * derivativeMatrix (A M))) =
      -Matrix.trace (M^(n+1)) := by
  rw [derivative_A, mul_neg, Matrix.trace_neg, map_neg]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,coeff_BC]

theorem const_det (M : Matrix ι ι R) : constantCoeff (A M).det = 1 := by
  rw [RingHom.map_det]
  have h : (A M).map PowerSeries.constantCoeff = 1 := by
    ext i j
    by_cases h : i = j <;> simp [A,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,h]
  change Matrix.det ((A M).map PowerSeries.constantCoeff) = 1
  rw [h,Matrix.det_one]

theorem ghost_trace (M : Matrix ι ι R)
    (jac : derivative (A M).det = (A M).det * Matrix.trace (B M * derivativeMatrix (A M)))
    (n : Nat) (hn : 0<n) :
    coeff n (-X * derivative (A M).det * invOfUnit (A M).det 1) =
      Matrix.trace (M^n) := by
  have hInv : (A M).det * invOfUnit (A M).det 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using const_det M)
  have h : -X * derivative (A M).det * invOfUnit (A M).det 1 =
      -(X * Matrix.trace (B M * derivativeMatrix (A M))) := by
    rw [jac]
    calc
      _ = -(X * Matrix.trace (B M * derivativeMatrix (A M))) *
           ((A M).det * invOfUnit (A M).det 1) := by ring
      _ = _ := by rw [hInv,mul_one]
  rw [h,map_neg]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coeff_succ_X_mul,trace_B_derivative,neg_neg]

theorem adjugate_eq (M : Matrix ι ι R) :
    (A M).adjugate = (A M).det • B M := by
  calc
    _ = B M * (A M * (A M).adjugate) := by rw [← Matrix.mul_assoc,BA,one_mul]
    _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,mul_one]

theorem ghost_trace_adjugate (M : Matrix ι ι R)
    (jac : derivative (A M).det = Matrix.trace ((A M).adjugate * derivativeMatrix (A M)))
    (n : Nat) (hn : 0<n) :
    coeff n (-X * derivative (A M).det * invOfUnit (A M).det 1) =
      Matrix.trace (M^n) := by
  apply ghost_trace M _ n hn
  rw [jac,adjugate_eq,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
end MDResolvent


namespace MDTensor
open PowerSeries
open EneDescent (W mapW)
open scoped Kronecker
universe u v w
variable {R : Type u} [CommRing R]
variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

noncomputable def dSeries {ι : Type*} [Fintype ι] (M : Matrix ι ι R) : PowerSeries R := by
  classical
  exact Matrix.det ((1 : Matrix ι ι (PowerSeries R)) - X (R:=R) • Matrix.map M (C (R:=R)))

lemma dSeries_const {ι : Type*} [Fintype ι] (M : Matrix ι ι R) :
    constantCoeff (dSeries M) = 1 := by
  classical
  unfold dSeries
  rw [RingHom.map_det]
  have h : Matrix.map ((1 : Matrix ι ι (PowerSeries R)) - X (R:=R) • Matrix.map M (C (R:=R))) (constantCoeff (R:=R)) = 1 := by
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  exact (congrArg Matrix.det h).trans Matrix.det_one

noncomputable def D {ι : Type*} [Fintype ι] (M : Matrix ι ι R) : W R :=
  ⟨dSeries M, dSeries_const M⟩

lemma D_nat {S : Type*} [CommRing S] {ι : Type*} [Fintype ι]
    (f : R →+* S) (M : Matrix ι ι R) :
    mapW f (D M) = D (M.map f) := by
  classical
  apply Subtype.ext
  change PowerSeries.map f (dSeries M) = dSeries (M.map f)
  unfold dSeries
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    apply_ite f]

lemma kronecker_pow (M : Matrix ι ι R) (N : Matrix κ κ R)
    [DecidableEq ι] [DecidableEq κ] (n : Nat) :
    (M ⊗ₖ N)^n = (M^n) ⊗ₖ (N^n) := by
  induction n with
  | zero => simp [Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.mul_kronecker_mul]

lemma trace_kron_pow (M : Matrix ι ι R) (N : Matrix κ κ R)
    [DecidableEq ι] [DecidableEq κ] (n : Nat) :
    Matrix.trace ((M ⊗ₖ N)^n) = Matrix.trace (M^n)*Matrix.trace (N^n) := by
  rw [kronecker_pow M N n, Matrix.trace_kronecker]

lemma map_kron {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix ι ι R)
    (N : Matrix κ κ R) : (M ⊗ₖ N).map f = M.map f ⊗ₖ N.map f := by
  ext ij kl
  simp [Matrix.kronecker_apply, Matrix.map_apply]

abbrev U (ι : Type v) (κ : Type w) := MvPolynomial ((ι × ι) ⊕ (κ × κ)) Int
noncomputable def uniM (ι : Type v) (κ : Type w) : Matrix ι ι (U ι κ) :=
  fun i j => MvPolynomial.X (.inl (i,j))
noncomputable def uniN (ι : Type v) (κ : Type w) : Matrix κ κ (U ι κ) :=
  fun i j => MvPolynomial.X (.inr (i,j))

noncomputable def evalMN (M : Matrix ι ι R) (N : Matrix κ κ R) : U ι κ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun ij => M ij.1 ij.2) (fun ij => N ij.1 ij.2))

lemma map_uniM (M : Matrix ι ι R) (N : Matrix κ κ R) :
    (uniM ι κ).map (evalMN M N) = M := by
  ext i j
  simp [uniM, evalMN, Matrix.map_apply]
lemma map_uniN (M : Matrix ι ι R) (N : Matrix κ κ R) :
    (uniN ι κ).map (evalMN M N) = N := by
  ext i j
  simp [uniN, evalMN, Matrix.map_apply]

lemma tensor_descend (M : Matrix ι ι R) (N : Matrix κ κ R)
    (hM : ∀ [DecidableEq ι] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniM ι κ)) = Matrix.trace ((uniM ι κ)^n))
    (hN : ∀ [DecidableEq κ] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniN ι κ)) = Matrix.trace ((uniN ι κ)^n))
    (hMN : ∀ [DecidableEq (ι × κ)] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniM ι κ ⊗ₖ uniN ι κ)) = Matrix.trace ((uniM ι κ ⊗ₖ uniN ι κ)^n)) :
    D (M ⊗ₖ N) = EneMain.P R (D M) (D N) := by
  classical
  let A := uniM ι κ
  let B := uniN ι κ
  have hh : D (A ⊗ₖ B) = EneMain.P (U ι κ) (D A) (D B) := by
    apply EneDescent.ghosts_inj
    intro n hn
    dsimp [A,B]
    rw [hMN n hn, EneMain.pg _ n hn, hM n hn, hN n hn]
    exact trace_kron_pow _ _ n
  have he := congrArg (mapW (evalMN M N)) hh
  rw [D_nat, EneMain.pn, D_nat, D_nat, map_kron] at he
  simpa only [A, B, map_uniM, map_uniN] using he

noncomputable def ePrefix (F : PowerSeries R) (n : Nat) : PowerSeries R :=
  Nat.rec (motive := fun _ => PowerSeries R) 1
    (fun i P => P * (1 - PowerSeries.C (coeff (i+1) P - coeff (i+1) F) * X^(i+1))) n

noncomputable def coordinate (F : PowerSeries R) (i : Nat) : R :=
  coeff (i+1) (ePrefix F i) - coeff (i+1) F

lemma prefix_eq (F : PowerSeries R) (n : Nat) :
    ePrefix F n = EneEuler.«partial» (EneEuler.eCoord F) n := by
  induction n with
  | zero => simp [ePrefix, EneEuler.partial_zero]
  | succ n ih =>
    change ePrefix F n * (1 - C (coordinate F n) * X^(n+1)) = _
    rw [show coordinate F n = EneEuler.eCoord F n by
      unfold coordinate; rw [ih]; exact (EneEuler.eCoord_eq F n).symm,
      ih, EneEuler.partial_succ]
    rfl

lemma coordinate_eq (F : PowerSeries R) : coordinate F = EneEuler.eCoord F := by
  funext i
  unfold coordinate
  rw [prefix_eq]
  exact (EneEuler.eCoord_eq F i).symm

noncomputable def eneProd (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n =>
    PowerSeries.coeff n
      (Finset.prod (Finset.product (Finset.range n) (Finset.range n)) (fun ij =>
        let i := ij.1 + 1
        let j := ij.2 + 1
        let g := Nat.gcd i j
        (1 - PowerSeries.C
          (coordinate F ij.1 ^ (j / g) * coordinate G ij.2 ^ (i / g)) *
          PowerSeries.X (R := R) ^ (i * j / g)) ^ g)))

lemma eneProd_eq (F G : W R) : eneProd F.val G.val = (EneMain.P R F G).val := by
  unfold eneProd
  rw [coordinate_eq, coordinate_eq]
  rfl

lemma tensor_exact (M : Matrix ι ι R) (N : Matrix κ κ R)
    (hM : ∀ [DecidableEq ι] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniM ι κ)) = Matrix.trace ((uniM ι κ)^n))
    (hN : ∀ [DecidableEq κ] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniN ι κ)) = Matrix.trace ((uniN ι κ)^n))
    (hMN : ∀ [DecidableEq (ι × κ)] (n : Nat), 0 < n →
      EneDescent.ghost n (D (uniM ι κ ⊗ₖ uniN ι κ)) = Matrix.trace ((uniM ι κ ⊗ₖ uniN ι κ)^n)) :
    dSeries (M ⊗ₖ N) = eneProd (dSeries M) (dSeries N) := by
  rw [show dSeries M = (D M).val from rfl, show dSeries N = (D N).val from rfl, eneProd_eq]
  exact congrArg Subtype.val (tensor_descend M N hM hN hMN)

end MDTensor

namespace MDMain
open PowerSeries
lemma ghost_trace {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (n : Nat) (hn : 0 < n) :
    EneDescent.ghost n (MDTensor.D M) = Matrix.trace (M^n) := by
  have h := MDResolvent.ghost_trace M (MDJacobi.jacobi _ _ (MDResolvent.AB M)) n hn
  have hd : MDTensor.dSeries M = (MDResolvent.A M).det := by
    unfold MDTensor.dSeries MDResolvent.A
    have hi : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
    rw [← hi]
  change coeff n (-X * derivative (MDTensor.dSeries M) * invOfUnit (MDTensor.dSeries M) 1) = _
  rw [hd]
  exact h
end MDMain


theorem MatrixDirectSumTensorProductAndGhostTrace : (
∀ (R : Type*) [CommRing R],
  let determinantSeries := fun {ι : Type*} [Fintype ι] (M : Matrix ι ι R) =>
    letI : DecidableEq ι := Classical.decEq ι
    Matrix.det (1 - PowerSeries.X (R := R) • Matrix.map M (PowerSeries.C (R := R)))
  let factor := fun (i : Nat) (a : R) =>
    1 - PowerSeries.C a * PowerSeries.X (R := R) ^ i
  let eulerPrefix := fun (F : PowerSeries R) (n : Nat) =>
    Nat.rec (motive := fun _ => PowerSeries R) 1
      (fun i P => P * factor (i + 1)
        (PowerSeries.coeff (i + 1) P - PowerSeries.coeff (i + 1) F)) n
  let eulerCoordinate := fun (F : PowerSeries R) (i : Nat) =>
    PowerSeries.coeff (i + 1) (eulerPrefix F i) - PowerSeries.coeff (i + 1) F
  let eneProduct := fun (F G : PowerSeries R) =>
    PowerSeries.mk (fun n =>
      PowerSeries.coeff n
        (Finset.prod (Finset.product (Finset.range n) (Finset.range n)) (fun ij =>
          let i := ij.1 + 1
          let j := ij.2 + 1
          let g := Nat.gcd i j
          (factor (i * j / g)
            (eulerCoordinate F ij.1 ^ (j / g) * eulerCoordinate G ij.2 ^ (i / g))) ^ g)))
  let ghost := fun (n : Nat) (F : PowerSeries R) =>
    PowerSeries.coeff n
      (-PowerSeries.X (R := R) * PowerSeries.derivative F * PowerSeries.invOfUnit F 1)
  (∀ (ι κ : Type _) [Fintype ι] [Fintype κ] (M : Matrix ι ι R) (N : Matrix κ κ R),
    let FM := determinantSeries M
    let FN := determinantSeries N
    determinantSeries (Matrix.fromBlocks M 0 0 N) = FM * FN) ∧
  (∀ (ι κ : Type _) [Fintype ι] [Fintype κ] (M : Matrix ι ι R) (N : Matrix κ κ R),
    let FM := determinantSeries M
    let FN := determinantSeries N
    determinantSeries (Matrix.kronecker M N) = eneProduct FM FN) ∧
  (∀ (ι : Type _) [Fintype ι] (M : Matrix ι ι R) (n : Nat), 0 < n →
    letI : DecidableEq ι := Classical.decEq ι
    ghost n (determinantSeries M) = Matrix.trace (M ^ n))
) :=
(by
  intro R _ determinantSeries factor eulerPrefix eulerCoordinate eneProduct ghost
  constructor
  · intro ι κ _ _ M N FM FN
    exact MDDet.detSeries_block M N
  constructor
  · intro ι κ _ _ M N FM FN
    exact MDTensor.tensor_exact M N (by intro inst n hn; exact MDMain.ghost_trace _ n hn)
      (by intro inst n hn; exact MDMain.ghost_trace _ n hn) (by intro inst n hn; exact MDMain.ghost_trace _ n hn)
  · intro ι _ M n hn
    letI : DecidableEq ι := Classical.decEq ι
    exact MDMain.ghost_trace M n hn
)
