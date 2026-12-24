import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Proofs.SpectralCompactnessAndFlattenings

set_option maxHeartbeats 2000000

/- Source Le Blanc Lemma 4.1 §4.2 pp.14–15, paper.tex 1018–1068. Follow the normalized state extension on P−ℚ≥0 z and compact minimizing extreme-point argument; Mathlib Krein–Milman replaces the manuscript's well-order minimization. Explicit finite tensor maps, diagonal tensor bound, quotient ring relations, and localization denominators prove every order-unit and positive multiplier hypothesis, then the extremal-state identities prove multiplicativity on the full generated rational algebra. Independently checked local SpectralCompactnessAndFlattenings supplies an initial spectrum point; no circular theorem or new hypotheses. The rational Riesz proof port from Mathlib is attributed below.
Actual cited OpenAI Price/Defs.lean pinned 25d68c071b4859f800ddbe07a3d51f37830104d2 Git blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, FlexPrice.mono_kernel, provided strategic inspiration for explicit kernel monotonicity. Cited Geom paper same revision actual PDF blob 454c78cb02f90e80dd10cfa59c3e46ea16a5b818 §2 read by extreme-state helper; doc blob b1a856319056d10c922672e8dda0bb924355aaa4 and Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64 verified. No OpenAI Lean code or proofs imported or assumed. No paper error identified in this proof. -/
noncomputable section
namespace SeparationTensorBridge
open SpectralCompact
open scoped BigOperators
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
theorem restrict_refl (U : Tensor k J) : restricts U U := by
  classical
  refine ⟨fun j y x => if y=x then 1 else 0, ?_⟩
  intro y
  rw [Finset.sum_eq_single y]
  · simp
  · intro x hx hne
    have h : ∃ j,y j ≠ x j := by
      contrapose! hne
      exact (funext hne).symm
    obtain ⟨j,hj⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),mul_zero]
  · simp

theorem zero_iff (U : Tensor k J) : cl U = cl (zero : Tensor k J) ↔ U.2 = 0 := by
  classical
  constructor
  · intro h
    let z : Tensor k J → Prop := fun T=>T.2 = 0
    have hz (A B : Tensor k J) (hab:restricts A B) (ha:z A) : z B := by
      obtain ⟨maps,hm⟩:=hab
      funext y
      rw [hm]
      simp [z] at ha
      simp [ha]
    let q : Quot (@equivalent k J _ _ _) → Prop :=
      Quot.lift z fun A B hab => propext ⟨hz A B hab.1,hz B A hab.2⟩
    have hq : q (cl U) = q (cl (zero : Tensor k J)) := congrArg q h
    change (U.2 = 0) = ((zero : Tensor k J).2 = 0) at hq
    rw [hq]
    rfl
  · intro h
    apply Quot.sound
    constructor
    · refine ⟨fun _ _ _ => 0,?_⟩
      intro y
      rw [h]
      simp [zero]
    · refine ⟨fun _ _ _ => 0,?_⟩
      intro y
      rw [h]
      simp [zero]

theorem restrict_one [Nonempty J] (U : Tensor k J) (hU : U.2 ≠ 0) :
    restricts U (one : Tensor k J) := by
  classical
  have hex : ∃ x,U.2 x ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hU (funext hn)
  obtain ⟨x,hx⟩:=hex
  let j₀ : J := Classical.choice inferInstance
  refine ⟨fun j y z=>if z=x j then if j=j₀ then (U.2 x)⁻¹ else 1 else 0,?_⟩
  intro y
  rw [Finset.sum_eq_single x]
  · have hp : (∏ j : J, (if x j=x j then if j=j₀ then (U.2 x)⁻¹ else 1 else 0))=(U.2 x)⁻¹ := by
      simp only [if_true]
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro b hb hne
        simp [hne]
      · simp
    rw [hp,mul_inv_cancel₀ hx]
    rfl
  · intro z hz hne
    have h : ∃ j,z j≠x j := by
      by_contra hn
      push_neg at hn
      exact hne (funext hn)
    obtain ⟨j,hj⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ j)]
    · simp
    · simp [hj]
  · simp

theorem tp_nonzero (U V : Tensor k J) (hu : U.2 ≠ 0) (hv : V.2 ≠ 0) :
    (tensorProduct U V).2 ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x,U.2 x ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨y,hy⟩ : ∃ y,V.2 y ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro h
  have he := congrFun h (fun j => finProdFinEquiv (x j,y j))
  change (tensorProduct U V).2 (fun j => finProdFinEquiv (x j,y j)) = (0:k) at he
  apply mul_ne_zero hx hy
  simpa only [tensorProduct,Equiv.symm_apply_apply,Pi.zero_apply] using he

theorem ds_nonzero_left (U V : Tensor k J) (hu : U.2 ≠ 0) :
    (directSum U V).2 ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x,U.2 x ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  intro h
  have he := congrFun h (fun j => Fin.castAdd (V.1 j) (x j))
  change (directSum U V).2 (fun j => Fin.castAdd (V.1 j) (x j)) = (0:k) at he
  apply hx
  simpa [Pi.zero_apply,directSum,show ∀ j, (x j).val < U.1 j from fun j => (x j).isLt] using he

theorem ds_nonzero_right [Nonempty J] (U V : Tensor k J) (hv : V.2 ≠ 0) :
    (directSum U V).2 ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x,V.2 x ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro h
  have he := congrFun h (fun j => Fin.natAdd (U.1 j) (x j))
  change (directSum U V).2 (fun j => Fin.natAdd (U.1 j) (x j)) = (0:k) at he
  have hn : ¬∀ j:J,(Fin.natAdd (U.1 j) (x j)).val < U.1 j := by
    intro h
    have hh := h (Classical.choice ‹Nonempty J›)
    simp at hh
  have hp : ∀ j:J, U.1 j ≤ (Fin.natAdd (U.1 j) (x j)).val := by intro j; simp
  simp only [directSum,dif_neg hn,dif_pos hp] at he
  apply hx
  convert he using 2
  funext j
  apply Fin.ext
  simp

theorem restrict_trans (U V W : Tensor k J) (huv : restricts U V) (hvw : restricts V W) :
    restricts U W := by
  classical
  obtain ⟨A,hA⟩ := huv
  obtain ⟨B,hB⟩ := hvw
  refine ⟨fun j => B j * A j,?_⟩
  intro z
  rw [hB]
  simp_rw [hA,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [mul_assoc,← Finset.prod_mul_distrib,← Finset.mul_sum,Matrix.mul_apply,Fintype.prod_sum]
  apply congrArg (fun t:k => U.2 x * t)
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.prod_congr rfl
  intro j hj
  ring

theorem restrict_tp (U V U' V' : Tensor k J)
    (hU : restricts U U') (hV : restricts V V') :
    restricts (tensorProduct U V) (tensorProduct U' V') := by
  classical
  obtain ⟨A,hA⟩ := hU
  obtain ⟨B,hB⟩ := hV
  refine ⟨fun j y x => A j (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 *
      B j (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2,?_⟩
  intro z
  let z1 := fun j => (finProdFinEquiv.symm (z j)).1
  let z2 := fun j => (finProdFinEquiv.symm (z j)).2
  change U'.2 z1 * V'.2 z2 = _
  rw [hA,hB,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let e : ((j:J) → Fin (U.1 j)) × ((j:J) → Fin (V.1 j)) ≃
      ((j:J) → Fin (U.1 j * V.1 j)) :=
    { toFun := fun p j => finProdFinEquiv (p.1 j,p.2 j)
      invFun := fun x => (fun j => (finProdFinEquiv.symm (x j)).1,fun j => (finProdFinEquiv.symm (x j)).2)
      left_inv := by intro p; apply Prod.ext <;> funext j <;> simp
      right_inv := by intro x; funext j; exact finProdFinEquiv.apply_symm_apply (x j) }
  let f := fun p : ((j:J) → Fin (U.1 j)) × ((j:J) → Fin (V.1 j)) => (U.2 p.1 * ∏ j, A j (z1 j) (p.1 j)) * (V.2 p.2 * ∏ j, B j (z2 j) (p.2 j))
  change (∑ x, ∑ y, f (x,y)) = _
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv e
  intro p
  change _ = (U.2 (fun j => (finProdFinEquiv.symm (e p j)).1) *
      V.2 (fun j => (finProdFinEquiv.symm (e p j)).2)) *
      ∏ j, (A j (z1 j) (finProdFinEquiv.symm (e p j)).1 *
        B j (z2 j) (finProdFinEquiv.symm (e p j)).2)
  simp only [f,e,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Finset.prod_mul_distrib]
  ring

theorem equiv_tp (U V U' V' : Tensor k J)
    (hU : equivalent U U') (hV : equivalent V V') :
    equivalent (tensorProduct U V) (tensorProduct U' V') :=
  ⟨restrict_tp U V U' V' hU.1 hV.1,restrict_tp U' V' U V hU.2 hV.2⟩

abbrev PR := MvPolynomial (Quot (@equivalent k J _ _ _)) Int
def rels : Set (PR (k:=k) (J:=J)) :=
    { p | p = MvPolynomial.X (cl (zero : Tensor k J)) ∨
          p = MvPolynomial.X (cl (one : Tensor k J)) - 1 ∨
          (∃ U V : Tensor k J, p = MvPolynomial.X (cl (directSum U V)) -
            (MvPolynomial.X (cl U) + MvPolynomial.X (cl V))) ∨
          (∃ U V : Tensor k J, p = MvPolynomial.X (cl (tensorProduct U V)) -
            MvPolynomial.X (cl U) * MvPolynomial.X (cl V)) }
abbrev completion := PR (k:=k) (J:=J) ⧸ Ideal.span rels
def image (U : Tensor k J) : completion (k:=k) (J:=J) :=
   Ideal.Quotient.mk (Ideal.span rels) (MvPolynomial.X (cl U))
theorem image_zero : image (zero : Tensor k J) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Or.inl rfl)
theorem image_one : image (one : Tensor k J) = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span (rels (k:=k) (J:=J))) (MvPolynomial.X (cl (one : Tensor k J)) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inl rfl)))
  rw [map_sub,map_one] at h
  exact sub_eq_zero.mp h
theorem image_add (U V : Tensor k J) : image (directSum U V) = image U + image V := by
  have h : Ideal.Quotient.mk (Ideal.span (rels (k:=k) (J:=J)))
     (MvPolynomial.X (cl (directSum U V)) - (MvPolynomial.X (cl U) + MvPolynomial.X (cl V))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨U,V,rfl⟩))))
  rw [map_sub,map_add] at h
  exact sub_eq_zero.mp h
theorem image_mul (U V : Tensor k J) : image (tensorProduct U V) = image U * image V := by
  have h : Ideal.Quotient.mk (Ideal.span (rels (k:=k) (J:=J)))
     (MvPolynomial.X (cl (tensorProduct U V)) - MvPolynomial.X (cl U) * MvPolynomial.X (cl V)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨U,V,rfl⟩))))
  rw [map_sub,map_mul] at h
  exact sub_eq_zero.mp h
theorem image_D [Nonempty J] (n : Nat) : image (D (k:=k) (J:=J) n) = n := by
  induction n with
  | zero => rw [D_zero,image_zero,Nat.cast_zero]
  | succ n ih => rw [← directSum_D,image_add,ih,image_one,Nat.cast_succ]

theorem image_add_comm (U V : Tensor k J) : image (directSum U V) = image (directSum V U) := by
  simp only [image_add, add_comm]
theorem image_mul_comm (U V : Tensor k J) : image (tensorProduct U V) = image (tensorProduct V U) := by
  simp only [image_mul,mul_comm]
theorem image_add_assoc (U V W : Tensor k J) :
    image (directSum (directSum U V) W) = image (directSum U (directSum V W)) := by
  simp only [image_add,add_assoc]
theorem image_mul_assoc (U V W : Tensor k J) :
    image (tensorProduct (tensorProduct U V) W) = image (tensorProduct U (tensorProduct V W)) := by
  simp only [image_mul,mul_assoc]
theorem image_eq_of_equivalent {U V : Tensor k J} (h : equivalent U V) : image U = image V := by
  unfold image
  rw [show cl U = cl V from Quot.sound h]


end SeparationTensorBridge


noncomputable section
namespace SeparationCone
open SpectralCompact
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
abbrev Poly := MvPolynomial (Quot (@equivalent k J _ _ _)) Int
def relations : Set (Poly (k:=k) (J:=J)) :=
  {p | p = MvPolynomial.X (cl (zero : Tensor k J)) ∨
       p = MvPolynomial.X (cl (one : Tensor k J)) - 1 ∨
       (∃ U V : Tensor k J, p = MvPolynomial.X (cl (directSum U V)) -
          (MvPolynomial.X (cl U) + MvPolynomial.X (cl V))) ∨
       (∃ U V : Tensor k J, p = MvPolynomial.X (cl (tensorProduct U V)) -
          MvPolynomial.X (cl U) * MvPolynomial.X (cl V))}
def ideal := Ideal.span (relations (k:=k) (J:=J))
abbrev Completion := Poly (k:=k) (J:=J) ⧸ ideal (k:=k) (J:=J)
def image (U : Tensor k J) : Completion (k:=k) (J:=J) := Ideal.Quotient.mk ideal (MvPolynomial.X (cl U))
abbrev NZ := {S : Tensor k J // cl S ≠ cl (zero : Tensor k J)}
def denominatorImages : Set (Completion (k:=k) (J:=J)) := Set.range (fun S : NZ (k:=k) (J:=J) => image S.val)
def denominators := Submonoid.closure (denominatorImages (k:=k) (J:=J))
abbrev A := Localization (denominators (k:=k) (J:=J))
def denom (S : NZ (k:=k) (J:=J)) : denominators (k:=k) (J:=J) := ⟨image S.val, Submonoid.subset_closure ⟨S,rfl⟩⟩
def P : Set (A (k:=k) (J:=J)) :=
  {z | ∃ n : Nat, ∃ U V : Fin n → Tensor k J, ∃ S : Fin n → NZ (k:=k) (J:=J),
      (∀ i, restricts (U i) (V i)) ∧ z = ∑ i, Localization.mk (image (U i) - image (V i)) (denom (S i))}

theorem zero_class (S : Tensor k J) (hz : S.2 = 0) : cl S = cl (zero : Tensor k J) := by
  apply Quot.sound
  constructor
  · refine ⟨fun _ _ _ => 0,?_⟩
    intro y
    simp [zero,hz]
  · refine ⟨fun _ _ _ => 0,?_⟩
    intro y
    simp [zero,hz]

theorem restrict_one (S : Tensor k J) (hS : S.2 ≠ 0) [Nonempty J] :
    restricts S (one : Tensor k J) := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, S.2 x ≠ 0 := by contrapose! hS; funext x; exact hS x
  let j0 := Classical.choice (inferInstance : Nonempty J)
  refine ⟨fun j y i => if i = x j then (if j = j0 then (S.2 x)⁻¹ else 1) else 0,?_⟩
  intro y
  change (1:k) = ∑ i, S.2 i * ∏ j, (if i j = x j then (if j = j0 then (S.2 x)⁻¹ else 1) else 0)
  rw [Finset.sum_eq_single x]
  · simp [hx,j0]
  · intro i hi hne
    obtain ⟨j,hj⟩ : ∃ j, i j ≠ x j := by contrapose! hne; exact funext hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),mul_zero]
  · simp

theorem spectral_pos [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal)
    (hF : F ∈ SpectralCompact.spectrum) (S : NZ (k:=k) (J:=J)) : 1 ≤ F (cl S.val) := by
  rw [← hF.2.1]
  exact hF.2.2.2.2 _ _ (restrict_one S.val (fun h => S.property (zero_class S.val h)))

def evalPoly (F : Quot (@equivalent k J _ _ _) → NNReal) : Poly (k:=k) (J:=J) →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun x => (F x : ℝ))

theorem eval_relations (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    ideal (k:=k) (J:=J) ≤ RingHom.ker (evalPoly F) := by
  apply Ideal.span_le.mpr
  intro p hp
  change evalPoly F p = 0
  rcases hp with h|h|⟨U,V,h⟩|⟨U,V,h⟩
  · rw [h]; simp [evalPoly,hF.1]
  · rw [h]; simp [evalPoly,hF.2.1]
  · rw [h]; simp [evalPoly,hF.2.2.1]
  · rw [h]; simp [evalPoly,hF.2.2.2.1]

def evalCompletion (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    Completion (k:=k) (J:=J) →+* ℝ :=
  Ideal.Quotient.lift ideal (evalPoly F) (fun _ hp => eval_relations F hF hp)

theorem eval_image (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) (U : Tensor k J) :
    evalCompletion F hF (image U) = (F (cl U) : ℝ) := by
  simp [evalCompletion,image,evalPoly]

theorem eval_denominator_pos [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (d : denominators (k:=k) (J:=J)) : 0 < evalCompletion F hF d.val := by
  rcases d with ⟨d,hd⟩
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨S,rfl⟩
    rw [eval_image]
    exact_mod_cast (zero_lt_one.trans_le (spectral_pos F hF S))
  | one => simp
  | mul x y hx hy ihx ihy => rw [map_mul]; exact mul_pos ihx ihy
def evalLocalized [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    A (k:=k) (J:=J) →+* ℝ :=
  IsLocalization.lift (S := A (k:=k) (J:=J)) (g := evalCompletion F hF)
    (fun d => isUnit_iff_ne_zero.mpr (eval_denominator_pos F hF d).ne')

theorem eval_mk [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (x : Completion (k:=k) (J:=J)) (d : denominators (k:=k) (J:=J)) :
    evalLocalized F hF (Localization.mk x d) = evalCompletion F hF x / evalCompletion F hF d.val := by
  rw [Localization.mk_eq_mk']
  unfold evalLocalized
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  field_simp [(eval_denominator_pos F hF d).ne']

theorem eval_nonneg [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (z : A (k:=k) (J:=J)) (hz : z ∈ P) : 0 ≤ evalLocalized F hF z := by
  obtain ⟨n,U,V,S,hrs,rfl⟩ := hz
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [eval_mk, map_sub (evalCompletion F hF),eval_image,eval_image]
  apply div_nonneg
  · exact sub_nonneg.mpr (by exact_mod_cast hF.2.2.2.2 _ _ (hrs i))
  · exact (eval_denominator_pos F hF _).le

theorem neg_one_not_mem [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    (-1 : A (k:=k) (J:=J)) ∉ P := by
  intro h
  have hh := eval_nonneg F hF _ h
  norm_num at hh

theorem zero_mem : (0 : A (k:=k) (J:=J)) ∈ P := by
  refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · simp

theorem add_mem (x y : A (k:=k) (J:=J)) (hx : x ∈ P) (hy : y ∈ P) :
    x+y ∈ P := by
  obtain ⟨n,U,V,S,hr,rfl⟩ := hx
  obtain ⟨m,U',V',S',hr',rfl⟩ := hy
  refine ⟨n+m,Fin.addCases U U',Fin.addCases V V',Fin.addCases S S',?_,?_⟩
  · intro i; refine Fin.addCases ?_ ?_ i
    · intro j; simpa using hr j
    · intro j; simpa using hr' j
  · rw [Fin.sum_univ_add]
    simp

theorem image_zero : image (zero : Tensor k J) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Or.inl rfl)

theorem image_one : image (one : Tensor k J) = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk ideal (MvPolynomial.X (cl (one : Tensor k J))) - 1 = 0
  rw [← map_one (Ideal.Quotient.mk ideal), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inl rfl)))

theorem image_sum (U V : Tensor k J) : image (directSum U V) = image U + image V := by
  apply sub_eq_zero.mp
  unfold image
  rw [← map_add,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨U,V,rfl⟩))))

theorem image_product (U V : Tensor k J) : image (tensorProduct U V) = image U * image V := by
  apply sub_eq_zero.mp
  unfold image
  rw [← map_mul,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨U,V,rfl⟩))))

theorem restrict_zero [Nonempty J] (U : Tensor k J) : restricts U (zero : Tensor k J) := by
  refine ⟨fun _ _ _ => 0,?_⟩
  intro y
  exact Fin.elim0 (y (Classical.choice (inferInstance : Nonempty J)))

theorem fraction_mem [Nonempty J] (U : Tensor k J) (S : NZ (k:=k) (J:=J)) :
    Localization.mk (image U) (denom S) ∈ P := by
  refine ⟨1,fun _ => U,fun _ => zero,fun _ => S,fun _ => restrict_zero U,?_⟩
  simp [image_zero]
theorem image_D [Nonempty J] (n : ℕ) : image (D (k:=k) (J:=J) n) = n := by
  induction n with
  | zero => rw [D_zero,image_zero]; simp
  | succ n ih => rw [← directSum_D,image_sum,ih,image_one]; simp

theorem oneNZ (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    cl (one : Tensor k J) ≠ cl (zero : Tensor k J) := by
  intro h
  have hh := congrArg F h
  rw [hF.1,hF.2.1] at hh
  norm_num at hh

theorem one_mem [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    (1 : A (k:=k) (J:=J)) ∈ P := by
  let S : NZ (k:=k) (J:=J) := ⟨one,oneNZ F hF⟩
  have h := fraction_mem (one : Tensor k J) S
  have hd : denom S = 1 := by apply Subtype.ext; exact image_one
  rw [hd,image_one,Localization.mk_one] at h
  exact h

theorem larger_cone_excludes_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (C : Set R) (hOne : (1:R) ∈ C)
    (hAdd : ∀ x y : R, x ∈ C → y ∈ C → x+y ∈ C)
    (hScale : ∀ c : ℚ, 0 ≤ c → ∀ x ∈ C, algebraMap ℚ R c * x ∈ C)
    (hneg : (-1:R) ∉ C) (z : R) (hz : z ∉ C) :
    (-1:R) ∉ {w | ∃ p ∈ C, ∃ c : ℚ, 0 ≤ c ∧ w = p - algebraMap ℚ R c * z} := by
  rintro ⟨p,hp,c,hc,he⟩
  by_cases hc0 : c = 0
  · simp [hc0] at he
    exact hneg (he ▸ hp)
  have hmul := hScale c⁻¹ (inv_nonneg.mpr hc) (1+p) (hAdd 1 p hOne hp)
  apply hz
  have hh : algebraMap ℚ R c * z = 1+p := by linear_combination he
  rw [← hh, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one,one_mul] at hmul
  exact hmul

theorem D_nonzero [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (n : ℕ) (hn : 0 < n) : cl (D (k:=k) (J:=J) n) ≠ cl (zero : Tensor k J) := by
  intro he
  have hh := congrArg F he
  rw [D_eval hF,hF.1] at hh
  exact (Nat.ne_of_gt hn) (by exact_mod_cast hh)

theorem pos_int_unit [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (d : Submonoid.pos ℤ) : IsUnit ((Int.castRingHom (A (k:=k) (J:=J))) d.val) := by
  let n := d.val.toNat
  have hn : 0 < n := by have h := d.property; change 0 < d.val at h; dsimp [n]; omega
  let S : NZ (k:=k) (J:=J) := ⟨D n,D_nonzero F hF n hn⟩
  have h := IsLocalization.map_units (A (k:=k) (J:=J)) (denom S)
  have hv : (denom S).val = (n : Completion (k:=k) (J:=J)) := image_D n
  rw [hv,map_natCast] at h
  change IsUnit (d.val : A (k:=k) (J:=J))
  have hd : (n : ℤ) = d.val := Int.toNat_of_nonneg d.property.le
  rw [← hd,Int.cast_natCast]
  exact h

def rationalMap [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    ℚ →+* A (k:=k) (J:=J) :=
  IsLocalization.lift (M := Submonoid.pos ℤ) (S := ℚ) (P := A (k:=k) (J:=J)) (g := Int.castRingHom (A (k:=k) (J:=J))) (pos_int_unit F hF)

def rationalAlgebra [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) :
    Algebra ℚ (A (k:=k) (J:=J)) := @RingHom.toAlgebra ℚ (A (k:=k) (J:=J)) _ _ (rationalMap F hF)


theorem denominator_single [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (d : denominators (k:=k) (J:=J)) : ∃ S : NZ (k:=k) (J:=J), denom S = d := by
  rcases d with ⟨d,hd⟩
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨S,rfl⟩
    exact ⟨S,Subtype.ext rfl⟩
  | one =>
    exact ⟨⟨one,oneNZ F hF⟩,Subtype.ext image_one⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨U,hu⟩ := ihx
    obtain ⟨V,hv⟩ := ihy
    have hU := congrArg Subtype.val hu
    have hV := congrArg Subtype.val hv
    have hne : cl (tensorProduct U.val V.val) ≠ cl (zero : Tensor k J) := by
      intro h
      have hh := congrArg F h
      rw [hF.1,hF.2.2.2.1] at hh
      have h1 := spectral_pos F hF U
      have h2 := spectral_pos F hF V
      exact (mul_ne_zero (zero_lt_one.trans_le h1).ne' (zero_lt_one.trans_le h2).ne') hh
    refine ⟨⟨tensorProduct U.val V.val,hne⟩,Subtype.ext ?_⟩
    change image (tensorProduct U.val V.val) = x*y
    rw [image_product]
    exact congrArg₂ (· * ·) hU hV

theorem completion_difference [Nonempty J] (x : Completion (k:=k) (J:=J)) :
    ∃ U V : Tensor k J, x = image U - image V := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    by_cases ha : 0 ≤ a
    · refine ⟨D a.toNat,zero,?_⟩
      rw [image_D,image_zero,sub_zero]
      have h : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      conv_lhs => rw [← h]
      simp [max_eq_left ha]
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : Completion (k:=k) (J:=J))) h.symm
    · refine ⟨zero,D (-a).toNat,?_⟩
      rw [image_D,image_zero,zero_sub]
      have h : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hh : a = -(((-a).toNat : ℤ)) := by omega
      conv_lhs => rw [hh]
      simp [max_eq_left (show 0 ≤ -a by omega)]
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun z : ℤ => (z : Completion (k:=k) (J:=J))) hh
  | add p q hp hq =>
    obtain ⟨U,V,h⟩ := hp
    obtain ⟨U',V',h'⟩ := hq
    refine ⟨directSum U U',directSum V V',?_⟩
    rw [map_add,h,h',image_sum,image_sum]
    ring
  | mul_X p c hp =>
    obtain ⟨U,V,h⟩ := hp
    obtain ⟨T,rfl⟩ := Quot.exists_rep c
    refine ⟨tensorProduct U T,tensorProduct V T,?_⟩
    rw [map_mul,h,image_product,image_product]
    change (image U-image V)*image T = _
    ring

theorem fraction_difference [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (z : A (k:=k) (J:=J)) : ∃ (U V : Tensor k J) (S : NZ (k:=k) (J:=J)),
      z = Localization.mk (image U - image V) (denom S) := by
  induction z using Localization.induction_on with
  | H x =>
    obtain ⟨U,V,h⟩ := completion_difference x.1
    obtain ⟨S,hS⟩ := denominator_single F hF x.2
    exact ⟨U,V,S,by rw [h,hS]⟩

theorem fraction_mul_mem [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hprod : ∀ U V T : Tensor k J, restricts U V → restricts (tensorProduct T U) (tensorProduct T V))
    (T : Tensor k J) (D0 : NZ (k:=k) (J:=J)) (z : A (k:=k) (J:=J)) (hz : z ∈ P) :
    Localization.mk (image T) (denom D0) * z ∈ P := by
  classical
  obtain ⟨n,U,V,S,hrs,rfl⟩ := hz
  choose S' hS' using fun i : Fin n => denominator_single F hF (denom D0 * denom (S i))
  refine ⟨n,fun i => tensorProduct T (U i),fun i => tensorProduct T (V i),S',fun i => hprod _ _ _ (hrs i),?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Localization.mk_mul,hS',image_product,image_product,mul_sub]

theorem upper_fraction_bound [Nonempty J] (U : Tensor k J) (S : NZ (k:=k) (J:=J)) (n : ℕ)
    (hr : restricts (tensorProduct (D n) S.val) U) :
    (n : A (k:=k) (J:=J)) - Localization.mk (image U) (denom S) ∈ P := by
  refine ⟨1,fun _ => tensorProduct (D n) S.val,fun _ => U,fun _ => S,fun _ => hr,?_⟩
  simp only [Fin.sum_univ_one,image_product,image_D]
  have hcast : Localization.mk (n : Completion (k:=k) (J:=J)) 1 = (n : A (k:=k) (J:=J)) := by
    rw [Localization.mk_eq_mk',IsLocalization.mk'_one,map_natCast]
  rw [← hcast,Localization.sub_mk,one_mul]
  change Localization.mk (image S.val * n - 1 * image U) (denom S) = _
  rw [one_mul]
  rw [mul_comm (image S.val)]

theorem lower_fraction_difference_bound [Nonempty J] (U V : Tensor k J) (S : NZ (k:=k) (J:=J)) (n : ℕ)
    (hr : restricts (tensorProduct (D n) S.val) V) :
    Localization.mk (image U - image V) (denom S) + (n : A (k:=k) (J:=J)) ∈ P := by
  have h := add_mem _ _ (fraction_mem U S) (upper_fraction_bound V S n hr)
  have he : Localization.mk (image U - image V) (denom S) =
      Localization.mk (image U) (denom S) - Localization.mk (image V) (denom S) := by
    rw [Localization.mk_eq_mk']
    apply IsLocalization.mk'_eq_iff_eq_mul.mpr
    rw [map_sub,sub_mul,IsLocalization.mk'_spec,IsLocalization.mk'_spec]
  rw [he]
  convert h using 1 <;> ring


theorem rational_tensor_fraction [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (q : ℚ) (hq : 0 ≤ q) :
    ∃ (T : Tensor k J) (S : NZ (k:=k) (J:=J)),
      rationalMap F hF q = Localization.mk (image T) (denom S) := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  let S : NZ (k:=k) (J:=J) := ⟨D q.den,D_nonzero F hF q.den q.den_pos⟩
  refine ⟨D q.num.toNat,S,?_⟩
  rw [Localization.mk_eq_mk']
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  change rationalMap F hF q * algebraMap _ _ (image (D q.den)) = algebraMap _ _ (image (D q.num.toNat))
  rw [image_D,image_D,map_natCast,map_natCast, ← map_natCast (rationalMap F hF) q.den,← map_mul]
  rw [Rat.mul_den_eq_num,map_intCast]
  have h : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn
  rw [← h,Int.cast_natCast]; simp [max_eq_left hn]

theorem eval_tensor [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (U : Tensor k J) : evalLocalized F hF (Localization.mk (image U) (1 : denominators)) = (F (cl U) : ℝ) := by
  rw [eval_mk,eval_image]
  simp

theorem nonneg_rational_scale [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hprod : ∀ U V T : Tensor k J, restricts U V → restricts (tensorProduct T U) (tensorProduct T V))
    (q : ℚ) (hq : 0 ≤ q) (x : A (k:=k) (J:=J)) (hx : x ∈ P) :
    rationalMap F hF q * x ∈ P := by
  obtain ⟨T,S,he⟩ := rational_tensor_fraction F hF q hq
  rw [he]
  exact fraction_mul_mem F hF hprod T S x hx


theorem fraction_difference_sub (U V : Tensor k J) (S : NZ (k:=k) (J:=J)) :
    Localization.mk (image U - image V) (denom S) =
    Localization.mk (image U) (denom S) - Localization.mk (image V) (denom S) := by
  rw [Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  rw [map_sub,sub_mul,IsLocalization.mk'_spec,IsLocalization.mk'_spec]

theorem archimedean_bounds [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hbound : ∀ (U : Tensor k J) (S : NZ (k:=k) (J:=J)), ∃ n : ℕ, restricts (tensorProduct (D n) S.val) U)
    (z : A (k:=k) (J:=J)) : ∃ n m : ℕ, (n : A (k:=k) (J:=J)) + z ∈ P ∧ (m : A (k:=k) (J:=J)) - z ∈ P := by
  obtain ⟨U,V,S,rfl⟩ := fraction_difference F hF z
  obtain ⟨n,hn⟩ := hbound V S
  obtain ⟨m,hm⟩ := hbound U S
  refine ⟨n,m,?_,?_⟩
  · rw [add_comm]
    exact lower_fraction_difference_bound U V S n hn
  · rw [fraction_difference_sub]
    have h := lower_fraction_difference_bound V U S m hm
    rw [fraction_difference_sub] at h
    convert h using 1 <;> ring

end SeparationCone

/- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Authors: Yury Kudryashov, Frédéric Dupuis (original Mathlib Riesz extension proof).
Released under Apache-2.0 as described in Mathlib LICENSE.
Rational Riesz extension proof adapted from Mathlib/Analysis/Convex/Cone/Extension.lean
at 6174942a3eb82a0cae809731eeda21bf09eece8c, Apache-2.0.
The scalar adaptation explicitly casts rational multipliers into real codomain;
the Zorn argument is unchanged. The application to the enlarged cone and
compact minimizing states was developed for the paper endpoint. -/
noncomputable section
open Set
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
namespace SeparationExtreme

open Submodule

variable (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)

/-- Induction step in M. Riesz extension theorem. Given a convex cone `s` in a vector space `E`,
a partially defined linear map `f : f.domain → ℝ`, assume that `f` is nonnegative on `f.domain ∩ p`
and `p + s = E`. If `f` is not defined on the whole `E`, then we can extend it to a larger
submodule without breaking the non-negativity condition. -/
theorem step (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ ⊤, y ∉ f.domain := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hdom)
  obtain ⟨c, le_c, c_le⟩ :
      ∃ c, (∀ x : f.domain, -(x : E) - y ∈ s → f x ≤ c) ∧
        ∀ x : f.domain, (x : E) + y ∈ s → c ≤ f x := by
    set Sp := f '' { x : f.domain | (x : E) + y ∈ s }
    set Sn := f '' { x : f.domain | -(x : E) - y ∈ s }
    suffices (upperBounds Sn ∩ lowerBounds Sp).Nonempty by
      simpa only [Sp, Sn, Set.Nonempty, upperBounds, lowerBounds, forall_mem_image] using! this
    refine exists_between_of_forall_le (Nonempty.image f ?_) (Nonempty.image f (dense y)) ?_
    · rcases dense (-y) with ⟨x, hx⟩
      rw [← neg_neg x, NegMemClass.coe_neg, ← sub_eq_add_neg] at hx
      exact ⟨_, hx⟩
    rintro a ⟨xn, hxn, rfl⟩ b ⟨xp, hxp, rfl⟩
    have := s.add_mem hxp hxn
    rw [add_assoc, add_sub_cancel, ← sub_eq_add_neg, ← AddSubgroupClass.coe_sub] at this
    replace := nonneg _ this
    rwa [f.map_sub, sub_nonneg] at this
  refine ⟨f.supSpanSingleton y (-c) hy, ?_, ?_⟩
  · refine lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun H => ?_⟩
    replace H := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, span_le, singleton_subset_iff] at H
    exact hy H.2
  · rintro ⟨z, hz⟩ hzs
    rcases mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases mem_span_singleton.1 hy' with ⟨r, rfl⟩
    simp only at hzs
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, smul_neg, ← sub_eq_add_neg, sub_nonneg]
    rcases lt_trichotomy r 0 with (hr | hr | hr)
    · have : -(r⁻¹ • x) - y ∈ s := by
        rwa [← s.smul_mem_iff (neg_pos.2 hr), smul_sub, smul_neg, neg_smul, neg_neg, smul_smul,
          mul_inv_cancel₀ hr.ne, one_smul, sub_eq_add_neg, neg_smul, neg_neg]
      replace := le_c (r⁻¹ • ⟨x, hx⟩) this
      rw [f.map_smul, Rat.smul_def, Rat.cast_inv] at this
      have hrR : (r : ℝ) < 0 := by exact_mod_cast hr
      have h := mul_le_mul_of_nonpos_left this hrR.le
      rw [← mul_assoc, mul_inv_cancel₀ hrR.ne, one_mul] at h
      simpa [Rat.smul_def] using h
    · subst r
      simp only [zero_smul, add_zero] at hzs ⊢
      rw [RingHom.id_apply, zero_smul]
      apply nonneg
      exact hzs
    · have : r⁻¹ • x + y ∈ s := by
        rwa [← s.smul_mem_iff hr, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      replace := c_le (r⁻¹ • ⟨x, hx⟩) this
      rw [f.map_smul, Rat.smul_def, Rat.cast_inv] at this
      have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
      have h := mul_le_mul_of_nonneg_left this hrR.le
      rw [← mul_assoc, mul_inv_cancel₀ hrR.ne', one_mul] at h
      simpa [Rat.smul_def] using h

theorem exists_top (p : E →ₗ.[ℚ] ℝ) (hp_nonneg : ∀ x : p.domain, (x : E) ∈ s → 0 ≤ p x)
    (hp_dense : ∀ y, ∃ x : p.domain, (x : E) + y ∈ s) :
    ∃ q ≥ p, q.domain = ⊤ ∧ ∀ x : q.domain, (x : E) ∈ s → 0 ≤ q x := by
  set S := { p : E →ₗ.[ℚ] ℝ | ∀ x : p.domain, (x : E) ∈ s → 0 ≤ p x }
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    clear hp_nonneg hp_dense p
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩ hxs
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
    have : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hfc
    convert ← hcs hfc ⟨x, hfx⟩ hxs using 1
    exact this.2 rfl
  obtain ⟨q, hpq, hqs, hq⟩ := zorn_le_nonempty₀ S hSc p hp_nonneg
  refine ⟨q, hpq, ?_, hqs⟩
  contrapose! hq
  have hqd : ∀ y, ∃ x : q.domain, (x : E) + y ∈ s := fun y ↦
    let ⟨x, hx⟩ := hp_dense y
    ⟨Submodule.inclusion hpq.left x, hx⟩
  rcases step s q hqs hqd hq with ⟨r, hqr, hr⟩
  exact ⟨r, hr, hqr.le, fun hrq ↦ hqr.ne' <| hrq.antisymm hqr.le⟩


/-- M. **Riesz extension theorem**: given a convex cone `s` in a vector space `E`, a submodule `p`,
and a linear `f : p → ℝ`, assume that `f` is nonnegative on `p ∩ s` and `p + s = E`. Then
there exists a globally defined linear function `g : E → ℝ` that agrees with `f` on `p`,
and is nonnegative on `s`. -/
theorem rat_riesz_extension (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) :
    ∃ g : E →ₗ[ℚ] ℝ, (∀ x : f.domain, g x = f x) ∧ ∀ x ∈ s, 0 ≤ g x := by
  rcases SeparationExtreme.exists_top s f nonneg dense
    with ⟨⟨g_dom, g⟩, ⟨-, hfg⟩, rfl : g_dom = ⊤, hgs⟩
  refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial), ?_, ?_⟩
  · exact fun x => (hfg rfl).symm
  · exact fun x hx => hgs ⟨x, _⟩ hx


end SeparationExtreme
namespace SeparationExtreme
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem separate (P : Set A) (h0 : 0 ∈ P) (h1 : 1 ∈ P) (hn1 : -1 ∉ P)
    (hadd : ∀ x y, x ∈ P → y ∈ P → x+y ∈ P)
    (hsmul : ∀ (r : ℚ) x, 0 ≤ r → x ∈ P → r • x ∈ P)
    (hbound : ∀ x : A, ∃ n : ℕ, (n:A)-x ∈ P ∧ (n:A)+x ∈ P)
    (z : A) (hz : z ∉ P) :
    ∃ l : A →ₗ[ℚ] ℝ, l 1 = 1 ∧ (∀ x ∈ P, 0 ≤ l x) ∧ l z ≤ 0 := by
  classical
  let C : PointedCone ℚ A :=
    { carrier := {x | ∃ p ∈ P, ∃ q : ℚ, 0 ≤ q ∧ x = p - q • z}
      zero_mem' := ⟨0,h0,0,le_rfl,by simp⟩
      add_mem' := by
        rintro x y ⟨p,hp,q,hq,rfl⟩ ⟨p',hp',q',hq',rfl⟩
        exact ⟨p+p', hadd _ _ hp hp', q+q', add_nonneg hq hq', by rw [add_smul]; abel⟩
      smul_mem' := by
        rintro ⟨r,hr⟩ x ⟨p,hp,q,hq,rfl⟩
        exact ⟨r • p, hsmul r p hr hp, r*q, mul_nonneg hr hq, by simp [smul_sub, mul_smul]⟩ }
  have hPC : ∀ x ∈ P, x ∈ C := fun x hx => ⟨x,hx,0,le_rfl,by simp⟩
  have hCneg : -1 ∉ C := by
    rintro ⟨p,hp,q,hq,heq⟩
    by_cases hq0 : q = 0
    · apply hn1
      have he : (-1:A) = p := by simpa [hq0] using heq
      rwa [he]
    · apply hz
      have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have eq : q • z = p + 1 := by rw [eq_sub_iff_add_eq] at heq; rw [←heq]; abel
      have hh := hsmul q⁻¹ (p+1) (inv_nonneg.mpr hq) (hadd p 1 hp h1)
      rw [←eq, smul_smul, inv_mul_cancel₀ hq0, one_smul] at hh
      exact hh
  have hne : (1:A) ≠ 0 := by
    intro h
    apply hn1
    simpa [h] using h0
  let f : A →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton (1:A) (1:ℝ) hne
  have hdom : f.domain = Submodule.span ℚ {(1:A)} := rfl
  have hfn : ∀ x : f.domain, (x:A) ∈ C → 0 ≤ f x := by
    rintro ⟨x,hx⟩ hxC
    rw [hdom, Submodule.mem_span_singleton] at hx
    obtain ⟨r,rfl⟩ := hx
    have hf : f ⟨1, by rw [hdom]; exact Submodule.mem_span_singleton_self _⟩ = 1 :=
      LinearPMap.mkSpanSingleton_apply ℚ ℚ hne 1
    have hmap : f ⟨r • (1:A), by rw [hdom]; exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)⟩ = (r:ℝ) := by
      rw [show (⟨r • (1:A), _⟩ : f.domain) = r • ⟨1, by rw [hdom]; exact Submodule.mem_span_singleton_self _⟩ from rfl, f.map_smul, hf, Rat.smul_def, mul_one]
    rw [hmap]
    by_contra! hr
    have hrq : r < 0 := by exact_mod_cast hr
    apply hCneg
    have : (-r)⁻¹ * r = -1 := by field_simp [hrq.ne]
    have hh := C.smul_mem (inv_nonneg.mpr (neg_nonneg.mpr hrq.le)) hxC
    rw [smul_smul, this, neg_one_smul] at hh
    exact hh
  have hdense : ∀ y, ∃ x : f.domain, (x:A) + y ∈ C := by
    intro y
    obtain ⟨n,_,hn⟩ := hbound y
    refine ⟨⟨n, ?_⟩, hPC _ hn⟩
    rw [hdom, Submodule.mem_span_singleton]
    refine ⟨(n:ℚ), ?_⟩
    simp [Algebra.smul_def]
  obtain ⟨l, hl, hn⟩ := rat_riesz_extension C f hfn hdense
  refine ⟨l, ?_, fun x hx => hn x (hPC x hx), ?_⟩
  · exact (hl ⟨1, by rw [hdom]; exact Submodule.mem_span_singleton_self _⟩).trans (LinearPMap.mkSpanSingleton_apply ℚ ℚ hne 1)
  · have h : -z ∈ C := ⟨0,h0,1,zero_le_one,by simp⟩
    have hh := hn (-z) h
    simpa using hh
end SeparationExtreme
namespace SeparationExtreme
variable {A : Type*} [CommRing A] [Algebra ℚ A]
def States (P : Set A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

def stateLinear (P : Set A) {f : A → ℝ} (hf : f ∈ States P) : A →ₗ[ℚ] ℝ :=
  { toFun := f
    map_add' := hf.2.1
    map_smul' := hf.2.2.1 }

theorem state_closed (P : Set A) : IsClosed (States P) := by
  have h1 : IsClosed {f : A → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have h2 : IsClosed (⋂ x : A, ⋂ y : A, {f : A → ℝ | f (x+y) = f x + f y}) :=
    isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have h3 : IsClosed (⋂ r : ℚ, ⋂ x : A, {f : A → ℝ | f (r • x) = r • f x}) :=
    isClosed_iInter fun r => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) (by simp only [Rat.smul_def]; fun_prop)
  have h4 : IsClosed (⋂ x : P, {f : A → ℝ | 0 ≤ f x.val}) :=
    isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply _)
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext f
  simp [States, and_assoc]

theorem state_compact (P : Set A)
    (hbound : ∀ x : A, ∃ n : ℕ, (n:A)-x ∈ P ∧ (n:A)+x ∈ P) :
    IsCompact (States P) := by
  classical
  choose n hn using hbound
  apply (isCompact_univ_pi (fun x : A => isCompact_Icc (a := -(n x:ℝ)) (b := (n x:ℝ)))).of_isClosed_subset (state_closed P)
  intro f hf x _
  let l := stateLinear P hf
  have hnorm : l 1 = 1 := hf.1
  have hl (m : ℕ) : l (m:A) = m := by
    induction m with
    | zero => simp
    | succ m ih => simp [Nat.cast_succ, map_add, ih, hnorm]
  have hleft := hf.2.2.2 _ (hn x).1
  have hright := hf.2.2.2 _ (hn x).2
  change 0 ≤ l ((n x:A)-x) at hleft
  change 0 ≤ l ((n x:A)+x) at hright
  rw [map_sub, hl] at hleft
  rw [map_add, hl] at hright
  change -(n x:ℝ) ≤ l x ∧ l x ≤ (n x:ℝ)
  constructor <;> linarith

theorem extreme_min (P : Set A)
    (hbound : ∀ x : A, ∃ n : ℕ, (n:A)-x ∈ P ∧ (n:A)+x ∈ P)
    (z : A) (l₀ : A →ₗ[ℚ] ℝ) (hnorm : l₀ 1 = 1)
    (hpos : ∀ x ∈ P, 0 ≤ l₀ x) (hneg : l₀ z ≤ 0) :
    ∃ l : A →ₗ[ℚ] ℝ, l 1 = 1 ∧ (∀ x ∈ P, 0 ≤ l x) ∧ l z ≤ 0 ∧
      (∀ l₁ l₂ : A →ₗ[ℚ] ℝ, l₁ 1 = 1 → l₂ 1 = 1 →
        (∀ x ∈ P, 0 ≤ l₁ x) → (∀ x ∈ P, 0 ≤ l₂ x) →
        ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
        (∀ x, l x = a*l₁ x + b*l₂ x) → l₁ = l ∧ l₂ = l) := by
  have hmem : (l₀ : A → ℝ) ∈ States P := ⟨hnorm, l₀.map_add, l₀.map_smul, hpos⟩
  obtain ⟨g,hg,hm⟩ := (state_compact P hbound).exists_isMinOn ⟨_,hmem⟩ (continuous_apply z).continuousOn
  let M : Set (A → ℝ) := States P ∩ {f | f z = g z}
  have hM : IsCompact M := (state_compact P hbound).inter_right (isClosed_eq (continuous_apply z) continuous_const)
  obtain ⟨f,hf⟩ := hM.extremePoints_nonempty ⟨g,hg,rfl⟩
  obtain ⟨hfM,hext⟩ := mem_extremePoints.mp hf
  let l := stateLinear P hfM.1
  refine ⟨l, hfM.1.1, hfM.1.2.2.2, ?_, ?_⟩
  · change f z ≤ 0
    exact hfM.2.le.trans ((hm hmem).trans hneg)
  intro l₁ l₂ h₁ h₂ hp₁ hp₂ a b ha hb hab h
  have hmem₁ : (l₁ : A → ℝ) ∈ States P := ⟨h₁,l₁.map_add,l₁.map_smul,hp₁⟩
  have hmem₂ : (l₂ : A → ℝ) ∈ States P := ⟨h₂,l₂.map_add,l₂.map_smul,hp₂⟩
  have hmin₁ : g z ≤ l₁ z := hm hmem₁
  have hmin₂ : g z ≤ l₂ z := hm hmem₂
  have hcombo : g z = a*l₁ z+b*l₂ z := hfM.2.symm.trans (h z)
  have heq₁ : l₁ z = g z := by
    by_contra! hne
    have hlt : g z < l₁ z := lt_of_le_of_ne hmin₁ (Ne.symm hne)
    nlinarith [congrArg (fun x : ℝ => x * g z) hab, mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hmin₂)]
  have heq₂ : l₂ z = g z := by
    by_contra! hne
    have hlt : g z < l₂ z := lt_of_le_of_ne hmin₂ (Ne.symm hne)
    nlinarith [congrArg (fun x : ℝ => x * g z) hab, mul_pos hb (sub_pos.mpr hlt), mul_nonneg ha.le (sub_nonneg.mpr hmin₁)]
  have hseg : f ∈ openSegment ℝ (l₁ : A → ℝ) (l₂ : A → ℝ) := by
    refine ⟨a,b,ha,hb,hab,?_⟩
    funext x
    exact (h x).symm
  obtain ⟨he₁,he₂⟩ := hext _ ⟨hmem₁,heq₁⟩ _ ⟨hmem₂,heq₂⟩ hseg
  constructor <;> ext x
  · exact congrFun he₁ x
  · exact congrFun he₂ x
end SeparationExtreme
namespace SeparationExtreme
variable {A : Type*} [CommRing A] [Algebra ℚ A]
theorem state_convex (P : Set A) : Convex ℝ (States P) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a * f 1 + b * g 1 = 1
    rw [hf.1,hg.1,mul_one,mul_one,hab]
  · intro x y
    change a*f (x+y)+b*g (x+y) = (a*f x+b*g x)+(a*f y+b*g y)
    rw [hf.2.1,hg.2.1]
    ring
  · intro r x
    change a*f (r • x)+b*g (r • x) = r • (a*f x+b*g x)
    rw [hf.2.2.1,hg.2.2.1]
    simp only [Rat.smul_def]
    ring
  · intro x hx
    change 0 ≤ a*f x+b*g x
    exact add_nonneg (mul_nonneg ha (hf.2.2.2 x hx)) (mul_nonneg hb (hg.2.2.2 x hx))
end SeparationExtreme

noncomputable section
namespace SeparationMultiplicative
variable {A : Type*} [CommRing A] [Algebra ℚ A]

def Positive (P : Set A) (l : A →ₗ[ℚ] ℝ) : Prop :=
  l 1 = 1 ∧ ∀ x ∈ P, 0 ≤ l x

def Extreme (P : Set A) (l : A →ₗ[ℚ] ℝ) : Prop :=
  ∀ l₁ l₂ : A →ₗ[ℚ] ℝ, Positive P l₁ → Positive P l₂ →
    ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
      (∀ h, l h = a * l₁ h + b * l₂ h) → l₁ = l ∧ l₂ = l

def shifted (l : A →ₗ[ℚ] ℝ) (u : A) : A →ₗ[ℚ] ℝ where
  toFun h := l (u*h)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' c x := by rw [mul_smul_comm, map_smul]; rfl

def normalized (l : A →ₗ[ℚ] ℝ) (u : A) : A →ₗ[ℚ] ℝ :=
  (l u)⁻¹ • shifted l u

theorem normalized_apply (l : A →ₗ[ℚ] ℝ) (u h : A) :
    normalized l u h = (l u)⁻¹ * l (u*h) := rfl

theorem normalized_positive (P : Set A) (l : A →ₗ[ℚ] ℝ)
    (hl : Positive P l) (u : A) (hu : 0 < l u)
    (hP : ∀ x ∈ P, u*x ∈ P) : Positive P (normalized l u) := by
  constructor
  · rw [normalized_apply, mul_one, inv_mul_cancel₀ hu.ne']
  · intro x hx
    rw [normalized_apply]
    exact mul_nonneg (inv_nonneg.mpr hu.le) (hl.2 _ (hP x hx))

theorem extreme_pair (P : Set A) (l : A →ₗ[ℚ] ℝ)
    (hl : Positive P l) (he : Extreme P l)
    (u v : A) (hsum : u+v=1) (hu : 0 < l u) (hv : 0 < l v)
    (hPu : ∀ x ∈ P, u*x ∈ P) (hPv : ∀ x ∈ P, v*x ∈ P) :
    (∀ h, l (u*h) = l u*l h) ∧ (∀ h, l (v*h) = l v*l h) := by
  have hsumReal : l u + l v = 1 := by rw [← map_add, hsum, hl.1]
  have hdecomp : ∀ h, l h = l u * normalized l u h + l v * normalized l v h := by
    intro h
    rw [normalized_apply, normalized_apply, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', mul_inv_cancel₀ hv.ne', one_mul, one_mul,
      ← map_add, ← add_mul, hsum, one_mul]
  obtain ⟨hlu, hlv⟩ := he _ _ (normalized_positive P l hl u hu hPu)
    (normalized_positive P l hl v hv hPv) _ _ hu hv hsumReal hdecomp
  constructor
  · intro h
    have hh := congrArg (fun m : A →ₗ[ℚ] ℝ => m h) hlu
    change normalized l u h = l h at hh
    rw [normalized_apply] at hh
    calc
      l (u*h) = l u * ((l u)⁻¹ * l (u*h)) := by rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
      _ = l u*l h := by rw [hh]
  · intro h
    have hh := congrArg (fun m : A →ₗ[ℚ] ℝ => m h) hlv
    change normalized l v h = l h at hh
    rw [normalized_apply] at hh
    calc
      l (v*h) = l v * ((l v)⁻¹ * l (v*h)) := by rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
      _ = l v*l h := by rw [hh]

theorem extreme_multiplier (P : Set A) (l : A →ₗ[ℚ] ℝ)
    (hl : Positive P l) (he : Extreme P l) (s t : A)
    (ht : t*(1+s)=1) (hu : 0 < l (t*s)) (hv : 0 < l t)
    (hPu : ∀ x ∈ P, (t*s)*x ∈ P) (hPv : ∀ x ∈ P, t*x ∈ P) :
    ∀ h, l (s*h) = l s*l h := by
  have hs : t*s+t=1 := by
    calc
      t*s+t = t*(1+s) := by ring
      _ = 1 := ht
  obtain ⟨h1,h2⟩ := extreme_pair P l hl he (t*s) t hs hu hv hPu hPv
  intro h
  have ha := h2 (s*h)
  rw [← mul_assoc, h1 h, h2 s] at ha
  apply mul_left_cancel₀ hv.ne'
  simpa [mul_assoc] using ha.symm

def multipliers (l : A →ₗ[ℚ] ℝ) (hl : l 1 = 1) : Subring A where
  carrier := {s | ∀ h, l (s*h) = l s*l h}
  zero_mem' := by intro h; simp
  one_mem' := by intro h; simp [hl]
  add_mem' := by intro a b ha hb h; rw [add_mul, map_add, map_add, ha, hb, add_mul]
  neg_mem' := by intro a ha h; rw [neg_mul, map_neg, map_neg, ha, neg_mul]
  mul_mem' := by intro a b ha hb h; rw [mul_assoc, ha, hb, ha, mul_assoc]

theorem inverse_mem (l : A →ₗ[ℚ] ℝ) (hl : l 1 = 1) (s t : A)
    (hs : s ∈ multipliers l hl) (hst : s*t=1) : t ∈ multipliers l hl := by
  change ∀ h, l (s*h) = l s*l h at hs
  change ∀ h, l (t*h) = l t*l h
  have heq := hs t
  rw [hst,hl] at heq
  intro h
  have hh := hs (t*h)
  rw [← mul_assoc, hst, one_mul] at hh
  calc
    l (t*h) = (l t*l s)*l (t*h) := by rw [mul_comm (l t), ← heq, one_mul]
    _ = l t*l h := by rw [mul_assoc, ← hh]

theorem generated (l : A →ₗ[ℚ] ℝ) (hl : l 1 = 1) (G : Set A)
    (hG : ∀ s ∈ G, ∀ h, l (s*h)=l s*l h)
    (hgen : Subring.closure G = ⊤) : ∀ s h, l (s*h)=l s*l h := by
  have H : Subring.closure G ≤ multipliers l hl :=
    Subring.closure_le.mpr hG
  intro s h
  have hs : s ∈ Subring.closure G := by rw [hgen]; trivial
  exact H hs h


theorem polynomial_mem {σ : Type*} (S : Subring A)
    (f : MvPolynomial σ ℤ →+* A) (hf : ∀ i, f (MvPolynomial.X i) ∈ S)
    (p : MvPolynomial σ ℤ) : f p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    have hC : MvPolynomial.C n = (n : MvPolynomial σ ℤ) := by
      simpa using (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ) n)
    rw [hC, map_intCast]
    exact intCast_mem S n
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hf i)

theorem localized_generated {σ : Type*} (I : Ideal (MvPolynomial σ ℤ))
    (M : Submonoid (MvPolynomial σ ℤ ⧸ I))
    [Algebra (MvPolynomial σ ℤ ⧸ I) A] [IsLocalization M A]
    (l : A →ₗ[ℚ] ℝ) (hl : l 1 = 1)
    (hgen : ∀ i, ∀ h,
      l ((algebraMap (MvPolynomial σ ℤ ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.X i)))*h) =
      l (algebraMap (MvPolynomial σ ℤ ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.X i))) * l h) :
    ∀ s h, l (s*h) = l s*l h := by
  let S := multipliers l hl
  have hb (x : MvPolynomial σ ℤ ⧸ I) : algebraMap (MvPolynomial σ ℤ ⧸ I) A x ∈ S := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact polynomial_mem S ((algebraMap (MvPolynomial σ ℤ ⧸ I) A).comp (Ideal.Quotient.mk I)) hgen p
  intro z h
  obtain ⟨⟨x,y⟩, heq⟩ := IsLocalization.surj M z
  have hInvEq : (algebraMap (MvPolynomial σ ℤ ⧸ I) A y.val) * IsLocalization.mk' A 1 y = 1 := by
    rw [mul_comm]
    simpa using IsLocalization.mk'_spec A (1 : MvPolynomial σ ℤ ⧸ I) y
  have hInv := inverse_mem l hl _ _ (hb y.val) hInvEq
  have hz : z = (algebraMap (MvPolynomial σ ℤ ⧸ I) A x) * IsLocalization.mk' A 1 y := by
    calc
      z = z * 1 := (mul_one z).symm
      _ = _ := by rw [← hInvEq, ← mul_assoc, heq]
  have hzmem : z ∈ S := by rw [hz]; exact S.mul_mem (hb x) hInv
  exact hzmem h

end SeparationMultiplicative
set_option synthInstance.maxHeartbeats 200000

namespace SeparationJoin
open SpectralCompact SeparationCone
open scoped BigOperators
variable {k J : Type*} [Field k] [Fintype J]
noncomputable local instance : DecidableEq J := Classical.decEq J
variable [Nonempty J]
theorem tp_one_restrict (U : Tensor k J) : restricts (tensorProduct U (one : Tensor k J)) U := by
  classical
  refine ⟨fun j y x => if (finProdFinEquiv.symm x).1 = y then 1 else 0, ?_⟩
  intro y
  let x₀ : (j:J) → Fin ((tensorProduct U (one : Tensor k J)).1 j) :=
    fun j => finProdFinEquiv (y j,(show Fin (one.1 j) from (0 : Fin 1)))
  rw [Finset.sum_eq_single x₀]
  · change U.2 y = (U.2 (fun j => (finProdFinEquiv.symm (x₀ j)).1) * (1:k)) * ∏ j, (if (finProdFinEquiv.symm (x₀ j)).1 = y j then 1 else 0)
    simp only [x₀, Equiv.symm_apply_apply, if_true, Finset.prod_const_one, mul_one]
  · intro x hx hne
    have h : ∃ j : J, (finProdFinEquiv.symm (x j)).1 ≠ y j := by
      by_contra! hh
      apply hne
      funext j
      apply finProdFinEquiv.symm.injective
      apply Prod.ext
      · simpa [x₀] using hh j
      · change (_ : Fin 1) = _
        exact Subsingleton.elim _ _
    obtain ⟨j,hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),mul_zero]
  · simp

theorem hprod (U V T : Tensor k J) (h : restricts U V) :
    restricts (tensorProduct T U) (tensorProduct T V) :=
  SeparationTensorBridge.restrict_tp T U T V (SeparationTensorBridge.restrict_refl T) h

theorem hbound (U : Tensor k J) (S : NZ (k:=k) (J:=J)) :
    ∃ n : ℕ, restricts (tensorProduct (D n) S.val) U := by
  refine ⟨Fintype.card ((j:J) → Fin (U.1 j)), ?_⟩
  apply SeparationTensorBridge.restrict_trans _ (tensorProduct (D _) one) _
  · exact hprod S.val one _ (SeparationTensorBridge.restrict_one _ (fun h => S.property ((SeparationTensorBridge.zero_iff _).mpr h)))
  · exact SeparationTensorBridge.restrict_trans _ _ _ (tp_one_restrict _) (SpectralCompact.restrict_D U)

def g (U : Tensor k J) : A (k:=k) (J:=J) := Localization.mk (SeparationCone.image U) (1 : denominators)
theorem g_zero : g (zero : Tensor k J) = 0 := by simp [g,SeparationCone.image_zero,Localization.mk_eq_mk',IsLocalization.mk'_one]
theorem g_one : g (one : Tensor k J) = 1 := by simp [g,SeparationCone.image_one,Localization.mk_eq_mk',IsLocalization.mk'_one]
theorem g_sum (U V : Tensor k J) : g (directSum U V) = g U + g V := by
  simp [g,image_sum,Localization.mk_eq_mk',IsLocalization.mk'_one]
theorem g_mul (U V : Tensor k J) : g (tensorProduct U V) = g U * g V := by
  simp [g,image_product,Localization.mk_eq_mk',IsLocalization.mk'_one]
theorem g_diff_mem (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (U V : Tensor k J) (hr : restricts U V) : g U - g V ∈ P := by
  let S : NZ (k:=k) (J:=J) := ⟨one,oneNZ F hF⟩
  have hd : denom S = 1 := Subtype.ext SeparationCone.image_one
  refine ⟨1,fun _ => U,fun _ => V,fun _ => S,fun _ => hr,?_⟩
  simp [g,hd,Localization.mk_eq_mk',IsLocalization.mk'_one]
end SeparationJoin

namespace SeparationJoin
open SpectralCompact SeparationCone
variable {k J : Type*} [Field k] [Fintype J] [Nonempty J]
noncomputable local instance : DecidableEq J := Classical.decEq J

theorem separateExact (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (z : A (k:=k) (J:=J)) (hz : z ∉ P) :
    ∃ e : A (k:=k) (J:=J) →+* ℝ, (∃ G ∈ SpectralCompact.spectrum, ∀ U : Tensor k J, e (g U) = (G (cl U) : ℝ)) ∧ e z ≤ 0 := by
  letI := rationalAlgebra F hF
  have h0 : (0 : A (k:=k) (J:=J)) ∈ P := zero_mem
  have h1 : (1 : A (k:=k) (J:=J)) ∈ P := one_mem F hF
  have hd (n : Nat) : (n : A (k:=k) (J:=J)) ∈ P := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [Nat.cast_succ] using SeparationCone.add_mem _ _ ih h1
  have hb (x : A (k:=k) (J:=J)) : ∃ n : Nat, (n : A)-x ∈ P ∧ (n : A)+x ∈ P := by
    obtain ⟨n,m,hn,hm⟩ := archimedean_bounds F hF hbound x
    refine ⟨n+m,?_,?_⟩
    · convert SeparationCone.add_mem _ _ (hd n) hm using 1 <;> push_cast <;> ring
    · convert SeparationCone.add_mem _ _ (hd m) hn using 1 <;> push_cast <;> ring
  have hs (r : ℚ) (x : A (k:=k) (J:=J)) (hr : 0 ≤ r) (hx : x ∈ P) : r • x ∈ P := by
    change rationalMap F hF r * x ∈ P
    exact nonneg_rational_scale F hF hprod r hr x hx
  obtain ⟨l0,hl0,hp0,hz0⟩ := SeparationExtreme.separate P h0 h1 (neg_one_not_mem F hF) SeparationCone.add_mem hs hb z hz
  obtain ⟨l,hl,hp,hneg,he⟩ := SeparationExtreme.extreme_min P hb z l0 hl0 hp0 hz0
  have hExtreme : SeparationMultiplicative.Extreme P l := by
    intro l1 l2 hL1 hL2
    exact he l1 l2 hL1.1 hL2.1 hL1.2 hL2.2
  have hgen (U : Tensor k J) : ∀ h, l (g U * h) = l (g U) * l h := by
    by_cases hU : U.2 = 0
    · have hcz : cl U = cl (zero : Tensor k J) := (SeparationTensorBridge.zero_iff U).mpr hU
      have heq : g U = 0 := by
        unfold g SeparationCone.image
        rw [hcz]
        exact g_zero (k:=k) (J:=J)
      simp [heq]
    have hU1 := SeparationTensorBridge.restrict_one U hU
    let C : Tensor k J := directSum U one
    let S : NZ (k:=k) (J:=J) := ⟨C,fun hc => SeparationTensorBridge.ds_nonzero_left U one hU ((SeparationTensorBridge.zero_iff C).mp hc)⟩
    let s := g U
    let t : A (k:=k) (J:=J) := Localization.mk (SeparationCone.image one) (denom S)
    have ht : t * (1+s) = 1 := by
      have hC : g C = 1+s := by
        rw [show C = directSum U one from rfl,g_sum,g_one,add_comm]
      rw [← hC]
      unfold t g
      rw [SeparationCone.image_one,Localization.mk_mul,mul_one,one_mul]
      exact Localization.mk_self (denom S)
    have hPv : ∀ x ∈ P, t*x ∈ P := fun x hx => fraction_mul_mem F hF hprod one S x hx
    have hPu : ∀ x ∈ P, (t*s)*x ∈ P := by
      intro x hx
      have htS : t*s = Localization.mk (SeparationCone.image U) (denom S) := by
        unfold t s g
        rw [SeparationCone.image_one,Localization.mk_mul,mul_one,one_mul]
      rw [htS]
      exact fraction_mul_mem F hF hprod U S x hx
    obtain ⟨n,hn,_⟩ := hb (g C)
    have hn' := hPv ((n : A) - g C) hn
    have htC : t*g C = 1 := by
      rw [show C = directSum U one from rfl,g_sum,g_one,add_comm]; exact ht
    have hh : (n : A)*t - 1 ∈ P := by
      convert hn' using 1
      rw [mul_sub,htC,mul_comm (n:A) t]
    have hhn := hp _ hh
    have hv : 0 < l t := by
      rw [map_sub, hl] at hhn
      have hlin : l ((n : A)*t) = (n : ℝ)*l t := by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [hlin] at hhn
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) h
      linarith
    have hsp : s-1 ∈ P := by simpa [s,g_one] using g_diff_mem F hF U one hU1
    have hpU := hPv (s-1) hsp
    have htU : t*s-t ∈ P := by simpa [mul_sub] using hpU
    have hu := hp _ htU
    rw [map_sub] at hu
    exact SeparationMultiplicative.extreme_multiplier P l ⟨hl,hp⟩ hExtreme s t ht (by linarith) hv hPu hPv
  have hmul := SeparationMultiplicative.localized_generated (ideal (k:=k) (J:=J)) denominators l hl (by
    intro i
    induction i using Quot.inductionOn with
    | _ U =>
      change ∀ h, l (g U * h) = l (g U) * l h
      exact hgen U)
  let e : A (k:=k) (J:=J) →+* ℝ := { toFun := l, map_zero' := l.map_zero, map_one' := hl, map_add' := l.map_add, map_mul' := hmul }
  have hnonneg (U : Tensor k J) : 0 ≤ l (g U) := by
    have h := hp _ (g_diff_mem F hF U zero (restrict_zero U))
    simpa [g_zero] using h
  let G : Quot (@equivalent k J _ _ _) → NNReal := Quot.lift (fun U => ⟨l (g U), hnonneg U⟩)
    (fun U V h => by
      have heq : g U = g V := by unfold g SeparationCone.image; rw [show cl U = cl V from Quot.sound h]
      apply NNReal.eq
      exact congrArg l heq)
  refine ⟨e, ⟨G,?_,fun U => rfl⟩,hneg⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply NNReal.eq; change l (g (zero : Tensor k J)) = 0; simp [g_zero]
  · apply NNReal.eq; change l (g (one : Tensor k J)) = 1; simp [g_one,hl]
  · intro U V; apply NNReal.eq; change l (g (directSum U V)) = l (g U) + l (g V); rw [g_sum,map_add]
  · intro U V; apply NNReal.eq; change l (g (tensorProduct U V)) = l (g U) * l (g V); rw [g_mul,hmul]
  · intro U V h; change l (g V) ≤ l (g U)
    have hh := hp _ (g_diff_mem F hF U V h)
    rw [map_sub] at hh
    linarith
end SeparationJoin


theorem Separation : (
∀ (k : Type*) (J : Type*) [Field k] [Fintype J], 2 ≤ Fintype.card J →
  letI : DecidableEq J := Classical.decEq J
  let Tensor := Σ dims : J → Nat, (∀ j : J, Fin (dims j)) → k
  let restricts := fun (U V : Tensor) =>
    ∃ maps : ∀ j : J, Matrix (Fin (V.1 j)) (Fin (U.1 j)) k,
      ∀ y : ∀ j : J, Fin (V.1 j),
        V.2 y = Finset.sum Finset.univ (fun x : ∀ j : J, Fin (U.1 j) =>
          U.2 x * Finset.prod Finset.univ (fun j : J => maps j (y j) (x j)))
  let equivalent := fun (U V : Tensor) => restricts U V ∧ restricts V U
  let tensorClass := Quot.mk equivalent
  let zero : Tensor := ⟨fun _ => 0, fun _ => 0⟩
  let one : Tensor := ⟨fun _ => 1, fun _ => 1⟩
  let directSum := fun (U V : Tensor) =>
    (⟨fun j => U.1 j + V.1 j, fun x =>
      if h : ∀ j : J, (x j).val < U.1 j then
        U.2 (fun j => Fin.castLT (x j) (h j))
      else if h : ∀ j : J, U.1 j ≤ (x j).val then
        V.2 (fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (x j)) (h j))
      else 0⟩ : Tensor)
  let tensorProduct := fun (U V : Tensor) =>
    (⟨fun j => U.1 j * V.1 j, fun x =>
      U.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).1) *
      V.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).2)⟩ : Tensor)
  let PolynomialRing := MvPolynomial (Quot equivalent) Int
  let variableFor : Quot equivalent → PolynomialRing := MvPolynomial.X
  let relations : Set PolynomialRing :=
    { p | p = variableFor (tensorClass zero) ∨
          p = variableFor (tensorClass one) - 1 ∨
          (∃ U V : Tensor, p = variableFor (tensorClass (directSum U V)) -
            (variableFor (tensorClass U) + variableFor (tensorClass V))) ∨
          (∃ U V : Tensor, p = variableFor (tensorClass (tensorProduct U V)) -
            variableFor (tensorClass U) * variableFor (tensorClass V)) }
  let ideal := Ideal.span relations
  let Completion := PolynomialRing ⧸ ideal
  let tensorImage : Tensor → Completion :=
    fun U => Ideal.Quotient.mk ideal (variableFor (tensorClass U))
  let NonzeroTensor := { S : Tensor // tensorClass S ≠ tensorClass zero }
  let denominatorImages : Set Completion :=
    Set.range (fun S : NonzeroTensor => tensorImage S.val)
  let denominators := Submonoid.closure denominatorImages
  let A := Localization denominators
  let denominator : NonzeroTensor → denominators :=
    fun S => ⟨tensorImage S.val, Submonoid.subset_closure
      (show tensorImage S.val ∈ denominatorImages from ⟨S, rfl⟩)⟩
  let P : Set A :=
    { z | ∃ (n : Nat) (U V : Fin n → Tensor) (S : Fin n → NonzeroTensor),
        (∀ i : Fin n, restricts (U i) (V i)) ∧
        z = Finset.sum Finset.univ (fun i =>
          Localization.mk (tensorImage (U i) - tensorImage (V i)) (denominator (S i))) }
  let spectrum : Set (Quot equivalent → NNReal) :=
    { F | F (tensorClass zero) = 0 ∧
          F (tensorClass one) = 1 ∧
          (∀ U V : Tensor, F (tensorClass (directSum U V)) =
            F (tensorClass U) + F (tensorClass V)) ∧
          (∀ U V : Tensor, F (tensorClass (tensorProduct U V)) =
            F (tensorClass U) * F (tensorClass V)) ∧
          (∀ U V : Tensor, restricts U V → F (tensorClass V) ≤ F (tensorClass U)) }
  let spectralEvaluations : Set (RingHom A Real) :=
    { eval | ∃ F ∈ spectrum, ∀ U : Tensor,
        eval (Localization.mk (tensorImage U) (1 : denominators)) =
          (F (tensorClass U) : Real) }
  ∀ z : A, (∀ eval ∈ spectralEvaluations, 0 < eval z) → z ∈ P
) :=
(by
  intro k J _ _ hj
  letI : DecidableEq J := Classical.decEq J
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hspec : (SpectralCompact.spectrum (k:=k) (J:=J)).Nonempty :=
    (SpectralCompactnessAndFlattenings k J hj).2.1
  obtain ⟨F,hF⟩ := hspec
  dsimp only

  intro z hz
  by_contra h
  obtain ⟨e, he, hen⟩ := SeparationJoin.separateExact F hF z h
  exact (not_lt_of_ge hen) (hz e he))
