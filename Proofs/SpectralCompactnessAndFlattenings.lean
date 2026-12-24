import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option maxHeartbeats 2000000

/- Primary source: Le Blanc §4.2 p.14, paper.tex lines 986–1014. The finite diagonal bound and closed product intervals prove compactness. Mapping the simultaneous dependent indices gives the local-map flattening factorization; coordinate embeddings and zero extensions yield the block-diagonal sum, while exact coordinate split plus a locally proved rank-Kronecker identity gives tensor product multiplicativity. All are proved by the independently compiled Mathlib-only helpers and integrated on the original full reviewed endpoint.
Author-cited OpenAI inspiration only: actual Price/Movement.lean, revision 25d68c071b4859f800ddbe07a3d51f37830104d2, git blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, move_leg_left/move_one/move_on and explicit layout split; Price/Defs.lean at same revision git blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, FlexPrice.mono_kernel. lean/LICENSE git blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64 Apache-2.0. Actual pinned source/license checked by author and helper team. These designs suggest dependent-index splitting and a local kernel sum with nonincrease; our finite tensor matrix rank bridges are independently constructed against pinned Mathlib, not importing or assuming any OpenAI theorem or proof. No mathematical departure from the manuscript conclusion and no added hypotheses. -/

open scoped BigOperators Matrix
namespace SpectralRestrict
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
variable (B : Set J) [DecidablePred (fun j : J => j ∈ B)]

abbrev Coord (d : J → ℕ) := (j : J) → Fin (d j)
abbrev Row (d : J → ℕ) := (j : {j : J // j ∈ B}) → Fin (d j.val)
abbrev Col (d : J → ℕ) := (j : {j : J // j ∉ B}) → Fin (d j.val)

def merge {d : J → ℕ} (r : Row B d) (c : Col B d) : Coord d :=
  fun j => if h : j ∈ B then r ⟨j,h⟩ else c ⟨j,h⟩

def flatten {d : J → ℕ} (U : Coord d → k) : Matrix (Row B d) (Col B d) k :=
  Matrix.of (fun r c => U (merge B r c))

def rowMap {a b : J → ℕ}
    (maps : ∀ j : J, Matrix (Fin (b j)) (Fin (a j)) k) :
    Matrix (Row B b) (Row B a) k :=
  Matrix.of fun y x => ∏ j : {j : J // j ∈ B}, maps j.val (y j) (x j)

def colMap {a b : J → ℕ}
    (maps : ∀ j : J, Matrix (Fin (b j)) (Fin (a j)) k) :
    Matrix (Col B b) (Col B a) k :=
  Matrix.of fun y x => ∏ j : {j : J // j ∉ B}, maps j.val (y j) (x j)

lemma split_sum {d : J → ℕ} (f : Coord d → k) :
    (∑ x : Coord d, f x) = ∑ r : Row B d, ∑ c : Col B d, f (merge B r c) := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : J => j ∈ B) (fun j => Fin (d j))
  calc
    _ = ∑ x : Row B d × Col B d, f (e.symm x) :=
      Fintype.sum_equiv e _ _ (fun x => by simp)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

lemma split_prod {a b : J → ℕ}
    (maps : ∀ j : J, Matrix (Fin (b j)) (Fin (a j)) k)
    (y : Row B b) (z : Col B b) (r : Row B a) (c : Col B a) :
    (∏ j : J, maps j (merge B y z j) (merge B r c j))
      = rowMap B maps y r * colMap B maps z c := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : J => j ∈ B)
    (fun j : J => maps j (merge B y z j) (merge B r c j))]
  congr 1
  · change (∏ j : {j : J // j ∈ B}, maps j.val (merge B y z j.val) (merge B r c j.val)) = _
    apply Finset.prod_congr rfl
    intro i _
    simp [rowMap, merge, i.property]
  · change (∏ j : {j : J // j ∉ B}, maps j.val (merge B y z j.val) (merge B r c j.val)) = _
    apply Finset.prod_congr rfl
    intro i _
    simp [colMap, merge, i.property]

/-- Split the input coordinates by a dependent product equivalence. This uses the
same general layout-splitting idea as OpenAI Movement.lean exists_split, but all
algebraic identities below are independently proved from pinned Mathlib.
No OpenAI code or theorem is imported. -/
theorem flatten_restrict {a b : J → ℕ} (U : Coord a → k) (V : Coord b → k)
    (maps : ∀ j : J, Matrix (Fin (b j)) (Fin (a j)) k)
    (h : ∀ y : Coord b, V y = ∑ x : Coord a,
      U x * ∏ j : J, maps j (y j) (x j)) :
    flatten B V = rowMap B maps * flatten B U * (colMap B maps)ᵀ := by
  ext y z
  change V (merge B y z) = _
  rw [h, split_sum B]
  simp_rw [split_prod B maps y z]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  simp only [flatten, Matrix.of_apply]
  ring

theorem rank_restrict {a b : J → ℕ} (U : Coord a → k) (V : Coord b → k)
    (maps : ∀ j : J, Matrix (Fin (b j)) (Fin (a j)) k)
    (h : ∀ y : Coord b, V y = ∑ x : Coord a,
      U x * ∏ j : J, maps j (y j) (x j)) :
    (flatten B V).rank ≤ (flatten B U).rank := by
  rw [flatten_restrict B U V maps h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end SpectralRestrict




open Function Matrix
namespace SpectralBlock
variable {k : Type*} [Field k]
variable {r₁ r₂ c₁ c₂ : Type*}
variable [Fintype r₁] [Fintype r₂] [Fintype c₁] [Fintype c₂]

theorem rank_blocks (A : Matrix r₁ c₁ k) (B : Matrix r₂ c₂ k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let M : Matrix (r₁ ⊕ r₂) (c₁ ⊕ c₂) k := Matrix.fromBlocks A 0 0 B
  let f := M.mulVecLin
  let g := A.mulVecLin
  let h := B.mulVecLin
  have hf (v : c₁ ⊕ c₂ → k) :
      f v = Sum.elim (g (v ∘ Sum.inl)) (h (v ∘ Sum.inr)) := by
    change M *ᵥ v = _
    simp [M, g, h, Matrix.fromBlocks_mulVec]
  let p : f.range →ₗ[k] g.range × h.range :=
    { toFun := fun y =>
        (⟨y.1 ∘ Sum.inl, by
           obtain ⟨v, hv⟩ := y.2
           exact ⟨v ∘ Sum.inl, by rw [← hv, hf]; rfl⟩⟩,
         ⟨y.1 ∘ Sum.inr, by
           obtain ⟨v, hv⟩ := y.2
           exact ⟨v ∘ Sum.inr, by rw [← hv, hf]; rfl⟩⟩)
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have hp : Function.Bijective p := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext i
      cases i with
      | inl a => exact congrArg (fun z : g.range × h.range => z.1.1 a) hxy
      | inr b => exact congrArg (fun z : g.range × h.range => z.2.1 b) hxy
    · rintro ⟨x,y⟩
      obtain ⟨v,hv⟩ := x.2
      obtain ⟨w,hw⟩ := y.2
      refine ⟨⟨f (Sum.elim v w), ⟨Sum.elim v w, rfl⟩⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        funext a
        change f (Sum.elim v w) (Sum.inl a) = x.1 a
        rw [hf]; exact congrFun hv a
      · apply Subtype.ext
        funext b
        change f (Sum.elim v w) (Sum.inr b) = y.1 b
        rw [hf]; exact congrFun hw b
  have hr := (LinearEquiv.ofBijective p hp).finrank_eq
  change Module.finrank k f.range = Module.finrank k (g.range × h.range) at hr
  rw [Module.finrank_prod] at hr
  simpa [M, f, g, h, Matrix.finrank_range_mulVecLin] using hr


variable {r c R C : Type*} [Fintype r] [Fintype c] [Fintype R] [Fintype C]

theorem rank_of_supported (M : Matrix R C k) (e : r ↪ R) (d : c ↪ C)
    (hr : ∀ i : R, i ∉ Set.range e → ∀ j, M i j = 0)
    (hc : ∀ j : C, j ∉ Set.range d → ∀ i, M i j = 0) :
    M.rank = (M.submatrix e d).rank := by
  classical
  let P : Matrix R r k := Matrix.of fun i x => if e x = i then 1 else 0
  let Q : Matrix c C k := Matrix.of fun y j => if d y = j then 1 else 0
  let D := M.submatrix e d
  have hP : (P * D) = M.submatrix id d := by
    ext i j
    change (∑ q, (if e q = i then (1:k) else 0) * M (e q) (d j)) = _
    by_cases hi : i ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hi
      rw [Finset.sum_eq_single x]
      · simp
      · intro y hy hyx
        simp [show e y ≠ e x from fun h => hyx (e.injective h)]
      · simp
    · calc
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hn : e x ≠ i := fun h => hi ⟨x,h⟩
          simp [hn]
        _ = _ := (hr i hi (d j)).symm
  have hQ : ((M.submatrix id d) * Q) = M := by
    ext i j
    change (∑ q, M i (d q) * (if d q = j then (1:k) else 0)) = _
    by_cases hj : j ∈ Set.range d
    · obtain ⟨y,rfl⟩ := hj
      rw [Finset.sum_eq_single y]
      · simp
      · intro x hx hxy
        simp [show d x ≠ d y from fun h => hxy (d.injective h)]
      · simp
    · calc
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hn : d y ≠ j := fun h => hj ⟨y,h⟩
          simp [hn]
        _ = _ := (hc j hj i).symm
  refine le_antisymm ?_ (Matrix.rank_submatrix_le_of_finite_width M e d)
  calc
    M.rank = ((P * D) * Q).rank := by rw [hP,hQ]
    _ ≤ (P * D).rank := Matrix.rank_mul_le_left _ _
    _ ≤ D.rank := Matrix.rank_mul_le_right _ _


variable {I : Type*}

def fstCoord (a b : I → Nat) (u : ∀ j, Fin (a j)) : ∀ j, Fin (a j + b j) :=
  fun j => Fin.castAdd (b j) (u j)

def sndCoord (a b : I → Nat) (v : ∀ j, Fin (b j)) : ∀ j, Fin (a j + b j) :=
  fun j => Fin.natAdd (a j) (v j)

def coordEmb (a b : I → Nat) (hI : Nonempty I) :
    ((∀ j, Fin (a j)) ⊕ (∀ j, Fin (b j))) ↪ (∀ j, Fin (a j + b j)) where
  toFun := Sum.elim (fstCoord a b) (sndCoord a b)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        congr
        funext j
        apply Fin.ext
        have he := congrArg Fin.val (congrFun h j)
        exact he
      | inr y =>
        obtain ⟨j⟩ := hI
        have he := congrArg Fin.val (congrFun h j)
        change (x j).val = a j + (y j).val at he
        have hx := (x j).isLt
        omega
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨j⟩ := hI
        have he := congrArg Fin.val (congrFun h j)
        change a j + (x j).val = (y j).val at he
        have hy := (y j).isLt
        omega
      | inr y =>
        congr
        funext j
        apply Fin.ext
        have he := congrArg Fin.val (congrFun h j)
        change a j + (x j).val = a j + (y j).val at he
        omega

@[simp] theorem coordEmb_inl (a b : I → Nat) (hI : Nonempty I)
    (x : ∀ j, Fin (a j)) : coordEmb a b hI (Sum.inl x) = fstCoord a b x := rfl

@[simp] theorem coordEmb_inr (a b : I → Nat) (hI : Nonempty I)
    (x : ∀ j, Fin (b j)) : coordEmb a b hI (Sum.inr x) = sndCoord a b x := rfl

theorem coord_mem_first (a b : I → Nat) (hI : Nonempty I)
    (u : ∀ j, Fin (a j + b j)) (hu : ∀ j, (u j).val < a j) :
    u ∈ Set.range (coordEmb a b hI) := by
  refine ⟨Sum.inl (fun j => Fin.castLT (u j) (hu j)), ?_⟩
  funext j
  apply Fin.ext
  rfl

theorem coord_mem_second (a b : I → Nat) (hI : Nonempty I)
    (u : ∀ j, Fin (a j + b j)) (hu : ∀ j, a j ≤ (u j).val) :
    u ∈ Set.range (coordEmb a b hI) := by
  refine ⟨Sum.inr (fun j => Fin.subNat (a j) (Fin.cast (Nat.add_comm _ _) (u j)) (hu j)), ?_⟩
  funext j
  apply Fin.ext
  change a j + ((u j).val - a j) = (u j).val
  exact Nat.add_sub_of_le (hu j)

variable {J : Type*} [Fintype J]

def Tensor (k J : Type*) := Σ dims : J → Nat, (∀ j : J, Fin (dims j)) → k

noncomputable def directSum (U V : Tensor k J) : Tensor k J :=
  ⟨fun j => U.1 j + V.1 j, fun x =>
      if h : ∀ j : J, (x j).val < U.1 j then
        U.2 (fun j => Fin.castLT (x j) (h j))
      else if h : ∀ j : J, U.1 j ≤ (x j).val then
        V.2 (fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (x j)) (h j))
      else 0⟩

def Rows (B : Set J) (U : Tensor k J) := ∀ j : {j : J // j ∈ B}, Fin (U.1 j.val)
def Cols (B : Set J) (U : Tensor k J) := ∀ j : {j : J // j ∉ B}, Fin (U.1 j.val)

noncomputable def joinCoord (B : Set J) (U : Tensor k J)
    (r : Rows B U) (c : Cols B U) : ∀ j : J, Fin (U.1 j) := by
  classical
  exact fun j => if h : j ∈ B then r ⟨j,h⟩ else c ⟨j,h⟩

noncomputable def flatten (B : Set J) (U : Tensor k J) :
    Matrix (Rows B U) (Cols B U) k :=
  Matrix.of fun r c => U.2 (joinCoord B U r c)

noncomputable def rowEmb (B : Set J) (U V : Tensor k J) (hB : B.Nonempty) :
    (Rows B U ⊕ Rows B V) ↪ Rows B (directSum U V) :=
  coordEmb (I := {j : J // j ∈ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) (by obtain ⟨j,hj⟩ := hB; exact ⟨⟨j,hj⟩⟩)

noncomputable def colEmb (B : Set J) (U V : Tensor k J) (hB : Bᶜ.Nonempty) :
    (Cols B U ⊕ Cols B V) ↪ Cols B (directSum U V) :=
  coordEmb (I := {j : J // j ∉ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) (by obtain ⟨j,hj⟩ := hB; exact ⟨⟨j,hj⟩⟩)

theorem rank_directSum (B : Set J) (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    (U V : Tensor k J) :
    (flatten B (directSum U V)).rank =
      (flatten B U).rank + (flatten B V).rank := by
  classical
  letI (U : Tensor k J) : Fintype (Rows B U) := Pi.instFintype
  letI (U : Tensor k J) : Fintype (Cols B U) := Pi.instFintype
  let e := rowEmb B U V hB
  let d := colEmb B U V hBc
  let M := flatten B (directSum U V)
  have hr (r : Rows B (directSum U V)) (h : r ∉ Set.range e)
      (c : Cols B (directSum U V)) : M r c = 0 := by
    let x := joinCoord B (directSum U V) r c
    have h1 : ¬ (∀ j : J, (x j).val < U.1 j) := by
      intro hx
      apply h
      apply coord_mem_first (I := {j : J // j ∈ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) _ r
      intro j
      simpa [x, joinCoord, j.property] using hx j.val
    have h2 : ¬ (∀ j : J, U.1 j ≤ (x j).val) := by
      intro hx
      apply h
      apply coord_mem_second (I := {j : J // j ∈ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) _ r
      intro j
      simpa [x, joinCoord, j.property] using hx j.val
    change (directSum U V).2 x = 0
    simp [directSum, h1, h2]
  have hc (c : Cols B (directSum U V)) (h : c ∉ Set.range d)
      (r : Rows B (directSum U V)) : M r c = 0 := by
    let x := joinCoord B (directSum U V) r c
    have h1 : ¬ (∀ j : J, (x j).val < U.1 j) := by
      intro hx
      apply h
      apply coord_mem_first (I := {j : J // j ∉ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) _ c
      intro j
      simpa [x, joinCoord, j.property] using hx j.val
    have h2 : ¬ (∀ j : J, U.1 j ≤ (x j).val) := by
      intro hx
      apply h
      apply coord_mem_second (I := {j : J // j ∉ B}) (fun j => U.1 j.val) (fun j => V.1 j.val) _ c
      intro j
      simpa [x, joinCoord, j.property] using hx j.val
    change (directSum U V).2 x = 0
    simp [directSum, h1, h2]
  rw [rank_of_supported M e d hr hc]
  have heq : M.submatrix e d = fromBlocks (flatten B U) 0 0 (flatten B V) := by
    ext i j
    cases i with
    | inl r =>
      cases j with
      | inl c =>
        let x := joinCoord B (directSum U V) (e (Sum.inl r)) (d (Sum.inl c))
        have he : x = fun j => Fin.castAdd (V.1 j) (joinCoord B U r c j) := by
          funext j
          by_cases hj : j ∈ B <;> simp [x, joinCoord, e, d, rowEmb, colEmb, fstCoord, hj] <;> rfl
        have h1 : ∀ j : J, (x j).val < U.1 j := by
          intro j
          rw [he]
          exact (joinCoord B U r c j).isLt
        change (directSum U V).2 x = U.2 (joinCoord B U r c)
        simp only [directSum, dif_pos h1]
        apply congrArg U.2
        funext j
        apply Fin.ext
        have hh := congrArg Fin.val (congrFun he j)
        exact hh
      | inr c =>
        let x := joinCoord B (directSum U V) (e (Sum.inl r)) (d (Sum.inr c))
        have h1 : ¬ (∀ j : J, (x j).val < U.1 j) := by
          obtain ⟨j,hj⟩ := hBc
          intro h
          have hh := h j
          have hn : j ∉ B := hj
          change (joinCoord B (directSum U V) (e (Sum.inl r)) (d (Sum.inr c)) j).val < U.1 j at hh
          simp [joinCoord, hn, d, colEmb, sndCoord] at hh
          change U.1 j + (c ⟨j,hn⟩).val < U.1 j at hh
          omega
        have h2 : ¬ (∀ j : J, U.1 j ≤ (x j).val) := by
          obtain ⟨j,hj⟩ := hB
          intro h
          have hh := h j
          change U.1 j ≤ (joinCoord B (directSum U V) (e (Sum.inl r)) (d (Sum.inr c)) j).val at hh
          simp [joinCoord, hj, e, rowEmb, fstCoord] at hh
          exact (Nat.not_le_of_lt (r ⟨j,hj⟩).isLt) hh
        change (directSum U V).2 x = 0
        simp [directSum, h1, h2]
    | inr r =>
      cases j with
      | inl c =>
        let x := joinCoord B (directSum U V) (e (Sum.inr r)) (d (Sum.inl c))
        have h1 : ¬ (∀ j : J, (x j).val < U.1 j) := by
          obtain ⟨j,hj⟩ := hB
          intro h
          have hh := h j
          change (joinCoord B (directSum U V) (e (Sum.inr r)) (d (Sum.inl c)) j).val < U.1 j at hh
          simp [joinCoord, hj, e, rowEmb, sndCoord] at hh
          change U.1 j + (r ⟨j,hj⟩).val < U.1 j at hh
          omega
        have h2 : ¬ (∀ j : J, U.1 j ≤ (x j).val) := by
          obtain ⟨j,hj⟩ := hBc
          have hn : j ∉ B := hj
          intro h
          have hh := h j
          change U.1 j ≤ (joinCoord B (directSum U V) (e (Sum.inr r)) (d (Sum.inl c)) j).val at hh
          simp [joinCoord, hn, d, colEmb, fstCoord] at hh
          exact (Nat.not_le_of_lt (c ⟨j,hn⟩).isLt) hh
        change (directSum U V).2 x = 0
        simp [directSum, h1, h2]
      | inr c =>
        let x := joinCoord B (directSum U V) (e (Sum.inr r)) (d (Sum.inr c))
        have he : x = fun j => Fin.natAdd (U.1 j) (joinCoord B V r c j) := by
          funext j
          by_cases hj : j ∈ B <;> simp [x, joinCoord, e, d, rowEmb, colEmb, sndCoord, hj] <;> rfl
        have h1 : ¬ (∀ j : J, (x j).val < U.1 j) := by
          obtain ⟨j,hj⟩ := hB
          intro h
          have hh := h j
          rw [he] at hh
          simp at hh
        have h2 : ∀ j : J, U.1 j ≤ (x j).val := by
          intro j
          rw [he]
          simp
        change (directSum U V).2 x = V.2 (joinCoord B V r c)
        simp only [directSum, dif_neg h1, dif_pos h2]
        apply congrArg V.2
        funext j
        apply Fin.ext
        have hh := congrArg Fin.val (congrFun he j)
        change (x j).val = U.1 j + (joinCoord B V r c j).val at hh
        change (x j).val - U.1 j = (joinCoord B V r c j).val
        omega
  rw [heq, rank_blocks]


-- An exact endpoint-facing unfolding check. Local proof is independent of any OpenAI import;
-- see Le Blanc §4.2, p.14 and the explicit coordinate reassignment design inspiration
-- at OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
-- Price/Movement.lean (move_leg_left, move_one); only Mathlib supplies formal proofs.
theorem rank_directSum_inline (B : Set J) (hB : B.Nonempty) (hBc : Bᶜ.Nonempty) :
    letI : DecidableEq J := Classical.decEq J
    letI : DecidablePred (fun j : J => j ∈ B) := Classical.decPred _
    let Tensor := Σ dims : J → Nat, (∀ j : J, Fin (dims j)) → k
    let directSum := fun (U V : Tensor) =>
      (⟨fun j => U.1 j + V.1 j, fun x =>
        if h : ∀ j : J, (x j).val < U.1 j then
          U.2 (fun j => Fin.castLT (x j) (h j))
        else if h : ∀ j : J, U.1 j ≤ (x j).val then
          V.2 (fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (x j)) (h j))
        else 0⟩ : Tensor)
    let rankOf := fun U : Tensor =>
      Matrix.rank (Matrix.of
        (fun (row : ∀ j : { j : J // j ∈ B }, Fin (U.1 j.val))
             (col : ∀ j : { j : J // j ∉ B }, Fin (U.1 j.val)) =>
          U.2 (fun j => if h : j ∈ B then row ⟨j, h⟩ else col ⟨j, h⟩)))
    ∀ U V : Tensor, rankOf (directSum U V) = rankOf U + rankOf V := by
  classical
  dsimp only
  intro U V
  exact rank_directSum B hB hBc U V

end SpectralBlock



open Matrix
open scoped Kronecker

namespace SpectralKron

variable {K : Type*} [Field K]

theorem rank_pad {m n s : Type*} [Fintype m] [Fintype n] [Fintype s]
    (A : Matrix m n K) (P : Matrix s m K) (Q : Matrix n s K)
    (r : m → s) (c : n → s) (hr : (P * A * Q).submatrix r c = A) :
    (P * A * Q).rank = A.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc A.rank = ((P * A * Q).submatrix r c).rank := congrArg Matrix.rank hr.symm
      _ ≤ (P * A * Q).rank := Matrix.rank_submatrix_le_of_finite_width _ _ _

theorem mul_units_kron {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) (ha : IsUnit A) (hb : IsUnit B) :
    IsUnit (A ⊗ₖ B) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine ⟨⟨(a : Matrix m m K) ⊗ₖ (b : Matrix n n K),
    (↑a⁻¹ : Matrix m m K) ⊗ₖ (↑b⁻¹ : Matrix n n K), ?_, ?_⟩, rfl⟩
  · rw [← mul_kronecker_mul]
    simp
  · rw [← mul_kronecker_mul]
    simp

theorem rank_left_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n K) (V : Matrix m m K) (hV : IsUnit V) :
    (V * A).rank = A.rank := by
  obtain ⟨v, rfl⟩ := hV
  apply le_antisymm (Matrix.rank_mul_le_right _ _)
  have h := Matrix.rank_mul_le_right (↑v⁻¹ : Matrix m m K) ((v : Matrix m m K) * A)
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at h

theorem rank_right_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (U : Matrix n n K) (hU : IsUnit U) :
    (A * U).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hU
  apply le_antisymm (Matrix.rank_mul_le_left _ _)
  have h := Matrix.rank_mul_le_left (A * (u : Matrix n n K)) (↑u⁻¹ : Matrix n n K)
  rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h

theorem diagonal_form {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) :
    ∃ (V U : Matrix m m K) (d : m → K), IsUnit V ∧ IsUnit U ∧ A = V * diagonal d * U := by
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  refine ⟨_, _, D, ?_, ?_, h⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp

theorem rank_diag_kron {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a : m → K) (b : n → K) :
    ((diagonal a) ⊗ₖ (diagonal b)).rank = (diagonal a).rank * (diagonal b).rank := by
  classical
  rw [diagonal_kronecker_diagonal, rank_diagonal, rank_diagonal, rank_diagonal]
  let e : {x : m × n // a x.1 * b x.2 ≠ 0} ≃ {i : m // a i ≠ 0} × {j : n // b j ≠ 0} :=
    { toFun := fun x => (⟨x.1.1, (mul_ne_zero_iff.mp x.2).1⟩, ⟨x.1.2, (mul_ne_zero_iff.mp x.2).2⟩)
      invFun := fun x => ⟨(x.1.1,x.2.1), mul_ne_zero x.1.2 x.2.2⟩
      left_inv := fun x => by ext <;> rfl
      right_inv := fun x => by ext <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

theorem rank_square_kron {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨V, U, a, hv, hu, ha⟩ := diagonal_form A
  obtain ⟨V', U', b, hv', hu', hb⟩ := diagonal_form B
  rw [ha, hb, mul_kronecker_mul, mul_kronecker_mul,
      rank_right_unit _ _ (mul_units_kron _ _ hu hu'),
      rank_left_unit _ _ (mul_units_kron _ _ hv hv'),
      rank_right_unit _ _ hu, rank_left_unit _ _ hv,
      rank_right_unit _ _ hu', rank_left_unit _ _ hv']
  exact rank_diag_kron a b

/-- Extend a rectangular matrix to a square matrix with zero rows and columns.
The row and column embeddings remain explicit, including empty types. -/
theorem padding {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    ∃ (P : Matrix (m ⊕ n) m K) (Q : Matrix n (m ⊕ n) K),
      (P * A * Q).submatrix Sum.inl Sum.inr = A := by
  classical
  let P : Matrix (m ⊕ n) m K := Matrix.of fun i j => if i = Sum.inl j then 1 else 0
  let Q : Matrix n (m ⊕ n) K := Matrix.of fun i j => if j = Sum.inr i then 1 else 0
  refine ⟨P,Q,?_⟩
  have hp : P.submatrix Sum.inl id = (1 : Matrix m m K) := by
    ext i j
    simp [P, Matrix.one_apply]
  have hq : Q.submatrix id Sum.inr = (1 : Matrix n n K) := by
    ext i j
    simp [Q, Matrix.one_apply, eq_comm]
  rw [Matrix.submatrix_mul _ _ Sum.inl id Sum.inr Function.bijective_id,
    Matrix.submatrix_mul _ _ Sum.inl id id Function.bijective_id, hp, hq]
  simp

theorem rank_kron {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n K) (B : Matrix m' n' K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨P,Q,hA⟩ := padding A
  obtain ⟨P',Q',hB⟩ := padding B
  have hAB :
      ((P ⊗ₖ P') * (A ⊗ₖ B) * (Q ⊗ₖ Q')).submatrix
        (Prod.map Sum.inl Sum.inl) (Prod.map Sum.inr Sum.inr) = A ⊗ₖ B := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← kroneckerMap_submatrix_submatrix, hA, hB]
  calc (A ⊗ₖ B).rank = ((P ⊗ₖ P') * (A ⊗ₖ B) * (Q ⊗ₖ Q')).rank :=
          (rank_pad _ _ _ _ _ hAB).symm
    _ = ((P * A * Q) ⊗ₖ (P' * B * Q')).rank := by rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    _ = (P * A * Q).rank * (P' * B * Q').rank := rank_square_kron _ _
    _ = A.rank * B.rank := by rw [rank_pad _ _ _ _ _ hA, rank_pad _ _ _ _ _ hB]

/-- The pointwise split of each mixed-radix index, used on either side
of the partition. No nonempty-leg hypothesis is required. -/
def splitIndex {I : Type*} (a b : I → Nat) :
    (∀ i : I, Fin (a i * b i)) ≃ ((∀ i : I, Fin (a i)) × (∀ i : I, Fin (b i))) where
  toFun x := (fun i => (finProdFinEquiv.symm (x i)).1,
    fun i => (finProdFinEquiv.symm (x i)).2)
  invFun x i := finProdFinEquiv (x.1 i, x.2 i)
  left_inv x := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (x i)
  right_inv x := by
    ext i <;> simp

/-- Flatten the tensor on the given bipartition. -/
def flatten {J : Type*} (B : Set J) [DecidablePred (fun j : J => j ∈ B)]
    (d : J → Nat) (T : (∀ j : J, Fin (d j)) → K) :
    Matrix (∀ j : { j : J // j ∈ B }, Fin (d j.val))
      (∀ j : { j : J // j ∉ B }, Fin (d j.val)) K :=
  Matrix.of fun row col => T (fun j => if h : j ∈ B then row ⟨j,h⟩ else col ⟨j,h⟩)

/-- Actual mixed-radix tensor product from the reviewed endpoint. -/
theorem flatten_tensorProduct_rank {J : Type*} [Fintype J] (B : Set J)
    [DecidablePred (fun j : J => j ∈ B)] (a b : J → Nat)
    (T : (∀ j : J, Fin (a j)) → K) (U : (∀ j : J, Fin (b j)) → K) :
    (flatten B (fun j => a j * b j)
      (fun x => T (fun j => (finProdFinEquiv.symm (x j)).1) *
                U (fun j => (finProdFinEquiv.symm (x j)).2))).rank =
      (flatten B a T).rank * (flatten B b U).rank := by
  classical
  let eR := splitIndex (fun j : { j : J // j ∈ B } => a j.val)
    (fun j : { j : J // j ∈ B } => b j.val)
  let eC := splitIndex (fun j : { j : J // j ∉ B } => a j.val)
    (fun j : { j : J // j ∉ B } => b j.val)
  have h : flatten B (fun j => a j * b j)
      (fun x => T (fun j => (finProdFinEquiv.symm (x j)).1) *
                U (fun j => (finProdFinEquiv.symm (x j)).2)) =
      ((flatten B a T) ⊗ₖ (flatten B b U)).submatrix eR eC := by
    ext row col
    change T _ * U _ = T _ * U _
    congr 1
    · apply congrArg T
      funext j
      by_cases hj : j ∈ B <;> simp [eR,eC,splitIndex,hj]
    · apply congrArg U
      funext j
      by_cases hj : j ∈ B <;> simp [eR,eC,splitIndex,hj]
  rw [h, Matrix.rank_submatrix, rank_kron]

end SpectralKron




open scoped BigOperators
namespace SpectralCompact
noncomputable section
variable {k : Type*} {J : Type*} [Field k] [Fintype J] [DecidableEq J]
abbrev Tensor (k J : Type*) := Σ dims : J → Nat, (∀ j : J, Fin (dims j)) → k
def restricts (U V : Tensor k J) :=
    ∃ maps : ∀ j : J, Matrix (Fin (V.1 j)) (Fin (U.1 j)) k,
      ∀ y : ∀ j : J, Fin (V.1 j),
        V.2 y = Finset.sum Finset.univ (fun x : ∀ j : J, Fin (U.1 j) =>
          U.2 x * Finset.prod Finset.univ (fun j : J => maps j (y j) (x j)))
def equivalent (U V : Tensor k J) := restricts U V ∧ restricts V U
def zero : Tensor k J := ⟨fun _ => 0, fun _ => 0⟩
def one : Tensor k J := ⟨fun _ => 1, fun _ => 1⟩
def directSum (U V : Tensor k J) :=
    (⟨fun j => U.1 j + V.1 j, fun x =>
      if h : ∀ j : J, (x j).val < U.1 j then
        U.2 (fun j => Fin.castLT (x j) (h j))
      else if h : ∀ j : J, U.1 j ≤ (x j).val then
        V.2 (fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (x j)) (h j))
      else 0⟩ : Tensor k J)
def tensorProduct (U V : Tensor k J) :=
    (⟨fun j => U.1 j * V.1 j, fun x =>
      U.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).1) *
      V.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).2)⟩ : Tensor k J)
abbrev cl (U : Tensor k J) : Quot (@equivalent k J _ _ _) := Quot.mk equivalent U
def spectrum : Set (Quot (@equivalent k J _ _ _) → NNReal) :=
    { F | F (cl (zero : Tensor k J)) = 0 ∧
          F (cl (one : Tensor k J)) = 1 ∧
          (∀ U V : Tensor k J, F (cl (directSum U V)) =
            F (cl U) + F (cl V)) ∧
          (∀ U V : Tensor k J, F (cl (tensorProduct U V)) =
            F (cl U) * F (cl V)) ∧
          (∀ U V : Tensor k J, restricts U V → F (cl V) ≤ F (cl U)) }
def D (n : Nat) : Tensor k J := ⟨fun _ => n, fun x => if ∀ j j' : J, x j = x j' then 1 else 0⟩
lemma directSum_D (n : Nat) [Nonempty J] :
  directSum (D (k:=k) (J:=J) n) one = D (n+1) := by
  unfold directSum D one
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext x
  dsimp
  by_cases h : ∀ j : J, (x j).val < n
  · rw [dif_pos h]
    congr 1
    apply propext
    constructor
    · intro ht a b
      exact Fin.ext (congrArg (fun z : Fin n => z.val) (ht a b))
    · intro ht a b
      exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) (ht a b))
  · rw [dif_neg h]
    by_cases h' : ∀ j : J, n ≤ (x j).val
    · rw [if_pos h']
      rw [if_pos]
      intro a b
      apply Fin.ext
      have ha : (x a).val < n+1 := (x a).isLt
      have hb : (x b).val < n+1 := (x b).isLt
      have hA := h' a
      have hB := h' b
      omega
    · rw [if_neg h']
      rw [if_neg]
      intro ht
      apply h
      push_neg at h'
      obtain ⟨a,ha⟩ := h'
      intro b
      rw [ht b a]
      omega
lemma D_zero [Nonempty J] : D (k:=k) (J:=J) 0 = zero := by
  unfold D zero
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›))
lemma D_one : D (k:=k) (J:=J) 1 = one := by
  unfold D one
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext x
  exact if_pos (fun _ _ => Subsingleton.elim _ _)
lemma D_eval [Nonempty J] {F : Quot (@equivalent k J _ _ _) → NNReal}
    (hF : F ∈ spectrum) (n : Nat) : F (cl (D n)) = n := by
  induction n with
  | zero => rw [D_zero]; exact hF.1
  | succ n IH =>
    rw [← directSum_D n, hF.2.2.1, IH, hF.2.1, Nat.cast_succ]

lemma restrict_D (U : Tensor k J) [Nonempty J] :
    restricts (D (Fintype.card ((j : J) → Fin (U.1 j)))) U := by
  classical
  let j₀ := Classical.choice ‹Nonempty J›
  let e := Fintype.equivFin ((j : J) → Fin (U.1 j))
  let maps : ∀ j : J, Matrix (Fin (U.1 j)) (Fin (Fintype.card ((j : J) → Fin (U.1 j)))) k :=
    fun j y a => if y = e.symm a j then (if j = j₀ then U.2 (e.symm a) else 1) else 0
  refine ⟨maps, ?_⟩
  intro y
  symm
  let x₀ : J → Fin (Fintype.card ((j : J) → Fin (U.1 j))) := fun _ => e y
  change (∑ x : J → Fin (Fintype.card ((j : J) → Fin (U.1 j))), (if ∀ j j' : J, x j = x j' then (1:k) else 0) * ∏ j : J, maps j (y j) (x j)) = U.2 y
  rw [Finset.sum_eq_single x₀]
  · simp [x₀, maps, Finset.prod_ite_eq']
  · intro x _ hne
    by_cases hx : ∀ j j' : J, x j = x j'
    · have hxy : ∃ j : J, y j ≠ e.symm (x j) j := by
        by_contra hn
        push_neg at hn
        apply hne
        have hy : y = e.symm (x j₀) := by
          funext j
          rw [← hx j j₀]
          exact hn j
        funext j
        rw [show x₀ j = e y from rfl, hy, Equiv.apply_symm_apply, hx j j₀]
      obtain ⟨j,hj⟩ := hxy
      have hz : (∏ j : J, maps j (y j) (x j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [maps,hj]
      rw [hz,mul_zero]
    · simp [hx]
  · simp

lemma spectrum_bound [Nonempty J] :
  ∃ C : Quot (@equivalent k J _ _ _) → NNReal,
    ∀ F ∈ (spectrum (k:=k) (J:=J)), ∀ q, F q ≤ C q := by
  classical
  have hb : ∀ q : Quot (@equivalent k J _ _ _), ∃ b : NNReal, ∀ F ∈ spectrum, F q ≤ b := by
    intro q
    refine Quot.inductionOn q ?_
    intro U
    refine ⟨(Fintype.card ((j : J) → Fin (U.1 j)) : NNReal), ?_⟩
    intro F hF
    have h := hF.2.2.2.2 _ _ (restrict_D U)
    simpa [D_eval hF] using h
  exact ⟨fun q => Classical.choose (hb q), fun F hF q => Classical.choose_spec (hb q) F hF⟩

lemma spectrum_closed : IsClosed (spectrum (k:=k) (J:=J)) := by
  let Q := Quot (@equivalent k J _ _ _)
  let ev (q : Q) : (Q → NNReal) → NNReal := fun f => f q
  have he (q : Q) : Continuous (ev q) := continuous_apply q
  have hzero : IsClosed {f : Q → NNReal | ev (cl zero) f = 0} :=
    isClosed_eq (he _) continuous_const
  have hone : IsClosed {f : Q → NNReal | ev (cl one) f = 1} :=
    isClosed_eq (he _) continuous_const
  have hadd : IsClosed (⋂ (U : Tensor k J) (V : Tensor k J), {f : Q → NNReal |
    ev (cl (directSum U V)) f = ev (cl U) f + ev (cl V) f}) :=
    isClosed_iInter fun U => isClosed_iInter fun V => isClosed_eq (he _) ((he _).add (he _))
  have hmul : IsClosed (⋂ (U : Tensor k J) (V : Tensor k J), {f : Q → NNReal |
    ev (cl (tensorProduct U V)) f = ev (cl U) f * ev (cl V) f}) :=
    isClosed_iInter fun U => isClosed_iInter fun V => isClosed_eq (he _) ((he _).mul (he _))
  have hmono : IsClosed (⋂ (U : Tensor k J) (V : Tensor k J) (_ : restricts U V),
    {f : Q → NNReal | ev (cl V) f ≤ ev (cl U) f}) :=
    isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun _ => isClosed_le (he _) (he _)
  have heq : spectrum (k:=k) (J:=J) =
    {f : Q → NNReal | ev (cl zero) f = 0} ∩
    ({f : Q → NNReal | ev (cl one) f = 1} ∩
    ((⋂ (U : Tensor k J) (V : Tensor k J), {f : Q → NNReal |
      ev (cl (directSum U V)) f = ev (cl U) f + ev (cl V) f}) ∩
    ((⋂ (U : Tensor k J) (V : Tensor k J), {f : Q → NNReal |
      ev (cl (tensorProduct U V)) f = ev (cl U) f * ev (cl V) f}) ∩
    (⋂ (U : Tensor k J) (V : Tensor k J) (_ : restricts U V),
      {f : Q → NNReal | ev (cl V) f ≤ ev (cl U) f})))) := by
    ext f
    simp [spectrum, ev]
    rfl
  rw [heq]
  exact hzero.inter (hone.inter (hadd.inter (hmul.inter hmono)))

theorem compact [Nonempty J] : IsCompact (spectrum (k:=k) (J:=J)) := by
  obtain ⟨C,hC⟩ := spectrum_bound (k:=k) (J:=J)
  have hcompact : IsCompact {f : Quot (@equivalent k J _ _ _) → NNReal |
      ∀ q, f q ∈ Set.Icc 0 (C q)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact hcompact.of_isClosed_subset spectrum_closed (fun f hf q => ⟨zero_le,hC f hf q⟩)
end
end SpectralCompact


namespace SpectralJoin
open SpectralCompact
variable {k J : Type*} [Field k] [Fintype J]
variable (B : Set J)
noncomputable local instance : DecidableEq J := Classical.decEq J
noncomputable local instance : DecidablePred (fun j : J => j ∈ B) := Classical.decPred _
noncomputable def rk (U : Tensor k J) : Nat := (SpectralRestrict.flatten B U.2).rank
theorem rk_mono (U V : Tensor k J) (h : restricts U V) :
    rk B V ≤ rk B U := by
  obtain ⟨m,hm⟩ := h
  exact SpectralRestrict.rank_restrict B U.2 V.2 m hm
theorem rk_zero : rk B (zero : Tensor k J) = 0 := by
  change (SpectralRestrict.flatten B (d := fun _ : J => 0) (fun _ => (0 : k))).rank = 0
  have h : SpectralRestrict.flatten B (d := fun _ : J => 0) (fun _ => (0 : k)) = 0 := rfl
  rw [h, Matrix.rank_zero]
theorem rk_one : rk B (one : Tensor k J) = 1 := by
  change (SpectralRestrict.flatten B (d := fun _ : J => 1) (fun _ => (1 : k))).rank = 1
  let e := Equiv.ofUnique (SpectralRestrict.Row B (fun _ => 1)) (Fin 1)
  let f := Equiv.ofUnique (SpectralRestrict.Col B (fun _ => 1)) (Fin 1)
  have h : (SpectralRestrict.flatten B (d := fun _ : J => 1) (fun _ => (1 : k))) =
      (1 : Matrix (Fin 1) (Fin 1) k).submatrix e f := by
    ext i j
    change (1 : k) = (1 : Matrix (Fin 1) (Fin 1) k) (e i) (f j)
    simp [Matrix.one_apply, Subsingleton.elim (e i) (f j)]
  rw [h, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_fin]
theorem rk_add (hB : B.Nonempty) (hBc : Bᶜ.Nonempty) (U V : Tensor k J) :
    rk B (directSum U V) = rk B U + rk B V := by
  exact SpectralBlock.rank_directSum_inline B hB hBc U V
theorem rk_mul (U V : Tensor k J) :
    rk B (tensorProduct U V) = rk B U * rk B V := by
  exact SpectralKron.flatten_tensorProduct_rank B U.1 V.1 U.2 V.2
noncomputable def F : Quot (@equivalent k J _ _ _) → NNReal :=
  Quot.lift (fun U => (rk B U : NNReal)) (fun U V he => by
    rw [le_antisymm (rk_mono B V U he.2) (rk_mono B U V he.1)])
theorem F_mem (hB : B.Nonempty) (hBc : Bᶜ.Nonempty) :
    F (k:=k) B ∈ spectrum (k:=k) (J:=J) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (rk B (zero : Tensor k J) : NNReal) = 0
    rw [rk_zero]; simp
  · change (rk B (one : Tensor k J) : NNReal) = 1
    rw [rk_one]; simp
  · intro U V
    change (rk B (directSum U V) : NNReal) = (rk B U : NNReal) + (rk B V : NNReal)
    rw [rk_add B hB hBc]; norm_cast
  · intro U V
    change (rk B (tensorProduct U V) : NNReal) = (rk B U : NNReal) * (rk B V : NNReal)
    rw [rk_mul B]; norm_cast
  · intro U V h
    change (rk B V : NNReal) ≤ (rk B U : NNReal)
    exact_mod_cast rk_mono B U V h
end SpectralJoin


theorem SpectralCompactnessAndFlattenings : (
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
  let spectrum : Set (Quot equivalent → NNReal) :=
    { F | F (tensorClass zero) = 0 ∧
          F (tensorClass one) = 1 ∧
          (∀ U V : Tensor, F (tensorClass (directSum U V)) =
            F (tensorClass U) + F (tensorClass V)) ∧
          (∀ U V : Tensor, F (tensorClass (tensorProduct U V)) =
            F (tensorClass U) * F (tensorClass V)) ∧
          (∀ U V : Tensor, restricts U V → F (tensorClass V) ≤ F (tensorClass U)) }
  IsCompact spectrum ∧ Set.Nonempty spectrum ∧
    ∀ B : Set J, Set.Nonempty B → Set.Nonempty Bᶜ →
      letI : DecidablePred (fun j : J => j ∈ B) := Classical.decPred _
      ∃ F ∈ spectrum, ∀ U : Tensor,
        F (tensorClass U) = (Matrix.rank (Matrix.of
          (fun (row : ∀ j : { j : J // j ∈ B }, Fin (U.1 j.val))
               (col : ∀ j : { j : J // j ∉ B }, Fin (U.1 j.val)) =>
            U.2 (fun j => if h : j ∈ B then row ⟨j, h⟩ else col ⟨j, h⟩))) : NNReal)
) :=
(by
  intro k J _ _ hj
  letI : DecidableEq J := Classical.decEq J
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hAll : ∀ B : Set J, B.Nonempty → Bᶜ.Nonempty → 
      letI : DecidablePred (fun j : J => j ∈ B) := Classical.decPred _
      ∃ F ∈ SpectralCompact.spectrum (k:=k) (J:=J), ∀ U : SpectralCompact.Tensor k J,
        F (SpectralCompact.cl U) = (SpectralJoin.rk B U : NNReal) := by
    intro B hB hBc
    letI : DecidablePred (fun j : J => j ∈ B) := Classical.decPred _
    exact ⟨SpectralJoin.F B, SpectralJoin.F_mem B hB hBc, fun _ => rfl⟩
  have hex : (SpectralCompact.spectrum (k:=k) (J:=J)).Nonempty := by
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card J)
    have hB : ({x} : Set J).Nonempty := ⟨x, by simp⟩
    have hBc : ({x} : Set J)ᶜ.Nonempty := ⟨y, by simpa using Ne.symm hxy⟩
    obtain ⟨F, hF, _⟩ := hAll {x} hB hBc
    exact ⟨F,hF⟩
  exact ⟨SpectralCompact.compact (k:=k) (J:=J), hex, hAll⟩)
