import Mathlib.Data.EReal.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 2000000

/- Lemma 4.3 of Le Blanc, The eñe product and the Riemann hypothesis, §4.1.
The independently reviewed correction reverses only the coordinate-inclusion
monotonicity direction: the source evaluations are nonincreasing under local
linear maps, as required by the projected and embedded blocks. The earlier
type admitted dimension-only log-product Q, formally refuted in the helper
counterexample. This is a translation correction, not a change of English.
The proof constructs finite powers and grouped words by explicit equivalences,
extends active coordinates to all parties with singleton inactive coordinates,
proves literal finite block decomposition and disjoint embeddings, identifies
the binomial group valuation via the diagonal tensor, and uses the manuscript's
analytic squeeze. For the ghost n=1 step we use the usual Mathlib binomial
identity instead of a separate eñe ghost algebra, giving the exact same formula.
OpenAI source inspiration independently inspected: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Price/Defs.lean blob
a626b6a3b82fd36b311228d1ad9aeb48b78b5acc (FlexPrice.mono_kernel,
soft/direct sum conventions) and Price/Movement.lean blob
7982d21b9c5d3a14d17ac613a61b0957db43401b (dependent split and
reindexing move_one/move_leg). Apache-2.0 lean/LICENSE blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. These informed layout and
operation direction only; no OpenAI proof imported, copied or assumed.
All local helper proofs and endpoint independently checked with Mathlib at
6174942a3eb82a0cae809731eeda21bf09eece8c; exact standard axioms only.
-/

open scoped BigOperators
namespace DirectSumPower
abbrev Tensor (J K : Type*) (d : J → Nat) := ((j : J) → Fin (d j)) → K

def tprod {J K : Type*} [Field K] {a b : J → Nat} (X : Tensor J K a) (Y : Tensor J K b) :
    Tensor J K (fun j => a j * b j) := fun i =>
  X (fun j => (finProdFinEquiv.symm (i j)).1) *
    Y (fun j => (finProdFinEquiv.symm (i j)).2)

def consEquiv {m : Nat} (α : Fin (m+1) → Type*) :
    (α 0 × ((i : Fin m) → α i.succ)) ≃ ((i : Fin (m+1)) → α i) where
  toFun p := Fin.cons p.1 p.2
  invFun p := (p 0, Fin.tail p)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv p := Fin.cons_self_tail p

noncomputable def wordEquiv {m : Nat} (a : Fin m → Nat) :
    Fin (∏ i, a i) ≃ ((i : Fin m) → Fin (a i)) :=
   (finCongr (by rw [Fintype.card_pi]; simp)).trans (Fintype.equivFin _).symm

noncomputable def word {J K : Type*} [Field K] {m : Nat} {d : Fin m → J → Nat} {n : J → Nat}
    (e : (j : J) → (Fin (n j) ≃ ((i : Fin m) → Fin (d i j))))
    (X : (i : Fin m) → Tensor J K (d i)) : Tensor J K n :=
  fun c => ∏ i, X i (fun j => e j (c j) i)

theorem word_nonzero {J K : Type*} [Field K] {m : Nat} {d : Fin m → J → Nat} {n : J → Nat}
    (e : (j : J) → (Fin (n j) ≃ ((i : Fin m) → Fin (d i j))))
    (X : (i : Fin m) → Tensor J K (d i)) (hX : ∀ i, X i ≠ 0) :
    word e X ≠ 0 := by
  classical
  have h : ∀ i, ∃ c, X i c ≠ 0 := by
    intro i
    by_contra! H
    exact hX i (funext H)
  choose c hc using h
  intro he
  have hbad := congrFun he (fun j => (e j).symm (fun i => c i j))
  simp only [word, Equiv.apply_symm_apply, Pi.zero_apply] at hbad
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)) hbad

theorem word_value {J K : Type*} [Field K]
    (Q : (d : J → Nat) → Tensor J K d → EReal)
    (hfin : ∀ d (X : Tensor J K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    (hadd : ∀ a b (X : Tensor J K a) (Y : Tensor J K b),
      Q (fun j => a j * b j) (tprod X Y) = Q a X + Q b Y)
    (hperm : ∀ a b (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Tensor J K b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y)
    (m : Nat) (d : Fin m → J → Nat) (n : J → Nat)
    (e : (j : J) → (Fin (n j) ≃ ((i : Fin m) → Fin (d i j))))
    (X : (i : Fin m) → Tensor J K (d i)) (hX : ∀ i, X i ≠ 0) :
    Q n (word e X) = ↑(∑ i, (Q (d i) (X i)).toReal) := by
  classical
  induction m generalizing n with
  | zero =>
    let u : Tensor J K (fun _ => 1) := fun _ => 1
    have unu : tprod u u = u := by funext c; simp [tprod, u]
    have qu := hadd (fun _ => 1) (fun _ => 1) u u
    change Q (fun _ => 1) (tprod u u) = _ at qu
    rw [unu] at qu
    have hune : u ≠ 0 := by
      intro hu
      exact one_ne_zero (congrFun hu (fun _ => 0))
    obtain ⟨hf1,hf2⟩ := hfin _ u hune
    have hu0 : Q (fun _ => 1) u = 0 := by
      have h := congrArg EReal.toReal qu
      rw [EReal.toReal_add hf1 hf2 hf1 hf2] at h
      have h0 : (Q (fun _ => 1) u).toReal = 0 := by linarith
      rw [← EReal.coe_toReal hf1 hf2, h0, EReal.coe_zero]
    let e0 : (j : J) → Fin (n j) ≃ Fin 1 := fun j =>
      finCongr (by
        have h := Fintype.card_congr (e j)
        rw [Fintype.card_pi] at h
        simpa using h)
    have h := hperm n (fun _ => 1) e0 u
    rw [hu0] at h
    have hw : word e X = (fun c => u (fun j => e0 j (c j))) := by
      funext c
      simp [word, u]
    rw [hw, h]
    simp
  | succ m ih =>
    let a : J → Nat := d 0
    let b : J → Nat := fun j => ∏ i : Fin m, d i.succ j
    let eb : (j : J) → Fin (b j) ≃ ((i : Fin m) → Fin (d i.succ j)) :=
      fun j => wordEquiv (fun i => d i.succ j)
    let ew : (j : J) → Fin (a j * b j) ≃ ((i : Fin (m+1)) → Fin (d i j)) :=
      fun j => finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr (Equiv.refl _) (eb j)).trans (consEquiv (fun i : Fin (m+1) => Fin (d i j)))
    let p : (j : J) → Fin (n j) ≃ Fin (a j * b j) := fun j => (e j).trans (ew j).symm
    let Y : Tensor J K b := word eb (fun i => X i.succ)
    have hy : Q b Y = ↑(∑ i : Fin m, (Q (d i.succ) (X i.succ)).toReal) :=
      ih (fun i => d i.succ) b eb (fun i => X i.succ) (fun i => hX i.succ)
    have eqw : word e X = (fun c => tprod (X 0) Y (fun j => p j (c j))) := by
      funext c
      simp only [word, Fin.prod_univ_succ, tprod, Y]
      have he (j : J) : ew j (p j (c j)) = e j (c j) := by
        simp [p]
      have h0 (j : J) : (e j (c j)) 0 = (finProdFinEquiv.symm (p j (c j))).1 := by
        rw [← he j]
        rfl
      have hs (j : J) (i : Fin m) : (e j (c j)) i.succ =
          eb j (finProdFinEquiv.symm (p j (c j))).2 i := by
        rw [← he j]
        rfl
      simp only [h0, hs]
    rw [eqw, hperm, hadd, hy, Fin.sum_univ_succ, EReal.coe_add]
    rw [EReal.coe_toReal (hfin _ _ (hX 0)).1 (hfin _ _ (hX 0)).2]

/-- The ordinary m-th power is one instance of the varying-word statement. -/
noncomputable def powerEquiv (m r : Nat) : Fin (r^m) ≃ (Fin m → Fin r) :=
  (finCongr (by simp)).trans (wordEquiv (fun _ : Fin m => r))

theorem uniform_value {J K : Type*} [Field K]
    (Q : (d : J → Nat) → Tensor J K d → EReal)
    (hfin : ∀ d (X : Tensor J K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    (hadd : ∀ a b (X : Tensor J K a) (Y : Tensor J K b),
      Q (fun j => a j * b j) (tprod X Y) = Q a X + Q b Y)
    (hperm : ∀ a b (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Tensor J K b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y)
    (m : Nat) (d : J → Nat) (X : Tensor J K d) (hX : X ≠ 0) :
    Q (fun j => (d j)^m) (word (fun j => powerEquiv m (d j)) (fun _ => X)) =
      ↑((m : ℝ) * (Q d X).toReal) := by
  have h := word_value Q hfin hadd hperm m (fun _ => d) (fun j => (d j)^m)
      (fun j => powerEquiv m (d j)) (fun _ => X) (fun _ => hX)
  simpa using h
end DirectSumPower


open scoped BigOperators Classical
namespace BinomialGroup

abbrev Word (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

theorem card_word (m k : ℕ) : Fintype.card (Word m k) = m.choose k := by
  simp [Word]

noncomputable def wordEquiv (m k : ℕ) : Word m k ≃ Fin (m.choose k) :=
  Fintype.equivOfCardEq (by simp [card_word])

noncomputable def leftSlots {m k} (w : Word m k) : {i : Fin m // i ∈ w.1} ≃ Fin k :=
  Fintype.equivOfCardEq (by simp [Fintype.card_coe, w.2])

noncomputable def rightSlots {m k} (w : Word m k) : {i : Fin m // i ∉ w.1} ≃ Fin (m-k) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl]; simp [Fintype.card_coe, w.2])

noncomputable def encode {m k : ℕ} {A C : Type*} (p : Word m k × (Fin k → A) × (Fin (m-k) → C)) : Fin m → A ⊕ C :=
  fun i => if h : i ∈ p.1.1 then Sum.inl (p.2.1 (leftSlots p.1 ⟨i,h⟩))
    else Sum.inr (p.2.2 (rightSlots p.1 ⟨i,h⟩))

theorem encode_left {m k : ℕ} {A C : Type*}
    (w : Word m k) (a : Fin k → A) (b : Fin (m-k) → C) (i : Fin m) (h : i ∈ w.1) :
    encode (w,a,b) i = Sum.inl (a (leftSlots w ⟨i,h⟩)) := by simp [encode,h]

theorem encode_right {m k : ℕ} {A C : Type*}
    (w : Word m k) (a : Fin k → A) (b : Fin (m-k) → C) (i : Fin m) (h : i ∉ w.1) :
    encode (w,a,b) i = Sum.inr (b (rightSlots w ⟨i,h⟩)) := by simp [encode,h]

theorem encode_isLeft {m k : ℕ} {A C : Type*}
    (w : Word m k) (a : Fin k → A) (b : Fin (m-k) → C) (i : Fin m) :
    (encode (w,a,b) i).isLeft = true ↔ i ∈ w.1 := by
  by_cases h : i ∈ w.1 <;> simp [encode,h]

theorem encode_injective {m k : ℕ} {A C : Type*} :
    Function.Injective (encode (m:=m) (k:=k) (A:=A) (C:=C)) := by
  rintro ⟨w,a,b⟩ ⟨v,c,d⟩ H
  have hw : w = v := by
    apply Subtype.ext
    ext i
    rw [← encode_isLeft w a b i, ← encode_isLeft v c d i, congrFun H i]
  subst v
  have ha : a = c := by
    funext j
    let i := (leftSlots w).symm j
    have hi := congrFun H i.val
    rw [encode_left w a b i.val i.property, encode_left w c d i.val i.property] at hi
    have h' := Sum.inl.inj hi
    simpa [i] using h'
  have hb : b = d := by
    funext j
    let i := (rightSlots w).symm j
    have hi := congrFun H i.val
    rw [encode_right w a b i.val i.property, encode_right w c d i.val i.property] at hi
    have h' := Sum.inr.inj hi
    simpa [i] using h'
  subst c
  subst d
  rfl

def tag {m : ℕ} {A C : Type*} (p : Fin m → A ⊕ C) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (p i).isLeft = true)

theorem tag_encode {m k : ℕ} {A C : Type*}
    (w : Word m k) (a : Fin k → A) (b : Fin (m-k) → C) :
    tag (encode (w,a,b)) = w.1 := by
  ext i
  simp [tag,encode_isLeft]

theorem range_encode {m k : ℕ} {A C : Type*} (p : Fin m → A ⊕ C) :
    (∃ z : Word m k × (Fin k → A) × (Fin (m-k) → C), encode z = p) ↔ (tag p).card = k := by
  constructor
  · rintro ⟨⟨w,a,b⟩,rfl⟩
    rw [tag_encode,w.2]
  · intro h
    let w : Word m k := ⟨tag p,h⟩
    have hl (i : {i : Fin m // i ∈ w.1}) : ∃ a : A, p i.val = Sum.inl a := by
      have H : (p i.val).isLeft = true := by simpa [w,tag] using i.property
      cases he : p i.val <;> simp_all
    have hr (i : {i : Fin m // i ∉ w.1}) : ∃ b : C, p i.val = Sum.inr b := by
      have H : ¬ (p i.val).isLeft = true := by simpa [w,tag] using i.property
      cases he : p i.val <;> simp_all
    let a : Fin k → A := fun j => Classical.choose (hl ((leftSlots w).symm j))
    let b : Fin (m-k) → C := fun j => Classical.choose (hr ((rightSlots w).symm j))
    refine ⟨(w,a,b),?_⟩
    funext i
    by_cases hi : i ∈ w.1
    · rw [encode_left w a b i hi]
      have H := Classical.choose_spec (hl ⟨i,hi⟩)
      simpa [a] using H.symm
    · rw [encode_right w a b i hi]
      have H := Classical.choose_spec (hr ⟨i,hi⟩)
      simpa [b] using H.symm

noncomputable def embedding {m k : ℕ} {A C : Type*} :
    Word m k × (Fin k → A) × (Fin (m-k) → C) ↪ (Fin m → A ⊕ C) :=
  ⟨encode, encode_injective⟩

end BinomialGroup

namespace BinomialGroup
variable {L : Type*} [Nonempty L] {A C : L → Type*} {K : Type*} [Field K]

noncomputable def sumValue (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (v : (j : L) → A j ⊕ C j) : K :=
  Function.extend (fun (x : (j : L) → A j) j => Sum.inl (x j)) X (fun _ => 0) v +
  Function.extend (fun (y : (j : L) → C j) j => Sum.inr (y j)) Y (fun _ => 0) v

theorem sumValue_inl (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (x : (j : L) → A j) : sumValue X Y (fun j => Sum.inl (x j)) = X x := by
  unfold sumValue
  have hinj : Function.Injective (fun (u : (j : L) → A j) j => (Sum.inl (u j) : A j ⊕ C j)) := by
    intro u v h
    funext j
    exact Sum.inl.inj (congrFun h j)
  rw [hinj.extend_apply]
  have hno : ¬ ∃ p : (j : L) → C j, (fun j => Sum.inr (p j)) = fun j => Sum.inl (x j) := by
    rintro ⟨p,hp⟩
    obtain ⟨j⟩ := ‹Nonempty L›
    exact Sum.inr_ne_inl (congrFun hp j)
  rw [Function.extend_apply' _ _ _ hno, add_zero]

theorem sumValue_inr (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (y : (j : L) → C j) : sumValue X Y (fun j => Sum.inr (y j)) = Y y := by
  unfold sumValue
  have hinj : Function.Injective (fun (u : (j : L) → C j) j => (Sum.inr (u j) : A j ⊕ C j)) := by
    intro u v h
    funext j
    exact Sum.inr.inj (congrFun h j)
  rw [hinj.extend_apply]
  have hno : ¬ ∃ p : (j : L) → A j, (fun j => Sum.inl (p j)) = fun j => Sum.inr (y j) := by
    rintro ⟨p,hp⟩
    obtain ⟨j⟩ := ‹Nonempty L›
    exact Sum.inl_ne_inr (congrFun hp j)
  rw [Function.extend_apply' _ _ _ hno, zero_add]

theorem sumValue_mixed (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (v : (j : L) → A j ⊕ C j) (jl jr : L) (a : A jl) (b : C jr)
    (hl : v jl = Sum.inl a) (hr : v jr = Sum.inr b) :
    sumValue X Y v = 0 := by
  have hnL : ¬ ∃ p : (j : L) → A j, (fun j => Sum.inl (p j)) = v := by
    rintro ⟨p,hp⟩
    have hh := congrFun hp jr
    rw [hr] at hh
    exact Sum.inl_ne_inr hh
  have hnR : ¬ ∃ p : (j : L) → C j, (fun j => Sum.inr (p j)) = v := by
    rintro ⟨p,hp⟩
    have hh := congrFun hp jl
    rw [hl] at hh
    exact Sum.inr_ne_inl hh
  unfold sumValue
  rw [Function.extend_apply' _ _ _ hnL, Function.extend_apply' _ _ _ hnR, add_zero]

theorem grouped_same {m k : ℕ} (w : Word m k)
    (x : (j : L) → Fin k → A j) (y : (j : L) → Fin (m-k) → C j)
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K) :
    (∏ i : Fin m, sumValue X Y (fun j => encode (w,x j,y j) i)) =
      (∏ u : Fin k, X (fun j => x j u)) * (∏ v : Fin (m-k), Y (fun j => y j v)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m => i ∈ w.1) (fun i : Fin m => sumValue X Y (fun j => encode (w,x j,y j) i))]
  apply congrArg₂ (fun a b : K => a*b)
  · letI : Fintype {i : Fin m // i ∈ w.1} := Subtype.fintype _
    refine Fintype.prod_equiv (leftSlots w) (fun i => sumValue X Y (fun j => encode (w,x j,y j) i.val)) (fun u => X (fun j => x j u)) ?_
    intro i
    have he : (fun j => encode (w,x j,y j) i.val) =
        fun j => Sum.inl (x j (leftSlots w i)) := by
      funext j; exact encode_left w _ _ _ i.property
    rw [he,sumValue_inl]
  · refine Fintype.prod_equiv (rightSlots w) (fun i => sumValue X Y (fun j => encode (w,x j,y j) i.val)) (fun u => Y (fun j => y j u)) ?_
    intro i
    have he : (fun j => encode (w,x j,y j) i.val) =
        fun j => Sum.inr (y j (rightSlots w i)) := by
      funext j; exact encode_right w _ _ _ i.property
    rw [he,sumValue_inr]

theorem grouped_mixed {m k : ℕ} (w : L → Word m k)
    (x : (j : L) → Fin k → A j) (y : (j : L) → Fin (m-k) → C j)
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (jl jr : L) (h : w jl ≠ w jr) :
    (∏ i : Fin m, sumValue X Y (fun j => encode (w j,x j,y j) i)) = 0 := by
  classical
  have hn : (w jl).1 ≠ (w jr).1 := fun h' => h (Subtype.ext h')
  have he : ∃ i : Fin m, ¬ (i ∈ (w jl).1 ↔ i ∈ (w jr).1) := by
    by_contra! hh
    exact hn (Finset.ext hh)
  obtain ⟨i,hi⟩ := he
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hL : i ∈ (w jl).1
  · have hR : i ∉ (w jr).1 := fun hr => hi (iff_of_true hL hr)
    exact sumValue_mixed X Y _ jl jr _ _ (encode_left _ _ _ i hL) (encode_right _ _ _ i hR)
  · have hR : i ∈ (w jr).1 := by by_contra! hr; exact hi (iff_of_false hL hr)
    exact sumValue_mixed X Y _ jr jl _ _ (encode_left _ _ _ i hR) (encode_right _ _ _ i hL)

end BinomialGroup

namespace BinomialGroup
variable {L : Type*} [Nonempty L] {A C : L → Type*} {K : Type*} [Field K]

abbrev GroupData (L : Type*) (A C : L → Type*) (m k : ℕ) :=
  (j : L) → Word m k × (Fin k → A j) × (Fin (m-k) → C j)

noncomputable def groupMap {m k : ℕ} (z : GroupData L A C m k) : (j : L) → Fin m → A j ⊕ C j :=
  fun j => encode (z j)

theorem groupMap_injective {m k : ℕ} :
    Function.Injective (groupMap (L:=L) (A:=A) (C:=C) (m:=m) (k:=k)) := by
  intro z z' h
  funext j
  exact encode_injective (congrFun h j)

theorem groupMap_range {m k : ℕ} (p : (j : L) → Fin m → A j ⊕ C j) :
    (∃ z : GroupData L A C m k, groupMap z = p) ↔ ∀ j, (tag (p j)).card = k := by
  constructor
  · rintro ⟨z,rfl⟩ j
    exact (range_encode _).mp ⟨z j,rfl⟩
  · intro h
    classical
    let z := fun j => Classical.choose ((range_encode (p j)).mpr (h j))
    exact ⟨z, funext fun j => Classical.choose_spec ((range_encode (p j)).mpr (h j))⟩

noncomputable def rawPower {m : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (p : (j : L) → Fin m → A j ⊕ C j) : K :=
  ∏ i : Fin m, sumValue X Y (fun j => p j i)

noncomputable def groupBlock {m k : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (z : GroupData L A C m k) : K :=
  if ∀ j j', (z j).1 = (z j').1 then
    (∏ u : Fin k, X (fun j => (z j).2.1 u)) * (∏ v : Fin (m-k), Y (fun j => (z j).2.2 v))
  else 0

theorem restriction_group {m k : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K) (z : GroupData L A C m k) :
    rawPower X Y (groupMap z) = groupBlock X Y z := by
  classical
  unfold rawPower groupMap groupBlock
  by_cases h : ∀ j j', (z j).1 = (z j').1
  · rw [if_pos h]
    let j0 : L := Classical.choice ‹Nonempty L›
    have he : (fun i : Fin m => sumValue X Y (fun j => encode (z j) i)) =
        fun i => sumValue X Y (fun j => encode ((z j0).1,(z j).2.1,(z j).2.2) i) := by
      funext i
      congr 1
      funext j
      have he' : z j = ((z j0).1,(z j).2.1,(z j).2.2) := by
        exact Prod.ext (h j j0) (Prod.ext rfl rfl)
      rw [← he']
    rw [he]
    exact grouped_same _ _ _ X Y
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,j',hj⟩ := h
    exact grouped_mixed (fun j => (z j).1) (fun j => (z j).2.1) (fun j => (z j).2.2) X Y j j' hj

theorem raw_mixed {m : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (p : (j : L) → Fin m → A j ⊕ C j)
    (jl jr : L) (h : tag (p jl) ≠ tag (p jr)) : rawPower X Y p = 0 := by
  classical
  have he : ∃ i : Fin m, ¬ (i ∈ tag (p jl) ↔ i ∈ tag (p jr)) := by
    by_contra! H
    exact h (Finset.ext H)
  obtain ⟨i,hi⟩ := he
  simp [tag] at hi
  unfold rawPower
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hL : p jl i <;> cases hR : p jr i <;> simp [hL,hR] at hi
  · exact sumValue_mixed X Y _ jl jr _ _ hL hR
  · exact sumValue_mixed X Y _ jr jl _ _ hR hL

noncomputable def extBlock {m k : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (p : (j : L) → Fin m → A j ⊕ C j) : K :=
  Function.extend (groupMap (m:=m) (k:=k)) (groupBlock X Y) (fun _ => 0) p

theorem extBlock_eq {m k : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (p : (j : L) → Fin m → A j ⊕ C j) :
    extBlock (k:=k) X Y p = if ∀ j, (tag (p j)).card = k then rawPower X Y p else 0 := by
  classical
  unfold extBlock
  by_cases h : ∀ j, (tag (p j)).card = k
  · rw [if_pos h]
    obtain ⟨z,rfl⟩ := (groupMap_range p).mpr h
    rw [groupMap_injective.extend_apply,restriction_group]
  · rw [if_neg h]
    apply Function.extend_apply'
    exact fun hn => h ((groupMap_range p).mp hn)

theorem block_sum {m : ℕ}
    (X : ((j : L) → A j) → K) (Y : ((j : L) → C j) → K)
    (p : (j : L) → Fin m → A j ⊕ C j) :
    rawPower X Y p =
      ∑ k : Fin (m+1), extBlock (k:=k.val) X Y p := by
  classical
  simp only [extBlock_eq]
  let j0 : L := Classical.choice ‹Nonempty L›
  let k0 : Fin (m+1) := ⟨(tag (p j0)).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (tag (p j0)))⟩
  by_cases h : ∀ j, (tag (p j)).card = k0.val
  · rw [Finset.sum_eq_single k0, if_pos h]
    · intro k _ hk
      rw [if_neg]
      intro hh
      exact hk (Fin.ext ((hh j0).symm))
    · intro hh
      exact (hh (Finset.mem_univ _)).elim
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    have hz : rawPower X Y p = 0 := raw_mixed X Y p j j0 (fun hh => hj (congrArg Finset.card hh))
    simp [hz]

end BinomialGroup


open scoped BigOperators
namespace DirectSumHelpers

abbrev Coord {J : Type*} (d : J → ℕ) := (j : J) → Fin (d j)
abbrev Ten (K : Type*) {J : Type*} (d : J → ℕ) := Coord d → K
noncomputable def inc {K J : Type*} [Zero K] {a b : J → ℕ}
    (e : (j : J) → Fin (a j) ↪ Fin (b j)) (X : Ten K a) : Ten K b :=
  Function.extend (fun i : Coord a => fun j => e j (i j)) X (fun _ => 0)
theorem coord_inj {J : Type*} {a b : J → ℕ}
    (e : (j : J) → Fin (a j) ↪ Fin (b j)) :
    Function.Injective (fun i : Coord a => fun j => e j (i j)) := by
  intro x y h
  funext j
  exact (e j).injective (congrFun h j)

theorem inc_apply {K J : Type*} [Zero K] {a b : J → ℕ}
    (e : (j : J) → Fin (a j) ↪ Fin (b j)) (X : Ten K a) (i : Coord a) :
    inc e X (fun j => e j (i j)) = X i :=
  (coord_inj e).extend_apply X (fun _ => 0) i

theorem inc_ne_zero {K J : Type*} [Zero K] {a b : J → ℕ}
    (e : (j : J) → Fin (a j) ↪ Fin (b j)) (X : Ten K a)
    (hX : X ≠ 0) : inc e X ≠ 0 := by
  intro h
  apply hX
  funext i
  rw [← inc_apply e X i, h]
  rfl

theorem inc_Q_eq {K J : Type*} [Zero K]
    (Q : (d : J → ℕ) → Ten K d → EReal)
    (hmono : ∀ (a b : J → ℕ) (e : (j : J) → Fin (a j) ↪ Fin (b j)),
        (∀ X : Ten K a, Q b (inc e X) ≤ Q a X) ∧
        (∀ Y : Ten K b, Q a (fun i => Y (fun j => e j (i j))) ≤ Q b Y))
    {a b : J → ℕ} (e : (j : J) → Fin (a j) ↪ Fin (b j)) (X : Ten K a) :
    Q b (inc e X) = Q a X := by
  apply le_antisymm
  · exact (hmono a b e).1 X
  · simpa only [inc_apply] using (hmono a b e).2 (inc e X)

theorem toReal_prod {K J : Type*} [Zero K]
    (Q : (d : J → ℕ) → Ten K d → EReal)
    (hfin : ∀ (d : J → ℕ) (X : Ten K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    {a b c : J → ℕ} (X : Ten K a) (Y : Ten K b) (Z : Ten K c)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Q c Z = Q a X + Q b Y) :
    (Q c Z).toReal = (Q a X).toReal + (Q b Y).toReal := by
  rw [hz]
  exact EReal.toReal_add (hfin a X hx).1 (hfin a X hx).2
    (hfin b Y hy).1 (hfin b Y hy).2

theorem blocks_proj {K J : Type*} [AddCommMonoid K] {r : ℕ}
    {a : Fin r → J → ℕ} {b : J → ℕ}
    (e : (k : Fin r) → (j : J) → Fin (a k j) ↪ Fin (b j))
    (X : (k : Fin r) → Ten K (a k))
    (hdis : ∀ k l : Fin r, k ≠ l → ∀ (x : Coord (a k)) (y : Coord (a l)),
      (fun j => e k j (x j)) ≠ (fun j => e l j (y j)))
    (k : Fin r) :
    (fun i : Coord (a k) =>
      (∑ l : Fin r, inc (e l) (X l)) (fun j => e k j (i j))) = X k := by
  classical
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · exact inc_apply (e k) (X k) i
  · intro l _ hl
    unfold inc
    apply Function.extend_apply'
    rintro ⟨y, hy⟩
    exact (hdis l k hl y i) hy
  · simp

theorem blocks_gap {K J : Type*} [AddCommMonoid K] {r : ℕ}
    (Q : (d : J → ℕ) → Ten K d → EReal)
    (hfin : ∀ d (X : Ten K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    (hmono : ∀ (a b : J → ℕ) (e : (j : J) → Fin (a j) ↪ Fin (b j)),
        (∀ X : Ten K a, Q b (inc e X) ≤ Q a X) ∧
        (∀ Y : Ten K b, Q a (fun i => Y (fun j => e j (i j))) ≤ Q b Y))
    (W : ℝ)
    (hcost : ∀ (d : J → ℕ) (r : ℕ), 0 < r → ∀ X : Fin r → Ten K d,
      ∃ m : Fin r, (∀ i : Fin r, Q d (X i) ≤ Q d (X m)) ∧
        Q d (∑ i, X i) ≤ Q d (X m) + ↑(W * Real.log (r : ℝ)))
    (hr : 0 < r) {a : Fin r → J → ℕ} {b : J → ℕ}
    (e : (k : Fin r) → (j : J) → Fin (a k j) ↪ Fin (b j))
    (X : (k : Fin r) → Ten K (a k))
    (hnz : ∀ k, X k ≠ 0)
    (hdis : ∀ k l : Fin r, k ≠ l → ∀ (x : Coord (a k)) (y : Coord (a l)),
      (fun j => e k j (x j)) ≠ (fun j => e l j (y j))) :
    ∃ m : Fin r, (∀ k, (Q (a k) (X k)).toReal ≤ (Q (a m) (X m)).toReal) ∧
      (Q (a m) (X m)).toReal ≤ (Q b (∑ l : Fin r, inc (e l) (X l))).toReal ∧
      (Q b (∑ l : Fin r, inc (e l) (X l))).toReal ≤
        (Q (a m) (X m)).toReal + W * Real.log (r : ℝ) := by
  let S : Ten K b := ∑ l : Fin r, inc (e l) (X l)
  have hS : S ≠ 0 := by
    intro h
    have hproj := blocks_proj e X hdis ⟨0, hr⟩
    change (fun i => S (fun j => e ⟨0, hr⟩ j (i j))) = X ⟨0, hr⟩ at hproj
    rw [h] at hproj
    exact hnz ⟨0, hr⟩ hproj.symm
  obtain ⟨m, hm, htop⟩ := hcost b r hr (fun l => inc (e l) (X l))
  have htop' : Q b S ≤ Q (a m) (X m) + ↑(W * Real.log (r : ℝ)) := by
    rw [inc_Q_eq Q hmono (e m) (X m)] at htop
    exact htop
  refine ⟨m, ?_, ?_, ?_⟩
  · intro k
    apply EReal.toReal_le_toReal _ (hfin _ _ (hnz k)).2 (hfin _ _ (hnz m)).1
    simpa only [inc_Q_eq Q hmono] using hm k
  · apply EReal.toReal_le_toReal _ (hfin _ _ (hnz m)).2 (hfin _ _ hS).1
    have h := (hmono (a m) b (e m)).2 S
    rw [show (fun i => S (fun j => e m j (i j))) = X m from blocks_proj e X hdis m] at h
    exact h
  · have hb : Q (a m) (X m) + ↑(W * Real.log (r : ℝ)) ≠ ⊤ := by
      rw [← EReal.coe_toReal (hfin _ _ (hnz m)).1 (hfin _ _ (hnz m)).2, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    have h := EReal.toReal_le_toReal htop' (hfin _ _ hS).2 hb
    rw [EReal.toReal_add (hfin _ _ (hnz m)).1 (hfin _ _ (hnz m)).2
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at h
    exact h

end DirectSumHelpers

open scoped BigOperators Topology
open Filter

namespace DirectSumAnalytic

private theorem squeeze_bound (a b C : ℝ)
    (h : ∀ m : ℕ, 0 < m → (m : ℝ) * a ≤ (m : ℝ) * b + C * Real.log ((m : ℝ) + 1)) :
    a ≤ b := by
  have lim0 : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) := by
    have hl := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hm : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      by
        have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact hnat.congr (fun m => by simp [Function.comp_def])
    convert hl.comp hm using 1
    ext m
    simp
  have lim : Tendsto (fun m : ℕ => b + C * (Real.log ((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add (lim0.const_mul C)
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh := h m hm
  calc
    a ≤ (b * (m : ℝ) + C * Real.log ((m : ℝ) + 1)) / (m : ℝ) := by
      apply (le_div_iff₀ hmR).2
      linarith
    _ = _ := by field_simp

private theorem term_log (x y σ : ℝ) (hs : 0 < σ) (m j : ℕ) (hj : j ≤ m) :
    Real.log (Real.exp (x / σ) ^ j * Real.exp (y / σ) ^ (m-j) * (m.choose j : ℝ))
      = ((j : ℝ)*x + ((m-j : ℕ) : ℝ)*y + σ*Real.log (m.choose j : ℝ)) / σ := by
  have hc : 0 < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
  field_simp

theorem binomial_squeeze (x y z W σ : ℝ)
    (hLower : ∀ m : ℕ, 0 < m → ∀ j : ℕ, j ≤ m →
      (j : ℝ)*x + ((m-j : ℕ) : ℝ)*y + σ*Real.log (m.choose j : ℝ) ≤ (m : ℝ)*z)
    (hUpper : ∀ m : ℕ, 0 < m → ∃ j : ℕ, j ≤ m ∧
      (m : ℝ)*z ≤ (j : ℝ)*x + ((m-j : ℕ) : ℝ)*y + σ*Real.log (m.choose j : ℝ) +
        W*Real.log ((m : ℝ)+1)) :
    (σ = 0 → z = max x y) ∧
      (0 < σ → Real.exp (z/σ) = Real.exp (x/σ) + Real.exp (y/σ)) := by
  constructor
  · intro hσ
    have hx : x ≤ z := by simpa [hσ] using hLower 1 (by decide) 1 (by decide)
    have hy : y ≤ z := by simpa [hσ] using hLower 1 (by decide) 0 (by decide)
    apply le_antisymm _ (max_le hx hy)
    apply squeeze_bound z (max x y) W
    intro m hm
    obtain ⟨j, hj, hu⟩ := hUpper m hm
    have heq : (j : ℝ) + ((m-j : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hj
    have hb : (j : ℝ)*x + ((m-j : ℕ) : ℝ)*y ≤ (m : ℝ)*max x y := by
      calc
        _ ≤ (j : ℝ)*max x y + ((m-j : ℕ) : ℝ)*max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
                     (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
        _ = _ := by rw [← add_mul, heq]
    simp only [hσ, zero_mul, add_zero] at hu
    linarith
  · intro hs
    let A := Real.exp (x/σ) + Real.exp (y/σ)
    have hA : 0 < A := by dsimp [A]; positivity
    let u := σ * Real.log A
    have hu_le : u ≤ z := by
      apply squeeze_bound u z σ
      intro m hm
      let t := fun j : ℕ => Real.exp (x/σ)^j * Real.exp (y/σ)^(m-j) * (m.choose j : ℝ)
      have hsum : A^m = ∑ j ∈ Finset.range (m+1), t j := by
        dsimp [A, t]; exact add_pow _ _ _
      have ht : ∀ j ∈ Finset.range (m+1), t j ≤ Real.exp ((m : ℝ)*z/σ) := by
        intro j hj
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : 0 < t j := by dsimp [t]; have := Nat.choose_pos hj'; positivity
        have hl := hLower m hm j hj'
        have hlog : Real.log (t j) ≤ (m : ℝ)*z/σ := by
          rw [term_log x y σ hs m j hj']
          exact div_le_div_of_nonneg_right hl hs.le
        calc
          t j = Real.exp (Real.log (t j)) := (Real.exp_log hp).symm
          _ ≤ _ := Real.exp_le_exp.mpr hlog
      have hineq : A^m ≤ ((m : ℝ)+1)*Real.exp ((m : ℝ)*z/σ) := by
        rw [hsum]
        calc
          _ ≤ ∑ j ∈ Finset.range (m+1), Real.exp ((m : ℝ)*z/σ) :=
            Finset.sum_le_sum ht
          _ = _ := by simp
      have hlog := Real.log_le_log (pow_pos hA _) hineq
      rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hs.le
      dsimp [u]
      have hcancel : σ * ((m : ℝ)*z/σ) = (m : ℝ)*z := by field_simp
      rw [mul_add, hcancel] at hmul
      nlinarith only [hmul]
    have hz_le : z ≤ u := by
      apply squeeze_bound z u W
      intro m hm
      obtain ⟨j, hj, hu⟩ := hUpper m hm
      let t := fun j : ℕ => Real.exp (x/σ)^j * Real.exp (y/σ)^(m-j) * (m.choose j : ℝ)
      have hsum : A^m = ∑ j ∈ Finset.range (m+1), t j := by
        dsimp [A, t]; exact add_pow _ _ _
      have ht : t j ≤ A^m := by
        rw [hsum]
        apply Finset.single_le_sum
        · intro i hi
          dsimp [t]; positivity
        · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)
      have hp : 0 < t j := by dsimp [t]; have := Nat.choose_pos hj; positivity
      have hl := Real.log_le_log hp ht
      change Real.log (Real.exp (x/σ)^j * Real.exp (y/σ)^(m-j) * (m.choose j : ℝ)) ≤ _ at hl
      rw [term_log x y σ hs m j hj, Real.log_pow] at hl
      have hb := (div_le_iff₀ hs).mp hl
      dsimp [u]
      nlinarith only [hu, hb]
    have hEq : z = u := le_antisymm hz_le hu_le
    rw [hEq]
    dsimp [u]
    rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log hA]

end DirectSumAnalytic


namespace DSBridge
open scoped Classical BigOperators
variable {J K : Type*} [Field K] [DecidableEq J]
abbrev L (B : Finset J) := {j : J // j ∈ B}
def extendCoord (B : Finset J) (d : J → Nat) (hd : ∀ j, j ∉ B → d j = 1)
    (p : (j : L B) → Fin (d j.val)) : (j : J) → Fin (d j) :=
  fun j => if h : j ∈ B then p ⟨j,h⟩ else Fin.cast (hd j h).symm 0

@[simp] theorem extend_active (B : Finset J) (d : J → Nat) (hd : ∀ j, j ∉ B → d j = 1)
    (p : (j : L B) → Fin (d j.val)) (j : L B) : extendCoord B d hd p j = p j := by
  simp [extendCoord,j.property]
theorem extend_restrict (B : Finset J) (d : J → Nat) (hd : ∀ j, j ∉ B → d j = 1)
    (p : (j : J) → Fin (d j)) : extendCoord B d hd (fun j => p j) = p := by
  funext j
  by_cases h : j ∈ B
  · simp [extendCoord,h]
  · simp only [extendCoord, dif_neg h]
    apply Fin.ext
    have hh := (p j).isLt
    have hdim := hd j h
    simp
    omega

def s (B : Finset J) (a b : J → Nat) (j : J) :=
  if j ∈ B then a j + b j else 1
def firstBlock (B : Finset J) (a b : J → Nat) (j : J) (i : Fin (a j)) : Fin (s B a b j) :=
  if h : j ∈ B then Fin.cast (ite_eq_left h).symm (Fin.castAdd (b j) i)
  else Fin.cast (ite_eq_right h).symm (0 : Fin 1)
def secondBlock (B : Finset J) (a b : J → Nat) (j : J) (i : Fin (b j)) : Fin (s B a b j) :=
  if h : j ∈ B then Fin.cast (ite_eq_left h).symm (Fin.natAdd (a j) i)
  else Fin.cast (ite_eq_right h).symm (0 : Fin 1)

def decode (B : Finset J) (a b : J → Nat) (j : L B) (x : Fin (s B a b j.val)) :
    Fin (a j.val) ⊕ Fin (b j.val) :=
  finSumFinEquiv.symm (Fin.cast (by simp [s,j.property]) x)
@[simp] theorem decode_first (B : Finset J) (a b : J → Nat) (j : L B) (x : Fin (a j.val)) :
    decode B a b j (firstBlock B a b j.val x) = Sum.inl x := by
  unfold decode
  rw [show Fin.cast _ (firstBlock B a b j.val x) = Fin.castAdd (b j.val) x by apply Fin.ext; simp [firstBlock,j.property]; rfl]
  exact finSumFinEquiv_symm_apply_castAdd x
@[simp] theorem decode_second (B : Finset J) (a b : J → Nat) (j : L B) (x : Fin (b j.val)) :
    decode B a b j (secondBlock B a b j.val x) = Sum.inr x := by
  unfold decode
  rw [show Fin.cast _ (secondBlock B a b j.val x) = Fin.natAdd (a j.val) x by apply Fin.ext; simp [secondBlock,j.property]; rfl]
  exact finSumFinEquiv_symm_apply_natAdd x

theorem decode_inj (B : Finset J) (a b : J → Nat) (j : L B) :
    Function.Injective (decode B a b j) := by
  intro x y h; apply Fin.ext; exact congrArg (fun z : Fin (a j.val + b j.val) => z.val) (finSumFinEquiv.symm.injective h)

noncomputable def S (B : Finset J) (a b : J → Nat)
    (X : DirectSumPower.Tensor J K a) (Y : DirectSumPower.Tensor J K b) :
    DirectSumPower.Tensor J K (s B a b) :=
  Function.extend (fun i j => firstBlock B a b j (i j)) X (fun _ => 0) +
  Function.extend (fun i j => secondBlock B a b j (i j)) Y (fun _ => 0)

theorem first_inj (B : Finset J) (a b : J → Nat) (ha : ∀ j, j ∉ B → a j = 1) :
    Function.Injective (fun (i : (j:J) → Fin (a j)) j => firstBlock B a b j (i j)) := by
  intro i v h
  funext j
  by_cases hj : j ∈ B
  · have e := congrArg (decode B a b ⟨j,hj⟩) (congrFun h j)
    rw [decode_first,decode_first] at e
    exact Sum.inl.inj e
  · apply Fin.ext
    have hi := (i j).isLt
    have hv := (v j).isLt
    have hd := ha j hj
    omega
theorem second_inj (B : Finset J) (a b : J → Nat) (hb : ∀ j, j ∉ B → b j = 1) :
    Function.Injective (fun (i : (j:J) → Fin (b j)) j => secondBlock B a b j (i j)) := by
  intro i v h
  funext j
  by_cases hj : j ∈ B
  · have e := congrArg (decode B a b ⟨j,hj⟩) (congrFun h j)
    rw [decode_second,decode_second] at e
    exact Sum.inr.inj e
  · apply Fin.ext
    have hi := (i j).isLt
    have hv := (v j).isLt
    have hd := hb j hj
    omega

theorem extension_first (B : Finset J) (a b : J → Nat) (ha : ∀ j, j ∉ B → a j = 1)
    (X : DirectSumPower.Tensor J K a) (c : (j:J) → Fin (s B a b j)) :
    Function.extend (fun i j => firstBlock B a b j (i j)) X (fun _ => 0) c =
    Function.extend (fun (u : (j:L B) → Fin (a j.val)) j => (Sum.inl (u j) : Fin (a j.val) ⊕ Fin (b j.val)))
      (fun u => X (extendCoord B a ha u)) (fun _ => 0) (fun j => decode B a b j (c j.val)) := by
  classical
  let e := fun (i : (j:J) → Fin (a j)) j => firstBlock B a b j (i j)
  let ge := fun (u : (j:L B) → Fin (a j.val)) j => (Sum.inl (u j) : Fin (a j.val) ⊕ Fin (b j.val))
  have gi : Function.Injective ge := by intro i v h; funext j; exact Sum.inl.inj (congrFun h j)
  change Function.extend e X _ c = Function.extend ge _ _ _
  by_cases hr : ∃ i, e i = c
  · obtain ⟨i,rfl⟩ := hr
    rw [(first_inj B a b ha).extend_apply]
    have he : (fun j : L B => decode B a b j (e i j.val)) = ge (fun j => i j.val) := by
      funext j; simp [e,ge]
    rw [he,gi.extend_apply,extend_restrict]
  · have hno : ¬ ∃ u, ge u = fun j => decode B a b j (c j.val) := by
      rintro ⟨u,hu⟩
      apply hr
      refine ⟨extendCoord B a ha u,?_⟩
      funext j
      by_cases hj : j ∈ B
      · apply decode_inj B a b ⟨j,hj⟩
        change decode B a b ⟨j,hj⟩ (firstBlock B a b j (extendCoord B a ha u j)) = _
        rw [decode_first, show extendCoord B a ha u j = u ⟨j,hj⟩ by simp [extendCoord,hj]]
        exact congrFun hu ⟨j,hj⟩
      · apply Fin.ext
        have h1 := (e (extendCoord B a ha u) j).isLt
        have h2 := (c j).isLt
        simp [s,hj] at h1 h2
        omega
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hno]
theorem extension_second (B : Finset J) (a b : J → Nat) (hb : ∀ j, j ∉ B → b j = 1)
    (X : DirectSumPower.Tensor J K b) (c : (j:J) → Fin (s B a b j)) :
    Function.extend (fun i j => secondBlock B a b j (i j)) X (fun _ => 0) c =
    Function.extend (fun (u : (j:L B) → Fin (b j.val)) j => (Sum.inr (u j) : Fin (a j.val) ⊕ Fin (b j.val)))
      (fun u => X (extendCoord B b hb u)) (fun _ => 0) (fun j => decode B a b j (c j.val)) := by
  classical
  let e := fun (i : (j:J) → Fin (b j)) j => secondBlock B a b j (i j)
  let ge := fun (u : (j:L B) → Fin (b j.val)) j => (Sum.inr (u j) : Fin (a j.val) ⊕ Fin (b j.val))
  have gi : Function.Injective ge := by intro i v h; funext j; exact Sum.inr.inj (congrFun h j)
  change Function.extend e X _ c = Function.extend ge _ _ _
  by_cases hr : ∃ i, e i = c
  · obtain ⟨i,rfl⟩ := hr
    rw [(second_inj B a b hb).extend_apply]
    have he : (fun j : L B => decode B a b j (e i j.val)) = ge (fun j => i j.val) := by
      funext j; simp [e,ge]
    rw [he,gi.extend_apply,extend_restrict]
  · have hno : ¬ ∃ u, ge u = fun j => decode B a b j (c j.val) := by
      rintro ⟨u,hu⟩
      apply hr
      refine ⟨extendCoord B b hb u,?_⟩
      funext j
      by_cases hj : j ∈ B
      · apply decode_inj B a b ⟨j,hj⟩
        change decode B a b ⟨j,hj⟩ (secondBlock B a b j (extendCoord B b hb u j)) = _
        rw [decode_second, show extendCoord B b hb u j = u ⟨j,hj⟩ by simp [extendCoord,hj]]
        exact congrFun hu ⟨j,hj⟩
      · apply Fin.ext
        have h1 := (e (extendCoord B b hb u) j).isLt
        have h2 := (c j).isLt
        simp [s,hj] at h1 h2
        omega
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hno]

theorem sum_bridge (B : Finset J) (a b : J → Nat)
    (ha : ∀ j, j ∉ B → a j = 1) (hb : ∀ j, j ∉ B → b j = 1)
    (X : DirectSumPower.Tensor J K a) (Y : DirectSumPower.Tensor J K b)
    (c : (j:J) → Fin (s B a b j)) :
    S B a b X Y c =
    BinomialGroup.sumValue (fun u => X (extendCoord B a ha u)) (fun u => Y (extendCoord B b hb u))
      (fun j => decode B a b j (c j.val)) := by
  unfold S BinomialGroup.sumValue
  simp only [Pi.add_apply]
  rw [extension_first B a b ha X c, extension_second B a b hb Y c]

theorem power_bridge (B : Finset J) (a b : J → Nat)
    (ha : ∀ j, j ∉ B → a j = 1) (hb : ∀ j, j ∉ B → b j = 1)
    (X : DirectSumPower.Tensor J K a) (Y : DirectSumPower.Tensor J K b)
    (m : Nat) (c : (j:J) → Fin ((s B a b j)^m)) :
    DirectSumPower.word (fun j => DirectSumPower.powerEquiv m (s B a b j)) (fun _ => S B a b X Y) c =
    BinomialGroup.rawPower (fun u => X (extendCoord B a ha u)) (fun u => Y (extendCoord B b hb u))
      (fun j i => decode B a b j (DirectSumPower.powerEquiv m (s B a b j.val) (c j.val) i)) := by
  unfold DirectSumPower.word BinomialGroup.rawPower
  apply Finset.prod_congr rfl
  intro i _
  exact sum_bridge B a b ha hb X Y (fun j => DirectSumPower.powerEquiv m (s B a b j) (c j) i)

theorem S_nonzero (B : Finset J) (hB : B.Nonempty) (a b : J → Nat)
    (ha : ∀ j, j ∉ B → a j = 1) (hb : ∀ j, j ∉ B → b j = 1)
    (X : DirectSumPower.Tensor J K a) (Y : DirectSumPower.Tensor J K b) (hX : X ≠ 0) :
    S B a b X Y ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := hB
  letI : Nonempty (L B) := ⟨⟨j,hj⟩⟩
  intro H
  apply hX
  funext x
  have h := congrFun H (fun j => firstBlock B a b j (x j))
  rw [sum_bridge B a b ha hb X Y] at h
  have he : (fun j : L B => decode B a b j (firstBlock B a b j.val (x j.val))) =
      (fun j : L B => (Sum.inl (x j.val) : Fin (a j.val) ⊕ Fin (b j.val))) := by funext j; simp
  rw [he, BinomialGroup.sumValue_inl,extend_restrict] at h
  exact h

end DSBridge


namespace DirectSumFull
open BinomialGroup
open scoped Classical BigOperators
variable {J K : Type*} [DecidableEq J] [Field K]
variable (B : Finset J) (a b : J → Nat) (m : Nat)
abbrev s (j : J) := if j ∈ B then a j + b j else 1
abbrev n (j : J) := (s B a b j)^m
abbrev f (k : Nat) (j : J) := if j ∈ B then (m.choose k)*((a j)^k)*((b j)^(m-k)) else 1
abbrev L := {j : J // j ∈ B}
abbrev E (k : Nat) := (j : L B) → Fin (f B a b m k j.val) ≃
    Word m k × (Fin k → Fin (a j.val)) × (Fin (m-k) → Fin (b j.val))
abbrev Row := (j : L B) → Fin m → Fin (a j.val) ⊕ Fin (b j.val)
abbrev C (d : J → Nat) := (j : J) → Fin (d j)

noncomputable def rowEquiv (j : L B) : Fin (n B a b m j.val) ≃
    (Fin m → Fin (a j.val) ⊕ Fin (b j.val)) :=
  (DirectSumPower.powerEquiv m (s B a b j.val)).trans
    (Equiv.piCongrRight fun _ => (finCongr (if_pos j.property)).trans finSumFinEquiv.symm)

noncomputable def eEmb (k : Nat) (e : E B a b m k) (j : J) :
    Fin (f B a b m k j) ↪ Fin (n B a b m j) := by
  classical
  by_cases h : j ∈ B
  · exact (e ⟨j,h⟩).toEmbedding.trans
      (BinomialGroup.embedding.trans (rowEquiv B a b m ⟨j,h⟩).symm.toEmbedding)
  · have hf : f B a b m k j = 1 := by simp [f,h]
    have hn : n B a b m j = 1 := by simp [n,s,h]
    exact (finCongr (hf.trans hn.symm)).toEmbedding

noncomputable def rows (v : C (n B a b m)) : Row B a b m :=
  fun j => rowEquiv B a b m j (v j.val)

theorem rows_inj : Function.Injective (rows B a b m) := by
  intro u v h
  funext j
  by_cases hj : j ∈ B
  · exact (rowEquiv B a b m ⟨j,hj⟩).injective (congrFun h ⟨j,hj⟩)
  · have hn : n B a b m j = 1 := by simp [n,s,hj]
    exact (finCongr hn).injective (Subsingleton.elim _ _)

noncomputable def fullMap (k : Nat) (e : E B a b m k) (v : C (f B a b m k)) : C (n B a b m) :=
  fun j => eEmb B a b m k e j (v j)

noncomputable def activeData (k : Nat) (e : E B a b m k) (v : C (f B a b m k)) :
    GroupData (L B) (fun j => Fin (a j.val)) (fun j => Fin (b j.val)) m k :=
  fun j => e j (v j.val)

theorem rows_fullMap (k : Nat) (e : E B a b m k) (v : C (f B a b m k)) :
    rows B a b m (fullMap B a b m k e v) = groupMap (activeData B a b m k e v) := by
  funext j
  simp [rows,fullMap,eEmb,j.property,groupMap,activeData,Function.Embedding.trans_apply,embedding]

theorem activeData_surj (k : Nat) (e : E B a b m k) :
    Function.Surjective (activeData B a b m k e) := by
  intro z
  let v : C (f B a b m k) := fun j =>
    if h : j ∈ B then (e ⟨j,h⟩).symm (z ⟨j,h⟩)
    else Fin.cast (if_neg h).symm (0 : Fin 1)
  refine ⟨v,?_⟩
  funext j
  simp [activeData,v,j.property]

theorem fullMap_range [Nonempty (L B)] (k : Nat) (e : E B a b m k) (v : C (n B a b m)) :
    (∃ z, fullMap B a b m k e z = v) ↔
      ∀ j, (tag (rows B a b m v j)).card = k := by
  rw [← groupMap_range]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨activeData B a b m k e z, (rows_fullMap B a b m k e z).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := activeData_surj B a b m k e z
    refine ⟨u,rows_inj B a b m ?_⟩
    rw [rows_fullMap,hu,hz]

theorem fullMap_disjoint (hB : B.Nonempty) (k l : Nat) (e : E B a b m k)
    (g : E B a b m l) (hkl : k ≠ l)
    (u : C (f B a b m k)) (v : C (f B a b m l)) :
    fullMap B a b m k e u ≠ fullMap B a b m l g v := by
  intro h
  obtain ⟨j,hj⟩ := hB
  letI : Nonempty (L B) := ⟨⟨j,hj⟩⟩
  have hk := (fullMap_range B a b m k e _).mp ⟨u,rfl⟩ ⟨j,hj⟩
  have hl := (fullMap_range B a b m l g _).mp ⟨v,rfl⟩ ⟨j,hj⟩
  rw [h,hl] at hk
  exact hkl hk.symm

variable (X : ((j : L B) → Fin (a j.val)) → K) (Y : ((j : L B) → Fin (b j.val)) → K)

noncomputable def block (k : Nat) (e : E B a b m k) (v : C (f B a b m k)) : K :=
  groupBlock X Y (activeData B a b m k e v)

theorem block_restrict [Nonempty (L B)] (k : Nat) (e : E B a b m k) (v : C (f B a b m k)) :
    block B a b m X Y k e v = rawPower X Y (rows B a b m (fullMap B a b m k e v)) := by
  rw [rows_fullMap,restriction_group]
  rfl

theorem full_extend_eq [Nonempty (L B)] (k : Nat) (e : E B a b m k) (v : C (n B a b m)) :
    Function.extend (fullMap B a b m k e) (block B a b m X Y k e) (fun _ => 0) v =
      extBlock (k:=k) X Y (rows B a b m v) := by
  rw [extBlock_eq]
  by_cases h : ∀ j, (tag (rows B a b m v j)).card = k
  · obtain ⟨z,rfl⟩ := (fullMap_range B a b m k e v).mpr h
    have hinj : Function.Injective (fullMap B a b m k e) := by
      intro u v huv
      funext j
      exact (eEmb B a b m k e j).injective (congrFun huv j)
    rw [hinj.extend_apply,if_pos h,block_restrict]
  · rw [if_neg h]
    exact Function.extend_apply' _ _ _ (fun hh => h ((fullMap_range B a b m k e v).mp hh))

theorem full_block_sum [Nonempty (L B)] (e : (k : Fin (m+1)) → E B a b m k.val)
    (v : C (n B a b m)) :
    rawPower X Y (rows B a b m v) =
      ∑ k : Fin (m+1), Function.extend (fullMap B a b m k.val (e k))
        (block B a b m X Y k.val (e k)) (fun _ => 0) v := by
  simp only [full_extend_eq]
  exact block_sum X Y _

end DirectSumFull


namespace GroupValuation
open DirectSumPower
open scoped Classical BigOperators
variable {J K : Type*} [DecidableEq J] [Field K]
abbrev L (B : Finset J) := {j : J // j ∈ B}
def df (B : Finset J) (r : ℕ) (j : J) := if j ∈ B then r else 1
noncomputable def diag (B : Finset J) (r : ℕ) : Tensor J K (df B r) :=
  fun c => if ∀ j j' : L B, (c j.val).val = (c j'.val).val then 1 else 0
def ff (B : Finset J) (a b : J → ℕ) (m k : ℕ) (j : J) :=
  if j ∈ B then (m.choose k)*(a j)^k*(b j)^(m-k) else 1
def extendActive (B : Finset J) (a : J → ℕ) (ha : ∀ j, j ∉ B → a j = 1)
    (x : (j : L B) → Fin (a j.val)) : (j : J) → Fin (a j) :=
  fun j => if h : j ∈ B then x ⟨j,h⟩ else Fin.cast (ha j h).symm (0 : Fin 1)
noncomputable def pEquiv (B : Finset J) (a b : J → ℕ) (ha : ∀ j, j ∉ B → a j = 1)
    (hb : ∀ j, j ∉ B → b j = 1) (m k : ℕ)
    (e : (j : L B) → Fin (ff B a b m k j.val) ≃
      (BinomialGroup.Word m k × (Fin k → Fin (a j.val)) × (Fin (m-k) → Fin (b j.val)))) :
    (j : J) → Fin (ff B a b m k j) ≃ Fin (((a j)^k * (b j)^(m-k)) * df B (m.choose k) j) :=
  fun j => if h : j ∈ B then
    (e ⟨j,h⟩).trans <|
      (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr
        ((Equiv.prodCongr (powerEquiv k (a j)).symm (powerEquiv (m-k) (b j)).symm).trans finProdFinEquiv)
        ((BinomialGroup.wordEquiv m k).trans (finCongr (by simp [df,h])))).trans finProdFinEquiv
  else finCongr (by simp [ff,df,h,ha j h,hb j h])

theorem block_eq (B : Finset J) (a b : J → ℕ) (ha : ∀ j, j ∉ B → a j = 1)
    (hb : ∀ j, j ∉ B → b j = 1) (m k : ℕ) [Nonempty (L B)]
    (e : (j : L B) → Fin (ff B a b m k j.val) ≃
      (BinomialGroup.Word m k × (Fin k → Fin (a j.val)) × (Fin (m-k) → Fin (b j.val))))
    (X : Tensor J K a) (Y : Tensor J K b) :
      (fun c : (j : J) → Fin (ff B a b m k j) =>
        BinomialGroup.groupBlock (fun x => X (extendActive B a ha x)) (fun y => Y (extendActive B b hb y))
          (fun j => e j (c j.val))) =
      fun c => tprod (tprod (word (fun j => powerEquiv k (a j)) (fun _ => X))
                            (word (fun j => powerEquiv (m-k) (b j)) (fun _ => Y)))
                     (diag B (m.choose k)) (fun j => pEquiv B a b ha hb m k e j (c j)) := by
  funext c
  simp only [BinomialGroup.groupBlock,DirectSumPower.tprod,word,diag]
  have hleft (j : L B) : powerEquiv k (a j.val)
    (finProdFinEquiv.symm (finProdFinEquiv.symm
      (pEquiv B a b ha hb m k e j.val (c j.val))).1).1 =
      (e j (c j.val)).2.1 := by simp [pEquiv,j.property]
  have hright (j : L B) : powerEquiv (m-k) (b j.val)
    (finProdFinEquiv.symm (finProdFinEquiv.symm
      (pEquiv B a b ha hb m k e j.val (c j.val))).1).2 =
      (e j (c j.val)).2.2 := by simp [pEquiv,j.property]
  have hd (j : L B) : ((finProdFinEquiv.symm
      (pEquiv B a b ha hb m k e j.val (c j.val))).2).val =
      (BinomialGroup.wordEquiv m k (e j (c j.val)).1).val := by simp [pEquiv,j.property]
  have hl (i : Fin k) :
    (fun j => extendActive B a ha (fun j => (e j (c j.val)).2.1 i) j) =
      fun j => powerEquiv k (a j)
       (finProdFinEquiv.symm (finProdFinEquiv.symm (pEquiv B a b ha hb m k e j (c j))).1).1 i := by
    funext j
    by_cases h : j ∈ B
    · simpa [extendActive,h] using (congrFun (hleft ⟨j,h⟩) i).symm
    · apply Fin.ext
      have h₁ := (powerEquiv k (a j)
       (finProdFinEquiv.symm (finProdFinEquiv.symm (pEquiv B a b ha hb m k e j (c j))).1).1 i).isLt
      simp [extendActive,h]
      have hA := ha j h
      omega
  have hr (i : Fin (m-k)) :
    (fun j => extendActive B b hb (fun j => (e j (c j.val)).2.2 i) j) =
      fun j => powerEquiv (m-k) (b j)
       (finProdFinEquiv.symm (finProdFinEquiv.symm (pEquiv B a b ha hb m k e j (c j))).1).2 i := by
    funext j
    by_cases h : j ∈ B
    · simpa [extendActive,h] using (congrFun (hright ⟨j,h⟩) i).symm
    · apply Fin.ext
      have h₁ := (powerEquiv (m-k) (b j)
       (finProdFinEquiv.symm (finProdFinEquiv.symm (pEquiv B a b ha hb m k e j (c j))).1).2 i).isLt
      simp [extendActive,h]
      have hB := hb j h
      omega
  have hh : (∀ j j' : L B, (e j (c j.val)).1 = (e j' (c j'.val)).1) ↔
     (∀ j j' : L B, ((finProdFinEquiv.symm (pEquiv B a b ha hb m k e j.val (c j.val))).2).val =
      ((finProdFinEquiv.symm (pEquiv B a b ha hb m k e j'.val (c j'.val))).2).val) := by
    simp only [hd]
    constructor
    · intro h j j'; rw [h j j']
    · intro h j j'; exact (BinomialGroup.wordEquiv m k).injective (Fin.ext (h j j'))
  by_cases he : ∀ j j' : L B, (e j (c j.val)).1 = (e j' (c j'.val)).1
  · simp only [if_pos he, if_pos (hh.mp he), mul_one]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg X (hl i)
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg Y (hr i)
  · simp only [if_neg he, if_neg (fun hp => he (hh.mpr hp)), mul_zero]

end GroupValuation
namespace GroupValuation
open DirectSumPower
open scoped BigOperators Classical
variable {J K : Type*} [DecidableEq J] [Field K]

theorem tprod_ne_zero {a b : J → Nat} (X : Tensor J K a) (Y : Tensor J K b)
    (hx : X ≠ 0) (hy : Y ≠ 0) : DirectSumPower.tprod X Y ≠ 0 := by
  have hx' : ∃ c, X c ≠ 0 := by
    by_contra! hh; exact hx (funext hh)
  have hy' : ∃ c, Y c ≠ 0 := by
    by_contra! hh; exact hy (funext hh)
  obtain ⟨x,hx₀⟩ := hx'; obtain ⟨y,hy₀⟩ := hy'
  intro h
  have hh := congrFun h (fun j => finProdFinEquiv (x j,y j))
  simp only [DirectSumPower.tprod, Equiv.symm_apply_apply, Pi.zero_apply] at hh
  exact mul_ne_zero hx₀ hy₀ hh

theorem diag_ne_zero (B : Finset J) (r : Nat) (hr : 0 < r) :
    (diag (K:=K) B r) ≠ 0 := by
  intro h
  let z : (j:J) → Fin (df B r j) := fun j => ⟨0, by by_cases hj : j ∈ B <;> simp [df,hj,hr]⟩
  have hh := congrFun h z
  simp [diag,z] at hh

theorem block_value (B : Finset J) (a b : J → ℕ) (ha : ∀ j, j ∉ B → a j = 1)
    (hb : ∀ j, j ∉ B → b j = 1) (m k : ℕ) (hk : k ≤ m) [Nonempty (L B)]
    (e : (j : L B) → Fin (ff B a b m k j.val) ≃
      (BinomialGroup.Word m k × (Fin k → Fin (a j.val)) × (Fin (m-k) → Fin (b j.val))))
    (X : Tensor J K a) (Y : Tensor J K b) (hx : X ≠ 0) (hy : Y ≠ 0)
    (Q : (d : J → Nat) → Tensor J K d → EReal) (σ : ℝ)
    (hfin : ∀ d (X : Tensor J K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    (hadd : ∀ a b (X : Tensor J K a) (Y : Tensor J K b),
      Q (fun j => a j * b j) (DirectSumPower.tprod X Y) = Q a X + Q b Y)
    (hperm : ∀ a b (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Tensor J K b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y)
    (hdiag : ∀ r : Nat, 0 < r → Q (df B r) (diag B r) = ↑(σ * Real.log (r : ℝ))) :
    let T : Tensor J K (ff B a b m k) := fun c =>
        BinomialGroup.groupBlock (fun x => X (extendActive B a ha x)) (fun y => Y (extendActive B b hb y))
          (fun j => e j (c j.val))
    Q (ff B a b m k) T = ↑((k:ℝ)*(Q a X).toReal + ((m-k:ℕ):ℝ)*(Q b Y).toReal +
      σ * Real.log (m.choose k : ℝ)) ∧ T ≠ 0 := by
  dsimp only
  rw [block_eq B a b ha hb m k e X Y]
  constructor
  · rw [hperm, hadd, hadd, uniform_value Q hfin hadd hperm k a X hx,
      uniform_value Q hfin hadd hperm (m-k) b Y hy, hdiag _ (Nat.choose_pos hk),
      ← EReal.coe_add, ← EReal.coe_add]
  · have hA := word_nonzero (fun j => powerEquiv k (a j)) (fun _ => X) (fun _ => hx)
    have hB := word_nonzero (fun j => powerEquiv (m-k) (b j)) (fun _ => Y) (fun _ => hy)
    have hD : diag (K:=K) B (m.choose k) ≠ 0 := diag_ne_zero B _ (Nat.choose_pos hk)
    have hT := tprod_ne_zero _ _ (tprod_ne_zero _ _ hA hB) hD
    intro hh
    apply hT
    funext i
    have h' := congrFun hh (fun j => (pEquiv B a b ha hb m k e j).symm (i j))
    simpa using h'
end GroupValuation


namespace DirectSumAssembly

open DirectSumHelpers

theorem assemble {J K : Type*} [Field K] [DecidableEq J]
    (B : Finset J)
    (Q : (d : J → Nat) → Ten K d → EReal)
    (hfin : ∀ d (X : Ten K d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥)
    (hadd : ∀ a b (X : Ten K a) (Y : Ten K b),
      Q (fun j => a j * b j) (DirectSumPower.tprod X Y) = Q a X + Q b Y)
    (hperm : ∀ a b (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Ten K b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y)
    (hmono : ∀ (a b : J → ℕ) (e : (j : J) → Fin (a j) ↪ Fin (b j)),
        (∀ X : Ten K a, Q b (inc e X) ≤ Q a X) ∧
        (∀ Y : Ten K b, Q a (fun i => Y (fun j => e j (i j))) ≤ Q b Y))
    (W σ : ℝ)
    (hcost : ∀ (d : J → ℕ) (r : ℕ), 0 < r → ∀ X : Fin r → Ten K d,
      ∃ m : Fin r, (∀ i : Fin r, Q d (X i) ≤ Q d (X m)) ∧
        Q d (∑ i, X i) ≤ Q d (X m) + ↑(W * Real.log (r : ℝ)))
    (a b : J → ℕ) (X : Ten K a) (Y : Ten K b)
    (S : Ten K (fun j => if j ∈ B then a j + b j else 1))
    (hX : X ≠ 0) (hY : Y ≠ 0) (hS : S ≠ 0)
    (hblocks :
      let s := fun j : J => if j ∈ B then a j + b j else 1
      ∀ m : Nat, 0 < m →
      let n := fun j : J => (s j)^m
      let f := fun (k : Fin (m+1)) (j : J) => if j ∈ B then
        (m.choose k.val) * (a j)^k.val * (b j)^(m-k.val) else 1
      ∃ (e : (k : Fin (m+1)) → (j : J) → Fin (f k j) ↪ Fin (n j))
        (T : (k : Fin (m+1)) → Ten K (f k)),
        (∀ k, T k ≠ 0) ∧
        (∀ k l : Fin (m+1), k ≠ l → ∀ (x : Coord (f k)) (y : Coord (f l)),
          (fun j => e k j (x j)) ≠ (fun j => e l j (y j))) ∧
        (∀ k, Q (f k) (T k) =
          ↑((k.val : ℝ)*(Q a X).toReal +
            ((m-k.val : Nat) : ℝ)*(Q b Y).toReal +
            σ * Real.log (m.choose k.val : ℝ))) ∧
        (∑ k : Fin (m+1), inc (e k) (T k)) =
          DirectSumPower.word (fun j => DirectSumPower.powerEquiv m (s j)) (fun _ => S)) :
    let s := fun j : J => if j ∈ B then a j + b j else 1
    (σ = 0 → Q s S = max (Q a X) (Q b Y)) ∧
    (0 < σ → Real.exp ((Q s S).toReal / σ) =
      Real.exp ((Q a X).toReal / σ) + Real.exp ((Q b Y).toReal / σ)) := by
  let s := fun j : J => if j ∈ B then a j + b j else 1
  let x := (Q a X).toReal
  let y := (Q b Y).toReal
  let z := (Q s S).toReal
  have hgap : ∀ m : Nat, 0 < m → ∃ k : Fin (m+1),
      (∀ j : Fin (m+1), (j.val : ℝ)*x + ((m-j.val : Nat) : ℝ)*y +
          σ * Real.log (m.choose j.val : ℝ) ≤
        (k.val : ℝ)*x + ((m-k.val : Nat) : ℝ)*y +
          σ * Real.log (m.choose k.val : ℝ)) ∧
      ((k.val : ℝ)*x + ((m-k.val : Nat) : ℝ)*y +
          σ * Real.log (m.choose k.val : ℝ) ≤ (m : ℝ)*z) ∧
      ((m : ℝ)*z ≤ (k.val : ℝ)*x + ((m-k.val : Nat) : ℝ)*y +
          σ * Real.log (m.choose k.val : ℝ) + W * Real.log ((m : ℝ)+1)) := by
    intro m hm
    obtain ⟨e,T,hnz,hdis,hval,hsum⟩ := hblocks m hm
    obtain ⟨k,hmax,hlo,hhi⟩ := blocks_gap Q hfin hmono W hcost (Nat.succ_pos m) e T hnz hdis
    have hp := DirectSumPower.uniform_value Q hfin hadd hperm m s S hS
    rw [hsum, hp, EReal.toReal_coe, hval, EReal.toReal_coe] at hlo hhi
    simp only [Nat.cast_succ] at hhi
    refine ⟨k, ?_, hlo, hhi⟩
    intro j
    have h := hmax j
    rw [hval, hval, EReal.toReal_coe, EReal.toReal_coe] at h
    exact h
  have hL : ∀ m : Nat, 0 < m → ∀ j : Nat, j ≤ m →
      (j : ℝ)*x + ((m-j : Nat) : ℝ)*y + σ*Real.log (m.choose j : ℝ) ≤ (m : ℝ)*z := by
    intro m hm j hj
    obtain ⟨k,hmax,hlo,_⟩ := hgap m hm
    exact (hmax ⟨j, by omega⟩).trans hlo
  have hU : ∀ m : Nat, 0 < m → ∃ j : Nat, j ≤ m ∧
      (m : ℝ)*z ≤ (j : ℝ)*x + ((m-j : Nat) : ℝ)*y + σ*Real.log (m.choose j : ℝ) +
        W*Real.log ((m : ℝ)+1) := by
    intro m hm
    obtain ⟨k,_,_,hhi⟩ := hgap m hm
    exact ⟨k.val, by omega, hhi⟩
  obtain ⟨hz,hpos⟩ := DirectSumAnalytic.binomial_squeeze x y z W σ hL hU
  refine ⟨?_,hpos⟩
  intro hs
  have heq := hz hs
  change (Q s S).toReal = max (Q a X).toReal (Q b Y).toReal at heq
  change Q s S = max (Q a X) (Q b Y)
  rw [← EReal.coe_toReal (hfin _ _ hS).1 (hfin _ _ hS).2,
    ← EReal.coe_toReal (hfin _ _ hX).1 (hfin _ _ hX).2,
    ← EReal.coe_toReal (hfin _ _ hY).1 (hfin _ _ hY).2]
  rw [heq]
  apply Monotone.map_max
  intro u v huv
  exact EReal.coe_le_coe_iff.mpr huv

end DirectSumAssembly

theorem DirectSumsOnASubset : (
∀ (K : Type*) [Field K] (J : Type*) [Fintype J] [DecidableEq J],
  2 ≤ Fintype.card J →
  ∀ (B : Finset J), B.Nonempty →
  let Coordinates := fun (d : J → Nat) => (j : J) → Fin (d j)
  let Tensor := fun (d : J → Nat) => Coordinates d → K
  let coordinateInclusion := fun {a b : J → Nat}
      (e : (j : J) → Fin (a j) → Fin (b j)) (X : Tensor a) =>
    Function.extend (fun i : Coordinates a => fun j => e j (i j))
      X (fun _ : Coordinates b => (0 : K))
  let productFormat := fun (a b : J → Nat) j => a j * b j
  let tensorProduct := fun {a b : J → Nat} (X : Tensor a) (Y : Tensor b)
      (i : Coordinates (productFormat a b)) =>
    X (fun j => (finProdFinEquiv.symm (i j)).1) *
      Y (fun j => (finProdFinEquiv.symm (i j)).2)
  let diagonalFormat := fun (r : Nat) j => if j ∈ B then r else 1
  let diagonal := fun (r : Nat) (i : Coordinates (diagonalFormat r)) =>
    @ite K (∀ j k : {j : J // j ∈ B}, (i j.val).val = (i k.val).val)
      (Classical.propDecidable _) 1 0
  ∀ (Q : (d : J → Nat) → Tensor d → EReal) (W σ : Real),
    0 ≤ σ →
    (∀ (d : J → Nat) (X : Tensor d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥) →
    (∀ (a b : J → Nat) (X : Tensor a) (Y : Tensor b),
      Q (productFormat a b) (tensorProduct X Y) = Q a X + Q b Y) →
    (∀ (a b : J → Nat) (e : (j : J) → Fin (a j) ↪ Fin (b j)),
      (∀ X : Tensor a, Q b (coordinateInclusion (fun j => e j) X) ≤ Q a X) ∧
      (∀ Y : Tensor b, Q a (fun i => Y (fun j => e j (i j))) ≤ Q b Y)) →
    (∀ (a b : J → Nat) (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Tensor b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y) →
    (∀ (d : J → Nat) (r : Nat), 0 < r → ∀ X : Fin r → Tensor d,
      ∃ m : Fin r, (∀ i : Fin r, Q d (X i) ≤ Q d (X m)) ∧
        Q d (Finset.sum Finset.univ X) ≤ Q d (X m) + ↑(W * Real.log (r : Real))) →
    (∀ r : Nat, 0 < r → Q (diagonalFormat r) (diagonal r) = ↑(σ * Real.log (r : Real))) →
    ∀ (a b : J → Nat) (X : Tensor a) (Y : Tensor b),
      (∀ j : J, j ∉ B → a j = 1) → (∀ j : J, j ∉ B → b j = 1) →
      X ≠ 0 → Y ≠ 0 →
      let sumFormat := fun j : J => if j ∈ B then a j + b j else 1
      let firstBlock (j : J) (i : Fin (a j)) : Fin (sumFormat j) :=
        if h : j ∈ B then
          Fin.cast (ite_eq_left h).symm (Fin.castAdd (b j) i)
        else Fin.cast (ite_eq_right h).symm (0 : Fin 1)
      let secondBlock (j : J) (i : Fin (b j)) : Fin (sumFormat j) :=
        if h : j ∈ B then
          Fin.cast (ite_eq_left h).symm (Fin.natAdd (a j) i)
        else Fin.cast (ite_eq_right h).symm (0 : Fin 1)
      let S : Tensor sumFormat :=
        coordinateInclusion (b := sumFormat) firstBlock X +
          coordinateInclusion (b := sumFormat) secondBlock Y
      (σ = 0 → Q sumFormat S = max (Q a X) (Q b Y)) ∧
      (0 < σ →
        Real.exp ((Q sumFormat S).toReal / σ) =
          Real.exp ((Q a X).toReal / σ) + Real.exp ((Q b Y).toReal / σ))
) :=
(by
  classical
  intro K _ J _ _ hJ B hB Coordinates Tensor coordinateInclusion productFormat tensorProduct diagonalFormat diagonal Q W σ hσ hfin hadd hmono hperm hcost hdiag a b X Y ha hb hX hY sumFormat firstBlock secondBlock S
  letI : Nonempty (DirectSumFull.L B) := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  have hS : (DSBridge.S B a b X Y) ≠ 0 := DSBridge.S_nonzero B hB a b ha hb X Y hX
  change (σ = 0 → Q (DSBridge.s B a b) (DSBridge.S B a b X Y) = max (Q a X) (Q b Y)) ∧
    (0 < σ → Real.exp ((Q (DSBridge.s B a b) (DSBridge.S B a b X Y)).toReal / σ) =
      Real.exp ((Q a X).toReal / σ) + Real.exp ((Q b Y).toReal / σ))
  apply DirectSumAssembly.assemble B Q hfin hadd hperm hmono W σ hcost a b X Y (DSBridge.S B a b X Y) hX hY hS
  have hdiag' : ∀ r : Nat, 0 < r → Q (GroupValuation.df B r) (GroupValuation.diag B r) = ↑(σ * Real.log (r : ℝ)) := by
    intro r hr
    have he : GroupValuation.diag (K:=K) B r = diagonal r := by
      funext c
      unfold GroupValuation.diag
      dsimp [diagonal]
      split <;> rename_i hh <;> simp [hh]
    rw [he]
    exact hdiag r hr
  intro s0 m hm
  let e : (k : Fin (m+1)) → DirectSumFull.E B a b m k.val := fun k j =>
    (finCongr (by simp [DirectSumFull.f, j.property, Fintype.card_prod, Fintype.card_fun,
      BinomialGroup.card_word, Nat.mul_assoc])).trans (Fintype.equivFin _).symm
  let XA := fun u => X (DSBridge.extendCoord B a ha u)
  let YA := fun u => Y (DSBridge.extendCoord B b hb u)
  refine ⟨fun k => DirectSumFull.eEmb B a b m k.val (e k),
    fun k => DirectSumFull.block B a b m XA YA k.val (e k), ?_, ?_, ?_, ?_⟩
  · intro k
    exact (GroupValuation.block_value B a b ha hb m k.val (Nat.lt_succ_iff.mp k.isLt) (e k)
      X Y hX hY Q σ hfin hadd hperm hdiag').2
  · intro k l hkl x y
    exact DirectSumFull.fullMap_disjoint B a b m hB k.val l.val (e k) (e l)
      (fun h => hkl (Fin.ext h)) x y
  · intro k
    exact (GroupValuation.block_value B a b ha hb m k.val (Nat.lt_succ_iff.mp k.isLt) (e k)
      X Y hX hY Q σ hfin hadd hperm hdiag').1
  · funext c
    simp only [Finset.sum_apply]
    change (∑ k : Fin (m+1), DirectSumHelpers.inc (DirectSumFull.eEmb B a b m k.val (e k))
      (DirectSumFull.block B a b m XA YA k.val (e k)) c) =
      DirectSumPower.word (fun j => DirectSumPower.powerEquiv m (DSBridge.s B a b j))
        (fun _ => DSBridge.S B a b X Y) c
    rw [DSBridge.power_bridge B a b ha hb X Y m c]
    have hh := DirectSumFull.full_block_sum B a b m XA YA e c
    exact hh.symm)
