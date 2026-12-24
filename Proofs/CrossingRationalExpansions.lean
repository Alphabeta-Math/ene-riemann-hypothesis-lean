import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import Proofs.ShiftedCrossingIdentity

set_option maxHeartbeats 2000000

/- Source: §12.2, p. 53 equation (12.4), paper.tex lines 3896–3974.
Preserves the exact reviewed two scalar Laurent expansions, by an actual finite
rational sum indexed by all legal cross-matchings and bounded residual assignments.
The verified local ShiftedCrossingIdentity provides the CAR matching expansion and
canonical scalar/sign and determinant identities; the scalar Laurent series are
derived from pinned Mathlib. No original-source error was evidenced here.
Strategic inspiration only: author's cited OpenAI Geom Theorem 4.1 pp16–19,
OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2, actual PDF blob
454c78cb02f90e80dd10cfa59c3e46ea16a5b818, PDF SHA256
7800f8d812fefb03a080baf10662fa905cb932aaa3da94c8897eb8477fc385e5,
inspected finite component decomposition. No OpenAI Lean code imported or
adapted; upstream Lean license Apache-2.0 blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
Proof uses only pinned Mathlib and verified local proof. -/

open scoped BigOperators
namespace CrossingEntry
open ShiftedWick CrossingMatching

def twiceGrade (A : State) : Int := ∑ j ∈ A, (2 * (j : Int) + 1)
theorem twiceGrade_eq (A : State) : twiceGrade A = (W A : Int) := by
  simp [twiceGrade,W, Nat.cast_sum]

theorem finite_grade (q : Int) : Set.Finite {γ : State | (W γ : Int) = q} := by
  apply (States q.toNat).finite_toSet.subset
  intro γ h
  apply (mem_States γ _).2
  change (W γ : Int) = q at h
  omega

theorem finite_inf (I α : State) (n : Int) :
    Set.Finite {γ : State | 2*n = twiceGrade γ + twiceGrade I - twiceGrade α} := by
  apply (finite_grade (2*n - W I + W α)).subset
  intro γ h
  change 2*n = twiceGrade γ + twiceGrade I - twiceGrade α at h
  change (W γ : Int) = _
  simp only [twiceGrade_eq] at h
  omega

theorem finite_zero (I β : State) (n : Int) :
    Set.Finite {γ : State | 2*n = twiceGrade γ - twiceGrade β - twiceGrade I} := by
  apply (finite_grade (2*n + W β + W I)).subset
  intro γ h
  change 2*n = twiceGrade γ - twiceGrade β - twiceGrade I at h
  change (W γ : Int) = _
  simp only [twiceGrade_eq] at h
  omega

theorem finsum_inf (I J α β : State) (n : Int) (B : Nat)
    (hB : (2*n - W I + W α).toNat ≤ B) :
    (∑ᶠ γ : State, if 2*n = twiceGrade γ + twiceGrade I - twiceGrade α
      then V I α γ * V J γ β else 0) = coefficientPlus I J α β 0 (n-1) B := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := States B)]
  · unfold coefficientPlus
    apply Finset.sum_congr rfl
    intro γ hγ
    simp only [twiceGrade_eq]
    have hh : (2*n = (W γ : Int) + W I - W α) ↔ ((W γ : Int) = W α - (W I : Int) + 2*((0 : Nat) + (n-1)+1)) := by omega
    simp only [hh]
  · intro γ hγ
    simp only [Function.mem_support] at hγ
    by_cases h : 2*n = twiceGrade γ + twiceGrade I - twiceGrade α
    · simp only [twiceGrade_eq] at h
      apply (mem_States γ _).2
      omega
    · simp [h] at hγ

theorem finsum_zero (I J α β : State) (n : Int) (B : Nat)
    (hB : (2*n + W β + W I).toNat ≤ B) :
    (∑ᶠ γ : State, if 2*n = twiceGrade γ - twiceGrade β - twiceGrade I
      then V J α γ * V I γ β else 0) = coefficientMinus I J α β 0 (-n-1) B := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := States B)]
  · unfold coefficientMinus
    apply Finset.sum_congr rfl
    intro γ hγ
    simp only [twiceGrade_eq]
    have hh : (2*n = (W γ : Int) - W β - W I) ↔ ((W γ : Int) = W β + (W I : Int) - 2*((0 : Nat) + (-n-1)+1)) := by omega
    simp only [hh]
  · intro γ hγ
    simp only [Function.mem_support] at hγ
    by_cases h : 2*n = twiceGrade γ - twiceGrade β - twiceGrade I
    · simp only [twiceGrade_eq] at h
      apply (mem_States γ _).2
      omega
    · simp [h] at hγ
end CrossingEntry

namespace CrossingEntry
open ShiftedWick CrossingMatching

def act (create : Bool) (mode : Nat) (state : Int × State) : Int × State :=
    let sign := (-1 : Int) ^ (state.2.filter (fun j => j < mode)).card
    if create then
      if mode ∈ state.2 then (0, state.2) else (sign * state.1, insert mode state.2)
    else
      if mode ∈ state.2 then (sign * state.1, state.2.erase mode) else (0, state.2)

theorem fold_eq {U : State} {K : Type*} (f : K → Choice U) (ks : List K) (β : State) :
    ks.foldr (fun k state => act (f k).1 (f k).2.val state) (1,β) =
      run (ks.map (fun k => op (f k))) β := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons,List.map_cons,run,ih]
    generalize run (ks.map fun k => op (f k)) β = p
    cases h : (f k).1 <;> by_cases hm : (f k).2.val ∈ p.2 <;>
      simp [act,op,step,h,hm,signAt,countBelow]

theorem op_bool {U : State} (f : Choice U) : isCreate (op f) = f.1 := by
  cases h : f.1 <;> simp [op,h,isCreate]

theorem count_create {U : State} {n : Nat} (f : Fin n → Choice U) :
    ((List.ofFn fun k => op (f k)).filter isCreate).length =
      ∑ k : Fin n, if (f k).1 = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.filter_cons,Fin.sum_univ_succ,op_bool]
    split <;> simp [ih] <;> omega

theorem inversion_sum {U : State} {n : Nat} (f : Fin n → Choice U) :
    inversionCount (List.ofFn fun k => op (f k)) =
      ∑ p : Fin n, ∑ q : Fin n,
        if p < q ∧ (f p).1 = false ∧ (f q).1 = true then 1 else 0 := by
  induction n with
  | zero => simp [inversionCount]
  | succ n ih =>
    rw [List.ofFn_succ,inversionCount,ih,op_bool,count_create,Fin.sum_univ_succ]
    have htail : (∑ p : Fin n, ∑ q : Fin (n+1),
      if p.succ < q ∧ (f p.succ).1 = false ∧ (f q).1 = true then (1:Nat) else 0) =
      ∑ p : Fin n, ∑ q : Fin n,
      if p < q ∧ (f p.succ).1 = false ∧ (f q.succ).1 = true then (1:Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Fin.sum_univ_succ]
      simp
    rw [htail]
    rw [Fin.sum_univ_succ]
    cases h : (f 0).1 <;> simp [h,Nat.add_comm]

theorem inversion_card {U : State} {n : Nat} (f : Fin n → Choice U) :
    inversionCount (List.ofFn fun k => op (f k)) =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (f p.1).1 = false ∧ (f p.2).1 = true)).card := by
  rw [inversion_sum,Finset.card_filter,Fintype.sum_prod_type]

def entryOn {n : Nat} (idx : Fin n → Nat) (output input : State) : Int :=
  ∑ term : Fin n → Choice (output ∪ input),
    let slots := List.ofFn (fun k : Fin n => k)
    let normalOrder := slots.filter (fun k => (term k).1) ++ slots.filter (fun k => !(term k).1)
    let inversions := (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (term p.1).1 = false ∧ (term p.2).1 = true)).card
    let result := normalOrder.foldr (fun k state => act (term k).1 (term k).2.val state) (1,input)
    let binomialWeight := ∏ k, if (term k).1 then (Nat.choose (term k).2.val (idx k) : Int)
      else (-1 : Int) ^ idx k * (Nat.choose ((term k).2.val + idx k) (idx k) : Int)
    if result.2 = output then (-1 : Int) ^ inversions * binomialWeight * result.1 else 0

theorem term_entry (is : List Nat) (output input : State)
    (term : Fin is.length → Choice (output ∪ input)) :
    let slots := List.ofFn (fun k : Fin is.length => k)
    let normalOrder := slots.filter (fun k => (term k).1) ++ slots.filter (fun k => !(term k).1)
    let inversions := (Finset.univ.filter (fun p : Fin is.length × Fin is.length =>
      p.1 < p.2 ∧ (term p.1).1 = false ∧ (term p.2).1 = true)).card
    let result := normalOrder.foldr (fun k state => act (term k).1 (term k).2.val state) (1,input)
    let binomialWeight := ∏ k, if (term k).1 then (Nat.choose (term k).2.val (is.get k) : Int)
      else (-1 : Int) ^ is.get k * (Nat.choose ((term k).2.val + is.get k) (is.get k) : Int)
    (if result.2 = output then (-1 : Int) ^ inversions * binomialWeight * result.1 else 0) =
      termCoeff output input (listAssignment (output ∪ input) is term) := by
  dsimp only
  rw [fold_eq,←inversion_card]
  unfold termCoeff
  dsimp only
  rw [listAssignment_product]
  simp only [listAssignment,List.map_ofFn,Function.comp_def]
  have hnorm : (((List.ofFn fun k : Fin is.length => k).filter fun k => (term k).1) ++
      ((List.ofFn fun k : Fin is.length => k).filter fun k => !(term k).1)).map
      (fun k => op (term k)) = normal (List.ofFn fun k => op (term k)) := by
    rw [List.map_append]
    unfold normal
    simp only [List.ofFn_eq_map,List.map_id_fun',id_eq,List.filter_map,Function.comp_def,op_bool]
  rw [hnorm]
  have hw : (∏ k, (if (term k).1 then (Nat.choose (term k).2.val (is.get k) : Int)
      else (-1 : Int) ^ is.get k * (Nat.choose ((term k).2.val + is.get k) (is.get k) : Int))) =
      ∏ k, gbinom (op (term k)) (is.get k) := by
    apply Finset.prod_congr rfl
    intro k _
    cases h : (term k).1 <;> simp [h,op,gbinom]
  rw [hw]
  split_ifs <;> simp_all

theorem entryOn_eq (is : List Nat) (output input : State) :
    entryOn is.get output input =
      ((choices (output ∪ input) (output ∪ input) is).map (termCoeff output input)).sum := by
  unfold entryOn
  rw [choices_sum_reindex]
  apply Finset.sum_congr rfl
  intro term _
  exact term_entry is output input term

theorem entry_eq (A output input : State) :
    entryOn (A.orderEmbOfFin rfl) output input = V A output input := by
  have h : ∀ (n : Nat) (e : (A.sort (·≤·)).length = n),
      entryOn (fun k : Fin n => (A.sort (·≤·)).get (Fin.cast e.symm k)) output input =
        boundedV (output ∪ input) A output input := by
    intro n e
    subst n
    exact entryOn_eq (A.sort (·≤·)) output input
  rw [←boundedV_eq (output ∪ input) A output input Finset.subset_union_left Finset.subset_union_right]
  exact h A.card (Finset.length_sort _)

end CrossingEntry

open scoped BigOperators
namespace CrossingRationalFinite
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin CrossingForward CrossingGlobalResidue CrossingLast

def closedCoeff {A : Type*} [Fintype A] {q : Nat}
    {U : State} (i : Position A (Fin q) → Nat) (left : A → Bool)
    (f : A → Choice U) (pol : Bool) (k : Int) : Int :=
  residualWeight i f *
    if q=0 then (if k = residualPower i left f then 1 else 0)
    else pairWeights (tuplePairs (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))) *
      (if pol then poleZero else poleInf)
        (pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true))))-1)
        (k-residualPower i left f)

theorem closed_matching {A : Type*} [Fintype A] {q : Nat}
    {U : State} (i : Position A (Fin q) → Nat) (left : A → Bool)
    (f : A → Choice U) (pol : Bool) (k : Int)
    (hInf : ∀ r : Nat, r≤Int.toNat (-(k-residualPower i left f)) → r∈U)
    (hZero : ∀ p : Fin q, ∀ r : Nat,
      r≤Int.toNat (k-residualPower i left f+i (.inr (p,false))) → r∈U) :
    (if pol then scaleCoeff ((-1:Int)^q) (matchingCoeff true i left f) k
      else matchingCoeff false i left f k) = closedCoeff i left f pol k := by
  cases q with
  | zero =>
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold matchingCoeff
      rw [forward_fixed_matching,tupleCoeff_nil]
      unfold closedCoeff
      simp only [↓reduceIte]
      split <;> split <;> simp_all <;> omega
    · simp only [Bool.true_eq, ↓reduceIte,scaleCoeff]
      unfold matchingCoeff
      rw [reverse_fixed_matching,tupleCoeff_nil]
      unfold closedCoeff
      simp only [↓reduceIte]
      split <;> split <;> simp_all <;> omega
  | succ q =>
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold matchingCoeff
      rw [forward_fixed_matching,forward_closed _ _ _ _ hInf]
      simp [closedCoeff,scaleCoeff]
    · simp only [Bool.true_eq, ↓reduceIte,scaleCoeff]
      unfold matchingCoeff
      rw [reverse_fixed_matching,reverse_closed _ _ _ _ hZero]
      simp [closedCoeff,scaleCoeff]

def liftChoice {U V : State} (h : U ⊆ V) (c : Choice U) : Choice V :=
  (c.1,⟨c.2.val,h c.2.prop⟩)

theorem liftChoice_injective {U V : State} (h : U ⊆ V) :
    Function.Injective (liftChoice h) := by
  intro x y hh
  apply Prod.ext
  · exact congrArg (fun z : Choice V => z.1) hh
  · apply Subtype.ext
    exact congrArg (fun z : Choice V => z.2.val) hh

theorem lift_op {U V : State} (h : U ⊆ V) (c : Choice U) :
    op (liftChoice h c) = op c := rfl

theorem baseScalar_lift {U V : State} {n m : Nat} (h : U ⊆ V)
    (M : GlobalMatching n m) (hv : GlobalValid M) (r : {r : Nat // r∈U})
    (s : {r : Nat // r∈V}) (f : Residual M → Choice U) (α β : State) :
    baseScalar M hv s (liftChoice h ∘ f) α β = baseScalar M hv r f α β := by
  unfold baseScalar
  apply canonicalScalar_independent
  intro x hx
  let a : Residual M := ⟨x,(not_matched_iff M x).mp hx⟩
  change assignmentOf (expandOn M hv false (liftChoice h ∘ f) (fun _ => s)) a.val =
    assignmentOf (expandOn M hv false f (fun _ => r)) a.val
  unfold assignmentOf
  rw [expandOn_residual,expandOn_residual]
  rfl

theorem closedCoeff_lift {A : Type*} [Fintype A] {q : Nat} {U V : State} (h : U ⊆ V)
    (i : Position A (Fin q) → Nat) (left : A → Bool) (f : A → Choice U) (pol : Bool) (k : Int) :
    closedCoeff i left (liftChoice h ∘ f) pol k = closedCoeff i left f pol k := by
  unfold closedCoeff
  rw [show residualWeight i (liftChoice h ∘ f) = residualWeight i f by rfl,
    show residualPower i left (liftChoice h ∘ f) = residualPower i left f by rfl]

end CrossingRationalFinite

namespace CrossingRationalFinite
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin CrossingForward CrossingGlobalResidue CrossingLast
theorem closed_sum_shrink {E N n m : Nat} (hEN : E≤N)
    (u : Fin n → Nat) (v : Fin m → Nat)
    (M : GlobalMatching n m) (hv : GlobalValid M) (α β : State)
    (hα : W α≤E) (hβ : W β≤E) (pol : Bool) (k : Int) :
    let U := Finset.range (N+1)
    let V := Finset.range (E+1)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Residual M → Choice U,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β *
      closedCoeff (fieldDeriv M hv u v) residualLeft f pol k) =
    ∑ f : Residual M → Choice V,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ f α β *
      closedCoeff (fieldDeriv M hv u v) residualLeft f pol k := by
  classical
  let U := Finset.range (N+1)
  let V := Finset.range (E+1)
  letI : Fintype (Residual M) := Fintype.ofFinite _
  let zU : {r : Nat // r∈U} := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let zV : {r : Nat // r∈V} := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩
  have hs : V ⊆ U := by
    intro r hr
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
  let F : (Residual M → Choice U) → Int := fun f =>
      baseScalar M hv zU f α β * closedCoeff (fieldDeriv M hv u v) residualLeft f pol k
  let L : (Residual M → Choice V) → (Residual M → Choice U) := fun f => liftChoice hs ∘ f
  have hL : Function.Injective L := by
    intro f g h
    funext a
    exact liftChoice_injective hs (congrFun h a)
  change (∑ f, F f) = _
  have hz : ∀ f, f ∉ (Finset.univ.image L) → F f = 0 := by
    intro f hf
    have hc : baseScalar M hv zU f α β = 0 := by
      by_contra hn
      have hm := canonical_mode_grade M hv f (fun _ => zU) α β E hα hβ hn
      let g : Residual M → Choice V := fun a =>
        ((f a).1,⟨(f a).2.val,Finset.mem_range.mpr (by have := hm a; omega)⟩)
      apply hf
      apply Finset.mem_image.mpr
      refine ⟨g,Finset.mem_univ _,?_⟩
      funext a
      apply Prod.ext
      · rfl
      · exact Subtype.ext rfl
    simp [F,hc]
  calc
    _ = ∑ f ∈ Finset.univ.image L, F f :=
      (Finset.sum_subset (Finset.subset_univ _) (fun f _ hf => hz f hf)).symm
    _ = ∑ f, F (L f) := Finset.sum_image (fun _ _ _ _ h => hL h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      unfold F L
      rw [baseScalar_lift hs M hv zV zU,closedCoeff_lift hs]


theorem term_closed_small {E N H n m : Nat} (hEN : E≤N)
    (u : Fin n → Nat) (v : Fin m → Nat)
    (M : GlobalMatching n m) (hv : GlobalValid M) (α β : State)
    (hα : W α≤E) (hβ : W β≤E) (pol : Bool) (k : Int)
    (hi : ∀ x, fieldDeriv M hv u v x ≤ H)
    (hN : k.natAbs+(n+m)*(E+H+1)+H ≤ N) :
    let V := Finset.range (E+1)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    term N u v M α β pol k =
    ∑ f : Residual M → Choice V,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ f α β *
      closedCoeff (fieldDeriv M hv u v) residualLeft f pol k := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  dsimp only
  unfold term
  rw [dif_pos hv]
  rw [← closed_sum_shrink hEN u v M hv α β hα hβ pol k]
  apply Finset.sum_congr rfl
  intro f _
  let c := baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β
  by_cases hc : c=0
  · change c * _ = c * _
    simp [hc]
  · change c * _ = c * _
    apply congrArg (c * ·)
    have hm := canonical_mode_grade M hv f
      (fun _ => ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩) α β E hα hβ hc
    have hcut := actual_window M E H 0 N k (by omega)
    obtain ⟨hf,hz⟩ := uniform_cutoff (fieldDeriv M hv u v) residualLeft f 0 E H k hi hm hcut
    have he := closed_matching (fieldDeriv M hv u v) residualLeft f pol k
    apply he
    · simpa using hf 0 (by omega)
    · simpa using hz 0 (by omega)
end CrossingRationalFinite

namespace CrossingRationalFinite
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin CrossingForward CrossingGlobalResidue CrossingLast

theorem plus_actual_term {I J α β : State} (N B : Nat) (k : Int)
    (hα : W α≤N) (hβ : W β≤N) (hB : B≤N)
    (hgrade : (W α:Int)-(W I:Int)-2*k≤B) :
    coefficientPlus I J α β 0 (-k-1) B =
      ∑ M ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        term N (I.sort (·≤·)).get (J.sort (·≤·)).get M α β false k := by
  classical
  let U := Finset.range (N+1)
  have ht := coeffPlus_tagged (I:=I) (J:=J) (α:=α) (β:=β) (a:=0) (s:=-k-1) (B:=B) (U:=U)
    (states_subset_range ((mem_States α N).2 hα) (le_refl N))
    (states_subset_range ((mem_States β N).2 hβ) (le_refl N))
    (fun σ hσ => states_subset_range hσ hB) (by omega)
  rw [ht]
  simp only [Nat.cast_zero,zero_add,sub_add_cancel,neg_neg]
  simp_rw [tagged_global,sum_fixed]
  calc
    _ = ∑ f : Assign U I, ∑ g : Assign U J,
      ∑ M ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        integrand M α β k f g := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      unfold integrand
      split <;> simp_all [Finset.mul_sum]
    _ = _ := by
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=fixedMatches _ _)]
      apply Finset.sum_congr rfl
      intro M hM
      have hv : GlobalValid M := by simpa [fixedMatches] using hM
      rw [forward_fixed M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ α β k]
      unfold term
      rw [dif_pos hv]
      rfl

theorem minus_actual_term {I J α β : State} (N B : Nat) (k : Int)
    (hα : W α≤N) (hβ : W β≤N) (hB : B≤N)
    (hgrade : (W β:Int)+(W I:Int)+2*k≤B)
    (hcard : I.card=J.card) :
    (-1:Int)^I.card * coefficientMinus I J α β 0 (-k-1) B =
      ∑ M ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        term N (I.sort (·≤·)).get (J.sort (·≤·)).get M α β true k := by
  classical
  let U := Finset.range (N+1)
  have ht := coeffMinus_tagged (I:=I) (J:=J) (α:=α) (β:=β) (a:=0) (s:=-k-1) (B:=B) (U:=U)
    (states_subset_range ((mem_States α N).2 hα) (le_refl N))
    (states_subset_range ((mem_States β N).2 hβ) (le_refl N))
    (fun σ hσ => states_subset_range hσ hB) (by omega)
  rw [ht]
  simp only [Nat.cast_zero,zero_add,sub_add_cancel,neg_neg]
  simp_rw [reversed_tagged_global,sum_fixed]
  have he :
    (∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f)=k then pref (fields U J g)*pref (fields U I f) *
        ∑ M ∈ fixedMatches (J.sort (·≤·)).length (I.sort (·≤·)).length,
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) M else 0) =
    ∑ M ∈ fixedMatches (J.sort (·≤·)).length (I.sort (·≤·)).length,
      ∑ f : Assign U I, ∑ g : Assign U J,
        (if fieldPow (fields U I f)=k then pref (fields U J g)*pref (fields U I f) else 0) *
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) M := by
    calc
      _ = ∑ f : Assign U I, ∑ g : Assign U J,
        ∑ M ∈ fixedMatches (J.sort (·≤·)).length (I.sort (·≤·)).length,
          (if fieldPow (fields U I f)=k then pref (fields U J g)*pref (fields U I f) else 0) *
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) M := by
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro g _
        split <;> simp_all [Finset.mul_sum]
      _ = _ := by simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=fixedMatches _ _)]
  rw [he,fixed_swap_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  have hv : GlobalValid M := by simpa [fixedMatches] using hM
  rw [reverse_actual_matching M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ α β k]
  rw [←mul_assoc]
  have hexp : (I.sort (·≤·)).length*(J.sort (·≤·)).length = I.card*I.card := by simp [← hcard]
  have hsign : (-1:Int)^I.card * (-1:Int)^((I.sort (·≤·)).length*(J.sort (·≤·)).length+M.card) =
      (-1:Int)^M.card := by
    rw [hexp,←pow_add,show I.card+(I.card*I.card+M.card) = (I.card+I.card*I.card)+M.card by omega,pow_add]
    have h : (-1:Int)^(I.card+I.card*I.card) = 1 := by
      rw [show I.card+I.card*I.card=I.card*(I.card+1) by ring]
      rcases Nat.even_or_odd I.card with hh | hh
      · obtain ⟨q,hq⟩ := hh
        rw [hq,←two_mul,pow_mul]; norm_num
      · obtain ⟨q,hq⟩ := hh
        rw [show I.card+1=2*(q+1) by omega,←Nat.mul_assoc,Nat.mul_comm I.card 2,pow_mul]; norm_num
    rw [h,one_mul]
  rw [hsign,Finset.mul_sum]
  unfold term
  rw [dif_pos hv]
  simp only [Bool.true_eq,↓reduceIte,scaleCoeff]
  apply Finset.sum_congr rfl
  intro f _
  unfold baseScalar
  ring
end CrossingRationalFinite

namespace CrossingRationalFinite
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin CrossingForward CrossingGlobalResidue CrossingLast

noncomputable def smallTerm (E : Nat) {n m : Nat} (u : Fin n → Nat) (v : Fin m → Nat)
    (M : GlobalMatching n m) (α β : State) (pol : Bool) (k : Int) : Int := by
  classical
  let V := Finset.range (E+1)
  letI : Fintype (Residual M) := Fintype.ofFinite _
  exact if hv : GlobalValid M then
    ∑ f : Residual M → Choice V,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ f α β *
      closedCoeff (fieldDeriv M hv u v) residualLeft f pol k
    else 0

theorem closedCoeff_pairList {E n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (u : Fin n → Nat) (v : Fin m → Nat) [Fintype (Residual M)]
    (f : Residual M → Choice (Finset.range (E+1))) (pol : Bool) (k : Int) :
    closedCoeff (fieldDeriv M hv u v) residualLeft f pol k =
    residualWeight (fieldDeriv M hv u v) f *
      (if M.card = 0 then (if k = residualPower (fieldDeriv M hv u v) residualLeft f then 1 else 0)
       else pairWeights (pairList M u v) *
         (if pol then poleZero else poleInf) (pairOrder (pairList M u v)-1)
           (k-residualPower (fieldDeriv M hv u v) residualLeft f)) := by
  unfold closedCoeff
  rw [pairList_layout M hv u v]
  rfl

theorem sum_term_closed_small {E N H n m : Nat} (hEN : E≤N)
    (u : Fin n → Nat) (v : Fin m → Nat) (α β : State)
    (hα : W α≤E) (hβ : W β≤E) (pol : Bool) (k : Int)
    (hu : ∀ x, u x≤H) (hv : ∀ x, v x≤H)
    (hN : k.natAbs+(n+m)*(E+H+1)+H ≤ N) :
    (∑ M ∈ fixedMatches n m, term N u v M α β pol k) =
    ∑ M ∈ fixedMatches n m, smallTerm E u v M α β pol k := by
  classical
  apply Finset.sum_congr rfl
  intro M hM
  have hValid : GlobalValid M := by simpa [fixedMatches] using hM
  unfold smallTerm
  rw [dif_pos hValid]
  have hi : ∀ x, fieldDeriv M hValid u v x≤H := by
    intro x
    unfold fieldDeriv
    simp only [Function.comp_apply]
    generalize layout M hValid x = y
    refine Fin.addCases ?_ ?_ y
    · intro p
      simpa using hu p
    · intro p
      simpa using hv p
  exact term_closed_small hEN u v M hValid α β hα hβ pol k hi hN
end CrossingRationalFinite

namespace CrossingRationalFinite
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin CrossingForward CrossingGlobalResidue CrossingLast
theorem actual_coefficient_closed {I J α β : State} (E H N Bp Bm : Nat) (k : Int)
    (hα : W α≤E) (hβ : W β≤E) (hEN : E≤N)
    (hI : W I≤H) (hJ : W J≤H)
    (hBp : Bp≤N) (hBm : Bm≤N)
    (hgp : (W α:Int)-(W I:Int)-2*k≤Bp)
    (hgm : (W β:Int)+(W I:Int)+2*k≤Bm)
    (hcard : I.card=J.card)
    (hN : k.natAbs+((I.sort (·≤·)).length+(J.sort (·≤·)).length)*(E+H+1)+H ≤ N) :
    coefficientPlus I J α β 0 (-k-1) Bp =
      (∑ M ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        smallTerm E (I.sort (·≤·)).get (J.sort (·≤·)).get M α β false k) ∧
    (-1:Int)^I.card * coefficientMinus I J α β 0 (-k-1) Bm =
      (∑ M ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        smallTerm E (I.sort (·≤·)).get (J.sort (·≤·)).get M α β true k) := by
  have hu (x : Fin (I.sort (·≤·)).length) : (I.sort (·≤·)).get x≤H :=
    (mode_le_grade I _ (by rw [←Finset.mem_sort (r:=(·≤·))]; exact List.get_mem _ _)).trans hI
  have hv (x : Fin (J.sort (·≤·)).length) : (J.sort (·≤·)).get x≤H :=
    (mode_le_grade J _ (by rw [←Finset.mem_sort (r:=(·≤·))]; exact List.get_mem _ _)).trans hJ
  constructor
  · rw [plus_actual_term N Bp k (hα.trans hEN) (hβ.trans hEN) hBp hgp]
    exact sum_term_closed_small hEN _ _ α β hα hβ false k hu hv hN
  · rw [minus_actual_term N Bm k (hα.trans hEN) (hβ.trans hEN) hBm hgm hcard]
    exact sum_term_closed_small hEN _ _ α β hα hβ true k hu hv hN
end CrossingRationalFinite
open scoped LaurentSeries
namespace CrossingLaurent
open HahnSeries
noncomputable def t : LaurentSeries Rat := single 1 1

theorem t_trans : Transcendental Rat t := by
  rw [transcendental_iff_injective]
  have he : (Polynomial.aeval t : Polynomial Rat →ₐ[Rat] LaurentSeries Rat).toRingHom =
      algebraMap (Polynomial Rat) (LaurentSeries Rat) := by
    apply Polynomial.ringHom_ext
    · intro c
      exact DFunLike.congr_fun (RingHom.ext_rat
        ((Polynomial.aeval t : Polynomial Rat →ₐ[Rat] LaurentSeries Rat).toRingHom.comp Polynomial.C)
        ((algebraMap (Polynomial Rat) (LaurentSeries Rat)).comp Polynomial.C)) c
    · simp [t,Polynomial.algebraMap_hahnSeries_apply,PowerSeries.coe_X]
  change Function.Injective (Polynomial.aeval t : Polynomial Rat →ₐ[Rat] LaurentSeries Rat).toRingHom
  rw [he]
  exact Polynomial.algebraMap_hahnSeries_injective Int
theorem inv_trans : Transcendental Rat t⁻¹ := by
  exact fun h => t_trans (IsAlgebraic.inv_iff.mp h)

theorem one_add_trans : Transcendental Rat (1+t) := by
  have h := t_trans.aeval (1+Polynomial.X : Polynomial Rat) (by simp) (by
    rw [show (1+Polynomial.X : Polynomial Rat) = Polynomial.X + Polynomial.C 1 by simp [add_comm], Polynomial.leadingCoeff_X_add_C]
    exact one_mem _)
  simpa using h

noncomputable def evalHom (z : LaurentSeries Rat) (hz : Transcendental Rat z) :
    RatFunc Rat →+* LaurentSeries Rat where
  toFun := RatFunc.eval (algebraMap _ _) z
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' x y := RatFunc.eval_add (algebraMap Rat (LaurentSeries Rat)) z
    (fun h => (RatFunc.denom_ne_zero x) ((transcendental_iff.mp hz) _ h))
    (fun h => (RatFunc.denom_ne_zero y) ((transcendental_iff.mp hz) _ h))
  map_mul' x y := RatFunc.eval_mul (algebraMap Rat (LaurentSeries Rat)) z
    (fun h => (RatFunc.denom_ne_zero x) ((transcendental_iff.mp hz) _ h))
    (fun h => (RatFunc.denom_ne_zero y) ((transcendental_iff.mp hz) _ h))

@[simp] theorem evalHom_X (z : LaurentSeries Rat) (hz : Transcendental Rat z) :
    evalHom z hz RatFunc.X = z := RatFunc.eval_X _ _

theorem eval_monomial (z : LaurentSeries Rat) (hz : Transcendental Rat z) (d : Int) (p : Nat) :
    RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) z
      ((RatFunc.X : RatFunc Rat)^d * (RatFunc.X-1)^(-(p:Int))) =
      z^d * (z-1)^(-(p:Int)) := by
  change evalHom z hz _ = _
  simp

theorem t_ne : t ≠ 0 := by simp [t, single_ne_zero]

theorem t_zpow (d : Int) : t^d = single d 1 := (RatFunc.single_zpow d).symm

theorem geometric_coe (p : Nat) :
    (1-t)^(-(p:Int)) = (((PowerSeries.invOneSubPow Rat p).val : PowerSeries Rat) : LaurentSeries Rat) := by
  have h := congrArg (fun v : PowerSeries Rat => (v : LaurentSeries Rat)) (PowerSeries.invOneSubPow Rat p).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  simp only [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_sub,PowerSeries.coe_one,PowerSeries.coe_X] at h
  rw [zpow_neg,zpow_natCast]
  exact inv_eq_of_mul_eq_one_right (by simpa [t,mul_comm] using h)

theorem geometric_coeff (p : Nat) (n : Int) :
    ((1-t)^(-((p+1:Nat):Int))).coeff n =
    if 0≤n then ((n.toNat+p).choose p : Rat) else 0 := by
  rw [geometric_coe,PowerSeries.coeff_coe,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  simp only [PowerSeries.coeff_mk]
  split <;> rename_i h
  · simp [show ¬0≤n by omega]
  · have hn : 0≤n := by omega
    have hnat : n.natAbs=n.toNat := by omega
    simp [hn,hnat,Nat.add_comm]

theorem binomial_coe (d : Int) :
    (1+t)^d = ((PowerSeries.binomialSeries Rat d : PowerSeries Rat) : LaurentSeries Rat) := by
  cases d with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,PowerSeries.binomialSeries_nat]
    simp [PowerSeries.coe_pow,PowerSeries.coe_add,PowerSeries.coe_one,PowerSeries.coe_X,t]
  | negSucc d =>
    have h := PowerSeries.binomialSeries_add (A:=Rat) (Int.negSucc d) ((d+1:Nat):Int)
    rw [show Int.negSucc d + (↑(d+1):Int) = 0 by omega,PowerSeries.binomialSeries_zero, PowerSeries.binomialSeries_nat] at h
    have hh := congrArg (fun v : PowerSeries Rat => (v : LaurentSeries Rat)) h
    simp only [PowerSeries.coe_one,PowerSeries.coe_mul,PowerSeries.coe_pow,PowerSeries.coe_add,PowerSeries.coe_X] at hh
    rw [show Int.negSucc d = -((d+1:Nat):Int) by omega] at hh ⊢
    rw [zpow_neg,zpow_natCast]
    apply inv_eq_of_mul_eq_one_right
    simpa only [t,mul_comm] using hh.symm

theorem at_one_coeff (d : Int) (p l : Nat) (hp : p≤l+1) :
    (((1+t)^d * ((1+t)-1)^(-(p:Int))).coeff (-(l+1:Int))) =
      if p=l+1 then 1 else 0 := by
  rw [show (1+t)-1=t by ring, t_zpow, coeff_mul_single, mul_one,binomial_coe,PowerSeries.coeff_coe]
  have he : -(↑l+1: Int) - -(p:Int) ≤ 0 := by omega
  split
  · rename_i h
    simp [show p ≠ l+1 by omega]
  · rename_i h
    have hh : -(↑l+1: Int) - -(p:Int)=0 := by omega
    simp [hh,show p=l+1 by omega,PowerSeries.binomialSeries_coeff,Ring.choose_zero_right]
end CrossingLaurent
namespace CrossingLaurent
open HahnSeries ShiftedWick
theorem inf_factor (d : Int) (p : Nat) :
    (t⁻¹)^d * (t⁻¹-1)^(-(p:Int)) = single ((p:Int)-d) 1 * (1-t)^(-(p:Int)) := by
  have ht := t_ne
  have he : t⁻¹ - 1 = t⁻¹ * (1-t) := by field_simp
  rw [he,mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, ← mul_assoc, ← zpow_add₀ ht, t_zpow]
  congr 2 <;> ring

theorem zero_factor (d : Int) (p : Nat) :
    t^d * (t-1)^(-(p:Int)) = single d ((-1:Rat)^p) * (1-t)^(-(p:Int)) := by
  rw [show t-1 = -1*(1-t) by ring,mul_zpow,t_zpow,←mul_assoc]
  congr 1
  rw [zpow_neg,zpow_natCast]
  have h : (-1:LaurentSeries Rat)^p = single 0 ((-1:Rat)^p) := by
    rw [show (-1:LaurentSeries Rat)=single 0 (-1) by simp, single_pow]
    simp
  rw [h,inv_single]
  have hh : ((-1:Rat)^p)⁻¹ = (-1:Rat)^p := by simp [← inv_pow]
  rw [hh,single_mul_single]
  simp

theorem inf_coeff (d : Int) (p : Nat) (n : Int) :
    (((t⁻¹)^d * (t⁻¹-1)^(-((p+1:Nat):Int))).coeff n) =
      (poleInf p (-n-d) : Rat) := by
  rw [inf_factor,coeff_single_mul,one_mul,geometric_coeff,poleInf]
  push_cast
  split <;> rename_i h
  · have hn : -n-d≤-(p:Int)-1 := by omega
    rw [if_pos hn]
    congr 2
    omega
  · have hn : ¬ -n-d≤-(p:Int)-1 := by omega
    simp [hn]

theorem zero_coeff (d : Int) (p : Nat) (n : Int) :
    ((t^d * (t-1)^(-((p+1:Nat):Int))).coeff n) =
      (poleZero p (n-d) : Rat) := by
  rw [zero_factor,coeff_single_mul,geometric_coeff,poleZero]
  push_cast
  split <;> rename_i h <;> simp [h]

theorem zero_pole_free (d n : Int) : (t^d).coeff n = if n=d then 1 else 0 := by
  simp [t_zpow,coeff_single]
theorem inf_pole_free (d n : Int) : ((t⁻¹)^d).coeff n = if n = -d then 1 else 0 := by
  rw [inv_zpow,← zpow_neg,t_zpow]
  simp [coeff_single]
end CrossingLaurent
namespace CrossingLaurent
open ShiftedWick
noncomputable def monomial (d : Int) (p : Nat) : RatFunc Rat :=
  RatFunc.X ^ d * (RatFunc.X-1)^(-(p:Int))
theorem expand_inf (d : Int) (p : Nat) (n : Int) :
    (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) t⁻¹ (monomial d (p+1))).coeff n =
      (poleInf p (-n-d) : Rat) := by
  unfold monomial
  rw [eval_monomial _ inv_trans,inf_coeff]
theorem expand_zero (d : Int) (p : Nat) (n : Int) :
    (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) t (monomial d (p+1))).coeff n =
      (poleZero p (n-d) : Rat) := by
  unfold monomial
  rw [eval_monomial _ t_trans,zero_coeff]
theorem expand_one (d : Int) (p l : Nat) (hp : p≤l+1) :
    (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) (1+t) (monomial d p)).coeff (-(l+1:Int)) =
      if p=l+1 then 1 else 0 := by
  unfold monomial
  rw [eval_monomial _ one_add_trans,at_one_coeff d p l hp]
theorem expand_inf_free (d n : Int) :
    (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) t⁻¹ (monomial d 0)).coeff n =
      if n = -d then 1 else 0 := by
  unfold monomial
  rw [eval_monomial _ inv_trans]
  simpa using inf_pole_free d n
theorem expand_zero_free (d n : Int) :
    (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) t (monomial d 0)).coeff n =
      if n = d then 1 else 0 := by
  unfold monomial
  rw [eval_monomial _ t_trans]
  simpa using zero_pole_free d n
end CrossingLaurent
open scoped BigOperators
namespace CrossingRational
noncomputable section

abbrev RF := RatFunc Rat
def X : RF := RatFunc.X

theorem X0 : X ≠ 0 := by
  unfold X
  exact RatFunc.X_ne_zero

theorem X1 : X - 1 ≠ 0 := by
  have h := RatFunc.algebraMap_ne_zero (K:=Rat) (x:=Polynomial.X-1)
    (Polynomial.X_sub_C_ne_zero (1:Rat))
  simpa [X] using h

def rationalMonomial (c : Int) (d : Int) (p : Nat) : RF :=
  (c : RF) * X ^ d * (X - 1) ^ (-(p : Int))

def numerator (c : Int) (d : Int) (p a L : Nat) : Polynomial Rat :=
  Polynomial.C (c:Rat) * Polynomial.X ^ (d+a).toNat * (Polynomial.X - 1) ^ (L-p)

theorem clear_term (c : Int) (d : Int) (p a L : Nat)
    (hd : 0≤d+a) (hp : p≤L) :
    rationalMonomial c d p * (X^a*(X-1)^L) =
      algebraMap (Polynomial Rat) RF (numerator c d p a L) := by
  unfold rationalMonomial numerator
  have hda : ((d+a).toNat : Int) = d+a := Int.toNat_of_nonneg hd
  have hpa : ((L-p : Nat) : Int) = (L:Int)-p := Int.ofNat_sub hp
  have hx : X ^ d * X ^ a = X ^ (d+a).toNat := by
    rw [← zpow_natCast X a, ← zpow_add₀ X0, ← hda,zpow_natCast]; simp [max_eq_left hd]
  have hy : (X-1) ^ (-(p:Int)) * (X-1)^L = (X-1)^(L-p) := by
    rw [← zpow_natCast (X-1) L,← zpow_add₀ X1, show -(p:Int)+L = (L:Int)-p by ring,← hpa,zpow_natCast]
  calc
    _ = (c:RF)*(X^d*X^a)*((X-1)^(-(p:Int))*(X-1)^L) := by ring
    _ = _ := by rw [hx,hy]; simp [X]

theorem common_denominator {T : Type*} [Fintype T] (c d : T → Int) (p : T → Nat)
    (L : Nat) (hp : ∀ t, p t ≤ L) :
    ∃ (a : Nat) (P : Polynomial Rat),
      (∑ t, rationalMonomial (c t) (d t) (p t)) =
        algebraMap (Polynomial Rat) RF P / (X^a*(X-1)^L) := by
  classical
  let a := ∑ t : T, (d t).natAbs
  refine ⟨a,∑ t, numerator (c t) (d t) (p t) a L,?_⟩
  have hden : X^a*(X-1)^L ≠ 0 := mul_ne_zero (pow_ne_zero _ X0) (pow_ne_zero _ X1)
  apply (eq_div_iff hden).mpr
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply clear_term _ _ _ _ _ _ (hp t)
  have h : (d t).natAbs≤a := Finset.single_le_sum (f:=fun t => (d t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  omega
end
end CrossingRational
namespace CrossingRational
open ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingJoin CrossingRaw
noncomputable section
open Classical in
abbrev ValidMatch (m : Nat) := {M : GlobalMatching m m // GlobalValid M}

abbrev RatIndex (m : Nat) (U : State) := Σ M : ValidMatch m, (Residual M.val → Choice U)

noncomputable instance ratIndexFintype (m : Nat) (U : State) : Fintype (RatIndex m U) :=
  Fintype.ofFinite _

def ratOrder {m : Nat} {U : State} (u v : Fin m → Nat) (t : RatIndex m U) : Nat :=
  pairOrder (pairList t.1.val u v)

def ratExponent {m : Nat} {U : State} (u v : Fin m → Nat) (t : RatIndex m U) : Int := by
  classical
  letI : Fintype (Residual t.1.val) := Fintype.ofFinite _
  exact residualPower (fieldDeriv t.1.val t.1.prop u v) residualLeft t.2

def ratScalar {m : Nat} {U : State} (u v : Fin m → Nat) (z : {r : Nat // r∈U})
    (α β : State) (t : RatIndex m U) : Int := by
  classical
  letI : Fintype (Residual t.1.val) := Fintype.ofFinite _
  exact baseScalar t.1.val t.1.prop z t.2 α β *
    residualWeight (fieldDeriv t.1.val t.1.prop u v) t.2 *
    pairWeights (pairList t.1.val u v)

def ratCommon {m : Nat} {U : State} (u v : Fin m → Nat) (z : {r : Nat // r∈U})
    (α β : State) : RF :=
  ∑ t : RatIndex m U, rationalMonomial (ratScalar u v z α β t) (ratExponent u v t) (ratOrder u v t)

theorem ratOrder_le {m : Nat} {U : State} (u v : Fin m → Nat) (t : RatIndex m U) :
    ratOrder u v t ≤ (∑ i,u i)+(∑ j,v j)+m := by
  have hc := card_le_first t.1.val t.1.prop
  have hsum : ((∑ i : Fin m, (2*u i+1)) + (∑ j : Fin m, (2*v j+1))) =
      2*((∑ i,u i)+(∑ j,v j)+m) := by
    simp [Finset.sum_add_distrib,← Finset.mul_sum]; ring
  unfold ratOrder
  by_cases he : t.1.val.card=m
  · have h := full_pairOrder (⟨t.1.val,t.1.prop,he⟩ : FullMatching m) u v
    rw [hsum] at h
    change 2*pairOrder (pairList t.1.val u v) = _ at h
    omega
  · have h := partial_pairOrder t.1.val t.1.prop (by omega) u v
    rw [hsum] at h
    omega

theorem ratCommon_denominator {m : Nat} {U : State} (u v : Fin m → Nat)
    (z : {r : Nat // r∈U}) (α β : State) :
    ∃ (a : Nat) (P : Polynomial Rat),
      ratCommon u v z α β =
        algebraMap (Polynomial Rat) RF P / (X^a*(X-1)^((∑ i,u i)+(∑ j,v j)+m)) := by
  unfold ratCommon
  exact common_denominator _ _ _ _ (ratOrder_le u v)
end
end CrossingRational
namespace CrossingRational
open ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingJoin CrossingRaw
noncomputable section
open Classical in
def topContribution {m : Nat} {U : State} (u v : Fin m → Nat)
    (z : {r : Nat // r∈U}) (α β : State) (M : GlobalMatching m m) : Int :=
  if hv : GlobalValid M then
    if M.card=m then
      letI : Fintype (Residual M) := Fintype.ofFinite _
      (∑ f : Residual M → Choice U,
        baseScalar M hv z f α β * residualWeight (fieldDeriv M hv u v) f) *
        pairWeights (pairList M u v)
    else 0
  else 0

theorem top_sum {H m : Nat} {U : State}
    (i j : ↥(CrossingPascal.Layer H m)) (z : {r : Nat // r∈U}) (α β : State) :
    (∑ M ∈ fixedMatches m m,
      topContribution (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) z α β M) =
      CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  classical
  simpa using (sum_fixed_residue i j α β
    (fun M => topContribution (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) z α β M)
    (fun _ => 0)
    (by intro M hv hp; simp [topContribution,hv,ne_of_lt hp])
    (by intro σ
        simp only [topContribution,graphMatching_valid,dif_pos,graphMatching_card,if_true,sub_zero]
        letI : IsEmpty (Residual (graphMatching σ)) := full_residual_empty (graphFull σ)
        have hh (f : Residual (graphMatching σ) → Choice U) :
            baseScalar (graphMatching σ) (graphMatching_valid σ) z f α β =
            ((-1:Int)^(m*(m-1)/2)) * (Equiv.Perm.sign σ : Int) * (if α=β then 1 else 0) := by
          unfold baseScalar
          have h := canonicalScalar_full (graphFull σ)
            (assignmentOf (expandOn (graphMatching σ) (graphMatching_valid σ) false f (fun _ => z)))
            (expandOn_compatible (graphMatching σ) (graphMatching_valid σ) f (fun _ => z)) α β
          rw [partner_graph] at h
          exact h
        simp [hh,residualWeight]
        ))
end
end CrossingRational
namespace CrossingRational
open ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingJoin CrossingRaw
open Classical in
theorem index_sum {m : Nat} {U : State} {K : Type*} [AddCommMonoid K] (F : RatIndex m U → K) :
    (∑ t : RatIndex m U, F t) =
    ∑ M ∈ fixedMatches m m,
      if hv : GlobalValid M then
        letI : Fintype (Residual M) := Fintype.ofFinite _
        ∑ f : Residual M → Choice U, F ⟨⟨M,hv⟩,f⟩
      else 0 := by
  classical
  letI : Fintype (ValidMatch m) := Fintype.ofFinite _
  letI (M : ValidMatch m) : Fintype (Residual M.val) := Fintype.ofFinite _
  have hS : (ratIndexFintype m U) =
      (Sigma.instFintype : Fintype (Sigma fun M : ValidMatch m => Residual M.val → Choice U)) :=
    Subsingleton.elim _ _
  change @Finset.sum _ _ _ (@Finset.univ _ (ratIndexFintype m U)) F = _
  rw [hS,Fintype.sum_sigma]
  refine Finset.sum_bij (fun M _ => M.val) ?_ ?_ ?_ ?_
  · intro M hM; simp [fixedMatches,M.prop]
  · intro M hM N hN he; exact Subtype.ext he
  · intro M hM
    have hv : GlobalValid M := by simpa [fixedMatches] using hM
    exact ⟨⟨M,hv⟩,Finset.mem_univ _,rfl⟩
  · intro M hM
    simp only [dif_pos M.prop]
end CrossingRational
namespace CrossingRational
open ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingJoin CrossingRaw
theorem ratOrder_top_iff {m : Nat} {U : State} (hm : 0<m) (u v : Fin m → Nat) (t : RatIndex m U) :
    ratOrder u v t = (∑ i,u i)+(∑ j,v j)+m ↔ t.1.val.card = m := by
  have hc := card_le_first t.1.val t.1.prop
  have hsum : ((∑ i : Fin m, (2*u i+1)) + (∑ j : Fin m, (2*v j+1))) =
      2*((∑ i,u i)+(∑ j,v j)+m) := by
    simp [Finset.sum_add_distrib,← Finset.mul_sum]; ring
  unfold ratOrder
  by_cases he : t.1.val.card=m
  · have h := full_pairOrder (⟨t.1.val,t.1.prop,he⟩ : FullMatching m) u v
    rw [hsum] at h
    change 2*pairOrder (pairList t.1.val u v) = _ at h
    constructor <;> intro hh <;> omega
  · have h := partial_pairOrder t.1.val t.1.prop (by omega) u v
    rw [hsum] at h
    constructor <;> intro hh <;> omega
open Classical in
theorem ratTop_eq {H m : Nat} {U : State} (hm : 0<m)
    (i j : ↥(CrossingPascal.Layer H m)) (z : {r : Nat // r∈U}) (α β : State) :
    (∑ t : RatIndex m U, if ratOrder (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) t =
      (∑ k, CrossingPascal.layerEnum i k)+(∑ k,CrossingPascal.layerEnum j k)+m
      then ratScalar (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) z α β t else 0) =
      CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  classical
  rw [index_sum, ← top_sum i j z α β]
  apply Finset.sum_congr rfl
  intro M hmM
  have hv : GlobalValid M := by simpa [fixedMatches] using hmM
  simp only [dif_pos hv,topContribution]
  simp_rw [ratOrder_top_iff hm]
  by_cases he : M.card=m
  · simp only [he,if_true,ratScalar,Finset.sum_mul]
  · simp [he]
end CrossingRational
namespace CrossingRational
open ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingJoin CrossingRaw
open Classical in
theorem ratTop_eq_rat {H m : Nat} {U : State} (hm : 0<m)
    (i j : ↥(CrossingPascal.Layer H m)) (z : {r : Nat // r∈U}) (α β : State) :
    (∑ t : RatIndex m U, if ratOrder (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) t =
      (∑ k, CrossingPascal.layerEnum i k)+(∑ k,CrossingPascal.layerEnum j k)+m
      then (ratScalar (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) z α β t : Rat) else 0) =
      if α=β then (-1:Rat)^(m.choose 2 + ∑ x ∈ i.val, x) *
      (Matrix.of (fun r c : Fin m => ((CrossingPascal.layerEnum i r +
        CrossingPascal.layerEnum j c).choose (CrossingPascal.layerEnum i r) : Rat))).det else 0 := by
  classical
  have h := congrArg (fun x : Int => (x:Rat)) (ratTop_eq hm i j z α β)
  push_cast at h
  rw [CrossingAdapter.cast_signed (K:=Rat)] at h
  rw [h]
  unfold CrossingPascal.layerSigned
  rw [Nat.choose_two_right]
  split <;> simp_all
end CrossingRational

open scoped LaurentSeries BigOperators
namespace CrossingExpansionMain
open CrossingJoin CrossingLast TaggedWick CrossingRaw CrossingGlobalResidue ShiftedWick GlobalWick CrossingLayout CrossingMatching CrossingForward CrossingRational CrossingRationalFinite CrossingLaurent

noncomputable def coeffHom (n : Int) : LaurentSeries Rat →+ Rat where
  toFun x := x.coeff n
  map_zero' := HahnSeries.coeff_zero
  map_add' _ _ := HahnSeries.coeff_add

noncomputable def evalCoeff (z : LaurentSeries Rat) (hz : Transcendental Rat z) (n : Int) : RF →+ Rat :=
  (coeffHom n).comp (evalHom z hz).toAddMonoidHom

theorem monCoeff (z : LaurentSeries Rat) (hz : Transcendental Rat z) (n c d : Int) (p : Nat) :
    evalCoeff z hz n (rationalMonomial c d p) =
      (c : Rat) * (RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) z (monomial d p)).coeff n := by
  have h : rationalMonomial c d p = c • monomial d p := by
    simp [rationalMonomial,monomial,X,zsmul_eq_mul,mul_assoc]
  rw [h,map_zsmul,zsmul_eq_mul]
  rfl

theorem pairOrder_zero {m : Nat} (M : GlobalMatching m m) (u v : Fin m → Nat) :
    pairOrder (pairList M u v) = 0 ↔ M.card=0 := by
  rw [sum_pairList,Finset.card_eq_zero]
  constructor
  · intro h
    by_contra hn
    have hpos := Finset.sum_pos (s:=M) (f:=fun p => u p.1+v p.2+1)
      (fun p _ => by omega) (Finset.nonempty_iff_ne_empty.mpr hn)
    omega
  · rintro rfl
    simp

theorem pairWeight_zero {m : Nat} (M : GlobalMatching m m) (u v : Fin m → Nat) (h : M.card=0) :
    pairWeights (pairList M u v) = 1 := by
  have hnil : pairList M u v = [] := by
    apply List.length_eq_zero_iff.mp
    simp [pairList,PairIdx,h]
  simp [hnil,pairWeights]

theorem term_match {E m : Nat} (u v : Fin m → Nat) (α β : State) (k : Int) (pol : Bool)
    (T : RatIndex m (Finset.range (E+1))) :
    (if pol then evalCoeff t t_trans k else evalCoeff t⁻¹ inv_trans (-k))
      (rationalMonomial (ratScalar u v ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ α β T)
        (ratExponent u v T) (ratOrder u v T)) =
      ((baseScalar T.1.val T.1.prop ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ T.2 α β *
        @closedCoeff _ (Fintype.ofFinite _) _ _ (fieldDeriv T.1.val T.1.prop u v) residualLeft T.2 pol k : Int) : Rat) := by
  classical
  letI : Fintype (Residual T.1.val) := Fintype.ofFinite _
  rw [closedCoeff_pairList T.1.val T.1.prop u v]
  unfold ratScalar ratExponent ratOrder
  by_cases he : T.1.val.card=0
  · have hp := (pairOrder_zero T.1.val u v).2 he
    rw [hp,pairWeight_zero _ _ _ he]
    cases pol <;> simp only [Bool.false_eq_true,if_false,if_true,he,mul_one,monCoeff,expand_inf_free,expand_zero_free] <;>
      split <;> (try split) <;> push_cast <;> simp_all <;> omega
  · have hp : 0 < pairOrder (pairList T.1.val u v) := by
      exact Nat.pos_of_ne_zero (fun h => he ((pairOrder_zero _ _ _).mp h))
    have hpp : pairOrder (pairList T.1.val u v) = (pairOrder (pairList T.1.val u v)-1)+1 := by omega
    conv_lhs => rw [hpp]
    cases pol <;> simp only [Bool.false_eq_true,if_false,if_true,he,monCoeff,expand_inf,expand_zero,neg_neg,Int.cast_mul] <;> ring
theorem common_coeff {E m : Nat} (u v : Fin m → Nat) (α β : State) (k : Int) (pol : Bool) :
    (if pol then evalCoeff t t_trans k else evalCoeff t⁻¹ inv_trans (-k))
      (ratCommon u v (U:=Finset.range (E+1)) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ α β) =
      ((∑ M ∈ fixedMatches m m, smallTerm E u v M α β pol k : Int) : Rat) := by
  classical
  let z : ↥(Finset.range (E+1)) := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩
  let f := if pol then evalCoeff t t_trans k else evalCoeff t⁻¹ inv_trans (-k)
  change f (ratCommon u v z α β) = _
  unfold ratCommon
  rw [map_sum,index_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro M hM
  have hv : GlobalValid M := by simpa [fixedMatches] using hM
  rw [dif_pos hv,smallTerm,dif_pos hv]
  push_cast
  apply Finset.sum_congr rfl
  intro g hg
  simpa only [Int.cast_mul] using term_match u v α β k pol ⟨⟨M,hv⟩,g⟩

theorem common_top {H E m : Nat} (hm : 0<m) (i j : ↥(CrossingPascal.Layer H m)) (α β : State) :
    let u := CrossingPascal.layerEnum i
    let v := CrossingPascal.layerEnum j
    let L := (∑ p,u p)+(∑ p,v p)+m
    (evalCoeff (1+t) one_add_trans (-(L:Int)))
      (ratCommon u v (U:=Finset.range (E+1)) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ α β) =
      if α=β then (-1:Rat)^(m.choose 2 + ∑ x ∈ i.val, x) *
      (Matrix.of (fun r c : Fin m => ((u r + v c).choose (u r) : Rat))).det else 0 := by
  classical
  dsimp only
  let u := CrossingPascal.layerEnum i
  let v := CrossingPascal.layerEnum j
  let L := (∑ p,u p)+(∑ p,v p)+m
  let z : ↥(Finset.range (E+1)) := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩
  change evalCoeff (1+t) one_add_trans (-(L:Int)) (ratCommon u v z α β) = _
  rw [←ratTop_eq_rat hm i j z α β]
  unfold ratCommon
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hL : 0<L := by dsimp [L]; omega
  have horder := ratOrder_le u v T
  change ratOrder u v T ≤ L at horder
  have he : (L:Int) = ((L-1:Nat):Int)+1 := by omega
  rw [monCoeff,he,expand_one _ _ (L-1) (by omega)]
  change _ = if ratOrder u v T = L then _ else _
  have hL' : L-1+1=L := by omega
  rw [hL']
  split <;> simp_all [u,v]

theorem transport_sum {n₁ n₂ m : Nat} (h₁ : n₁=m) (h₂ : n₂=m) (E : Nat)
    (u : Fin n₁ → Nat) (v : Fin n₂ → Nat) (α β : State) (pol : Bool) (k : Int) :
    (∑ M ∈ fixedMatches n₁ n₂, smallTerm E u v M α β pol k) =
      ∑ M ∈ fixedMatches m m, smallTerm E (fun p => u (Fin.cast h₁.symm p))
        (fun p => v (Fin.cast h₂.symm p)) M α β pol k := by
  subst n₁; subst n₂; rfl

theorem enum_sum {H m : Nat} (i : ↥(CrossingPascal.Layer H m)) :
    (∑ p, CrossingPascal.layerEnum i p) = ∑ x ∈ i.val,x := by
  calc
    _ = ∑ x ∈ Finset.univ.image (CrossingPascal.layerEnum i), x := by
      rw [Finset.sum_image (fun _ _ _ _ h => (CrossingPascal.layerEnum i).injective h)]
    _ = _ := by
      unfold CrossingPascal.layerEnum
      rw [Finset.image_orderEmbOfFin_univ]

theorem actual_series {H E m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (α β : State)
    (hα : W α≤E) (hβ : W β≤E) (k : Int) :
    let I := i.val
    let J := j.val
    let u := CrossingPascal.layerEnum i
    let v := CrossingPascal.layerEnum j
    let R := ratCommon u v (U:=Finset.range (E+1)) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩ α β
    evalCoeff t⁻¹ inv_trans (-k) R =
      ((∑ᶠ γ : State, if 2*(-k) = CrossingEntry.twiceGrade γ + CrossingEntry.twiceGrade I - CrossingEntry.twiceGrade α
        then V I α γ * V J γ β else 0 : Int) : Rat) ∧
    evalCoeff t t_trans k R =
      (((-1:Int)^m * ∑ᶠ γ : State, if 2*k = CrossingEntry.twiceGrade γ - CrossingEntry.twiceGrade β - CrossingEntry.twiceGrade I
        then V J α γ * V I γ β else 0 : Int) : Rat) := by
  classical
  dsimp only
  let I := i.val
  let J := j.val
  have hi := (CrossingPascal.mem_Layer_iff I).mp i.prop
  have hj := (CrossingPascal.mem_Layer_iff J).mp j.prop
  have hcard : I.card=J.card := hi.2.2.trans hj.2.2.symm
  let Bp := ((W α:Int)-(W I:Int)-2*k).toNat
  let Bm := ((W β:Int)+(W I:Int)+2*k).toNat
  let N := E+Bp+Bm+k.natAbs+((I.sort (·≤·)).length+(J.sort (·≤·)).length)*(E+H+1)+H
  have hgp : (W α:Int)-(W I:Int)-2*k ≤ Bp := by dsimp [Bp]; omega
  have hgm : (W β:Int)+(W I:Int)+2*k ≤ Bm := by dsimp [Bm]; omega
  have h := actual_coefficient_closed (I:=I) (J:=J) (α:=α) (β:=β) E H N Bp Bm k hα hβ
    (by dsimp [N]; omega) hi.2.1 hj.2.1 (by dsimp [N]; omega) (by dsimp [N]; omega)
    hgp hgm hcard (by dsimp [N]; omega)
  have hlenI : (I.sort (·≤·)).length=m := CrossingLast.length_layer i
  have hlenJ : (J.sort (·≤·)).length=m := CrossingLast.length_layer j
  rw [transport_sum hlenI hlenJ,transport_sum hlenI hlenJ] at h
  simp only [CrossingLast.get_layer i,CrossingLast.get_layer j] at h
  have hp := CrossingEntry.finsum_inf I J α β (-k) Bp (by dsimp [Bp]; omega)
  have hz := CrossingEntry.finsum_zero I J α β k Bm (by dsimp [Bm]; omega)
  have h1 : coefficientPlus I J α β 0 (-k-1) Bp =
      ∑ M ∈ fixedMatches m m, smallTerm E (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) M α β false k := h.1
  have h2 : (-1:Int)^m * coefficientMinus I J α β 0 (-k-1) Bm =
      ∑ M ∈ fixedMatches m m, smallTerm E (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) M α β true k := by
    have he : (-1:Int)^m = (-1:Int)^I.card := congrArg (fun n : Nat => (-1:Int)^n) hi.2.2.symm
    rw [he]
    exact h.2
  constructor
  · rw [hp,h1]
    exact common_coeff (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) α β k false
  · rw [hz,h2]
    exact common_coeff (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j) α β k true
end CrossingExpansionMain

open ShiftedWick CrossingExpansionMain CrossingRational CrossingLaurent


theorem CrossingRationalExpansions : (
∀ (I J α β : Finset Nat) (_ : Finset.Nonempty I) (_ : Finset.Nonempty J)
    (sameCard : Finset.card I = Finset.card J),
  let m := Finset.card I
  let l := Finset.sum I (fun i => i) + Finset.sum J (fun j => j) + m - 1
  let twiceGrade := fun A : Finset Nat => Finset.sum A (fun j => 2 * (j : Int) + 1)
  let act := fun (create : Bool) (mode : Nat) (state : Int × Finset Nat) =>
    let sign := (-1 : Int) ^ Finset.card (Finset.filter (fun j => j < mode) state.2)
    if create then
      if mode ∈ state.2 then (0, state.2) else (sign * state.1, insert mode state.2)
    else
      if mode ∈ state.2 then (sign * state.1, Finset.erase state.2 mode) else (0, state.2)
  let entry := fun (A output input : Finset Nat) =>
    let index := Finset.orderEmbOfFin A (rfl : Finset.card A = Finset.card A)
    let slots := List.ofFn (fun k : Fin (Finset.card A) => k)
    Finset.sum
      (Finset.univ : Finset (Fin (Finset.card A) → Bool × ↥(output ∪ input))) (fun term =>
        let normalOrder :=
          List.filter (fun k => (term k).1) slots ++
            List.filter (fun k => !(term k).1) slots
        let inversions :=
          Finset.card (Finset.filter
            (fun p : Fin (Finset.card A) × Fin (Finset.card A) =>
              p.1 < p.2 ∧ (term p.1).1 = false ∧ (term p.2).1 = true) Finset.univ)
        let result := List.foldr
          (fun k state => act (term k).1 (term k).2.val state) (1, input) normalOrder
        let binomialWeight := Finset.prod Finset.univ (fun k =>
          let i := index k
          let j := (term k).2.val
          if (term k).1 then (Nat.choose j i : Int)
          else (-1 : Int) ^ i * (Nat.choose (j + i) i : Int))
        if result.2 = output then (-1 : Int) ^ inversions * binomialWeight * result.1 else 0)
  let infGrade := fun (n : Int) (γ : Finset Nat) =>
    2 * n = twiceGrade γ + twiceGrade I - twiceGrade α
  let zeroGrade := fun (n : Int) (γ : Finset Nat) =>
    2 * n = twiceGrade γ - twiceGrade β - twiceGrade I
  let t : LaurentSeries Rat := HahnSeries.single (1 : Int) (1 : Rat)
  let expand := fun (z : LaurentSeries Rat) (R : RatFunc Rat) =>
    RatFunc.eval (algebraMap Rat (LaurentSeries Rat)) z R
  (∀ n : Int, Set.Finite {γ | infGrade n γ} ∧ Set.Finite {γ | zeroGrade n γ}) ∧
  ∃ (R : RatFunc Rat) (a : Nat) (P : Polynomial Rat),
    R = algebraMap (Polynomial Rat) (RatFunc Rat) P /
      ((RatFunc.X : RatFunc Rat) ^ a * (RatFunc.X - 1) ^ (l + 1)) ∧
    (∀ n : Int,
      HahnSeries.coeff (expand t⁻¹ R) n =
        ((finsum (fun γ => if infGrade n γ then entry I α γ * entry J γ β else 0) : Int) : Rat) ∧
      HahnSeries.coeff (expand t R) n =
        (((-1 : Int) ^ m *
          finsum (fun γ => if zeroGrade n γ then entry J α γ * entry I γ β else 0) : Int) : Rat)) ∧
    HahnSeries.coeff (expand (1 + t) R) (-(Int.ofNat (l + 1))) =
      (if α = β then
        (-1 : Rat) ^ (Nat.choose m 2 + Finset.sum I (fun i => i)) *
          Matrix.det (Matrix.of (fun (r c : Fin m) =>
            let i := Finset.orderEmbOfFin I (rfl : Finset.card I = m) r
            let j := Finset.orderEmbOfFin J sameCard.symm c
            (Nat.choose (i + j) i : Rat)))
      else 0)
) :=
(by
  classical
  intro I J α β hI hJ sameCard
  dsimp only
  let m := I.card
  let l := (∑ x ∈ I,x)+(∑ x ∈ J,x)+m-1
  have hm : 0<m := Finset.card_pos.mpr hI
  let H := W I + W J
  let E := W α + W β
  let i : ↥(CrossingPascal.Layer H m) := ⟨I,(CrossingPascal.mem_Layer_iff I).2
    ⟨fun x hx => Finset.mem_range.mpr (by have := CrossingGlobalResidue.mode_le_grade I x hx; dsimp [H]; omega),
      by dsimp [H]; change W I ≤ W I + W J; omega,rfl⟩⟩
  let j : ↥(CrossingPascal.Layer H m) := ⟨J,(CrossingPascal.mem_Layer_iff J).2
    ⟨fun x hx => Finset.mem_range.mpr (by have := CrossingGlobalResidue.mode_le_grade J x hx; dsimp [H]; omega),
      by dsimp [H]; change W J ≤ W I + W J; omega,sameCard.symm⟩⟩
  let u := CrossingPascal.layerEnum i
  let v := CrossingPascal.layerEnum j
  let z : ↥(Finset.range (E+1)) := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ E)⟩
  let R := ratCommon u v z α β
  have hL : (∑ p,u p)+(∑ p,v p)+m=l+1 := by
    dsimp only [u,v]
    rw [enum_sum i,enum_sum j]
    change (∑ x ∈ I,x)+(∑ x ∈ J,x)+m=l+1
    dsimp [l]; omega
  have hα : W α≤E := by dsimp [E]; omega
  have hβ : W β≤E := by dsimp [E]; omega
  constructor
  · intro n
    exact ⟨CrossingEntry.finite_inf I α n,CrossingEntry.finite_zero I β n⟩
  · obtain ⟨a,P,hP⟩ := ratCommon_denominator u v z α β
    rw [hL] at hP
    refine ⟨R,a,P,hP,?_,?_⟩
    · intro n
      have hp := (actual_series i j α β hα hβ (-n)).1
      have hz := (actual_series i j α β hα hβ n).2
      simp only [neg_neg] at hp
      constructor
      · change evalCoeff t⁻¹ inv_trans n R =
          ((∑ᶠ γ : State, if 2*n = CrossingEntry.twiceGrade γ + CrossingEntry.twiceGrade I - CrossingEntry.twiceGrade α
            then CrossingEntry.entryOn (I.orderEmbOfFin rfl) α γ * CrossingEntry.entryOn (J.orderEmbOfFin rfl) γ β else 0 : Int) : Rat)
        simp only [CrossingEntry.entry_eq]
        exact hp
      · change evalCoeff t t_trans n R =
          (((-1:Int)^m * ∑ᶠ γ : State, if 2*n = CrossingEntry.twiceGrade γ - CrossingEntry.twiceGrade β - CrossingEntry.twiceGrade I
            then CrossingEntry.entryOn (J.orderEmbOfFin rfl) α γ * CrossingEntry.entryOn (I.orderEmbOfFin rfl) γ β else 0 : Int) : Rat)
        simp only [CrossingEntry.entry_eq]
        exact hz
    · have htop := common_top (E:=E) hm i j α β
      dsimp only at htop
      change evalCoeff (1+t) one_add_trans (-(((∑ p,u p)+(∑ p,v p)+m):Int)) R = _ at htop
      have hc : ((∑ p,u p : Nat):Int)+((∑ p,v p : Nat):Int)+(m:Int) = ((l+1:Nat):Int) := by exact_mod_cast hL
      rw [hc] at htop
      exact htop
)
