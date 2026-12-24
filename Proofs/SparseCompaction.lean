import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

set_option maxHeartbeats 2000000

/-
Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
Lemma A.9, p.101, paper.tex lines 7651–7685.
The proof implements the actual permutation-expander counting argument and the
cheapest-neighbor price increment algorithm. A scan index and displaced carry
replace the paper's queue: an active input is introduced once, and a displaced
owner is processed immediately, without changing the price potential or asymptotic cost.
The bounded natural program uses 65 concrete instructions, and a verified
bitvector lifting proves the exact original fixed-code word-RAM endpoint.
Source inspiration (no imported proofs): actual pinned OpenAI/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, RAMTranscript.lean Git blob
a1a07cdde3d589f9b45ac200b695fdfeaa2c416e (localRecords and validators_iff,
local/global execution interface), GridWiringNetwork.lean blob
c67720db8961fde7986b245c540224f329bb5cbe (explicit terminal/source semantics),
Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
The cited Geom permutation-block technique informs the expander estimate;
the author's own price algorithm is used, not Geom's distinct degree-one queue.
No original-paper mathematical defect evidenced by this proof.
-/
namespace Sparse
open scoped BigOperators
def neigh {n m : Nat} (adj : Fin n → List (Fin m)) (s : Finset (Fin n)) : Finset (Fin m) :=
  s.biUnion (fun i => (adj i).toFinset)
def Expands {n m : Nat} (adj : Fin n → List (Fin m)) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ m / 2 → 3*s.card ≤ 2*(neigh adj s).card

def lessPrice {m : Nat} (p : Fin m → Nat) (j k : Fin m) : Bool :=
  p j < p k || (p j == p k && j.val < k.val)

def pick {m : Nat} (p : Fin m → Nat) (js : List (Fin m)) : Option (Fin m) :=
  js.foldl (fun best j => match best with
    | none => some j
    | some k => if lessPrice p j k then some j else some k) none

structure Work (n m : Nat) where
  next : Nat
  carry : Option (Fin n)
  owner : Fin m → Option (Fin n)
  price : Fin m → Nat
  result : Fin n → Nat

def start (n m : Nat) : Work n m :=
  ⟨0, none, fun _ => none, fun _ => 0, fun _ => 0⟩
def finished {n m : Nat} (s : Work n m) : Prop := s.next = n ∧ s.carry = none

def tick {n m : Nat} (adj : Fin n → List (Fin m))
    (active : Finset (Fin n)) (s : Work n m) : Work n m :=
  match s.carry with
  | some i =>
    match pick s.price (adj i) with
    | none => s
    | some j => { s with
        carry := s.owner j
        owner := Function.update s.owner j (some i)
        price := Function.update s.price j (s.price j+1)
        result := Function.update s.result i j.val }
  | none =>
    if h : s.next < n then
      {s with next := s.next+1, carry := if (⟨s.next,h⟩ : Fin n) ∈ active
                                      then some ⟨s.next,h⟩ else none}
    else s

def run {n m : Nat} (adj : Fin n → List (Fin m)) (active : Finset (Fin n))
    (k : Nat) : Work n m :=
  Nat.rec (start n m) (fun _ s => tick adj active s) k

def outcome {n m : Nat} (adj : Fin n → List (Fin m)) (active : Finset (Fin n))
    (s : Work n m) : Prop :=
  ∃ assign : {i : Fin n // i ∈ active} → Fin m, Function.Injective assign ∧
    ∀ i, assign i ∈ adj i.val ∧ s.result i.val = (assign i).val

def adviceBase (n : Nat) := 3+n
def outputBase (n D : Nat) := adviceBase n + n*D
def priceBase (n D : Nat) := outputBase n D+n
def ownerBase (n m D : Nat) := priceBase n D+m+1

def initialNatMemory {n m : Nat} (D : Nat) (adj : Fin n → List (Fin m))
    (active : Finset (Fin n)) (address : Nat) : Nat :=
  match address with
  | 0 => n
  | 1 => m
  | 2 => D
  | a+3 =>
    if hi : a<n then if (⟨a,hi⟩ : Fin n) ∈ active then 1 else 0
    else
      let offset := a-n
      let i := offset/D
      let slot := offset%D
      if hi : i<n then
        match (adj ⟨i,hi⟩)[slot]? with
        | some j => j.val+1
        | none => 0
      else 0

abbrev Instr (R : Nat) := Fin 15 × Fin R × Fin R × Fin R × Nat
abbrev NatState (R : Nat) := Nat × (Fin R → Nat) × (Nat → Nat)
def natStep {R : Nat} (code : Array (Instr R)) : NatState R → NatState R := fun (pc,regs,mem) =>
  match code[pc]? with
  | none => (pc,regs,mem)
  | some (op,dst,src₁,src₂,imm) =>
    let x := regs src₁
    let y := regs src₂
    let set := fun v => (pc+1, Function.update regs dst v, mem)
    let br := fun target => (target,regs,mem)
    match op.val with
    | 0 => br code.size
    | 1 => set imm
    | 2 => set (mem x)
    | 3 => (pc+1,regs,Function.update mem x y)
    | 4 => set (x+y)
    | 5 => set (x-y)
    | 6 => set (0)
    | 7 => set (0)
    | 8 => set (Nat.xor x y)
    | 9 => set 0
    | 10 => set (x <<< y)
    | 11 => set (x >>> y)
    | 12 => br (if x=y then imm else pc+1)
    | 13 => br (if x<y then imm else pc+1)
    | _ => br imm

def natRun {R : Nat} (code : Array (Instr R)) (s : NatState R) (k : Nat) : NatState R :=
  Nat.rec s (fun _ st => natStep code st) k

def Fits {R : Nat} (B : Nat) (s : NatState R) : Prop :=
  (∀ r, s.2.1 r < B) ∧ (∀ a, a<B → s.2.2 a<B)
def SafeOp {R : Nat} (B : Nat) (code : Array (Instr R)) (s : NatState R) : Prop :=
  ∀ ins, code[s.1]? = some ins →
    let (op,_,sr₁,sr₂,imm) := ins
    let x := s.2.1 sr₁
    let y := s.2.1 sr₂
    (op.val ≤ 5 ∨ 12 ≤ op.val) ∧
    (op.val = 1 → imm<B) ∧
    (op.val = 4 → x+y<B) ∧
    (op.val = 5 → y≤x)
end Sparse
namespace SparseCount
open scoped BigOperators
open Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
def restriction (S : Finset α) (p : Equiv.Perm α) : S ↪ α :=
  { toFun := fun i => p i.val
    inj' := fun a b h => Subtype.ext (p.injective h) }

def fiberF (S : Finset α) (f : S ↪ α) : Finset (Equiv.Perm α) :=
  univ.filter fun p => restriction S p = f

theorem fiber_card (S : Finset α) (f g : S ↪ α) :
    (fiberF S f).card = (fiberF S g).card := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  apply Finset.card_bij' (fun a _ => a.trans p) (fun b _ => b.trans p.symm)
  case hi =>
    intro a ha
    have ha' := (mem_filter.mp ha).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply Function.Embedding.ext
    intro i
    change p (a i.val) = g i
    have hh := congrArg (fun v : S ↪ α => v i) ha'
    exact (congrArg p hh).trans (hp i)
  case hj =>
    intro b hb
    have hb' := (mem_filter.mp hb).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply Function.Embedding.ext
    intro i
    change p.symm (b i.val) = f i
    have hh := congrArg (fun v : S ↪ α => v i) hb'
    apply p.injective
    rw [p.apply_symm_apply, hp]
    exact hh
  case left_inv =>
    intro a _
    ext i
    simp
  case right_inv =>
    intro b _
    ext i
    simp

def Good (S T : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun p => ∀ a : S, p a.val ∈ T

def EmbGood (S T : Finset α) : Finset (S ↪ α) :=
  univ.filter fun f => ∀ a : S, f a ∈ T

theorem card_good_emb (S T : Finset α) :
    (EmbGood S T).card = T.card.descFactorial S.card := by
  classical
  let e : ↥(EmbGood S T) ≃ (S ↪ T) :=
    { toFun := fun f => {
        toFun := fun a => ⟨f.val a, (mem_filter.mp f.property).2 a⟩
        inj' := fun a b h => f.val.injective (congrArg Subtype.val h)}
      invFun := fun f =>
        ⟨f.trans (Function.Embedding.subtype (· ∈ T)), by
          apply mem_filter.mpr
          exact ⟨mem_univ _, fun a => (f a).property⟩⟩
      left_inv := by intro f; apply Subtype.ext; ext a; rfl
      right_inv := by intro f; ext a; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

theorem good_card_mul (S T : Finset α) :
    (Good S T).card * (Fintype.card α).descFactorial S.card =
      Fintype.card (Equiv.Perm α) * T.card.descFactorial S.card := by
  classical
  let c := (fiberF S (restriction S (Equiv.refl α))).card
  have hf (x : S ↪ α) : (fiberF S x).card = c := fiber_card _ _ _
  have htotal : Fintype.card (Equiv.Perm α) = ((Fintype.card α).descFactorial S.card)*c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (t := (univ : Finset (S ↪ α))) (f := restriction S) (fun _ _ => mem_univ _)]
    change (∑ x ∈ (univ : Finset (S ↪ α)), (fiberF S x).card) = _
    simp [hf, Fintype.card_embedding_eq]
  have hgood : (Good S T).card = (T.card.descFactorial S.card)*c := by
    have heq : Good S T = univ.filter (fun i => restriction S i ∈ EmbGood S T) := by
      ext i
      simp only [Good, EmbGood, mem_filter, mem_univ,true_and]
      rfl
    rw [heq, ← sum_card_fiberwise_eq_card_filter (univ : Finset (Equiv.Perm α)) (EmbGood S T) (restriction S)] 
    change (∑ x ∈ EmbGood S T, (fiberF S x).card) = _
    simp [hf, card_good_emb]
  rw [htotal,hgood]
  ring

theorem desc_le_ratio (m r s : Nat) (hr : r ≤ m) (hs : s ≤ m) :
    (r.descFactorial s : ℝ) ≤ ((r : ℝ)/m)^s * (m.descFactorial s : ℝ) := by
  by_cases hm : m=0
  · subst m; have : s=0 := Nat.eq_zero_of_le_zero hs; subst s; simp
  · rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← show (∏ _i ∈ range s, ((r:ℝ)/m)) = ((r:ℝ)/m)^s by simp [div_pow], ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      have hi' : i < m := lt_of_lt_of_le (mem_range.mp hi) hs
      have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hmi : (m-i:Nat) > 0 := Nat.sub_pos_of_lt hi'
      by_cases hir : i ≤ r
      · rw [Nat.cast_sub hir, Nat.cast_sub (Nat.le_of_lt hi')]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hm').2
        -- (r-i)*m ≤ r*(m-i).
        have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr
        have hi0 : 0≤(i:ℝ) := by positivity
        nlinarith
      · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ i),Nat.cast_zero]
        positivity


theorem good_bound (S T : Finset (Fin m)) (hm : 0 < m) :
    ((Good S T).card : ℝ) ≤ ((T.card : ℝ)/m)^S.card * Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  have hs : S.card ≤ m := by simpa using S.card_le_univ
  have hr : T.card ≤ m := by simpa using T.card_le_univ
  have hpos : 0 < (m.descFactorial S.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simp [Nat.descFactorial_eq_zero_iff_lt, not_lt.mpr hs])
  have hi := good_card_mul S T
  simp only [Fintype.card_fin] at hi
  have hiR : ((Good S T).card : ℝ) * (m.descFactorial S.card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * T.card.descFactorial S.card := by exact_mod_cast hi
  apply le_of_mul_le_mul_right _ hpos
  rw [hiR]
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (((T.card:ℝ)/m)^S.card * m.descFactorial S.card) :=
        mul_le_mul_of_nonneg_left (desc_le_ratio m T.card S.card hr hs) (by positivity)
    _ = _ := by ring

theorem choose_bound (N s : Nat) (hs : 0 < s) (h : s ≤ N) :
    (N.choose s : ℝ) ≤ (3*N / s)^s := by
  have h0 : (0:ℝ) < s := by exact_mod_cast hs
  have hn : (0:ℝ) ≤ N := by positivity
  calc
    (N.choose s:ℝ) ≤ ∑ i ∈ range (s+1), (N.choose i : ℝ) :=
      Finset.single_le_sum (f := fun i => (N.choose i : ℝ)) (fun i hi => by positivity) (by simp)
    _ ≤ (Real.exp 1 / s * N)^s := Real.sum_choose_le_exp_pow h
    _ ≤ (3*N/s)^s := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ h0.le
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hn

theorem constant_degree (q : Nat) (hq : 0 < q) :
    ∃ d : Nat, 0 < d ∧ ∀ m s : Nat, 0 < s → s ≤ m/2 →
      let r := 3*s/2
      (Nat.choose (q*m) s : ℝ) * Nat.choose m r * ((r:ℝ)/m)^(d*s) ≤ (1/3:ℝ)^s := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (x := (1:ℝ)/(648*q)) (y := (3:ℝ)/4)
    (by positivity) (by norm_num)
  refine ⟨k+3, by omega, ?_⟩
  intro m s hs hsm
  dsimp
  let r := 3*s/2
  have hr1 : s ≤ r := by dsimp [r]; omega
  have hr2 : r ≤ 2*s := by dsimp [r]; omega
  have hrm : r ≤ m := by dsimp [r]; omega
  have hr3 : 4*r ≤ 3*m := by dsimp [r]; omega
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrR : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hs hr1)
  have hsq : s ≤ q*m := by
    have : m ≤ q*m := Nat.le_mul_of_pos_left _ hq
    omega
  have hfirst : ((q*m).choose s:ℝ) ≤ (3*q*m/s)^s := by
    simpa [mul_assoc] using choose_bound (q*m) s hs hsq
  have hsecond : (m.choose r:ℝ) ≤ (3*m/s)^(2*s) := by
    refine (choose_bound m r (hs.trans_le hr1) hrm).trans ?_
    calc
      (3*(m:ℝ)/r)^r ≤ (3*m/s)^r := by
        apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_left (by positivity) hsR (by exact_mod_cast hr1)
      _ ≤ (3*m/s)^(2*s) := by
        apply pow_le_pow_right₀ _ hr2
        apply (le_div_iff₀ hsR).2
        have hh : (s:ℝ) ≤ 3*m := by exact_mod_cast (by omega : s ≤ 3*m)
        linarith
  have hbase : (r:ℝ)/m ≤ 3/4 := by
    apply (div_le_iff₀ hmR).2
    have h : (4:ℝ)*r ≤ 3*m := by exact_mod_cast hr3
    linarith
  have hbase2 : (r:ℝ)/m ≤ 2*s/m := by
    apply div_le_div_of_nonneg_right _ hmR.le
    exact_mod_cast hr2
  have hpow : ((r:ℝ)/m)^3 ≤ (2*s/m)^3 :=
    pow_le_pow_left₀ (by positivity) hbase2 _
  have hkpow : ((r:ℝ)/m)^k ≤ (3/4:ℝ)^k :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hconst : (216*q)*(3/4:ℝ)^k ≤ 1/3 := by
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < 648*q)).1 hk
    linarith
  change ((q*m).choose s:ℝ) * m.choose r * ((r:ℝ)/m)^((k+3)*s) ≤ _
  rw [pow_mul, pow_add, mul_pow]
  -- combine the bound using exponent s
  calc
    _ ≤ (3*q*m/s)^s * (3*m/s)^(2*s) * (((3/4:ℝ)^k)^s * ((2*s/m)^3)^s) := by
      gcongr
    _ = ((3*q*m/s) * (3*m/s)^2 * (3/4:ℝ)^k * (2*s/m)^3)^s := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; ring
    _ = ((216*q)*(3/4:ℝ)^k)^s := by
      congr 1
      field_simp
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hconst _
end
end SparseCount

namespace SparseCount
open Finset
open scoped BigOperators
noncomputable section

abbrev Advice (q m d : Nat) := Fin q × Fin d → Equiv.Perm (Fin m)

def slice {q m : Nat} (S : Finset (Fin q × Fin m)) (g : Fin q) : Finset (Fin m) :=
  univ.filter fun i => (g,i) ∈ S

theorem slice_sum {q m : Nat} (S : Finset (Fin q × Fin m)) :
    (∑ g : Fin q, (slice S g).card) = S.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro g _
  apply card_bij' (fun i _ => (g,i)) (fun p _ => p.2)
  case hi =>
    intro i hi
    simpa [slice] using hi
  case hj =>
    rintro ⟨a,b⟩ ha
    simp at ha
    simpa [slice, ← ha.2] using ha.1
  case left_inv => simp
  case right_inv =>
    rintro ⟨a,b⟩ ha
    simp at ha
    simp [ha.2]

def bad {q m d : Nat} (S : Finset (Fin q × Fin m)) (T : Finset (Fin m)) :
    Finset (Advice q m d) :=
  univ.filter fun p => ∀ g : Fin q × Fin d, p g ∈ Good (slice S g.1) T

theorem bad_card {q m d : Nat} (S : Finset (Fin q × Fin m)) (T : Finset (Fin m)) :
    (bad (d:=d) S T).card = ∏ g : Fin q × Fin d, (Good (slice S g.1) T).card := by
  classical
  rw [← Fintype.card_coe]
  let E : ↥(bad (d:=d) S T) ≃ ((g : Fin q × Fin d) → ↥(Good (slice S g.1) T)) :=
    { toFun := fun p g => ⟨p.val g, (mem_filter.mp p.property).2 g⟩
      invFun := fun p => ⟨fun g => (p g).val, mem_filter.mpr ⟨mem_univ _,fun g => (p g).property⟩⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro p; funext g; apply Subtype.ext; rfl }
  rw [Fintype.card_congr E, Fintype.card_pi]
  simp

theorem bad_bound {q m d : Nat} (hm : 0 < m)
    (S : Finset (Fin q × Fin m)) (T : Finset (Fin m)) :
    ((bad (d:=d) S T).card:ℝ) ≤ ((T.card:ℝ)/m)^(d*S.card) * Fintype.card (Advice q m d) := by
  classical
  rw [bad_card]
  push_cast
  calc
    _ ≤ ∏ g : Fin q × Fin d, ((T.card:ℝ)/m)^((slice S g.1).card) * (Fintype.card (Equiv.Perm (Fin m)):ℝ) := by
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun g _ => good_bound _ _ hm)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Fintype.sum_prod_type]
      have he : (∑ x : Fin q, ∑ y : Fin d, (slice S x).card) = d*S.card := by
        simp only [Finset.sum_const, card_univ,Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, slice_sum]
        rfl
      rw [he]
      push_cast [Fintype.card_pi]
      rfl

end
end SparseCount

namespace SparseCount
open Finset
open scoped BigOperators
noncomputable section

def badSize (q m d s : Nat) : Finset (Advice q m d) :=
  (univ.powersetCard s : Finset (Finset (Fin q × Fin m))).biUnion (fun S =>
    (univ.powersetCard (3*s/2) : Finset (Finset (Fin m))).biUnion (fun T => bad S T))

theorem badSize_bound {q m d s : Nat} (hm : 0 < m) :
    ((badSize q m d s).card : ℝ) ≤ (Nat.choose (q*m) s:ℝ) * Nat.choose m (3*s/2) *
      ((↑(3*s/2:Nat):ℝ)/m)^(d*s) * Fintype.card (Advice q m d) := by
  classical
  let r := 3*s/2
  let A : Finset (Finset (Fin q × Fin m)) := univ.powersetCard s
  let B : Finset (Finset (Fin m)) := univ.powersetCard r
  let u : ℝ := ((r:ℝ)/m)^(d*s) * Fintype.card (Advice q m d)
  change ((A.biUnion fun S => B.biUnion fun T => bad S T).card : ℝ) ≤ _
  calc
    _ ≤ ∑ S ∈ A, ((B.biUnion fun T => bad (d:=d) S T).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=A) (t:=fun S => B.biUnion fun T => bad (d:=d) S T))
    _ ≤ ∑ S ∈ A, ∑ T ∈ B, ((bad (d:=d) S T).card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      exact_mod_cast (Finset.card_biUnion_le (s:=B) (t:=fun T => bad (d:=d) S T))
    _ ≤ ∑ S ∈ A, ∑ T ∈ B, u := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      have hs : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have ht : T.card = r := (Finset.mem_powersetCard.mp hT).2
      simpa [hs, ht, u] using bad_bound (d:=d) hm S T
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, A,B, card_powersetCard, card_univ,
        Fintype.card_prod,Fintype.card_fin]
      dsimp [u,r]
      ring

theorem geometric_third (m : Nat) :
    (∑ s ∈ range m, (1/3:ℝ)^(s+1)) ≤ 1/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    calc
      _ = (1/3:ℝ) * (∑ s ∈ range m, (1/3:ℝ)^(s+1)) + 1/3 := by
        rw [Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [show i+1+1=(i+1)+1 by rfl, pow_succ']
        · norm_num
      _ ≤ _ := by linarith

theorem exists_advice (q : Nat) (hq : 0 < q) :
    ∃ d : Nat, 0 < d ∧ ∀ m : Nat, 0 < m → ∃ p : Advice q m d,
      ∀ S : Finset (Fin q × Fin m), 0 < S.card → S.card ≤ m/2 →
        ∀ T : Finset (Fin m), T.card = 3*S.card/2 →
          p ∉ bad S T := by
  classical
  obtain ⟨d,hd,hdp⟩ := constant_degree q hq
  refine ⟨d,hd,?_⟩
  intro m hm
  let A := Advice q m d
  let B : Finset A := (range (m/2)).biUnion (fun s => badSize q m d (s+1))
  have hp : 0 < (Fintype.card A : ℝ) := by
    haveI : Nonempty A := ⟨fun _ => Equiv.refl _⟩
    exact_mod_cast Fintype.card_pos
  have hsum : (B.card : ℝ) ≤ (1/2:ℝ) * Fintype.card A := by
    calc
      _ ≤ ∑ s ∈ range (m/2), ((badSize q m d (s+1)).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s:=range (m/2)) (t:=fun s => badSize q m d (s+1)))
      _ ≤ ∑ s ∈ range (m/2), (1/3:ℝ)^(s+1) * Fintype.card A := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' : s+1 ≤ m/2 := Nat.succ_le_of_lt (mem_range.mp hs)
        exact (badSize_bound (q:=q) (d:=d) (s:=s+1) hm).trans
          (mul_le_mul_of_nonneg_right (hdp m (s+1) (by omega) hs') (by positivity))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geometric_third _) (by positivity)
  have hlt : B.card < (univ : Finset A).card := by
    simp only [card_univ]
    exact_mod_cast (show (B.card:ℝ) < Fintype.card A by linarith)
  obtain ⟨p,hp1,hp2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨p,?_⟩
  intro S hs hs' T hT hpbad
  apply hp2
  apply Finset.mem_biUnion.mpr
  refine ⟨S.card-1, mem_range.mpr (by omega), ?_⟩
  have hcard : S.card-1+1 = S.card := by omega
  rw [hcard]
  apply mem_biUnion.mpr
  refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  apply mem_biUnion.mpr
  exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩, hpbad⟩

end
end SparseCount

namespace SparseCount
open Finset
open scoped BigOperators
noncomputable section

def adjOn {q m d : Nat} (p : Advice q m d) (i : Fin q × Fin m) :=
  (univ.image (fun k : Fin d => p (i.1,k) i.2)).toList

def neighOn {q m d : Nat} (p : Advice q m d) (S : Finset (Fin q × Fin m)) : Finset (Fin m) :=
  S.biUnion fun i => (adjOn p i).toFinset

theorem adj_left {q m d : Nat} (p : Advice q m d) (i : Fin q × Fin m) :
    (adjOn p i).Nodup ∧ (adjOn p i).length ≤ d := by
  unfold adjOn
  refine ⟨nodup_toList _, ?_⟩
  rw [length_toList]
  exact (card_image_le).trans (by simp)

theorem adj_right {q m d : Nat} (p : Advice q m d) (j : Fin m) :
    (univ.filter (fun i : Fin q × Fin m => j ∈ adjOn p i)).card ≤ q*d := by
  classical
  let f := fun g : Fin q × Fin d => (g.1,(p g).symm j)
  have hsub : (univ.filter (fun i : Fin q × Fin m => j ∈ adjOn p i)) ⊆ univ.image f := by
    rintro ⟨g,i⟩ hi
    simp [adjOn] at hi
    obtain ⟨k,hk⟩ := hi
    apply mem_image.mpr
    refine ⟨(g,k), mem_univ _, ?_⟩
    simp [f, ← hk]
  calc
    _ ≤ (univ.image f).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin q × Fin d)).card := card_image_le
    _ = q*d := by simp

theorem expandOn {q m d : Nat} (p : Advice q m d)
  (hp : ∀ S : Finset (Fin q × Fin m), 0 < S.card → S.card ≤ m/2 →
      ∀ T : Finset (Fin m), T.card = 3*S.card/2 → p ∉ bad S T)
  (S : Finset (Fin q × Fin m)) (hs : S.card ≤ m/2) :
    3*S.card ≤ 2*(neighOn p S).card := by
  classical
  by_contra h
  have hs0 : 0 < S.card := by omega
  have h1 : (neighOn p S).card ≤ 3*S.card/2 := by omega
  have h2 : 3*S.card/2 ≤ (univ : Finset (Fin m)).card := by simp; omega
  obtain ⟨T,hTsub,_,hT⟩ := exists_subsuperset_card_eq (subset_univ (neighOn p S)) h1 h2
  apply hp S hs0 hs T hT
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rintro ⟨g,k⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro a
  apply hTsub
  apply mem_biUnion.mpr
  refine ⟨(g,a.val),by simpa [slice] using a.property,?_⟩
  simp [adjOn]

theorem expander (q : Nat) (hq : 0<q) :
    ∃ D E : Nat, 0<D ∧ ∀ n m : Nat, n≤q*m → ∃ adj : Fin n → List (Fin m),
      (∀ i, (adj i).Nodup ∧ (adj i).length≤D) ∧
      (∀ j, (Finset.filter (fun i : Fin n => j ∈ adj i) Finset.univ).card≤E) ∧ Sparse.Expands adj := by
  classical
  obtain ⟨d,hd,H⟩ := exists_advice q hq
  refine ⟨d,q*d,hd,?_⟩
  intro n m hn
  by_cases hm : m=0
  · have hn0 : n=0 := by simpa [hm] using hn
    subst m
    subst n
    refine ⟨fun i => i.elim0, ?_, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro j; exact j.elim0
    · intro s hs; omega
  obtain ⟨p,hp⟩ := H m (Nat.pos_of_ne_zero hm)
  let e : Fin n ↪ Fin q × Fin m := (Fin.castLEEmb hn).trans finProdFinEquiv.symm.toEmbedding
  let adj := fun i : Fin n => adjOn p (e i)
  refine ⟨adj, fun i => adj_left p _, ?_, ?_⟩
  · intro j
    let A : Finset (Fin n) := univ.filter fun i => j ∈ adj i
    change A.card ≤ q*d
    rw [← card_image_of_injective A e.injective]
    apply (card_le_card ?_).trans (adj_right p j)
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    simpa [A,adj] using hx
  · intro S hs
    have hcard := card_image_of_injective S e.injective
    have hex := expandOn p hp (S.image e) (by simpa [hcard] using hs)
    have heq : neighOn p (S.image e) = Sparse.neigh adj S := by
      ext j
      simp [neighOn,Sparse.neigh,adj]
    rw [heq,hcard] at hex
    exact hex
end
end SparseCount

#print axioms SparseCount.fiber_card
#print axioms SparseCount.good_card_mul
#print axioms SparseCount.good_bound
#print axioms SparseCount.constant_degree
#print axioms SparseCount.bad_bound
#print axioms SparseCount.badSize_bound
#print axioms SparseCount.exists_advice
#print axioms SparseCount.expander


namespace SparsePrice
open Sparse
open scoped BigOperators
variable {n m : Nat}

def goodPick (p : Fin m → Nat) (js : List (Fin m)) (o : Option (Fin m)) : Prop :=
  match o with
  | none => js = []
  | some j => j ∈ js ∧ ∀ k ∈ js, p j ≤ p k

theorem pick_fold (p : Fin m → Nat) (js seen : List (Fin m)) (o : Option (Fin m))
    (h : goodPick p seen o) :
    goodPick p (seen ++ js) (js.foldl (fun best j => match best with
    | none => some j
    | some k => if lessPrice p j k then some j else some k) o) := by
  induction js generalizing seen o with
  | nil => simpa using h
  | cons a js ih =>
    simp only [List.foldl_cons]
    have heq : seen ++ a :: js = (seen ++ [a]) ++ js := by simp [List.append_assoc]
    rw [heq]
    apply ih
    cases o with
    | none =>
      simp [goodPick] at h
      subst seen
      simp [goodPick]
    | some j =>
      change j ∈ seen ∧ ∀ k ∈ seen, p j ≤ p k at h
      change goodPick p (seen ++ [a]) (if lessPrice p a j then some a else some j)
      split
      next ht =>
        change a ∈ seen ++ [a] ∧ ∀ k ∈ seen ++ [a], p a ≤ p k
        refine ⟨by simp, ?_⟩
        intro k hk
        have hp : p a ≤ p j := by
          simp [lessPrice] at ht
          omega
        rcases List.mem_append.mp hk with hk | hk
        · exact hp.trans (h.2 k hk)
        · have eq : k = a := by simpa using hk
          subst k
          exact le_rfl
      next hf =>
        change j ∈ seen ++ [a] ∧ ∀ k ∈ seen ++ [a], p j ≤ p k
        refine ⟨List.mem_append_left _ h.1, ?_⟩
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact h.2 k hk
        · have eq : k = a := by simpa using hk
          subst k
          simp [lessPrice] at hf
          omega

theorem pick_spec (p : Fin m → Nat) (js : List (Fin m)) :
    goodPick p js (pick p js) := by
  simpa [pick] using pick_fold p js [] none (by simp [goodPick])

theorem nonempty_adj (adj : Fin n → List (Fin m)) (h : Expands adj)
    (act : Finset (Fin n)) (ha : act.card ≤ m / 2) {i} (hi : i ∈ act) :
    adj i ≠ [] := by
  have hs : ({i} : Finset (Fin n)).card ≤ m / 2 :=
    (Finset.card_le_card (Finset.singleton_subset_iff.mpr hi)).trans ha
  have e := h {i} hs
  intro hn
  simp [neigh, hn] at e

structure Inv (adj : Fin n → List (Fin m)) (act : Finset (Fin n)) (s : Work n m) : Prop where
  next_le : s.next ≤ n
  processed : ∀ i, i ∈ act ∧ i.val < s.next ↔ s.carry = some i ∨ ∃ j, s.owner j = some i
  carry_free : ∀ i, s.carry = some i → ∀ j, s.owner j ≠ some i
  distinct : ∀ j k i, s.owner j = some i → s.owner k = some i → j = k
  assigned : ∀ j i, s.owner j = some i → j ∈ adj i ∧ s.result i = j.val
  priced : ∀ j, 0 < s.price j ↔ ∃ i, s.owner j = some i
  cheapest : ∀ j i, s.owner j = some i → ∀ k ∈ adj i, s.price j ≤ s.price k + 1

theorem inv_start (adj : Fin n → List (Fin m)) (act : Finset (Fin n)) :
    Inv adj act (start n m) := by
  constructor <;> simp [start]

theorem inv_tick (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m / 2)
    {s : Work n m} (h : Inv adj act s) : Inv adj act (tick adj act s) := by
  classical
  cases hc : s.carry with
  | none =>
    by_cases hn : s.next < n
    · let i : Fin n := ⟨s.next, hn⟩
      have hi : i.val = s.next := rfl
      by_cases hm : i ∈ act
      · have H : tick adj act s = {s with next := s.next+1, carry := some i} := by
          simp [tick, hc, hn, i, hm]
        rw [H]
        constructor
        · exact hn
        · intro k
          change k ∈ act ∧ k.val < s.next+1 ↔ some i = some k ∨ ∃ j, s.owner j = some k
          have h0 := h.processed k
          rw [hc] at h0
          simp at h0
          constructor
          · rintro ⟨hk, hlt⟩
            by_cases hl : k.val < s.next
            · exact Or.inr (h0.mp ⟨hk,hl⟩)
            · left
              congr
              apply Fin.ext
              omega
          · rintro (hk | hk)
            · have ik : i = k := Option.some.inj hk
              subst k
              exact ⟨hm, by omega⟩
            · have hx := h0.mpr hk
              exact ⟨hx.1, Nat.lt.step hx.2⟩
        · intro k hk j hj
          have ik : i = k := Option.some.inj hk
          subst k
          have := (h.processed i).mpr (Or.inr ⟨j,hj⟩)
          omega
        · exact h.distinct
        · exact h.assigned
        · exact h.priced
        · exact h.cheapest
      · have H : tick adj act s = {s with next := s.next+1, carry := none} := by
          simp [tick, hc, hn, i, hm]
        rw [H]
        constructor
        · exact hn
        · intro k
          change k ∈ act ∧ k.val < s.next+1 ↔ none = some k ∨ ∃ j, s.owner j = some k
          have h0 := h.processed k
          rw [hc] at h0
          simp at h0 ⊢
          constructor
          · rintro ⟨hk,hlt⟩
            apply h0.mp
            refine ⟨hk, ?_⟩
            by_contra! hz
            have ki : k = i := Fin.ext (by omega)
            subst k
            exact hm hk
          · intro hk
            have hx := h0.mpr hk
            exact ⟨hx.1, Nat.le_of_lt hx.2⟩
        · simp
        · exact h.distinct
        · exact h.assigned
        · exact h.priced
        · exact h.cheapest
    · have H : tick adj act s = s := by simp [tick,hc,hn]
      rwa [H]
  | some i =>
    have hi : i ∈ act := ((h.processed i).mpr (Or.inl hc)).1
    have hne := nonempty_adj adj he act ha hi
    have hp := pick_spec s.price (adj i)
    cases hj : pick s.price (adj i) with
    | none => exact False.elim (hne (by simpa [hj,goodPick] using hp))
    | some j =>
      have hp' : j ∈ adj i ∧ ∀ k ∈ adj i, s.price j ≤ s.price k := by
        simpa [hj,goodPick] using hp
      have H : tick adj act s = {s with
          carry := s.owner j
          owner := Function.update s.owner j (some i)
          price := Function.update s.price j (s.price j+1)
          result := Function.update s.result i j.val} := by
        simp [tick,hc,hj]
      rw [H]
      have hu : ∀ k, s.owner k ≠ some i := h.carry_free i hc
      have hp_mono (k : Fin m) : s.price k ≤ Function.update s.price j (s.price j+1) k := by
        by_cases hk : k=j <;> simp [hk, Function.update]
      constructor
      · exact h.next_le
      · intro k
        change k ∈ act ∧ k.val < s.next ↔ s.owner j = some k ∨
          ∃ l, Function.update s.owner j (some i) l = some k
        rw [h.processed k]
        constructor
        · rintro (hk | ⟨l,hl⟩)
          · right
            refine ⟨j, ?_⟩
            rw [Function.update_self]
            exact hc.symm.trans hk
          · by_cases hlj : l=j
            · left
              rwa [← hlj]
            · right
              exact ⟨l, by simpa [Function.update_of_ne hlj] using hl⟩
        · rintro (hk | ⟨l,hl⟩)
          · exact Or.inr ⟨j,hk⟩
          · by_cases hlj : l=j
            · subst l
              left
              simpa using hc.trans (by simpa using hl)
            · right
              exact ⟨l, by simpa [Function.update_of_ne hlj] using hl⟩
      · intro k hk l hl
        change s.owner j = some k at hk
        change Function.update s.owner j (some i) l = some k at hl
        by_cases hlj : l=j
        · subst l
          have ik : i = k := Option.some.inj (by simpa using hl)
          subst k
          exact hu j hk
        · rw [Function.update_of_ne hlj] at hl
          exact hlj (h.distinct l j k hl hk)
      · intro l k t hl hk
        change Function.update s.owner j (some i) l = some t at hl
        change Function.update s.owner j (some i) k = some t at hk
        by_cases hlj : l=j <;> by_cases hkj : k=j
        · exact hlj.trans hkj.symm
        · subst l
          have it : i=t := Option.some.inj (by simpa using hl)
          subst t
          rw [Function.update_of_ne hkj] at hk
          exact False.elim (hu k hk)
        · subst k
          have it : i=t := Option.some.inj (by simpa using hk)
          subst t
          rw [Function.update_of_ne hlj] at hl
          exact False.elim (hu l hl)
        · rw [Function.update_of_ne hlj] at hl
          rw [Function.update_of_ne hkj] at hk
          exact h.distinct l k t hl hk
      · intro l k hl
        change Function.update s.owner j (some i) l = some k at hl
        change l ∈ adj k ∧ Function.update s.result i j.val k = l.val
        by_cases hlj : l=j
        · subst l
          have ik : i=k := Option.some.inj (by simpa using hl)
          subst k
          exact ⟨hp'.1, Function.update_self ..⟩
        · rw [Function.update_of_ne hlj] at hl
          have hki : k ≠ i := by
            intro hk
            subst k
            exact hu l hl
          simpa [Function.update_of_ne hki] using h.assigned l k hl
      · intro l
        change 0 < Function.update s.price j (s.price j+1) l ↔
          ∃ k, Function.update s.owner j (some i) l = some k
        by_cases hlj : l=j
        · simp [hlj]
        · simpa [Function.update_of_ne hlj] using h.priced l
      · intro l t hl k hk
        change Function.update s.owner j (some i) l = some t at hl
        change Function.update s.price j (s.price j+1) l ≤
          Function.update s.price j (s.price j+1) k + 1
        by_cases hlj : l=j
        · subst l
          have it : i=t := Option.some.inj (by simpa using hl)
          subst t
          rw [Function.update_self]
          have hh := hp'.2 k hk
          have hm := hp_mono k
          omega
        · rw [Function.update_of_ne hlj] at hl ⊢
          have := h.cheapest l t hl k hk
          have := hp_mono k
          omega

theorem inv_run (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m / 2) (k : Nat) :
    Inv adj act (run adj act k) := by
  induction k with
  | zero => exact inv_start adj act
  | succ k ih => exact inv_tick adj act he ha ih

end SparsePrice

namespace SparsePrice
open Sparse
open scoped BigOperators
variable {n m : Nat}

def high (p : Fin m → Nat) (a : Nat) : Finset (Fin m) :=
  Finset.univ.filter fun j => a ≤ p j

theorem layers (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m / 2)
    {s : Work n m} (h : Inv adj act s) (l : Nat) :
    3*(high s.price (l+1)).card ≤ 2*(high s.price l).card := by
  classical
  let A := high s.price (l+1)
  let B := high s.price l
  let own (j : Fin m) (hj : j ∈ A) : Fin n :=
    Classical.choose ((h.priced j).mp (by
      have h' : l+1 ≤ s.price j := (Finset.mem_filter.mp hj).2
      omega))
  have ho (j : Fin m) (hj : j ∈ A) : s.owner j = some (own j hj) :=
    Classical.choose_spec ((h.priced j).mp (by
      have h' : l+1 ≤ s.price j := (Finset.mem_filter.mp hj).2
      omega))
  let S := A.attach.image fun j => own j.val j.property
  have hca : S.card = A.card := by
    unfold S
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro i j hij
    apply Subtype.ext
    change own i.val i.property = own j.val j.property at hij
    exact h.distinct _ _ _ (ho i.val i.property) (by rw [hij]; exact ho j.val j.property)
  have hsub : S ⊆ act := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hi
    rw [← hj']
    exact ((h.processed _).mpr (Or.inr ⟨j.val, ho j.val j.property⟩)).1
  have hb : neigh adj S ⊆ B := by
    intro k hk
    obtain ⟨i, hi, hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hi
    rw [← hj'] at hk
    have hmin := h.cheapest j.val (own j.val j.property) (ho j.val j.property) k (by simpa using hk)
    have hprice : l+1 ≤ s.price j.val := (Finset.mem_filter.mp j.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hs := he S ((Finset.card_le_card hsub).trans ha)
  have hbs := Finset.card_le_card hb
  change 3*A.card ≤ 2*B.card
  omega

theorem layerSum_bound (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m / 2) {s : Work n m}
    (h : Inv adj act s) (t : Nat) :
    (∑ j ∈ Finset.range t, (high s.price (j+1)).card) + 2*(high s.price t).card ≤ 2*m := by
  induction t with
  | zero => simp [high]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have ht := layers adj act he ha h t
    omega

theorem count_price (p : Nat) (t : Nat) (h : p≤t) :
    (∑ j ∈ Finset.range t, if j+1 ≤ p then 1 else 0 : Nat) = p := by
  induction t with
  | zero =>
    have hp : p=0 := by omega
    simp [hp]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases ht : p≤t
    · rw [ih ht, if_neg (by omega)]
      simp
    · have hp : p=t+1 := by omega
      subst p
      have h' : ∀ j ∈ Finset.range t, (if j+1 ≤ t+1 then 1 else 0 : Nat) = 1 := by
        intro j hj
        rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
      rw [Finset.sum_congr rfl h', if_pos (by omega)]
      simp

def potential (s : Work n m) : Nat := ∑ j, s.price j

theorem sum_layers (p : Fin m → Nat) (t : Nat) (ht : ∀ j, p j≤t) :
    ∑ a ∈ Finset.range t, (high p (a+1)).card = ∑ j, p j := by
  classical
  have heq (a : Nat) : (high p (a+1)).card =
      ∑ j : Fin m, if a+1 ≤ p j then 1 else 0 := by
    simp [high]
  simp_rw [heq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact count_price (p j) t (ht j)

theorem bounded_potential (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m/2) {s : Work n m}
    (h : Inv adj act s) : potential s ≤ 2*m := by
  have hle : ∀ j, s.price j ≤ potential s := by
    intro j
    exact Finset.single_le_sum (f := s.price) (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
  have hs := layerSum_bound adj act he ha h (potential s)
  rw [sum_layers s.price _ hle] at hs
  unfold potential at *
  omega

theorem update_sum (p : Fin m → Nat) (j : Fin m) :
    ∑ k, Function.update p j (p j + 1) k = (∑ k, p k) + 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ p (Finset.mem_univ j)]
  rw [Function.update_self]
  rw [Finset.sum_congr rfl (fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)]
  omega

theorem tick_fixed (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    {s : Work n m} (h : finished s) : tick adj act s = s := by
  rcases h with ⟨hn,hc⟩
  simp [tick,hn,hc]

theorem tick_progress (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m/2)
    {s : Work n m} (h : Inv adj act s) (hn : ¬ finished s) :
    (tick adj act s).next + potential (tick adj act s) = s.next + potential s + 1 := by
  classical
  cases hc : s.carry with
  | none =>
    have hn' : s.next < n := by
      have := h.next_le
      by_contra! hz
      apply hn
      exact ⟨by omega,hc⟩
    simp [tick,hc,hn',potential]
    omega
  | some i =>
    have hne := nonempty_adj adj he act ha ((h.processed i).mpr (Or.inl hc)).1
    have hp := pick_spec s.price (adj i)
    cases hj : pick s.price (adj i) with
    | none => exact False.elim (hne (by simpa [hj,goodPick] using hp))
    | some j =>
      simp [tick,hc,hj,potential,update_sum]
      omega

theorem run_succ (adj : Fin n → List (Fin m)) (act : Finset (Fin n)) (k : Nat) :
    run adj act (k+1) = tick adj act (run adj act k) := rfl

theorem run_measure_or_done (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m/2) (k : Nat) :
    finished (run adj act k) ∨
      (run adj act k).next + potential (run adj act k) = k := by
  induction k with
  | zero => right; simp [run,start,potential]
  | succ k ih =>
    rw [run_succ]
    rcases ih with hd | hm
    · exact Or.inl (by rwa [tick_fixed adj act hd])
    · by_cases hd : finished (run adj act k)
      · exact Or.inl (by rwa [tick_fixed adj act hd])
      · right
        rw [tick_progress adj act he ha (inv_run adj act he ha k) hd, hm]

theorem finish_outcome (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    {s : Work n m} (h : Inv adj act s) (hd : finished s) :
    outcome adj act s := by
  classical
  have ex (i : {i : Fin n // i ∈ act}) : ∃ j, s.owner j = some i.val := by
    have hh := (h.processed i.val).mp ⟨i.property, by rw [hd.1]; exact i.val.isLt⟩
    simpa [hd.2] using hh
  let assign : {i : Fin n // i ∈ act} → Fin m := fun i => Classical.choose (ex i)
  have hassign (i : {i : Fin n // i ∈ act}) : s.owner (assign i) = some i.val :=
    Classical.choose_spec (ex i)
  exact ⟨assign, fun i j hij => Subtype.ext (Option.some.inj ((hassign i).symm.trans
    (by rw [hij]; exact hassign j))), fun i => h.assigned _ _ (hassign i)⟩

theorem run_bound (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m/2) (k : Nat) :
    (run adj act k).next ≤ n ∧ ∀ j, (run adj act k).price j ≤ 3*m := by
  have h := inv_run adj act he ha k
  refine ⟨h.next_le,fun j => ?_⟩
  have hp := bounded_potential adj act he ha h
  have hj : (run adj act k).price j ≤ potential (run adj act k) :=
    Finset.single_le_sum (f := (run adj act k).price) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

theorem run_complete (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (he : Expands adj) (ha : act.card ≤ m/2) :
    finished (run adj act (n+3*m+1)) ∧ outcome adj act (run adj act (n+3*m+1)) := by
  have h := inv_run adj act he ha (n+3*m+1)
  have hp := bounded_potential adj act he ha h
  have hn := h.next_le
  have hd : finished (run adj act (n+3*m+1)) := by
    rcases run_measure_or_done adj act he ha (n+3*m+1) with hd | hm
    · exact hd
    · omega
  exact ⟨hd,finish_outcome adj act h hd⟩

#print axioms pick_spec
#print axioms inv_run
#print axioms bounded_potential
#print axioms run_bound
#print axioms run_complete
end SparsePrice

namespace SparsePrice
open Sparse
variable {n m : Nat}

def PriceLE (p : Fin m → Nat) (j k : Fin m) : Prop :=
  p j < p k ∨ (p j = p k ∧ j.val ≤ k.val)

theorem priceLE_refl (p : Fin m → Nat) (j : Fin m) : PriceLE p j j := by
  right; exact ⟨rfl, le_rfl⟩

theorem priceLE_trans {p : Fin m → Nat} {i j k : Fin m}
    (h1 : PriceLE p i j) (h2 : PriceLE p j k) : PriceLE p i k := by
  simp only [PriceLE] at *
  rcases h1 with h | ⟨h,h'⟩ <;> rcases h2 with h2 | ⟨h2,h2'⟩ <;> omega

def goodTie (p : Fin m → Nat) (js : List (Fin m)) (o : Option (Fin m)) : Prop :=
  match o with
  | none => js = []
  | some j => j ∈ js ∧ ∀ k ∈ js, PriceLE p j k

theorem tie_fold (p : Fin m → Nat) (js seen : List (Fin m)) (o : Option (Fin m))
    (h : goodTie p seen o) :
    goodTie p (seen ++ js) (js.foldl (fun best j => match best with
    | none => some j
    | some k => if lessPrice p j k then some j else some k) o) := by
  induction js generalizing seen o with
  | nil => simpa using h
  | cons a js ih =>
    simp only [List.foldl_cons]
    have heq : seen ++ a :: js = (seen ++ [a]) ++ js := by simp [List.append_assoc]
    rw [heq]
    apply ih
    cases o with
    | none =>
      simp [goodTie] at h
      subst seen
      simp [goodTie,priceLE_refl]
    | some j =>
      change j ∈ seen ∧ ∀ k ∈ seen, PriceLE p j k at h
      change goodTie p (seen ++ [a]) (if lessPrice p a j then some a else some j)
      split
      next ht =>
        change a ∈ seen ++ [a] ∧ ∀ k ∈ seen ++ [a], PriceLE p a k
        refine ⟨by simp, ?_⟩
        intro k hk
        have hp : PriceLE p a j := by
          simp [lessPrice] at ht
          unfold PriceLE
          omega
        rcases List.mem_append.mp hk with hk | hk
        · exact priceLE_trans hp (h.2 k hk)
        · have eq : k=a := by simpa using hk
          subst k
          exact priceLE_refl _ _
      next hf =>
        change j ∈ seen ++ [a] ∧ ∀ k ∈ seen ++ [a], PriceLE p j k
        refine ⟨List.mem_append_left _ h.1, ?_⟩
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact h.2 k hk
        · have eq : k=a := by simpa using hk
          subst k
          simp [lessPrice] at hf
          unfold PriceLE
          omega

theorem pick_tie_spec (p : Fin m → Nat) (js : List (Fin m)) :
    goodTie p js (pick p js) := by
  simpa [pick] using tie_fold p js [] none (by simp [goodTie])

theorem tick_price_mono (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (s : Work n m) (k : Fin m) :
    s.price k ≤ (tick adj act s).price k := by
  classical
  cases hc : s.carry with
  | none =>
    by_cases h : s.next < n <;> simp [tick,hc,h]
  | some i =>
    cases hj : pick s.price (adj i) with
    | none => simp [tick,hc,hj]
    | some j =>
      simp only [tick,hc,hj]
      by_cases hkj : k=j <;> simp [hkj,Function.update]

theorem run_price_mono (adj : Fin n → List (Fin m)) (act : Finset (Fin n))
    (i j : Nat) (h : i ≤ j) (k : Fin m) :
    (run adj act i).price k ≤ (run adj act j).price k := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (tick_price_mono adj act _ k)

#print axioms pick_tie_spec
#print axioms run_price_mono
end SparsePrice


namespace SparseRam
open Sparse
abbrev Reg := Fin 20
abbrev Regs := Reg → Nat
abbrev Mem := Nat → Nat
abbrev State := Sparse.NatState 20

def code : Array (Sparse.Instr 20) := #[
  (1, 1, 0, 0, 1),
  (2, 2, 0, 0, 0),
  (2, 3, 1, 0, 0),
  (1, 19, 0, 0, 2),
  (2, 4, 19, 0, 0),
  (1, 19, 0, 0, 3),
  (4, 5, 2, 19, 0),
  (4, 6, 5, 0, 0),
  (4, 13, 4, 0, 0),
  (12, 0, 13, 0, 13),
  (4, 6, 6, 2, 0),
  (5, 13, 13, 1, 0),
  (14, 0, 0, 0, 9),
  (4, 7, 6, 2, 0),
  (4, 8, 7, 3, 0),
  (4, 8, 8, 1, 0),
  (14, 0, 0, 0, 17),
  (12, 0, 10, 0, 56),
  (5, 11, 10, 1, 0),
  (4, 12, 5, 0, 0),
  (4, 13, 4, 0, 0),
  (12, 0, 13, 0, 25),
  (4, 12, 12, 11, 0),
  (5, 13, 13, 1, 0),
  (14, 0, 0, 0, 21),
  (4, 13, 4, 0, 0),
  (1, 14, 0, 0, 0),
  (1, 15, 0, 0, 0),
  (12, 0, 13, 0, 43),
  (2, 16, 12, 0, 0),
  (12, 0, 16, 0, 40),
  (4, 18, 7, 16, 0),
  (2, 17, 18, 0, 0),
  (12, 0, 14, 0, 38),
  (13, 0, 17, 15, 38),
  (13, 0, 15, 17, 40),
  (13, 0, 16, 14, 38),
  (14, 0, 0, 0, 40),
  (4, 14, 16, 0, 0),
  (4, 15, 17, 0, 0),
  (4, 12, 12, 1, 0),
  (5, 13, 13, 1, 0),
  (14, 0, 0, 0, 28),
  (12, 0, 14, 0, 17),
  (4, 18, 8, 14, 0),
  (2, 10, 18, 0, 0),
  (4, 19, 11, 1, 0),
  (3, 0, 18, 19, 0),
  (4, 18, 7, 14, 0),
  (2, 19, 18, 0, 0),
  (4, 19, 19, 1, 0),
  (3, 0, 18, 19, 0),
  (4, 18, 6, 11, 0),
  (5, 19, 14, 1, 0),
  (3, 0, 18, 19, 0),
  (14, 0, 0, 0, 17),
  (12, 0, 9, 2, 64),
  (1, 19, 0, 0, 3),
  (4, 18, 19, 9, 0),
  (2, 17, 18, 0, 0),
  (4, 9, 9, 1, 0),
  (12, 0, 17, 0, 17),
  (4, 10, 9, 0, 0),
  (14, 0, 0, 0, 17),
  (0, 0, 0, 0, 0)]
def initPC : Nat := 0
def init_mulPC : Nat := 9
def init_postPC : Nat := 13
def mainPC : Nat := 17
def mul_iPC : Nat := 21
def scan_initPC : Nat := 25
def scanPC : Nat := 28
def choosePC : Nat := 38
def skipPC : Nat := 40
def scan_endPC : Nat := 43
def nextPC : Nat := 56
def haltPC : Nat := 64

theorem codeSize : code.size = 65 := by decide
theorem natRun_add (s : State) (j k : Nat) :
    Sparse.natRun code s (j+k) = Sparse.natRun code (Sparse.natRun code s j) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ]; exact congrArg (Sparse.natStep code) ih

theorem initMulZero (r : Regs) (mem : Mem) (hz : r 0 = 0) (hc : r 13 = 0) :
    Sparse.natRun code (init_mulPC,r,mem) 1 = (init_postPC,r,mem) := by
  simp [Sparse.natRun, Sparse.natStep, code, init_mulPC, init_postPC, hz, hc]

theorem initMulSucc (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1)
    (hc : 0 < r 13) :
    Sparse.natRun code (init_mulPC,r,mem) 4 =
    (init_mulPC, Function.update (Function.update r 6 (r 6 + r 2)) 13 (r 13 - 1), mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (init_mulPC,r,mem)))) = _
  simp [Sparse.natStep, code, init_mulPC, hz, ho, Nat.ne_of_gt hc]

theorem initPrefix (r : Regs) (mem : Mem) (hz : r 0 = 0) :
    Sparse.natRun code (initPC,r,mem) 9 = (init_mulPC, Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update r 1 1) 2 (mem 0)) 3 (mem 1)) 19 2) 4 (mem 2)) 19 3) 5 (mem 0 + 3)) 6 (mem 0 + 3)) 13 (mem 2), mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem)))))))))) = _
  simp [Sparse.natStep, code, initPC, init_mulPC, hz]

theorem initPost (r : Regs) (mem : Mem) (ho : r 1 = 1) :
    Sparse.natRun code (init_postPC,r,mem) 4 = (mainPC, Function.update (Function.update (Function.update r 7 (r 6+r 2)) 8 (r 6+r 2+r 3)) 8 (r 6+r 2+r 3+1), mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((init_postPC,r,mem))))) = _
  simp [Sparse.natStep, code, init_postPC, mainPC, ho]

theorem mainChoose (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 10) :
    Sparse.natRun code (mainPC,r,mem) 4 = (mul_iPC, Function.update (Function.update (Function.update r 11 (r 10-1)) 12 (r 5)) 13 (r 4),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((mainPC,r,mem))))) = _
  simp [Sparse.natStep, code, mainPC, mul_iPC, hz,ho,Nat.ne_of_gt hc]

theorem iMulZero (r : Regs) (mem : Mem) (hz : r 0 = 0) (hc : r 13 = 0) :
    Sparse.natRun code (mul_iPC,r,mem) 1 = (scan_initPC,r,mem) := by
  change Sparse.natStep code ((mul_iPC,r,mem)) = _
  simp [Sparse.natStep, code,mul_iPC,scan_initPC,hz,hc]

theorem iMulSucc (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) :
    Sparse.natRun code (mul_iPC,r,mem) 4 = (mul_iPC, Function.update (Function.update r 12 (r 12+r 11)) 13 (r 13-1),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((mul_iPC,r,mem))))) = _
  simp [Sparse.natStep, code,mul_iPC,hz,ho,Nat.ne_of_gt hc]

theorem scanInit (r : Regs) (mem : Mem) (hz : r 0 = 0) :
    Sparse.natRun code (scan_initPC,r,mem) 3 = (scanPC, Function.update (Function.update (Function.update r 13 (r 4)) 14 0) 15 0,mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_initPC,r,mem)))) = _
  simp [Sparse.natStep, code,scan_initPC,scanPC,hz]

theorem scanDone (r : Regs) (mem : Mem) (hz : r 0 = 0) (hc : r 13 = 0) :
    Sparse.natRun code (scanPC,r,mem) 1 = (scan_endPC,r,mem) := by
  change Sparse.natStep code ((scanPC,r,mem)) = _
  simp [Sparse.natStep, code,scanPC,scan_endPC,hz,hc]

theorem mainNext (r : Regs) (mem : Mem) (hz : r 0 = 0) (hc : r 10 = 0) :
    Sparse.natRun code (mainPC,r,mem) 1 = (nextPC,r,mem) := by
  change Sparse.natStep code ((mainPC,r,mem)) = _
  simp [Sparse.natStep, code,mainPC,nextPC,hz,hc]

theorem nextHalt (r : Regs) (mem : Mem) (hn : r 9 = r 2) :
    Sparse.natRun code (nextPC,r,mem) 2 = (code.size,r,mem) := by
  change Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))) = _
  simp [Sparse.natStep, code,nextPC,codeSize,hn]

theorem nextInactive (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hn : r 9 ≠ r 2) (ha : mem (3 + r 9) = 0) :
    Sparse.natRun code (nextPC,r,mem) 6 = (mainPC, Function.update (Function.update (Function.update (Function.update r 19 3) 18 (3+r 9)) 17 0) 9 (r 9+1),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))))) = _
  simp [Sparse.natStep, code,nextPC,mainPC,hz,ho,hn,ha]

theorem nextActive (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hn : r 9 ≠ r 2) (ha : mem (3+r 9) ≠ 0) :
    Sparse.natRun code (nextPC,r,mem) 8 = (mainPC, Function.update (Function.update (Function.update (Function.update (Function.update r 19 3) 18 (3+r 9)) 17 (mem (3+r 9))) 9 (r 9+1)) 10 (r 9+1),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))))))) = _
  simp [Sparse.natStep, code,nextPC,mainPC,hz,ho,hn,ha]

def Adv (r : Regs) : Regs := Function.update (Function.update r 12 (r 12+1)) 13 (r 13-1)
def ldCand (r : Regs) (mem : Mem) : Regs := Function.update r 16 (mem (r 12))
def ldPrice (r : Regs) (mem : Mem) : Regs :=
  Function.update (Function.update (ldCand r mem) 18 (r 7 + mem (r 12)))
    17 (mem (r 7 + mem (r 12)))
def setBest (r : Regs) : Regs :=
  Function.update (Function.update r 14 (r 16)) 15 (r 17)

theorem scanSkipZero (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) = 0) :
    Sparse.natRun code (scanPC,r,mem) 6 = (scanPC,Adv (ldCand r mem),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,Adv,ldCand]

theorem scanChooseEmpty (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) ≠ 0) (hb : r 14 = 0) :
    Sparse.natRun code (scanPC,r,mem) 11 = (scanPC,Adv (setBest (ldPrice r mem)),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,Adv,ldCand,ldPrice,setBest]

theorem scanChooseCheap (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) ≠ 0) (hb : r 14 ≠ 0) (hp : mem (r 7 + mem (r 12)) < r 15) :
    Sparse.natRun code (scanPC,r,mem) 12 = (scanPC,Adv (setBest (ldPrice r mem)),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Adv,ldCand,ldPrice,setBest]

theorem scanExpensive (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) ≠ 0) (hb : r 14 ≠ 0) (hp : r 15 < mem (r 7 + mem (r 12))) :
    Sparse.natRun code (scanPC,r,mem) 11 = (scanPC,Adv (ldPrice r mem),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp),Adv,ldCand,ldPrice]

theorem scanTieSmaller (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) ≠ 0) (hb : r 14 ≠ 0) (hp : mem (r 7 + mem (r 12)) = r 15) (ht : mem (r 12) < r 14) :
    Sparse.natRun code (scanPC,r,mem) 14 = (scanPC,Adv (setBest (ldPrice r mem)),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht,Adv,ldCand,ldPrice,setBest]

theorem scanTieLarger (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hc : 0 < r 13) (hm : mem (r 12) ≠ 0) (hb : r 14 ≠ 0) (hp : mem (r 7 + mem (r 12)) = r 15) (ht : r 14 ≤ mem (r 12)) :
    Sparse.natRun code (scanPC,r,mem) 13 = (scanPC,Adv (ldPrice r mem),mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))))) = _
  simp [Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht,Adv,ldCand,ldPrice]

def newMem (r : Regs) (mem : Mem) :=
  let m₁ := Function.update mem (r 8 + r 14) (r 11+1)
  let m₂ := Function.update m₁ (r 7 + r 14) (m₁ (r 7 + r 14)+1)
  Function.update m₂ (r 6 + r 11) (r 14-1)

def newRegs (r : Regs) (mem : Mem) :=
  let r₁ := Function.update (Function.update r 18 (r 8+r 14)) 10 (mem (r 8+r 14))
  let r₂ := Function.update r₁ 19 (r 11+1)
  let r₃ := Function.update r₂ 18 (r 7+r 14)
  let r₄ := Function.update r₃ 19 (Function.update mem (r 8+r 14) (r 11+1) (r 7+r 14))
  let r₅ := Function.update r₄ 19 ((r₄ 19)+1)
  let r₆ := Function.update r₅ 18 (r 6+r 11)
  Function.update r₆ 19 (r 14-1)

theorem writeBack (r : Regs) (mem : Mem) (hz : r 0 = 0) (ho : r 1 = 1) (hb : r 14 ≠ 0) :
    Sparse.natRun code (scan_endPC,r,mem) 13 = (mainPC,newRegs r mem,newMem r mem) := by
  change Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))))))))))) = _
  simp [Sparse.natStep, code,scan_endPC,mainPC,hz,ho,hb,newRegs,newMem]


theorem initMul (c : Nat) (r : Regs) (mem : Mem)
    (hz : r 0 = 0) (ho : r 1 = 1) (hc : r 13 = c) :
    Sparse.natRun code (init_mulPC,r,mem) (4*c+1) =
      (init_postPC, Function.update (Function.update r 6 (r 6+r 2*c)) 13 0,mem) := by
  induction c generalizing r with
  | zero =>
    rw [show 4*0+1=1 by decide, initMulZero r mem hz hc]
    congr 1
    ext x
    simp only [Function.update_apply, Nat.mul_zero, Nat.add_zero]
    split <;> simp_all
    all_goals rfl
  | succ c ih =>
    have hpos : 0 < r 13 := by omega
    let r' : Regs := Function.update (Function.update r 6 (r 6+r 2)) 13 (r 13-1)
    have h0 : r' 0 = 0 := by simp [r', hz]
    have h1 : r' 1 = 1 := by simp [r', ho]
    have h13 : r' 13 = c := by simp [r',hc]
    rw [show 4*(c+1)+1 = 4+(4*c+1) by omega, natRun_add, initMulSucc r mem hz ho hpos]
    change Sparse.natRun code (init_mulPC,r',mem) (4*c+1) = _
    rw [ih r' h0 h1 h13]
    congr 1
    ext x
    simp only [Function.update_apply, r']
    by_cases hx : x = 13
    · simp [hx]
    by_cases hd : x = 6
    · simp [hd, hx, Nat.mul_succ]
      omega
    · simp [hx,hd]
    all_goals rfl

theorem iMul (c : Nat) (r : Regs) (mem : Mem)
    (hz : r 0 = 0) (ho : r 1 = 1) (hc : r 13 = c) :
    Sparse.natRun code (mul_iPC,r,mem) (4*c+1) =
      (scan_initPC, Function.update (Function.update r 12 (r 12+r 11*c)) 13 0,mem) := by
  induction c generalizing r with
  | zero =>
    rw [show 4*0+1=1 by decide, iMulZero r mem hz hc]
    congr 1
    ext x
    simp only [Function.update_apply, Nat.mul_zero, Nat.add_zero]
    split <;> simp_all
    all_goals rfl
  | succ c ih =>
    have hpos : 0 < r 13 := by omega
    let r' : Regs := Function.update (Function.update r 12 (r 12+r 11)) 13 (r 13-1)
    have h0 : r' 0 = 0 := by simp [r', hz]
    have h1 : r' 1 = 1 := by simp [r', ho]
    have h13 : r' 13 = c := by simp [r',hc]
    rw [show 4*(c+1)+1 = 4+(4*c+1) by omega, natRun_add, iMulSucc r mem hz ho hpos]
    change Sparse.natRun code (mul_iPC,r',mem) (4*c+1) = _
    rw [ih r' h0 h1 h13]
    congr 1
    ext x
    simp only [Function.update_apply, r']
    by_cases hx : x = 13
    · simp [hx]
    by_cases hd : x = 12
    · simp [hd, hx, Nat.mul_succ]
      omega
    · simp [hx,hd]
    all_goals rfl

def encode {n : Nat} (o : Option (Fin n)) : Nat :=
  match o with | none => 0 | some i => i.val+1

theorem encode_none {n} : encode (none : Option (Fin n)) = 0 := rfl
theorem encode_some {n} (i : Fin n) : encode (some i) = i.val+1 := rfl

theorem initial_headers {n m D : Nat} (a : Fin n → List (Fin m)) (active : Finset (Fin n)) :
  initialNatMemory D a active 0 = n ∧
  initialNatMemory D a active 1 = m ∧
  initialNatMemory D a active 2 = D := by exact ⟨rfl,rfl,rfl⟩

theorem initial_flag {n m D : Nat} (a : Fin n → List (Fin m)) (active : Finset (Fin n))
    (i : Fin n) :
    initialNatMemory D a active (3+i.val) = if i ∈ active then 1 else 0 := by
  rw [show 3+i.val = i.val+3 by omega]
  simp [initialNatMemory,i.isLt]

theorem initial_advice {n m D : Nat} (a : Fin n → List (Fin m)) (active : Finset (Fin n))
    (hD : 0 < D) (i : Fin n) (k : Nat) (hk : k < D) :
    initialNatMemory D a active (adviceBase n+i.val*D+k) = encode ((a i)[k]?) := by
  rw [show adviceBase n + i.val*D+k = (n+i.val*D+k)+3 by simp [adviceBase]; omega]
  have hh : ¬ n+i.val*D+k < n := by omega
  have hdiv : (n+i.val*D+k-n)/D = i.val := by
    rw [show n+i.val*D+k-n = D*i.val+k by rw [Nat.mul_comm D i.val]; omega,
      Nat.mul_add_div hD, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (n+i.val*D+k-n)%D = k := by
    rw [show n+i.val*D+k-n = D*i.val+k by rw [Nat.mul_comm D i.val]; omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp [initialNatMemory,hh,hdiv,hmod,i.isLt,encode]
  split <;> simp_all

theorem initial_after {n m D : Nat} (a : Fin n → List (Fin m)) (active : Finset (Fin n))
    (hD : 0 < D) (x : Nat) (hx : outputBase n D ≤ x) :
    initialNatMemory D a active x = 0 := by
  obtain ⟨b,rfl⟩ : ∃ b, x=b+3 := ⟨x-3,by unfold outputBase adviceBase at hx; omega⟩
  have hh : ¬ b < n := by unfold outputBase adviceBase at hx; omega
  have hh' : ¬ (b-n)/D < n := by
    intro h
    have := (Nat.div_lt_iff_lt_mul hD).1 h
    unfold outputBase adviceBase at hx
    omega
  simp [initialNatMemory,hh,hh']

theorem initial_value_bound {n m D : Nat} (a : Fin n → List (Fin m)) (active : Finset (Fin n))
    (B : Nat) (hn : n<B) (hm : m<B) (hD : D<B) (h1 : 1<B) :
    ∀ x, initialNatMemory D a active x < B := by
  intro x
  cases x with
  | zero => exact hn
  | succ x =>
    cases x with
    | zero => exact hm
    | succ x =>
      cases x with
      | zero => exact hD
      | succ x =>
        simp only [initialNatMemory]
        split
        · split <;> omega
        · split
          · split <;> omega
          · omega

def scanR (r : Regs) (mem : Mem) : Regs :=
  let c := mem (r 12)
  let p := mem (r 7+c)
  Adv (if c=0 then ldCand r mem
    else if r 14=0 ∨ p<r 15 ∨ (p=r 15 ∧ c<r 14)
      then setBest (ldPrice r mem) else ldPrice r mem)

theorem scanStep (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1)
    (hcnt : 0 < r 13) :
    ∃ t ≤ 14, Sparse.natRun code (scanPC,r,mem) t = (scanPC,scanR r mem,mem) := by
  by_cases hc : mem (r 12)=0
  · exact ⟨6, by decide, by simpa [scanR,hc] using scanSkipZero r mem hz ho hcnt hc⟩
  by_cases hb : r 14=0
  · exact ⟨11, by decide, by simpa [scanR,hc,hb] using scanChooseEmpty r mem hz ho hcnt hc hb⟩
  rcases lt_trichotomy (mem (r 7+mem (r 12))) (r 15) with hp | hp | hp
  · exact ⟨12, by decide, by simpa [scanR,hc,hb,hp] using scanChooseCheap r mem hz ho hcnt hc hb hp⟩
  · by_cases ht : mem (r 12) < r 14
    · exact ⟨14, by decide, by simpa [scanR,hc,hb,hp,ht] using scanTieSmaller r mem hz ho hcnt hc hb hp ht⟩
    · exact ⟨13, by decide, by simpa [scanR,hc,hb,hp,ht] using scanTieLarger r mem hz ho hcnt hc hb hp (Nat.le_of_not_lt ht)⟩
  · exact ⟨11, by decide, by simpa [scanR,hc,hb,Nat.not_lt_of_ge (Nat.le_of_lt hp),Nat.ne_of_gt hp] using scanExpensive r mem hz ho hcnt hc hb hp⟩

def stable (r r' : Regs) : Prop := ∀ q, q.val < 12 → r' q = r q
theorem stable_trans {r r' r'' : Regs} (h : stable r r') (h' : stable r' r'') : stable r r'' := by
  intro q hq
  rw [h' q hq, h q hq]

theorem scanR_stable (r : Regs) (mem : Mem) : stable r (scanR r mem) := by
  intro q hq
  have h12 : q ≠ 12 := by intro h; rw [h] at hq; simp at hq
  have h13 : q ≠ 13 := by intro h; rw [h] at hq; simp at hq
  have h14 : q ≠ 14 := by intro h; rw [h] at hq; simp at hq
  have h15 : q ≠ 15 := by intro h; rw [h] at hq; simp at hq
  have h16 : q ≠ 16 := by intro h; rw [h] at hq; simp at hq
  have h17 : q ≠ 17 := by intro h; rw [h] at hq; simp at hq
  have h18 : q ≠ 18 := by intro h; rw [h] at hq; simp at hq
  unfold scanR
  split
  · simp [Adv, ldCand, Function.update_apply,h12,h13,h16]
  · split <;> simp [Adv,ldCand,ldPrice,setBest,Function.update_apply,h12,h13,h14,h15,h16,h17,h18]

theorem scanR_ptr (r : Regs) (mem : Mem) : scanR r mem 12 = r 12+1 := by
  unfold scanR
  split
  · simp [Adv,ldCand]
  · split <;> simp [Adv,ldCand,ldPrice,setBest]

theorem scanR_count (r : Regs) (mem : Mem) : scanR r mem 13 = r 13-1 := by
  unfold scanR
  split
  · simp [Adv,ldCand]
  · split <;> simp [Adv,ldCand,ldPrice,setBest]

def updatePick {m : Nat} (p : Fin m → Nat) (best cand : Option (Fin m)) : Option (Fin m) :=
  match cand with
  | none => best
  | some j => match best with
    | none => some j
    | some k => if Sparse.lessPrice p j k then some j else some k

theorem scanR_pick {m : Nat} (p : Fin m → Nat) (r : Regs) (mem : Mem)
    (best cand : Option (Fin m))
    (hb : r 14=encode best)
    (hbp : ∀ j, best=some j → r 15=p j)
    (hc : mem (r 12)=encode cand)
    (hp : ∀ j, mem (r 7+(j.val+1))=p j) :
    scanR r mem 14 = encode (updatePick p best cand) ∧
    (∀ j, updatePick p best cand = some j → scanR r mem 15=p j) := by
  cases cand with
  | none =>
    simp only [encode] at hc
    simpa [scanR,hc,Adv,ldCand,updatePick,hb] using hbp
  | some c =>
    simp only [encode] at hc
    have hcn : mem (r 12) ≠ 0 := by omega
    cases best with
    | none => simp [scanR,hc,hb,encode,Adv,setBest,ldPrice,ldCand,updatePick,hp]
    | some b =>
      have hbp' : r 15=p b := hbp b rfl
      have hbn : r 14 ≠ 0 := by simp [hb,encode]
      have hkey : (mem (r 7+mem (r 12)) < r 15 ∨
          mem (r 7+mem (r 12)) = r 15 ∧ mem (r 12) < r 14) ↔
          Sparse.lessPrice p c b = true := by
        simp [hc,hb,encode,hp,hbp',Sparse.lessPrice]
      by_cases h : Sparse.lessPrice p c b = true
      · have h' := hkey.mpr h
        unfold scanR
        rw [if_neg hcn, if_pos (Or.inr h')]
        simp [updatePick,h,Adv,setBest,ldPrice,ldCand,hc,hp,encode]
      · have h' := fun h₁ => h (hkey.mp h₁)
        unfold scanR
        rw [if_neg hcn, if_neg (not_or.mpr ⟨hbn,h'⟩)]
        simp [updatePick,h,Adv,ldPrice,ldCand,hb,hbp',encode]

theorem scanLoop {m : Nat} (p : Fin m → Nat) (D : Nat) (l : List (Fin m))
    (hlen : l.length ≤ D) (r : Regs) (mem : Mem) (best : Option (Fin m))
    (hz : r 0=0) (ho : r 1=1) (hcnt : r 13=D)
    (hb : r 14=encode best)
    (hbp : ∀ j, best=some j → r 15=p j)
    (hm : ∀ k, k<D → mem (r 12+k)=encode l[k]?)
    (hp : ∀ j, mem (r 7+(j.val+1))=p j) :
    ∃ t ≤ 14*D+1, ∃ r' : Regs,
      Sparse.natRun code (scanPC,r,mem) t = (scan_endPC,r',mem) ∧
      stable r r' ∧
      r' 14 = encode (l.foldl (fun b j => updatePick p b (some j)) best) ∧
      (∀ j, l.foldl (fun b j => updatePick p b (some j)) best = some j → r' 15=p j) := by
  induction D generalizing l r best with
  | zero =>
    have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨1,by omega,r,scanDone r mem hz hcnt,fun _ _ => rfl,hb,hbp⟩
  | succ D ih =>
    have hpos : 0<r 13 := by omega
    have hc : mem (r 12)=encode l[0]? := by simpa using hm 0 (by omega)
    obtain ⟨t,ht,hstep⟩ := scanStep r mem hz ho hpos
    let rr := scanR r mem
    let bb := updatePick p best l[0]?
    have hs := scanR_stable r mem
    have h0 : rr 0=0 := (hs 0 (by decide)).trans hz
    have h1 : rr 1=1 := (hs 1 (by decide)).trans ho
    have hc' : rr 13=D := by change scanR r mem 13=D; rw [scanR_count,hcnt]; simp
    have hptr : rr 12=r 12+1 := scanR_ptr r mem
    obtain ⟨hb',hbp'⟩ := scanR_pick p r mem best l[0]? hb hbp hc hp
    have hp' : ∀ j : Fin m, mem (rr 7+(j.val+1))=p j := by intro j; change mem (scanR r mem 7 + (j.val+1)) = p j; rw [hs 7 (by decide)]; exact hp j
    have hlt : l.tail.length≤D := by simp; omega
    have hm' : ∀ k, k<D → mem (rr 12+k)=encode l.tail[k]? := by
      intro k hk
      rw [hptr,show r 12+1+k = r 12+(k+1) by omega,hm (k+1) (by omega)]
      cases l <;> rfl
    obtain ⟨u,hu,r',hr',hs',hb'',hbp''⟩ :=
      ih l.tail hlt rr bb h0 h1 hc' hb' hbp' hm' hp'
    have hfold : l.tail.foldl (fun b j => updatePick p b (some j)) bb =
        l.foldl (fun b j => updatePick p b (some j)) best := by
      cases l <;> rfl
    refine ⟨t+u,by omega,r',?_,stable_trans hs hs',?_,?_⟩
    · rw [natRun_add,hstep]; exact hr'
    · rwa [hfold] at hb''
    · rwa [hfold] at hbp''

theorem pick_eq_fold {m : Nat} (p : Fin m → Nat) (l : List (Fin m)) :
    Sparse.pick p l = l.foldl (fun b j => updatePick p b (some j)) none := by
  rfl

def RRel {n m : Nat} (D : Nat) (r : Regs) (s : Work n m) : Prop :=
  r 0=0 ∧ r 1=1 ∧ r 2=n ∧ r 3=m ∧ r 4=D ∧
  r 5=adviceBase n ∧ r 6=outputBase n D ∧ r 7=priceBase n D ∧
  r 8=ownerBase n m D ∧ r 9=s.next ∧ r 10=encode s.carry

def MRel {n m : Nat} (D : Nat) (a : Fin n → List (Fin m))
    (active : Finset (Fin n)) (mem : Mem) (s : Work n m) : Prop :=
  (∀ x, x<outputBase n D → mem x=initialNatMemory D a active x) ∧
  (∀ i : Fin n, mem (outputBase n D+i.val) = s.result i) ∧
  (∀ j : Fin m, mem (priceBase n D+(j.val+1)) = s.price j) ∧
  (∀ j : Fin m, mem (ownerBase n m D+(j.val+1)) = encode (s.owner j))

theorem initial_mem_rel {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) : MRel D a act (initialNatMemory D a act) (start n m) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i; apply initial_after a act hD; omega
  · intro j; apply initial_after a act hD; unfold priceBase; omega
  · intro j; change initialNatMemory D a act (ownerBase n m D+(j.val+1))=0
    apply initial_after a act hD; unfold ownerBase priceBase; omega

theorem initial_main {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) :
    ∃ r : Regs, Sparse.natRun code (0, fun _=>0, initialNatMemory D a act) (4*D+14)
       = (mainPC,r,initialNatMemory D a act) ∧ RRel D r (start n m) := by
  let mem := initialNatMemory D a act
  let r : Regs := fun _ => 0
  let r₁ : Regs := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update r 1 1)
      2 n) 3 m) 19 2) 4 D) 19 3) 5 (n+3)) 6 (n+3)) 13 D
  let r₂ : Regs := Function.update (Function.update r₁ 6 (r₁ 6+r₁ 2*D)) 13 0
  let r₃ : Regs := Function.update (Function.update (Function.update r₂ 7 (r₂ 6+r₂ 2)) 8
      (r₂ 6+r₂ 2+r₂ 3)) 8 (r₂ 6+r₂ 2+r₂ 3+1)
  have h₁ : Sparse.natRun code (0,r,mem) 9 = (init_mulPC,r₁,mem) := by
    change Sparse.natRun code (initPC,r,mem) 9 = _
    rw [initPrefix r mem (by rfl)]
    rcases initial_headers (D:=D) a act with ⟨h0,h1,h2⟩
    simp [r₁,mem,h0,h1,h2]
  have h₂ : Sparse.natRun code (init_mulPC,r₁,mem) (4*D+1) = (init_postPC,r₂,mem) :=
    initMul D r₁ mem (by simp [r₁,r]) (by simp [r₁,r]) (by simp [r₁])
  have h₃ : Sparse.natRun code (init_postPC,r₂,mem) 4 = (mainPC,r₃,mem) :=
    initPost r₂ mem (by simp [r₂,r₁,r])
  refine ⟨r₃, ?_, ?_⟩
  · change Sparse.natRun code (0,r,mem) (4*D+14) = _
    rw [show 4*D+14=9+((4*D+1)+4) by omega,natRun_add,h₁,natRun_add,h₂,h₃]
  · simp [RRel, r₃,r₂,r₁,r,adviceBase,outputBase,priceBase,ownerBase,start,encode,
      Nat.add_comm, Nat.add_left_comm,Nat.add_assoc]

theorem initialMemFlag {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} (h : MRel D a act mem s) (i : Fin n) :
    mem (3+i.val) = if i∈act then 1 else 0 := by
  rw [h.1 _ (by unfold outputBase adviceBase; have := i.isLt; omega)]
  exact initial_flag a act i

theorem memAdvice {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} (h : MRel D a act mem s) (hD : 0<D) (i : Fin n)
    (k : Nat) (hk : k<D) :
    mem (adviceBase n+i.val*D+k)=encode (a i)[k]? := by
  rw [h.1 _ (by
    unfold outputBase
    have hi : (i.val+1)*D ≤ n*D := Nat.mul_le_mul_right D (by have := i.isLt; omega)
    rw [Nat.add_mul] at hi
    omega)]
  exact initial_advice a act hD i k hk

theorem choice_prefix {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} {r : Regs} (hr : RRel D r s) (hm : MRel D a act mem s)
    (i : Fin n) (hc : s.carry=some i) (hD : 0<D) (hlen : (a i).length≤D) :
    ∃ t≤18*D+9, ∃ r' : Regs,
      Sparse.natRun code (mainPC,r,mem) t=(scan_endPC,r',mem) ∧
      (∀ q, q.val<11 → r' q=r q) ∧
      r' 11=i.val ∧ r' 14=encode (Sparse.pick s.price (a i)) ∧
      (∀ j, Sparse.pick s.price (a i)=some j → r' 15=s.price j) := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hc'⟩
  have hcarry : r 10=i.val+1 := by simp [hc',hc,encode]
  let r₁ : Regs := Function.update (Function.update (Function.update r 11 (r 10-1)) 12 (r 5)) 13 (r 4)
  let r₂ : Regs := Function.update (Function.update r₁ 12 (r₁ 12+r₁ 11*D)) 13 0
  let r₃ : Regs := Function.update (Function.update (Function.update r₂ 13 (r₂ 4)) 14 0) 15 0
  have hA : Sparse.natRun code (mainPC,r,mem) 4=(mul_iPC,r₁,mem) :=
    mainChoose r mem h0 h1 (by omega)
  have hB : Sparse.natRun code (mul_iPC,r₁,mem) (4*D+1)=(scan_initPC,r₂,mem) :=
    iMul D r₁ mem (by simp [r₁,h0]) (by simp [r₁,h1]) (by simp [r₁,h4])
  have hC : Sparse.natRun code (scan_initPC,r₂,mem) 3=(scanPC,r₃,mem) :=
    scanInit r₂ mem (by simp [r₂,r₁,h0])
  have hptr : r₃ 12=adviceBase n+i.val*D := by simp [r₃,r₂,r₁,hcarry,h5]
  have hprice : ∀ j : Fin m, mem (r₃ 7+(j.val+1))=s.price j := by
    intro j
    have hq : r₃ 7=priceBase n D := by simp [r₃,r₂,r₁,h7]
    rw [hq]; exact hm.2.2.1 j
  have hinput : ∀ k, k<D → mem (r₃ 12+k)=encode (a i)[k]? := by
    intro k hk; rw [hptr]; exact memAdvice hm hD i k hk
  obtain ⟨u,hu,rr,hU,hs,hb',hbp⟩ := scanLoop s.price D (a i) hlen r₃ mem none
    (by simp [r₃,r₂,r₁,h0]) (by simp [r₃,r₂,r₁,h1]) (by simp [r₃,r₂,r₁,h4])
    (by simp [r₃,encode]) (by simp) hinput hprice
  refine ⟨4+((4*D+1)+(3+u)),by omega,rr,?_,?_,?_,?_,?_⟩
  · rw [natRun_add,hA,natRun_add,hB,natRun_add,hC]; exact hU
  · intro q hq
    rw [hs q (by omega)]
    simp only [r₃,r₂,r₁,Function.update_apply]
    have h11 : q≠11 := by intro h; rw [h] at hq; simp at hq
    have h12 : q≠12 := by intro h; rw [h] at hq; simp at hq
    have h13 : q≠13 := by intro h; rw [h] at hq; simp at hq
    have h14 : q≠14 := by intro h; rw [h] at hq; simp at hq
    have h15 : q≠15 := by intro h; rw [h] at hq; simp at hq
    simp [h11,h12,h13,h14,h15]
  · rw [hs 11 (by decide)]
    simp [r₃,r₂,r₁,hcarry]
  · simpa [pick_eq_fold] using hb'
  · simpa [pick_eq_fold] using hbp

theorem pick_nonempty {m : Nat} (p : Fin m → Nat) (l : List (Fin m)) (hn : l ≠ []) :
    ∃ j, pick p l=some j := by
  have persist (l : List (Fin m)) (j : Fin m) :
      ∃ k, l.foldl (fun b j' => updatePick p b (some j')) (some j)=some k := by
    induction l generalizing j with
    | nil => exact ⟨j,rfl⟩
    | cons j' l ih =>
      simp only [List.foldl_cons, updatePick]
      split
      · exact ih j'
      · exact ih j
  cases l with
  | nil => contradiction
  | cons j l => rw [pick_eq_fold]; exact persist l j

theorem writeback_rel {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} {r : Regs} (hr : RRel D r s) (hm : MRel D a act mem s)
    (i : Fin n) (j : Fin m) (hc : s.carry=some i) (hp : pick s.price (a i)=some j)
    (hi : r 11=i.val) (hj : r 14=j.val+1) :
    RRel D (newRegs r mem) (tick a act s) ∧
      MRel D a act (newMem r mem) (tick a act s) := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  have howner := hm.2.2.2 j
  have hprice := hm.2.2.1 j
  have hPO : priceBase n D+(j.val+1) ≠ ownerBase n m D+(j.val+1) := by unfold ownerBase; omega
  have hOP := Ne.symm hPO
  have hPO' : priceBase n D ≠ ownerBase n m D := by unfold ownerBase; omega
  have hOP' := Ne.symm hPO'
  have hiLt := i.isLt
  have hjLt := j.isLt
  rw [show tick a act s = { s with carry := s.owner j, owner := Function.update s.owner j (some i), price := Function.update s.price j (s.price j+1), result := Function.update s.result i j.val } by
       simp [tick,hc,hp]]
  constructor
  · simp [RRel,newRegs,hi,hj,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,howner,encode]
  · rcases hm with ⟨hmem,hres,hprices,howners⟩
    have hMemEq : newMem r mem = Function.update
        (Function.update
          (Function.update mem (ownerBase n m D+(j.val+1)) (i.val+1))
          (priceBase n D+(j.val+1)) (s.price j+1))
        (outputBase n D+i.val) j.val := by
      simp [newMem,hi,hj,h6,h7,h8,hprice,Function.update_apply,hPO,hPO']
    rw [hMemEq]
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      have hO : x≠ownerBase n m D+(j.val+1) := by unfold ownerBase priceBase; omega
      have hP : x≠priceBase n D+(j.val+1) := by unfold priceBase; omega
      have hX : x≠outputBase n D+i.val := by omega
      simp [Function.update_apply,hO,hP,hX,hmem x hx]
    · intro ii
      have hii := ii.isLt
      have hO : outputBase n D+ii.val ≠ ownerBase n m D+(j.val+1) := by unfold ownerBase priceBase; omega
      have hP : outputBase n D+ii.val ≠ priceBase n D+(j.val+1) := by unfold priceBase; omega
      by_cases heq : ii=i
      · subst ii; simp
      · have heq' : outputBase n D+ii.val ≠ outputBase n D+i.val := by
          intro h; apply heq; apply Fin.ext; omega
        have hval : ii.val ≠ i.val := fun h => heq (Fin.ext h)
        simp [Function.update_apply,hO,hP,heq',heq,hval,hres]
    · intro jj
      have hjj := jj.isLt
      have hO : priceBase n D+(jj.val+1) ≠ ownerBase n m D+(j.val+1) := by unfold ownerBase; omega
      have hX : priceBase n D+(jj.val+1) ≠ outputBase n D+i.val := by unfold priceBase; omega
      by_cases heq : jj=j
      · subst jj; simp [Function.update_apply,hX]
      · have heq' : priceBase n D+(jj.val+1) ≠ priceBase n D+(j.val+1) := by
          intro h; apply heq; apply Fin.ext; omega
        have hval : jj.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [Function.update_apply,hO,hX,heq',heq,hval,hprices]
    · intro jj
      have hjj := jj.isLt
      have hP : ownerBase n m D+(jj.val+1) ≠ priceBase n D+(j.val+1) := by unfold ownerBase; omega
      have hX : ownerBase n m D+(jj.val+1) ≠ outputBase n D+i.val := by unfold ownerBase priceBase; omega
      by_cases heq : jj=j
      · subst jj; simp [Function.update_apply,hP,hX,hOP',encode]
      · have heq' : ownerBase n m D+(jj.val+1) ≠ ownerBase n m D+(j.val+1) := by
          intro h; apply heq; apply Fin.ext; omega
        have hval : jj.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [Function.update_apply,hP,hX,heq',heq,hval,howners]

theorem main_tick {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} {r : Regs}
    (hr : RRel D r s) (hm : MRel D a act mem s) (hD : 0<D)
    (hlen : ∀ i, (a i).length≤D) (hcarry : ∀ i, s.carry=some i → a i ≠ [])
    (hnext : s.next≤n) :
    ∃ t≤18*D+22, ∃ r' : Regs, ∃ mem' : Mem,
      Sparse.natRun code (mainPC,r,mem) t=(mainPC,r',mem') ∧
      RRel D r' (tick a act s) ∧ MRel D a act mem' (tick a act s) := by
  cases hc : s.carry with
  | none =>
    rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    have h10' : r 10=0 := by simp [h10,hc,encode]
    by_cases hn : s.next=n
    · have htick : tick a act s=s := by simp [tick,hc,hn]
      rw [htick]
      exact ⟨0,by omega,r,mem,rfl,⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,hm⟩
    · have hlt : s.next<n := by omega
      have hne : r 9 ≠ r 2 := by rw [h9,h2]; exact hn
      have hflag : mem (3+r 9) = if (⟨s.next,hlt⟩ : Fin n) ∈ act then 1 else 0 := by
        rw [h9]; exact initialMemFlag hm (⟨s.next,hlt⟩ : Fin n)
      by_cases ha : (⟨s.next,hlt⟩ : Fin n) ∈ act
      · have hmem : mem (3+r 9) ≠ 0 := by simp [ha] at hflag; omega
        let rr := Function.update (Function.update (Function.update (Function.update (Function.update r 19 3)
          18 (3+r 9)) 17 (mem (3+r 9))) 9 (r 9+1)) 10 (r 9+1)
        refine ⟨9,by omega,rr,mem,?_,?_,?_⟩
        · rw [show 9=1+8 by decide,natRun_add,mainNext r mem h0 h10']
          exact nextActive r mem h0 h1 hne hmem
        · simp [rr,RRel,tick,hc,hlt,ha,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,encode]
        · simpa [tick,hc,hlt,ha,MRel] using hm
      · have hmem : mem (3+r 9)=0 := by simpa [ha] using hflag
        let rr := Function.update (Function.update (Function.update (Function.update r 19 3)
          18 (3+r 9)) 17 0) 9 (r 9+1)
        refine ⟨7,by omega,rr,mem,?_,?_,?_⟩
        · rw [show 7=1+6 by decide,natRun_add,mainNext r mem h0 h10']
          exact nextInactive r mem h0 h1 hne hmem
        · simp [rr,RRel,tick,hc,hlt,ha,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10',encode]
        · simpa [tick,hc,hlt,ha,MRel] using hm
  | some i =>
    obtain ⟨j,hj⟩ := pick_nonempty s.price (a i) (hcarry i hc)
    obtain ⟨u,hu,rr,hU,hs,hri,hrj,hprice⟩ := choice_prefix hr hm i hc hD (hlen i)
    have hrr : RRel D rr s := by
      rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
      exact ⟨(hs 0 (by decide)).trans h0,(hs 1 (by decide)).trans h1,
        (hs 2 (by decide)).trans h2,(hs 3 (by decide)).trans h3,(hs 4 (by decide)).trans h4,
        (hs 5 (by decide)).trans h5,(hs 6 (by decide)).trans h6,(hs 7 (by decide)).trans h7,
        (hs 8 (by decide)).trans h8,(hs 9 (by decide)).trans h9,(hs 10 (by decide)).trans h10⟩
    have hj' : rr 14=j.val+1 := by simpa [hj,encode] using hrj
    obtain ⟨hrr',hmm'⟩ := writeback_rel hrr hm i j hc hj hri hj'
    refine ⟨u+13,by omega,newRegs rr mem,newMem rr mem,?_,hrr',hmm'⟩
    rw [natRun_add,hU]
    exact writeBack rr mem hrr.1 hrr.2.1 (by omega)

theorem simulate_prefix {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) (hlen : ∀ i, (a i).length≤D) (T : Nat)
    (hnext : ∀ k≤T,(run a act k).next≤n)
    (hcarry : ∀ k<T,∀ i,(run a act k).carry=some i → a i≠[]) :
    ∃ t≤(4*D+14)+(18*D+22)*T, ∃ r : Regs, ∃ mem : Mem,
      Sparse.natRun code (0,fun _=>0,initialNatMemory D a act) t=(mainPC,r,mem) ∧
      RRel D r (run a act T) ∧ MRel D a act mem (run a act T) := by
  induction T with
  | zero =>
    obtain ⟨r,hr,hrr⟩ := initial_main a act hD
    exact ⟨4*D+14,by omega,r,initialNatMemory D a act,hr,hrr,initial_mem_rel a act hD⟩
  | succ T ih =>
    obtain ⟨u,hu,r,mem,hr,hrr,hmm⟩ := ih
      (fun k hk => hnext k (by omega)) (fun k hk => hcarry k (by omega))
    obtain ⟨v,hv,r',mem',hr',hrr',hmm'⟩ := main_tick hrr hmm hD hlen
      (hcarry T (by omega)) (hnext T (by omega))
    refine ⟨u+v,?_,r',mem',?_,hrr',hmm'⟩
    · rw [Nat.mul_succ]; omega
    · rw [natRun_add,hr]; exact hr'

theorem simulate_halt {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) (hlen : ∀ i, (a i).length≤D) (T : Nat)
    (hnext : ∀ k≤T,(run a act k).next≤n)
    (hcarry : ∀ k<T,∀ i,(run a act k).carry=some i → a i≠[])
    (hf : finished (run a act T)) :
    ∃ t≤(4*D+17)+(18*D+22)*T,
      let fin := Sparse.natRun code (0,fun _=>0,initialNatMemory D a act) t
      code.size≤fin.1 ∧ ∀ i : Fin n,fin.2.2 (outputBase n D+i.val)=(run a act T).result i := by
  obtain ⟨u,hu,r,mem,hr,hrr,hmm⟩ := simulate_prefix a act hD hlen T hnext hcarry
  rcases hrr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  have hcarry' : r 10=0 := by rw [h10,hf.2]; rfl
  have hnext' : r 9=r 2 := by rw [h9,h2,hf.1]
  refine ⟨u+3,by omega,?_⟩
  dsimp
  rw [natRun_add,hr,show 3=1+2 by decide,natRun_add,mainNext r mem h0 hcarry',nextHalt r mem hnext']
  exact ⟨Nat.le_refl _,hmm.2.1⟩

#print axioms simulate_halt


def SafeOps (B : Nat) (st : State) (t : Nat) : Prop :=
  ∀ k<t, Sparse.SafeOp B code (Sparse.natRun code st k)


theorem safe_initPrefix (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (hm : mem 0+3<B) (h3 : 3<B) (hD : mem 2<B) :
    SafeOps B (initPC,r,mem) 9 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((initPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((initPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((initPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,initPC,hz]
    try omega

theorem safe_initMulStep (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hB : r 6+r 2<B) :
    SafeOps B (init_mulPC,r,mem) 4 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((init_mulPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_mulPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((init_mulPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_mulPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((init_mulPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_mulPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((init_mulPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_mulPC,hz,ho,Nat.ne_of_gt hc]
    try omega

theorem safe_initMulZero (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (hc : r 13=0) :
    SafeOps B (init_mulPC,r,mem) 1 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((init_mulPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_mulPC,hz,hc]
    try omega

theorem safe_initPost (B : Nat) (r : Regs) (mem : Mem) (ho : r 1=1) (hB : r 6+r 2+r 3+1<B) :
    SafeOps B (init_postPC,r,mem) 4 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((init_postPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_postPC,ho]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((init_postPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_postPC,ho]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((init_postPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_postPC,ho]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((init_postPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,init_postPC,ho]
    try omega


theorem safe_mainChoose (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 10) (h5 : r 5<B) (h4 : r 4<B) :
    SafeOps B (mainPC,r,mem) 4 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((mainPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,mainPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((mainPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,mainPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((mainPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,mainPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((mainPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,mainPC,hz,ho,Nat.ne_of_gt hc]
    try omega

theorem safe_iMulStep (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hB : r 12+r 11<B) :
    SafeOps B (mul_iPC,r,mem) 4 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((mul_iPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,mul_iPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((mul_iPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,mul_iPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((mul_iPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,mul_iPC,hz,ho,Nat.ne_of_gt hc]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((mul_iPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,mul_iPC,hz,ho,Nat.ne_of_gt hc]
    try omega

theorem safe_iMulZero (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (hc : r 13=0) :
    SafeOps B (mul_iPC,r,mem) 1 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((mul_iPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,mul_iPC,hz,hc]
    try omega

theorem safe_scanInit (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (h4 : r 4<B) (hB : 0<B) :
    SafeOps B (scan_initPC,r,mem) 3 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scan_initPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scan_initPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_initPC,hz]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scan_initPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_initPC,hz]
    try omega

theorem safe_scanDone (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (hc : r 13=0) :
    SafeOps B (scanPC,r,mem) 1 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,hc]
    try omega

theorem safe_mainNext (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (hc : r 10=0) :
    SafeOps B (mainPC,r,mem) 1 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((mainPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,mainPC,hz,hc]
    try omega

theorem safe_nextHalt (B : Nat) (r : Regs) (mem : Mem) (hn : r 9=r 2) :
    SafeOps B (nextPC,r,mem) 2 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((nextPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hn]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((nextPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hn]
    try omega

theorem safe_nextInactive (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hn : r 9≠r 2) (ha : mem (3+r 9)=0) (hB : 3+r 9<B) :
    SafeOps B (nextPC,r,mem) 6 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((nextPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((nextPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega

theorem safe_nextActive (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hn : r 9≠r 2) (ha : mem (3+r 9)≠0) (hB : 3+r 9<B) :
    SafeOps B (nextPC,r,mem) 8 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((nextPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((nextPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((nextPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,nextPC,hz,ho,hn,ha]
    try omega

theorem safe_scanSkipZero (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)=0) :
    SafeOps B (scanPC,r,mem) 6 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm]
    try omega

theorem safe_scanChooseEmpty (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)≠0) (hb : r 14=0) (ha : r 7+mem (r 12)<B) (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    SafeOps B (scanPC,r,mem) 11 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb]
    try omega

theorem safe_scanChooseCheap (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)≠0) (hb : r 14≠0) (hp : mem (r 7+mem (r 12))<r 15) (ha : r 7+mem (r 12)<B) (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    SafeOps B (scanPC,r,mem) 12 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp]
    try omega

theorem safe_scanExpensive (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)≠0) (hb : r 14≠0) (hp : r 15 < mem (r 7+mem (r 12))) (ha : r 7+mem (r 12)<B) (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    SafeOps B (scanPC,r,mem) 11 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge (Nat.le_of_lt hp)]
    try omega

theorem safe_scanTieSmaller (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)≠0) (hb : r 14≠0) (hp : mem (r 7+mem (r 12))=r 15) (ht : mem (r 12)<r 14) (ha : r 7+mem (r 12)<B) (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    SafeOps B (scanPC,r,mem) 14 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,ht]
    try omega

theorem safe_scanTieLarger (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hc : 0<r 13) (hptr : r 12+1<B) (hm : mem (r 12)≠0) (hb : r 14≠0) (hp : mem (r 7+mem (r 12))=r 15) (ht : r 14 ≤ mem (r 12)) (ha : r 7+mem (r 12)<B) (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    SafeOps B (scanPC,r,mem) 13 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scanPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scanPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem)))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scanPC,r,mem))))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scanPC,hz,ho,Nat.ne_of_gt hc,hm,hb,hp,Nat.not_lt_of_ge ht]
    try omega

theorem safe_writeBack (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1) (hb : r 14≠0) (h8 : r 8+r 14<B) (h7 : r 7+r 14<B) (h6 : r 6+r 11<B) (hi : r 11+1<B) (hp : mem (r 7+r 14)+1<B) (hsep : r 7 ≠ r 8) :
    SafeOps B (scan_endPC,r,mem) 13 := by
  intro k hk
  interval_cases k
  · change Sparse.SafeOp B code ((scan_endPC,r,mem))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code ((scan_endPC,r,mem)))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem)))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega
  · change Sparse.SafeOp B code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code (Sparse.natStep code ((scan_endPC,r,mem))))))))))))))
    simp [Sparse.SafeOp, Sparse.natStep, code,scan_endPC,hz,ho,hb,Function.update_apply,hsep]
    try omega

theorem fits_step (B : Nat) (st : State) (hf : Sparse.Fits B st) (hs : Sparse.SafeOp B code st) :
    Sparse.Fits B (Sparse.natStep code st) := by
  rcases st with ⟨pc,r,mem⟩
  rcases hf with ⟨hr,hm⟩
  cases hcode : code[pc]? with
  | none => simpa [natStep,hcode,Fits] using And.intro hr hm
  | some ins =>
    rcases ins with ⟨op,dst,x,y,imm⟩
    have hsafe := hs (op,dst,x,y,imm) hcode
    dsimp at hsafe
    fin_cases op <;> simp [natStep,hcode,Fits] at hsafe ⊢
    all_goals try contradiction
    all_goals try exact ⟨hr,hm⟩
    all_goals try {
      constructor
      · intro q; by_cases hq : q=dst
        · subst q; simp
          first
          | exact hsafe
          | exact hsafe.1
          | exact hm _ (hr _)
          | exact hsafe.2.1
          | exact lt_of_le_of_lt (Nat.sub_le ..) (hr _)
        · rw [Function.update_of_ne hq]; exact hr q
      · exact hm
    }
    -- store branch
    all_goals try {
      constructor
      · exact hr
      · intro q hq
        by_cases h : q=r x
        · subst q; simpa using hr y
        · rw [Function.update_of_ne h]; exact hm q hq
    }

theorem safeOps_add {B : Nat} {st : State} {a b : Nat}
    (ha : SafeOps B st a) (hb : SafeOps B (Sparse.natRun code st a) b) :
    SafeOps B st (a+b) := by
  intro k hk
  by_cases h : k<a
  · exact ha k h
  · have hka : k=a+(k-a) := by omega
    rw [hka,natRun_add]
    exact hb (k-a) (by omega)

theorem safeOps_prefix {B : Nat} {st : State} {t : Nat} (h : SafeOps B st t)
    (hf : Sparse.Fits B st) :
    ∀ k≤t, Sparse.Fits B (Sparse.natRun code st k) := by
  intro k hk
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hfit := ih (by omega)
    exact fits_step B _ hfit (h k (by omega))

theorem safeOps_zero (B : Nat) (st : State) : SafeOps B st 0 := by
  intro k hk; omega

theorem safeOps_add_of_eq {B : Nat} {st st' : State} {a b : Nat}
    (heq : Sparse.natRun code st a = st')
    (ha : SafeOps B st a) (hb : SafeOps B st' b) :
    SafeOps B st (a+b) := by
  exact safeOps_add ha (heq ▸ hb)

#print axioms fits_step

theorem scanStepSafe (B : Nat) (r : Regs) (mem : Mem) (hz : r 0=0) (ho : r 1=1)
    (hcnt : 0 < r 13)
    (hptr : r 12+1<B) (ha : r 7+mem (r 12)<B)
    (hv : mem (r 12)<B) (hpv : mem (r 7+mem (r 12))<B) :
    ∃ t ≤ 14, Sparse.natRun code (scanPC,r,mem) t = (scanPC,scanR r mem,mem) ∧ SafeOps B (scanPC,r,mem) t := by
  by_cases hc : mem (r 12)=0
  · exact ⟨6, by decide, by simpa [scanR,hc] using scanSkipZero r mem hz ho hcnt hc, safe_scanSkipZero B r mem hz ho hcnt hptr hc⟩
  by_cases hb : r 14=0
  · exact ⟨11, by decide, by simpa [scanR,hc,hb] using scanChooseEmpty r mem hz ho hcnt hc hb, safe_scanChooseEmpty B r mem hz ho hcnt hptr hc hb ha hv hpv⟩
  rcases lt_trichotomy (mem (r 7+mem (r 12))) (r 15) with hp | hp | hp
  · exact ⟨12, by decide, by simpa [scanR,hc,hb,hp] using scanChooseCheap r mem hz ho hcnt hc hb hp, safe_scanChooseCheap B r mem hz ho hcnt hptr hc hb hp ha hv hpv⟩
  · by_cases ht : mem (r 12) < r 14
    · exact ⟨14, by decide, by simpa [scanR,hc,hb,hp,ht] using scanTieSmaller r mem hz ho hcnt hc hb hp ht, safe_scanTieSmaller B r mem hz ho hcnt hptr hc hb hp ht ha hv hpv⟩
    · exact ⟨13, by decide, by simpa [scanR,hc,hb,hp,ht] using scanTieLarger r mem hz ho hcnt hc hb hp (Nat.le_of_not_lt ht), safe_scanTieLarger B r mem hz ho hcnt hptr hc hb hp (Nat.le_of_not_lt ht) ha hv hpv⟩
  · exact ⟨11, by decide, by simpa [scanR,hc,hb,Nat.not_lt_of_ge (Nat.le_of_lt hp),Nat.ne_of_gt hp] using scanExpensive r mem hz ho hcnt hc hb hp, safe_scanExpensive B r mem hz ho hcnt hptr hc hb hp ha hv hpv⟩

theorem safe_initMul (B c : Nat) (r : Regs) (mem : Mem)
    (hz : r 0 = 0) (ho : r 1 = 1) (hc : r 13 = c) (hB : r 6+r 2*c <B) :
    SafeOps B (init_mulPC,r,mem) (4*c+1) := by
  induction c generalizing r with
  | zero =>
    simpa using safe_initMulZero B r mem hz hc
  | succ c ih =>
    have hpos : 0<r 13 := by omega
    have hB' : r 6+r 2<B := by rw [Nat.mul_succ] at hB; omega
    let r' : Regs := Function.update (Function.update r 6 (r 6+r 2)) 13 (r 13-1)
    have h0 : r' 0=0 := by simp [r',hz]
    have h1 : r' 1=1 := by simp [r',ho]
    have h13 : r' 13=c := by simp [r',hc]
    have hI : r' 6+r' 2*c<B := by simp [r',Nat.mul_succ] at hB ⊢; omega
    rw [show 4*(c+1)+1=4+(4*c+1) by omega]
    apply safeOps_add_of_eq (initMulSucc r mem hz ho hpos)
    · exact safe_initMulStep B r mem hz ho hpos hB'
    · exact ih r' h0 h1 h13 hI

theorem safe_iMul (B c : Nat) (r : Regs) (mem : Mem)
    (hz : r 0 = 0) (ho : r 1 = 1) (hc : r 13 = c) (hB : r 12+r 11*c <B) :
    SafeOps B (mul_iPC,r,mem) (4*c+1) := by
  induction c generalizing r with
  | zero =>
    simpa using safe_iMulZero B r mem hz hc
  | succ c ih =>
    have hpos : 0<r 13 := by omega
    have hB' : r 12+r 11<B := by rw [Nat.mul_succ] at hB; omega
    let r' : Regs := Function.update (Function.update r 12 (r 12+r 11)) 13 (r 13-1)
    have h0 : r' 0=0 := by simp [r',hz]
    have h1 : r' 1=1 := by simp [r',ho]
    have h13 : r' 13=c := by simp [r',hc]
    have hI : r' 12+r' 11*c<B := by simp [r',Nat.mul_succ] at hB ⊢; omega
    rw [show 4*(c+1)+1=4+(4*c+1) by omega]
    apply safeOps_add_of_eq (iMulSucc r mem hz ho hpos)
    · exact safe_iMulStep B r mem hz ho hpos hB'
    · exact ih r' h0 h1 h13 hI

theorem scanLoopSafe {m : Nat} (B : Nat) (p : Fin m → Nat) (D : Nat) (l : List (Fin m))
    (hlen : l.length ≤ D) (r : Regs) (mem : Mem) (best : Option (Fin m))
    (hz : r 0=0) (ho : r 1=1) (hcnt : r 13=D)
    (hb : r 14=encode best)
    (hbp : ∀ j, best=some j → r 15=p j)
    (hm : ∀ k, k<D → mem (r 12+k)=encode l[k]?)
    (hp : ∀ j, mem (r 7+(j.val+1))=p j)
    (hf : Sparse.Fits B (scanPC,r,mem)) (hptrB : r 12+D <B) (hpriceB : r 7+m<B) :
    ∃ t ≤ 14*D+1, ∃ r' : Regs,
      Sparse.natRun code (scanPC,r,mem) t = (scan_endPC,r',mem) ∧
      SafeOps B (scanPC,r,mem) t ∧ stable r r' ∧
      r' 14 = encode (l.foldl (fun b j => updatePick p b (some j)) best) ∧
      (∀ j, l.foldl (fun b j => updatePick p b (some j)) best = some j → r' 15=p j) := by
  induction D generalizing l r best with
  | zero =>
    have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨1,by omega,r,scanDone r mem hz hcnt,safe_scanDone B r mem hz hcnt,fun _ _ => rfl,hb,hbp⟩
  | succ D ih =>
    have hpos : 0<r 13 := by omega
    have hc : mem (r 12)=encode l[0]? := by simpa using hm 0 (by omega)
    have hcm : mem (r 12) ≤ m := by
      rw [hc]
      cases l[0]? with
      | none => simp [encode]
      | some j => have := j.isLt; simp only [encode]; omega
    have ha : r 7+mem (r 12)<B := by omega
    have hv : mem (r 12)<B := hf.2 _ (by omega)
    have hpv : mem (r 7+mem (r 12))<B := hf.2 _ ha
    obtain ⟨t,ht,hstep,hsafe⟩ := scanStepSafe B r mem hz ho hpos (by omega) ha hv hpv
    let rr := scanR r mem
    let bb := updatePick p best l[0]?
    have hs := scanR_stable r mem
    have h0 : rr 0=0 := (hs 0 (by decide)).trans hz
    have h1 : rr 1=1 := (hs 1 (by decide)).trans ho
    have hc' : rr 13=D := by change scanR r mem 13=D; rw [scanR_count,hcnt]; simp
    have hptr : rr 12=r 12+1 := scanR_ptr r mem
    obtain ⟨hb',hbp'⟩ := scanR_pick p r mem best l[0]? hb hbp hc hp
    have hp' : ∀ j : Fin m, mem (rr 7+(j.val+1))=p j := by intro j; change mem (scanR r mem 7 + (j.val+1)) = p j; rw [hs 7 (by decide)]; exact hp j
    have hlt : l.tail.length≤D := by simp; omega
    have hm' : ∀ k, k<D → mem (rr 12+k)=encode l.tail[k]? := by
      intro k hk
      rw [hptr,show r 12+1+k = r 12+(k+1) by omega,hm (k+1) (by omega)]
      cases l <;> rfl
    have hfit' : Sparse.Fits B (scanPC,rr,mem) := by
      have := safeOps_prefix hsafe hf t (Nat.le_refl t)
      rw [hstep] at this
      exact this
    have hptrB' : rr 12+D<B := by rw [hptr]; omega
    have hpriceB' : rr 7+m<B := by change scanR r mem 7+m<B; rw [hs 7 (by decide)]; exact hpriceB
    obtain ⟨u,hu,r',hr',hsafe',hs',hb'',hbp''⟩ :=
      ih l.tail hlt rr bb h0 h1 hc' hb' hbp' hm' hp' hfit' hptrB' hpriceB' 
    have hfold : l.tail.foldl (fun b j => updatePick p b (some j)) bb =
        l.foldl (fun b j => updatePick p b (some j)) best := by
      cases l <;> rfl
    refine ⟨t+u,by omega,r',?_,safeOps_add_of_eq hstep hsafe hsafe',stable_trans hs hs',?_,?_⟩
    · rw [natRun_add,hstep]; exact hr'
    · rwa [hfold] at hb''
    · rwa [hfold] at hbp''

def budget (n m D : Nat) := (D+20)*(n+m+1)
theorem budget_bounds (n m D : Nat) :
    3 < budget n m D ∧ n < budget n m D ∧ m < budget n m D ∧
    D < budget n m D ∧ 3*m+1 < budget n m D ∧ 
    outputBase n D+n < budget n m D ∧
    ownerBase n m D+m < budget n m D := by
  unfold budget ownerBase priceBase outputBase adviceBase
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_comm D n]
  omega


def factor (D : Nat) := 18*D+40
def B (n m D : Nat) := factor D*(n+m+1)
theorem budget_le_B (n m D : Nat) : budget n m D ≤ B n m D := by
  unfold budget B factor
  exact Nat.mul_le_mul_right _ (by omega)
theorem B_bounds (n m D : Nat) :
    3 < B n m D ∧ n < B n m D ∧ m < B n m D ∧ D < B n m D ∧
    3*m+1 < B n m D ∧ outputBase n D+n < B n m D ∧ ownerBase n m D+m < B n m D := by
  rcases budget_bounds n m D with ⟨a,b,c,d,e,f,g⟩
  have h := budget_le_B n m D
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem initial_fits {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n)) :
    Sparse.Fits (B n m D) ((0,fun _=>0, initialNatMemory D a act) : State) := by
  rcases B_bounds n m D with ⟨h3,hn,hm,hD,_,_,_⟩
  exact ⟨fun _ => by change 0 < B n m D; omega,fun x _ => initial_value_bound a act _ hn hm hD (by omega) x⟩
theorem initial_mainSafe {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) :
    ∃ r : Regs, Sparse.natRun code (0, fun _=>0, initialNatMemory D a act) (4*D+14)
       = (mainPC,r,initialNatMemory D a act) ∧ RRel D r (start n m) ∧ SafeOps (B n m D) (0,fun _=>0,initialNatMemory D a act) (4*D+14) := by
  let mem := initialNatMemory D a act
  let r : Regs := fun _ => 0
  let r₁ : Regs := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update r 1 1)
      2 n) 3 m) 19 2) 4 D) 19 3) 5 (n+3)) 6 (n+3)) 13 D
  let r₂ : Regs := Function.update (Function.update r₁ 6 (r₁ 6+r₁ 2*D)) 13 0
  let r₃ : Regs := Function.update (Function.update (Function.update r₂ 7 (r₂ 6+r₂ 2)) 8
      (r₂ 6+r₂ 2+r₂ 3)) 8 (r₂ 6+r₂ 2+r₂ 3+1)
  have h₁ : Sparse.natRun code (0,r,mem) 9 = (init_mulPC,r₁,mem) := by
    change Sparse.natRun code (initPC,r,mem) 9 = _
    rw [initPrefix r mem (by rfl)]
    rcases initial_headers (D:=D) a act with ⟨h0,h1,h2⟩
    simp [r₁,mem,h0,h1,h2]
  have h₂ : Sparse.natRun code (init_mulPC,r₁,mem) (4*D+1) = (init_postPC,r₂,mem) :=
    initMul D r₁ mem (by simp [r₁,r]) (by simp [r₁,r]) (by simp [r₁])
  have h₃ : Sparse.natRun code (init_postPC,r₂,mem) 4 = (mainPC,r₃,mem) :=
    initPost r₂ mem (by simp [r₂,r₁,r])
  refine ⟨r₃, ?_, ?_, ?_⟩
  · change Sparse.natRun code (0,r,mem) (4*D+14) = _
    rw [show 4*D+14=9+((4*D+1)+4) by omega,natRun_add,h₁,natRun_add,h₂,h₃]
  · simp [RRel, r₃,r₂,r₁,r,adviceBase,outputBase,priceBase,ownerBase,start,encode,
      Nat.add_comm, Nat.add_left_comm,Nat.add_assoc]

  · rcases B_bounds n m D with ⟨hb3,hbn,hbm,hbD,hbP,hbO,hbA⟩
    have hb0 : mem 0+3 < B n m D := by
      change n+3 < B n m D
      unfold outputBase adviceBase at hbO
      omega
    have hb2 : mem 2 < B n m D := hbD
    have hs1 := safe_initPrefix (B n m D) r mem rfl hb0 hb3 hb2
    have hbM : r₁ 6+r₁ 2*D < B n m D := by
      simp [r₁]; unfold outputBase adviceBase at hbO; omega
    have hs2 := safe_initMul (B n m D) D r₁ mem (by simp [r₁,r]) (by simp [r₁,r]) (by simp [r₁]) hbM
    have hbPost : r₂ 6+r₂ 2+r₂ 3+1 < B n m D := by
      simp [r₂,r₁]; unfold ownerBase priceBase outputBase adviceBase at hbA; omega
    have hs3 := safe_initPost (B n m D) r₂ mem (by simp [r₂,r₁,r]) hbPost
    rw [show 4*D+14=9+((4*D+1)+4) by omega]
    exact safeOps_add_of_eq h₁ hs1 (safeOps_add_of_eq h₂ hs2 hs3)
theorem choice_prefixSafe {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} {r : Regs} (hr : RRel D r s) (hm : MRel D a act mem s)
    (i : Fin n) (hc : s.carry=some i) (hD : 0<D) (hlen : (a i).length≤D)
    (hfit : Sparse.Fits (B n m D) (mainPC,r,mem)) :
    ∃ t≤18*D+9, ∃ r' : Regs,
      Sparse.natRun code (mainPC,r,mem) t=(scan_endPC,r',mem) ∧ SafeOps (B n m D) (mainPC,r,mem) t ∧
      (∀ q, q.val<11 → r' q=r q) ∧
      r' 11=i.val ∧ r' 14=encode (Sparse.pick s.price (a i)) ∧
      (∀ j, Sparse.pick s.price (a i)=some j → r' 15=s.price j) := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hc'⟩
  have hcarry : r 10=i.val+1 := by simp [hc',hc,encode]
  let r₁ : Regs := Function.update (Function.update (Function.update r 11 (r 10-1)) 12 (r 5)) 13 (r 4)
  let r₂ : Regs := Function.update (Function.update r₁ 12 (r₁ 12+r₁ 11*D)) 13 0
  let r₃ : Regs := Function.update (Function.update (Function.update r₂ 13 (r₂ 4)) 14 0) 15 0
  have hA : Sparse.natRun code (mainPC,r,mem) 4=(mul_iPC,r₁,mem) :=
    mainChoose r mem h0 h1 (by omega)
  have hB : Sparse.natRun code (mul_iPC,r₁,mem) (4*D+1)=(scan_initPC,r₂,mem) :=
    iMul D r₁ mem (by simp [r₁,h0]) (by simp [r₁,h1]) (by simp [r₁,h4])
  have hC : Sparse.natRun code (scan_initPC,r₂,mem) 3=(scanPC,r₃,mem) :=
    scanInit r₂ mem (by simp [r₂,r₁,h0])
  have hptr : r₃ 12=adviceBase n+i.val*D := by simp [r₃,r₂,r₁,hcarry,h5]
  have hprice : ∀ j : Fin m, mem (r₃ 7+(j.val+1))=s.price j := by
    intro j
    have hq : r₃ 7=priceBase n D := by simp [r₃,r₂,r₁,h7]
    rw [hq]; exact hm.2.2.1 j
  have hinput : ∀ k, k<D → mem (r₃ 12+k)=encode (a i)[k]? := by
    intro k hk; rw [hptr]; exact memAdvice hm hD i k hk
  rcases B_bounds n m D with ⟨hb3,hbn,hbm,hbD,hbP,hbO,hbA⟩
  have hsA := safe_mainChoose (B n m D) r mem h0 h1 (by omega) (hfit.1 5) (hfit.1 4)
  have hiD : (i.val+1)*D ≤ n*D := Nat.mul_le_mul_right D (by have := i.isLt; omega)
  rw [Nat.add_mul] at hiD
  have hbMul : r₁ 12+r₁ 11*D < B n m D := by
    simp [r₁,hcarry,h5]; unfold outputBase at hbO; omega
  have hsB := safe_iMul (B n m D) D r₁ mem (by simp [r₁,h0]) (by simp [r₁,h1]) (by simp [r₁,h4]) hbMul
  have hsC := safe_scanInit (B n m D) r₂ mem (by simp [r₂,r₁,h0]) (by simpa [r₂,r₁,h4] using hbD) (by omega)
  have hab := safeOps_add_of_eq hB hsB hsC
  have habEq : Sparse.natRun code (mul_iPC,r₁,mem) ((4*D+1)+3)=(scanPC,r₃,mem) := by rw [natRun_add,hB,hC]
  have hAll := safeOps_add_of_eq hA hsA hab
  have hAllEq : Sparse.natRun code (mainPC,r,mem) (4+((4*D+1)+3))=(scanPC,r₃,mem) := by rw [natRun_add,hA,habEq]
  have hfit3 : Sparse.Fits (B n m D) (scanPC,r₃,mem) := by
    have := safeOps_prefix hAll hfit _ (Nat.le_refl _)
    rw [hAllEq] at this; exact this
  have hptrB : r₃ 12+D<B n m D := by rw [hptr]; unfold outputBase at hbO; omega
  have hpriceB : r₃ 7+m < B n m D := by
    simp [r₃,r₂,r₁,h7]
    unfold ownerBase at hbA
    omega
  obtain ⟨u,hu,rr,hU,hsU,hs,hb',hbp⟩ := scanLoopSafe (B n m D) s.price D (a i) hlen r₃ mem none
    (by simp [r₃,r₂,r₁,h0]) (by simp [r₃,r₂,r₁,h1]) (by simp [r₃,r₂,r₁,h4])
    (by simp [r₃,encode]) (by simp) hinput hprice hfit3 hptrB hpriceB
  refine ⟨4+((4*D+1)+(3+u)),by omega,rr,?_,?_,?_,?_,?_,?_⟩
  · rw [natRun_add,hA,natRun_add,hB,natRun_add,hC]; exact hU
  · rw [show 4+((4*D+1)+(3+u)) = (4+((4*D+1)+3))+u by omega]
    exact safeOps_add_of_eq hAllEq hAll hsU
  · intro q hq
    rw [hs q (by omega)]
    simp only [r₃,r₂,r₁,Function.update_apply]
    have h11 : q≠11 := by intro h; rw [h] at hq; simp at hq
    have h12 : q≠12 := by intro h; rw [h] at hq; simp at hq
    have h13 : q≠13 := by intro h; rw [h] at hq; simp at hq
    have h14 : q≠14 := by intro h; rw [h] at hq; simp at hq
    have h15 : q≠15 := by intro h; rw [h] at hq; simp at hq
    simp [h11,h12,h13,h14,h15]
  · rw [hs 11 (by decide)]
    simp [r₃,r₂,r₁,hcarry]
  · simpa [pick_eq_fold] using hb'
  · simpa [pick_eq_fold] using hbp

theorem main_tickSafe {n m D : Nat} {a : Fin n → List (Fin m)} {act : Finset (Fin n)}
    {mem : Mem} {s : Work n m} {r : Regs}
    (hr : RRel D r s) (hm : MRel D a act mem s) (hD : 0<D)
    (hlen : ∀ i, (a i).length≤D) (hcarry : ∀ i, s.carry=some i → a i ≠ [])
    (hnext : s.next≤n) (hfit : Sparse.Fits (B n m D) (mainPC,r,mem))
    (hprices : ∀ j, s.price j≤3*m) :
    ∃ t≤18*D+22, ∃ r' : Regs, ∃ mem' : Mem,
      Sparse.natRun code (mainPC,r,mem) t=(mainPC,r',mem') ∧ SafeOps (B n m D) (mainPC,r,mem) t ∧
      RRel D r' (tick a act s) ∧ MRel D a act mem' (tick a act s) := by
  cases hc : s.carry with
  | none =>
    rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    have h10' : r 10=0 := by simp [h10,hc,encode]
    by_cases hn : s.next=n
    · have htick : tick a act s=s := by simp [tick,hc,hn]
      rw [htick]
      exact ⟨0,by omega,r,mem,rfl,safeOps_zero _ _,⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,hm⟩
    · have hlt : s.next<n := by omega
      have hne : r 9 ≠ r 2 := by rw [h9,h2]; exact hn
      have hflag : mem (3+r 9) = if (⟨s.next,hlt⟩ : Fin n) ∈ act then 1 else 0 := by
        rw [h9]; exact initialMemFlag hm (⟨s.next,hlt⟩ : Fin n)
      have hb : 3+r 9 < B n m D := by
        rcases B_bounds n m D with ⟨_,_,_,_,_,hbO,_⟩
        unfold outputBase adviceBase at hbO
        omega
      by_cases ha : (⟨s.next,hlt⟩ : Fin n) ∈ act
      · have hmem : mem (3+r 9) ≠ 0 := by simp [ha] at hflag; omega
        let rr := Function.update (Function.update (Function.update (Function.update (Function.update r 19 3)
          18 (3+r 9)) 17 (mem (3+r 9))) 9 (r 9+1)) 10 (r 9+1)
        refine ⟨9,by omega,rr,mem,?_,?_,?_,?_⟩
        · rw [show 9=1+8 by decide,natRun_add,mainNext r mem h0 h10']
          exact nextActive r mem h0 h1 hne hmem
        · exact safeOps_add_of_eq (mainNext r mem h0 h10') (safe_mainNext (B n m D) r mem h0 h10')
            (safe_nextActive (B n m D) r mem h0 h1 hne hmem hb)
        · simp [rr,RRel,tick,hc,hlt,ha,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,encode]
        · simpa [tick,hc,hlt,ha,MRel] using hm
      · have hmem : mem (3+r 9)=0 := by simpa [ha] using hflag
        let rr := Function.update (Function.update (Function.update (Function.update r 19 3)
          18 (3+r 9)) 17 0) 9 (r 9+1)
        refine ⟨7,by omega,rr,mem,?_,?_,?_,?_⟩
        · rw [show 7=1+6 by decide,natRun_add,mainNext r mem h0 h10']
          exact nextInactive r mem h0 h1 hne hmem
        · exact safeOps_add_of_eq (mainNext r mem h0 h10') (safe_mainNext (B n m D) r mem h0 h10')
            (safe_nextInactive (B n m D) r mem h0 h1 hne hmem hb)
        · simp [rr,RRel,tick,hc,hlt,ha,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10',encode]
        · simpa [tick,hc,hlt,ha,MRel] using hm
  | some i =>
    obtain ⟨j,hj⟩ := pick_nonempty s.price (a i) (hcarry i hc)
    obtain ⟨u,hu,rr,hU,hsU,hs,hri,hrj,hprice⟩ := choice_prefixSafe hr hm i hc hD (hlen i) hfit
    have hrr : RRel D rr s := by
      rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
      exact ⟨(hs 0 (by decide)).trans h0,(hs 1 (by decide)).trans h1,
        (hs 2 (by decide)).trans h2,(hs 3 (by decide)).trans h3,(hs 4 (by decide)).trans h4,
        (hs 5 (by decide)).trans h5,(hs 6 (by decide)).trans h6,(hs 7 (by decide)).trans h7,
        (hs 8 (by decide)).trans h8,(hs 9 (by decide)).trans h9,(hs 10 (by decide)).trans h10⟩
    have hj' : rr 14=j.val+1 := by simpa [hj,encode] using hrj
    obtain ⟨hrr',hmm'⟩ := writeback_rel hrr hm i j hc hj hri hj'
    rcases hrr with ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
    rcases B_bounds n m D with ⟨hb3,hbn,hbm,hbD,hbP,hbO,hbA⟩
    have hji := j.isLt
    have hii := i.isLt
    have hb8 : rr 8+rr 14<B n m D := by rw [r8,hj']; omega
    have hb7 : rr 7+rr 14<B n m D := by rw [r7,hj']; unfold ownerBase at hbA; omega
    have hb6 : rr 6+rr 11<B n m D := by rw [r6,hri]; omega
    have hbi : rr 11+1<B n m D := by rw [hri]; omega
    have hbp : mem (rr 7+rr 14)+1<B n m D := by
      rw [r7,hj',hm.2.2.1 j]
      have := hprices j
      omega
    have hsep : rr 7 ≠ rr 8 := by rw [r7,r8]; unfold ownerBase; omega
    have hsW := safe_writeBack (B n m D) rr mem r0 r1 (by omega) hb8 hb7 hb6 hbi hbp hsep
    refine ⟨u+13,by omega,newRegs rr mem,newMem rr mem,?_,safeOps_add_of_eq hU hsU hsW,hrr',hmm'⟩
    rw [natRun_add,hU]
    exact writeBack rr mem r0 r1 (by omega)

theorem simulate_prefixSafe {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) (hlen : ∀ i, (a i).length≤D) (T : Nat)
    (hnext : ∀ k≤T,(run a act k).next≤n)
    (hcarry : ∀ k<T,∀ i,(run a act k).carry=some i → a i≠[])
    (hprices : ∀ k≤T, ∀ j, (run a act k).price j≤3*m) :
    ∃ t≤(4*D+14)+(18*D+22)*T, ∃ r : Regs, ∃ mem : Mem,
      Sparse.natRun code (0,fun _=>0,initialNatMemory D a act) t=(mainPC,r,mem) ∧
      SafeOps (B n m D) (0,fun _=>0,initialNatMemory D a act) t ∧
      RRel D r (run a act T) ∧ MRel D a act mem (run a act T) := by
  induction T with
  | zero =>
    obtain ⟨r,hr,hrr,hsafe⟩ := initial_mainSafe a act hD
    exact ⟨4*D+14,by omega,r,initialNatMemory D a act,hr,hsafe,hrr,initial_mem_rel a act hD⟩
  | succ T ih =>
    obtain ⟨u,hu,r,mem,hr,hsU,hrr,hmm⟩ := ih
      (fun k hk => hnext k (by omega)) (fun k hk => hcarry k (by omega)) (fun k hk => hprices k (by omega))
    have hfit := safeOps_prefix hsU (initial_fits (D:=D) a act) u (Nat.le_refl u)
    rw [hr] at hfit
    obtain ⟨v,hv,r',mem',hr',hsV,hrr',hmm'⟩ := main_tickSafe hrr hmm hD hlen
      (hcarry T (by omega)) (hnext T (by omega)) hfit (hprices T (by omega))
    refine ⟨u+v,?_,r',mem',?_,safeOps_add_of_eq hr hsU hsV,hrr',hmm'⟩
    · rw [Nat.mul_succ]; omega
    · rw [natRun_add,hr]; exact hr'


theorem simulate_safe_halt {n m D : Nat} (a : Fin n → List (Fin m)) (act : Finset (Fin n))
    (hD : 0<D) (hlen : ∀ i, (a i).length≤D) (T : Nat)
    (hnext : ∀ k≤T,(run a act k).next≤n)
    (hcarry : ∀ k<T,∀ i,(run a act k).carry=some i → a i≠[])
    (hprices : ∀ k≤T, ∀ j, (run a act k).price j≤3*m)
    (hf : finished (run a act T)) :
    ∃ t≤factor D*(n+T+1),
      let st : State := (0,fun _=>0,initialNatMemory D a act)
      let fin := Sparse.natRun code st t
      code.size≤fin.1 ∧ (∀ i : Fin n,fin.2.2 (outputBase n D+i.val)=(run a act T).result i) ∧
      (∀ k≤t,Sparse.Fits (B n m D) (Sparse.natRun code st k)) ∧ SafeOps (B n m D) st t := by
  obtain ⟨u,hu,r,mem,hr,hsU,hrr,hmm⟩ := simulate_prefixSafe a act hD hlen T hnext hcarry hprices
  rcases hrr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  have hcarry' : r 10=0 := by rw [h10,hf.2]; rfl
  have hnext' : r 9=r 2 := by rw [h9,h2,hf.1]
  have hsEnd := safeOps_add_of_eq (mainNext r mem h0 hcarry') (safe_mainNext (B n m D) r mem h0 hcarry')
    (safe_nextHalt (B n m D) r mem hnext')
  have hsAll := safeOps_add_of_eq hr hsU hsEnd
  refine ⟨u+3,?_,?_⟩
  · unfold factor
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at hu ⊢
    omega
  · dsimp
    have hEq := safeOps_prefix hsAll (initial_fits (D:=D) a act)
    refine ⟨?_,?_,hEq,hsAll⟩
    · rw [natRun_add,hr,show 3=1+2 by decide,natRun_add,mainNext r mem h0 hcarry',nextHalt r mem hnext']
    · rw [natRun_add,hr,show 3=1+2 by decide,natRun_add,mainNext r mem h0 hcarry',nextHalt r mem hnext']
      exact hmm.2.1

#print axioms simulate_safe_halt

end SparseRam

/- Sparse Lemma A.9 word-RAM semantics, original local proof. The published source
uses cheapest-neighbor price increments and bounded word operations, not a peeling
algorithm. Adapter only: the fixed natural-code construction is a separate obligation.
Verified actual OpenAI/math pinned revision 25d68c071b4859f800ddbe07a3d51f37830104d2:
RAMTranscript.lean localRecords/validators_iff and GridWiringNetwork.lean
railPin/source_read/network_eval informed the explicit semantics correspondence approach;
no imported theorem, proof or code from OpenAI/math. -/
namespace Sparse
abbrev WordState (R w : Nat) := Nat × (Fin R → BitVec w) × (BitVec w → BitVec w)
def liftWord {R : Nat} (w : Nat) (s : NatState R) : WordState R w :=
  (s.1, fun r => BitVec.ofNat w (s.2.1 r),
    fun a => BitVec.ofNat w (s.2.2 a.toNat))
def wordStep {R w : Nat} (code : Array (Instr R)) : WordState R w → WordState R w :=
 fun (pc,regs,mem) =>
 match code[pc]? with
 | none => (pc,regs,mem)
 | some (op,dst,src₁,src₂,immediate) =>
   let x := regs src₁
   let y := regs src₂
   let storeRegister := fun v : BitVec w => (pc+1,Function.update regs dst v,mem)
   let branch := fun target : Nat => (target,regs,mem)
   match op.val with
   | 0 => branch code.size
   | 1 => storeRegister (BitVec.ofNat w immediate)
   | 2 => storeRegister (mem x)
   | 3 => (pc+1,regs,Function.update mem x y)
   | 4 => storeRegister (x+y)
   | 5 => storeRegister (x-y)
   | 6 => storeRegister (BitVec.and x y)
   | 7 => storeRegister (BitVec.or x y)
   | 8 => storeRegister (BitVec.xor x y)
   | 9 => storeRegister (BitVec.not x)
   | 10 => storeRegister (BitVec.shiftLeft x y.toNat)
   | 11 => storeRegister (BitVec.ushiftRight x y.toNat)
   | 12 => branch (if x=y then immediate else pc+1)
   | 13 => branch (if x.toNat<y.toNat then immediate else pc+1)
   | _ => branch immediate

def wordRun {R w : Nat} (code : Array (Instr R)) (s : WordState R w) (k : Nat) : WordState R w :=
  Nat.rec s (fun _ st => wordStep code st) k

theorem ofNat_toNat_lt {w a : Nat} (ha : a < 2^w) :
    (BitVec.ofNat w a).toNat = a := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem ofNat_eq_iff {w a b : Nat} (ha : a < 2^w) (hb : b < 2^w) :
    BitVec.ofNat w a = BitVec.ofNat w b ↔ a=b := by
  constructor
  · intro h
    simpa [ofNat_toNat_lt ha, ofNat_toNat_lt hb] using congrArg BitVec.toNat h
  · rintro rfl
    rfl

theorem liftWord_updateReg {R w : Nat} (regs : Fin R → Nat) (r : Fin R) (v : Nat) :
    (fun i => BitVec.ofNat w ((Function.update regs r v) i)) =
      Function.update (fun i => BitVec.ofNat w (regs i)) r (BitVec.ofNat w v) := by
  funext i
  by_cases hi : i=r <;> simp [Function.update_apply, hi]

theorem liftWord_updateMem {w x y : Nat} (mem : Nat → Nat) (hx : x < 2^w) :
    (fun a : BitVec w => BitVec.ofNat w ((Function.update mem x y) a.toNat)) =
      Function.update (fun a : BitVec w => BitVec.ofNat w (mem a.toNat)) (BitVec.ofNat w x) (BitVec.ofNat w y) := by
  funext a
  have h : a.toNat=x ↔ a=BitVec.ofNat w x := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa [ofNat_toNat_lt hx] using h
    · rintro rfl
      exact ofNat_toNat_lt hx
  by_cases ha : a.toNat=x
  · rw [h.mp ha]
    simp [Nat.mod_eq_of_lt hx]
  · have hne : a ≠ BitVec.ofNat w x := fun e => ha (h.mpr e)
    rw [Function.update_of_ne ha, Function.update_of_ne hne]

theorem wordStep_lift {R w B : Nat} (code : Array (Instr R)) (s : NatState R)
    (hB : B ≤ 2^w) (hf : Fits B s) (hs : SafeOp B code s) :
    wordStep code (liftWord w s) = liftWord w (natStep code s) := by
  rcases s with ⟨pc,regs,mem⟩
  cases hcode : code[pc]? with
  | none => simp [wordStep,natStep,liftWord,hcode]
  | some ins =>
    rcases ins with ⟨op,dst,src₁,src₂,imm⟩
    specialize hs _ hcode
    simp only [SafeOp] at hs
    have hx := lt_of_lt_of_le (hf.1 src₁) hB
    have hy := lt_of_lt_of_le (hf.1 src₂) hB
    have hop := op.isLt
    have hv := hs.1
    unfold wordStep natStep
    simp only [liftWord,hcode]
    have hsub : op.val = 5 → regs src₂ ≤ regs src₁ := hs.2.2.2
    interval_cases hvop : op.val <;> try omega
    all_goals simp [hvop,liftWord,liftWord_updateReg, ofNat_toNat_lt hx,
      ofNat_toNat_lt hy, BitVec.ofNat_add_ofNat, ofNat_eq_iff hx hy]
    · exact (liftWord_updateMem mem hx).symm
    · rw [BitVec.ofNat_sub_ofNat_of_le _ _ hy (hsub rfl)]
end Sparse
namespace Sparse
theorem fits_update_reg {R B : Nat} (regs : Fin R → Nat) (r : Fin R) (v : Nat)
    (hregs : ∀ r, regs r<B) (hv : v<B) :
    ∀ i, Function.update regs r v i < B := by
  intro i
  by_cases h : i = r
  · subst i; simpa using hv
  · simpa [Function.update_of_ne h] using hregs i

theorem fits_update_mem {B : Nat} (mem : Nat → Nat) (x y : Nat)
    (hm : ∀ a, a<B → mem a<B) (hy : y<B) :
    ∀ i, i<B → (Function.update mem x y) i < B := by
  intro i hi
  by_cases h : i = x
  · subst i; simpa using hy
  · simpa [Function.update_of_ne h] using hm i hi

theorem fits_natStep {R B : Nat} (code : Array (Instr R)) (s : NatState R)
    (hf : Fits B s) (hs : SafeOp B code s) : Fits B (natStep code s) := by
  rcases s with ⟨pc,regs,mem⟩
  rcases hf with ⟨hr,hm⟩
  cases hcode : code[pc]? with
  | none => simpa [natStep,hcode,Fits] using And.intro hr hm
  | some ins =>
    rcases ins with ⟨op,dst,src₁,src₂,imm⟩
    specialize hs _ hcode
    have hop := op.isLt
    have hv := hs.1
    have hi : op.val=1 → imm<B := hs.2.1
    have ha : op.val=4 → regs src₁+regs src₂ < B := hs.2.2.1
    have hsub : op.val=5 → regs src₂ ≤ regs src₁ := hs.2.2.2
    have hreg1 := hr src₁
    have hreg2 := hr src₂
    unfold natStep
    simp only [hcode]
    interval_cases hvop : op.val <;> try omega
    all_goals simp only [hvop,Fits,Prod.snd]
    all_goals try exact ⟨hr,hm⟩
    · exact ⟨fits_update_reg regs dst imm hr (hi rfl),hm⟩
    · exact ⟨fits_update_reg regs dst (mem (regs src₁)) hr (hm _ hreg1),hm⟩
    · exact ⟨hr,fits_update_mem mem (regs src₁) (regs src₂) hm hreg2⟩
    · exact ⟨fits_update_reg regs dst _ hr (ha rfl),hm⟩
    · exact ⟨fits_update_reg regs dst _ hr (lt_of_le_of_lt (Nat.sub_le _ _) hreg1),hm⟩

theorem natRun_succ {R : Nat} (code : Array (Instr R)) (s : NatState R) (k : Nat) :
    natRun code s (k+1) = natStep code (natRun code s k) := rfl

theorem wordRun_succ {R w : Nat} (code : Array (Instr R)) (s : WordState R w) (k : Nat) :
    wordRun code s (k+1) = wordStep code (wordRun code s k) := rfl

theorem natRun_fits {R B : Nat} (code : Array (Instr R)) (s : NatState R) (k : Nat)
    (h0 : Fits B s)
    (hs : ∀ i<k, SafeOp B code (natRun code s i)) :
    Fits B (natRun code s k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [natRun_succ]
    exact fits_natStep _ _ (ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))) (hs k (Nat.lt_succ_self k))

theorem wordRun_lift {R w B : Nat} (code : Array (Instr R)) (s : NatState R) (k : Nat)
    (hB : B ≤ 2^w) (h0 : Fits B s)
    (hs : ∀ i<k, SafeOp B code (natRun code s i)) :
    wordRun code (liftWord w s) k = liftWord w (natRun code s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs' : ∀ i<k, SafeOp B code (natRun code s i) := fun i hi => hs i (Nat.lt_succ_of_lt hi)
    rw [wordRun_succ,natRun_succ,ih hs']
    exact wordStep_lift _ _ hB (natRun_fits _ _ _ h0 hs') (hs k (Nat.lt_succ_self k))

theorem liftWord_memory_read {R w B : Nat} (s : NatState R) (address : Nat)
    (hB : B ≤ 2^w) (hf : Fits B s) (ha : address < B) :
    ((liftWord w s).2.2 (BitVec.ofNat w address)).toNat = s.2.2 address := by
  simp only [liftWord, Prod.snd]
  rw [ofNat_toNat_lt (lt_of_lt_of_le ha hB), ofNat_toNat_lt (lt_of_lt_of_le (hf.2 _ ha) hB)]

theorem initialNatMemory_lt {n m D B : Nat} (adj : Fin n → List (Fin m))
    (active : Finset (Fin n)) (hn : n<B) (hm : m<B) (hD : D<B) (h1 : 1<B) :
    ∀ a, initialNatMemory D adj active a < B := by
  intro a
  unfold initialNatMemory
  split
  · exact hn
  · exact hm
  · exact hD
  · split
    · split <;> omega
    · dsimp
      split
      · split
        · rename_i j hj
          have := j.isLt
          omega
        · omega
      · omega

theorem initialNatFits {R n m D B : Nat} (adj : Fin n → List (Fin m)) (active : Finset (Fin n))
    (hn : n<B) (hm : m<B) (hD : D<B) (h1 : 1<B) :
    Fits B ((0, fun _ : Fin R => 0, initialNatMemory D adj active) : NatState R) :=
  ⟨fun _ => by change 0 < B; omega, fun a _ => initialNatMemory_lt adj active hn hm hD h1 a⟩

theorem initialWordMemory_eq {n m D w : Nat} (adj : Fin n → List (Fin m))
    (active : Finset (Fin n)) (address : BitVec w) :
    BitVec.ofNat w (initialNatMemory D adj active address.toNat) =
      (match address.toNat with
        | 0 => BitVec.ofNat w n
        | 1 => BitVec.ofNat w m
        | 2 => BitVec.ofNat w D
        | a+3 =>
          if hi : a<n then if (⟨a,hi⟩ : Fin n) ∈ active
                           then BitVec.ofNat w 1 else BitVec.ofNat w 0
          else
            let offset := a-n
            let i := offset/D
            let slot := offset%D
            if hi : i<n then
              match (adj ⟨i,hi⟩)[slot]? with
              | some j => BitVec.ofNat w (j.val+1)
              | none => BitVec.ofNat w 0
            else BitVec.ofNat w 0) := by
  unfold initialNatMemory
  split <;> try rfl
  split <;> try rfl
  · split <;> rfl
  · dsimp
    split <;> try rfl
    split <;> rfl

end Sparse
namespace Sparse
theorem log2_capacity (a : Nat) : a < 2^(Nat.log2 a+1) := by
  by_cases h : a=0
  · subst a; simp
  exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem width_alloc (n m D K wordFactor : Nat) (hK : K ≤ wordFactor)
    (hD : D+5 ≤ wordFactor) :
    let w := Nat.log2 (wordFactor*(n+m+1))+1
    K*(n+m+1) ≤ 2^w ∧
    outputBase n D+n ≤ 2^w ∧ m < 2^w ∧ n < 2^w ∧ D < 2^w := by
  dsimp
  have hcap := log2_capacity (wordFactor*(n+m+1))
  have hk := Nat.mul_le_mul_right (n+m+1) hK
  have hdm := Nat.mul_le_mul_right (n+m+1) hD
  have hd1 : D+5 ≤ wordFactor*(n+m+1) := by
    have := Nat.mul_le_mul_left wordFactor (show 1 ≤ n+m+1 by omega)
    simp at this
    omega
  have hpos : 0 < wordFactor := by omega
  have hnm : n+m+1 ≤ wordFactor*(n+m+1) := calc
    n+m+1 = 1*(n+m+1) := by simp
    _ ≤ wordFactor*(n+m+1) := Nat.mul_le_mul_right _ (by omega)
  have hn : n ≤ wordFactor*(n+m+1) := le_trans (by omega) hnm
  have hm : m ≤ wordFactor*(n+m+1) := le_trans (by omega) hnm
  have hout : outputBase n D+n ≤ wordFactor*(n+m+1) := by
    unfold outputBase adviceBase
    have hnD := Nat.mul_le_mul_left D (show n ≤ n+m+1 by omega)
    rw [Nat.add_mul] at hdm
    have h5 : 5*(n+m+1)=5*n+5*m+5 := by ring
    rw [h5] at hdm
    rw [Nat.mul_comm n D]
    omega
  exact ⟨le_trans hk hcap.le, le_trans hout hcap.le, lt_of_le_of_lt hm hcap,
    lt_of_le_of_lt hn hcap, by omega⟩

theorem time_alloc (n m q K t : Nat) (hn : n ≤ q*m)
    (ht : t ≤ K*(n+(n+3*m+1)+1)) :
    t ≤ (K*(2*q+5))*max 1 m := by
  have hmax1 : 1 ≤ max 1 m := le_max_left _ _
  have hmaxm : m ≤ max 1 m := le_max_right _ _
  have hinner : n+(n+3*m+1)+1 ≤ (2*q+5)*max 1 m := by
    calc
      n+(n+3*m+1)+1 ≤ q*m+(q*m+3*m+1)+1 := by omega
      _ = (2*q+3)*m+2*1 := by ring
      _ ≤ (2*q+3)*max 1 m+2*max 1 m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hmaxm) (Nat.mul_le_mul_left _ hmax1)
      _ = (2*q+5)*max 1 m := by ring
  calc
    t ≤ K*(n+(n+3*m+1)+1) := ht
    _ ≤ K*((2*q+5)*max 1 m) := Nat.mul_le_mul_left _ hinner
    _ = (K*(2*q+5))*max 1 m := by ring

theorem wordRun_output {R w B n m D t : Nat} (code : Array (Instr R))
    (adj : Fin n → List (Fin m)) (active : Finset (Fin n))
    (hB : B ≤ 2^w)
    (h0 : Fits B ((0, fun _ : Fin R => 0, initialNatMemory D adj active) : NatState R))
    (hs : ∀ k<t, SafeOp B code (natRun code (0, fun _ => 0, initialNatMemory D adj active) k))
    (hhalt : code.size ≤ (natRun code (0, fun _ => 0, initialNatMemory D adj active) t).1)
    (ha : ∀ i : {i : Fin n // i ∈ active}, outputBase n D+i.val.val < B)
    (hw : ∃ assign : {i : Fin n // i ∈ active} → Fin m, Function.Injective assign ∧
      ∀ i, assign i ∈ adj i.val ∧
      (natRun code (0, fun _ => 0, initialNatMemory D adj active) t).2.2
        (outputBase n D+i.val.val) = (assign i).val) :
    let initial : WordState R w := (0, fun _ => BitVec.ofNat w 0,
      fun x => BitVec.ofNat w (initialNatMemory D adj active x.toNat))
    let final := wordRun code initial t
    code.size ≤ final.1 ∧
    ∃ assign : {i : Fin n // i ∈ active} → Fin m, Function.Injective assign ∧
      ∀ i, assign i ∈ adj i.val ∧
      (final.2.2 (BitVec.ofNat w (outputBase n D+i.val.val))).toNat = (assign i).val := by
  dsimp only
  change code.size ≤ (wordRun code (liftWord w (0, fun _ => 0, initialNatMemory D adj active)) t).1 ∧ _
  have eqrun := wordRun_lift (w:=w) code (0,fun _=>0,initialNatMemory D adj active) t hB h0 hs
  -- Make the two occurrences use the same syntactic lift.
  change code.size ≤ (wordRun code (liftWord w (0, fun _ => 0, initialNatMemory D adj active)) t).1 ∧
    ∃ assign : {i : Fin n // i ∈ active} → Fin m, Function.Injective assign ∧
      ∀ i, assign i ∈ adj i.val ∧
      ((wordRun code (liftWord w (0, fun _ => 0, initialNatMemory D adj active)) t).2.2
        (BitVec.ofNat w (outputBase n D+i.val.val))).toNat = (assign i).val
  rw [eqrun]
  constructor
  · exact hhalt
  · rcases hw with ⟨assign,hinj,hassign⟩
    refine ⟨assign,hinj,fun i => ⟨(hassign i).1,?_⟩⟩
    rw [liftWord_memory_read _ _ hB (natRun_fits _ _ _ h0 hs) (ha i)]
    exact (hassign i).2

end Sparse
namespace Sparse
theorem fits_mono_regs_mem {R B B' : Nat} {s : NatState R} (h : Fits B s)
    (hle : B ≤ B') (hrest : ∀ a, B ≤ a → a<B' → s.2.2 a<B') :
    Fits B' s := by
  refine ⟨fun r => lt_of_lt_of_le (h.1 r) hle,fun a ha => ?_⟩
  by_cases hsmall : a<B
  · exact lt_of_lt_of_le (h.2 _ hsmall) hle
  · exact hrest a (by omega) ha

theorem safe_mono {R B B' : Nat} {code : Array (Instr R)} {s : NatState R}
    (h : SafeOp B code s) (hle : B ≤ B') : SafeOp B' code s := by
  intro ins hins
  rcases ins with ⟨op,dst,src₁,src₂,imm⟩
  specialize h _ hins
  exact ⟨h.1,fun hi => lt_of_lt_of_le (h.2.1 hi) hle,
    fun ha => lt_of_lt_of_le (h.2.2.1 ha) hle,h.2.2.2⟩

theorem size_bounds (n m D K : Nat) (hK : D+5 ≤ K) :
    outputBase n D+n ≤ K*(n+m+1) ∧ n<K*(n+m+1) ∧ m<K*(n+m+1) ∧
    D<K*(n+m+1) ∧ 1<K*(n+m+1) := by
  have hk := Nat.mul_le_mul_right (n+m+1) hK
  have hD := Nat.mul_le_mul_left D (show n ≤ n+m+1 by omega)
  have hDD : D ≤ D*(n+m+1) := calc
    D = D*1 := by simp
    _ ≤ D*(n+m+1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul] at hk
  have h5 : 5*(n+m+1)=5*n+5*m+5 := by ring
  rw [h5] at hk
  unfold outputBase adviceBase
  rw [Nat.mul_comm n D]
  omega

theorem initialWord_exact {n m D R w : Nat}
    (adj : Fin n → List (Fin m)) (active : Finset (Fin n)) :
    (liftWord w ((0, fun _ : Fin R => 0, initialNatMemory D adj active) : NatState R)) =
      (0, fun _ => BitVec.ofNat w 0, fun address =>
        match address.toNat with
        | 0 => BitVec.ofNat w n
        | 1 => BitVec.ofNat w m
        | 2 => BitVec.ofNat w D
        | a+3 =>
          if hi : a<n then if (⟨a,hi⟩ : Fin n) ∈ active
                           then BitVec.ofNat w 1 else BitVec.ofNat w 0
          else
            let offset := a-n
            let i := offset/D
            let slot := offset%D
            if hi : i<n then
              match (adj ⟨i,hi⟩)[slot]? with
              | some j => BitVec.ofNat w (j.val+1)
              | none => BitVec.ofNat w 0
            else BitVec.ofNat w 0) := by
  unfold liftWord
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext address
      exact initialWordMemory_eq adj active address

-- Fully parameterized endpoint adapter; the actual natural RAM correctness and safe execution
-- are the separate, non-circular obligations of the fixed-code helper.
theorem wordRAM_adapter {R n m D K q t wordFactor : Nat} (code : Array (Instr R))
    (adj : Fin n → List (Fin m)) (active : Finset (Fin n)) (hK : D+5 ≤ K)
    (hW : K≤wordFactor) (hnm : n≤q*m)
    (ht : t≤K*(n+(n+3*m+1)+1))
    (hsafe : ∀ i<t, SafeOp (K*(n+m+1)) code
      (natRun code (0,fun _=>0,initialNatMemory D adj active) i))
    (hhalt : code.size ≤ (natRun code (0,fun _=>0,initialNatMemory D adj active) t).1)
    (hassign : ∃ assign : {i : Fin n // i∈active} → Fin m, Function.Injective assign ∧
      ∀ i, assign i∈adj i.val ∧
      (natRun code (0,fun _=>0,initialNatMemory D adj active) t).2.2
        (outputBase n D+i.val.val) = (assign i).val) :
    let w := Nat.log2 (wordFactor*(n+m+1))+1
    outputBase n D+n ≤ 2^w ∧ m<2^w ∧ n<2^w ∧ D<2^w ∧
    t≤(K*(2*q+5))*max 1 m ∧
    let final := wordRun code (liftWord w ((0,fun _=>0,initialNatMemory D adj active) : NatState R)) t
    code.size ≤ final.1 ∧
    ∃ assign : {i : Fin n // i∈active} → Fin m, Function.Injective assign ∧
      ∀ i, assign i∈adj i.val ∧
        (final.2.2 (BitVec.ofNat w (outputBase n D+i.val.val))).toNat=(assign i).val := by
  let w := Nat.log2 (wordFactor*(n+m+1))+1
  have hwa := width_alloc n m D K wordFactor hW (le_trans hK hW)
  have hsa := size_bounds n m D K hK
  have h0 := initialNatFits (R:=R) adj active hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 hsa.2.2.2.2
  have ha : ∀ i : {i : Fin n // i∈active}, outputBase n D+i.val.val < K*(n+m+1) := by
    intro i
    have := i.val.isLt
    have := hsa.1
    omega
  have hoff := wordRun_output (w:=w) code adj active hwa.1 h0 hsafe hhalt ha hassign
  exact ⟨hwa.2.1,hwa.2.2.1,hwa.2.2.2.1,hwa.2.2.2.2,
    time_alloc n m q K t hnm ht, hoff⟩

end Sparse


theorem SparseCompaction : (
∀ C : Real, 1 ≤ C →
  ∃ (leftDegree rightDegree timeFactor wordFactor registerCount : Nat),
    let Register := Fin registerCount
    let Instruction := Fin 15 × Register × Register × Register × Nat
    ∃ code : Array Instruction,
      0 < wordFactor ∧
      ∀ n m : Nat, (n : Real) ≤ C * (m : Real) →
        ∃ adj : Fin n → List (Fin m),
          (∀ i, (adj i).Nodup ∧ (adj i).length ≤ leftDegree) ∧
          (∀ j : Fin m,
            (Finset.filter (fun i : Fin n => j ∈ adj i) Finset.univ).card ≤ rightDegree) ∧
          let w := Nat.log2 (wordFactor * (n + m + 1)) + 1
          let Word := BitVec w
          let word := BitVec.ofNat w
          let Registers := Register → Word
          let Memory := Word → Word
          let State := Nat × Registers × Memory
          let adviceBase := 3 + n
          let outputBase := adviceBase + n * leftDegree
          outputBase + n ≤ 2 ^ w ∧ m < 2 ^ w ∧ n < 2 ^ w ∧ leftDegree < 2 ^ w ∧
          let step : State → State := fun (pc, regs, mem) =>
            match code[pc]? with
            | none => (pc, regs, mem)
            | some (op, dst, src₁, src₂, immediate) =>
              let x := regs src₁
              let y := regs src₂
              let storeRegister := fun v : Word =>
                (pc + 1, Function.update regs dst v, mem)
              let branch := fun target : Nat => (target, regs, mem)
              match op.val with
              | 0 => branch code.size
              | 1 => storeRegister (word immediate)
              | 2 => storeRegister (mem x)
              | 3 => (pc + 1, regs, Function.update mem x y)
              | 4 => storeRegister (x + y)
              | 5 => storeRegister (x - y)
              | 6 => storeRegister (BitVec.and x y)
              | 7 => storeRegister (BitVec.or x y)
              | 8 => storeRegister (BitVec.xor x y)
              | 9 => storeRegister (BitVec.not x)
              | 10 => storeRegister (BitVec.shiftLeft x (BitVec.toNat y))
              | 11 => storeRegister (BitVec.ushiftRight x (BitVec.toNat y))
              | 12 => branch (if x = y then immediate else pc + 1)
              | 13 => branch (if BitVec.toNat x < BitVec.toNat y then immediate else pc + 1)
              | _ => branch immediate
          ∀ active : Finset (Fin n), active.card ≤ m / 2 →
            let initialMemory : Memory := fun address =>
              match BitVec.toNat address with
              | 0 => word n
              | 1 => word m
              | 2 => word leftDegree
              | a + 3 =>
                if hi : a < n then
                  if (⟨a, hi⟩ : Fin n) ∈ active then word 1 else word 0
                else
                  let offset := a - n
                  let i := offset / leftDegree
                  let slot := offset % leftDegree
                  if hi : i < n then
                    match (adj ⟨i, hi⟩)[slot]? with
                    | some j => word (j.val + 1)
                    | none => word 0
                  else word 0
            let initial : State := (0, fun _ => word 0, initialMemory)
            ∃ t : Nat, t ≤ timeFactor * max 1 m ∧
              let final : State := Nat.rec initial (fun _ state => step state) t
              code.size ≤ final.1 ∧
              ∃ assign : {i : Fin n // i ∈ active} → Fin m,
                Function.Injective assign ∧
                ∀ i, assign i ∈ adj i.val ∧
                  BitVec.toNat (final.2.2 (word (outputBase + i.val.val))) = (assign i).val
) :=
(by
  intro C hC
  obtain ⟨q,hq⟩ := exists_nat_ge C
  have hqp : 0 < q := by
    by_contra! hn
    have hzero : q = 0 := by omega
    subst q
    norm_num at hq
    linarith
  obtain ⟨D,E,hD,hgraph⟩ := SparseCount.expander q hqp
  let K := SparseRam.factor D
  have hK : D+5 ≤ K := by unfold K SparseRam.factor; omega
  refine ⟨D,E,K*(2*q+5),K,20,SparseRam.code,by omega,?_⟩
  intro n m hn
  have hnq : n ≤ q*m := by
    exact_mod_cast (hn.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg m)))
  obtain ⟨adj,hl,hr,he⟩ := hgraph n m hnq
  refine ⟨adj,hl,hr,?_⟩
  obtain ⟨_,ha0,ha1,ha2,ha3⟩ := Sparse.width_alloc n m D K K le_rfl hK
  refine ⟨ha0,ha1,ha2,ha3,?_⟩
  intro step act ha
  let T := n+3*m+1
  have hb (k : Nat) := SparsePrice.run_bound adj act he ha k
  have hcarry : ∀ k<T,∀ i,(Sparse.run adj act k).carry=some i → adj i≠[] := by
    intro k hk i hi
    have hh := SparsePrice.inv_run adj act he ha k
    exact SparsePrice.nonempty_adj adj he act ha ((hh.processed i).mpr (Or.inl hi)).1
  have hc := SparsePrice.run_complete adj act he ha
  obtain ⟨t,ht,hh,ho,_,hsafe⟩ := SparseRam.simulate_safe_halt adj act hD
    (fun i => (hl i).2) T (fun k _ => (hb k).1) hcarry
    (fun k _ => (hb k).2) hc.1
  obtain ⟨assign,hinj,hasa⟩ := hc.2
  have hfassign : ∃ f : {i : Fin n // i∈act} → Fin m, Function.Injective f ∧
      ∀ i, f i∈adj i.val ∧
      (Sparse.natRun SparseRam.code (0,fun _=>0,Sparse.initialNatMemory D adj act) t).2.2
        (Sparse.outputBase n D+i.val.val) = (f i).val := by
    refine ⟨assign,hinj,fun i => ⟨(hasa i).1,?_⟩⟩
    rw [ho i.val]
    exact (hasa i).2
  have ws := Sparse.wordRAM_adapter SparseRam.code adj act hK (le_rfl : K≤K)
    hnq ht hsafe hh hfassign
  refine ⟨t,ws.2.2.2.2.1,?_⟩
  have hw := ws.2.2.2.2.2
  have hs : step = Sparse.wordStep (w:=Nat.log2 (K*(n+m+1))+1) SparseRam.code := by
    funext st
    rcases st with ⟨pc,regs,mem⟩
    simp only [step, Sparse.wordStep]
    cases h : SparseRam.code[pc]? with
    | none => rfl
    | some ins =>
      rcases ins with ⟨op,dst,src₁,src₂,imm⟩
      fin_cases op <;> rfl
  rw [hs]
  simpa only [Sparse.initialWord_exact, Sparse.wordRun, Sparse.outputBase,Sparse.adviceBase] using hw
)
