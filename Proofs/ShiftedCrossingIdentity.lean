import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option maxHeartbeats 2000000

/- The source Lemma 12.3 uses an integral exterior pairing, finite cutoff states, Pascal Gram inversion and grading asymptotics. OpenAI Geom Theorem 4.1 pp16–19 (pinned 25d68c071b4859f800ddbe07a3d51f37830104d2, PDF blob 454c78cb02f90e80dd10cfa59c3e46ea16a5b818) was inspected for design inspiration only. Actual identities below independently proved using pinned Mathlib. No imported OpenAI proof; finite Chernoff sandwich replaces infinite probability normalization. -/












































set_option maxHeartbeats 4000000
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace ShiftedWick
abbrev State := Finset Nat

def W (I : State) : Nat := ∑ i ∈ I, (2*i+1)

def States (w : Nat) : Finset State :=
  ((Finset.range (w+1)).powerset).filter (fun I => W I ≤ w)

def countBelow (j : Nat) (I : State) := (I.filter (· < j)).card

def signAt (j : Nat) (I : State) : Int := (-1)^countBelow j I

theorem signAt_sq (j : Nat) (I : State) : signAt j I * signAt j I = 1 := by
  unfold signAt
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem count_insert (i j : Nat) (I : State) (hj : j ∉ I) :
    countBelow i (insert j I) = countBelow i I + if j < i then 1 else 0 := by
  classical
  by_cases h : j < i
  · simp [countBelow, Finset.filter_insert, h, Finset.card_insert_of_notMem, hj, Nat.add_comm]
  · simp [countBelow, Finset.filter_insert, h]

theorem count_erase (i j : Nat) (I : State) (hj : j ∈ I) :
    countBelow i I = countBelow i (I.erase j) + if j < i then 1 else 0 := by
  have h := count_insert i j (I.erase j) (Finset.notMem_erase j I)
  rw [Finset.insert_erase hj] at h
  exact h

theorem sign_insert (i j : Nat) (I : State) (hj : j ∉ I) :
    signAt i (insert j I) = signAt i I * if j < i then -1 else 1 := by
  unfold signAt
  rw [count_insert i j I hj, pow_add]
  by_cases h : j < i <;> simp [h]

theorem sign_erase (i j : Nat) (I : State) (hj : j ∈ I) :
    signAt i (I.erase j) = signAt i I * if j < i then -1 else 1 := by
  have q := sign_insert i j (I.erase j) (Finset.notMem_erase j I)
  rw [Finset.insert_erase hj] at q
  by_cases h : j < i <;> simp [h] at q ⊢ <;> omega

inductive Op where
  | create (i : Nat)
  | delete (i : Nat)
  deriving DecidableEq

def step (op : Op) (I : State) : Int × State :=
  match op with
  | .create i => if i ∈ I then (0,I) else (signAt i I, insert i I)
  | .delete i => if i ∈ I then (signAt i I, I.erase i) else (0,I)

def coeff (op : Op) (α β : State) : Int :=
  if α = (step op β).2 then (step op β).1 else 0

def two (a b : Op) (α β : State) : Int :=
  (step b β).1 * coeff a α (step b β).2

theorem create_self_zero (i : Nat) (α β : State) :
    two (.create i) (.create i) α β = 0 := by
  by_cases hi : i ∈ β <;> simp [two, coeff, step, hi]

theorem delete_self_zero (i : Nat) (α β : State) :
    two (.delete i) (.delete i) α β = 0 := by
  by_cases hi : i ∈ β <;> simp [two, coeff, step, hi]

theorem mixed_same (i : Nat) (α β : State) :
    two (.delete i) (.create i) α β +
      two (.create i) (.delete i) α β = if α = β then 1 else 0 := by
  by_cases hi : i ∈ β
  · simp only [two, coeff, step, hi, ↓reduceIte, Prod.fst, Prod.snd,
      Finset.notMem_erase, Finset.insert_erase hi, zero_mul, zero_add]
    rw [sign_erase i i β hi]
    simp only [lt_self_iff_false, ↓reduceIte, mul_one]
    split <;> simp [signAt_sq]
  · simp only [two, coeff, step, hi, ↓reduceIte, Prod.fst, Prod.snd,
      Finset.mem_insert_self, Finset.erase_insert_eq_erase, Finset.erase_eq_of_notMem hi,
      zero_mul, add_zero]
    rw [sign_insert i i β hi]
    simp only [lt_self_iff_false, ↓reduceIte, mul_one]
    split <;> simp [signAt_sq]




theorem create_distinct (i j : Nat) (hij : i ≠ j) (α β : State) :
    two (.create i) (.create j) α β + two (.create j) (.create i) α β = 0 := by
  by_cases hi : i ∈ β <;> by_cases hj : j ∈ β <;>
    simp [two, coeff, step, hi, hj, hij, Ne.symm hij]
  rw [sign_insert i j β hj, sign_insert j i β hi, Finset.insert_comm i j]
  by_cases h : α = insert j (insert i β)
  · simp [h]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]; ring
    · simp [hgt, Nat.not_lt_of_ge (Nat.le_of_lt hgt)]; ring
  · simp [h]

theorem delete_distinct (i j : Nat) (hij : i ≠ j) (α β : State) :
    two (.delete i) (.delete j) α β + two (.delete j) (.delete i) α β = 0 := by
  by_cases hi : i ∈ β <;> by_cases hj : j ∈ β <;>
    simp [two, coeff, step, hi, hj, hij, Ne.symm hij]
  rw [sign_erase i j β hj, sign_erase j i β hi, Finset.erase_right_comm]
  by_cases h : α = (β.erase i).erase j
  · simp [h]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]; ring
    · simp [hgt, Nat.not_lt_of_ge (Nat.le_of_lt hgt)]; ring
  · simp [h]

theorem mixed_distinct (i j : Nat) (hij : i ≠ j) (α β : State) :
    two (.delete i) (.create j) α β + two (.create j) (.delete i) α β = 0 := by
  by_cases hi : i ∈ β <;> by_cases hj : j ∈ β <;>
    simp [two, coeff, step, hi, hj, hij, Ne.symm hij]
  rw [sign_insert i j β hj, sign_erase j i β hi, Finset.erase_insert_of_ne (Ne.symm hij)]
  by_cases h : α = insert j (β.erase i)
  · simp [h]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]; ring
    · simp [hgt, Nat.not_lt_of_ge (Nat.le_of_lt hgt)]; ring
  · simp [h]






theorem W_insert (I : State) (i : Nat) (hi : i ∉ I) :
    W (insert i I) = W I + (2*i+1) := by
  simp [W, Finset.sum_insert hi, Nat.add_comm]

theorem W_erase (I : State) (i : Nat) (hi : i ∈ I) :
    W I = W (I.erase i) + (2*i+1) := by
  have h := W_insert (I.erase i) i (Finset.notMem_erase i I)
  rwa [Finset.insert_erase hi] at h

theorem mem_States (I : State) (w : Nat) : I ∈ States w ↔ W I ≤ w := by
  classical
  simp only [States, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hw i hi
  have hb : 2*i+1 ≤ W I := Finset.single_le_sum (f := fun i : Nat => 2*i+1)
    (fun j _ => Nat.zero_le _) hi
  exact Finset.mem_range.mpr (by omega)

def mode : Op → Nat
  | .create i | .delete i => i

def delta : Op → Int
  | .create i => (2*i+1 : Int)
  | .delete i => -(2*i+1 : Int)

theorem W_step (op : Op) (I : State) (h : (step op I).1 ≠ 0) :
    (W (step op I).2 : Int) = (W I : Int) + delta op := by
  cases op with
  | create i =>
    by_cases hi : i ∈ I
    · simp [step, hi] at h
    · simp [step, hi, delta, W_insert I i hi]
  | delete i =>
    by_cases hi : i ∈ I
    · have hw := W_erase I i hi
      simp [step, hi, delta]
      omega
    · simp [step, hi] at h

/-- Operators listed left-to-right act from right to left. -/
def run : List Op → State → Int × State
  | [], I => (1,I)
  | op::ops, I =>
    let p := run ops I
    let q := step op p.2
    (q.1*p.1, q.2)

theorem W_run (ops : List Op) (I : State) (h : (run ops I).1 ≠ 0) :
    (W (run ops I).2 : Int) = (W I : Int) + (ops.map delta).sum := by
  induction ops with
  | nil => simp [run]
  | cons op ops ih =>
    change (step op (run ops I).2).1 * (run ops I).1 ≠ 0 at h
    have h1 := (mul_ne_zero_iff.mp h).1
    have h2 := (mul_ne_zero_iff.mp h).2
    change (W (step op (run ops I).2).2 : Int) = _
    rw [W_step _ _ h1, ih h2]
    simp; ring

def isCreate : Op → Bool
  | .create _ => true
  | .delete _ => false

def normal (ops : List Op) := ops.filter isCreate ++ ops.filter (fun o => !isCreate o)

def inversionCount : List Op → Nat
  | [] => 0
  | op::ops => inversionCount ops + if isCreate op then 0 else (ops.filter isCreate).length

def gbinom (op : Op) (i : Nat) : Int :=
  match op with
  | .create j => j.choose i
  | .delete j => (-1)^i * ((j+i).choose i : Int)

def fieldChoices (α β : State) (i : Nat) : List (Nat × Op) :=
  (α.sort (· ≤ ·)).map (fun j => (i, Op.create j)) ++
  (β.sort (· ≤ ·)).map (fun j => (i, Op.delete j))

def choices (α β : State) : List Nat → List (List (Nat × Op))
  | [] => [[]]
  | i::is => (fieldChoices α β i).flatMap fun o => (choices α β is).map (o::·)

def termCoeff (α β : State) (ts : List (Nat × Op)) : Int :=
  let ops := ts.map Prod.snd
  let p := run (normal ops) β
  if α = p.2 then (-1)^inversionCount ops *
    ((ts.map (fun t => gbinom t.2 t.1)).prod) * p.1 else 0

def V (I α β : State) : Int :=
  ((choices α β (I.sort (· ≤ ·))).map (termCoeff α β)).sum

theorem sum_delta_normal (ops : List Op) :
    ((normal ops).map delta).sum = (ops.map delta).sum := by
  unfold normal
  simp only [List.map_append, List.sum_append]
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op <;> simp only [List.filter_cons, isCreate, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem term_grade (α β : State) (ts : List (Nat × Op))
    (h : termCoeff α β ts ≠ 0) :
    (W α : Int) - W β = ((ts.map Prod.snd).map delta).sum := by
  unfold termCoeff at h
  dsimp only at h
  split at h
  next heq =>
    have hr := (mul_ne_zero_iff.mp h).2
    have hw := W_run _ β hr
    rw [← heq, sum_delta_normal] at hw
    omega
  next => contradiction

def exponentTwice (I α β : State) : Int := (W α : Int) - W β - W I

/-- A monomial assigned by an actual normal-block summand has the source exponent. -/
theorem term_exponent (I α β : State) (ts : List (Nat × Op))
    (h : termCoeff α β ts ≠ 0)
    (hI : (ts.map (fun t => (2*(t.1 : Int)+1))).sum = W I) :
    (ts.map (fun t => delta t.2 - (2*(t.1 : Int)+1))).sum = exponentTwice I α β := by
  have hg := term_grade α β ts h
  have hsum : ∀ ls : List (Nat × Op),
      (ls.map (fun t => delta t.2 - (2*(t.1 : Int)+1))).sum =
      ((ls.map Prod.snd).map delta).sum - (ls.map (fun t => 2*(t.1 : Int)+1)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons t ls ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsum, hI, ← hg]
  rfl






/-- Laurent coefficient at infinity of (z-1)^(-(l+1)). -/
def poleInf (l : Nat) (k : Int) : Int :=
  if k ≤ -(l : Int)-1 then ((Int.toNat (-k-1)).choose l : Int) else 0

/-- Laurent coefficient at zero of (z-1)^(-(l+1)). -/
def poleZero (l : Nat) (k : Int) : Int :=
  if 0 ≤ k then (-1)^(l+1) * (((Int.toNat k)+l).choose l : Int) else 0

def mulZm1 (f : Int → Int) (k : Int) : Int := f (k-1) - f k

theorem poleInf_step (l : Nat) (k : Int) :
    mulZm1 (poleInf (l+1)) k = poleInf l k := by
  unfold mulZm1 poleInf
  by_cases hb : k ≤ -(l : Int)-2
  · have h1 : k-1 ≤ -((l+1 : Nat) : Int)-1 := by omega
    have h2 : k ≤ -((l+1 : Nat) : Int)-1 := by omega
    have h3 : k ≤ -(l : Int)-1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have h4 : Int.toNat (-(k-1)-1) = Int.toNat (-k-1)+1 := by omega
    rw [h4, Nat.choose_succ_succ]
    push_cast
    ring
  · by_cases h : k = -(l:Int)-1
    · subst k
      have h1 : -(l:Int)-1-1 ≤ -((l+1 : Nat) : Int)-1 := by omega
      have h2 : ¬ (-(l:Int)-1 ≤ -((l+1 : Nat) : Int)-1) := by omega
      have h3 : -(l:Int)-1 ≤ -(l:Int)-1 := le_rfl
      simp only [h1,h2,h3, ↓reduceIte]
      have h4 : Int.toNat (-(-(l:Int)-1-1)-1) = l+1 := by omega
      have h5 : Int.toNat (-(-(l:Int)-1)-1) = l := by omega
      rw [h4,h5]
      simp
    · have h1 : ¬ (k-1 ≤ -((l+1 : Nat) : Int)-1) := by omega
      have h2 : ¬ (k ≤ -((l+1 : Nat) : Int)-1) := by omega
      have h3 : ¬ (k ≤ -(l:Int)-1) := by omega
      simp only [h1,h2,h3, ↓reduceIte, sub_self]

theorem poleZero_step (l : Nat) (k : Int) :
    mulZm1 (poleZero (l+1)) k = poleZero l k := by
  unfold mulZm1 poleZero
  by_cases h : 0 < k
  · have h1 : 0 ≤ k-1 := by omega
    have h2 : 0 ≤ k := by omega
    simp only [h1,h2, ↓reduceIte]
    have h3 : Int.toNat (k-1)+(l+1) = Int.toNat k+l := by omega
    have h4 : Int.toNat k+(l+1) = (Int.toNat k+l)+1 := by omega
    rw [h3,h4,Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring
  · by_cases hk : k = 0
    · subst k
      simp [pow_succ]
    · have h1 : ¬ (0 ≤ k-1) := by omega
      have h2 : ¬ (0 ≤ k) := by omega
      simp only [h1,h2, ↓reduceIte, sub_self]

theorem pole_diff_base (k : Int) : poleInf 0 k - poleZero 0 k = 1 := by
  unfold poleInf poleZero
  by_cases h : k ≤ -1
  · have hn : ¬ (0 ≤ k) := by omega
    simp [h,hn]
  · have hp : 0 ≤ k := by omega
    simp [h,hp]

def multPow : Nat → (Int → Int) → Int → Int
  | 0, f => f
  | n+1, f => multPow n (mulZm1 f)

theorem multPow_inf (n : Nat) (l : Nat) :
    multPow n (poleInf (l+n)) = poleInf l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : mulZm1 (poleInf (l+n+1)) = poleInf (l+n) :=
      funext (poleInf_step (l+n))
    simp only [multPow, Nat.add_succ, hh, ih]

theorem multPow_zero (n : Nat) (l : Nat) :
    multPow n (poleZero (l+n)) = poleZero l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : mulZm1 (poleZero (l+n+1)) = poleZero (l+n) :=
      funext (poleZero_step (l+n))
    simp only [multPow, Nat.add_succ, hh, ih]

theorem residue_scalar (l : Nat) (k : Int) :
    multPow l (poleInf l) k - multPow l (poleZero l) k = 1 := by
  simpa only [Nat.zero_add, multPow_inf, multPow_zero] using
    (show multPow l (poleInf (0+l)) k - multPow l (poleZero (0+l)) k = 1 by
      rw [multPow_inf, multPow_zero, pole_diff_base])




theorem choose_pair (r i j : Nat) :
    (r+i).choose i * r.choose j =
      (i+j).choose i * (r+i).choose (i+j) := by
  have h := Nat.choose_mul (n := r+i) (k := i+j) (s := i) (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h
  linarith [h]

/-- First contraction coefficient, using actual deletion/creation binomials. -/
def contractionInf (i j : Nat) (k : Int) : Int :=
  if k ≤ -(i:Int)-1 then
    let r := Int.toNat (-k-1-i)
    gbinom (.delete r) i * gbinom (.create r) j
  else 0

/-- Negative reversed contraction coefficient (the odd block swap sign). -/
def contractionZero (i j : Nat) (k : Int) : Int :=
  if -(i:Int) ≤ k then
    let r := Int.toNat (k+i)
    (-1 : Int) * (gbinom (.create r) i * gbinom (.delete r) j)
  else 0

theorem contractionInf_closed (i j : Nat) (k : Int) :
    contractionInf i j k =
      (-1)^i * ((i+j).choose i : Int) * poleInf (i+j) k := by
  unfold contractionInf poleInf
  by_cases h : k ≤ -((i+j : Nat) : Int)-1
  · have h1 : k ≤ -(i:Int)-1 := by omega
    simp only [h,h1,↓reduceIte,gbinom]
    have hr : Int.toNat (-k-1-i)+i = Int.toNat (-k-1) := by omega
    have hh := congrArg (fun x : Nat => (x : Int)) (choose_pair (Int.toNat (-k-1-i)) i j)
    push_cast at hh
    rw [← hr]
    calc
      _ = (-1)^i * (((Int.toNat (-k-1-i)+i).choose i : Int) * ((Int.toNat (-k-1-i)).choose j : Int)) := by ring
      _ = _ := by rw [hh]; ring
  · by_cases h1 : k ≤ -(i:Int)-1
    · simp only [h1,h,↓reduceIte,gbinom,mul_zero]
      have hz : (Int.toNat (-k-1-i)).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]; simp
    · simp only [h1,h,↓reduceIte,mul_zero]

theorem contractionZero_closed (i j : Nat) (k : Int) :
    contractionZero i j k =
      (-1)^i * ((i+j).choose i : Int) * poleZero (i+j) k := by
  unfold contractionZero poleZero
  by_cases h : 0 ≤ k
  · have h1 : -(i:Int) ≤ k := by omega
    simp only [h,h1,↓reduceIte,gbinom]
    have hr : Int.toNat (k+i)+j = Int.toNat k+(i+j) := by omega
    have hh := congrArg (fun x : Nat => (x : Int)) (choose_pair (Int.toNat (k+i)) j i)
    push_cast at hh
    have hs : (i+j).choose j = (i+j).choose i := Nat.choose_symm_add.symm
    rw [Nat.add_comm j i, hs] at hh
    rw [← hr]
    rw [show i+j+1 = (i+j)+1 by rfl, pow_succ, pow_add]
    have hp : (-1:Int)^i * (-1)^i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      _ = - ((-1)^j * (((Int.toNat (k+i)+j).choose j : Int) * ((Int.toNat (k+i)).choose i : Int))) := by ring
      _ = _ := by rw [hh]; ring_nf; rw [show (-1 : Int) ^ (i*2) = 1 by rw [← mul_comm 2 i, pow_mul]; norm_num]; ring
  · by_cases h1 : -(i:Int) ≤ k
    · simp only [h1,h,↓reduceIte,gbinom,mul_zero]
      have hz : (Int.toNat (k+i)).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]; simp
    · simp only [h1,h,↓reduceIte,mul_zero]





theorem mulPow_eq_sum (n : Nat) (f : Int → Int) (k : Int) :
    multPow n f k = ∑ a ∈ Finset.range (n+1),
      (-1 : Int)^(n-a) * (n.choose a : Int) * f (k-a) := by
  induction n generalizing f k with
  | zero => simp [multPow]
  | succ n ih =>
    rw [multPow, ih]
    unfold mulZm1
    let A (a : Nat) : Int := (-1 : Int)^(n-a) * (n.choose a : Int)
    change (∑ a ∈ Finset.range (n+1), A a * (f (k-a-1) - f (k-a))) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hfirst :
        ∑ a ∈ Finset.range (n+1), A a * f (k-a-1) =
        (∑ a ∈ Finset.range n, A a * f (k-a-1)) + f (k-(n+1 : Nat)) := by
      rw [Finset.sum_range_succ]
      have hk : k-(n:Int)-1 = k-(n+1:Nat) := by push_cast; ring
      simp only [A,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul,hk]
    have hsecond :
        ∑ a ∈ Finset.range (n+1), A a * f (k-a) =
        (∑ a ∈ Finset.range n, A (a+1) * f (k-(a+1 : Nat))) +
          A 0 * f k := by
      rw [Finset.sum_range_succ']
      simp
    rw [hfirst,hsecond]
    let B (a : Nat) : Int := (-1 : Int)^(n+1-a) * ((n+1).choose a : Int)
    change _ = ∑ a ∈ Finset.range (n+1+1), B a * f (k-a)
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∀ a ∈ Finset.range n,
        A a * f (k-a-1) - A (a+1) * f (k-(a+1 : Nat)) = B (a+1) * f (k-(a+1 : Nat)) := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      have hk : k-a-1 = k-(a+1:Nat) := by omega
      rw [hk]
      dsimp [A,B]
      rw [show n+1-(a+1)=n-a by omega,
        show n-a=n-(a+1)+1 by omega, pow_succ, Nat.choose_succ_succ]
      push_cast; ring
    have hm := Finset.sum_congr rfl hmid
    simp only [Finset.sum_sub_distrib] at hm
    rw [← hm]
    simp only [A,B, Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
      Nat.sub_self, pow_zero, Nat.choose_self, one_mul, Int.ofNat_zero, sub_zero]
    rw [pow_succ]
    ring




theorem multPow_scale (l : Nat) (c : Int) (f : Int → Int) (k : Int) :
    multPow l (fun x => c*f x) k = c*multPow l f k := by
  rw [mulPow_eq_sum, mulPow_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem contraction_residue (i j : Nat) (k : Int) :
    (∑ a ∈ Finset.range (i+j+1), (-1:Int)^(i+j-a) * ((i+j).choose a : Int) *
        contractionInf i j (k-a)) -
      (∑ a ∈ Finset.range (i+j+1), (-1:Int)^(i+j-a) * ((i+j).choose a : Int) *
        contractionZero i j (k-a)) = (-1)^i * ((i+j).choose i : Int) := by
  rw [← mulPow_eq_sum, ← mulPow_eq_sum]
  have hi := funext (contractionInf_closed i j)
  have hz := funext (contractionZero_closed i j)
  rw [hi,hz,multPow_scale,multPow_scale,← mul_sub,residue_scalar,mul_one]




theorem fieldChoices_fst {α β : State} {i : Nat} {t : Nat × Op}
    (h : t ∈ fieldChoices α β i) : t.1 = i := by
  simp only [fieldChoices,List.mem_append,List.mem_map] at h
  rcases h with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> rfl

theorem choices_fields (α β : State) (is : List Nat) (ts : List (Nat×Op))
    (h : ts ∈ choices α β is) : ts.map Prod.fst = is := by
  induction is generalizing ts with
  | nil => simp [choices] at h; simp [h]
  | cons i is ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o,ho,ls,hls,rfl⟩ := h
    simp only [List.map_cons,ih ls hls,fieldChoices_fst ho]

theorem term_exponent_of_choice (I α β : State) (ts : List (Nat × Op))
    (ht : ts ∈ choices α β (I.sort (· ≤ ·)))
    (h : termCoeff α β ts ≠ 0) :
    ((ts.map (fun t => delta t.2 - (2*(t.1 : Int)+1))).sum =
      exponentTwice I α β) ∧ ∃ e : Int, exponentTwice I α β = 2*e := by
  have hfields := choices_fields α β _ ts ht
  have hI : (ts.map (fun t => (2*(t.1 : Int)+1))).sum = W I := by
    rw [show ts.map (fun t => 2*(t.1 : Int)+1) =
      (ts.map Prod.fst).map (fun i : Nat => 2*(i : Int)+1) by simp]
    rw [hfields]
    change ((I.sort (· ≤ ·)).map (fun i : Nat => 2*(i : Int)+1)).sum = _
    have hs : (((I.sort (· ≤ ·)).map (fun i : Nat => 2*(i : Int)+1)).sum : Int) =
        ∑ i ∈ I, (2*(i : Int)+1) := by
      change ((↑(I.sort (· ≤ ·)) : Multiset Nat).map (fun i : Nat => 2*(i : Int)+1)).sum = _
      rw [Finset.sort_eq]; rfl
    rw [hs]
    unfold W
    push_cast; rfl
  have hh := term_exponent I α β ts h hI
  refine ⟨hh,?_⟩
  rw [← hh]
  clear hh hI hfields h ht
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨e,he⟩ := ih
    rcases t with ⟨i,op⟩
    cases op with
    | create j =>
      refine ⟨e+(j:Int)-i,?_⟩
      simp only [List.map_cons,List.sum_cons]; rw [he]; simp only [delta]; ring
    | delete j =>
      refine ⟨e-(j:Int)-i-1,?_⟩
      simp only [List.map_cons,List.sum_cons]; rw [he]; simp only [delta]; ring




theorem cutoff_plus {I J α σ : State} {E H a l : Nat} {s : Int}
    (hα : W α ≤ E) (hJ : W J ≤ H) (ha : a ≤ l)
    (hl : 2*l+2 = W I+W J)
    (hσ : (W σ : Int) = W α - (W I : Int) + 2*(a+s+1)) :
    σ ∈ States (Int.toNat ((E : Int)+H+2*s)) := by
  rw [mem_States]
  omega

theorem cutoff_minus {I J β σ : State} {E H a : Nat} {s : Int}
    (hβ : W β ≤ E) (hI : W I ≤ H)
    (hσ : (W σ : Int) = W β + (W I : Int) - 2*(a+s+1)) :
    σ ∈ States (Int.toNat ((E : Int)+H-2*s)) := by
  rw [mem_States]
  omega




end ShiftedWick
open scoped BigOperators
open Finset Matrix
namespace CrossingPascal
abbrev IX (N m : Nat) := {s : Finset (Fin N) // s.card = m}
def en {N m : Nat} (x : IX N m) : Fin m ↪o Fin N :=
  x.val.orderEmbOfFin x.property
def imageIndex {N m : Nat} (p : Fin m → Fin N) (hp : Function.Injective p) : IX N m :=
  ⟨univ.image p, by simpa using Finset.card_image_of_injective univ hp⟩
theorem enum_image {N m : Nat} (s : IX N m) : univ.image (en s) = s.val :=
  Finset.image_orderEmbOfFin_univ _ _
noncomputable def iperm {N m : Nat} (p : Fin m → Fin N) (hp : Function.Injective p) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i => ((imageIndex p hp).val.orderIsoOfFin (imageIndex p hp).property).symm
    ⟨p i, mem_image_of_mem _ (mem_univ _)⟩) (by
      apply Finite.injective_iff_bijective.mp
      intro a b hab
      apply hp
      exact congrArg Subtype.val (((imageIndex p hp).val.orderIsoOfFin (imageIndex p hp).property).symm.injective hab))
theorem en_iperm {N m : Nat} (p : Fin m → Fin N) (hp : Function.Injective p) (i : Fin m) :
    en (imageIndex p hp) (iperm p hp i) = p i := by
  simp [en, iperm, Finset.orderEmbOfFin, Equiv.ofBijective]

noncomputable def injectEquiv (N m : Nat) :
    {p : Fin m → Fin N // Function.Injective p} ≃ IX N m × Equiv.Perm (Fin m) where
  toFun p := (imageIndex p.val p.property, iperm p.val p.property)
  invFun q := ⟨en q.1 ∘ q.2, (en q.1).injective.comp q.2.injective⟩
  left_inv p := Subtype.ext (funext (en_iperm p.val p.property))
  right_inv q := by
    let p : Fin m → Fin N := en q.1 ∘ q.2
    have h : imageIndex p ((en q.1).injective.comp q.2.injective) = q.1 := by
      apply Subtype.ext
      change univ.image p = q.1.val
      rw [← enum_image q.1]
      ext x
      simp only [mem_image, mem_univ, true_and, p, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨q.2 i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨q.2.symm i, by simp⟩
    apply Prod.ext h
    apply Equiv.ext
    intro i
    change iperm p _ i = q.2 i
    apply (en q.1).injective
    have he := en_iperm p ((en q.1).injective.comp q.2.injective) i
    rw [h] at he
    exact he

variable {K : Type*} [CommRing K] [IsDomain K]
noncomputable def ma {N m : Nat} (A : Matrix (Fin m) (Fin N) K) (s : IX N m) : Matrix (Fin m) (Fin m) K :=
  A.submatrix id (en s)
noncomputable def mb {N m : Nat} (B : Matrix (Fin N) (Fin m) K) (s : IX N m) : Matrix (Fin m) (Fin m) K :=
  B.submatrix (en s) id

theorem cauchy_binet {N m : Nat} (A : Matrix (Fin m) (Fin N) K) (B : Matrix (Fin N) (Fin m) K) :
    (A * B).det = ∑ s : IX N m, (ma A s).det * (mb B s).det := by
  classical
  let f (p : Fin m → Fin N) : K := (A.submatrix id p).det * ∏ i, B (p i) i
  calc
    (A * B).det = ∑ p : Fin m → Fin N, f p := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [f, Matrix.det_apply', Matrix.submatrix_apply, id_eq, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ p : {p : Fin m → Fin N // Function.Injective p}, f p := by
      rw [← Finset.sum_subtype (univ.filter Function.Injective) (by simp) f]
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro p _ hp
      have hn : ¬ Function.Injective p := by simpa using hp
      obtain ⟨i,j,he,hne⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
        simpa [Function.Injective, not_forall, not_imp] using hn
      have hz : (A.submatrix id p).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun k => by simp [he])
      simp [f,hz]
    _ = ∑ q : IX N m × Equiv.Perm (Fin m), f (en q.1 ∘ q.2) := by
      apply Fintype.sum_equiv (injectEquiv N m)
      intro p
      congr 1
      exact (funext (en_iperm p.val p.property)).symm
    _ = ∑ s : IX N m, (ma A s).det * (mb B s).det := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Matrix.det_apply' (mb B s), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      have h : (A.submatrix id (en s ∘ σ)).det = ((Equiv.Perm.sign σ : ℤˣ) : K) * (ma A s).det := by
        simpa [ma, Matrix.submatrix_submatrix] using Matrix.det_permute' σ (ma A s)
      simp only [f,h,Function.comp_apply,mb,Matrix.submatrix_apply,id_eq]
      ring
end CrossingPascal

namespace CrossingPascal
variable {K : Type*} [CommRing K] [IsDomain K]
def wf {N m : Nat} (s : IX N m) : Nat := ∑ x ∈ s.val, (2*(x.val)+1)
theorem wf_enum {N m : Nat} (s : IX N m) :
    wf s = ∑ i : Fin m, (2*(en s i).val+1) := by
  unfold wf
  rw [← enum_image s, Finset.sum_image (en s).injective.injOn]

def Pentry {N : Nat} (K : Type*) [CommRing K] [IsDomain K] : Matrix (Fin N) (Fin N) K :=
  fun i j => i.val.choose j.val

noncomputable def pm {N m : Nat} (K : Type*) [CommRing K] [IsDomain K] (s t : IX N m) : K :=
  ((Pentry K).submatrix (en s) (en t)).det

theorem pm_nonzero_term {N m : Nat} (s t : IX N m) (h : pm K s t ≠ 0) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, en t i ≤ en s (σ i) := by
  classical
  unfold pm at h
  rw [Matrix.det_apply'] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i => ?_⟩
  by_contra hn
  have hz : ((Pentry K).submatrix (en s) (en t)) (σ i) i = 0 := by
    change (((en s (σ i)).val.choose (en t i).val : Nat) : K) = 0
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn), Nat.cast_zero]
  exact hσ (by rw [Finset.prod_eq_zero (f := fun j => ((Pentry K).submatrix (en s) (en t)) (σ j) j) (mem_univ i) hz, mul_zero])

theorem pm_weight {N m : Nat} (s t : IX N m) (h : pm K s t ≠ 0) :
    wf t ≤ wf s := by
  obtain ⟨σ,hσ⟩ := pm_nonzero_term s t h
  rw [wf_enum, wf_enum, ← Equiv.sum_comp σ (fun i => 2*(en s i).val+1)]
  exact Finset.sum_le_sum (fun i _ => by have := hσ i; omega)

theorem pm_weight_eq {N m : Nat} (s t : IX N m) (h : pm K s t ≠ 0)
    (hw : wf t = wf s) : s = t := by
  classical
  obtain ⟨σ,hσ⟩ := pm_nonzero_term s t h
  have hs : ∀ i, en t i = en s (σ i) := by
    intro i
    by_contra hi
    have hlt : en t i < en s (σ i) := lt_of_le_of_ne (hσ i) hi
    have hsum : (∑ i : Fin m, (2*(en t i).val+1)) < ∑ i : Fin m, (2*(en s (σ i)).val+1) := by
      apply Finset.sum_lt_sum
      · intro i _
        have := hσ i
        omega
      · exact ⟨i, mem_univ _, by omega⟩
    rw [Equiv.sum_comp σ (fun i => 2*(en s i).val+1)] at hsum
    rw [← wf_enum, ← wf_enum, hw] at hsum
    exact (lt_irrefl _ hsum)
  apply Subtype.ext
  rw [← enum_image s, ← enum_image t]
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i, by rw [hs]; simp⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ i, (hs i).symm⟩

theorem pm_diag {N m : Nat} (s : IX N m) : pm K s s = 1 := by
  classical
  unfold pm
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Pentry]
  · intro i j hij
    change i < j at hij
    change (((en s i).val.choose (en s j).val : Nat) : K) = 0
    rw [Nat.choose_eq_zero_of_lt ((en s).strictMono hij), Nat.cast_zero]

abbrev LIX (N m H : Nat) := {s : IX N m // wf s ≤ H}
noncomputable def lower {N m H : Nat} (K : Type*) [CommRing K] [IsDomain K] :
    Matrix (LIX N m H) (LIX N m H) K := fun s t => pm K s.val t.val

theorem lower_det {N m H : Nat} : (lower (N:=N) (m:=m) (H:=H) K).det = 1 := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (LIX N m H))]
  · simp [lower, pm_diag]
  · intro σ _ hσ
    by_contra hz
    have hn : ∀ i, lower (N:=N) (m:=m) (H:=H) K (σ i) i ≠ 0 := by
      intro i hi
      exact hz (by rw [Finset.prod_eq_zero (f := fun j => lower (N:=N) (m:=m) (H:=H) K (σ j) j) (mem_univ i) hi, mul_zero])
    have hw : ∀ i : LIX N m H, wf i.val ≤ wf (σ i).val :=
      fun i => pm_weight _ _ (hn i)
    have he : ∀ i : LIX N m H, wf i.val = wf (σ i).val := by
      intro i
      by_contra h
      have hlt : wf i.val < wf (σ i).val := lt_of_le_of_ne (hw i) h
      have hh : (∑ i : LIX N m H, wf i.val) < ∑ i : LIX N m H, wf (σ i).val := by
        apply Finset.sum_lt_sum
        · exact fun i _ => hw i
        · exact ⟨i,mem_univ _,hlt⟩
      rw [Equiv.sum_comp σ (fun i => wf i.val)] at hh
      exact lt_irrefl _ hh
    apply hσ
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact pm_weight_eq _ _ (hn i) (he i)
  · simp

theorem vandermonde_nat (a b N : Nat) (ha : a < N) :
    ∑ k ∈ range N, a.choose k * b.choose k = (a+b).choose a := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset (Finset.range_mono ha) (fun i hi hn => ?_)]
  · rw [← Finset.sum_range_reflect (fun i => a.choose i * b.choose i)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ a := by simpa [Nat.lt_succ_iff] using hi
    simp [Nat.choose_symm hi']
  · have : a < i := by simpa [Nat.lt_succ_iff] using hn
    simp [Nat.choose_eq_zero_of_lt this]
end CrossingPascal

namespace CrossingPascal
variable {K : Type*} [CommRing K] [IsDomain K]
noncomputable def chooseGram {N m H : Nat} (K : Type*) [CommRing K] [IsDomain K] :
    Matrix (LIX N m H) (LIX N m H) K :=
  fun s t => (Matrix.of fun i j : Fin m =>
    (((en s.val i).val + (en t.val j).val).choose (en s.val i).val : K)).det

theorem gram_factor {N m H : Nat} :
    chooseGram (N:=N) (m:=m) (H:=H) K = lower K * (lower K)ᵀ := by
  classical
  ext s t
  let A : Matrix (Fin m) (Fin N) K := (Pentry K).submatrix (en s.val) id
  let B : Matrix (Fin N) (Fin m) K := ((Pentry K).submatrix (en t.val) id)ᵀ
  have hAB : A * B = Matrix.of fun i j : Fin m =>
    (((en s.val i).val + (en t.val j).val).choose (en s.val i).val : K) := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ k : Fin N, (((en s.val i).val.choose k.val : Nat) : K) *
      (((en t.val j).val.choose k.val : Nat) : K) = _
    simp_rw [← Nat.cast_mul]
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => (en s.val i).val.choose k * (en t.val j).val.choose k)]
    exact vandermonde_nat _ _ _ (en s.val i).isLt
  have hma (u : IX N m) : (ma A u).det = pm K s.val u := rfl
  have hmb (u : IX N m) : (mb B u).det = pm K t.val u := by
    change (((Pentry K).submatrix (en t.val) (en u))ᵀ).det = ((Pentry K).submatrix (en t.val) (en u)).det
    exact Matrix.det_transpose _
  change (Matrix.of _).det = ∑ u : LIX N m H, pm K s.val u.val * pm K t.val u.val
  rw [← hAB, cauchy_binet, ← Finset.sum_subtype (univ.filter (fun u : IX N m => wf u ≤ H)) (by simp) (fun u => pm K s.val u * pm K t.val u)]
  simp_rw [hma,hmb]
  apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
  intro u _ hu
  have h : ¬ wf u ≤ H := by simpa using hu
  have hz : pm K s.val u = 0 := by
    by_contra hn
    exact h ((pm_weight _ _ hn).trans s.property)
  simp [hz]

theorem gram_det {N m H : Nat} : (chooseGram (N:=N) (m:=m) (H:=H) K).det = 1 := by
  rw [gram_factor, Matrix.det_mul, Matrix.det_transpose, lower_det, mul_one]

noncomputable def signValue {N m H : Nat} (K : Type*) [CommRing K] [IsDomain K]
    (s : LIX N m H) : K :=
  (-1)^ (m*(m-1)/2 + ∑ x ∈ s.val.val, x.val)
noncomputable def signedGram {N m H : Nat} (K : Type*) [CommRing K] [IsDomain K] :
    Matrix (LIX N m H) (LIX N m H) K := fun s t =>
  signValue K s * chooseGram K s t
theorem signedGram_det_ne_zero {N m H : Nat} :
    (signedGram (N:=N) (m:=m) (H:=H) K).det ≠ 0 := by
  classical
  have he : signedGram (N:=N) (m:=m) (H:=H) K =
      Matrix.diagonal (signValue K) * chooseGram K := by
    ext i j
    simp [signedGram, Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, gram_det, mul_one]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp [signValue]
end CrossingPascal

namespace CrossingPascal
variable {K : Type*} [CommRing K] [IsDomain K]
theorem pm_componentwise {N m : Nat} (s t : IX N m) (h : pm K s t ≠ 0) :
    ∀ i, en t i ≤ en s i := by
  classical
  obtain ⟨σ,hσ⟩ := pm_nonzero_term s t h
  intro i
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hc : (Ici i : Finset (Fin m)).card ≤ (Ioi i : Finset (Fin m)).card := by
    apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
    intro j hj
    have hj' : i ≤ j := Finset.mem_Ici.mp hj
    apply Finset.mem_Ioi.mpr
    have h1 : en t i ≤ en t j := (en t).monotone hj'
    have h2 := hσ j
    exact (en s).lt_iff_lt.mp (hlt.trans_le (h1.trans h2))
  rw [Fin.card_Ici, Fin.card_Ioi] at hc
  omega

def W (I : Finset Nat) : Nat := ∑ i ∈ I, (2*i+1)
def States (w : Nat) : Finset (Finset Nat) :=
  ((Finset.range (w+1)).powerset).filter (fun I => W I ≤ w)
def Layer (H m : Nat) : Finset (Finset Nat) :=
  (States H).filter (fun I => I.card = m)

def finValEmb (N : Nat) : Fin N ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
theorem mem_Layer_iff {H m : Nat} (I : Finset Nat) :
    I ∈ Layer H m ↔ I ⊆ Finset.range (H+1) ∧ W I ≤ H ∧ I.card = m := by
  simp [Layer, States, and_assoc]
noncomputable def layerTo {H m : Nat} (s : LIX (H+1) m H) : ↥(Layer H m) :=
  ⟨s.val.val.map (finValEmb (H+1)), (mem_Layer_iff _).2 ⟨by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr y.isLt,
    by simpa [W,wf,finValEmb] using s.property,
    by simpa using s.val.property⟩⟩

noncomputable def layerFrom {H m : Nat} (s : ↥(Layer H m)) : LIX (H+1) m H := by
  let p := s.val.preimage (finValEmb (H+1)) ((finValEmb (H+1)).injective.injOn)
  have hmem := (mem_Layer_iff s.val).1 s.property
  have hp : p.map (finValEmb (H+1)) = s.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp hi
    · intro hx
      have hi := Finset.mem_range.mp (hmem.1 hx)
      exact Finset.mem_map.mpr ⟨⟨x,hi⟩, Finset.mem_preimage.mpr hx,rfl⟩
  have hc : p.card = m := by rw [← Finset.card_map (f := finValEmb (H+1)), hp]; exact hmem.2.2
  exact ⟨⟨p,hc⟩, by
    change (∑ x ∈ p, (2*x.val+1)) ≤ H
    have hw := hmem.2.1
    rw [← hp] at hw
    simpa [W,finValEmb] using hw⟩
theorem layerToFrom {H m : Nat} (s : ↥(Layer H m)) : layerTo (layerFrom s) = s := by
  apply Subtype.ext
  change (s.val.preimage (finValEmb (H+1)) ((finValEmb (H+1)).injective.injOn)).map (finValEmb (H+1)) = s.val
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp hi
  · intro hx
    have hi := Finset.mem_range.mp (((mem_Layer_iff s.val).1 s.property).1 hx)
    exact Finset.mem_map.mpr ⟨⟨x,hi⟩,Finset.mem_preimage.mpr hx,rfl⟩

noncomputable def layerEquiv (H m : Nat) : LIX (H+1) m H ≃ ↥(Layer H m) :=
  Equiv.ofBijective layerTo ⟨by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.map_injective (finValEmb (H+1))
    exact congrArg Subtype.val h, fun s => ⟨layerFrom s,layerToFrom s⟩⟩

def layerEnum {H m : Nat} (s : ↥(Layer H m)) : Fin m ↪o Nat :=
  s.val.orderEmbOfFin ((mem_Layer_iff s.val).1 s.property).2.2
theorem layer_enum_eq {H m : Nat} (s : LIX (H+1) m H) :
    ∀ i, layerEnum (layerEquiv H m s) i = (en s.val i).val := by
  have h : (fun i : Fin m => (en s.val i).val) =
      (layerEnum (layerEquiv H m s) : Fin m → Nat) := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      change (en s.val i).val ∈ s.val.val.map (finValEmb (H+1))
      exact Finset.mem_map.mpr ⟨en s.val i, Finset.orderEmbOfFin_mem _ _ _,rfl⟩
    · exact (en s.val).strictMono
  intro i
  exact (congrFun h i).symm

noncomputable def layerSigned {H m : Nat} (K : Type*) [CommRing K] [IsDomain K] :
    Matrix ↥(Layer H m) ↥(Layer H m) K := fun s t =>
  (-1)^(m*(m-1)/2 + ∑ x ∈ s.val, x) *
    (Matrix.of (fun i j : Fin m =>
      ((layerEnum s i + layerEnum t j).choose (layerEnum s i) : K))).det
theorem layerSigned_det_ne_zero {H m : Nat} : (layerSigned (H:=H) (m:=m) K).det ≠ 0 := by
  classical
  have he : (layerSigned (H:=H) (m:=m) K).submatrix (layerEquiv H m) (layerEquiv H m) =
      signedGram (N:=H+1) (H:=H) (m:=m) K := by
    ext s t
    simp only [Matrix.submatrix_apply, layerSigned, signedGram, signValue, chooseGram, layer_enum_eq]
    change (-1 : K)^(m*(m-1)/2 + ∑ x ∈ s.val.val.map (finValEmb (H+1)), x) * _ = _
    rw [Finset.sum_map]
    rfl
  rw [← Matrix.det_submatrix_equiv_self (layerEquiv H m), he]
  exact signedGram_det_ne_zero





end CrossingPascal

namespace CrossingPascal
variable {K : Type*} [CommRing K] [IsDomain K]
theorem signedGram_isUnit_det {N m H : Nat} :
    IsUnit (signedGram (N:=N) (m:=m) (H:=H) K).det := by
  classical
  have he : signedGram (N:=N) (m:=m) (H:=H) K =
      Matrix.diagonal (signValue K) * chooseGram K := by
    ext i j
    simp [signedGram, Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, gram_det, mul_one]
  exact IsUnit.prod_iff.mpr (fun i _ => (isUnit_one.neg).pow _)

theorem layerSigned_isUnit_det {H m : Nat} : IsUnit (layerSigned (H:=H) (m:=m) K).det := by
  classical
  have he : (layerSigned (H:=H) (m:=m) K).submatrix (layerEquiv H m) (layerEquiv H m) =
      signedGram (N:=H+1) (H:=H) (m:=m) K := by
    ext s t
    simp only [Matrix.submatrix_apply, layerSigned, signedGram, signValue, chooseGram, layer_enum_eq]
    change (-1 : K)^(m*(m-1)/2 + ∑ x ∈ s.val.val.map (finValEmb (H+1)), x) * _ = _
    rw [Finset.sum_map]
    rfl
  rw [← Matrix.det_submatrix_equiv_self (layerEquiv H m), he]
  exact signedGram_isUnit_det

theorem layerSigned_inverse {H m : Nat} :
    ∃ Cinv : Matrix ↥(Layer H m) ↥(Layer H m) K,
      Cinv * layerSigned K = 1 ∧ layerSigned K * Cinv = 1 :=
  ⟨(layerSigned K)⁻¹, Matrix.nonsing_inv_mul _ layerSigned_isUnit_det,
    Matrix.mul_nonsing_inv _ layerSigned_isUnit_det⟩

end CrossingPascal

open scoped BigOperators
namespace CrossingCut
def W (I : Finset Nat) : Nat := ∑ i ∈ I, (2*i+1)
def States (w : Nat) : Finset (Finset Nat) := ((Finset.range (w+1)).powerset).filter (fun I => W I ≤ w)
def Layer (H m : Nat) : Finset (Finset Nat) := (States H).filter (fun I => I.card=m)

abbrev CutIndex (H B : Nat) := Fin (H+1) × Fin (H+1) × Fin (H+1) × ↥(States B)

variable {K : Type*} [Field K]
abbrev X (H m : Nat) := ↥(Layer H m)
abbrev Y (E : Nat) := ↥(States E)

-- the z^a coefficient of (z-1)^l, and reversed sign, may be supplied
-- by the residue proof.
noncomputable def leftPlus (H E m B : Nat) (s : Int)
    (coeff : Nat → Nat → Nat → K) (V : Finset Nat → Finset Nat → Finset Nat → K) :
    Matrix (X H m × Y E) (CutIndex H B) K :=
  fun r z => if W r.1.val = z.1.val ∧
      (W z.2.2.2.val : Int) = (W r.2.val : Int) - W r.1.val + 2 * ((z.2.2.1.val : Int) + s + 1)
    then coeff z.1.val z.2.1.val z.2.2.1.val * V r.1.val r.2.val z.2.2.2.val else 0

noncomputable def rightPlus (H E m B : Nat)
    (V : Finset Nat → Finset Nat → Finset Nat → K) :
    Matrix (CutIndex H B) (X H m × Y E) K :=
  fun z c => if W c.1.val = z.2.1.val then V c.1.val z.2.2.2.val c.2.val else 0

noncomputable def leftMinus (H E m B : Nat) (s : Int)
    (coeff : Nat → Nat → Nat → K) (V : Finset Nat → Finset Nat → Finset Nat → K) :
    Matrix (X H m × Y E) (CutIndex H B) K :=
  fun r z => if W r.1.val = z.1.val ∧
      (W z.2.2.2.val : Int) = (W r.2.val : Int) + W r.1.val - 2 * ((z.2.2.1.val : Int) + s + 1)
    then coeff z.1.val z.2.1.val z.2.2.1.val * V r.1.val z.2.2.2.val r.2.val else 0

noncomputable def rightMinus (H E m B : Nat)
    (V : Finset Nat → Finset Nat → Finset Nat → K) :
    Matrix (CutIndex H B) (X H m × Y E) K :=
  fun z c => if W c.1.val = z.2.1.val then V c.1.val c.2.val z.2.2.2.val else 0

variable {U A P Q : Type*} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype P] [Fintype Q]

noncomputable def liftLeft (D : Matrix U U K) : Matrix (U × A) (U × A) K :=
  fun r c => if r.2 = c.2 then D r.1 c.1 else 0

theorem liftLeft_mul_apply (D : Matrix U U K) (M : Matrix (U × A) (U × A) K)
    (i j : U) (a b : A) :
    (liftLeft (A := A) D * M) (i,a) (j,b) = ∑ k : U, D i k * M (k,a) (j,b) := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftLeft]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single a]
  · simp
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

noncomputable def correctedPlus (D : Matrix U U K) (M : Matrix (U × A) (U × A) K)
    (i j : U) (a b : A) : K := (liftLeft (A := A) D * M) (i,a) (j,b)
noncomputable def correctedMinus (D : Matrix U U K) (M : Matrix (U × A) (U × A) K)
    (i j : U) (a b : A) : K := (liftLeft (A := A) D * M) (i,b) (j,a)

theorem correct_identity (D C : Matrix U U K)
    (Mp Mm : Matrix (U × A) (U × A) K) (hDC : D*C = 1)
    (h : ∀ i j : U, ∀ a b : A, Mp (i,a) (j,b) + Mm (i,b) (j,a)
      = C i j * if a=b then 1 else 0)
    (i j : U) (a b : A) :
    correctedPlus D Mp i j a b + correctedMinus D Mm i j a b =
      (if i=j then 1 else 0) * (if a=b then 1 else 0) := by
  classical
  unfold correctedPlus correctedMinus
  rw [liftLeft_mul_apply, liftLeft_mul_apply, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, hDC]
  simp [Matrix.one_apply]

theorem corrected_rank_plus (D : Matrix U U K) (L : Matrix (U × A) P K)
    (R : Matrix P (U × A) K) :
    (Matrix.of (fun r c : U × A => correctedPlus D (L*R) r.1 c.1 r.2 c.2)).rank ≤ Fintype.card P := by
  have h : Matrix.of (fun r c : U × A => correctedPlus D (L*R) r.1 c.1 r.2 c.2) =
    (liftLeft (A := A) D * L) * R := by
    rw [Matrix.mul_assoc]
    ext r c
    simp [correctedPlus]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem corrected_rank_minus (D : Matrix U U K) (L : Matrix (U × A) Q K)
    (R : Matrix Q (U × A) K) :
    (Matrix.of (fun r c : U × A => correctedMinus D (L*R) r.1 c.1 c.2 r.2)).rank ≤ Fintype.card Q := by
  have h : Matrix.of (fun r c : U × A => correctedMinus D (L*R) r.1 c.1 c.2 r.2) =
    (liftLeft (A := A) D * L) * R := by
    rw [Matrix.mul_assoc]
    ext r c
    simp [correctedMinus]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem cutIndex_card (H B : Nat) :
    Fintype.card (CutIndex H B) = (H+1)^3 * (States B).card := by
  simp [CutIndex, Fintype.card_prod, pow_succ]
  ac_rfl






theorem finite_of_factors (D C : Matrix U U K)
    (Lp : Matrix (U × A) P K) (Rp : Matrix P (U × A) K)
    (Lm : Matrix (U × A) Q K) (Rm : Matrix Q (U × A) K)
    (hDC : D*C = 1)
    (h : ∀ i j : U, ∀ a b : A, (Lp*Rp) (i,a) (j,b) + (Lm*Rm) (i,b) (j,a)
      = C i j * if a=b then 1 else 0) :
    ∃ Tp Tm : Fin (Fintype.card U) → Fin (Fintype.card U) →
        Fin (Fintype.card A) → Fin (Fintype.card A) → K,
      (∀ i j a b, (if i=j then (1:K) else 0)*(if a=b then (1:K) else 0) = Tp i j a b + Tm i j a b) ∧
      (Matrix.of (fun r c : Fin (Fintype.card U) × Fin (Fintype.card A) =>
        Tp r.1 c.1 r.2 c.2)).rank ≤ Fintype.card P ∧
      (Matrix.of (fun r c : Fin (Fintype.card U) × Fin (Fintype.card A) =>
        Tm r.1 c.1 c.2 r.2)).rank ≤ Fintype.card Q := by
  classical
  let e := (Fintype.equivFin U).symm
  let f := (Fintype.equivFin A).symm
  refine ⟨fun i j a b => correctedPlus D (Lp*Rp) (e i) (e j) (f a) (f b),
    fun i j a b => correctedMinus D (Lm*Rm) (e i) (e j) (f a) (f b), ?_, ?_, ?_⟩
  · intro i j a b
    rw [correct_identity D C _ _ hDC h]
    simp [Equiv.apply_eq_iff_eq]
  · let p := e.prodCongr f
    have heq : Matrix.of (fun (r c : Fin (Fintype.card U) × Fin (Fintype.card A)) =>
        correctedPlus D (Lp*Rp) (e r.1) (e c.1) (f r.2) (f c.2)) =
        (Matrix.of (fun r c : U × A => correctedPlus D (Lp*Rp) r.1 c.1 r.2 c.2)).submatrix p p := by
      ext; rfl
    rw [heq, Matrix.rank_submatrix]
    exact corrected_rank_plus D Lp Rp
  · let p := e.prodCongr f
    have heq : Matrix.of (fun (r c : Fin (Fintype.card U) × Fin (Fintype.card A)) =>
        correctedMinus D (Lm*Rm) (e r.1) (e c.1) (f c.2) (f r.2)) =
        (Matrix.of (fun r c : U × A => correctedMinus D (Lm*Rm) r.1 c.1 c.2 r.2)).submatrix p p := by
      ext; rfl
    rw [heq, Matrix.rank_submatrix]
    exact corrected_rank_minus D Lm Rm

theorem finite_cut (H E m : Nat) (s : Int)
    (Bp Bm : Nat) (cp cm : Nat → Nat → Nat → K)
    (V : Finset Nat → Finset Nat → Finset Nat → K)
    (D C : Matrix (X H m) (X H m) K)
    (hDC : D*C = 1)
    (h : ∀ i j : X H m, ∀ a b : Y E,
      (leftPlus H E m Bp s cp V * rightPlus H E m Bp V) (i,a) (j,b) +
      (leftMinus H E m Bm s cm V * rightMinus H E m Bm V) (i,b) (j,a) =
      C i j * if a=b then 1 else 0) :
    ∃ Tp Tm : Fin (Fintype.card (X H m)) → Fin (Fintype.card (X H m)) →
        Fin (Fintype.card (Y E)) → Fin (Fintype.card (Y E)) → K,
      (∀ i j a b, (if i=j then (1:K) else 0)*(if a=b then (1:K) else 0) = Tp i j a b + Tm i j a b) ∧
      (Matrix.of (fun r c : Fin (Fintype.card (X H m)) × Fin (Fintype.card (Y E)) =>
        Tp r.1 c.1 r.2 c.2)).rank ≤ (H+1)^3 * (States Bp).card ∧
      (Matrix.of (fun r c : Fin (Fintype.card (X H m)) × Fin (Fintype.card (Y E)) =>
        Tm r.1 c.1 c.2 r.2)).rank ≤ (H+1)^3 * (States Bm).card := by
  simpa only [cutIndex_card] using
    finite_of_factors D C (leftPlus H E m Bp s cp V) (rightPlus H E m Bp V)
      (leftMinus H E m Bm s cm V) (rightMinus H E m Bm V) hDC h




-- Twice source grading: a is one Laurent exponent (not twice a).
theorem upper_plus (E H wI wJ wA wS a : Nat) (s : Int)
    (hwA : wA ≤ E) (hwJ : wJ ≤ H)
    (hpow : 2*a+2 ≤ wI+wJ)
    (hgrade : (wS : Int) = (wA:Int) - wI + 2*((a:Int)+s+1))
    (hcut : 0 ≤ (E:Int)+H+2*s) :
    wS ≤ ((E:Int)+H+2*s).toNat := by omega

theorem upper_minus (E H wI wB wS a : Nat) (s : Int)
    (hwB : wB ≤ E) (hwI : wI ≤ H)
    (hgrade : (wS : Int) = (wB:Int) + wI - 2*((a:Int)+s+1))
    (hcut : 0 ≤ (E:Int)+H-2*s) :
    wS ≤ ((E:Int)+H-2*s).toNat := by omega

theorem grade_pow_bound (H wI wJ a : Nat)
    (hI : wI ≤ H) (hJ : wJ ≤ H) (hpow : 2*a+2 ≤ wI+wJ) :
    a ≤ H := by omega




end CrossingCut

namespace CrossingAdapter
open scoped BigOperators
open CrossingCut
def binCoeff (wi wj a : Nat) : Int :=
  let l := (wi+wj)/2-1
  if (wi+wj)%2=0 ∧ 2≤wi+wj ∧ a≤l then (-1)^(l-a)*(l.choose a : Int) else 0
def minusCoeff (m wi wj a : Nat) : Int := -((-1:Int)^m)*binCoeff wi wj a

theorem coeff_support {wi wj a : Nat} (h : binCoeff wi wj a ≠ 0) :
    2*a+2 ≤ wi+wj := by
  unfold binCoeff at h
  dsimp only at h
  split at h
  · rename_i hgood
    obtain ⟨_,ht,ha⟩ := hgood
    omega
  · exact (h rfl).elim

theorem signed_top {K : Type*} [CommRing K] [IsDomain K] {H m : Nat}
    (i j : ↥(CrossingPascal.Layer H m)) :
    CrossingPascal.layerSigned K i j =
      ∑ σ : Equiv.Perm (Fin m), ((-1:K)^(m*(m-1)/2+∑ x ∈ i.val,x)) *
      ((Equiv.Perm.sign σ : Int) : K) *
      ∏ k : Fin m, (((CrossingPascal.layerEnum i (σ k)+CrossingPascal.layerEnum j k).choose
        (CrossingPascal.layerEnum i (σ k))) : K) := by
  classical
  unfold CrossingPascal.layerSigned
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp [mul_assoc]

noncomputable def rawPlus {K : Type*} [CommRing K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) : K :=
  ∑ z : CutIndex H B,
    if W i.val = z.1.val ∧
       (W z.2.2.2.val : Int) = (W a.val : Int)-W i.val+2*((z.2.2.1.val:Int)+s+1) ∧
       W j.val = z.2.1.val then
      (binCoeff z.1.val z.2.1.val z.2.2.1.val : K) *
        (ShiftedWick.V i.val a.val z.2.2.2.val : K) *
        (ShiftedWick.V j.val z.2.2.2.val b.val : K)
    else 0

noncomputable def rawMinus {K : Type*} [CommRing K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) : K :=
  ∑ z : CutIndex H B,
    if W i.val = z.1.val ∧
      (W z.2.2.2.val : Int) = (W b.val : Int)+W i.val-2*((z.2.2.1.val:Int)+s+1) ∧
      W j.val = z.2.1.val then
      (minusCoeff m z.1.val z.2.1.val z.2.2.1.val : K) *
        (ShiftedWick.V i.val z.2.2.2.val b.val : K) *
        (ShiftedWick.V j.val a.val z.2.2.2.val : K)
    else 0

theorem plus_eq {K : Type*} [Field K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) :
    ((leftPlus H E m B s (fun i j a => (binCoeff i j a : K)) (fun i a b => (ShiftedWick.V i a b : K))) *
      rightPlus H E m B (fun i a b => (ShiftedWick.V i a b : K))) (i,a) (j,b) =
        rawPlus H E m B s i j a b := by
  classical
  rw [Matrix.mul_apply]
  unfold rawPlus
  apply Finset.sum_congr rfl
  intro z _
  unfold leftPlus rightPlus
  split <;> split <;> simp_all

theorem minus_eq {K : Type*} [Field K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) :
    ((leftMinus H E m B s (fun i j a => (minusCoeff m i j a : K)) (fun i a b => (ShiftedWick.V i a b : K))) *
      rightMinus H E m B (fun i a b => (ShiftedWick.V i a b : K))) (i,b) (j,a) =
        rawMinus H E m B s i j a b := by
  classical
  rw [Matrix.mul_apply]
  unfold rawMinus
  apply Finset.sum_congr rfl
  intro z _
  unfold leftMinus rightMinus
  split <;> split <;> simp_all

end CrossingAdapter
namespace CrossingAdapter
open CrossingCut
theorem actual_cut_adapter {K : Type*} [Field K] (H E m : Nat) (s : Int)
    (Bp Bm : Nat)
    (h : ∀ i j : X H m, ∀ a b : Y E,
       rawPlus (K:=K) H E m Bp s i j a b + rawMinus H E m Bm s i j a b =
       CrossingPascal.layerSigned K i j * if a=b then 1 else 0) :
    ∃ Tp Tm : Fin (Fintype.card (X H m)) → Fin (Fintype.card (X H m)) →
       Fin (Fintype.card (Y E)) → Fin (Fintype.card (Y E)) → K,
    (∀ i j a b, (if i=j then (1:K) else 0)*(if a=b then (1:K) else 0) = Tp i j a b + Tm i j a b) ∧
    (Matrix.of (fun r c : Fin (Fintype.card (X H m)) × Fin (Fintype.card (Y E)) =>
      Tp r.1 c.1 r.2 c.2)).rank ≤ (H+1)^3 * (States Bp).card ∧
    (Matrix.of (fun r c : Fin (Fintype.card (X H m)) × Fin (Fintype.card (Y E)) =>
      Tm r.1 c.1 c.2 r.2)).rank ≤ (H+1)^3 * (States Bm).card := by
  classical
  obtain ⟨D,hD,_⟩ := CrossingPascal.layerSigned_inverse (K:=K) (H:=H) (m:=m)
  apply finite_cut H E m s Bp Bm
    (fun i j a => (binCoeff i j a : K)) (fun i j a => (minusCoeff m i j a : K))
    (fun i a b => (ShiftedWick.V i a b : K)) D (CrossingPascal.layerSigned K) hD
  intro i j a b
  rw [plus_eq, minus_eq]
  exact h i j a b






end CrossingAdapter
namespace CrossingAdapter
open CrossingCut
theorem cast_rawPlus {K : Type*} [Field K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) :
    (rawPlus (K:=Int) H E m B s i j a b : K) = rawPlus H E m B s i j a b := by
  classical
  unfold rawPlus
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all
theorem cast_rawMinus {K : Type*} [Field K] (H E m B : Nat) (s : Int)
    (i j : X H m) (a b : Y E) :
    (rawMinus (K:=Int) H E m B s i j a b : K) = rawMinus H E m B s i j a b := by
  classical
  unfold rawMinus
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all
theorem cast_signed {K : Type*} [Field K] {H m : Nat}
    (i j : ↥(CrossingPascal.Layer H m)) :
    (CrossingPascal.layerSigned Int i j : K) = CrossingPascal.layerSigned K i j := by
  classical
  rw [signed_top (K:=Int) i j,signed_top (K:=K) i j]
  push_cast
  simp



end CrossingAdapter
namespace CrossingAdapter
open CrossingCut
theorem cast_residue {K : Type*} [Field K] (H E m : Nat) (s : Int) (Bp Bm : Nat)
  (h : ∀ i j : X H m, ∀ a b : Y E,
    rawPlus (K:=Int) H E m Bp s i j a b + rawMinus (K:=Int) H E m Bm s i j a b =
       CrossingPascal.layerSigned Int i j * if a=b then 1 else 0)
  (i j : X H m) (a b : Y E) :
    rawPlus (K:=K) H E m Bp s i j a b + rawMinus H E m Bm s i j a b =
       CrossingPascal.layerSigned K i j * if a=b then 1 else 0 := by
  classical
  have h' := congrArg (fun x : Int => (x : K)) (h i j a b)
  push_cast at h'
  rw [cast_rawPlus, cast_rawMinus] at h'
  exact h'.trans (congrArg (fun x : K => x * if a=b then 1 else 0) (cast_signed (K:=K) i j))

end CrossingAdapter

open scoped BigOperators
open Filter Finset Real Set MeasureTheory
namespace CrossingCount

def W (I : Finset Nat) : Nat := ∑ i ∈ I, (2*i+1)
def States (w : Nat) : Finset (Finset Nat) := ((Finset.range (w+1)).powerset).filter (fun I => W I ≤ w)
def Layer (H m : Nat) : Finset (Finset Nat) := (States H).filter (fun I => I.card=m)

noncomputable def Z (lam : ℝ) (N : ℕ) := ∑ I ∈ (Finset.range N).powerset, Real.exp (-lam * (W I : ℝ))
noncomputable def f (x : ℝ) := Real.log (1 + Real.exp (-x))
noncomputable def A : ℝ := ∫ x in Ioi (0 : ℝ), f x
noncomputable def B : ℝ := A / 2

lemma f_pos (x : ℝ) : 0 < f x := Real.log_pos (by have := Real.exp_pos (-x); linarith)
lemma f_nonneg (x : ℝ) : 0 ≤ f x := (f_pos x).le
lemma f_cont : Continuous f := by
  unfold f
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log (fun x => by change 1 + Real.exp (-x) ≠ 0; positivity)
lemma f_anti : Antitone f := by
  intro x y hxy
  unfold f
  apply Real.log_le_log (by positivity)
  gcongr
lemma f_le (x : ℝ) : f x ≤ Real.exp (-x) := by
  unfold f
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  linarith
lemma f_integrable : IntegrableOn f (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
  · exact f_cont.aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_of_nonneg (f_nonneg x)]
    exact f_le x
lemma A_pos : 0 < A := by
  unfold A
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall f_nonneg) f_integrable]
  simp only [Function.support, ne_eq, (f_pos _).ne', not_false_eq_true, Set.setOf_true, Set.univ_inter]
  simp

lemma Z_product (lam : ℝ) (N : ℕ) : Z lam N = ∏ i ∈ Finset.range N, (Real.exp (-lam * (2*(i:ℝ)+1))+1) := by
  unfold Z
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.prod_const_one, mul_one]
  rw [← Real.exp_sum]
  congr 1
  unfold W
  push_cast
  rw [Finset.mul_sum]
lemma Z_pos (lam : ℝ) (N : ℕ) : 0 < Z lam N := by
  rw [Z_product]
  exact Finset.prod_pos fun i hi => by positivity

lemma log_Z (lam : ℝ) (N : ℕ) : Real.log (Z lam N) = ∑ i ∈ Finset.range N, f (2*lam*((i:ℝ)+1/2)) := by
  rw [Z_product, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    unfold f
    rw [add_comm (1:ℝ)]
    congr 2
    ring
  · intro i hi
    positivity

lemma integral_mid_bound (lam : ℝ) (N : ℕ) (hlam : 0 < lam) :
    |2*lam * Real.log (Z lam N) - (∫ x in (0:ℝ)..2*lam*N, f x)| ≤ 2*lam * f 0 := by
  let g : ℝ → ℝ := fun x => f (2*lam*x)
  have ha : Antitone g := fun x y h => f_anti (mul_le_mul_of_nonneg_left h (by positivity))
  have hl := AntitoneOn.integral_le_sum (x₀ := (0:ℝ)) (a := N) (ha.antitoneOn _)
  have hr := AntitoneOn.sum_le_integral (x₀ := (0:ℝ)) (a := N) (ha.antitoneOn _)
  simp only [zero_add] at hl hr
  have h₁ : (∑ i ∈ Finset.range N, g ((i:ℝ)+1/2)) ≤ ∑ i ∈ Finset.range N, g i :=
    Finset.sum_le_sum fun i hi => ha (by linarith)
  have h₂ : (∑ i ∈ Finset.range N, g (↑(i+1:ℕ))) ≤ ∑ i ∈ Finset.range N, g ((i:ℝ)+1/2) :=
    Finset.sum_le_sum fun i hi => ha (by push_cast; linarith)
  have hdiff : (∑ i ∈ Finset.range N, g (i:ℝ)) + g N =
      (∑ i ∈ Finset.range N, g (↑(i+1:ℕ))) + g 0 := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']; simp
  have hgp : 0 ≤ g N := f_nonneg _
  have hs : |(∑ i ∈ Finset.range N, g ((i:ℝ)+1/2)) - (∫ x in (0:ℝ)..(N:ℝ), g x)| ≤ g 0 := by
    rw [abs_le]
    constructor <;> linarith
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*lam by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*lam by positivity), ← abs_mul, mul_sub] at hm
  have hg0 : g 0 = f 0 := by simp [g]
  have hi : (2*lam)*(∫ x in (0:ℝ)..(N:ℝ), g x) = ∫ x in (0:ℝ)..2*lam*N, f x := by
    simpa [g] using intervalIntegral.mul_integral_comp_mul_left (a:= (0:ℝ)) (b := (N:ℝ)) f (2*lam)
  rw [hi, hg0] at hm
  simpa [g, log_Z, abs_of_pos hlam] using hm

lemma sqrt_tendsto : Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma log_partition_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun w : ℕ => Real.log (Z (a / Real.sqrt (w:ℝ)) (w+1)) / Real.sqrt (w:ℝ)) atTop (nhds (B / a)) := by
  let lam : ℕ → ℝ := fun w => a / Real.sqrt (w:ℝ)
  let b : ℕ → ℝ := fun w => 2 * lam w * (↑(w+1):ℝ)
  have hl : Tendsto lam atTop (nhds 0) := sqrt_tendsto.const_div_atTop a
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun w : ℕ => 2*a*Real.sqrt (w:ℝ)) ?_
      (Tendsto.const_mul_atTop (by positivity) sqrt_tendsto)
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hwp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
    have hs := Real.sqrt_pos.2 hwp
    have hsq := Real.sq_sqrt hwp.le
    dsimp [b, lam]
    push_cast
    calc
      2*a*Real.sqrt (w:ℝ) = (2*a*(w:ℝ))/Real.sqrt (w:ℝ) := by field_simp; nlinarith
      _ ≤ 2*(a/Real.sqrt (w:ℝ))*((w:ℝ)+1) := by rw [show 2*(a/Real.sqrt (w:ℝ))*((w:ℝ)+1) = (2*a*((w:ℝ)+1))/Real.sqrt (w:ℝ) by ring]; gcongr; linarith
  have hi := intervalIntegral_tendsto_integral_Ioi 0 f_integrable hb
  have he : Tendsto (fun w => |2*lam w * Real.log (Z (lam w) (w+1)) -
      (∫ x in (0:ℝ)..b w, f x)|) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun w => abs_nonneg _) ?_
      (show Tendsto (fun w => 2*lam w*f 0) atTop (nhds 0) by simpa using (hl.const_mul 2).mul_const (f 0))
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hs : 0 < Real.sqrt (w:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < w by omega))
    exact integral_mid_bound _ _ (div_pos ha hs)
  have hd : Tendsto (fun w => 2*lam w * Real.log (Z (lam w) (w+1)) -
      (∫ x in (0:ℝ)..b w, f x)) atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa [Real.norm_eq_abs] using he
  have hp : Tendsto (fun w => 2*lam w * Real.log (Z (lam w) (w+1))) atTop (nhds A) :=
    tendsto_of_sub_tendsto_zero A hi hd
  have hq := hp.div_const (2*a)
  convert hq.congr' ?_ using 1
  · unfold B
    ring
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hs : 0 < Real.sqrt (w:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < w by omega))
    dsimp [lam]
    field_simp


lemma States_nonempty (w : ℕ) : (States w).Nonempty := by
  refine ⟨∅, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [W]⟩
lemma States_card_pos (w : ℕ) : 0 < ((States w).card : ℝ) := by exact_mod_cast (States_nonempty w).card_pos

lemma upper_partition (w : ℕ) (lam : ℝ) (hl : 0 ≤ lam) :
    ((States w).card:ℝ) * Real.exp (-lam*w) ≤ Z lam (w+1) := by
  calc
    _ = ∑ I ∈ States w, Real.exp (-lam*w) := by simp
    _ ≤ ∑ I ∈ States w, Real.exp (-lam*(W I:ℝ)) := by
      apply Finset.sum_le_sum
      intro I hi
      apply Real.exp_le_exp.mpr
      have h : (W I:ℝ) ≤ w := by exact_mod_cast (Finset.mem_filter.mp hi).2
      nlinarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le

lemma partition_split (w : ℕ) (lam r q : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ r) :
    Z lam (w+1) ≤ ((States w).card:ℝ) * Real.exp (-lam*q*w) +
      Real.exp (-r*lam*w) * Z ((1-r)*lam) (w+1) +
      Real.exp (r*lam*q*w) * Z ((1+r)*lam) (w+1) := by
  classical
  let P := (Finset.range (w+1)).powerset
  let F : Finset Nat → ℝ := fun I => if W I ≤ w then Real.exp (-lam*q*w) else 0
  let U : Finset Nat → ℝ := fun I => Real.exp (-r*lam*w)*Real.exp (-((1-r)*lam)*(W I:ℝ))
  let L : Finset Nat → ℝ := fun I => Real.exp (r*lam*q*w)*Real.exp (-((1+r)*lam)*(W I:ℝ))
  have hf : ∑ I ∈ P, F I = ((States w).card:ℝ) * Real.exp (-lam*q*w) := by
    dsimp [P,F,States]
    rw [← Finset.sum_filter]
    simp
  have hu : ∑ I ∈ P, U I = Real.exp (-r*lam*w)*Z ((1-r)*lam) (w+1) := by
    unfold Z U P
    rw [Finset.mul_sum]
  have hll : ∑ I ∈ P, L I = Real.exp (r*lam*q*w)*Z ((1+r)*lam) (w+1) := by
    unfold Z L P
    rw [Finset.mul_sum]
  rw [← hf, ← hu, ← hll, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro I hi
  have hU : 0 ≤ U I := by dsimp [U]; positivity
  have hL : 0 ≤ L I := by dsimp [L]; positivity
  by_cases h : W I ≤ w
  · by_cases hk : q * (w:ℝ) ≤ (W I:ℝ)
    · have he : Real.exp (-lam*(W I:ℝ)) ≤ F I := by
        rw [show F I = Real.exp (-lam*q*w) by simp [F,h]]
        apply Real.exp_le_exp.mpr
        nlinarith
      linarith
    · have he : Real.exp (-lam*(W I:ℝ)) ≤ L I := by
        unfold L
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := mul_nonneg (mul_nonneg hr hl) (sub_nonneg.mpr (le_of_not_ge hk))
        nlinarith
      have hp : 0 ≤ F I := by simp [F,h,Real.exp_nonneg]
      linarith
  · have h' : (w:ℝ) ≤ (W I:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    have he : Real.exp (-lam*(W I:ℝ)) ≤ U I := by
      unfold U
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg (mul_nonneg hr hl) (sub_nonneg.mpr h')
      nlinarith
    have hp : 0 ≤ F I := by simp [F,h]
    linarith

lemma tail_ratio_eventually (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hneg : c + B/b - B/a < 0) :
    ∀ᶠ w : ℕ in atTop,
      Real.exp (c * Real.sqrt (w:ℝ)) * Z (b / Real.sqrt (w:ℝ)) (w+1) ≤
        Z (a / Real.sqrt (w:ℝ)) (w+1) / 4 := by
  let s : ℕ → ℝ := fun w => Real.sqrt (w:ℝ)
  let Za : ℕ → ℝ := fun w => Z (a / s w) (w+1)
  let Zb : ℕ → ℝ := fun w => Z (b / s w) (w+1)
  let e := -(c+B/b-B/a)/2
  have he : 0 < e := by dsimp [e]; linarith
  have hh : Tendsto (fun w => c + Real.log (Zb w) / s w - Real.log (Za w) / s w)
      atTop (nhds (c+B/b-B/a)) :=
    (tendsto_const_nhds.add (log_partition_limit b hb)).sub (log_partition_limit a ha)
  have hh' : ∀ᶠ w in atTop, c + Real.log (Zb w) / s w - Real.log (Za w) / s w < -e :=
    hh.eventually_lt_const (by dsimp [e]; linarith)
  have hs := sqrt_tendsto.eventually_ge_atTop (Real.log 4 / e)
  filter_upwards [hh', hs, eventually_ge_atTop 1] with w hw hw' hw1
  have hsp : 0 < s w := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < w by omega))
  have hlog : c*s w+Real.log (Zb w)-Real.log (Za w) ≤ -Real.log 4 := by
    have h₂ := mul_lt_mul_of_pos_right hw hsp
    have h₃ : Real.log 4 ≤ e*s w := by
      have := (div_le_iff₀ he).1 hw'
      linarith
    field_simp at h₂
    nlinarith
  have haZ := Z_pos (a/s w) (w+1)
  have hbZ := Z_pos (b/s w) (w+1)
  apply (Real.log_le_log_iff (by positivity) (by positivity : 0 < Za w / 4)).1
  rw [Real.log_mul (Real.exp_ne_zero _) hbZ.ne', Real.log_exp, Real.log_div haZ.ne' (by norm_num)]
  linarith


lemma count_upper_eventual (a v : ℝ) (ha : 0 < a) (hv : B/a+a < v) :
    ∀ᶠ w : ℕ in atTop, Real.log ((States w).card:ℝ)/Real.sqrt (w:ℝ) < v := by
  have hlim : Tendsto (fun w : ℕ => Real.log (Z (a / Real.sqrt (w:ℝ)) (w+1)) /
        Real.sqrt (w:ℝ)+a) atTop (nhds (B/a+a)) :=
    (log_partition_limit a ha).add_const a
  filter_upwards [hlim.eventually_lt_const hv, eventually_ge_atTop 1] with w hw hw1
  let s := Real.sqrt (w:ℝ)
  have hw' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hs : 0 < s := Real.sqrt_pos.2 hw'
  have hsq : s*s = w := by simpa [s,pow_two] using Real.sq_sqrt hw'.le
  have hu := upper_partition w (a/s) (div_nonneg ha.le hs.le)
  have hlog := Real.log_le_log (mul_pos (States_card_pos w) (Real.exp_pos _)) hu
  rw [Real.log_mul (States_card_pos w).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hh : -(a/s)*(w:ℝ) = -a*s := by rw [← hsq]; field_simp
  rw [hh] at hlog
  have hd : Real.log ((States w).card:ℝ) / s ≤ Real.log (Z (a/s) (w+1))/s + a := by
    apply (div_le_iff₀ hs).2
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  exact lt_of_le_of_lt hd hw

lemma count_lower_eventual (a r q v : ℝ) (ha : 0 < a) (hr : 0 < r) (hr1 : r < 1)
    (hu : -r*a + B/((1-r)*a) - B/a < 0)
    (hl : r*a*q + B/((1+r)*a) - B/a < 0)
    (hv : v < B/a + a*q) :
    ∀ᶠ w : ℕ in atTop, v < Real.log ((States w).card:ℝ)/Real.sqrt (w:ℝ) := by
  have H₁ := tail_ratio_eventually a ((1-r)*a) (-r*a) ha (mul_pos (by linarith) ha) hu
  have H₂ := tail_ratio_eventually a ((1+r)*a) (r*a*q) ha (mul_pos (by linarith) ha) hl
  have H₃ : Tendsto (fun w : ℕ =>
      Real.log (Z (a/Real.sqrt (w:ℝ)) (w+1))/Real.sqrt (w:ℝ) + a*q -
        Real.log 2 / Real.sqrt (w:ℝ)) atTop (nhds (B/a+a*q)) := by
    simpa using ((log_partition_limit a ha).add_const (a*q)).sub (sqrt_tendsto.const_div_atTop (Real.log 2))
  filter_upwards [H₁,H₂,(tendsto_order.1 H₃).1 v hv,eventually_ge_atTop 1] with w h₁ h₂ h₃ hw
  let s := Real.sqrt (w:ℝ)
  let lam := a/s
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < w by omega))
  have hsq : s*s = w := by
    have h := Real.sq_sqrt (show 0 ≤ (w:ℝ) by positivity)
    simpa [s,pow_two] using h
  have hsplit := partition_split w lam r q (div_nonneg ha.le hs.le) hr.le
  have hu' : -r*lam*(w:ℝ) = (-r*a)*s := by dsimp [lam]; rw [← hsq]; field_simp
  have hl' : r*lam*q*(w:ℝ) = (r*a*q)*s := by dsimp [lam]; rw [← hsq]; field_simp
  have ha' : -lam*q*(w:ℝ) = -(a*q)*s := by dsimp [lam]; rw [← hsq]; field_simp
  have hb1 : (1-r)*lam = ((1-r)*a)/s := by dsimp [lam]; ring
  have hb2 : (1+r)*lam = ((1+r)*a)/s := by dsimp [lam]; ring
  rw [hu',hl',ha',hb1,hb2] at hsplit
  have hcount : Z lam (w+1)/2 ≤ ((States w).card:ℝ)*Real.exp (-(a*q)*s) := by
    change Real.exp ((-r*a)*s)*Z (((1-r)*a)/s) (w+1) ≤ Z lam (w+1)/4 at h₁
    change Real.exp ((r*a*q)*s)*Z (((1+r)*a)/s) (w+1) ≤ Z lam (w+1)/4 at h₂
    linarith
  have hlog := Real.log_le_log (show 0 < Z lam (w+1)/2 by exact div_pos (Z_pos _ _) two_pos) hcount
  rw [Real.log_div (Z_pos _ _).ne' two_ne_zero, Real.log_mul (States_card_pos w).ne'
    (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hh : Real.log (Z lam (w+1))/s + a*q - Real.log 2/s ≤ Real.log ((States w).card:ℝ)/s := by
    have h := div_le_div_of_nonneg_right hlog hs.le
    field_simp at h ⊢
    nlinarith
  exact lt_of_lt_of_le h₃ hh


lemma count_limit : Tendsto (fun w : ℕ => Real.log ((States w).card:ℝ) / Real.sqrt (w:ℝ))
    atTop (nhds (2*Real.sqrt B)) := by
  have hB : 0 < B := by unfold B; exact div_pos A_pos two_pos
  let k := Real.sqrt B
  have hk : 0 < k := Real.sqrt_pos.2 hB
  have hk2 : k^2=B := Real.sq_sqrt hB.le
  rw [tendsto_order]
  constructor
  · intro v hv
    change v < 2*k at hv
    obtain ⟨x,hx,hx1⟩ := exists_between (show max (0:ℝ) (1-(2*k-v)/(4*k)) < 1 by
      apply max_lt (by norm_num)
      have hp := div_pos (sub_pos.mpr hv) (show 0 < 4*k by positivity)
      linarith)
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxnear := lt_of_le_of_lt (le_max_right (0:ℝ) (1-(2*k-v)/(4*k))) hx
    let a := k/x
    let r := (1-x^2)/2
    let q := x^4
    have ha : 0 < a := div_pos hk hx0
    have hr : 0 < r := by dsimp [r]; nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith)]
    have hr1 : r < 1 := by dsimp [r]; nlinarith
    have hax : a*x=k := div_mul_cancel₀ _ hx0.ne'
    have hab : a^2*x^2 = B := by rw [← mul_pow,hax,hk2]
    have hu' : B < (1-r)*a^2 := by
      rw [← hab]
      have hh : x^2 < 1-r := by dsimp [r]; linarith [show x^2 < 1 by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith)]]
      have := mul_lt_mul_of_pos_right hh (sq_pos_of_pos ha)
      linarith
    have hl' : a^2*q*(1+r) < B := by
      rw [← hab]
      have hx2 : 0 < x^2 := sq_pos_of_pos hx0
      have hx2lt : x^2<1 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith)]
      have hh : x^2 * (1+r) < 1 := by
        dsimp [r]
        nlinarith [mul_pos (sub_pos.mpr hx2lt) (show 0 < 1 - x^2/2 by linarith)]
      have hh2 : q*(1+r)<x^2 := by
        dsimp [q]
        have H := mul_lt_mul_of_pos_right hh hx2
        nlinarith
      have H := mul_lt_mul_of_pos_left hh2 (sq_pos_of_pos ha)
      nlinarith
    have hu : -r*a+B/((1-r)*a)-B/a < 0 := by
      have hp : 0 < (1-r)*a := mul_pos (by linarith) ha
      apply (mul_lt_mul_iff_left₀ hp).mp
      have hcancel : B / a * ((1-r)*a) = B*(1-r) := by field_simp
      rw [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne',hcancel,zero_mul]
      have H := mul_lt_mul_of_pos_left hu' hr
      nlinarith
    have hl : r*a*q+B/((1+r)*a)-B/a < 0 := by
      have hp : 0 < (1+r)*a := mul_pos (by linarith) ha
      apply (mul_lt_mul_iff_left₀ hp).mp
      have hcancel : B / a * ((1+r)*a) = B*(1+r) := by field_simp
      rw [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne',hcancel,zero_mul]
      have H := mul_lt_mul_of_pos_left hl' hr
      nlinarith
    have hv' : v < B/a+a*q := by
      have he : B/a+a*q = k*(x+x^3) := by
        dsimp [a,q]
        rw [← hk2]
        field_simp
      rw [he]
      have hnear := (lt_div_iff₀ (show 0 < 4*k by positivity)).1 (show 1-x < (2*k-v)/(4*k) by linarith)
      have hxloss : 1-x^3 ≤ 3*(1-x) := by nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ x+2 by linarith)]
      have H := mul_le_mul_of_nonneg_left hxloss hk.le
      nlinarith
    exact count_lower_eventual a r q v ha hr hr1 hu hl hv'
  · intro v hv
    have he : B/k+k = 2*k := by rw [← hk2]; field_simp; ring
    exact count_upper_eventual k v hk (by simpa [he] using hv)

theorem grading_asymptotic : ∃ c:ℝ, 0<c ∧ Tendsto
    (fun w : ℕ => Real.log ((States w).card:ℝ) / Real.sqrt (w:ℝ)) atTop (nhds c) := by
  refine ⟨2*Real.sqrt B, mul_pos two_pos (Real.sqrt_pos.2 (div_pos A_pos two_pos)), count_limit⟩


lemma layer_zero (w : ℕ) : (Layer w 0).card = 1 := by
  classical
  have he : Layer w 0 = {∅} := by
    ext I
    simp only [Layer,Finset.mem_filter,Finset.card_eq_zero,Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      subst I
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [W]⟩, rfl⟩
  simp [he]

lemma layer_one_pos (w : ℕ) (hw : 1≤w) : 0 < (Layer w 1).card := by
  apply Finset.card_pos.mpr
  refine ⟨{0}, ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      simp
    · simpa [W] using hw
  · simp

lemma state_card_le (w : ℕ) {I : Finset ℕ} (hI : I ∈ States w) : I.card ≤ w+1 := by
  have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  simpa using Finset.card_le_card h

lemma states_partition (w : ℕ) :
    (States w).card = ∑ k ∈ Finset.range (w+2), (Layer w k).card := by
  apply Finset.card_eq_sum_card_fiberwise
  intro I hI
  exact Finset.mem_range.mpr (by have := state_card_le w hI; omega)

lemma exists_max_layer (w : ℕ) (hw : 1≤w) :
    ∃ m : ℕ, 0<m ∧ m≤w+1 ∧ 0<(Layer w m).card ∧
      (∀ k : ℕ, 0<k → (Layer w k).card ≤ (Layer w m).card) ∧
      (Layer w m).card ≤ (States w).card ∧
      (States w).card ≤ (w+2)*(Layer w m).card := by
  classical
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range (w+1))
    (fun i => (Layer w (i+1)).card) (by simp)
  let m := i+1
  have hm : 0<m := by dsimp [m]; omega
  have hm' : m≤w+1 := by dsimp [m]; have := Finset.mem_range.mp hi; omega
  have hp : 0 < (Layer w m).card := lt_of_lt_of_le (layer_one_pos w hw)
    (hmax 0 (by simp))
  have hall : ∀ k : ℕ, 0<k → (Layer w k).card ≤ (Layer w m).card := by
    intro k hk
    by_cases h : k≤w+1
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact hmax j (Finset.mem_range.mpr (by omega))
    · have he : Layer w k = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro I hI
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hI
        have := state_card_le w h1
        omega
      simp [he]
  refine ⟨m,hm,hm',hp,hall,Finset.card_le_card (Finset.filter_subset _ _),?_⟩
  rw [states_partition, Finset.sum_range_succ', layer_zero]
  calc
    _ ≤ (∑ _ ∈ Finset.range (w+1), (Layer w m).card)+1 := by
      exact Nat.add_le_add_right (Finset.sum_le_sum fun j hj => hall (j+1) (by omega)) 1
    _ ≤ (w+2)*(Layer w m).card := by
      simp
      nlinarith

lemma log_polynomial_loss :
    Tendsto (fun w : ℕ => Real.log ((w:ℝ)+2) / Real.sqrt (w:ℝ)) atTop (nhds 0) := by
  have hh := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have hh' : Tendsto (fun w : ℕ => Real.log (w:ℝ)/Real.sqrt (w:ℝ)) atTop (nhds 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using hh.comp (tendsto_natCast_atTop_atTop : Tendsto (fun w : ℕ => (w:ℝ)) atTop atTop)
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun w : ℕ => Real.log (w:ℝ)/Real.sqrt (w:ℝ) +
    Real.log 3 / Real.sqrt (w:ℝ)) atTop (nhds 0) by simpa using hh'.add (sqrt_tendsto.const_div_atTop (Real.log 3)))
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hw' : 1≤(w:ℝ) := by exact_mod_cast hw
    have hlog := Real.log_le_log (show 0 < (w:ℝ)+2 by positivity)
      (show (w:ℝ)+2 ≤ (w:ℝ)*3 by linarith)
    rw [Real.log_mul (by linarith : (w:ℝ) ≠ 0) (by norm_num)] at hlog
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)

lemma layer_limit_of_max (m : ℕ → ℕ)
    (hm : ∀ᶠ w in atTop, 0<(Layer w (m w)).card ∧
      (Layer w (m w)).card ≤ (States w).card ∧
      (States w).card ≤ (w+2)*(Layer w (m w)).card) :
    Tendsto (fun w : ℕ => Real.log ((Layer w (m w)).card:ℝ)/Real.sqrt (w:ℝ))
      atTop (nhds (2*Real.sqrt B)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun w : ℕ =>
    Real.log ((States w).card:ℝ)/Real.sqrt (w:ℝ) - Real.log ((w:ℝ)+2)/Real.sqrt (w:ℝ))
    atTop (nhds (2*Real.sqrt B)) by simpa using count_limit.sub log_polynomial_loss) count_limit ?_ ?_
  · filter_upwards [hm] with w ⟨hp,hu,hl⟩
    have hlog := Real.log_le_log (States_card_pos w) (show ((States w).card:ℝ) ≤ ((w:ℝ)+2)*((Layer w (m w)).card:ℝ) by exact_mod_cast hl)
    rw [Real.log_mul (by positivity : (w:ℝ)+2 ≠ 0) (by exact_mod_cast hp.ne')] at hlog
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith
  · filter_upwards [hm] with w ⟨hp,hu,hl⟩
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hu)) (Real.sqrt_nonneg _)

theorem exists_layer_asymptotic : ∃ (m : ℕ → ℕ),
    (∀ᶠ w in atTop, 0<m w ∧ m w≤w+1 ∧ 0<(Layer w (m w)).card ∧
      (∀ k : ℕ, 0<k → (Layer w k).card≤(Layer w (m w)).card)) ∧
    Tendsto (fun w : ℕ => Real.log ((Layer w (m w)).card:ℝ)/Real.sqrt (w:ℝ))
      atTop (nhds (2*Real.sqrt B)) := by
  classical
  let m : ℕ → ℕ := fun w => if h : 1≤w then Classical.choose (exists_max_layer w h) else 0
  have hspec : ∀ᶠ w in atTop, 0<m w ∧ m w≤w+1 ∧ 0<(Layer w (m w)).card ∧
      (∀ k : ℕ, 0<k → (Layer w k).card≤(Layer w (m w)).card) ∧
      (Layer w (m w)).card ≤ (States w).card ∧
      (States w).card ≤ (w+2)*(Layer w (m w)).card := by
    filter_upwards [eventually_ge_atTop 1] with w hw
    simpa [m,hw] using Classical.choose_spec (exists_max_layer w hw)
  exact ⟨m,hspec.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,
    layer_limit_of_max m (hspec.mono fun _ h => ⟨h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩)⟩



end CrossingCount

set_option maxHeartbeats 2000000
open Filter Asymptotics
open scoped Topology
namespace CrossingAssembly
universe v

theorem log_error {n : Nat → Int} {q : Nat → Nat} {c : Real}
    (hn : ∀ j, (n j : Real) ≠ 0)
    (h : Tendsto (fun j => Real.log (q j : Real) / (n j : Real)) atTop (𝓝 c)) :
    IsLittleO atTop (fun j => Real.log (q j : Real) - (n j : Real) * c)
      (fun j => (n j : Real)) := by
  apply isLittleO_of_tendsto (fun j hj => False.elim (hn j hj))
  convert h.sub (tendsto_const_nhds (x := c)) using 1
  · ext j
    simp [sub_div, mul_div_cancel_left₀, mul_comm, hn j]
  · simp

theorem endpoint_of_normalized (t u eta : Real) (n : Nat → Int)
    (dX dY bP bM : Nat → Nat)
    (hn : Tendsto n atTop atTop) (hnz : ∀ j, (n j : Real) ≠ 0)
    (pos : ∀ j, 0 < dX j ∧ 0 < dY j ∧ 0 < bP j ∧ 0 < bM j)
    (hx : Tendsto (fun j => Real.log (dX j : Real) / (n j : Real)) atTop (𝓝 t))
    (hy : Tendsto (fun j => Real.log (dY j : Real) / (n j : Real)) atTop (𝓝 u))
    (hp : Tendsto (fun j => Real.log (bP j : Real) / (n j : Real)) atTop (𝓝 (Real.sqrt (t^2+u^2+eta))))
    (hm : Tendsto (fun j => Real.log (bM j : Real) / (n j : Real)) atTop (𝓝 (Real.sqrt (t^2+u^2-eta))))
    (finite : ∀ (K : Type v) [Field K] (j : Nat),
      ∃ Tp Tm : Fin (dX j) → Fin (dX j) → Fin (dY j) → Fin (dY j) → K,
      (∀ i k a b, (if i=k then (1:K) else 0)*(if a=b then (1:K) else 0) = Tp i k a b + Tm i k a b) ∧
      (Matrix.of (fun r c : Fin (dX j) × Fin (dY j) => Tp r.1 c.1 r.2 c.2)).rank ≤ bP j ∧
      (Matrix.of (fun r c : Fin (dX j) × Fin (dY j) => Tm r.1 c.1 c.2 r.2)).rank ≤ bM j) :
    ∃ (n : Nat → Int) (dX dY : Nat → Nat)
      (errX errY errPlus errMinus : Nat → Real),
      let scale := fun j : Nat => (n j : Real)
      Tendsto n atTop atTop ∧
      IsLittleO atTop errX scale ∧ IsLittleO atTop errY scale ∧
      IsLittleO atTop errPlus scale ∧ IsLittleO atTop errMinus scale ∧
      (∀ j : Nat, 0 < dX j ∧ 0 < dY j ∧
        Real.log (dX j : Real) = scale j * t + errX j ∧
        Real.log (dY j : Real) = scale j * u + errY j) ∧
      ∀ (K : Type v) [Field K] (j : Nat),
        let X := Fin (dX j)
        let Y := Fin (dY j)
        ∃ (Tplus Tminus : X → X → Y → Y → K),
          (∀ (xp xm : X) (yp ym : Y),
            (if xp = xm then (1 : K) else 0) * (if yp = ym then 1 else 0) =
              Tplus xp xm yp ym + Tminus xp xm yp ym) ∧
          (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
            Tplus row.1 col.1 row.2 col.2)) : Real) ≤
              Real.exp (scale j * Real.sqrt (t^2+u^2+eta) + errPlus j) ∧
          (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
            Tminus row.1 col.1 col.2 row.2)) : Real) ≤
              Real.exp (scale j * Real.sqrt (t^2+u^2-eta) + errMinus j) := by
  refine ⟨n,dX,dY,_,_,_,_, hn, log_error hnz hx, log_error hnz hy,
      log_error hnz hp, log_error hnz hm, ?_, ?_⟩
  · intro j
    exact ⟨(pos j).1,(pos j).2.1, by ring, by ring⟩
  · intro K _ j
    obtain ⟨Tp,Tm,hid,hpr,hmr⟩ := finite K j
    refine ⟨Tp,Tm,hid,?_ ,?_⟩
    · rw [show (n j : Real) * Real.sqrt (t ^ 2 + u ^ 2 + eta) +
        (Real.log (bP j : Real) - (n j : Real) * Real.sqrt (t ^ 2 + u ^ 2 + eta)) =
        Real.log (bP j : Real) by ring, Real.exp_log (by exact_mod_cast (pos j).2.2.1)]
      exact_mod_cast hpr
    · rw [show (n j : Real) * Real.sqrt (t ^ 2 + u ^ 2 - eta) +
        (Real.log (bM j : Real) - (n j : Real) * Real.sqrt (t ^ 2 + u ^ 2 - eta)) =
        Real.log (bM j : Real) by ring, Real.exp_log (by exact_mod_cast (pos j).2.2.2)]
      exact_mod_cast hmr




theorem count_rate (n : Nat → Int) (h D : Nat → Nat) (c r : Real)
    (hn : ∀ j, (n j : Real) ≠ 0)
    (hh : Tendsto h atTop atTop)
    (hD : Tendsto (fun k : Nat => Real.log (D k : Real) / Real.sqrt (k : Real)) atTop (𝓝 c))
    (hr : Tendsto (fun j => Real.sqrt (h j : Real) / (n j : Real)) atTop (𝓝 r)) :
    Tendsto (fun j => Real.log (D (h j) : Real) / (n j : Real)) atTop (𝓝 (c*r)) := by
  apply ((hD.comp hh).mul hr).congr'
  filter_upwards [hh.eventually_ge_atTop 1] with j hj
  dsimp
  have hpos : 0 < Real.sqrt (h j : Real) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < h j by omega))
  field_simp [ne_of_gt hpos, hn j]

theorem rate_overhead (n : Nat → Int) (H b : Nat → Nat) (r : Real)
    (hn : ∀ j, (n j : Real) ≠ 0)
    (hb : ∀ j, 0 < b j)
    (hlog : Tendsto (fun j => Real.log ((H j : Real)+1) / (n j : Real)) atTop (𝓝 0))
    (hr : Tendsto (fun j => Real.log (b j : Real) / (n j : Real)) atTop (𝓝 r)) :
    Tendsto (fun j => Real.log (((H j+1)^3*b j : Nat) : Real) / (n j : Real)) atTop (𝓝 r) := by
  have hh : ∀ j, 0 < (H j : Real)+1 := by intro j; positivity
  have hbp : ∀ j, 0 < (b j : Real) := by exact_mod_cast hb
  have ht := ((tendsto_const_nhds (x := (3:Real))).mul hlog).add hr
  simp only [mul_zero, zero_add] at ht
  apply ht.congr
  intro j
  push_cast
  rw [Real.log_mul (pow_ne_zero _ (ne_of_gt (hh j))) (ne_of_gt (hbp j)), Real.log_pow, add_div]
  ring




-- Use the same positive diverging square scale in all four cutoffs, retaining
-- the signed integer floor for the shift even when eta < 0.
theorem intFloor_rate (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (r : Real) :
    Tendsto (fun j => (Int.floor ((N j)^2*r) : Real) / (N j)^2) atTop (𝓝 r) := by
  have hsq : Tendsto (fun j => (N j)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN
  have hi := tendsto_inv_atTop_zero.comp hsq
  have hl := (tendsto_const_nhds (x := r)).sub hi
  simp only [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds <;> intro j
  · dsimp
    have hp : 0 < (N j)^2 := pow_pos (hn j) _
    apply (le_div_iff₀ hp).2
    have hfl := Int.lt_floor_add_one ((N j)^2*r)
    calc
      (r - ((N j)^2)⁻¹) * (N j)^2 = (N j)^2*r - 1 := by field_simp [ne_of_gt (hn j)] <;> ring
      _ ≤ (Int.floor ((N j)^2*r) : Real) := by linarith
  · dsimp
    apply (div_le_iff₀ (pow_pos (hn j) 2)).2
    exact (Int.floor_le ((N j)^2*r)).trans_eq (mul_comm _ _)




theorem natFloor_rate (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (r : Real) (hr : 0 ≤ r) :
    Tendsto (fun j => (Nat.floor ((N j)^2*r) : Real) / (N j)^2) atTop (𝓝 r) := by
  apply (intFloor_rate N hN hn r).congr
  intro j
  rw [natCast_floor_eq_intCast_floor (mul_nonneg (sq_nonneg _) hr)]

theorem sqrt_rate (N : Nat → Real) (hn : ∀ j, 0 < N j)
    (h : Nat → Nat) (r : Real)
    (hh : Tendsto (fun j => (h j : Real)/(N j)^2) atTop (𝓝 r)) :
    Tendsto (fun j => Real.sqrt (h j : Real) / N j) atTop (𝓝 (Real.sqrt r)) := by
  apply hh.sqrt.congr
  intro j
  rw [Real.sqrt_div (Nat.cast_nonneg _) ((N j)^2), Real.sqrt_sq (hn j).le]




theorem diverges_of_positive_rate (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (h : Nat → Nat) (r : Real) (hr : 0 < r)
    (hh : Tendsto (fun j => (h j : Real)/(N j)^2) atTop (𝓝 r)) :
    Tendsto h atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := Real)).mp
  have hsq : Tendsto (fun j => (N j)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN
  have hbase := hsq.const_mul_atTop (show 0 < r/2 by linarith)
  apply tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [hh.eventually (Ioi_mem_nhds (show r/2 < r by linarith))] with j hj
  exact le_of_lt ((lt_div_iff₀ (pow_pos (hn j) 2)).mp hj)

theorem cutoff_rate (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (r q shift : Real) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hp : 0 < r + q + 2*shift) :
    let z := fun j => (Nat.floor ((N j)^2*r) : Int) + Nat.floor ((N j)^2*q) + 2*Int.floor ((N j)^2*shift)
    (∀ᶠ j in atTop, 0 ≤ z j) ∧
      Tendsto (fun j => (Int.toNat (z j) : Real)/(N j)^2) atTop (𝓝 (r+q+2*shift)) := by
  dsimp only
  let z := fun j => (Nat.floor ((N j)^2*r) : Int) + Nat.floor ((N j)^2*q) + 2*Int.floor ((N j)^2*shift)
  have ht := (natFloor_rate N hN hn r hr).add (natFloor_rate N hN hn q hq)
  have hs := (tendsto_const_nhds (x := (2:Real))).mul (intFloor_rate N hN hn shift)
  have hz : Tendsto (fun j => (z j : Real)/(N j)^2) atTop (𝓝 (r+q+2*shift)) := by
    apply (ht.add hs).congr
    intro j
    dsimp [z]
    push_cast
    ring
  have hpos : ∀ᶠ j in atTop, 0 ≤ z j := by
    filter_upwards [hz.eventually (Ioi_mem_nhds hp)] with j hj
    have hJ : 0 < (z j : Real) / (N j)^2 := hj
    have hzp : 0 < (z j : Real) := (div_pos_iff.mp hJ).resolve_right (fun h => (not_lt_of_ge (sq_nonneg _) h.2))
      |>.1
    exact_mod_cast hzp.le
  refine ⟨hpos, hz.congr' ?_⟩
  filter_upwards [hpos] with j hj
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]

theorem cutoff_rate_signed (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (r q shift : Real) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (s : Nat → Int) (hshift : Tendsto (fun j => (s j : Real)/(N j)^2) atTop (𝓝 shift))
    (hp : 0 < r + q + 2*shift) :
    let z := fun j => (Nat.floor ((N j)^2*r) : Int) + Nat.floor ((N j)^2*q) + 2*s j
    (∀ᶠ j in atTop, 0 ≤ z j) ∧
      Tendsto (fun j => (Int.toNat (z j) : Real)/(N j)^2) atTop (𝓝 (r+q+2*shift)) := by
  dsimp only
  let z := fun j => (Nat.floor ((N j)^2*r) : Int) + Nat.floor ((N j)^2*q) + 2*s j
  have ht := (natFloor_rate N hN hn r hr).add (natFloor_rate N hN hn q hq)
  have hs := (tendsto_const_nhds (x := (2:Real))).mul hshift
  have hz : Tendsto (fun j => (z j : Real)/(N j)^2) atTop (𝓝 (r+q+2*shift)) := by
    apply (ht.add hs).congr
    intro j
    dsimp [z]
    push_cast
    ring
  have hpos : ∀ᶠ j in atTop, 0 ≤ z j := by
    filter_upwards [hz.eventually (Ioi_mem_nhds hp)] with j hj
    have hJ : 0 < (z j : Real) / (N j)^2 := hj
    have hzp : 0 < (z j : Real) := (div_pos_iff.mp hJ).resolve_right (fun h => (not_lt_of_ge (sq_nonneg _) h.2))
      |>.1
    exact_mod_cast hzp.le
  refine ⟨hpos, hz.congr' ?_⟩
  filter_upwards [hpos] with j hj
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]






theorem floor_log_overhead (N : Nat → Real) (hN : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (r : Real) (hr : 0 ≤ r) :
    Tendsto (fun j => Real.log ((Nat.floor ((N j)^2*r) : Real)+1)/N j) atTop (𝓝 0) := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN
  have hi := tendsto_inv_atTop_zero.comp hN
  have hlim := ((tendsto_const_nhds (x := Real.log (r+1))).mul hi).add
    ((tendsto_const_nhds (x := (2:Real))).mul hl)
  simp only [mul_zero, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun j => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := Real) (Nat.floor ((N j)^2*r))])) (hn j).le
  · filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hnj : 0 < N j := hn j
    have hnr : 0 < r+1 := by linarith
    have hfl := Nat.floor_le (show 0 ≤ (N j)^2*r by positivity)
    have hle : (Nat.floor ((N j)^2*r) : Real)+1 ≤ (r+1)*(N j)^2 := by
      calc
        _ ≤ (N j)^2*r+1 := by linarith
        _ ≤ (N j)^2*r+(N j)^2 := by gcongr; nlinarith
        _ = _ := by ring
    have hlog := Real.log_le_log (show 0 < (Nat.floor ((N j)^2*r) : Real)+1 by positivity) hle
    calc
      _ ≤ Real.log ((r+1)*(N j)^2)/N j := div_le_div_of_nonneg_right hlog hnj.le
      _ = _ := by
        dsimp
        rw [Real.log_mul (ne_of_gt hnr) (pow_ne_zero _ (ne_of_gt hnj)), Real.log_pow]
        ring

end CrossingAssembly
namespace ShiftedWick
open scoped BigOperators
open Finset
def C (p q n : Nat) : Nat := ∑ x ∈ range (n+1), (x+p).choose p * (n-x+q).choose q

theorem C_closed (p q n : Nat) : C p q n = (n+p+q+1).choose (p+q+1) := by
  induction p generalizing n with
  | zero =>
    unfold C
    simp only [Nat.add_zero,Nat.choose_zero_right,one_mul,zero_add]
    rw [show (∑ x ∈ range (n+1), (n-x+q).choose q) = ∑ x ∈ range (n+1), (x+q).choose q by
      simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect (f:=fun x => (x+q).choose q) (n+1))]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.sum_range_add_choose n q
  | succ p ih =>
    induction n with
    | zero => simp [C]
    | succ n ihn =>
      have hrec : C (p+1) q (n+1) = C p q (n+1) + C (p+1) q n := by
        unfold C
        rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ' (f:=fun x => (x+p).choose p * (n+1-x+q).choose q)]
        simp only [zero_add, Nat.choose_self, one_mul, Nat.sub_zero]
        have hsum : (∑ k ∈ range (n + 1), (k + 1 + (p + 1)).choose (p + 1) * (n + 1 - (k + 1) + q).choose q) =
          (∑ k ∈ range (n + 1), (k + 1 + p).choose p * (n + 1 - (k + 1) + q).choose q) +
          (∑ x ∈ range (n + 1), (x + (p + 1)).choose (p + 1) * (n - x + q).choose q) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          rw [show x + 1 + (p+1) = (x+1+p)+1 by omega, Nat.choose_succ_succ]
          have he : (n+1-(x+1)+q) = n-x+q := by omega
          rw [he,show x+1+p=x+(p+1) by omega]
          ring
        omega
      rw [hrec, ih, ihn]
      calc
        _ = (n+1+p+q+1).choose (p+q+1) + (n+1+p+q+1).choose ((p+q+1)+1) := by congr 1 <;> congr 1 <;> omega
        _ = (n+1+(p+1)+q+1).choose (p+1+q+1) := by rw [← Nat.choose_succ_succ]; congr 1 <;> omega
end ShiftedWick

namespace ShiftedWick
open scoped BigOperators
open Finset
/-- finite sum on the actual same-sided support, p and q are order minus one. -/
def convInf (p q : Nat) (f g : Int → Int) (k : Int) : Int :=
  if k ≤ -(p:Int)-(q:Int)-2 then
    ∑ x ∈ range (Int.toNat (-k-(p:Int)-(q:Int)-2)+1),
      f (-(p:Int)-1-x) * g (k+(p:Int)+1+x)
  else 0

def convZero (f g : Int → Int) (k : Int) : Int :=
  if 0≤k then ∑ x ∈ range (Int.toNat k+1), f x * g (k-x) else 0

theorem convInf_poles (p q : Nat) (k : Int) :
    convInf p q (poleInf p) (poleInf q) k = poleInf (p+q+1) k := by
  unfold convInf
  by_cases h : k ≤ -(p:Int)-(q:Int)-2
  · let n := Int.toNat (-k-(p:Int)-(q:Int)-2)
    have hn : (n:Int) = -k-(p:Int)-(q:Int)-2 := by dsimp [n]; omega
    rw [if_pos h]
    have hh : k ≤ -((p+q+1:Nat):Int)-1 := by omega
    rw [poleInf, if_pos hh]
    have hs : Int.toNat (-k-1) = n+p+q+1 := by omega
    rw [hs,← C_closed p q n]
    unfold C
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x≤n := by change x ∈ range (n+1) at hx; exact Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    unfold poleInf
    have h1 : -(p:Int)-1-x ≤ -(p:Int)-1 := by omega
    have h2 : k+(p:Int)+1+x ≤ -(q:Int)-1 := by omega
    rw [if_pos h1,if_pos h2]
    have e1 : Int.toNat (-(-(p:Int)-1-x)-1)=x+p := by omega
    have e2 : Int.toNat (-(k+(p:Int)+1+x)-1)=n-x+q := by omega
    rw [e1,e2]
  · rw [if_neg h,poleInf,if_neg (by omega)]

theorem convZero_poles (p q : Nat) (k : Int) :
    convZero (poleZero p) (poleZero q) k = poleZero (p+q+1) k := by
  unfold convZero
  by_cases h : 0≤k
  · rw [if_pos h,poleZero,if_pos h]
    let n := Int.toNat k
    have hn : (n:Int)=k := by dsimp [n]; omega
    rw [show Int.toNat k+(p+q+1)=n+p+q+1 by omega,← C_closed p q n]
    unfold C
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x≤n := by change x ∈ range (n+1) at hx; exact Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    unfold poleZero
    have h1 : (0:Int)≤x := by omega
    have h2 : 0≤k-(x:Int) := by omega
    rw [if_pos h1,if_pos h2]
    have e1 : Int.toNat (x:Int)=x := by omega
    have e2 : Int.toNat (k-(x:Int))=n-x := by omega
    rw [e1,e2,show p+q+1+1=(p+1)+(q+1) by omega,pow_add]
    ring
  · rw [if_neg h,poleZero,if_neg h]

def shiftCoeff (d : Int) (f : Int → Int) (k : Int) := f (k-d)

theorem mulZm1_shift (d : Int) (f : Int → Int) :
    mulZm1 (shiftCoeff d f) = shiftCoeff d (mulZm1 f) := by
  funext k
  simp only [mulZm1,shiftCoeff]
  rw [show k-1-d=k-d-1 by omega]

theorem multPow_shift (n : Nat) (d : Int) (f : Int → Int) :
    multPow n (shiftCoeff d f)=shiftCoeff d (multPow n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [multPow,mulZm1_shift,ih]

theorem pole_cancel : mulZm1 (poleInf 0) = mulZm1 (poleZero 0) := by
  funext k
  have h := pole_diff_base k
  have h' := pole_diff_base (k-1)
  unfold mulZm1
  omega

theorem multPow_add (a b : Nat) (f : Int → Int) :
    multPow (a+b) f = multPow b (multPow a f) := by
  induction a generalizing f with
  | zero => simp [multPow]
  | succ a ih => rw [Nat.succ_add, multPow, multPow, ih]

theorem partial_cancel (L p : Nat) (h : p+1≤L) (d k : Int) :
    multPow L (shiftCoeff d (poleInf p)) k =
    multPow L (shiftCoeff d (poleZero p)) k := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  subst L
  rw [multPow_shift,multPow_shift,multPow_add (p+1) a (poleInf p),multPow_add (p+1) a (poleZero p)]
  have hI : multPow (p+1) (poleInf p)=mulZm1 (poleInf 0) := by
    rw [multPow_add,show poleInf p = poleInf (0+p) by simp,multPow_inf]
    rfl
  have hZ : multPow (p+1) (poleZero p)=mulZm1 (poleZero 0) := by
    rw [multPow_add,show poleZero p = poleZero (0+p) by simp,multPow_zero]
    rfl
  rw [hI,hZ,pole_cancel]

theorem full_residue_shift (p : Nat) (d k : Int) :
    multPow p (shiftCoeff d (poleInf p)) k -
      multPow p (shiftCoeff d (poleZero p)) k = 1 := by
  rw [multPow_shift,multPow_shift]
  exact residue_scalar p (k-d)






end ShiftedWick

namespace ShiftedWick
open scoped BigOperators
open Finset
def addedOrder (ls : List Nat) : Nat := (ls.map (·+1)).sum
/-- Left-associated finite same-sided coefficient convolution, carrying accumulated order. -/
def infMany (p : Nat) (f : Int → Int) : List Nat → Int → Int
  | [] => f
  | q::qs => infMany (p+q+1) (convInf p q f (poleInf q)) qs
def zeroMany (f : Int → Int) : List Nat → Int → Int
  | [] => f
  | q::qs => zeroMany (convZero f (poleZero q)) qs

theorem infMany_closed (p : Nat) (ls : List Nat) :
    infMany p (poleInf p) ls = poleInf (p+addedOrder ls) := by
  induction ls generalizing p with
  | nil => simp [infMany,addedOrder]
  | cons q qs ih =>
    simp only [infMany,funext (convInf_poles p q),ih, addedOrder,List.map_cons,List.sum_cons]
    congr 1
    omega

theorem zeroMany_closed (p : Nat) (ls : List Nat) :
    zeroMany (poleZero p) ls = poleZero (p+addedOrder ls) := by
  induction ls generalizing p with
  | nil => simp [zeroMany,addedOrder]
  | cons q qs ih =>
    simp only [zeroMany,funext (convZero_poles p q),ih,addedOrder,List.map_cons,List.sum_cons]
    congr 1
    omega

theorem many_full (p : Nat) (ls : List Nat) (d k : Int) :
    multPow (p+addedOrder ls) (shiftCoeff d (infMany p (poleInf p) ls)) k -
      multPow (p+addedOrder ls) (shiftCoeff d (zeroMany (poleZero p) ls)) k = 1 := by
  rw [infMany_closed,zeroMany_closed]
  exact full_residue_shift _ _ _

theorem many_partial (L p : Nat) (ls : List Nat) (h : p+addedOrder ls+1≤L) (d k : Int) :
    multPow L (shiftCoeff d (infMany p (poleInf p) ls)) k =
      multPow L (shiftCoeff d (zeroMany (poleZero p) ls)) k := by
  rw [infMany_closed,zeroMany_closed]
  exact partial_cancel _ _ h _ _

/-- Zero matched terms have the same Laurent polynomial coefficients at zero and infinity. -/
theorem noMatches_cancel (L : Nat) (P : Int → Int) (d k : Int) :
    multPow L (shiftCoeff d P) k - multPow L (shiftCoeff d P) k = 0 := sub_self _



end ShiftedWick

namespace ShiftedWick
open scoped BigOperators
open Finset

def scaleCoeff (a : Int) (f : Int → Int) (k : Int) := a*f k
theorem convInf_scale (p q : Nat) (a b : Int) (f g : Int → Int) :
    convInf p q (scaleCoeff a f) (scaleCoeff b g) =
      scaleCoeff (a*b) (convInf p q f g) := by
  funext k
  unfold convInf scaleCoeff
  split <;> rename_i h
  · simp only [h,if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  · simp [h]
theorem convZero_scale (a b : Int) (f g : Int → Int) :
    convZero (scaleCoeff a f) (scaleCoeff b g) =
      scaleCoeff (a*b) (convZero f g) := by
  funext k
  unfold convZero scaleCoeff
  split <;> rename_i h
  · simp only [h,if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  · simp [h]
theorem multPow_scaleCoeff (n : Nat) (a : Int) (f : Int → Int) :
    multPow n (scaleCoeff a f)=scaleCoeff a (multPow n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : mulZm1 (scaleCoeff a f)=scaleCoeff a (mulZm1 f) := by funext k; simp [mulZm1,scaleCoeff]; ring
    simp only [multPow,h,ih]
def pairWeight (ij : Nat × Nat) : Int := (-1)^ij.1 * ((ij.1+ij.2).choose ij.1 : Int)
def pairOrder (ps : List (Nat × Nat)) : Nat := (ps.map (fun ij => ij.1+ij.2+1)).sum
def pairWeights (ps : List (Nat × Nat)) : Int := (ps.map pairWeight).prod

def contractManyInf (p : Nat) (f : Int → Int) : List (Nat × Nat) → Int → Int
  | [] => f
  | ij::ps => contractManyInf (p+ij.1+ij.2+1)
    (convInf p (ij.1+ij.2) f (contractionInf ij.1 ij.2)) ps
def contractManyZero (f : Int → Int) : List (Nat × Nat) → Int → Int
  | [] => f
  | ij::ps => contractManyZero (convZero f (contractionZero ij.1 ij.2)) ps

theorem contractManyInf_closed (p : Nat) (a : Int) (ps : List (Nat × Nat)) :
    contractManyInf p (scaleCoeff a (poleInf p)) ps =
      scaleCoeff (a*pairWeights ps) (poleInf (p+pairOrder ps)) := by
  induction ps generalizing p a with
  | nil => simp [contractManyInf,pairWeights,pairOrder]
  | cons ij ps ih =>
    have hh : contractionInf ij.1 ij.2 = scaleCoeff (pairWeight ij) (poleInf (ij.1+ij.2)) :=
      funext (contractionInf_closed ij.1 ij.2)
    rw [contractManyInf,hh,convInf_scale,funext (convInf_poles p (ij.1+ij.2))]
    rw [show p+ij.1+ij.2+1 = p+(ij.1+ij.2)+1 by omega,ih]
    simp only [pairWeights,pairOrder,List.map_cons,List.prod_cons,List.sum_cons,mul_assoc]
    congr 2
    omega

theorem contractManyZero_closed (p : Nat) (a : Int) (ps : List (Nat × Nat)) :
    contractManyZero (scaleCoeff a (poleZero p)) ps =
      scaleCoeff (a*pairWeights ps) (poleZero (p+pairOrder ps)) := by
  induction ps generalizing p a with
  | nil => simp [contractManyZero,pairWeights,pairOrder]
  | cons ij ps ih =>
    have hh : contractionZero ij.1 ij.2 = scaleCoeff (pairWeight ij) (poleZero (ij.1+ij.2)) :=
      funext (contractionZero_closed ij.1 ij.2)
    rw [contractManyZero,hh,convZero_scale,funext (convZero_poles p (ij.1+ij.2)),ih]
    simp only [pairWeights,pairOrder,List.map_cons,List.prod_cons,List.sum_cons,mul_assoc]
    congr 2
    omega

/-- Full matching scalar residue, for nonempty list with leading pair ij. -/
theorem contractions_full (ij : Nat × Nat) (ps : List (Nat × Nat)) (d k : Int) :
    multPow (ij.1+ij.2+pairOrder ps)
      (shiftCoeff d (contractManyInf (ij.1+ij.2) (contractionInf ij.1 ij.2) ps)) k -
    multPow (ij.1+ij.2+pairOrder ps)
      (shiftCoeff d (contractManyZero (contractionZero ij.1 ij.2) ps)) k =
      pairWeight ij * pairWeights ps := by
  rw [funext (contractionInf_closed ij.1 ij.2),funext (contractionZero_closed ij.1 ij.2)]
  change multPow _ (shiftCoeff _ (contractManyInf _ (scaleCoeff (pairWeight ij) _) _)) _ -
    multPow _ (shiftCoeff _ (contractManyZero (scaleCoeff (pairWeight ij) _) _)) _ = _
  rw [contractManyInf_closed,contractManyZero_closed,multPow_shift,multPow_shift,multPow_scaleCoeff,multPow_scaleCoeff]
  unfold shiftCoeff scaleCoeff
  have h := residue_scalar (ij.1+ij.2+pairOrder ps) (k-d)
  rw [← mul_sub,h,mul_one]
theorem contractions_partial (L : Nat) (ij : Nat × Nat) (ps : List (Nat × Nat))
    (h : ij.1+ij.2+pairOrder ps+1≤L) (d k : Int) :
    multPow L (shiftCoeff d (contractManyInf (ij.1+ij.2) (contractionInf ij.1 ij.2) ps)) k =
    multPow L (shiftCoeff d (contractManyZero (contractionZero ij.1 ij.2) ps)) k := by
  rw [funext (contractionInf_closed ij.1 ij.2),funext (contractionZero_closed ij.1 ij.2)]
  change multPow _ (shiftCoeff _ (contractManyInf _ (scaleCoeff (pairWeight ij) _) _)) _ =
    multPow _ (shiftCoeff _ (contractManyZero (scaleCoeff (pairWeight ij) _) _)) _
  rw [contractManyInf_closed,contractManyZero_closed,multPow_shift,multPow_shift,multPow_scaleCoeff,multPow_scaleCoeff]
  unfold shiftCoeff scaleCoeff
  congr 1
  have hh := partial_cancel L (ij.1+ij.2+pairOrder ps) h 0 (k-d)
  rw [multPow_shift,multPow_shift] at hh
  simpa [shiftCoeff] using hh



end ShiftedWick
namespace CrossingFinal
set_option maxHeartbeats 10000000
open Filter Asymptotics CrossingCut
open scoped Topology BigOperators
universe v
def IntegerResidue : Prop :=
  ∀ H E m : Nat, 0 < m → ∀ s : Int,
    0 ≤ (E:Int)+H+2*s → 0 ≤ (E:Int)+H-2*s →
    ∀ i j : X H m, ∀ a b : Y E,
    CrossingAdapter.rawPlus (K:=Int) H E m ((E:Int)+H+2*s).toNat s i j a b +
    CrossingAdapter.rawMinus H E m ((E:Int)+H-2*s).toNat s i j a b =
    CrossingPascal.layerSigned Int i j * if a=b then 1 else 0

theorem assembled (residue : IntegerResidue) (t u eta : Real)
    (ht : 0 < t) (hu : 0 < u) (heta : |eta| < t^2+u^2) :
    ∃ (n : Nat → Int) (dX dY : Nat → Nat)
      (errX errY errPlus errMinus : Nat → Real),
      let scale := fun j : Nat => (n j : Real)
      Tendsto n atTop atTop ∧ IsLittleO atTop errX scale ∧ IsLittleO atTop errY scale ∧
      IsLittleO atTop errPlus scale ∧ IsLittleO atTop errMinus scale ∧
      (∀ j : Nat, 0 < dX j ∧ 0 < dY j ∧
        Real.log (dX j : Real) = scale j * t + errX j ∧
        Real.log (dY j : Real) = scale j * u + errY j) ∧
      ∀ (K : Type v) [Field K] (j : Nat),
        let X := Fin (dX j)
        let Y := Fin (dY j)
        ∃ (Tplus Tminus : X → X → Y → Y → K),
          (∀ (xp xm : X) (yp ym : Y),
            (if xp = xm then (1 : K) else 0) * (if yp = ym then 1 else 0) =
              Tplus xp xm yp ym + Tminus xp xm yp ym) ∧
          (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
            Tplus row.1 col.1 row.2 col.2)) : Real) ≤
              Real.exp (scale j * Real.sqrt (t^2+u^2+eta) + errPlus j) ∧
          (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
            Tminus row.1 col.1 col.2 row.2)) : Real) ≤
              Real.exp (scale j * Real.sqrt (t^2+u^2-eta) + errMinus j) := by
  classical
  let c : Real := 2*Real.sqrt CrossingCount.B
  have hc : 0<c := mul_pos two_pos (Real.sqrt_pos.2 (div_pos CrossingCount.A_pos two_pos))
  let r := t^2/c^2
  let q := u^2/c^2
  let a := eta/(2*c^2)
  have hr : 0<r := div_pos (sq_pos_of_pos ht) (sq_pos_of_pos hc)
  have hq : 0<q := div_pos (sq_pos_of_pos hu) (sq_pos_of_pos hc)
  have hplus : 0<r+q+2*a := by
    have he := (abs_lt.mp heta).1
    change 0 < t^2/c^2 + u^2/c^2 + 2*(eta/(2*c^2))
    field_simp [ne_of_gt hc]
    nlinarith
  have hminus : 0<r+q+2*(-a) := by
    have he := (abs_lt.mp heta).2
    change 0 < t^2/c^2 + u^2/c^2 + 2*(-(eta/(2*c^2)))
    field_simp [ne_of_gt hc]
    nlinarith
  let N : Nat → Real := fun j => (j:Real)+1
  let H := fun j => Nat.floor ((N j)^2*r)
  let E := fun j => Nat.floor ((N j)^2*q)
  let s := fun j => Int.floor ((N j)^2*a)
  let Bp := fun j => ((E j:Int)+H j+2*s j).toNat
  let Bm := fun j => ((E j:Int)+H j-2*s j).toNat
  have hN : Tendsto N atTop atTop := by
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hNpos : ∀ j, 0 < N j := by intro j; dsimp [N]; positivity
  have hH := CrossingAssembly.natFloor_rate N hN hNpos r hr.le
  have hE := CrossingAssembly.natFloor_rate N hN hNpos q hq.le
  have hs := CrossingAssembly.intFloor_rate N hN hNpos a
  have hp : (∀ᶠ j in atTop, 0≤(E j:Int)+H j+2*s j) ∧
      Tendsto (fun j => (Bp j:Real)/(N j)^2) atTop (𝓝 (r+q+2*a)) := by
    simpa [H,E,s,Bp,add_comm,add_left_comm,add_assoc] using
      CrossingAssembly.cutoff_rate_signed N hN hNpos r q a hr.le hq.le s hs hplus
  have hm : (∀ᶠ j in atTop, 0≤(E j:Int)+H j-2*s j) ∧
      Tendsto (fun j => (Bm j:Real)/(N j)^2) atTop (𝓝 (r+q+2*(-a))) := by
    have hsneg : Tendsto (fun j => ((-s j:Int):Real)/(N j)^2) atTop (𝓝 (-a)) := by
      simpa [s,neg_div] using hs.neg
    simpa [H,E,s,Bm,sub_eq_add_neg,add_comm,add_left_comm,add_assoc,mul_neg] using
      CrossingAssembly.cutoff_rate_signed N hN hNpos r q (-a) hr.le hq.le (fun j => -s j) hsneg hminus
  have Htop := CrossingAssembly.diverges_of_positive_rate N hN hNpos H r hr hH
  have Etop := CrossingAssembly.diverges_of_positive_rate N hN hNpos E q hq hE
  have Bptop := CrossingAssembly.diverges_of_positive_rate N hN hNpos Bp (r+q+2*a) hplus hp.2
  have Bmtop := CrossingAssembly.diverges_of_positive_rate N hN hNpos Bm (r+q+2*(-a)) hminus hm.2
  obtain ⟨m,hmprop,hmlimit⟩ := CrossingCount.exists_layer_asymptotic
  have hgood := Htop.eventually hmprop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hgood.and (hp.1.and hm.1))
  let ix : Nat → Nat := fun j => j+M
  have hixtop : Tendsto ix atTop atTop := tendsto_add_atTop_nat M
  let n : Nat → Int := fun j => (ix j:Int)+1
  have hnc : ∀ j, (n j:Real)=N (ix j) := by intro j; simp [n,N]
  have hntop : Tendsto n atTop atTop := by
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hixtop)
  let dx := fun j => Fintype.card (X (H (ix j)) (m (H (ix j))))
  let dy := fun j => Fintype.card (Y (E (ix j)))
  let bp := fun j => (H (ix j)+1)^3*(States (Bp (ix j))).card
  let bm := fun j => (H (ix j)+1)^3*(States (Bm (ix j))).card
  have cx : ∀ j, dx j = (CrossingCount.Layer (H (ix j)) (m (H (ix j)))).card := by
    intro j; exact Fintype.card_coe _
  have cy : ∀ j, dy j = (CrossingCount.States (E (ix j))).card := by
    intro j; exact Fintype.card_coe _
  have hcountpos : ∀ w, 0 < (States w).card := by
    intro w
    apply Finset.card_pos.mpr
    exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [CrossingCut.W]⟩⟩
  have hnbase : ∀ j : Nat, (((j:Int)+1 : Int):Real) ≠ 0 := by
    intro j; push_cast; positivity
  have hdx : Tendsto (fun j => Real.log (dx j:Real)/(n j:Real)) atTop (𝓝 t) := by
    have hh := CrossingAssembly.count_rate (fun j => (j:Int)+1) H
       (fun k => (CrossingCount.Layer k (m k)).card) c (Real.sqrt r)
       hnbase Htop hmlimit (by simpa [N] using CrossingAssembly.sqrt_rate N hNpos H r hH)
    have hsimp : c*Real.sqrt r=t := by
      change c * Real.sqrt (t^2/c^2)=t
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht.le, Real.sqrt_sq hc.le]
      field_simp
    rw [hsimp] at hh
    apply (hh.comp hixtop).congr
    intro j
    simp [cx,hnc,N]
  have hdy : Tendsto (fun j => Real.log (dy j:Real)/(n j:Real)) atTop (𝓝 u) := by
    have hh := CrossingAssembly.count_rate (fun j => (j:Int)+1) E
       (fun k => (CrossingCount.States k).card) c (Real.sqrt q)
       hnbase Etop CrossingCount.count_limit (by simpa [N] using CrossingAssembly.sqrt_rate N hNpos E q hE)
    have hsimp : c*Real.sqrt q=u := by
      change c * Real.sqrt (u^2/c^2)=u
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hu.le, Real.sqrt_sq hc.le]
      field_simp
    rw [hsimp] at hh
    apply (hh.comp hixtop).congr
    intro j; simp [cy,hnc,N]
  have hlog := CrossingAssembly.floor_log_overhead N hN hNpos r hr.le
  have hbp : Tendsto (fun j => Real.log (bp j:Real)/(n j:Real)) atTop (𝓝 (Real.sqrt (t^2+u^2+eta))) := by
    have hh := CrossingAssembly.count_rate (fun j => (j:Int)+1) Bp
      (fun k => (CrossingCount.States k).card) c (Real.sqrt (r+q+2*a))
      hnbase Bptop CrossingCount.count_limit
      (by simpa [N] using CrossingAssembly.sqrt_rate N hNpos Bp _ hp.2)
    have hsimp : c*Real.sqrt (r+q+2*a)=Real.sqrt (t^2+u^2+eta) := by
      have he : r+q+2*a=(t^2+u^2+eta)/c^2 := by dsimp [r,q,a]; field_simp <;> ring
      rw [he, Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]
      field_simp
    rw [hsimp] at hh
    have h' := CrossingAssembly.rate_overhead (fun j => (j:Int)+1) H
       (fun j => (States (Bp j)).card) _ hnbase (fun j => hcountpos _)
       (by simpa [N,H] using hlog) hh
    apply (h'.comp hixtop).congr
    intro j; simp [bp,hnc,N]
  have hbm : Tendsto (fun j => Real.log (bm j:Real)/(n j:Real)) atTop (𝓝 (Real.sqrt (t^2+u^2-eta))) := by
    have hh := CrossingAssembly.count_rate (fun j => (j:Int)+1) Bm
      (fun k => (CrossingCount.States k).card) c (Real.sqrt (r+q+2*(-a)))
      hnbase Bmtop CrossingCount.count_limit
      (by simpa [N] using CrossingAssembly.sqrt_rate N hNpos Bm _ hm.2)
    have hsimp : c*Real.sqrt (r+q+2*(-a))=Real.sqrt (t^2+u^2-eta) := by
      have he : r+q+2*(-a)=(t^2+u^2-eta)/c^2 := by dsimp [r,q,a]; field_simp <;> ring
      rw [he, Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]
      field_simp
    rw [hsimp] at hh
    have h' := CrossingAssembly.rate_overhead (fun j => (j:Int)+1) H
       (fun j => (States (Bm j)).card) _ hnbase (fun j => hcountpos _)
       (by simpa [N,H] using hlog) hh
    apply (h'.comp hixtop).congr
    intro j; simp [bm,hnc,N]
  refine CrossingAssembly.endpoint_of_normalized t u eta n dx dy bp bm hntop
    (fun j => by rw [hnc]; exact ne_of_gt (hNpos _)) ?_ hdx hdy hbp hbm ?_
  · intro j
    have hj := hM (ix j) (by dsimp [ix]; omega)
    refine ⟨?_,?_,?_,?_⟩
    · rw [cx]; exact hj.1.2.2.1
    · rw [cy]; exact hcountpos _
    · dsimp [bp]; exact Nat.mul_pos (by positivity) (hcountpos _)
    · dsimp [bm]; exact Nat.mul_pos (by positivity) (hcountpos _)
  · intro K _ j
    have hj := hM (ix j) (by dsimp [ix]; omega)
    exact CrossingAdapter.actual_cut_adapter (H (ix j)) (E (ix j)) (m (H (ix j))) (s (ix j))
      (Bp (ix j)) (Bm (ix j)) (CrossingAdapter.cast_residue _ _ _ _ _ _
      (residue _ _ _ hj.1.1 _ hj.2.1 hj.2.2))

end CrossingFinal


namespace ShiftedWick
theorem run_append (a b : List Op) (I : State) :
    run (a ++ b) I = ((run a (run b I).2).1 * (run b I).1,
      (run a (run b I).2).2) := by
  induction a with
  | nil => simp [run]
  | cons o a ih =>
    simp only [List.cons_append, run, ih, mul_assoc]

theorem run_creates (ls : List Op) (I : State)
    (hc : ∀ o ∈ ls, isCreate o = true) (hn : (run ls I).1 ≠ 0) :
    I ⊆ (run ls I).2 ∧ ∀ o ∈ ls, mode o ∈ (run ls I).2 := by
  induction ls with
  | nil => simp [run]
  | cons o ls ih =>
    have ht : (run ls I).1 ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hs : (step o (run ls I).2).1 ≠ 0 := (mul_ne_zero_iff.mp hn).1
    obtain ⟨hsub,hm⟩ := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj)) ht
    have ho := hc o (by simp)
    cases o with
    | delete j => simp [isCreate] at ho
    | create j =>
      by_cases hj : j ∈ (run ls I).2
      · simp [step,hj] at hs
      · simp only [run,step,hj,if_false]
        constructor
        · exact hsub.trans (Finset.subset_insert _ _)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · simp [mode]
          · exact Finset.mem_insert_of_mem (hm x h)

theorem run_deletes (ls : List Op) (I : State)
    (hc : ∀ o ∈ ls, isCreate o = false) (hn : (run ls I).1 ≠ 0) :
    (run ls I).2 ⊆ I ∧ ∀ o ∈ ls, mode o ∈ I := by
  induction ls with
  | nil => simp [run]
  | cons o ls ih =>
    have ht : (run ls I).1 ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hs : (step o (run ls I).2).1 ≠ 0 := (mul_ne_zero_iff.mp hn).1
    obtain ⟨hsub,hm⟩ := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj)) ht
    have ho := hc o (by simp)
    cases o with
    | create j => simp [isCreate] at ho
    | delete j =>
      by_cases hj : j ∈ (run ls I).2
      · simp only [run,step,hj,if_true]
        constructor
        · exact (Finset.erase_subset _ _).trans hsub
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact hsub hj
          · exact hm x h
      · simp [step,hj] at hs

def allowed (α β : State) (o : Op) : Prop :=
  match o with
  | .create j => j ∈ α
  | .delete j => j ∈ β

theorem term_allowed (α β : State) (ts : List (Nat × Op))
    (h : termCoeff α β ts ≠ 0) :
    ∀ t ∈ ts, allowed α β t.2 := by
  unfold termCoeff at h
  dsimp only at h
  split at h
  next he =>
    let ops := ts.map Prod.snd
    let cr := ops.filter isCreate
    let dl := ops.filter (fun o => !isCreate o)
    have hr : (run (normal ops) β).1 ≠ 0 := (mul_ne_zero_iff.mp h).2
    have hp : (run (normal ops) β).2 = α := he.symm
    change (run (cr ++ dl) β).1 ≠ 0 at hr
    change (run (cr ++ dl) β).2 = α at hp
    rw [run_append] at hr hp
    have hc := run_creates cr (run dl β).2 (fun o ho => (List.mem_filter.mp ho).2) (mul_ne_zero_iff.mp hr).1
    have hd := run_deletes dl β (fun o ho => by simpa using (List.mem_filter.mp ho).2) (mul_ne_zero_iff.mp hr).2
    intro t ht
    have hm : t.2 ∈ ops := List.mem_map.mpr ⟨t, ht,rfl⟩
    rcases t with ⟨i,o⟩
    cases o with
    | create j =>
      have hh : Op.create j ∈ cr := List.mem_filter.mpr ⟨hm,rfl⟩
      change j ∈ α
      rw [← hp]
      exact hc.2 _ hh
    | delete j =>
      have hh : Op.delete j ∈ dl := List.mem_filter.mpr ⟨hm,rfl⟩
      exact hd.2 _ hh
  next => contradiction
end ShiftedWick

namespace ShiftedWick
def allowedB (α β : State) (t : Nat × Op) : Bool :=
  match t.2 with
  | .create j => decide (j ∈ α)
  | .delete j => decide (j ∈ β)

theorem allowedB_iff (α β : State) (t : Nat × Op) :
    allowedB α β t = true ↔ allowed α β t.2 := by
  rcases t with ⟨i,o⟩
  cases o <;> simp [allowedB,allowed]

theorem field_filter_perm (α β U : State) (i : Nat)
    (ha : α ⊆ U) (hb : β ⊆ U) :
    ((fieldChoices U U i).filter (allowedB α β)).Perm (fieldChoices α β i) := by
  unfold fieldChoices
  rw [List.filter_append,List.filter_map,List.filter_map]
  apply List.Perm.append
  · apply List.Perm.map
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (Finset.sort_nodup _ _)) (Finset.sort_nodup _ _)).2
    intro j
    simp [allowedB]; exact fun hj => ha hj
  · apply List.Perm.map
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (Finset.sort_nodup _ _)) (Finset.sort_nodup _ _)).2
    intro j
    simp [allowedB]; exact fun hj => hb hj

theorem flatMap_filter_if {A B : Type} (l : List A) (p : A → Bool) (f : A → List B) :
    l.flatMap (fun x => if p x then f x else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => simp
  | cons a l ih => cases ha : p a <;> simp [ha,ih]

theorem choices_filter_perm (α β U : State) (is : List Nat)
    (ha : α ⊆ U) (hb : β ⊆ U) :
    ((choices U U is).filter (fun ts => ts.all (allowedB α β))).Perm (choices α β is) := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    simp only [choices,List.filter_flatMap,List.filter_map]
    have h : ∀ o : Nat × Op,
        ((choices U U is).filter ((fun ts => ts.all (allowedB α β)) ∘ (o::·))) =
          if allowedB α β o then (choices U U is).filter (fun ts => ts.all (allowedB α β)) else [] := by
      intro o
      cases hh : allowedB α β o <;> simp [Function.comp_def,List.all_cons,hh]
    simp only [h]
    simp only [apply_ite, List.map_nil]
    -- distribute filter on outer choices
    rw [flatMap_filter_if]
    apply (field_filter_perm α β U i ha hb).flatMap
    intro o ho
    exact ih.map _

theorem sum_filter_zero {A : Type} (l : List A) (p : A → Bool) (f : A → Int)
    (hz : ∀ x ∈ l, p x = false → f x = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    cases ha : p a
    · simp [List.filter_cons,ha,ht,hz a (by simp) ha]
    · simp [List.filter_cons,ha,ht]

def boundedV (U I α β : State) : Int :=
  ((choices U U (I.sort (· ≤ ·))).map (termCoeff α β)).sum

theorem boundedV_eq (U I α β : State) (ha : α ⊆ U) (hb : β ⊆ U) :
    boundedV U I α β = V I α β := by
  unfold boundedV V
  rw [← ((choices_filter_perm α β U _ ha hb).map (termCoeff α β)).sum_eq]
  symm
  apply sum_filter_zero
  intro ts ht hp
  by_contra hn
  have hh : ts.all (allowedB α β) = true := List.all_eq_true.mpr
    (fun t hm => (allowedB_iff _ _ _).mpr (term_allowed α β ts hn t hm))
  rw [hh] at hp
  contradiction

end ShiftedWick

namespace ShiftedWick
theorem states_mode_le {I : State} {w x : Nat} (hI : I ∈ States w)
    (hx : x ∈ I) : x < w+1 := by
  have hx' : 2*x+1 ≤ W I := Finset.single_le_sum (f := fun x : Nat => 2*x+1) (fun _ _ => by omega) hx
  have hw := (mem_States I w).mp hI
  omega

theorem states_subset_range {I : State} {w M : Nat} (hI : I ∈ States w) (h : w ≤ M) :
    I ⊆ Finset.range (M+1) := by
  intro x hx
  exact Finset.mem_range.mpr (by have := states_mode_le hI hx; omega)

def coefficientPlus (I J α β : State) (a : Nat) (s : Int) (B : Nat) : Int :=
  ∑ σ ∈ States B, if (W σ : Int) = W α - (W I : Int) + 2*((a : Int)+s+1)
    then V I α σ * V J σ β else 0

def coefficientMinus (I J α β : State) (a : Nat) (s : Int) (B : Nat) : Int :=
  ∑ σ ∈ States B, if (W σ : Int) = W β + (W I : Int) - 2*((a : Int)+s+1)
    then V J α σ * V I σ β else 0

theorem states_mono {B C : Nat} (h : B ≤ C) : States B ⊆ States C := by
  intro σ hs
  exact (mem_States σ C).mpr ((mem_States σ B).mp hs |>.trans h)

theorem coeffPlus_stable {I J α β : State} {a E H l : Nat} {s : Int}
    (hα : W α ≤ E) (hJ : W J ≤ H) (ha : a ≤ l) (hl : 2*l+2 = W I + W J)
    {C : Nat} (hC : Int.toNat ((E:Int)+H+2*s) ≤ C) :
    coefficientPlus I J α β a s C =
      coefficientPlus I J α β a s (Int.toNat ((E:Int)+H+2*s)) := by
  unfold coefficientPlus
  symm
  apply Finset.sum_subset (states_mono hC)
  intro σ _ hn
  split
  next he => exact (hn (cutoff_plus hα hJ ha hl he)).elim
  next => rfl

theorem coeffMinus_stable {I J α β : State} {a E H : Nat} {s : Int}
    (hβ : W β ≤ E) (hI : W I ≤ H)
    {C : Nat} (hC : Int.toNat ((E:Int)+H-2*s) ≤ C) :
    coefficientMinus I J α β a s C =
      coefficientMinus I J α β a s (Int.toNat ((E:Int)+H-2*s)) := by
  unfold coefficientMinus
  symm
  apply Finset.sum_subset (states_mono hC)
  intro σ _ hn
  split
  next he => exact (hn (cutoff_minus (J:=J) hβ hI he)).elim
  next => rfl

theorem coeffPlus_bounded {I J α β U : State} {a B : Nat} {s : Int}
    (ha : α ⊆ U) (hb : β ⊆ U) (hU : ∀ σ ∈ States B, σ ⊆ U) :
    coefficientPlus I J α β a s B =
      ∑ σ ∈ States B, if (W σ : Int) = W α - (W I : Int) + 2*((a : Int)+s+1)
      then boundedV U I α σ * boundedV U J σ β else 0 := by
  unfold coefficientPlus
  apply Finset.sum_congr rfl
  intro σ hs
  rw [boundedV_eq U I α σ ha (hU σ hs), boundedV_eq U J σ β (hU σ hs) hb]

theorem coeffMinus_bounded {I J α β U : State} {a B : Nat} {s : Int}
    (ha : α ⊆ U) (hb : β ⊆ U) (hU : ∀ σ ∈ States B, σ ⊆ U) :
    coefficientMinus I J α β a s B =
      ∑ σ ∈ States B, if (W σ : Int) = W β + (W I : Int) - 2*((a : Int)+s+1)
      then boundedV U J α σ * boundedV U I σ β else 0 := by
  unfold coefficientMinus
  apply Finset.sum_congr rfl
  intro σ hs
  rw [boundedV_eq U J α σ ha (hU σ hs), boundedV_eq U I σ β (hU σ hs) hb]




end ShiftedWick

namespace ShiftedWick
theorem bounded_term_exponent (U I α β : State) (ts : List (Nat × Op))
    (ht : ts ∈ choices U U (I.sort (· ≤ ·)))
    (h : termCoeff α β ts ≠ 0) :
    ((ts.map (fun t => delta t.2 - (2*(t.1 : Int)+1))).sum =
      exponentTwice I α β) ∧ ∃ e : Int, exponentTwice I α β = 2*e := by
  have hfields := choices_fields U U _ ts ht
  have hI : (ts.map (fun t => (2*(t.1 : Int)+1))).sum = W I := by
    rw [show ts.map (fun t => 2*(t.1 : Int)+1) =
      (ts.map Prod.fst).map (fun i : Nat => 2*(i : Int)+1) by simp]
    rw [hfields]
    change ((I.sort (· ≤ ·)).map (fun i : Nat => 2*(i : Int)+1)).sum = _
    have hs : (((I.sort (· ≤ ·)).map (fun i : Nat => 2*(i : Int)+1)).sum : Int) =
        ∑ i ∈ I, (2*(i : Int)+1) := by
      change ((↑(I.sort (· ≤ ·)) : Multiset Nat).map (fun i : Nat => 2*(i : Int)+1)).sum = _
      rw [Finset.sort_eq]; rfl
    rw [hs]
    unfold W
    push_cast; rfl
  have hh := term_exponent I α β ts h hI
  refine ⟨hh,?_⟩
  rw [← hh]
  clear hh hI hfields h ht
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨e,he⟩ := ih
    rcases t with ⟨i,op⟩
    cases op with
    | create j =>
      refine ⟨e+(j:Int)-i,?_⟩
      simp only [List.map_cons,List.sum_cons]; rw [he]; simp only [delta]; ring
    | delete j =>
      refine ⟨e-(j:Int)-i-1,?_⟩
      simp only [List.map_cons,List.sum_cons]; rw [he]; simp only [delta]; ring


theorem boundedV_mul_expand (U I J α β σ : State) :
    boundedV U I α σ * boundedV U J σ β =
      ((choices U U (I.sort (· ≤ ·))).map (fun t =>
        ((choices U U (J.sort (· ≤ ·))).map (fun r =>
          termCoeff α σ t * termCoeff σ β r)).sum)).sum := by
  unfold boundedV
  rw [← List.sum_map_mul_right]
  simp_rw [List.sum_map_mul_left]



end ShiftedWick

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators
abbrev Choice (U : State) := Bool × {j : Nat // j ∈ U}
abbrev Position (A P : Type*) := A ⊕ (P × Bool)
def op {U : State} (c : Choice U) : Op := if c.1 then .create c.2.val else .delete c.2.val

def expand {U : State} {A P : Type*} (pol : Bool)
    (f : A → Choice U) (g : P → {j : Nat // j ∈ U}) :
    Position A P → Choice U
  | .inl a => f a
  | .inr (p,b) => (if b then !pol else pol,g p)

def Compatible {U : State} {A P : Type*} (pol : Bool) (f : Position A P → Choice U) : Prop :=
  ∀ p, (f (.inr (p,false))).1=pol ∧ (f (.inr (p,true))).1= !pol ∧
    (f (.inr (p,false))).2=(f (.inr (p,true))).2

def matchingEquiv (U : State) (A P : Type*) (pol : Bool) :
    ((A → Choice U) × (P → {j : Nat // j ∈ U})) ≃
      {f : Position A P → Choice U // Compatible pol f} where
  toFun := fun fg => ⟨expand pol fg.1 fg.2, by intro p; simp [expand]⟩
  invFun := fun f => (fun a => f.1 (.inl a),fun p => (f.1 (.inr (p,false))).2)
  left_inv := by intro fg; rfl
  right_inv := by
    intro f
    apply Subtype.ext
    funext x
    cases x with
    | inl a => rfl
    | inr v =>
      obtain ⟨p,b⟩ := v
      have h := f.2 p
      cases b
      · exact Prod.ext (by simpa [expand] using h.1.symm) rfl
      · exact Prod.ext (by simpa [expand] using h.2.1.symm) (by simpa [expand] using h.2.2)

def pairedChoice {U : State} (pol : Bool) (j : {j : Nat // j∈U}) (b : Bool) : Choice U :=
  (if b then !pol else pol,j)

theorem matching_product {U : State} {A P : Type*} [Fintype A] [Fintype P]
    (pol : Bool) (i : Position A P → Nat)
    (f : A → Choice U) (g : P → {j : Nat // j∈U}) :
    (∏ x : Position A P, gbinom (op (expand pol f g x)) (i x)) =
      (∏ a : A, gbinom (op (f a)) (i (.inl a))) *
      ∏ p : P, (gbinom (op (pairedChoice pol (g p) false)) (i (.inr (p,false))) *
        gbinom (op (pairedChoice pol (g p) true)) (i (.inr (p,true)))) := by
  classical
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [expand,pairedChoice,Fintype.prod_bool, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  ring

def leftExp (i : Nat) (o : Op) : Int :=
  match o with
  | .create j => (j:Int)-i
  | .delete j => -(j:Int)-i-1

theorem matching_exponent {U : State} {A P : Type*} [Fintype A] [Fintype P]
    (pol : Bool) (i : Position A P → Nat) (left : A → Bool)
    (f : A → Choice U) (g : P → {j : Nat // j∈U}) :
    (∑ x : Position A P, match x with
      | .inl a => if left a then leftExp (i x) (op (expand pol f g x)) else 0
      | .inr (_,b) => if b then 0 else leftExp (i x) (op (expand pol f g x))) =
    (∑ a : A, if left a then leftExp (i (.inl a)) (op (f a)) else 0) +
      ∑ p : P, leftExp (i (.inr (p,false))) (op (pairedChoice pol (g p) false)) := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [expand,pairedChoice,Fintype.sum_bool]

end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

def CompatibleOn {U : State} {A P X : Type*} (e : Position A P ≃ X) (pol : Bool)
    (f : X → Choice U) : Prop := Compatible (A:=A) (P:=P) pol (f ∘ e)

def matchingEquivOn (U : State) (A P X : Type*) (e : Position A P ≃ X) (pol : Bool) :
    ((A → Choice U) × (P → {j : Nat // j∈U})) ≃
    {f : X → Choice U // CompatibleOn e pol f} where
  toFun fg := ⟨expand pol fg.1 fg.2 ∘ e.symm, by
    show Compatible pol ((expand pol fg.1 fg.2 ∘ e.symm) ∘ e)
    intro p
    simp [expand,Function.comp_def]⟩
  invFun f := ((fun a => f.1 (e (.inl a))),fun p => (f.1 (e (.inr (p,false)))).2)
  left_inv := by intro fg; simp [expand,Function.comp_def]
  right_inv := by
    intro f
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    have h := (matchingEquiv U A P pol).right_inv ⟨f.1 ∘ e,f.2⟩
    have h' := congrArg (fun g : {g : Position A P → Choice U // Compatible pol g} => g.1 y) h
    change expand pol (fun a => f.1 (e (.inl a))) (fun p => (f.1 (e (.inr (p,false)))).2) y = f.1 (e y) at h'
    change expand pol (fun a => f.1 (e (.inl a))) (fun p => (f.1 (e (.inr (p,false)))).2) (e.symm (e y)) = f.1 (e y)
    rw [e.symm_apply_apply]
    exact h'

/-- Exact finite reindex of every constrained positional assignment; no quotient by
state values or permutation of identical fields, so occurrence multiplicity retained. -/
theorem sum_matching_on {U : State} {A P X : Type*} [Fintype A] [Fintype P] [Fintype X] [DecidableEq A] [DecidableEq P] [DecidableEq X]
    (e : Position A P ≃ X) (pol : Bool) (F : (X → Choice U) → Int) :
    letI : Fintype {f : X → Choice U // CompatibleOn e pol f} := Fintype.ofFinite _
    (∑ f : {f : X → Choice U // CompatibleOn e pol f}, F f.1) =
      ∑ a : A → Choice U, ∑ p : P → {j : Nat // j∈U}, F (expand pol a p ∘ e.symm) := by
  classical
  letI : Fintype {f : X → Choice U // CompatibleOn e pol f} := Fintype.ofFinite _
  let G : ((A → Choice U) × (P → {j : Nat // j∈U})) → Int := fun z => F (expand pol z.1 z.2 ∘ e.symm)
  change _ = ∑ a, ∑ p, G (a,p)
  rw [← Fintype.sum_prod_type G]
  refine Fintype.sum_equiv (matchingEquivOn U A P X e pol).symm (fun f => F f.1) G ?_
  intro f
  have h := (matchingEquivOn U A P X e pol).right_inv f
  exact congrArg (fun g : {f : X → Choice U // CompatibleOn e pol f} => F g.1) h.symm

/-- Exact actual coefficient of an individual truncated matched pair. -/
def pairKernel (U : State) (pol : Bool) (i j : Nat) (k : Int) : Int :=
  ∑ r ∈ U, if leftExp i (if pol then Op.create r else Op.delete r) = k then
      gbinom (if pol then Op.create r else Op.delete r) i *
      gbinom (if pol then Op.delete r else Op.create r) j else 0

theorem pairKernelInf (U : State) (i j : Nat) (k : Int)
    (H : k ≤ -(i:Int)-1 → Int.toNat (-k-1-i) ∈ U) :
    pairKernel U false i j k = contractionInf i j k := by
  unfold contractionInf pairKernel
  simp only [Bool.false_eq_true,↓reduceIte,leftExp]
  by_cases hk : k ≤ -(i:Int)-1
  · rw [if_pos hk]
    let r := Int.toNat (-k-1-i)
    have hr : (r:Int) = -k-1-i := by dsimp [r]; omega
    rw [Finset.sum_eq_single r]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [if_neg (by omega)]
    · exact fun h => False.elim (h (H hk))
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun b hb => if_neg (by omega)

theorem pairKernelZero (U : State) (i j : Nat) (k : Int)
    (H : -(i:Int) ≤ k → Int.toNat (k+i) ∈ U) :
    -pairKernel U true i j k = contractionZero i j k := by
  unfold contractionZero pairKernel
  simp only [↓reduceIte,leftExp,one_mul]
  by_cases hk : -(i:Int) ≤ k
  · rw [if_pos hk]
    let r := Int.toNat (k+i)
    have hr : (r:Int)=k+i := by dsimp [r]; omega
    rw [Finset.sum_eq_single r]
    · rw [if_pos (by omega)]
      ring
    · intro b hb hne
      rw [if_neg (by omega)]
    · exact fun h => False.elim (h (H hk))
  · rw [if_neg hk]
    have hsum : (∑ r ∈ U, if (r:Int)-i=k then
      gbinom (.create r) i*gbinom (.delete r) j else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => if_neg (by omega)
    rw [hsum,neg_zero]







end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem op_injective (U : State) : Function.Injective (@op U) := by
  intro a b h
  rcases a with ⟨aa,aj⟩
  rcases b with ⟨ba,bj⟩
  cases aa <;> cases ba <;> simp [op] at h ⊢ <;> exact h

theorem fieldChoices_mem_iff (U : State) (i : Nat) (t : Nat × Op) :
    t ∈ fieldChoices U U i ↔ ∃ c : Choice U, t=(i,op c) := by
  constructor
  · intro h
    simp only [fieldChoices,List.mem_append,List.mem_map] at h
    rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact ⟨(true,⟨j,(by simpa using hj)⟩),rfl⟩
    · exact ⟨(false,⟨j,(by simpa using hj)⟩),rfl⟩
  · rintro ⟨⟨b,j⟩,rfl⟩
    cases b
    · simp [fieldChoices,op,Finset.mem_sort,j.property]
    · simp [fieldChoices,op,Finset.mem_sort,j.property]

theorem fieldChoices_nodup (U : State) (i : Nat) : (fieldChoices U U i).Nodup := by
  unfold fieldChoices
  apply List.nodup_append'.2
  refine ⟨(Finset.sort_nodup _ _).map (by intro a b h; simpa using h),
    (Finset.sort_nodup _ _).map (by intro a b h; simpa using h),?_⟩
  intro t ht hs
  obtain ⟨a,_,ha⟩ := List.mem_map.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hs
  rw [← ha] at hb
  simp at hb

theorem choices_nodup (U : State) (is : List Nat) : (choices U U is).Nodup := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    unfold choices
    apply List.nodup_flatMap.2
    refine ⟨fun a _ => ih.map (by intro x y h; simpa using h),?_⟩
    apply (fieldChoices_nodup U i).imp
    intro a b hab
    intro t ha hb
    obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hb
    rw [← hx] at hy
    exact hab (List.cons.inj hy).1.symm

def listAssignment (U : State) (is : List Nat) (c : Fin is.length → Choice U) : List (Nat × Op) :=
  List.ofFn fun k => (is.get k, op (c k))

theorem listAssignment_injective (U : State) (is : List Nat) : Function.Injective (listAssignment U is) := by
  intro a b h
  have hh := List.ofFn_injective h
  funext k
  exact op_injective U (congrArg Prod.snd (congrFun hh k))

theorem listAssignment_mem (U : State) (is : List Nat) (ts : List (Nat × Op)) :
    ts ∈ choices U U is ↔ ∃ c, ts=listAssignment U is c := by
  induction is generalizing ts with
  | nil =>
    simp [choices,listAssignment]
  | cons i is ih =>
    constructor
    · intro h
      simp only [choices,List.mem_flatMap,List.mem_map] at h
      obtain ⟨a,ha,ls,hls,rfl⟩ := h
      obtain ⟨c,rfl⟩ := (fieldChoices_mem_iff U i a).1 ha
      obtain ⟨cs,rfl⟩ := (ih ls).1 hls
      refine ⟨Fin.cons c cs,?_⟩
      simp [listAssignment,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    · rintro ⟨c,rfl⟩
      unfold listAssignment
      rw [List.ofFn_succ]
      apply List.mem_flatMap.mpr
      refine ⟨(i, op (c 0)), (fieldChoices_mem_iff U i _).2 ⟨c 0,rfl⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨listAssignment U is (fun k => c k.succ), (ih _).2 ⟨_,rfl⟩,?_⟩
      rfl

/-- Bounded choice sum with multiplicities exactly once, using full positional finite type. -/
theorem choices_sum_reindex (U : State) (is : List Nat) (F : List (Nat × Op) → Int) :
    ((choices U U is).map F).sum =
      ∑ c : Fin is.length → Choice U, F (listAssignment U is c) := by
  classical
  have hperm : (choices U U is).Perm (Finset.univ.toList.map (listAssignment U is)) := by
    apply (List.perm_ext_iff_of_nodup (choices_nodup U is)
      (Finset.nodup_toList _ |>.map (listAssignment_injective U is))).2
    intro ts
    rw [listAssignment_mem]
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    exact ⟨fun ⟨f,h⟩ => ⟨f,h.symm⟩,fun ⟨f,h⟩ => ⟨f,h.symm⟩⟩
  rw [(hperm.map F).sum_eq]
  simp [List.map_map, ← Finset.sum_toList]


end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

def tupleCoeff {n : Nat} (U : State)
    (E V : Fin n → {r : Nat // r∈U} → Int) (k : Int) : Int :=
  ∑ f : Fin n → {r : Nat // r∈U},
    if (∑ p, E p (f p)) = k then ∏ p, V p (f p) else 0

theorem tupleCoeff_nil (U : State) (E V : Fin 0 → {r : Nat // r∈U} → Int) (k : Int) :
    tupleCoeff U E V k = if k=0 then 1 else 0 := by
  unfold tupleCoeff
  simp [eq_comm]

theorem tupleCoeff_succ {n : Nat} (U : State)
    (E V : Fin (n+1) → {r : Nat // r∈U} → Int) (k : Int) :
    tupleCoeff U E V k = ∑ r : {r : Nat // r∈U},
      V 0 r * tupleCoeff U (fun p : Fin n => E p.succ) (fun p : Fin n => V p.succ) (k-E 0 r) := by
  classical
  unfold tupleCoeff
  simp_rw [Finset.mul_sum]
  let F : ({r : Nat // r∈U} × (Fin n → {r : Nat // r∈U})) → Int := fun z =>
    V 0 z.1 * (if (∑ p, E p.succ (z.2 p)) = k-E 0 z.1 then ∏ p, V p.succ (z.2 p) else 0)
  change _ = ∑ r, ∑ f, F (r,f)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => {r : Nat // r∈U})).symm
  intro f
  rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
  change (if E 0 (f 0) + (∑ i : Fin n, E i.succ (f i.succ)) = k then V 0 (f 0) * ∏ i : Fin n, V i.succ (f i.succ) else 0) = V 0 (f 0) * (if (∑ i : Fin n, E i.succ (f i.succ)) = k-E 0 (f 0) then ∏ i : Fin n, V i.succ (f i.succ) else 0)
  split <;> rename_i h
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),mul_zero]

/-- Correction to tuple recurrence: sum over all tail choices by distributivity. -/
theorem tupleCoeff_rec {n : Nat} (U : State)
    (E V : Fin (n+1) → {r : Nat // r∈U} → Int) (k : Int) :
    tupleCoeff U E V k = ∑ r : {r : Nat // r∈U},
      V 0 r * tupleCoeff U (fun p : Fin n => E p.succ) (fun p : Fin n => V p.succ) (k-E 0 r) :=
  tupleCoeff_succ U E V k

end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem forward_modes_bounded {P : Type*} [Fintype P] (r i : P → Nat) (k : Int)
    (h : (∑ p, (-(r p:Int)-(i p:Int)-1))=k) (p : P) :
    (r p:Int) ≤ -k := by
  have hh : (r p:Int) ≤ ∑ t : P, ((r t:Int)+(i t:Int)+1) := by
    calc
      (r p:Int) ≤ (r p:Int)+(i p:Int)+1 := by
        have hi : 0≤(i p:Int) := by positivity
        linarith
      _ ≤ _ := Finset.single_le_sum (f:=fun t : P => (r t:Int)+(i t:Int)+1) (fun t _ => by positivity) (Finset.mem_univ p)
  have hs : (∑ p, (-(r p:Int)-(i p:Int)-1)) = -(∑ p, ((r p:Int)+(i p:Int)+1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hs] at h
  linarith

theorem reverse_modes_bounded {P : Type*} [Fintype P] (r i : P → Nat) (k : Int)
    (hn : ∀ p, gbinom (.create (r p)) (i p) ≠ 0)
    (h : (∑ p, ((r p:Int)-(i p:Int)))=k) (p : P) :
    (r p:Int) ≤ k+i p := by
  have hd : ∀ p, i p ≤ r p := by
    intro t
    by_contra ht
    exact hn t (by simp [gbinom,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)])
  have hh : (r p:Int)-(i p:Int) ≤ ∑ t : P, ((r t:Int)-(i t:Int)) :=
    Finset.single_le_sum (f:=fun t : P => (r t:Int)-(i t:Int)) (fun t _=>sub_nonneg.mpr (by exact_mod_cast hd t)) (Finset.mem_univ p)
  linarith



end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators
/-- Finite kernel grouping, retaining each mode exactly once. Outside the chosen
coefficient window the summands vanish precisely under the supplied support condition. -/
theorem sum_coeff_grouped {R : Type*} (U : Finset R) (T : Finset Int)
    (E V : R → Int) (F : Int → Int) :
    (∑ t ∈ T, (∑ r ∈ U, if E r=t then V r else 0)*F t) =
      ∑ r ∈ U, if E r∈T then V r*F (E r) else 0 := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : E r∈T
  · rw [if_pos h, Finset.sum_eq_single (E r)]
    · simp
    · intro t ht hne
      rw [if_neg (Ne.symm hne),zero_mul]
    · exact fun hh => False.elim (hh h)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg (fun he : E r=t => h (he.symm ▸ ht)),zero_mul]

theorem sum_coeff_grouped_full {R : Type*} (U : Finset R) (T : Finset Int)
    (E V : R → Int) (F : Int → Int)
    (h : ∀ r ∈ U, E r∉T → V r*F (E r)=0) :
    (∑ t ∈ T, (∑ r ∈ U, if E r=t then V r else 0)*F t) =
      ∑ r ∈ U, V r*F (E r) := by
  rw [sum_coeff_grouped]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hh : E r∈T
  · simp [hh]
  · simp [hh,h r hr hh]


end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem listAssignment_product (U : State) (is : List Nat) (f : Fin is.length → Choice U) :
    ((listAssignment U is f).map (fun t => gbinom t.2 t.1)).prod =
      ∏ p, gbinom (op (f p)) (is.get p) := by
  simp [listAssignment,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem listAssignment_exponent (U : State) (is : List Nat) (f : Fin is.length → Choice U) :
    ((listAssignment U is f).map (fun t => leftExp t.1 t.2)).sum =
      ∑ p, leftExp (is.get p) (op (f p)) := by
  simp [listAssignment,List.map_ofFn,List.sum_ofFn,Function.comp_def]



end CrossingMatching


namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem tupleCoeff_grouped {n : Nat} (U : State)
    (E V : Fin (n+1) → {r : Nat // r∈U} → Int) (k : Int)
    (T : Finset Int)
    (H : ∀ r : {r : Nat // r∈U}, E 0 r ∉ T →
      V 0 r * tupleCoeff U (fun p : Fin n => E p.succ) (fun p : Fin n => V p.succ)
        (k-E 0 r) = 0) :
    tupleCoeff U E V k =
      ∑ t ∈ T, (∑ r : {r : Nat // r∈U}, if E 0 r=t then V 0 r else 0) *
        tupleCoeff U (fun p : Fin n => E p.succ) (fun p : Fin n => V p.succ) (k-t) := by
  rw [tupleCoeff_rec]
  symm
  exact sum_coeff_grouped_full Finset.univ T (E 0) (V 0)
    (fun t => tupleCoeff U (fun p : Fin n => E p.succ) (fun p : Fin n => V p.succ) (k-t))
    (fun r _ => H r)


end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

def forwardE {n : Nat} {U : State} (i : Fin n → Nat) (p : Fin n) (r : {r : Nat // r∈U}) : Int :=
  -(r.val:Int)-(i p:Int)-1
def reverseE {n : Nat} {U : State} (i : Fin n → Nat) (p : Fin n) (r : {r : Nat // r∈U}) : Int :=
  (r.val:Int)-(i p:Int)
def forwardV {n : Nat} {U : State} (i j : Fin n → Nat) (p : Fin n) (r : {r : Nat // r∈U}) : Int :=
  gbinom (.delete r.val) (i p) * gbinom (.create r.val) (j p)
def reverseV {n : Nat} {U : State} (i j : Fin n → Nat) (p : Fin n) (r : {r : Nat // r∈U}) : Int :=
  - (gbinom (.create r.val) (i p) * gbinom (.delete r.val) (j p))

theorem forward_support {n : Nat} (U : State) (i j : Fin n → Nat) (k : Int)
    (h : -(∑ p, ((i p:Int)+(j p:Int)+1)) < k) :
    tupleCoeff U (forwardE i) (forwardV i j) k = 0 := by
  classical
  unfold tupleCoeff
  apply Finset.sum_eq_zero
  intro f hf
  split <;> rename_i he
  · by_contra H
    have hn : ∀ p, (j p) ≤ (f p).val := by
      intro p
      by_contra hp
      have hz : forwardV i j p (f p) = 0 := by
        simp [forwardV,gbinom,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hp)]
      exact H (Finset.prod_eq_zero (Finset.mem_univ p) hz)
    have hh : (∑ p, forwardE i p (f p)) ≤ ∑ p, -((i p:Int)+(j p:Int)+1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hu : (j p:Int)≤(f p).val := by exact_mod_cast hn p
      unfold forwardE
      linarith
    rw [Finset.sum_neg_distrib,he] at hh
    linarith
  · rfl

theorem reverse_support {n : Nat} (U : State) (i j : Fin n → Nat) (k : Int) (h : k<0) :
    tupleCoeff U (reverseE i) (reverseV i j) k = 0 := by
  classical
  unfold tupleCoeff
  apply Finset.sum_eq_zero
  intro f hf
  split <;> rename_i he
  · by_contra H
    have hn : ∀ p, i p ≤ (f p).val := by
      intro p
      by_contra hp
      have hz : reverseV i j p (f p) = 0 := by
        simp [reverseV,gbinom,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hp)]
      exact H (Finset.prod_eq_zero (Finset.mem_univ p) hz)
    have hh : 0 ≤ (∑ p, reverseE i p (f p)) := by
      apply Finset.sum_nonneg
      intro p hp
      exact sub_nonneg.mpr (by exact_mod_cast hn p)
    linarith
  · rfl



end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

lemma pairKernelSubtype (U : State) (pol : Bool) (i j : Nat) (k : Int) :
    (∑ r : {r : Nat // r∈U}, if leftExp i (if pol then Op.create r.val else Op.delete r.val) = k then
    gbinom (if pol then Op.create r.val else Op.delete r.val) i *
      gbinom (if pol then Op.delete r.val else Op.create r.val) j else 0) =
    pairKernel U pol i j k := by
  classical
  unfold pairKernel
  have he : (Finset.univ : Finset {r : Nat // r∈U})=U.attach := by ext r; simp
  rw [he]
  exact Finset.sum_attach U (fun r : Nat => if leftExp i (if pol then Op.create r else Op.delete r) = k then
    gbinom (if pol then Op.create r else Op.delete r) i * gbinom (if pol then Op.delete r else Op.create r) j else 0)

theorem forward_window {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int) :
    let q : Int := ∑ p : Fin n, ((i p.succ:Int)+(j p.succ:Int)+1)
    tupleCoeff U (forwardE i) (forwardV i j) k =
    ∑ t ∈ Finset.Icc (k+q) (-((i 0:Int)+(j 0:Int)+1)),
      pairKernel U false (i 0) (j 0) t *
      tupleCoeff U (forwardE (fun p : Fin n => i p.succ)) (forwardV (fun p : Fin n => i p.succ)
      (fun p : Fin n => j p.succ)) (k-t) := by
  classical
  let q : Int := ∑ p : Fin n, ((i p.succ:Int)+(j p.succ:Int)+1)
  let T := Finset.Icc (k+q) (-((i 0:Int)+(j 0:Int)+1))
  have H : ∀ r : {r : Nat // r∈U}, forwardE i 0 r ∉ T →
    forwardV i j 0 r * tupleCoeff U (fun p : Fin n => forwardE i p.succ)
        (fun p : Fin n => forwardV i j p.succ) (k-forwardE i 0 r)=0 := by
    intro r h
    by_cases hm : j 0 ≤ r.val
    · have hmr : (j 0:Int)≤r.val := by exact_mod_cast hm
      have hk : forwardE i 0 r < k+q := by
        by_contra hc
        apply h
        apply Finset.mem_Icc.mpr
        exact ⟨le_of_not_gt hc, by unfold forwardE; linarith⟩
      have hs := forward_support U (fun p : Fin n => i p.succ) (fun p : Fin n => j p.succ)
        (k-forwardE i 0 r) (by dsimp [q] at hk; linarith)
      change forwardV i j 0 r * tupleCoeff U (forwardE (fun p : Fin n => i p.succ)) (forwardV (fun p : Fin n => i p.succ) (fun p : Fin n => j p.succ)) (k-forwardE i 0 r)=0
      rw [hs,mul_zero]
    · simp [forwardV,gbinom,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]
  rw [tupleCoeff_grouped U (forwardE i) (forwardV i j) k T H]
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  exact pairKernelSubtype U false (i 0) (j 0) t

theorem reverse_window {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int) :
    tupleCoeff U (reverseE i) (reverseV i j) k =
    ∑ t ∈ Finset.Icc (0:Int) k, -pairKernel U true (i 0) (j 0) t *
      tupleCoeff U (reverseE (fun p : Fin n => i p.succ)) (reverseV (fun p : Fin n => i p.succ)
      (fun p : Fin n => j p.succ)) (k-t) := by
  classical
  let T := Finset.Icc (0:Int) k
  have H : ∀ r : {r : Nat // r∈U}, reverseE i 0 r ∉ T →
    reverseV i j 0 r * tupleCoeff U (fun p : Fin n => reverseE i p.succ)
        (fun p : Fin n => reverseV i j p.succ) (k-reverseE i 0 r)=0 := by
    intro r h
    by_cases hm : i 0 ≤ r.val
    · have hmr : (i 0:Int)≤r.val := by exact_mod_cast hm
      have hk : k < reverseE i 0 r := by
        by_contra hc
        apply h
        apply Finset.mem_Icc.mpr
        exact ⟨by unfold reverseE; linarith,le_of_not_gt hc⟩
      have hs := reverse_support U (fun p : Fin n => i p.succ) (fun p : Fin n => j p.succ)
        (k-reverseE i 0 r) (by linarith)
      change reverseV i j 0 r * tupleCoeff U (reverseE (fun p : Fin n => i p.succ)) (reverseV (fun p : Fin n => i p.succ) (fun p : Fin n => j p.succ)) (k-reverseE i 0 r)=0
      rw [hs,mul_zero]
    · simp [reverseV,gbinom,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]
  rw [tupleCoeff_grouped U (reverseE i) (reverseV i j) k T H]
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  rw [← pairKernelSubtype U true (i 0) (j 0) t, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases he : reverseE i 0 r=t <;> simp [reverseE,reverseV,leftExp] at he ⊢ <;> simp [he]



end CrossingMatching

namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem forward_window_exact {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (H : ∀ r : Nat, r ≤ Int.toNat (-k) → r∈U) :
    let q : Int := ∑ p : Fin n, ((i p.succ:Int)+(j p.succ:Int)+1)
    tupleCoeff U (forwardE i) (forwardV i j) k =
    ∑ t ∈ Finset.Icc (k+q) (-((i 0:Int)+(j 0:Int)+1)),
      contractionInf (i 0) (j 0) t *
      tupleCoeff U (forwardE (fun p : Fin n => i p.succ)) (forwardV (fun p : Fin n => i p.succ)
      (fun p : Fin n => j p.succ)) (k-t) := by
  rw [forward_window U i j k]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pairKernelInf U _ _ _ (fun h => H _ ?_)]
  have ht' := (Finset.mem_Icc.mp ht).1
  have hq : 0≤∑ p : Fin n, ((i p.succ:Int)+(j p.succ:Int)+1) :=
    Finset.sum_nonneg fun p _=> by positivity
  omega

theorem reverse_window_exact {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (H : ∀ r : Nat, r ≤ Int.toNat (k+i 0) → r∈U) :
    tupleCoeff U (reverseE i) (reverseV i j) k =
    ∑ t ∈ Finset.Icc (0:Int) k, contractionZero (i 0) (j 0) t *
      tupleCoeff U (reverseE (fun p : Fin n => i p.succ)) (reverseV (fun p : Fin n => i p.succ)
      (fun p : Fin n => j p.succ)) (k-t) := by
  rw [reverse_window]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pairKernelZero U _ _ _ (fun h => H _ ?_)]
  have ht' := (Finset.mem_Icc.mp ht).2
  omega



end CrossingMatching
namespace ShiftedWick
abbrev Fock := State →₀ Int
abbrev EndFock := Module.End Int Fock

noncomputable def act (o : Op) : EndFock :=
    Finsupp.lsum Int (fun β => (step o β).1 • Finsupp.lsingle (step o β).2)

theorem act_single (o : Op) (β : State) (v : Int) :
    act o (Finsupp.single β v) = Finsupp.single (step o β).2 ((step o β).1 * v) := by
  simp [act,Finsupp.lsum_single,Finsupp.lsingle_apply,Finsupp.smul_single,smul_eq_mul]

theorem two_apply (a b : Op) (α β : State) (v : Int) :
    ((act a * act b) (Finsupp.single β v)) α = two a b α β * v := by
  change (act a (act b (Finsupp.single β v))) α = _
  rw [act_single,act_single]
  simp only [Finsupp.single_apply,two,coeff]
  split <;> ring

theorem car_mixed (i j : Nat) :
    act (.delete i) * act (.create j) + act (.create j) * act (.delete i) =
      if i=j then 1 else 0 := by
  apply Finsupp.lhom_ext
  intro β v
  ext α
  change ((act (.delete i) * act (.create j)) (Finsupp.single β v)) α +
    ((act (.create j) * act (.delete i)) (Finsupp.single β v)) α =
    ((if i=j then (1 : EndFock) else 0) (Finsupp.single β v)) α
  rw [two_apply,two_apply,← add_mul]
  by_cases h : i=j
  · subst j; rw [mixed_same]; simp [Finsupp.single_apply]
  · rw [mixed_distinct i j h]; simp [h]

noncomputable def evalWord : List Op → EndFock
  | [] => 1
  | o::os => act o * evalWord os

theorem eval_append (a b : List Op) :
    evalWord (a++b) = evalWord a * evalWord b := by
  induction a with
  | nil => simp [evalWord]
  | cons o os ih => simp [evalWord,ih,mul_assoc]

theorem eval_run (ops : List Op) (β : State) (v : Int) :
    evalWord ops (Finsupp.single β v) =
      Finsupp.single (run ops β).2 ((run ops β).1*v) := by
  induction ops with
  | nil => simp [evalWord,run]
  | cons o os ih =>
    change act o (evalWord os (Finsupp.single β v)) = _
    rw [ih,act_single]
    simp only [run]
    rw [mul_assoc]

end ShiftedWick

namespace ShiftedWick

structure Branch where
  sgn : Int
  cs : List Nat
  ds : List Nat
  pairs : List (Nat × Nat)

noncomputable def branchEval (b : Branch) : EndFock :=
  b.sgn • (evalWord (b.cs.map Op.create) * evalWord (b.ds.map Op.delete))

noncomputable def branchesEval (bs : List Branch) : EndFock :=
  (bs.map branchEval).sum

/- Correct recursion processes deletions right-to-left, inserting the creation
in each previous branch. A same-mode contraction at the new head is possible
only in the unique no-contraction branch. -/
def extendInsert (d c : Nat) (b : Branch) : List Branch :=
  if b.cs.isEmpty then [⟨b.sgn, [], d::b.ds,b.pairs⟩]
  else [⟨-b.sgn,b.cs,d::b.ds,b.pairs⟩] ++
    (if d=c then [⟨b.sgn,[],b.ds,(d,c)::b.pairs⟩] else [])

def insertActual (c : Nat) : List Nat → List Branch
  | [] => [⟨1,[c],[],[]⟩]
  | d::ds => (insertActual c ds).flatMap (extendInsert d c)

theorem insertActual_shape (c : Nat) (ds : List Nat) (b : Branch)
    (hb : b ∈ insertActual c ds) : b.cs = [] ∨ b.cs = [c] := by
  induction ds generalizing b with
  | nil =>
    simp [insertActual] at hb
    subst b; exact Or.inr rfl
  | cons d ds ih =>
    simp only [insertActual,List.mem_flatMap] at hb
    obtain ⟨a,ha,hba⟩ := hb
    have hh := ih a ha
    rcases hh with h | h
    · simp [extendInsert,h] at hba
      subst b; exact Or.inl rfl
    · simp only [extendInsert,h,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_singleton] at hba
      rcases hba with rfl | hh
      · exact Or.inr rfl
      · split at hh
        · simp at hh; subst b; exact Or.inl rfl
        · simp at hh

theorem car_move (d c : Nat) :
    act (.delete d) * act (.create c) =
      -(act (.create c) * act (.delete d)) + if d=c then 1 else 0 := by
  have h := car_mixed d c
  calc
    _ = (if d=c then (1 : EndFock) else 0) - act (.create c) * act (.delete d) := eq_sub_of_add_eq h
    _ = _ := by abel

theorem extendInsert_correct (d c : Nat) (b : Branch)
    (h : b.cs = [] ∨ b.cs = [c]) :
    branchesEval (extendInsert d c b) = act (.delete d) * branchEval b := by
  cases b with
  | mk s cs ds ms =>
    simp only at h
    rcases h with rfl | rfl
    · simp only [extendInsert,List.isEmpty_nil,↓reduceIte,branchesEval,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,add_zero,branchEval,evalWord,one_mul]
      rw [mul_smul_comm]
    · by_cases hd : d=c
      · subst d
        simp only [extendInsert,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
          branchesEval,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero,branchEval,evalWord,one_mul,mul_one]
        rw [mul_smul_comm]
        simp only [← mul_assoc,car_move,if_pos rfl,add_mul,neg_mul,one_mul,smul_add,neg_smul,smul_neg,ite_true,one_mul]
      · simp only [extendInsert,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,hd,
          branchesEval,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero,branchEval,evalWord,one_mul,mul_one]
        rw [mul_smul_comm]
        simp only [← mul_assoc,car_move,if_neg hd,add_zero,neg_mul,neg_smul,smul_neg,ite_true,one_mul]

theorem branches_flatMap_left (d : Nat) (f : Branch → List Branch) (bs : List Branch)
    (h : ∀ b ∈ bs, branchesEval (f b) = act (.delete d) * branchEval b) :
    branchesEval (bs.flatMap f) = act (.delete d) * branchesEval bs := by
  induction bs with
  | nil => simp [branchesEval]
  | cons b bs ih =>
    have hb := h b (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    change branchesEval (f b ++ bs.flatMap f) = _
    simp only [branchesEval,List.map_append,List.sum_append] at hb hs ⊢
    rw [hb,hs]
    simp [mul_add]

theorem insertActual_correct (c : Nat) (ds : List Nat) :
    branchesEval (insertActual c ds) =
      evalWord (ds.map Op.delete) * act (.create c) := by
  induction ds with
  | nil => simp [insertActual,branchesEval,branchEval,evalWord]
  | cons d ds ih =>
    rw [insertActual,branches_flatMap_left d _ _ (fun b hb =>
      extendInsert_correct d c b (insertActual_shape c ds b hb)),ih]
    simp [evalWord,mul_assoc]





end ShiftedWick

namespace ShiftedWick

def joinBranch (a b : Branch) : Branch :=
  ⟨a.sgn * b.sgn, a.cs ++ b.cs, b.ds, a.pairs ++ b.pairs⟩

theorem eval_join (a b : Branch) :
    branchEval (joinBranch a b) =
      a.sgn • (evalWord (a.cs.map Op.create) * branchEval b) := by
  simp only [branchEval,joinBranch,List.map_append,eval_append,mul_smul]
  rw [mul_smul_comm]
  simp only [mul_assoc]

theorem eval_join_sum (a : Branch) (bs : List Branch) :
    branchesEval (bs.map (joinBranch a)) =
      a.sgn • (evalWord (a.cs.map Op.create) * branchesEval bs) := by
  induction bs with
  | nil => simp [branchesEval]
  | cons b bs ih =>
    change branchEval (joinBranch a b) + branchesEval (bs.map (joinBranch a)) = _
    rw [eval_join,ih]
    change _ = a.sgn • (evalWord (a.cs.map Op.create) * (branchEval b + branchesEval bs))
    rw [mul_add,smul_add]

/-- Successive crossing of second-block creations through surviving first-block deletions.
Contractions arise only between the two input blocks, never within either list. -/
def expandAcross (ds : List Nat) : List Nat → List Branch
  | [] => [⟨1,[],ds,[]⟩]
  | c::cs => (insertActual c ds).flatMap (fun b => (expandAcross b.ds cs).map (joinBranch b))

theorem expand_flatMap_eval (bs : List Branch) (cs : List Nat)
    (h : ∀ b ∈ bs, branchesEval (expandAcross b.ds cs) =
      evalWord (b.ds.map Op.delete) * evalWord (cs.map Op.create)) :
    branchesEval (bs.flatMap (fun b => (expandAcross b.ds cs).map (joinBranch b))) =
      branchesEval bs * evalWord (cs.map Op.create) := by
  induction bs with
  | nil => simp [branchesEval]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    change branchesEval (((expandAcross a.ds cs).map (joinBranch a)) ++
      as.flatMap (fun b => (expandAcross b.ds cs).map (joinBranch b))) = _
    have happ (xs ys : List Branch) :
      branchesEval (xs++ys) = branchesEval xs + branchesEval ys := by simp [branchesEval]
    rw [happ,eval_join_sum,ha,hs]
    change _ = (branchEval a + branchesEval as) * evalWord (cs.map Op.create)
    rw [add_mul]
    unfold branchEval
    rw [smul_mul_assoc]
    simp only [mul_assoc]

theorem expandAcross_correct (ds cs : List Nat) :
    branchesEval (expandAcross ds cs) =
      evalWord (ds.map Op.delete) * evalWord (cs.map Op.create) := by
  induction cs generalizing ds with
  | nil => simp [expandAcross,branchesEval,branchEval,evalWord]
  | cons c cs ih =>
    rw [expandAcross,expand_flatMap_eval _ _ (fun b _ => ih b.ds),
      insertActual_correct]
    simp [evalWord,mul_assoc]

/-- Full word identity for two normal-ordered blocks, with untouched outer creations/deletions. -/
theorem expanded_normal_blocks (c₁ d₁ c₂ d₂ : List Nat) :
    (evalWord (c₁.map Op.create) * evalWord (d₁.map Op.delete)) *
      (evalWord (c₂.map Op.create) * evalWord (d₂.map Op.delete)) =
      evalWord (c₁.map Op.create) * branchesEval (expandAcross d₁ c₂) *
        evalWord (d₂.map Op.delete) := by
  rw [expandAcross_correct]
  simp only [mul_assoc]




end ShiftedWick

namespace ShiftedWick

/-- Matrix coefficient of the actual signed state action on a word. -/
def wordCoeff (ops : List Op) (α β : State) : Int :=
  if α = (run ops β).2 then (run ops β).1 else 0

theorem evalWord_coeff (ops : List Op) (α β : State) :
    (evalWord ops (Finsupp.single β 1)) α = wordCoeff ops α β := by
  rw [eval_run]
  simp [wordCoeff,Finsupp.single_apply]

theorem eval_branch_prefixed (c d : List Nat) (b : Branch) :
    evalWord (c.map Op.create) * branchEval b * evalWord (d.map Op.delete) =
      b.sgn • evalWord ((c++b.cs).map Op.create ++ (b.ds++d).map Op.delete) := by
  simp only [branchEval,List.map_append,eval_append,mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem prefixed_branches (c d : List Nat) (bs : List Branch) :
    evalWord (c.map Op.create) * branchesEval bs * evalWord (d.map Op.delete) =
      (bs.map (fun b => b.sgn • evalWord ((c++b.cs).map Op.create ++
        (b.ds++d).map Op.delete))).sum := by
  induction bs with
  | nil => simp [branchesEval]
  | cons b bs ih =>
    change (evalWord (c.map Op.create) * (branchEval b + branchesEval bs)) *
      evalWord (d.map Op.delete) = _
    rw [mul_add,add_mul,eval_branch_prefixed,ih]
    rfl

theorem expanded_coeff (c₁ d₁ c₂ d₂ : List Nat) (α β : State) :
    wordCoeff (c₁.map Op.create ++ d₁.map Op.delete ++ c₂.map Op.create ++ d₂.map Op.delete)
      α β =
      ((expandAcross d₁ c₂).map (fun b => b.sgn * wordCoeff
        ((c₁++b.cs).map Op.create ++ (b.ds++d₂).map Op.delete) α β)).sum := by
  have h := expanded_normal_blocks c₁ d₁ c₂ d₂
  rw [prefixed_branches] at h
  have h' := congrArg (fun x : EndFock => (x (Finsupp.single β 1)) α) h
  rw [← eval_append,← eval_append] at h'
  rw [show (evalWord (c₁.map Op.create ++ d₁.map Op.delete)) *
      evalWord (c₂.map Op.create ++ d₂.map Op.delete) =
      evalWord (c₁.map Op.create ++ d₁.map Op.delete ++ c₂.map Op.create ++ d₂.map Op.delete)
      by rw [← eval_append]; simp [List.append_assoc]] at h'
  rw [evalWord_coeff] at h'
  rw [h']
  generalize expandAcross d₁ c₂ = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,Finsupp.add_apply,
      LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul,evalWord_coeff,ih]


end ShiftedWick

namespace TaggedWick

abbrev Tag := Nat × Nat -- original occurrence position, mode
structure TBranch where
  sgn : Int
  cs : List Tag
  ds : List Tag
  pairs : List (Tag × Tag)
  deriving DecidableEq

def project (b : TBranch) : ShiftedWick.Branch :=
  ⟨b.sgn, b.cs.map Prod.snd, b.ds.map Prod.snd,
    b.pairs.map (fun p => (p.1.2,p.2.2))⟩

def extendT (d c : Tag) (b : TBranch) : List TBranch :=
  if b.cs.isEmpty then [⟨b.sgn, [], d::b.ds,b.pairs⟩]
  else [⟨-b.sgn,b.cs,d::b.ds,b.pairs⟩] ++
    (if d.2=c.2 then [⟨b.sgn,[],b.ds,(d,c)::b.pairs⟩] else [])

def insertT (c : Tag) : List Tag → List TBranch
  | [] => [⟨1,[c],[],[]⟩]
  | d::ds => (insertT c ds).flatMap (extendT d c)

def joinT (a b : TBranch) : TBranch :=
  ⟨a.sgn*b.sgn,a.cs++b.cs,b.ds,a.pairs++b.pairs⟩

def expandT (ds : List Tag) : List Tag → List TBranch
  | [] => [⟨1,[],ds,[]⟩]
  | c::cs => (insertT c ds).flatMap (fun b => (expandT b.ds cs).map (joinT b))

theorem project_extend (d c : Tag) (b : TBranch) :
    (extendT d c b).map project = ShiftedWick.extendInsert d.2 c.2 (project b) := by
  unfold extendT ShiftedWick.extendInsert
  cases b with
  | mk s cs ds ps =>
    cases cs <;> by_cases h : d.2=c.2 <;> simp [project,h]

theorem project_insert (d : Tag) (ds : List Tag) :
    (insertT d ds).map project =
      ShiftedWick.insertActual d.2 (ds.map Prod.snd) := by
  induction ds with
  | nil => rfl
  | cons t ts ih =>
    simp only [insertT,List.map_flatMap,List.map_cons,ShiftedWick.insertActual,← ih]
    simp only [List.flatMap_map,Function.comp_def,project_extend]

theorem project_join (a b : TBranch) :
    project (joinT a b) = ShiftedWick.joinBranch (project a) (project b) := by
  simp [project,joinT,ShiftedWick.joinBranch,List.map_append]

theorem project_expand (ds cs : List Tag) :
    (expandT ds cs).map project =
      ShiftedWick.expandAcross (ds.map Prod.snd) (cs.map Prod.snd) := by
  induction cs generalizing ds with
  | nil => rfl
  | cons c cs ih =>
    simp only [expandT,List.map_flatMap,List.map_cons,ShiftedWick.expandAcross,← project_insert]
    simp only [List.flatMap_map,Function.comp_def,List.map_map]
    apply congrArg (fun f : TBranch → List ShiftedWick.Branch => (insertT c ds).flatMap f)
    funext b
    change (expandT b.ds cs).map (fun x => project (joinT b x)) = (ShiftedWick.expandAcross (b.ds.map Prod.snd) (cs.map Prod.snd)).map (ShiftedWick.joinBranch (project b))
    rw [← ih b.ds,List.map_map]
    simp only [Function.comp_def, project_join]



end TaggedWick

namespace TaggedWick

def unmatched (c : Tag) (ds : List Tag) : TBranch :=
  ⟨(-1)^ds.length,[c],ds,[]⟩

def prependD (d : Tag) (b : TBranch) : TBranch :=
  ⟨b.sgn,b.cs,d::b.ds,b.pairs⟩

def choicesT (c : Tag) : List Tag → List TBranch
  | [] => []
  | d::ds => (if d.2=c.2 then [⟨(-1)^ds.length,[],ds,[(d,c)]⟩] else []) ++
      (choicesT c ds).map (prependD d)

theorem choices_empty (c : Tag) (ds : List Tag) (b : TBranch)
    (hb : b ∈ choicesT c ds) : b.cs=[] := by
  induction ds generalizing b with
  | nil => simp [choicesT] at hb
  | cons d ds ih =>
    simp only [choicesT,List.mem_append,List.mem_map] at hb
    rcases hb with hx | ⟨x,hx,rfl⟩
    · split at hx
      · simp at hx; subst b; rfl
      · simp at hx
    · exact ih x hx

theorem choices_extend (d c : Tag) (ds : List Tag) :
    (choicesT c ds).flatMap (extendT d c) =
      (choicesT c ds).map (prependD d) := by
  have aux : ∀ bs : List TBranch,
      (∀ b ∈ bs, b.cs = []) →
      bs.flatMap (extendT d c) = bs.map (prependD d) := by
    intro bs h
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have hb := h b (by simp)
      have hs := ih (fun x hx => h x (by simp [hx]))
      simp [extendT,hb,prependD,hs]
  exact aux _ (fun b hb => choices_empty c ds b hb)

theorem insertT_canonical (c : Tag) (ds : List Tag) :
    insertT c ds = unmatched c ds :: choicesT c ds := by
  induction ds with
  | nil => simp [insertT,unmatched,choicesT]
  | cons d ds ih =>
    rw [insertT,ih,List.flatMap_cons,choices_extend]
    simp only [extendT,unmatched,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
      choicesT,List.length_cons,pow_succ,List.cons_append,List.singleton_append]
    have hp : (-1 : Int)^ds.length * -1 = -((-1 : Int)^ds.length) := by ring
    rw [hp]
    rfl

end TaggedWick

namespace TaggedWick

theorem choicesT_spec (c : Tag) (ds : List Tag) (b : TBranch) :
    b ∈ choicesT c ds ↔
      ∃ pre d suf, ds = pre ++ d::suf ∧ d.2=c.2 ∧
        b = ⟨(-1)^suf.length,[],pre++suf,[(d,c)]⟩ := by
  induction ds generalizing b with
  | nil =>
    constructor
    · simp [choicesT]
    · rintro ⟨pre,d,suf,hh,_,_⟩
      cases pre <;> simp at hh
  | cons t ts ih =>
    constructor
    · intro hb
      simp only [choicesT,List.mem_append,List.mem_map] at hb
      rcases hb with h | ⟨a,ha,rfl⟩
      · split at h
        next ht =>
          simp at h
          refine ⟨[],t,ts,rfl,ht,?_⟩
          simpa using h
        next => simp at h
      · obtain ⟨pre,d,suf,he,hm,rfl⟩ := (ih a).mp ha
        exact ⟨t::pre,d,suf,by simp [he],hm,rfl⟩
    · rintro ⟨pre,d,suf,he,hm,rfl⟩
      cases pre with
      | nil =>
        simp at he
        obtain ⟨rfl,rfl⟩ := he
        simp [choicesT,hm]
      | cons u pre =>
        simp at he
        obtain ⟨rfl,he⟩ := he
        simp only [choicesT,List.mem_append,List.mem_map]
        right
        refine ⟨⟨(-1)^suf.length,[],pre++suf,[(d,c)]⟩,?_,rfl⟩
        exact (ih _).mpr ⟨pre,d,suf,he,hm,rfl⟩

theorem insertT_spec (c : Tag) (ds : List Tag) (b : TBranch) :
    b ∈ insertT c ds ↔ b = unmatched c ds ∨
      ∃ pre d suf, ds = pre ++ d::suf ∧ d.2=c.2 ∧
        b = ⟨(-1)^suf.length,[],pre++suf,[(d,c)]⟩ := by
  rw [insertT_canonical,List.mem_cons,choicesT_spec]



end TaggedWick

namespace TaggedWick

/-- Canonical matching history: process second-block occurrences in their order.
An unmatched occurrence crosses every remaining deletion; a matched occurrence
crosses exactly the suffix strictly after its chosen first-block partner.
No occurrence is removed twice. -/
inductive Valid : List Tag → List Tag → TBranch → Prop
  | empty (ds) : Valid ds [] ⟨1,[],ds,[]⟩
  | skip {ds cs b} (c) (h : Valid ds cs b) :
      Valid ds (c::cs) ⟨(-1)^ds.length*b.sgn,c::b.cs,b.ds,b.pairs⟩
  | pair {pre suf cs b} (d c : Tag) (hm : d.2=c.2)
      (h : Valid (pre++suf) cs b) :
      Valid (pre++d::suf) (c::cs)
        ⟨(-1)^suf.length*b.sgn,b.cs,b.ds,(d,c)::b.pairs⟩

theorem valid_iff_expand (ds cs : List Tag) (b : TBranch) :
    Valid ds cs b ↔ b ∈ expandT ds cs := by
  induction cs generalizing ds b with
  | nil =>
    constructor
    · intro h; cases h; simp [expandT]
    · intro h; simp [expandT] at h; subst b; exact Valid.empty ds
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | skip c hv =>
        simp only [expandT,List.mem_flatMap,List.mem_map]
        exact ⟨unmatched c ds,(insertT_spec _ _ _).mpr (Or.inl rfl),_,
          (ih _ _).mp hv,rfl⟩
      | pair d c hm hv =>
        simp only [expandT,List.mem_flatMap,List.mem_map]
        exact ⟨_,(insertT_spec _ _ _).mpr (Or.inr ⟨_,d,_,rfl,hm,rfl⟩),
          _,(ih _ _).mp hv,rfl⟩
    · intro h
      simp only [expandT,List.mem_flatMap,List.mem_map] at h
      obtain ⟨a,ha,t,ht,rfl⟩ := h
      rcases (insertT_spec _ _ _).mp ha with rfl | ⟨pre,d,suf,hds,hm,rfl⟩
      · exact Valid.skip c ((ih _ _).mpr ht)
      · subst ds
        exact Valid.pair d c hm ((ih _ _).mpr ht)

theorem valid_modes {ds cs b} (h : Valid ds cs b) :
    ∀ x ∈ b.pairs, x.1.2=x.2.2 := by
  induction h with
  | empty ds => simp
  | skip c h ih => exact ih
  | pair d c hm h ih =>
    intro x hx
    simp at hx
    rcases hx with rfl | hx
    · exact hm
    · exact ih x hx

theorem valid_partition {ds cs b} (h : Valid ds cs b) :
    (b.ds : Multiset Tag) + ((b.pairs.map Prod.fst : List Tag) : Multiset Tag) = ds ∧
    (b.cs : Multiset Tag) + ((b.pairs.map Prod.snd : List Tag) : Multiset Tag) = cs := by
  induction h with
  | empty ds => simp
  | @skip ds cs b c h ih =>
    obtain ⟨hd,hc⟩ := ih
    refine ⟨hd,?_⟩
    change (c ::ₘ (b.cs : Multiset Tag)) + (b.pairs.map Prod.snd : List Tag) =
      c ::ₘ (cs : Multiset Tag)
    rw [Multiset.cons_add,hc]
  | @pair pre suf cs b d c hm h ih =>
    obtain ⟨hd,hc⟩ := ih
    refine ⟨?_,?_⟩
    · change (b.ds : Multiset Tag) + (d ::ₘ ((b.pairs.map Prod.fst : List Tag) : Multiset Tag)) =
        (pre : Multiset Tag) + (d ::ₘ (suf : Multiset Tag))
      rw [Multiset.add_cons,Multiset.add_cons,hd]
      rfl
    · change (b.cs : Multiset Tag) + (c ::ₘ ((b.pairs.map Prod.snd : List Tag) : Multiset Tag)) =
        c ::ₘ (cs : Multiset Tag)
      rw [Multiset.add_cons,hc]





end TaggedWick

namespace TaggedWick

/-- Explicit signed adjacent swaps, retaining occurrence labels.
Transitive composition multiplies permutation signs. -/
inductive SignedPerm : Int → List Tag → List Tag → Prop
  | refl (xs) : SignedPerm 1 xs xs
  | swap (a b : Tag) (xs ys : List Tag) :
      SignedPerm (-1) (xs++a::b::ys) (xs++b::a::ys)
  | trans {s t xs ys zs} :
      SignedPerm s xs ys → SignedPerm t ys zs → SignedPerm (s*t) xs zs

theorem SignedPerm.prefix {s xs ys} (h : SignedPerm s xs ys) (ps : List Tag) :
    SignedPerm s (ps++xs) (ps++ys) := by
  induction h with
  | refl xs => exact .refl _
  | swap a b xs ys =>
    simpa [List.append_assoc] using SignedPerm.swap a b (ps++xs) ys
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem SignedPerm.suffix {s xs ys} (h : SignedPerm s xs ys) (ps : List Tag) :
    SignedPerm s (xs++ps) (ys++ps) := by
  induction h with
  | refl xs => exact .refl _
  | swap a b xs ys =>
    simpa [List.append_assoc] using SignedPerm.swap a b xs (ys++ps)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem SignedPerm.move (a : Tag) (xs ys : List Tag) :
    SignedPerm ((-1)^xs.length) (xs++a::ys) (a::xs++ys) := by
  induction xs with
  | nil => simp; exact .refl _
  | cons t ts ih =>
    have h1 : SignedPerm ((-1)^ts.length) (t::(ts++a::ys)) (t::a::(ts++ys)) := by
      exact ih.prefix [t]
    have h2 : SignedPerm (-1) (t::a::(ts++ys)) (a::t::(ts++ys)) :=
      .swap t a [] (ts++ys)
    simpa [List.length_cons,pow_succ] using h1.trans h2

theorem SignedPerm.movePair (a b : Tag) (xs ys : List Tag) :
    SignedPerm 1 (xs++a::b::ys) (a::b::xs++ys) := by
  have h1 := SignedPerm.move a xs (b::ys)
  have h2 := (SignedPerm.move b xs ys).prefix [a]
  have hpow : (-1 : Int)^xs.length * (-1)^xs.length = 1 := by
    rw [← pow_add,← two_mul,pow_mul]; norm_num
  have h := h1.trans h2
  rw [hpow] at h
  exact h

/-- Moving a matched pair to the front when its second occurrence is after
the surviving first-block deletions. The prefix is crossed twice, and only
the suffix length survives in the sign. -/
theorem extractPair (a b : Tag) (pre suf cs : List Tag) :
    SignedPerm ((-1)^suf.length) (pre++a::suf++b::cs)
      (a::b::(pre++suf++cs)) := by
  have h1 := SignedPerm.move a pre (suf++b::cs)
  have h2 := (SignedPerm.move b (pre++suf) cs).prefix [a]
  have h := h1.trans (by simpa [List.append_assoc] using h2)
  have hpow : (-1 : Int)^pre.length * (-1)^(pre++suf).length = (-1)^suf.length := by
    rw [List.length_append,pow_add,← mul_assoc,← pow_add,← two_mul,pow_mul]
    norm_num
  simp only [List.length_append] at hpow
  rw [hpow] at h
  simpa [List.append_assoc] using h

def flattenPairs (ps : List (Tag × Tag)) : List Tag :=
  ps.flatMap (fun p => [p.1,p.2])

theorem moveOneOverPairs (a : Tag) (ps : List (Tag × Tag)) (xs : List Tag) :
    SignedPerm 1 (a::flattenPairs ps++xs) (flattenPairs ps++a::xs) := by
  induction ps with
  | nil => simp [flattenPairs]; exact .refl _
  | cons p ps ih =>
    have h1 := SignedPerm.movePair p.1 p.2 [a] (flattenPairs ps++xs)
    have h2 := ih.prefix [p.1,p.2]
    simpa [flattenPairs,List.append_assoc] using h1.trans h2

theorem valid_signed {ds cs b} (h : Valid ds cs b) :
    SignedPerm b.sgn (ds++cs) (flattenPairs b.pairs++b.cs++b.ds) := by
  induction h with
  | empty ds => simp [flattenPairs]; exact .refl _
  | @skip ds cs b c hv ih =>
    have h1 := SignedPerm.move c ds cs
    have h2 := ih.prefix [c]
    have h3 := moveOneOverPairs c b.pairs (b.cs++b.ds)
    have hh := h1.trans (by simpa [flattenPairs,List.append_assoc] using h2)
    have hh' := hh.trans (by simpa [flattenPairs,List.append_assoc] using h3)
    simpa [flattenPairs,List.append_assoc] using hh'
  | @pair pre suf cs b d c hm hv ih =>
    have h1 := extractPair d c pre suf cs
    have h2 := ih.prefix [d,c]
    simpa [flattenPairs,List.append_assoc] using h1.trans (by simpa [flattenPairs,List.append_assoc] using h2)



end TaggedWick

namespace TaggedWick

theorem SignedPerm.symm' {s xs ys} (h : SignedPerm s xs ys) : SignedPerm s ys xs := by
  induction h with
  | refl xs => exact .refl _
  | swap a b xs ys => exact .swap b a xs ys
  | trans h1 h2 ih1 ih2 => simpa [mul_comm] using ih2.trans ih1

def normalT (P : Tag → Bool) (xs : List Tag) :=
  xs.filter P ++ xs.filter (fun x => !P x)

def normalInv (P : Tag → Bool) : List Tag → Nat
  | [] => 0
  | a::xs => normalInv P xs + if P a then 0 else (xs.filter P).length

theorem normalT_signed (P : Tag → Bool) (xs : List Tag) :
    SignedPerm ((-1)^normalInv P xs) xs (normalT P xs) := by
  induction xs with
  | nil => simp [normalInv,normalT]; exact .refl _
  | cons a xs ih =>
    have hh := ih.prefix [a]
    by_cases h : P a
    · simpa [normalInv,normalT,h] using hh
    · have hmove := (SignedPerm.move a (xs.filter P) (xs.filter fun x => !P x)).symm'
      have h' := hh.trans (by simpa [normalT,List.append_assoc] using hmove)
      simpa [normalInv,normalT,h,pow_add,List.append_assoc] using h'

/-- Compose two source-block normal-ordering permutation witnesses. -/
theorem normalT_blocks_signed (P : Tag → Bool) (xs ys : List Tag) :
    SignedPerm ((-1)^(normalInv P xs+normalInv P ys))
      (xs++ys) (normalT P xs++normalT P ys) := by
  simpa [pow_add] using
    ((normalT_signed P xs).suffix ys).trans ((normalT_signed P ys).prefix (normalT P xs))



end TaggedWick

namespace TaggedWick

theorem split_unique (d : Tag) (p q s t : List Tag)
    (hp : d ∉ p) (hq : d ∉ q) (h : p++d::s=q++d::t) :
    p=q ∧ s=t := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp at h; exact ⟨rfl,h⟩
    | cons a q =>
      simp at h
      obtain ⟨rfl,_⟩ := h
      exact False.elim (hq (by simp))
  | cons a p ih =>
    cases q with
    | nil =>
      simp at h
      obtain ⟨rfl,_⟩ := h
      exact False.elim (hp (by simp))
    | cons b q =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      have hh := ih q (fun hd => hp (by simp [hd])) (fun hd => hq (by simp [hd])) h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨rfl,rfl⟩

theorem nodup_split (pre suf : List Tag) (d : Tag)
    (h : (pre++d::suf).Nodup) :
    d ∉ pre ∧ (pre++suf).Nodup := by
  induction pre with
  | nil => exact ⟨by simp,by simpa using h.of_cons⟩
  | cons a pre ih =>
    have h' : (a::(pre++d::suf)).Nodup := h
    have hh := ih h'.of_cons
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,hh.2⟩⟩
    · intro hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact (List.nodup_cons.mp h').1 (by simp)
      · exact hh.1 hd
    · intro ha
      have : a ∈ pre++d::suf := by
        rcases List.mem_append.mp ha with h₁|h₁
        · simp [h₁]
        · simp [h₁]
      exact (List.nodup_cons.mp h').1 this

theorem right_pair_mem {ds cs b} (h : Valid ds cs b) (p : Tag × Tag)
    (hp : p ∈ b.pairs) : p.2 ∈ cs := by
  have hpart := (valid_partition h).2
  have hm : p.2 ∈ b.pairs.map Prod.snd := List.mem_map.mpr ⟨p,hp,rfl⟩
  change p.2 ∈ ((b.pairs.map Prod.snd : List Tag) : Multiset Tag) at hm
  have hh : p.2 ∈ (b.cs : Multiset Tag) + ((b.pairs.map Prod.snd : List Tag) : Multiset Tag) :=
    Multiset.mem_add.mpr (Or.inr hm)
  rw [hpart] at hh
  exact hh

theorem valid_pair_unique (ds cs : List Tag) (b₁ b₂ : TBranch)
    (hd : ds.Nodup) (hc : cs.Nodup) (h₁ : Valid ds cs b₁)
    (h₂ : Valid ds cs b₂) (heq : b₁.pairs=b₂.pairs) :
    b₁=b₂ := by
  induction cs generalizing ds b₁ b₂ with
  | nil => cases h₁; cases h₂; rfl
  | cons c cs ih =>
    have hc0 := (List.nodup_cons.mp hc).1
    have hc1 := hc.of_cons
    have hb₁ := (valid_iff_expand _ _ _).mp h₁
    have hb₂ := (valid_iff_expand _ _ _).mp h₂
    simp only [expandT,List.mem_flatMap,List.mem_map] at hb₁ hb₂
    obtain ⟨a₁,ha₁,t₁,ht₁,rfl⟩ := hb₁
    obtain ⟨a₂,ha₂,t₂,ht₂,rfl⟩ := hb₂
    rcases (insertT_spec _ _ _).mp ha₁ with rfl | ⟨p,d,s,hds,hm,rfl⟩
    · rcases (insertT_spec _ _ _).mp ha₂ with rfl | ⟨p,d,s,hds,hm,rfl⟩
      · have hv₁ := (valid_iff_expand _ _ _).mpr ht₁
        have hv₂ := (valid_iff_expand _ _ _).mpr ht₂
        have ht := ih ds t₁ t₂ hd hc1 hv₁ hv₂ (by simpa [joinT,unmatched] using heq)
        subst t₂; rfl
      · have hv₁ := (valid_iff_expand _ _ _).mpr ht₁
        have hh : t₁.pairs=(d,c)::t₂.pairs := by simpa [joinT,unmatched] using heq
        have hc' := right_pair_mem hv₁ (d,c) (by rw [hh]; simp)
        exact False.elim (hc0 hc')
    · rcases (insertT_spec _ _ _).mp ha₂ with rfl | ⟨q,e,t,hds',hm',rfl⟩
      · have hv₂ := (valid_iff_expand _ _ _).mpr ht₂
        have hh : t₂.pairs=(d,c)::t₁.pairs := by simpa [joinT,unmatched] using heq.symm
        have hc' := right_pair_mem hv₂ (d,c) (by rw [hh]; simp)
        exact False.elim (hc0 hc')
      · have hh : (d,c)::t₁.pairs=(e,c)::t₂.pairs := by simpa [joinT] using heq
        have hde : d=e := congrArg (fun x : Tag×Tag => x.1) (List.cons.inj hh).1
        subst e
        have hpd := nodup_split p s d (hds ▸ hd)
        have hqd := nodup_split q t d (hds' ▸ hd)
        obtain ⟨rfl,rfl⟩ := split_unique d p q s t hpd.1 hqd.1 (hds.symm.trans hds')
        have hv₁ := (valid_iff_expand _ _ _).mpr ht₁
        have hv₂ := (valid_iff_expand _ _ _).mpr ht₂
        have ht := ih (p++s) t₁ t₂ hpd.2 hc1 hv₁ hv₂ (List.cons.inj hh).2
        subst t₂; rfl



end TaggedWick

namespace TaggedWick

theorem prependD_inj (d : Tag) : Function.Injective (prependD d) := by
  intro a b h
  cases a; cases b
  simp [prependD] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem choicesT_nodup (c : Tag) (ds : List Tag) (hd : ds.Nodup) :
    (choicesT c ds).Nodup := by
  induction ds with
  | nil => simp [choicesT]
  | cons d ds ih =>
    have hn := ih hd.of_cons
    have hmap : ((choicesT c ds).map (prependD d)).Nodup :=
      hn.map (prependD_inj d)
    rw [choicesT]
    split
    next h =>
      rw [List.singleton_append,List.nodup_cons]
      refine ⟨?_,hmap⟩
      intro hh
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
      obtain ⟨p,e,s,hds,hm,rfl⟩ := (choicesT_spec _ _ _).mp hb
      have he' := congrArg TBranch.pairs he
      simp [prependD] at he'
      have hdmem : d ∈ ds := by rw [hds, ← he']; simp
      exact (List.nodup_cons.mp hd).1 hdmem
    next => simpa using hmap

theorem insertT_nodup (c : Tag) (ds : List Tag) (hd : ds.Nodup) :
    (insertT c ds).Nodup := by
  rw [insertT_canonical,List.nodup_cons]
  refine ⟨?_,choicesT_nodup c ds hd⟩
  intro h
  have hh := choices_empty c ds (unmatched c ds) h
  simp [unmatched] at hh


end TaggedWick

namespace TaggedWick

theorem joinT_inj (a : TBranch) (ha : a.sgn ≠ 0) :
    Function.Injective (joinT a) := by
  intro b t h
  cases b; cases t
  simp [joinT] at h
  obtain ⟨hs,rfl,rfl,rfl⟩ := h
  rcases hs with rfl | hz
  · rfl
  · exact False.elim (ha hz)

theorem insert_residual (c : Tag) (ds : List Tag) (a : TBranch)
    (hd : ds.Nodup) (ha : a ∈ insertT c ds) :
    a.ds.Nodup ∧ a.sgn ≠ 0 := by
  rcases (insertT_spec _ _ _).mp ha with rfl | ⟨p,d,s,hds,hm,rfl⟩
  · simp [unmatched,hd]
  · exact ⟨(nodup_split p s d (hds ▸ hd)).2,by simp⟩

theorem first_choice_unique {ds cs : List Tag} {c : Tag} {a₁ a₂ t₁ t₂ : TBranch}
    (hd : ds.Nodup) (hc : c ∉ cs)
    (ha₁ : a₁ ∈ insertT c ds) (ha₂ : a₂ ∈ insertT c ds)
    (ht₁ : t₁ ∈ expandT a₁.ds cs) (ht₂ : t₂ ∈ expandT a₂.ds cs)
    (heq : joinT a₁ t₁ = joinT a₂ t₂) : a₁=a₂ := by
  have he := congrArg TBranch.pairs heq
  rcases (insertT_spec _ _ _).mp ha₁ with rfl | ⟨p,d,s,hds,hm,rfl⟩
  · rcases (insertT_spec _ _ _).mp ha₂ with rfl | ⟨p,d,s,hds,hm,rfl⟩
    · rfl
    · have hv₁ := (valid_iff_expand _ _ _).mpr ht₁
      have hh : t₁.pairs=(d,c)::t₂.pairs := by simpa [joinT,unmatched] using he
      exact False.elim (hc (right_pair_mem hv₁ (d,c) (by rw [hh]; simp)))
  · rcases (insertT_spec _ _ _).mp ha₂ with rfl | ⟨q,e,t,hds',hm',rfl⟩
    · have hv₂ := (valid_iff_expand _ _ _).mpr ht₂
      have hh : t₂.pairs=(d,c)::t₁.pairs := by simpa [joinT,unmatched] using he.symm
      exact False.elim (hc (right_pair_mem hv₂ (d,c) (by rw [hh]; simp)))
    · have hh : (d,c)::t₁.pairs=(e,c)::t₂.pairs := by simpa [joinT] using he
      have hde : d=e := congrArg (fun x : Tag×Tag => x.1) (List.cons.inj hh).1
      subst e
      have hp := nodup_split p s d (hds ▸ hd)
      have hq := nodup_split q t d (hds' ▸ hd)
      obtain ⟨rfl,rfl⟩ := split_unique d p q s t hp.1 hq.1 (hds.symm.trans hds')
      rfl

theorem pairwise_of_nodup_mem {α : Type*} (R : α → α → Prop) (l : List α)
    (hd : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b) :
    l.Pairwise R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih hd.of_cons (fun b hb c hc hne => h b (by simp [hb]) c (by simp [hc]) hne)⟩
    intro b hb
    exact h a (by simp) b (by simp [hb]) (fun he => (List.nodup_cons.mp hd).1 (he ▸ hb))

theorem expandT_nodup (ds cs : List Tag) (hd : ds.Nodup) (hc : cs.Nodup) :
    (expandT ds cs).Nodup := by
  induction cs generalizing ds with
  | nil => simp [expandT]
  | cons c cs ih =>
    rw [expandT,List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro a ha
      have hr := insert_residual c ds a hd ha
      exact (ih a.ds hr.1 hc.of_cons).map (joinT_inj a hr.2)
    · apply pairwise_of_nodup_mem _ _ (insertT_nodup c ds hd)
      intro a₁ ha₁ a₂ ha₂ hne x hx₁ hx₂
      obtain ⟨t₁,ht₁,rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨t₂,ht₂,he⟩ := List.mem_map.mp hx₂
      exact hne (first_choice_unique hd (List.nodup_cons.mp hc).1 ha₁ ha₂ ht₁ ht₂ he.symm)



end TaggedWick

namespace TaggedWick

theorem movePairsOverPrefix (pre : List Tag) (ps : List (Tag × Tag)) (xs : List Tag) :
    SignedPerm 1 (pre++flattenPairs ps++xs) (flattenPairs ps++pre++xs) := by
  induction pre with
  | nil => simp; exact .refl _
  | cons a pre ih =>
    have h1 := ih.prefix [a]
    have h2 := moveOneOverPairs a ps (pre++xs)
    simpa [List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)

theorem full_normal_crossing_sign (c₁ d₁ c₂ d₂ : List Tag) (b : TBranch)
    (h : Valid d₁ c₂ b) :
    SignedPerm b.sgn (c₁++d₁++c₂++d₂)
      (flattenPairs b.pairs++c₁++b.cs++b.ds++d₂) := by
  have h1 := ((valid_signed h).prefix c₁).suffix d₂
  have h2 := movePairsOverPrefix c₁ b.pairs (b.cs++b.ds++d₂)
  have hh := h1.trans (by simpa [List.append_assoc] using h2)
  simpa [List.append_assoc] using hh

theorem source_to_normal_crossing_sign (P : Tag → Bool) (xs ys : List Tag) (b : TBranch)
    (h : Valid (xs.filter (fun x => !P x)) (ys.filter P) b) :
    SignedPerm (((-1)^(normalInv P xs + normalInv P ys))*b.sgn)
      (xs++ys)
      (flattenPairs b.pairs++xs.filter P++b.cs++b.ds++ys.filter (fun x => !P x)) := by
  have h1 := normalT_blocks_signed P xs ys
  have h2 := full_normal_crossing_sign (xs.filter P) (xs.filter fun x => !P x)
    (ys.filter P) (ys.filter fun x => !P x) b h
  simpa [List.append_assoc] using h1.trans (by simpa [normalT,List.append_assoc] using h2)



end TaggedWick

namespace CrossingRaw
open ShiftedWick
open scoped BigOperators

def pref (ts : List (Nat × Op)) : Int :=
  (-1)^inversionCount (ts.map Prod.snd) * (ts.map fun t => gbinom t.2 t.1).prod

def normalOps (ts : List (Nat × Op)) := normal (ts.map Prod.snd)
def fieldPow (ts : List (Nat × Op)) : Int := (ts.map fun t => CrossingMatching.leftExp t.1 t.2).sum

theorem term_pref (ts : List (Nat × Op)) (α β : State) :
    termCoeff α β ts = pref ts * wordCoeff (normalOps ts) α β := by
  unfold termCoeff pref wordCoeff normalOps
  split <;> simp_all

theorem fieldPow_twice (ts : List (Nat × Op)) :
    2*fieldPow ts = (ts.map fun t => delta t.2-(2*(t.1:Int)+1)).sum := by
  induction ts with
  | nil => simp [fieldPow]
  | cons t ts ih =>
    obtain ⟨i,o⟩ := t
    cases o <;> simp only [fieldPow,List.map_cons,List.sum_cons,CrossingMatching.leftExp,delta] at ih ⊢ <;> omega

theorem fieldPow_grade (U I α β : State) (ts : List (Nat × Op))
    (ht : ts ∈ choices U U (I.sort (·≤·))) (hn : termCoeff α β ts ≠ 0) :
    2*fieldPow ts = exponentTwice I α β := by
  rw [fieldPow_twice]
  exact (bounded_term_exponent U I α β ts ht hn).1

theorem term_comp_witness (t r : List (Nat × Op)) (α β : State) :
    termCoeff α (run (normalOps r) β).2 t *
      termCoeff (run (normalOps r) β).2 β r =
    pref t * pref r * wordCoeff (normalOps t ++ normalOps r) α β := by
  rw [term_pref,term_pref]
  unfold wordCoeff
  rw [run_append]
  simp only [if_true]
  split <;> ring

theorem term_comp_off (t r : List (Nat × Op)) (α β σ : State)
    (h : σ ≠ (run (normalOps r) β).2) :
    termCoeff α σ t * termCoeff σ β r = 0 := by
  rw [term_pref r]
  simp [wordCoeff,h]

theorem termPlus_sum (U I α β : State) (t r : List (Nat × Op))
    (ht : t ∈ choices U U (I.sort (·≤·))) (a B : Nat) (s : Int)
    (hB : (W α:Int) - (W I:Int)+2*((a:Int)+s+1) ≤ B) :
    (∑ σ ∈ States B, if (W σ:Int) = W α-(W I:Int)+2*((a:Int)+s+1)
      then termCoeff α σ t * termCoeff σ β r else 0) =
    if fieldPow t = -((a:Int)+s+1) then
      pref t * pref r * wordCoeff (normalOps t ++ normalOps r) α β else 0 := by
  classical
  let σ := (run (normalOps r) β).2
  have hcomp := term_comp_witness t r α β
  have haxis : termCoeff α σ t * termCoeff σ β r ≠ 0 →
      ((W σ:Int)=W α-(W I:Int)+2*((a:Int)+s+1) ↔ fieldPow t= -((a:Int)+s+1)) := by
    intro hp
    have hg := fieldPow_grade U I α σ t ht (mul_ne_zero_iff.mp hp).1
    unfold exponentTwice at hg
    omega
  rw [Finset.sum_eq_single σ]
  · by_cases hn : termCoeff α σ t * termCoeff σ β r = 0
    · have hz : pref t * pref r * wordCoeff (normalOps t ++ normalOps r) α β=0 := by rw [← hcomp]; exact hn
      simp [hn,hz]
    · by_cases h : fieldPow t = -((a:Int)+s+1)
      · rw [if_pos ((haxis hn).mpr h),if_pos h,hcomp]
      · rw [if_neg (fun he => h ((haxis hn).mp he)),if_neg h]
  · intro b hb hne
    rw [term_comp_off _ _ _ _ _ hne]
    split <;> rfl
  · intro hn
    split
    next heq => exact False.elim (hn ((mem_States σ B).mpr (by omega)))
    next => rfl

theorem termMinus_sum (U I α β : State) (t r : List (Nat × Op))
    (ht : t ∈ choices U U (I.sort (·≤·))) (a B : Nat) (s : Int)
    (hB : (W β:Int) + (W I:Int)-2*((a:Int)+s+1) ≤ B) :
    (∑ σ ∈ States B, if (W σ:Int) = W β+(W I:Int)-2*((a:Int)+s+1)
      then termCoeff α σ r * termCoeff σ β t else 0) =
    if fieldPow t = -((a:Int)+s+1) then
      pref r * pref t * wordCoeff (normalOps r ++ normalOps t) α β else 0 := by
  classical
  let σ := (run (normalOps t) β).2
  have hcomp := term_comp_witness r t α β
  have haxis : termCoeff α σ r * termCoeff σ β t ≠ 0 →
      ((W σ:Int)=W β+(W I:Int)-2*((a:Int)+s+1) ↔ fieldPow t= -((a:Int)+s+1)) := by
    intro hp
    have hg := fieldPow_grade U I σ β t ht (mul_ne_zero_iff.mp hp).2
    unfold exponentTwice at hg
    omega
  rw [Finset.sum_eq_single σ]
  · by_cases hn : termCoeff α σ r * termCoeff σ β t = 0
    · have hz : pref r * pref t * wordCoeff (normalOps r ++ normalOps t) α β=0 := by rw [← hcomp]; exact hn
      simp [hn,hz]
    · by_cases h : fieldPow t = -((a:Int)+s+1)
      · rw [if_pos ((haxis hn).mpr h),if_pos h,hcomp]
      · rw [if_neg (fun he => h ((haxis hn).mp he)),if_neg h]
  · intro b hb hne
    rw [term_comp_off _ _ _ _ _ hne]
    split <;> rfl
  · intro hn
    split
    next heq => exact False.elim (hn ((mem_States σ B).mpr (by omega)))
    next => rfl



end CrossingRaw

namespace CrossingRaw
open ShiftedWick CrossingMatching
open scoped BigOperators
abbrev Assign (U I : State) := Fin (I.sort (·≤·)).length → Choice U
def fields (U I : State) (f : Assign U I) := listAssignment U (I.sort (·≤·)) f

theorem fields_mem (U I : State) (f : Assign U I) :
    fields U I f ∈ choices U U (I.sort (·≤·)) :=
  (listAssignment_mem U _ _).2 ⟨f,rfl⟩

theorem boundedV_assign (U I α β : State) :
    boundedV U I α β = ∑ f : Assign U I, termCoeff α β (fields U I f) := by
  exact choices_sum_reindex U _ _

theorem if_double_sum {A B : Type*} [Fintype A] [Fintype B] (p : Prop) [Decidable p] (F : A → B → Int) :
    (if p then ∑ a, ∑ b, F a b else 0) = ∑ a, ∑ b, if p then F a b else 0 := by
  by_cases h : p <;> simp [h]

theorem coeffPlus_assign {U I J α β : State} {a B : Nat} {s : Int}
    (ha : α⊆U) (hb : β⊆U) (hU : ∀ σ∈States B, σ⊆U)
    (hB : (W α:Int) - (W I:Int)+2*((a:Int)+s+1) ≤ B) :
    coefficientPlus I J α β a s B =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U I f) * pref (fields U J g) *
          wordCoeff (normalOps (fields U I f) ++ normalOps (fields U J g)) α β else 0 := by
  classical
  rw [coeffPlus_bounded ha hb hU]
  simp_rw [boundedV_assign,Finset.sum_mul,Finset.mul_sum,if_double_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  exact termPlus_sum U I α β _ _ (fields_mem U I f) a B s hB

theorem coeffMinus_assign {U I J α β : State} {a B : Nat} {s : Int}
    (ha : α⊆U) (hb : β⊆U) (hU : ∀ σ∈States B, σ⊆U)
    (hB : (W β:Int) + (W I:Int)-2*((a:Int)+s+1) ≤ B) :
    coefficientMinus I J α β a s B =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U J g) * pref (fields U I f) *
          wordCoeff (normalOps (fields U J g) ++ normalOps (fields U I f)) α β else 0 := by
  classical
  rw [coeffMinus_bounded ha hb hU]
  simp_rw [boundedV_assign,Finset.sum_mul,Finset.mul_sum,if_double_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext g
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  exact termMinus_sum U I α β _ _ (fields_mem U I f) a B s hB



end CrossingRaw

namespace CrossingRaw
open ShiftedWick CrossingMatching TaggedWick
open scoped BigOperators

def creates {U I : State} (off : Nat) (f : Assign U I) : List Tag :=
  (((List.finRange (I.sort (·≤·)).length).filter (fun p => (f p).1)).map
    fun p => (off+p.val,(f p).2.val))

def deletes {U I : State} (off : Nat) (f : Assign U I) : List Tag :=
  (((List.finRange (I.sort (·≤·)).length).filter (fun p => !(f p).1)).map
    fun p => (off+p.val,(f p).2.val))

theorem create_project {U I : State} (off : Nat) (f : Assign U I) :
    ((creates off f).map Prod.snd).map Op.create =
      ((fields U I f).map Prod.snd).filter isCreate := by
  unfold creates fields listAssignment
  rw [List.ofFn_eq_map]
  simp only [List.map_map,List.filter_map,Function.comp_def]
  have hP : (fun p => isCreate (op (f p))) = fun p => (f p).1 := by
    funext p
    cases h : (f p).1 <;> simp [op,h,isCreate]
  rw [hP]
  apply List.map_congr_left
  intro p hp
  have h := (List.mem_filter.mp hp).2
  simp [op,h]

theorem delete_project {U I : State} (off : Nat) (f : Assign U I) :
    ((deletes off f).map Prod.snd).map Op.delete =
      ((fields U I f).map Prod.snd).filter (fun o => !isCreate o) := by
  unfold deletes fields listAssignment
  rw [List.ofFn_eq_map]
  simp only [List.map_map,List.filter_map,Function.comp_def]
  have hP : (fun p => !isCreate (op (f p))) = fun p => !(f p).1 := by
    funext p
    cases h : (f p).1 <;> simp [op,h,isCreate]
  rw [hP]
  apply List.map_congr_left
  intro p hp
  have h := (List.mem_filter.mp hp).2
  have hh : (f p).1=false := by cases hb : (f p).1 <;> simp_all
  simp [op,hh]

theorem normalOps_tag {U I : State} (off : Nat) (f : Assign U I) :
    normalOps (fields U I f) =
      ((creates off f).map Prod.snd).map Op.create ++ ((deletes off f).map Prod.snd).map Op.delete := by
  rw [create_project,delete_project]
  rfl

def branchValue (c d : List Tag) (b : TBranch) (α β : State) : Int :=
  b.sgn * wordCoeff (((c++b.cs).map Prod.snd).map Op.create ++
    ((b.ds++d).map Prod.snd).map Op.delete) α β

def taggedExpansion {U I J : State} (offI offJ : Nat) (f : Assign U I) (g : Assign U J)
    (α β : State) : Int :=
  ((expandT (deletes offI f) (creates offJ g)).map
    (fun b => branchValue (creates offI f) (deletes offJ g) b α β)).sum

theorem wordCoeff_tagged {U I J : State} (offI offJ : Nat) (f : Assign U I) (g : Assign U J)
    (α β : State) :
    wordCoeff (normalOps (fields U I f) ++ normalOps (fields U J g)) α β =
      taggedExpansion offI offJ f g α β := by
  rw [normalOps_tag offI f,normalOps_tag offJ g]
  simp only [← List.append_assoc]
  rw [expanded_coeff]
  rw [← project_expand]
  simp [taggedExpansion,branchValue,List.map_map,project,Function.comp_def,List.map_append]

theorem coeffPlus_tagged {U I J α β : State} {a B : Nat} {s : Int}
    (ha : α⊆U) (hb : β⊆U) (hU : ∀ σ∈States B, σ⊆U)
    (hB : (W α:Int) - (W I:Int)+2*((a:Int)+s+1) ≤ B) :
    coefficientPlus I J α β a s B =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U I f) * pref (fields U J g) *
          taggedExpansion 0 (I.sort (·≤·)).length f g α β else 0 := by
  rw [coeffPlus_assign ha hb hU hB]
  simp_rw [wordCoeff_tagged 0 (I.sort (·≤·)).length]

theorem coeffMinus_tagged {U I J α β : State} {a B : Nat} {s : Int}
    (ha : α⊆U) (hb : β⊆U) (hU : ∀ σ∈States B, σ⊆U)
    (hB : (W β:Int) + (W I:Int)-2*((a:Int)+s+1) ≤ B) :
    coefficientMinus I J α β a s B =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U J g) * pref (fields U I f) *
          taggedExpansion (I.sort (·≤·)).length 0 g f α β else 0 := by
  rw [coeffMinus_assign ha hb hU hB]
  simp_rw [wordCoeff_tagged (I.sort (·≤·)).length 0]



end CrossingRaw

namespace CrossingRaw
open ShiftedWick CrossingMatching TaggedWick
open scoped BigOperators

theorem coeffPlus_tagged_source {I J α β : State} {a E H l M : Nat} {s : Int}
    (hα : W α≤E) (hβ : W β≤E) (hJ : W J≤H) (ha : a≤l)
    (hl : 2*l+2=W I+W J) (hM : E≤M)
    (hMp : Int.toNat ((E:Int)+H+2*s) ≤ M) :
    let U := Finset.range (M+1)
    coefficientPlus I J α β a s (Int.toNat ((E:Int)+H+2*s)) =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U I f) * pref (fields U J g) *
          taggedExpansion 0 (I.sort (·≤·)).length f g α β else 0 := by
  exact coeffPlus_tagged
    (states_subset_range ((mem_States α E).2 hα) hM)
    (states_subset_range ((mem_States β E).2 hβ) hM)
    (fun σ hσ => states_subset_range hσ hMp) (by omega)

theorem coeffMinus_tagged_source {I J α β : State} {a E H M : Nat} {s : Int}
    (hα : W α≤E) (hβ : W β≤E) (hI : W I≤H) (hM : E≤M)
    (hMm : Int.toNat ((E:Int)+H-2*s) ≤ M) :
    let U := Finset.range (M+1)
    coefficientMinus I J α β a s (Int.toNat ((E:Int)+H-2*s)) =
      ∑ f : Assign U I, ∑ g : Assign U J,
      if fieldPow (fields U I f) = -((a:Int)+s+1) then
        pref (fields U J g) * pref (fields U I f) *
          taggedExpansion (I.sort (·≤·)).length 0 g f α β else 0 := by
  exact coeffMinus_tagged
    (states_subset_range ((mem_States α E).2 hα) hM)
    (states_subset_range ((mem_States β E).2 hβ) hM)
    (fun σ hσ => states_subset_range hσ hMm) (by omega)



end CrossingRaw

namespace CrossingRaw
open ShiftedWick CrossingMatching TaggedWick
theorem creates_mem {U I : State} (off : Nat) (f : Assign U I) (t : Tag) :
    t ∈ creates off f ↔ ∃ p : Fin (I.sort (·≤·)).length, (f p).1=true ∧
      t=(off+p.val,(f p).2.val) := by
  simp only [creates,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  exact exists_congr fun p => and_congr_right fun _ => eq_comm

theorem deletes_mem {U I : State} (off : Nat) (f : Assign U I) (t : Tag) :
    t ∈ deletes off f ↔ ∃ p : Fin (I.sort (·≤·)).length, (f p).1=false ∧
      t=(off+p.val,(f p).2.val) := by
  simp only [deletes,List.mem_map,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true]
  apply exists_congr
  intro p
  cases h : (f p).1 <;> simp [h,eq_comm]
theorem creates_positions_nodup {U I : State} (off : Nat) (f : Assign U I) :
    ((creates off f).map Prod.fst).Nodup := by
  unfold creates
  rw [List.map_map]
  apply List.Nodup.map
  · intro a b h
    apply Fin.ext
    simpa [Function.comp_def] using h
  · exact List.Nodup.filter _ (List.nodup_finRange _)

theorem deletes_positions_nodup {U I : State} (off : Nat) (f : Assign U I) :
    ((deletes off f).map Prod.fst).Nodup := by
  unfold deletes
  rw [List.map_map]
  apply List.Nodup.map
  · intro a b h
    apply Fin.ext
    simpa [Function.comp_def] using h
  · exact List.Nodup.filter _ (List.nodup_finRange _)





end CrossingRaw

namespace GlobalWick
open TaggedWick

def Compatible (ds cs : List Tag) (ps : List (Tag × Tag)) : Prop :=
  (ps.map Prod.fst).Nodup ∧
    (∀ p ∈ ps, p.1 ∈ ds) ∧
    List.Sublist (ps.map Prod.snd) cs ∧
    (∀ p ∈ ps, p.1.2 = p.2.2)

theorem left_pair_mem {ds cs b} (hv : Valid ds cs b) (p : Tag×Tag)
    (hp : p ∈ b.pairs) : p.1 ∈ ds := by
  have h := (valid_partition hv).1
  have hmem : p.1 ∈ b.pairs.map Prod.fst := List.mem_map.mpr ⟨p,hp,rfl⟩
  change p.1 ∈ ((b.pairs.map Prod.fst : List Tag) : Multiset Tag) at hmem
  have h' : p.1 ∈ (b.ds : Multiset Tag) +
      ((b.pairs.map Prod.fst : List Tag) : Multiset Tag) :=
    Multiset.mem_add.mpr (Or.inr hmem)
  rw [h] at h'
  exact h'

theorem valid_compatible {ds cs b} (h : Valid ds cs b) (hd : ds.Nodup) :
    Compatible ds cs b.pairs := by
  induction h with
  | empty ds => simp [Compatible]
  | @skip ds cs b c h ih =>
    obtain ⟨hn,hm,hs,hmode⟩ := ih hd
    exact ⟨hn,hm,hs.cons _,hmode⟩
  | @pair pre suf cs b d c hm h ih =>
    have hd' := (nodup_split pre suf d hd)
    obtain ⟨hn,hmem,hsub,hmode⟩ := ih hd'.2
    have hnd : d ∉ b.pairs.map Prod.fst := by
      intro hh
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hh
      have hdmem := hmem p hp
      rw [he] at hdmem
      rcases List.mem_append.mp hdmem with hpre|hsuf
      · exact hd'.1 hpre
      · have htail := hd.of_append_right
        exact (List.nodup_cons.mp (show (d::suf).Nodup from htail)).1 hsuf
    refine ⟨?_,?_,?_,?_⟩
    · exact List.nodup_cons.mpr ⟨hnd,hn⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp
      · rcases List.mem_append.mp (hmem p hp) with hh|hh <;> simp [hh]
    · exact hsub.cons_cons _
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hm
      · exact hmode _ hp

theorem compatible_exists (ds cs : List Tag) (ps : List (Tag×Tag))
    (hd : ds.Nodup) (h : Compatible ds cs ps) : ∃ b, Valid ds cs b ∧ b.pairs=ps := by
  induction cs generalizing ds ps with
  | nil =>
    cases ps with
    | nil => exact ⟨_,Valid.empty ds,rfl⟩
    | cons p ps => simp [Compatible] at h
  | cons c cs ih =>
    cases ps with
    | nil =>
      obtain ⟨b,hb,he⟩ := ih ds [] hd (by simp [Compatible])
      exact ⟨_,Valid.skip c hb,he⟩
    | cons p ps =>
      obtain ⟨hn,hmem,hs,hm⟩ := h
      simp only [List.map_cons,List.cons_sublist_cons'] at hs
      rcases hs with hs|⟨he,hs⟩
      · obtain ⟨b,hb,hps⟩ := ih ds (p::ps) hd ⟨hn,hmem,hs,hm⟩
        exact ⟨_,Valid.skip c hb,hps⟩
      · have hp : p.1 ∈ ds := hmem p (by simp)
        obtain ⟨pre,suf,rfl⟩ := List.mem_iff_append.mp hp
        have hd' := nodup_split pre suf p.1 hd
        have hn' := List.nodup_cons.mp hn
        have hmem' : ∀ q ∈ ps, q.1 ∈ pre++suf := by
          intro q hq
          have hh := hmem q (by simp [hq])
          have hne : q.1 ≠ p.1 := by
            intro hqeq
            exact hn'.1 (List.mem_map.mpr ⟨q,hq,hqeq⟩)
          rcases List.mem_append.mp hh with hh|hh
          · exact List.mem_append_left _ hh
          · exact List.mem_append_right _ ((List.mem_cons.mp hh).resolve_left hne)
        have hm' : ∀ q ∈ ps, q.1.2=q.2.2 := fun q hq => hm q (by simp [hq])
        obtain ⟨b,hb,hps⟩ := ih (pre++suf) ps hd'.2 ⟨hn'.2,hmem',hs,hm'⟩
        have hmc := hm p (by simp)
        rw [he] at hmc
        refine ⟨_,Valid.pair p.1 c hmc hb,?_⟩
        change (p.1,c)::b.pairs=p::ps
        rw [hps,← he]

theorem compatible_iff_existsUnique (ds cs : List Tag) (ps : List (Tag×Tag))
    (hd : ds.Nodup) (hc : cs.Nodup) :
    Compatible ds cs ps ↔ ∃! b, b ∈ expandT ds cs ∧ b.pairs=ps := by
  constructor
  · intro h
    obtain ⟨b,hb,hps⟩ := compatible_exists ds cs ps hd h
    refine ⟨b,⟨(valid_iff_expand _ _ _).mp hb,hps⟩,?_⟩
    intro c hc'
    exact valid_pair_unique ds cs c b hd hc ((valid_iff_expand _ _ _).mpr hc'.1)
      hb (hc'.2.trans hps.symm)
  · rintro ⟨b,⟨hb,rfl⟩,_⟩
    exact valid_compatible ((valid_iff_expand _ _ _).mpr hb) hd



end GlobalWick

namespace GlobalWick
open TaggedWick

def SetMatching (ds cs : List Tag) (M : Finset (Tag×Tag)) : Prop :=
  (∀ p ∈ M, p.1 ∈ ds ∧ p.2 ∈ cs ∧ p.1.2=p.2.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.1=q.1 → p=q) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)

noncomputable def pick (M : Finset (Tag×Tag)) (c : Tag) : Option (Tag×Tag) :=
  if h : ∃ p ∈ M, p.2=c then some (Classical.choose h) else none

noncomputable def canonical (M : Finset (Tag×Tag)) (cs : List Tag) : List (Tag×Tag) :=
  cs.filterMap (pick M)

theorem pick_spec (M : Finset (Tag×Tag))
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)
    (c : Tag) (p : Tag×Tag) :
    pick M c = some p ↔ p ∈ M ∧ p.2=c := by
  classical
  unfold pick
  split
  next h =>
    have h' := Classical.choose_spec h
    constructor
    · intro hh
      simp only [Option.some.injEq] at hh
      rwa [← hh]
    · rintro ⟨hp,he⟩
      exact congrArg some (hu _ h'.1 p hp (h'.2.trans he.symm))
  next h =>
    simp
    exact fun hp he => h ⟨p,hp,he⟩

theorem canonical_mem (M : Finset (Tag×Tag))
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)
    (cs : List Tag) (p : Tag×Tag) :
    p ∈ canonical M cs ↔ p ∈ M ∧ p.2 ∈ cs := by
  simp only [canonical,List.mem_filterMap,pick_spec M hu]
  constructor
  · rintro ⟨c,hc,hp,he⟩
    exact ⟨hp,he.symm ▸ hc⟩
  · rintro ⟨hp,hc⟩
    exact ⟨p.2,hc,hp,rfl⟩

theorem canonical_sublist (M : Finset (Tag×Tag))
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q) (cs : List Tag) :
    List.Sublist ((canonical M cs).map Prod.snd) cs := by
  induction cs with
  | nil => simp [canonical]
  | cons c cs ih =>
    cases h : pick M c with
    | none =>
      simpa [canonical,h] using ih.cons c
    | some p =>
      have hp := (pick_spec M hu c p).mp h
      simpa [canonical,h,hp.2] using ih.cons_cons c

theorem canonical_compatible (ds cs : List Tag) (M : Finset (Tag×Tag))
    (hM : SetMatching ds cs M) (hc : cs.Nodup) :
    Compatible ds cs (canonical M cs) := by
  obtain ⟨hM,hf,hs⟩ := hM
  have hsub := canonical_sublist M hs cs
  have hN : (canonical M cs).Nodup := by
    have hh := hsub.nodup hc
    exact List.Nodup.of_map _ hh
  refine ⟨?_,?_,hsub,?_⟩
  · apply List.Nodup.map_on ?_ hN
    intro p hp q hq he
    exact hf p ((canonical_mem M hs cs p).mp hp).1 q
      ((canonical_mem M hs cs q).mp hq).1 he
  · intro p hp
    exact (hM p ((canonical_mem M hs cs p).mp hp).1).1
  · intro p hp
    exact (hM p ((canonical_mem M hs cs p).mp hp).1).2.2

theorem canonical_toFinset (ds cs : List Tag) (M : Finset (Tag×Tag))
    (hM : SetMatching ds cs M) : (canonical M cs).toFinset = M := by
  classical
  ext p
  rw [List.mem_toFinset,canonical_mem M hM.2.2]
  exact ⟨And.left,fun h => ⟨h,(hM.1 p h).2.1⟩⟩

theorem compatible_toFinset (ds cs : List Tag) (ps : List (Tag×Tag))
    (h : Compatible ds cs ps) (hc : cs.Nodup) : SetMatching ds cs ps.toFinset := by
  classical
  obtain ⟨hn,hm,hs,hmode⟩ := h
  have hsN := hs.nodup hc
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [List.mem_toFinset] at hp
    exact ⟨hm p hp,hs.subset (List.mem_map.mpr ⟨p,hp,rfl⟩),hmode p hp⟩
  · intro p hp q hq he
    rw [List.mem_toFinset] at hp hq
    exact List.inj_on_of_nodup_map hn hp hq he
  · intro p hp q hq he
    rw [List.mem_toFinset] at hp hq
    exact List.inj_on_of_nodup_map hsN hp hq he




end GlobalWick

namespace GlobalWick
open TaggedWick

theorem canonical_unique (M : Finset (Tag×Tag))
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)
    (cs : List Tag) (ps : List (Tag×Tag)) (hc : cs.Nodup)
    (hsub : List.Sublist (ps.map Prod.snd) cs)
    (hmem : ∀ p, p ∈ ps ↔ p ∈ M ∧ p.2 ∈ cs) :
    canonical M cs = ps := by
  induction cs generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps => simp at hsub
  | cons c cs ih =>
    have hc0 := (List.nodup_cons.mp hc).1
    have hc1 := hc.of_cons
    cases ps with
    | nil =>
      have hpick : pick M c = none := by
        cases h : pick M c with
        | none => rfl
        | some p =>
          have hh := (pick_spec M hu c p).mp h
          have hz := (hmem p).mpr ⟨hh.1,by simp [hh.2]⟩
          simp at hz
      have htail : ∀ p, p ∈ ([] : List (Tag×Tag)) ↔ p ∈ M ∧ p.2 ∈ cs := by
        intro p
        constructor
        · simp
        · intro hp
          exact (hmem p).mpr ⟨hp.1,by simp [hp.2]⟩
      have hh := ih [] hc1 (by simp) htail
      simpa [canonical,hpick] using hh
    | cons p ps =>
      simp only [List.map_cons,List.cons_sublist_cons'] at hsub
      rcases hsub with hs|⟨he,hs⟩
      · have hpick : pick M c = none := by
          cases h : pick M c with
          | none => rfl
          | some q =>
            have hh := (pick_spec M hu c q).mp h
            have hq := (hmem q).mpr ⟨hh.1,by simp [hh.2]⟩
            have hq' := hs.subset (List.mem_map.mpr ⟨q,hq,rfl⟩)
            exact False.elim (hc0 (hh.2 ▸ hq'))
        have htail : ∀ p', p' ∈ p::ps ↔ p' ∈ M ∧ p'.2 ∈ cs := by
          intro p'
          constructor
          · intro hp'
            exact ⟨((hmem p').mp hp').1,hs.subset (List.mem_map.mpr ⟨p',hp',rfl⟩)⟩
          · intro hp'
            exact (hmem p').mpr ⟨hp'.1,by simp [hp'.2]⟩
        have hh := ih (p::ps) hc1 hs htail
        simpa [canonical,hpick] using hh
      · have hp : p ∈ M := ((hmem p).mp (by simp)).1
        have hpick := (pick_spec M hu c p).mpr ⟨hp,he⟩
        have htail : ∀ q, q ∈ ps ↔ q ∈ M ∧ q.2 ∈ cs := by
          intro q
          constructor
          · intro hq
            exact ⟨((hmem q).mp (by simp [hq])).1,
              hs.subset (List.mem_map.mpr ⟨q,hq,rfl⟩)⟩
          · intro hq
            have hh := (hmem q).mpr ⟨hq.1,by simp [hq.2]⟩
            rcases List.mem_cons.mp hh with rfl | hh
            · exact False.elim (hc0 (he ▸ hq.2))
            · exact hh
        have hh := ih ps hc1 hs htail
        change (List.filterMap (pick M) (c::cs)) = p::ps
        simp only [List.filterMap_cons,hpick]
        change p::canonical M cs = p::ps
        rw [hh]

theorem canonical_inverse (ds cs : List Tag) (ps : List (Tag×Tag))
    (h : Compatible ds cs ps) (hc : cs.Nodup) :
    canonical ps.toFinset cs = ps := by
  classical
  have hM := compatible_toFinset ds cs ps h hc
  apply canonical_unique _ hM.2.2 _ _ hc h.2.2.1
  intro p
  rw [List.mem_toFinset]
  exact ⟨fun hp => ⟨hp,h.2.2.1.subset (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩,And.left⟩

noncomputable def branchOf {ds cs : List Tag} (hd : ds.Nodup) (hc : cs.Nodup)
    (M : Finset (Tag×Tag)) (hM : SetMatching ds cs M) : TBranch :=
  Classical.choose ((compatible_iff_existsUnique ds cs _ hd hc).mp
    (canonical_compatible ds cs M hM hc)).exists

theorem branchOf_spec {ds cs : List Tag} (hd : ds.Nodup) (hc : cs.Nodup)
    (M : Finset (Tag×Tag)) (hM : SetMatching ds cs M) :
    branchOf hd hc M hM ∈ expandT ds cs ∧ (branchOf hd hc M hM).pairs=canonical M cs :=
  Classical.choose_spec ((compatible_iff_existsUnique ds cs _ hd hc).mp
    (canonical_compatible ds cs M hM hc)).exists

noncomputable def matchingEquiv (ds cs : List Tag) (hd : ds.Nodup) (hc : cs.Nodup) :
    {b : TBranch // b ∈ expandT ds cs} ≃ {M : Finset (Tag×Tag) // SetMatching ds cs M} where
  toFun b := ⟨b.val.pairs.toFinset,compatible_toFinset ds cs _ (valid_compatible
    ((valid_iff_expand _ _ _).mpr b.prop) hd) hc⟩
  invFun M := ⟨branchOf hd hc M.val M.prop,(branchOf_spec hd hc M.val M.prop).1⟩
  left_inv b := by
    apply Subtype.ext
    let hM := compatible_toFinset ds cs b.val.pairs (valid_compatible
      ((valid_iff_expand _ _ _).mpr b.prop) hd) hc
    have hs := branchOf_spec hd hc b.val.pairs.toFinset hM
    apply valid_pair_unique ds cs _ _ hd hc ((valid_iff_expand _ _ _).mpr hs.1)
      ((valid_iff_expand _ _ _).mpr b.prop)
    exact hs.2.trans (canonical_inverse ds cs _ (valid_compatible
      ((valid_iff_expand _ _ _).mpr b.prop) hd) hc)
  right_inv M := by
    apply Subtype.ext
    change (branchOf hd hc M.val M.prop).pairs.toFinset = M.val
    rw [(branchOf_spec hd hc M.val M.prop).2,canonical_toFinset ds cs M.val M.prop]



end GlobalWick

namespace GlobalWick
open TaggedWick

noncomputable def setMatches (ds cs : List Tag) : Finset (Finset (Tag×Tag)) :=
  by classical exact ((ds.toFinset ×ˢ cs.toFinset).powerset).filter (SetMatching ds cs)

theorem mem_setMatches (ds cs : List Tag) (M : Finset (Tag×Tag)) :
    M ∈ setMatches ds cs ↔ SetMatching ds cs M := by
  classical
  simp only [setMatches,Finset.mem_filter,Finset.mem_powerset,and_iff_right_iff_imp]
  intro h p hp
  exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (h.1 p hp).1,
    List.mem_toFinset.mpr (h.1 p hp).2.1⟩

noncomputable def finiteMatchingEquiv (ds cs : List Tag) (hd : ds.Nodup) (hc : cs.Nodup) :
    {b : TBranch // b ∈ (expandT ds cs).toFinset} ≃
    {M : Finset (Tag×Tag) // M ∈ setMatches ds cs} :=
  (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset)).trans
    ((matchingEquiv ds cs hd hc).trans
      (Equiv.subtypeEquivRight (fun M => (mem_setMatches ds cs M).symm)))

theorem matching_sum (ds cs : List Tag) (hd : ds.Nodup) (hc : cs.Nodup)
    (F : Finset (Tag×Tag) → Int) :
    ((expandT ds cs).map (fun b => F b.pairs.toFinset)).sum =
      ∑ M ∈ setMatches ds cs, F M := by
  classical
  rw [← List.sum_toFinset _ (expandT_nodup ds cs hd hc)]
  refine Finset.sum_bij (fun b _ => b.pairs.toFinset) ?_ ?_ ?_ ?_
  · intro b hb
    exact (mem_setMatches _ _ _).mpr (compatible_toFinset ds cs _
      (valid_compatible ((valid_iff_expand _ _ _).mpr (List.mem_toFinset.mp hb)) hd) hc)
  · intro b₁ hb₁ b₂ hb₂ he
    have h₁ := (valid_iff_expand _ _ _).mpr (List.mem_toFinset.mp hb₁)
    have h₂ := (valid_iff_expand _ _ _).mpr (List.mem_toFinset.mp hb₂)
    apply valid_pair_unique ds cs _ _ hd hc h₁ h₂
    rw [← canonical_inverse ds cs _ (valid_compatible h₁ hd) hc,
      ← canonical_inverse ds cs _ (valid_compatible h₂ hd) hc,he]
  · intro M hM
    have hM' := (mem_setMatches _ _ _).mp hM
    have hs := branchOf_spec hd hc M hM'
    exact ⟨branchOf hd hc M hM',List.mem_toFinset.mpr hs.1,
      (congrArg List.toFinset hs.2).trans (canonical_toFinset ds cs M hM')⟩
  · intro b hb
    rfl

end GlobalWick

namespace GlobalWick
open TaggedWick

abbrev GlobalMatching (n m : Nat) := Finset (Fin n × Fin m)

def GlobalValid {n m : Nat} (M : GlobalMatching n m) : Prop :=
  (∀ p ∈ M, ∀ q ∈ M, p.1=q.1 → p=q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)

abbrev Assignment (n m : Nat) := Fin (n+m) → Bool × Nat

def tagLeft {n m : Nat} (f : Assignment n m) (i : Fin n) : Tag :=
  (i.val,(f (Fin.castAdd m i)).2)

def tagRight {n m : Nat} (f : Assignment n m) (j : Fin m) : Tag :=
  (n+j.val,(f (Fin.natAdd n j)).2)

def leftTagEmb {n m : Nat} (f : Assignment n m) : Fin n ↪ Tag :=
  ⟨tagLeft f,fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩

def rightTagEmb {n m : Nat} (f : Assignment n m) : Fin m ↪ Tag :=
  ⟨tagRight f,fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Prod.fst h))⟩

def pairEmb {n m : Nat} (f : Assignment n m) : (Fin n × Fin m) ↪ (Tag×Tag) :=
  (leftTagEmb f).prodMap (rightTagEmb f)

def eligibleLeft {n m : Nat} (f : Assignment n m) (i : Fin n) : Bool :=
  !(f (Fin.castAdd m i)).1

def eligibleRight {n m : Nat} (f : Assignment n m) (j : Fin m) : Bool :=
  (f (Fin.natAdd n j)).1

def dsOf {n m : Nat} (f : Assignment n m) : List Tag :=
  ((List.ofFn (fun i : Fin n => i)).filter (eligibleLeft f)).map (tagLeft f)

def csOf {n m : Nat} (f : Assignment n m) : List Tag :=
  ((List.ofFn (fun j : Fin m => j)).filter (eligibleRight f)).map (tagRight f)

theorem dsOf_mem {n m : Nat} (f : Assignment n m) (x : Tag) :
    x ∈ dsOf f ↔ ∃ i : Fin n, eligibleLeft f i=true ∧ tagLeft f i=x := by
  simp [dsOf, List.mem_map,List.mem_filter,List.mem_ofFn]

theorem csOf_mem {n m : Nat} (f : Assignment n m) (x : Tag) :
    x ∈ csOf f ↔ ∃ j : Fin m, eligibleRight f j=true ∧ tagRight f j=x := by
  simp [csOf, List.mem_map,List.mem_filter,List.mem_ofFn]

theorem dsOf_nodup {n m : Nat} (f : Assignment n m) : (dsOf f).Nodup := by
  apply List.Nodup.map (leftTagEmb f).injective
  apply List.Nodup.filter
  exact List.nodup_ofFn.mpr Function.injective_id

theorem csOf_nodup {n m : Nat} (f : Assignment n m) : (csOf f).Nodup := by
  apply List.Nodup.map (rightTagEmb f).injective
  apply List.Nodup.filter
  exact List.nodup_ofFn.mpr Function.injective_id

def GlobalCompatible {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :=
  GlobalValid M ∧ ∀ p ∈ M,
    eligibleLeft f p.1=true ∧ eligibleRight f p.2=true ∧
      (tagLeft f p.1).2=(tagRight f p.2).2

theorem mapped_global {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    SetMatching (dsOf f) (csOf f) (M.map (pairEmb f)) ↔ GlobalCompatible f M := by
  classical
  constructor
  · rintro ⟨hm,hf,hs⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp q hq he
      apply (pairEmb f).injective
      exact hf _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩) _
        (Finset.mem_map.mpr ⟨q,hq,rfl⟩) (by change tagLeft f p.1 = tagLeft f q.1; rw [he])
    · intro p hp q hq he
      apply (pairEmb f).injective
      exact hs _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩) _
        (Finset.mem_map.mpr ⟨q,hq,rfl⟩) (by change tagRight f p.2 = tagRight f q.2; rw [he])
    · intro p hp
      have h := hm _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
      obtain ⟨i,hi,he⟩ := (dsOf_mem f _).mp h.1
      obtain ⟨j,hj,he'⟩ := (csOf_mem f _).mp h.2.1
      change tagLeft f i=tagLeft f p.1 at he
      change tagRight f j=tagRight f p.2 at he'
      have ei := (leftTagEmb f).injective he
      have ej := (rightTagEmb f).injective he'
      exact ⟨ei ▸ hi,ej ▸ hj,h.2.2⟩
  · rintro ⟨⟨hf,hs⟩,hm⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨hi,hj,he⟩ := hm q hq
      exact ⟨(dsOf_mem f _).mpr ⟨q.1,hi,rfl⟩,
        (csOf_mem f _).mpr ⟨q.2,hj,rfl⟩,he⟩
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg (pairEmb f) (hf i hi j hj ((leftTagEmb f).injective he))
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg (pairEmb f) (hs i hi j hj ((rightTagEmb f).injective he))

noncomputable def globalPreimage {n m : Nat} (f : Assignment n m)
    (R : Finset (Tag×Tag)) : GlobalMatching n m :=
  Finset.univ.filter fun p => pairEmb f p ∈ R

theorem globalPreimage_map {n m : Nat} (f : Assignment n m)
    (R : Finset (Tag×Tag)) (hR : SetMatching (dsOf f) (csOf f) R) :
    (globalPreimage f R).map (pairEmb f) = R := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    simpa [globalPreimage] using hq
  · intro hp
    obtain ⟨hi,hj,he⟩ := hR.1 p hp
    obtain ⟨i,hi,hei⟩ := (dsOf_mem f _).mp hi
    obtain ⟨j,hj,hej⟩ := (csOf_mem f _).mp hj
    have heq : pairEmb f (i,j) = p := Prod.ext hei hej
    exact Finset.mem_map.mpr ⟨(i,j),by simp [globalPreimage,heq,hp],heq⟩

theorem map_globalPreimage {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    globalPreimage f (M.map (pairEmb f)) = M := by
  classical
  ext p
  simp [globalPreimage]

noncomputable def positionsEquiv {n m : Nat} (f : Assignment n m) :
    {M : GlobalMatching n m // GlobalCompatible f M} ≃
      {R : Finset (Tag×Tag) // SetMatching (dsOf f) (csOf f) R} where
  toFun M := ⟨M.val.map (pairEmb f),(mapped_global f M.val).mpr M.prop⟩
  invFun R := ⟨globalPreimage f R.val,(mapped_global f _).mp
    (by rw [globalPreimage_map f R.val R.prop]; exact R.prop)⟩
  left_inv M := Subtype.ext (map_globalPreimage f M.val)
  right_inv R := Subtype.ext (globalPreimage_map f R.val R.prop)

noncomputable def globalMatchingEquiv {n m : Nat} (f : Assignment n m) :
    {b : TBranch // b ∈ expandT (dsOf f) (csOf f)} ≃
    {M : GlobalMatching n m // GlobalCompatible f M} :=
  (matchingEquiv _ _ (dsOf_nodup f) (csOf_nodup f)).trans (positionsEquiv f).symm



end GlobalWick

namespace GlobalWick
open TaggedWick

noncomputable def globalMatches {n m : Nat} (f : Assignment n m) :
    Finset (GlobalMatching n m) := by
  classical exact (Finset.univ : Finset (Fin n × Fin m)).powerset.filter (GlobalCompatible f)

theorem mem_globalMatches {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    M ∈ globalMatches f ↔ GlobalCompatible f M := by
  classical
  simp [globalMatches]

theorem global_sum {n m : Nat} (f : Assignment n m) (F : GlobalMatching n m → Int) :
    ((expandT (dsOf f) (csOf f)).map (fun b => F (globalPreimage f b.pairs.toFinset))).sum =
      ∑ M ∈ globalMatches f, F M := by
  classical
  rw [matching_sum _ _ (dsOf_nodup f) (csOf_nodup f) (fun R => F (globalPreimage f R))]
  refine Finset.sum_bij (fun R _ => globalPreimage f R) ?_ ?_ ?_ ?_
  · intro R hR
    have hR' := (mem_setMatches _ _ _).mp hR
    apply (mem_globalMatches _ _).mpr
    apply (mapped_global f _).mp
    rw [globalPreimage_map f R hR']
    exact hR'
  · intro R hR S hS heq
    have hR' := (mem_setMatches _ _ _).mp hR
    have hS' := (mem_setMatches _ _ _).mp hS
    rw [← globalPreimage_map f R hR',← globalPreimage_map f S hS',heq]
  · intro M hM
    have hm := (mem_globalMatches _ _).mp hM
    exact ⟨M.map (pairEmb f),(mem_setMatches _ _ _).mpr ((mapped_global f M).mpr hm),
      map_globalPreimage f M⟩
  · intro R hR
    rfl

def flipAssignment {n m : Nat} (f : Assignment n m) : Assignment n m :=
  fun i => (!(f i).1,(f i).2)

def OppositeCompatible {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :=
  GlobalValid M ∧ ∀ p ∈ M,
    (f (Fin.castAdd m p.1)).1=true ∧ (f (Fin.natAdd n p.2)).1=false ∧
      (tagLeft f p.1).2=(tagRight f p.2).2

theorem opposite_flip {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    GlobalCompatible (flipAssignment f) M ↔ OppositeCompatible f M := by
  simp [GlobalCompatible,OppositeCompatible,eligibleLeft,eligibleRight,flipAssignment,tagLeft,tagRight]




end GlobalWick

namespace GlobalWick
open TaggedWick

noncomputable def globalBranch {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) : TBranch :=
  ((globalMatchingEquiv f).symm ⟨M,h⟩).val

theorem globalBranch_inverse {n m : Nat} (f : Assignment n m)
    (b : TBranch) (hb : b ∈ expandT (dsOf f) (csOf f)) :
    ∃ h : GlobalCompatible f (globalPreimage f b.pairs.toFinset),
      globalBranch f (globalPreimage f b.pairs.toFinset) h = b := by
  let e := globalMatchingEquiv f
  have he : (e (⟨b,hb⟩ : {b // b ∈ expandT (dsOf f) (csOf f)})).val =
      globalPreimage f b.pairs.toFinset := rfl
  let h : GlobalCompatible f (globalPreimage f b.pairs.toFinset) :=
    (by rw [← he]; exact (e ⟨b,hb⟩).prop)
  refine ⟨h,?_⟩
  change (e.symm ⟨globalPreimage f b.pairs.toFinset,h⟩).val=b
  have h' : (⟨globalPreimage f b.pairs.toFinset,h⟩ :
    {M : GlobalMatching n m // GlobalCompatible f M}) = e ⟨b,hb⟩ :=
      Subtype.ext he.symm
  rw [h',Equiv.symm_apply_apply]

noncomputable def liftedBranchWeight {n m : Nat} (f : Assignment n m) (w : TBranch → Int)
    (M : GlobalMatching n m) : Int :=
  by classical exact if h : GlobalCompatible f M then w (globalBranch f M h) else 0

theorem global_branch_sum {n m : Nat} (f : Assignment n m) (w : TBranch→Int) :
    ((expandT (dsOf f) (csOf f)).map w).sum =
      ∑ M ∈ globalMatches f, liftedBranchWeight f w M := by
  classical
  rw [← global_sum f (liftedBranchWeight f w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨h,he⟩ := globalBranch_inverse f b hb
  simp [liftedBranchWeight,h,he]


end GlobalWick

namespace GlobalWick

def swappedAssignment {n m : Nat} (f : Assignment n m) : Assignment m n :=
  Fin.addCases (fun j : Fin m => f (Fin.natAdd n j))
    (fun i : Fin n => f (Fin.castAdd m i))

def swappedMatching {n m : Nat} (M : GlobalMatching n m) : GlobalMatching m n :=
  M.map (Equiv.prodComm (Fin n) (Fin m)).toEmbedding

theorem swapped_global {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    GlobalCompatible (swappedAssignment f) (swappedMatching M) ↔ OppositeCompatible f M := by
  classical
  constructor
  · rintro ⟨⟨hf,hs⟩,hm⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp q hq he
      have h := hs (p.2,p.1) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
        (q.2,q.1) (Finset.mem_map.mpr ⟨q,hq,rfl⟩) he
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp q hq he
      have h := hf (p.2,p.1) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
        (q.2,q.1) (Finset.mem_map.mpr ⟨q,hq,rfl⟩) he
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      have h := hm (p.2,p.1) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
      simp [eligibleLeft,eligibleRight,swappedAssignment,tagLeft,tagRight] at h
      exact ⟨h.2.1,h.1,h.2.2.symm⟩
  · rintro ⟨⟨hf,hs⟩,hm⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg _ (hs i hi j hj he)
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg _ (hf i hi j hj he)
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      have h := hm i hi
      simp [eligibleLeft,eligibleRight,swappedAssignment,tagLeft,tagRight]
      exact ⟨h.2.1,h.1,h.2.2.symm⟩


end GlobalWick

namespace TaggedWick

def posInv : List Tag → Nat
  | [] => 0
  | a::xs => posInv xs + (xs.filter (fun b => b.1 < a.1)).length

def posSign (xs : List Tag) : Int := (-1)^posInv xs

theorem filter_swap_length (P : Tag → Bool) (a b : Tag) (pre suf : List Tag) :
    ((pre++a::b::suf).filter P).length = ((pre++b::a::suf).filter P).length := by
  simp only [List.filter_append,List.length_append,List.filter_cons]
  cases ha : P a <;> cases hb : P b <;> simp [ha,hb] <;> omega

theorem posInv_adjacent (a b : Tag) (pre suf : List Tag) :
    posInv (pre++a::b::suf) + (if a.1 < b.1 then 1 else 0) =
    posInv (pre++b::a::suf) + (if b.1 < a.1 then 1 else 0) := by
  induction pre with
  | nil =>
    simp only [List.nil_append,posInv,List.filter_cons]
    by_cases h : a.1 < b.1 <;> by_cases h' : b.1 < a.1 <;> simp [h,h'] <;> omega
  | cons c pre ih =>
    simp only [List.cons_append,posInv]
    rw [filter_swap_length (fun d => d.1 < c.1) a b pre suf]
    omega

theorem posSign_adjacent (a b : Tag) (pre suf : List Tag) (h : a.1 ≠ b.1) :
    posSign (pre++b::a::suf) = - posSign (pre++a::b::suf) := by
  have hi := posInv_adjacent a b pre suf
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have h' : ¬ b.1 < a.1 := Nat.not_lt.mpr hlt.le
    simp [hlt,h'] at hi
    unfold posSign
    rw [← hi,pow_succ]
    ring
  · have h' : ¬ a.1 < b.1 := Nat.not_lt.mpr hgt.le
    simp [hgt,h'] at hi
    unfold posSign
    rw [hi,pow_succ]
    ring

theorem SignedPerm.perm_list {s xs ys} (h : SignedPerm s xs ys) : xs.Perm ys := by
  induction h with
  | refl xs => exact List.Perm.refl _
  | swap a b xs ys => exact (List.Perm.swap b a ys).append_left xs
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem adjacent_pos_ne (a b : Tag) (pre suf : List Tag)
    (h : ((pre++a::b::suf).map Prod.fst).Nodup) : a.1 ≠ b.1 := by
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_cons] at h
  exact fun he => h.2.1.1 (Or.inl he)

theorem SignedPerm.numeric {s xs ys} (h : SignedPerm s xs ys)
    (hn : (xs.map Prod.fst).Nodup) : posSign ys = s * posSign xs := by
  induction h with
  | refl xs => simp
  | swap a b pre suf =>
    rw [posSign_adjacent _ _ _ _ (adjacent_pos_ne _ _ _ _ hn)]
    ring
  | @trans s t xs ys zs h₁ h₂ ih₁ ih₂ =>
    have hy : (ys.map Prod.fst).Nodup := (h₁.perm_list.map Prod.fst).nodup_iff.mp hn
    rw [ih₂ hy,ih₁ hn]
    ring

theorem posSign_eq_one_of_sorted (xs : List Tag)
    (h : xs.Pairwise (fun a b => a.1 ≤ b.1)) : posSign xs = 1 := by
  have hzero : posInv xs = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨ha, hx⟩ := List.pairwise_cons.mp h
      have hf : xs.filter (fun b => b.1 < a.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [Nat.not_lt.mpr (ha b hb)]
      simp [posInv, hf, ih hx]
  simp [posSign,hzero]

/-- Full numerical sign of concrete branch including both input normal-order factors. -/
theorem concrete_crossing_numeric (P : Tag → Bool) (xs ys : List Tag) (b : TBranch)
    (h : Valid (xs.filter (fun x => !P x)) (ys.filter P) b)
    (hn : ((xs++ys).map Prod.fst).Nodup)
    (hs : (xs++ys).Pairwise (fun a b => a.1 ≤ b.1)) :
    posSign (flattenPairs b.pairs++xs.filter P++b.cs++b.ds++ys.filter (fun x => !P x)) =
      (-1 : Int)^(normalInv P xs+normalInv P ys)*b.sgn := by
  rw [(source_to_normal_crossing_sign P xs ys b h).numeric hn,posSign_eq_one_of_sorted _ hs,mul_one]



end TaggedWick

namespace ShiftedWick
theorem car_create (i j : Nat) :
    act (.create i) * act (.create j) + act (.create j) * act (.create i) = 0 := by
  apply Finsupp.lhom_ext
  intro β v
  ext α
  change ((act (.create i) * act (.create j)) (Finsupp.single β v)) α +
    ((act (.create j) * act (.create i)) (Finsupp.single β v)) α = 0
  rw [two_apply,two_apply,← add_mul]
  by_cases h : i=j
  · subst j; rw [create_self_zero]; simp
  · rw [create_distinct i j h]; simp

theorem car_delete (i j : Nat) :
    act (.delete i) * act (.delete j) + act (.delete j) * act (.delete i) = 0 := by
  apply Finsupp.lhom_ext
  intro β v
  ext α
  change ((act (.delete i) * act (.delete j)) (Finsupp.single β v)) α +
    ((act (.delete j) * act (.delete i)) (Finsupp.single β v)) α = 0
  rw [two_apply,two_apply,← add_mul]
  by_cases h : i=j
  · subst j; rw [delete_self_zero]; simp
  · rw [delete_distinct i j h]; simp
end ShiftedWick

namespace TaggedWick
open ShiftedWick

def normalOps (P : Tag → Bool) (xs : List Tag) : List Op :=
  (xs.filter P).map (fun x => Op.create x.2) ++
    (xs.filter (fun x => !P x)).map (fun x => Op.delete x.2)

noncomputable def signedNormalEval (P : Tag → Bool) (xs : List Tag) : EndFock :=
  ((-1 : Int)^normalInv P xs) • evalWord (normalOps P xs)

theorem normalInv_adjacent (P : Tag → Bool) (a b : Tag) (pre suf : List Tag) :
    normalInv P (pre++a::b::suf) + (if P a && !P b then 1 else 0) =
    normalInv P (pre++b::a::suf) + (if P b && !P a then 1 else 0) := by
  induction pre with
  | nil =>
    simp only [List.nil_append,normalInv,List.filter_cons]
    cases ha : P a <;> cases hb : P b <;> simp [ha,hb] <;> omega
  | cons c pre ih =>
    simp only [List.cons_append,normalInv]
    rw [filter_swap_length P a b pre suf]
    omega

theorem evalWord_adjacent_same (pol : Bool) (i j : Nat) (pre suf : List Op) :
    evalWord (pre++(if pol then Op.create j else Op.delete j)::
      (if pol then Op.create i else Op.delete i)::suf) =
    - evalWord (pre++(if pol then Op.create i else Op.delete i)::
      (if pol then Op.create j else Op.delete j)::suf) := by
  rw [eval_append,eval_append]
  simp only [evalWord,← mul_assoc]
  have h : act (if pol then Op.create j else Op.delete j) *
      act (if pol then Op.create i else Op.delete i) =
      -(act (if pol then Op.create i else Op.delete i) *
      act (if pol then Op.create j else Op.delete j)) := by
    cases pol
    · simpa using eq_neg_of_add_eq_zero_left (car_delete j i)
    · simpa using eq_neg_of_add_eq_zero_left (car_create j i)
  simp only [mul_assoc]
  rw [← mul_assoc (act _) (act _),h,neg_mul,← mul_assoc, mul_neg]
  simp [mul_assoc]

theorem signedNormalEval_swap (P : Tag → Bool) (a b : Tag) (pre suf : List Tag) :
    signedNormalEval P (pre++b::a::suf) = - signedNormalEval P (pre++a::b::suf) := by
  have hi := normalInv_adjacent P a b pre suf
  cases ha : P a <;> cases hb : P b
  · simp [ha,hb] at hi
    unfold signedNormalEval
    rw [← hi]
    have hE := evalWord_adjacent_same false a.2 b.2
      ((pre.filter P).map (fun x => Op.create x.2) ++
       (suf.filter P).map (fun x => Op.create x.2) ++
       (pre.filter (fun x => !P x)).map (fun x => Op.delete x.2))
      ((suf.filter (fun x => !P x)).map (fun x => Op.delete x.2))
    have h : evalWord (normalOps P (pre++b::a::suf)) =
        -evalWord (normalOps P (pre++a::b::suf)) := by
      simpa [normalOps,List.filter_append,List.filter_cons,ha,hb,List.append_assoc] using hE
    rw [h,smul_neg]
  · simp [ha,hb] at hi
    unfold signedNormalEval
    rw [hi,pow_succ]
    have h : normalOps P (pre++b::a::suf) = normalOps P (pre++a::b::suf) := by
      simp [normalOps,List.filter_append,List.filter_cons,ha,hb]
    rw [h]
    simp [mul_smul]
  · simp [ha,hb] at hi
    unfold signedNormalEval
    rw [← hi,pow_succ]
    have h : normalOps P (pre++b::a::suf) = normalOps P (pre++a::b::suf) := by
      simp [normalOps,List.filter_append,List.filter_cons,ha,hb]
    rw [h,mul_smul]
    simp
  · simp [ha,hb] at hi
    unfold signedNormalEval
    rw [← hi]
    have hE := evalWord_adjacent_same true a.2 b.2
      ((pre.filter P).map (fun x => Op.create x.2))
      ((suf.filter P).map (fun x => Op.create x.2) ++
        (pre.filter (fun x => !P x)).map (fun x => Op.delete x.2) ++
        (suf.filter (fun x => !P x)).map (fun x => Op.delete x.2))
    have h : evalWord (normalOps P (pre++b::a::suf)) =
        -evalWord (normalOps P (pre++a::b::suf)) := by
      simpa [normalOps,List.filter_append,List.filter_cons,ha,hb,List.append_assoc] using hE
    rw [h,smul_neg]

theorem SignedPerm.normalEval {s xs ys} (h : SignedPerm s xs ys) (P : Tag → Bool) :
    signedNormalEval P ys = s • signedNormalEval P xs := by
  induction h with
  | refl xs => simp
  | swap a b pre suf =>
    rw [signedNormalEval_swap]
    simp
  | @trans s t xs ys zs h₁ h₂ ih₁ ih₂ =>
    rw [ih₂,ih₁,smul_smul,mul_comm]




end TaggedWick

namespace TaggedWick
open ShiftedWick
theorem SignedPerm.sgn_sq {s xs ys} (h : SignedPerm s xs ys) : s*s=1 := by
  induction h with
  | refl => norm_num
  | swap => norm_num
  | @trans s t xs ys zs h₁ h₂ ih₁ ih₂ =>
    calc
      (s*t)*(s*t) = (s*s)*(t*t) := by ring
      _ = 1 := by rw [ih₁,ih₂,mul_one]

theorem exists_signedPerm {xs ys : List Tag} (h : xs.Perm ys) :
    ∃ s : Int, SignedPerm s xs ys := by
  induction h with
  | nil => exact ⟨1, .refl []⟩
  | cons x _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s, hs.prefix [x]⟩
  | swap a b xs =>
    exact ⟨-1, .swap b a [] xs⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s,hs⟩ := ih₁
    obtain ⟨t,ht⟩ := ih₂
    exact ⟨s*t, hs.trans ht⟩

/-- Reordering residual positions has no effect on the signed pairing-normal-product
coefficient once both the layout sign and normal-product sign are transported. -/
theorem residual_layout_invariant (P : Tag → Bool) (ps xs ys : List Tag)
    (hp : xs.Perm ys) (hn : ((ps++xs).map Prod.fst).Nodup) :
    posSign (ps++ys) • signedNormalEval P ys =
      posSign (ps++xs) • signedNormalEval P xs := by
  obtain ⟨s,hs⟩ := exists_signedPerm hp
  have h1 := (hs.prefix ps).numeric hn
  have h2 := hs.normalEval P
  rw [h1,h2,smul_smul]
  have h : (s * posSign (ps++xs))*s = posSign (ps++xs) := by
    calc
      _ = (s*s)*posSign (ps++xs) := by ring
      _ = _ := by rw [hs.sgn_sq,one_mul]
  rw [h]

end TaggedWick

namespace TaggedWick
open scoped BigOperators
theorem filter_sign_prod (P : Tag → Bool) (xs : List Tag) :
    (-1 : Int)^((xs.filter P).length) =
      (xs.map (fun x => if P x then (-1:Int) else 1)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : P a <;> simp [List.filter_cons,ha,pow_succ,ih] <;> ring

theorem posSign_ofFn {n : Nat} (f : Fin n → Tag) :
    posSign (List.ofFn f) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, if (f j).1 < (f i).1 then (-1 : Int) else 1 := by
  induction n with
  | zero => simp [posSign,posInv]
  | succ n ih =>
    rw [List.ofFn_succ]
    change (-1 : Int)^(posInv (List.ofFn fun i => f i.succ) +
      ((List.ofFn (fun i => f i.succ)).filter (fun x => x.1 < (f 0).1)).length) = _
    rw [pow_add,filter_sign_prod,List.map_ofFn,List.prod_ofFn,Fin.prod_univ_succ,
      Fin.Ioi_zero_eq_map,Finset.prod_map]
    simp_rw [Fin.prod_Ioi_succ]
    have h := ih (fun i => f i.succ)
    unfold posSign at h
    rw [h,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (if decide ((f i.succ).1 < (f 0).1) then (-1:Int) else 1) =
      (if (f (Fin.succEmb n i)).1 < (f 0).1 then (-1:Int) else 1)
    have hz : Fin.succEmb n i = i.succ := rfl
    rw [hz]
    simp


theorem posSign_perm_equiv {n : Nat} (σ : Equiv.Perm (Fin n)) (mode : Fin n → Nat) :
    posSign (List.ofFn fun i => ((σ i).val,mode i)) = (Equiv.Perm.sign σ : Int) := by
  rw [posSign_ofFn,Equiv.Perm.sign_eq_prod_prod_Ioi,Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hs : σ i ≠ σ j := σ.injective.ne hij
  rcases lt_or_gt_of_ne hs with h | h
  · simp [h,not_lt_of_ge h.le]
  · simp [h,not_lt_of_ge h.le]


end TaggedWick

namespace TaggedWick
open ShiftedWick

theorem normalInv_zero_of_blocks (P : Tag → Bool) (c d : List Tag)
    (hc : ∀ x ∈ c, P x = true) (hd : ∀ x ∈ d, P x = false) :
    normalInv P (c++d) = 0 := by
  have hd' : ∀ l : List Tag, (∀ x ∈ l, P x = false) → normalInv P l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ht : ∀ x ∈ l, P x = false := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hf : l.filter P = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [ht x hx])
      simp [normalInv,hl a (by simp),ih ht,hf]
  induction c with
  | nil => simpa using hd' d hd
  | cons a c ih =>
    simp only [List.cons_append,normalInv,hc a (by simp),ite_true,Nat.add_zero]
    exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))

theorem signedNormalEval_of_blocks (P : Tag → Bool) (c d : List Tag)
    (hc : ∀ x ∈ c, P x = true) (hd : ∀ x ∈ d, P x = false) :
    signedNormalEval P (c++d) =
      evalWord (c.map (fun x => Op.create x.2) ++ d.map (fun x => Op.delete x.2)) := by
  have hc1 : c.filter P = c := List.filter_eq_self.mpr hc
  have hd1 : d.filter P = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [hd x hx])
  have hc0 : c.filter (fun x => !P x) = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [hc x hx])
  have hd0 : d.filter (fun x => !P x) = d := List.filter_eq_self.mpr (by intro x hx; simp [hd x hx])
  simp [signedNormalEval,normalInv_zero_of_blocks P c d hc hd,normalOps,List.filter_append,hc1,hd1,hc0,hd0]

theorem valid_polarities (P : Tag → Bool) (xs ys : List Tag) (b : TBranch)
    (h : Valid (xs.filter (fun x => !P x)) (ys.filter P) b) :
    (∀ x ∈ xs.filter P++b.cs, P x = true) ∧
    (∀ x ∈ b.ds++ys.filter (fun x => !P x), P x = false) := by
  have hp := valid_partition h
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hh|hh
    · exact (List.mem_filter.mp hh).2
    · have hm : x ∈ (ys.filter P) := by
        change x ∈ ((ys.filter P : List Tag) : Multiset Tag)
        rw [← hp.2]
        exact Multiset.mem_add.mpr (Or.inl hh)
      exact (List.mem_filter.mp hm).2
  · intro x hx
    rcases List.mem_append.mp hx with hh|hh
    · have hm : x ∈ xs.filter (fun x => !P x) := by
        change x ∈ ((xs.filter (fun x => !P x) : List Tag) : Multiset Tag)
        rw [← hp.1]
        exact Multiset.mem_add.mpr (Or.inl hh)
      simpa using (List.mem_filter.mp hm).2
    · simpa using (List.mem_filter.mp hh).2

/-- Actual normal residual word with actual branch sign equals the sign of the
pair-adjacent layout times the signed normal evaluation in any equivalent
residual order (in particular original position order). -/
theorem branch_to_canonical_residual (P : Tag → Bool) (xs ys rest : List Tag) (b : TBranch)
    (h : Valid (xs.filter (fun x => !P x)) (ys.filter P) b)
    (hn : ((xs++ys).map Prod.fst).Nodup)
    (hs : (xs++ys).Pairwise (fun a b => a.1 ≤ b.1))
    (hr : ((xs.filter P++b.cs) ++ (b.ds++ys.filter (fun x => !P x))).Perm rest) :
    (((-1 : Int)^(normalInv P xs+normalInv P ys))*b.sgn) •
      evalWord ((xs.filter P++b.cs).map (fun x => Op.create x.2) ++
        (b.ds++ys.filter (fun x => !P x)).map (fun x => Op.delete x.2)) =
      posSign (flattenPairs b.pairs++rest) • signedNormalEval P rest := by
  let c := xs.filter P++b.cs
  let d := b.ds++ys.filter (fun x => !P x)
  have hp := valid_polarities P xs ys b h
  change _ • evalWord (c.map _ ++ d.map _) = _
  rw [← signedNormalEval_of_blocks P c d hp.1 hp.2]
  have hsign : posSign (flattenPairs b.pairs++(c++d)) =
      (-1 : Int)^(normalInv P xs+normalInv P ys)*b.sgn := by
    simpa [c,d,List.append_assoc] using concrete_crossing_numeric P xs ys b h hn hs
  have hperm := (source_to_normal_crossing_sign P xs ys b h).perm_list
  have hn' : ((flattenPairs b.pairs++(c++d)).map Prod.fst).Nodup := by
    simpa [c,d,List.append_assoc] using (hperm.map Prod.fst).nodup_iff.mp hn
  rw [← hsign]
  exact (residual_layout_invariant P (flattenPairs b.pairs) (c++d) rest hr hn').symm


end TaggedWick




open scoped BigOperators
open Equiv Equiv.Perm
namespace CrossingMatching
abbrev Slots (p r : Nat) := (Fin p × Bool) ⊕ Fin r
abbrev Pos (n m : Nat) := Fin n ⊕ Fin m

/-- Orientation changes on each pair, with both occurrences distinguished. -/
def pairFlip (p : Nat) : Equiv.Perm (Fin p × Bool) :=
  Equiv.prodCongrRight (fun _ => Equiv.swap false true)
theorem pairFlip_sign (p : Nat) : sign (pairFlip p) = (-1 : ℤˣ)^p := by
  simp [pairFlip, sign_prodCongrRight, Equiv.Perm.sign_swap]

/-- Reordering pairs acts identically on the two slots. -/
def pairReorder {p : Nat} (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p × Bool) :=
  Equiv.prodCongrLeft (fun _ : Bool => σ)
theorem pairReorder_sign {p : Nat} (σ : Equiv.Perm (Fin p)) :
    sign (pairReorder σ) = 1 := by
  rw [pairReorder, sign_prodCongrLeft, Fintype.prod_bool, ← pow_two, Int.units_sq]

def slotChange {p r : Nat} (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Slots p r) :=
  Equiv.sumCongr ((pairReorder σ).trans (pairFlip p)) ρ

theorem slotChange_sign {p r : Nat} (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin r)) :
    sign (slotChange σ ρ) = (-1 : ℤˣ)^p * sign ρ := by
  rw [slotChange, sign_sumCongr]
  change sign (pairFlip p * pairReorder σ) * sign ρ = _
  rw [Equiv.Perm.sign_mul,pairFlip_sign,pairReorder_sign,mul_one]

def blockSwap (n m : Nat) : Equiv.Perm (Fin (n+m)) :=
  (finCongr (Nat.add_comm n m)).trans
    ((finSumFinEquiv (m:=m) (n:=n)).symm.trans
      ((Equiv.sumComm (Fin m) (Fin n)).trans (finSumFinEquiv (m:=n) (n:=m))))

theorem blockSwap_sign (n m : Nat) : sign (blockSwap n m) = (-1 : ℤˣ)^(n*m) := by
  by_cases hm : m = 0
  · subst m
    have he : blockSwap n 0 = 1 := by
      apply Equiv.ext
      intro x
      have hx := x.isLt
      have h : (finCongr (Nat.add_comm n 0)) x = Fin.natAdd 0 ⟨x.val,by omega⟩ := by ext; simp
      simp only [blockSwap,Equiv.trans_apply,h,finSumFinEquiv_symm_apply_natAdd]
      apply Fin.ext
      rfl
    simp [he]
  · have hnm : n < n+m := by omega
    let k : Fin (n+m) := ⟨n,hnm⟩
    have he : blockSwap n m = (finRotate (n+m))^n := by
      have hk : finCycle k = (finRotate (n+m))^n := by
        apply Equiv.ext
        intro x
        exact congrFun (finCycle_eq_finRotate_iterate (k:=k).trans (Equiv.Perm.coe_pow _ _).symm) x
      rw [← hk]
      apply Equiv.ext
      intro x
      change blockSwap n m x = finCycle k x
      have hx := x.isLt
      by_cases h : x.val < m
      · have hx' : finCongr (Nat.add_comm n m) x = Fin.castAdd n ⟨x.val,h⟩ := by ext; rfl
        simp only [blockSwap,Equiv.trans_apply,hx',finSumFinEquiv_symm_apply_castAdd]
        change Fin.natAdd n ⟨x.val,h⟩ = _
        apply Fin.ext
        rw [finCycle_apply]
        change n+x.val = (x.val+n) % (n+m)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hx' : finCongr (Nat.add_comm n m) x = Fin.natAdd m ⟨x.val-m,by omega⟩ := by ext; simp; omega
        simp only [blockSwap,Equiv.trans_apply,hx',finSumFinEquiv_symm_apply_natAdd]
        change Fin.castAdd m ⟨x.val-m,by omega⟩ = _
        apply Fin.ext
        rw [finCycle_apply]
        change x.val-m = (x.val+n) % (n+m)
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [he,map_pow,sign_finRotate,← pow_mul]
    have hh : (n+m-1)*n = (n-1)*n + m*n := by
      rcases n with _|n
      · simp
      · have : n+1+m-1 = n+m := by omega
        rw [this, Nat.add_mul]
        simp
    rw [hh,pow_add,Nat.mul_comm (n-1) n,(Nat.even_mul_pred_self n).neg_one_pow,one_mul,Nat.mul_comm m n]
end CrossingMatching

namespace CrossingMatching
open Equiv Equiv.Perm

/-- The slot ordering reference is any fixed bijection from adjacent paired slots,
then residual slots, to all integer positions. The forward enumeration assigns
actual matched and residual positions to these slots without repetitions. -/
def matchPerm {p r n m : Nat} (ref f : Slots p r ≃ Fin (n+m)) :
    Equiv.Perm (Fin (n+m)) := ref.symm.trans f

def reverseLayout {p r n m : Nat} (f : Slots p r ≃ Fin (n+m))
    (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin r)) :
    Slots p r ≃ Fin (n+m) :=
  (slotChange σ ρ).trans (f.trans (blockSwap n m).symm)

theorem reversal_sign {p r n m : Nat} (ref f : Slots p r ≃ Fin (n+m))
    (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin r)) :
    sign (matchPerm ref (reverseLayout f σ ρ)) =
      (-1 : ℤˣ)^(n*m) * (-1)^p * sign ρ * sign (matchPerm ref f) := by
  have h : matchPerm ref (reverseLayout f σ ρ) =
      (blockSwap n m).symm * (ref.symm.trans ((slotChange σ ρ).trans f)) := by
    ext x
    rfl
  rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, blockSwap_sign,
    Equiv.Perm.sign_trans_trans, slotChange_sign]
  change _ = _
  ac_rfl

/-- Full partner relabeling is a permutation on the second block, changing
the sign by the sign of the partners and nothing else. -/
def partnerRelabel (m : Nat) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Pos m m) := Equiv.sumCongr (Equiv.refl _) σ

theorem partnerRelabel_sign (m : Nat) (σ : Equiv.Perm (Fin m)) :
    sign (partnerRelabel m σ) = sign σ := by
  simp [partnerRelabel,sign_sumCongr]

theorem partner_relabel_layout {p r m : Nat}
    (ref f : Slots p r ≃ Pos m m) (σ : Equiv.Perm (Fin m)) :
    sign (ref.symm.trans (f.trans (partnerRelabel m σ))) =
      sign σ * sign (ref.symm.trans f) := by
  have h : ref.symm.trans (f.trans (partnerRelabel m σ)) =
      partnerRelabel m σ * (ref.symm.trans f) := by ext x; rfl
  rw [h, Equiv.Perm.sign_mul, partnerRelabel_sign]





end CrossingMatching

namespace CrossingMatching
/-- Perfect matching with partners in original order: pair-major indices 2*i+b
map to block-major indices m*b+i. -/
def interleave (m : Nat) : Equiv.Perm (Fin (m*2)) :=
  (finProdFinEquiv (m:=m) (n:=2)).symm.trans
    ((Equiv.prodComm (Fin m) (Fin 2)).trans
      ((finProdFinEquiv (m:=2) (n:=m)).trans (finCongr (Nat.mul_comm 2 m))))

theorem interleave_index (m : Nat) (a : Fin m) (b : Fin 2) :
    (interleave m (finProdFinEquiv (a,b))).val = b.val*m+a.val := by
  simp only [interleave, Equiv.trans_apply, Equiv.symm_apply_apply]
  change a.val + m*b.val = b.val*m+a.val
  ring

theorem interleave_inversion (m : Nat) (a c : Fin m) (b d : Fin 2) :
    (finProdFinEquiv (a,b) : Fin (m*2)) < finProdFinEquiv (c,d) ∧
      ¬ interleave m (finProdFinEquiv (a,b)) < interleave m (finProdFinEquiv (c,d)) ↔
      a < c ∧ b.val = 1 ∧ d.val = 0 := by
  change b.val+2*a.val < d.val+2*c.val ∧
    ¬ (interleave m (finProdFinEquiv (a,b))).val < (interleave m (finProdFinEquiv (c,d))).val ↔ _
  rw [interleave_index,interleave_index]
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  have hd : d.val = 0 ∨ d.val = 1 := by omega
  rcases hb with hb|hb <;> rcases hd with hd|hd <;>
    rw [hb,hd] <;> simp <;> omega

theorem interleave_sign (m : Nat) : sign (interleave m) = (-1 : ℤˣ)^(m*(m-1)/2) := by
  classical
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner (j : Fin (m*2)) :
      (∏ i ∈ Finset.Iio j, if interleave m i < interleave m j then (1 : ℤˣ) else -1) =
      ∏ i : Fin (m*2), if i < j ∧ ¬ interleave m i < interleave m j then (-1 : ℤˣ) else 1 := by
    rw [show Finset.Iio j = Finset.univ.filter (· < j) by ext; simp,
      Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i < j <;> by_cases hj : interleave m i < interleave m j <;> simp [hi,hj]
  simp_rw [hinner]
  have hprod (c : Fin m) (d : Fin 2) :
      (∏ i : Fin (m*2), if i < finProdFinEquiv (c,d) ∧
        ¬ interleave m i < interleave m (finProdFinEquiv (c,d)) then (-1 : ℤˣ) else 1) =
        if d.val = 0 then (-1 : ℤˣ)^c.val else 1 := by
    rw [← (finProdFinEquiv (m:=m) (n:=2)).prod_comp]
    rw [Fintype.prod_prod_type]
    simp_rw [interleave_inversion]
    by_cases hd : d.val = 0
    · simp only [hd, and_true, if_true]
      simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
        and_false, if_false, one_mul, and_true, if_true]
      rw [← Finset.prod_filter]
      have he : (Finset.univ.filter (· < c)) = Finset.Iio c := by ext; simp
      rw [he,Finset.prod_const,Fin.card_Iio]
    · simp [hd]
  rw [← (finProdFinEquiv (m:=m) (n:=2)).prod_comp]
  rw [Fintype.prod_prod_type]
  simp_rw [hprod]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, if_true, if_false, mul_one]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id]

end CrossingMatching

namespace CrossingMatching
def blockRef (m : Nat) : Pos m m ≃ Fin (m*2) :=
  finSumFinEquiv.trans (finCongr (by omega))

def fullMatch (m : Nat) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m*2)) :=
  (interleave m).trans ((blockRef m).permCongr (partnerRelabel m σ))

theorem fullMatch_sign (m : Nat) (σ : Equiv.Perm (Fin m)) :
    sign (fullMatch m σ) = (-1 : ℤˣ)^(m*(m-1)/2) * sign σ := by
  change sign (((blockRef m).permCongr (partnerRelabel m σ)) * interleave m) = _
  rw [Equiv.Perm.sign_mul,sign_permCongr,partnerRelabel_sign,interleave_sign,mul_comm]

end CrossingMatching

namespace CrossingMatching
theorem interleave_left (m : Nat) (a : Fin m) :
    interleave m (finProdFinEquiv (a, (0 : Fin 2))) = blockRef m (.inl a) := by
  apply Fin.ext
  rw [interleave_index]
  change (0 : Nat)*m+a.val = a.val
  simp

theorem interleave_right (m : Nat) (a : Fin m) :
    interleave m (finProdFinEquiv (a, (1 : Fin 2))) = blockRef m (.inr a) := by
  apply Fin.ext
  rw [interleave_index]
  change (1 : Nat)*m+a.val = m+a.val
  simp

theorem fullMatch_pair (m : Nat) (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    fullMatch m σ (finProdFinEquiv (a,(0:Fin 2))) = blockRef m (.inl a) ∧
    fullMatch m σ (finProdFinEquiv (a,(1:Fin 2))) = blockRef m (.inr (σ a)) := by
  constructor
  · simp [fullMatch,interleave_left,partnerRelabel]
  · simp [fullMatch,interleave_right,partnerRelabel]

end CrossingMatching


namespace CrossingMatching
open ShiftedWick
open scoped BigOperators
open Finset
set_option maxHeartbeats 2000000

theorem inf_window_conv (p q : Nat) (f g : Int → Int) (k : Int) :
    (∑ t ∈ Icc (k+(q:Int)+1) (-(p:Int)-1), f t * g (k-t)) = convInf p q f g k := by
  classical
  unfold convInf
  by_cases h : k ≤ -(p:Int)-(q:Int)-2
  · rw [if_pos h]
    apply Finset.sum_bij (fun t _ => Int.toNat (-(p:Int)-1-t))
    · intro t ht
      have ht' := mem_Icc.mp ht
      apply Finset.mem_range.mpr
      omega
    · intro t ht v hv eq
      have ht' := mem_Icc.mp ht
      have hv' := mem_Icc.mp hv
      omega
    · intro x hx
      have hx' := mem_range.mp hx
      refine ⟨-(p:Int)-1-x,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro t ht
      have ht' := mem_Icc.mp ht
      have he : (Int.toNat (-(p:Int)-1-t):Int)=-(p:Int)-1-t := by omega
      rw [he, show -(p:Int)-1-(-(p:Int)-1-t)=t by omega,
        show k+(p:Int)+1+(-(p:Int)-1-t)=k-t by omega]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := mem_Icc.mp ht
    omega

theorem zero_window_conv (f g : Int → Int) (k : Int) :
    (∑ t ∈ Icc (0:Int) k, f t * g (k-t)) = convZero f g k := by
  classical
  unfold convZero
  by_cases h : 0≤k
  · rw [if_pos h]
    apply Finset.sum_bij (fun t _ => Int.toNat t)
    · intro t ht
      have ht' := mem_Icc.mp ht
      exact mem_range.mpr (by omega)
    · intro t ht v hv eq
      have ht' := mem_Icc.mp ht
      have hv' := mem_Icc.mp hv
      omega
    · intro x hx
      have hx' := mem_range.mp hx
      exact ⟨x,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro t ht
      have ht' := mem_Icc.mp ht
      simp [Int.toNat_of_nonneg ht'.1]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := mem_Icc.mp ht
    omega

def tuplePairs {n : Nat} (i j : Fin n → Nat) := List.ofFn (fun p => (i p,j p))

theorem tuplePairs_order {n : Nat} (i j : Fin n → Nat) :
    pairOrder (tuplePairs i j) = ∑ p, (i p+j p+1) := by
  unfold pairOrder tuplePairs
  simp [List.map_ofFn,List.sum_ofFn]

theorem tuplePairs_cons {n : Nat} (i j : Fin (n+1) → Nat) :
    tuplePairs i j = (i 0,j 0) :: tuplePairs (fun p : Fin n => i p.succ) (fun p : Fin n => j p.succ) := by
  unfold tuplePairs
  exact List.ofFn_succ

theorem forward_single (U : State) (i j : Fin 1 → Nat) (k : Int)
    (hU : ∀ r : Nat, r ≤ Int.toNat (-k) → r∈U) :
    tupleCoeff U (forwardE i) (forwardV i j) k = contractionInf (i 0) (j 0) k := by
  rw [forward_window_exact U i j k hU]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,tupleCoeff_nil]
  by_cases h : k ≤ -((i 0:Int)+(j 0:Int)+1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro t ht hne
      simp [show k-t≠0 by omega]
    · intro hn
      exact False.elim (hn (mem_Icc.mpr ⟨le_rfl,h⟩))
  · have hz : contractionInf (i 0) (j 0) k = 0 := by
      rw [contractionInf_closed,poleInf,if_neg (show ¬ k ≤ -((i 0+j 0:Nat):Int)-1 by push_cast; omega),mul_zero]
    rw [hz]
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := mem_Icc.mp ht
    omega

theorem reverse_single (U : State) (i j : Fin 1 → Nat) (k : Int)
    (hU : ∀ r : Nat, r ≤ Int.toNat (k+i 0) → r∈U) :
    tupleCoeff U (reverseE i) (reverseV i j) k = contractionZero (i 0) (j 0) k := by
  rw [reverse_window_exact U i j k hU]
  simp only [tupleCoeff_nil]
  by_cases h : 0≤k
  · rw [Finset.sum_eq_single k]
    · simp
    · intro t ht hne
      simp [show k-t≠0 by omega]
    · intro hn
      exact False.elim (hn (mem_Icc.mpr ⟨h,le_rfl⟩))
  · have hz : contractionZero (i 0) (j 0) k=0 := by rw [contractionZero_closed]; simp [poleZero,h]
    rw [hz]
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := mem_Icc.mp ht
    omega





end CrossingMatching
namespace CrossingMatching
open ShiftedWick
open scoped BigOperators
open Finset

theorem pairOrder_pos {n : Nat} (i j : Fin (n+1) → Nat) :
    0<pairOrder (tuplePairs i j) := by
  rw [tuplePairs_cons]
  change 0 < i 0+j 0+1+pairOrder (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ))
  omega

theorem forward_closed {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (hU : ∀ r : Nat, r ≤ Int.toNat (-k) → r∈U) :
    tupleCoeff U (forwardE i) (forwardV i j) k =
    scaleCoeff (pairWeights (tuplePairs i j)) (poleInf (pairOrder (tuplePairs i j)-1)) k := by
  induction n generalizing k with
  | zero =>
    rw [forward_single U i j k hU,contractionInf_closed]
    have he : tuplePairs i j = [(i 0,j 0)] := by simp [tuplePairs_cons,tuplePairs]
    rw [he]
    simp [pairWeights,pairOrder,scaleCoeff,pairWeight]
  | succ n ih =>
    let ii : Fin (n+1) → Nat := fun p=>i p.succ
    let jj : Fin (n+1) → Nat := fun p=>j p.succ
    let ps := tuplePairs ii jj
    let q := pairOrder ps-1
    have hqpos : 0<pairOrder ps := pairOrder_pos ii jj
    have hq : (∑ p : Fin (n+1), ((i p.succ:Int)+(j p.succ:Int)+1)) = (q:Int)+1 := by
      have hh : (pairOrder ps:Int)=∑ p : Fin (n+1), ((i p.succ:Int)+(j p.succ:Int)+1) := by
        dsimp [ps,ii,jj]
        rw [tuplePairs_order]
        push_cast
        rfl
      dsimp [q]; omega
    rw [forward_window_exact U i j k hU]
    rw [hq]
    have he : (∑ t ∈ Icc (k+((q:Int)+1)) (-((i 0:Int)+(j 0:Int)+1)),
      contractionInf (i 0) (j 0) t * tupleCoeff U (forwardE ii) (forwardV ii jj) (k-t)) =
      ∑ t ∈ Icc (k+((q:Int)+1)) (-((i 0:Int)+(j 0:Int)+1)),
      contractionInf (i 0) (j 0) t * scaleCoeff (pairWeights ps) (poleInf q) (k-t) := by
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      apply ih ii jj (k-t)
      intro z hz
      apply hU z
      have ht' := mem_Icc.mp ht
      omega
    rw [he,show k+((q:Int)+1)=k+(q:Int)+1 by ring]
    change _ = _
    rw [show (-((i 0:Int)+(j 0:Int)+1)) = -((i 0+j 0:Nat):Int)-1 by push_cast; ring,
      inf_window_conv (i 0+j 0) q]
    rw [funext (contractionInf_closed (i 0) (j 0))]
    change convInf (i 0+j 0) q (scaleCoeff (pairWeight (i 0,j 0)) (poleInf (i 0+j 0))) (scaleCoeff (pairWeights ps) (poleInf q)) k = _
    rw [convInf_scale,funext (convInf_poles (i 0+j 0) q)]
    rw [tuplePairs_cons]
    simp only [pairWeights,List.map_cons,List.prod_cons]
    change scaleCoeff (pairWeight (i 0,j 0)*pairWeights ps) (poleInf (i 0+j 0+q+1)) k = _
    have ho : pairOrder ((i 0,j 0)::ps)-1=i 0+j 0+q+1 := by
      change i 0+j 0+1+pairOrder ps-1=i 0+j 0+q+1
      dsimp [q]; omega
    rw [ho]
    rfl

theorem reverse_closed {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (hU : ∀ p : Fin (n+1), ∀ r : Nat, r ≤ Int.toNat (k+i p) → r∈U) :
    tupleCoeff U (reverseE i) (reverseV i j) k =
    scaleCoeff (pairWeights (tuplePairs i j)) (poleZero (pairOrder (tuplePairs i j)-1)) k := by
  induction n generalizing k with
  | zero =>
    rw [reverse_single U i j k (hU 0),contractionZero_closed]
    have he : tuplePairs i j = [(i 0,j 0)] := by simp [tuplePairs_cons,tuplePairs]
    rw [he]
    simp [pairWeights,pairOrder,scaleCoeff,pairWeight]
  | succ n ih =>
    let ii : Fin (n+1) → Nat := fun p=>i p.succ
    let jj : Fin (n+1) → Nat := fun p=>j p.succ
    let ps := tuplePairs ii jj
    let q := pairOrder ps-1
    have hqpos : 0<pairOrder ps := pairOrder_pos ii jj
    rw [reverse_window_exact U i j k (hU 0)]
    have he : (∑ t ∈ Icc (0:Int) k,
      contractionZero (i 0) (j 0) t * tupleCoeff U (reverseE ii) (reverseV ii jj) (k-t)) =
      ∑ t ∈ Icc (0:Int) k,
      contractionZero (i 0) (j 0) t * scaleCoeff (pairWeights ps) (poleZero q) (k-t) := by
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      apply ih ii jj (k-t)
      intro p z hz
      apply hU p.succ z
      have ht' := mem_Icc.mp ht
      dsimp [ii] at hz
      omega
    rw [he,zero_window_conv,funext (contractionZero_closed (i 0) (j 0))]
    change convZero (scaleCoeff (pairWeight (i 0,j 0)) (poleZero (i 0+j 0))) (scaleCoeff (pairWeights ps) (poleZero q)) k = _
    rw [convZero_scale,funext (convZero_poles (i 0+j 0) q),tuplePairs_cons]
    simp only [pairWeights,List.map_cons,List.prod_cons]
    change scaleCoeff (pairWeight (i 0,j 0)*pairWeights ps) (poleZero (i 0+j 0+q+1)) k = _
    have ho : pairOrder ((i 0,j 0)::ps)-1=i 0+j 0+q+1 := by
      change i 0+j 0+1+pairOrder ps-1=i 0+j 0+q+1
      dsimp [q]; omega
    rw [ho]
    rfl



end CrossingMatching
namespace CrossingMatching
open ShiftedWick

theorem forward_contractMany {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (hU : ∀ r : Nat, r ≤ Int.toNat (-k) → r∈U) :
    tupleCoeff U (forwardE i) (forwardV i j) k =
      contractManyInf (i 0+j 0) (contractionInf (i 0) (j 0))
        (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)) k := by
  rw [forward_closed U i j k hU,tuplePairs_cons,funext (contractionInf_closed (i 0) (j 0))]
  change _ = contractManyInf (i 0+j 0) (scaleCoeff (pairWeight (i 0,j 0)) (poleInf (i 0+j 0))) _ k
  rw [contractManyInf_closed]
  simp only [pairWeights,List.map_cons,List.prod_cons]
  congr 3
  change i 0+j 0+1+pairOrder _-1=i 0+j 0+pairOrder _
  omega

theorem reverse_contractMany {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (k : Int)
    (hU : ∀ p : Fin (n+1), ∀ r : Nat, r ≤ Int.toNat (k+i p) → r∈U) :
    tupleCoeff U (reverseE i) (reverseV i j) k =
      contractManyZero (contractionZero (i 0) (j 0))
        (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)) k := by
  rw [reverse_closed U i j k hU,tuplePairs_cons,funext (contractionZero_closed (i 0) (j 0))]
  change _ = contractManyZero (scaleCoeff (pairWeight (i 0,j 0)) (poleZero (i 0+j 0))) _ k
  rw [contractManyZero_closed]
  simp only [pairWeights,List.map_cons,List.prod_cons]
  congr 3
  change i 0+j 0+1+pairOrder _-1=i 0+j 0+pairOrder _
  omega



end CrossingMatching
namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

theorem forward_tuple_multPow {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (L : Nat) (d k : Int)
    (hU : ∀ a : Nat, a≤L → ∀ r : Nat, r ≤ Int.toNat (-(k-a-d)) → r∈U) :
    multPow L (shiftCoeff d (tupleCoeff U (forwardE i) (forwardV i j))) k =
    multPow L (shiftCoeff d (contractManyInf (i 0+j 0) (contractionInf (i 0) (j 0))
      (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)))) k := by
  rw [mulPow_eq_sum,mulPow_eq_sum]
  apply Finset.sum_congr rfl
  intro a ha
  unfold shiftCoeff
  rw [forward_contractMany U i j (k-a-d) (hU a (by have hh := Finset.mem_range.mp ha; omega))]

theorem reverse_tuple_multPow {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (L : Nat) (d k : Int)
    (hU : ∀ a : Nat, a≤L → ∀ p : Fin (n+1), ∀ r : Nat, r ≤ Int.toNat (k-a-d+i p) → r∈U) :
    multPow L (shiftCoeff d (tupleCoeff U (reverseE i) (reverseV i j))) k =
    multPow L (shiftCoeff d (contractManyZero (contractionZero (i 0) (j 0))
      (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)))) k := by
  rw [mulPow_eq_sum,mulPow_eq_sum]
  apply Finset.sum_congr rfl
  intro a ha
  unfold shiftCoeff
  rw [reverse_contractMany U i j (k-a-d) (hU a (by have hh := Finset.mem_range.mp ha; omega))]

theorem partial_tuple_cancel {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (L : Nat) (d k : Int)
    (hOrder : pairOrder (tuplePairs i j)≤L)
    (hInf : ∀ a : Nat, a≤L → ∀ r : Nat, r≤Int.toNat (-(k-a-d)) → r∈U)
    (hZero : ∀ a : Nat, a≤L → ∀ p : Fin (n+1), ∀ r : Nat, r≤Int.toNat (k-a-d+i p) → r∈U) :
    multPow L (shiftCoeff d (tupleCoeff U (forwardE i) (forwardV i j))) k =
    multPow L (shiftCoeff d (tupleCoeff U (reverseE i) (reverseV i j))) k := by
  rw [forward_tuple_multPow U i j L d k hInf,reverse_tuple_multPow U i j L d k hZero]
  rw [tuplePairs_cons] at hOrder
  change i 0+j 0+1+pairOrder _≤L at hOrder
  exact contractions_partial L (i 0,j 0) (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)) (by omega) d k

theorem full_tuple_residue {n : Nat} (U : State) (i j : Fin (n+1) → Nat) (L : Nat) (d k : Int)
    (hOrder : pairOrder (tuplePairs i j)=L+1)
    (hInf : ∀ a : Nat, a≤L → ∀ r : Nat, r≤Int.toNat (-(k-a-d)) → r∈U)
    (hZero : ∀ a : Nat, a≤L → ∀ p : Fin (n+1), ∀ r : Nat, r≤Int.toNat (k-a-d+i p) → r∈U) :
    multPow L (shiftCoeff d (tupleCoeff U (forwardE i) (forwardV i j))) k -
    multPow L (shiftCoeff d (tupleCoeff U (reverseE i) (reverseV i j))) k =
    pairWeights (tuplePairs i j) := by
  rw [forward_tuple_multPow U i j L d k hInf,reverse_tuple_multPow U i j L d k hZero,tuplePairs_cons]
  rw [tuplePairs_cons] at hOrder
  change i 0+j 0+1+pairOrder _=L+1 at hOrder
  have hL : L=i 0+j 0+pairOrder (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)) := by omega
  rw [hL]
  exact contractions_full (i 0,j 0) (tuplePairs (fun p : Fin n=>i p.succ) (fun p : Fin n=>j p.succ)) d k



end CrossingMatching
namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

/-- Nonempty canonical indexed matching terms. Empty matching uses the same
Laurent finite coefficient expression on both sides and cancels separately. -/
structure TupleTerm where
  n : Nat
  i : Fin (n+1) → Nat
  j : Fin (n+1) → Nat
  d : Int
  scalar : Int

def tupleDiff (U : State) (L : Nat) (k : Int) (b : TupleTerm) : Int :=
  b.scalar * (multPow L (shiftCoeff b.d (tupleCoeff U (forwardE b.i) (forwardV b.i b.j))) k -
    multPow L (shiftCoeff b.d (tupleCoeff U (reverseE b.i) (reverseV b.i b.j))) k)

/-- Common residual coefficient can be arbitrary: all partial terms cancel
before any summation over the unmatched assignments. -/
theorem tupleDiff_sum {R : Type*} [Fintype R] (U : State) (L : Nat) (k : Int) (b : R → TupleTerm)
    (h : ∀ r, pairOrder (tuplePairs (b r).i (b r).j)≤L+1)
    (hInf : ∀ r : R, ∀ a : Nat, a≤L → ∀ z : Nat, z≤Int.toNat (-(k-a-(b r).d)) → z∈U)
    (hZero : ∀ r : R, ∀ a : Nat, a≤L → ∀ p : Fin ((b r).n+1), ∀ z : Nat,
      z≤Int.toNat (k-a-(b r).d+(b r).i p) → z∈U) :
    (∑ r, tupleDiff U L k (b r)) =
    ∑ r, if pairOrder (tuplePairs (b r).i (b r).j)=L+1 then
      (b r).scalar*pairWeights (tuplePairs (b r).i (b r).j) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  unfold tupleDiff
  split <;> rename_i hp
  · rw [full_tuple_residue _ _ _ _ _ _ hp (hInf r) (hZero r)]
  · have hle : pairOrder (tuplePairs (b r).i (b r).j) ≤ L := by specialize h r; omega
    rw [partial_tuple_cancel _ _ _ _ _ _ hle (hInf r) (hZero r),sub_self,mul_zero]


end CrossingMatching
namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

def matchingPower {U : State} {A : Type*} [Fintype A] {n : Nat}
    (pol : Bool) (i : Position A (Fin n) → Nat) (left : A → Bool)
    (f : A → Choice U) (g : Fin n → {r : Nat // r∈U}) : Int :=
    ∑ x : Position A (Fin n), match x with
      | .inl a => if left a then leftExp (i x) (op (expand pol f g x)) else 0
      | .inr (_,b) => if b then 0 else leftExp (i x) (op (expand pol f g x))

def matchingWeight {U : State} {A : Type*} [Fintype A] {n : Nat}
    (pol : Bool) (i : Position A (Fin n) → Nat)
    (f : A → Choice U) (g : Fin n → {r : Nat // r∈U}) : Int :=
    ∏ x : Position A (Fin n), gbinom (op (expand pol f g x)) (i x)

def residualPower {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (left : A → Bool) (f : A → Choice U) : Int :=
    ∑ a : A, if left a then leftExp (i (.inl a)) (op (f a)) else 0

def residualWeight {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (f : A → Choice U) : Int :=
    ∏ a : A, gbinom (op (f a)) (i (.inl a))

theorem forward_fixed_matching {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (left : A → Bool) (f : A → Choice U) (k : Int) :
    (∑ g : Fin n → {r : Nat // r∈U}, if matchingPower false i left f g=k
      then matchingWeight false i f g else 0) =
    residualWeight i f *
      tupleCoeff U (forwardE (fun p => i (.inr (p,false))))
        (forwardV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))) (k-residualPower i left f) := by
  classical
  unfold tupleCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hp : matchingPower false i left f g =
      residualPower i left f + ∑ p : Fin n, leftExp (i (.inr (p,false))) (op (pairedChoice false (g p) false)) := by
    unfold matchingPower residualPower
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [expand,pairedChoice,Fintype.sum_bool]
  have hw : matchingWeight false i f g =
      residualWeight i f * ∏ p : Fin n, (gbinom (op (pairedChoice false (g p) false)) (i (.inr (p,false))) *
      gbinom (op (pairedChoice false (g p) true)) (i (.inr (p,true)))) := by
    exact matching_product false i f g
  rw [hp,hw]
  unfold residualWeight residualPower forwardE forwardV
  simp only [pairedChoice, op, Bool.false_eq_true, ↓reduceIte, Bool.not_false,leftExp]
  split <;> rename_i he
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),mul_zero]

theorem reverse_fixed_matching {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (left : A → Bool) (f : A → Choice U) (k : Int) :
    (-1:Int)^n * (∑ g : Fin n → {r : Nat // r∈U}, if matchingPower true i left f g=k
      then matchingWeight true i f g else 0) =
    residualWeight i f *
      tupleCoeff U (reverseE (fun p => i (.inr (p,false))))
        (reverseV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))) (k-residualPower i left f) := by
  classical
  unfold tupleCoeff
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hp : matchingPower true i left f g =
      residualPower i left f + ∑ p : Fin n, leftExp (i (.inr (p,false))) (op (pairedChoice true (g p) false)) := by
    unfold matchingPower residualPower
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [expand,pairedChoice,Fintype.sum_bool]
  have hw : matchingWeight true i f g =
      residualWeight i f * ∏ p : Fin n, (gbinom (op (pairedChoice true (g p) false)) (i (.inr (p,false))) *
      gbinom (op (pairedChoice true (g p) true)) (i (.inr (p,true)))) := by
    exact matching_product true i f g
  rw [hp,hw]
  unfold residualWeight residualPower reverseE reverseV
  simp only [pairedChoice, op, Bool.false_eq_true, ↓reduceIte, Bool.not_true,leftExp]
  split <;> rename_i he
  · rw [if_pos (by omega)]
    rw [Finset.prod_neg]
    simp only [Finset.card_univ,Fintype.card_fin]
    ring
  · rw [if_neg (by omega),mul_zero,mul_zero]



end CrossingMatching
namespace CrossingMatching
open ShiftedWick
open scoped BigOperators

def matchingCoeff {U : State} {A : Type*} [Fintype A] {n : Nat}
    (pol : Bool) (i : Position A (Fin n) → Nat) (left : A → Bool)
    (f : A → Choice U) (k : Int) : Int :=
    ∑ g : Fin n → {r : Nat // r∈U}, if matchingPower pol i left f g=k
      then matchingWeight pol i f g else 0

theorem fixed_matching_partial {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin (n+1)) → Nat) (left : A → Bool) (f : A → Choice U) (L : Nat) (k : Int)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) ≤ L)
    (hInf : ∀ a : Nat, a≤L → ∀ r : Nat, r≤Int.toNat (-(k-a-residualPower i left f)) → r∈U)
    (hZero : ∀ a : Nat, a≤L → ∀ p : Fin (n+1), ∀ r : Nat,
      r≤Int.toNat (k-a-residualPower i left f+i (.inr (p,false))) → r∈U) :
    multPow L (matchingCoeff false i left f) k =
    multPow L (scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f)) k := by
  have hf : matchingCoeff false i left f =
      scaleCoeff (residualWeight i f) (shiftCoeff (residualPower i left f)
        (tupleCoeff U (forwardE (fun p => i (.inr (p,false))))
        (forwardV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))))) := by
    funext k
    exact forward_fixed_matching i left f k
  have hg : scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f) =
      scaleCoeff (residualWeight i f) (shiftCoeff (residualPower i left f)
        (tupleCoeff U (reverseE (fun p => i (.inr (p,false))))
        (reverseV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))))) := by
    funext k
    exact reverse_fixed_matching i left f k
  rw [hf,hg,multPow_scaleCoeff,multPow_scaleCoeff]
  unfold scaleCoeff
  rw [partial_tuple_cancel U (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true))) L
    (residualPower i left f) k hOrd hInf hZero]

theorem fixed_matching_full {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin (n+1)) → Nat) (left : A → Bool) (f : A → Choice U) (L : Nat) (k : Int)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) = L+1)
    (hInf : ∀ a : Nat, a≤L → ∀ r : Nat, r≤Int.toNat (-(k-a-residualPower i left f)) → r∈U)
    (hZero : ∀ a : Nat, a≤L → ∀ p : Fin (n+1), ∀ r : Nat,
      r≤Int.toNat (k-a-residualPower i left f+i (.inr (p,false))) → r∈U) :
    multPow L (matchingCoeff false i left f) k -
    multPow L (scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f)) k =
    residualWeight i f * pairWeights (tuplePairs (fun p=>i (.inr (p,false))) (fun p=>i (.inr (p,true)))) := by
  have hf : matchingCoeff false i left f =
      scaleCoeff (residualWeight i f) (shiftCoeff (residualPower i left f)
        (tupleCoeff U (forwardE (fun p => i (.inr (p,false))))
        (forwardV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))))) := by
    funext k
    exact forward_fixed_matching i left f k
  have hg : scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f) =
      scaleCoeff (residualWeight i f) (shiftCoeff (residualPower i left f)
        (tupleCoeff U (reverseE (fun p => i (.inr (p,false))))
        (reverseV (fun p => i (.inr (p,false))) (fun p => i (.inr (p,true)))))) := by
    funext k
    exact reverse_fixed_matching i left f k
  rw [hf,hg,multPow_scaleCoeff,multPow_scaleCoeff]
  unfold scaleCoeff
  rw [← mul_sub,full_tuple_residue U (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true))) L
    (residualPower i left f) k hOrd hInf hZero]


end CrossingMatching

namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching
open scoped BigOperators

def joinAssign {U I J : State} (f : Assign U I) (g : Assign U J) :
    Assignment (I.sort (·≤·)).length (J.sort (·≤·)).length :=
  Fin.addCases (fun p => ((f p).1,(f p).2.val))
    (fun p => ((g p).1,(g p).2.val))

theorem ds_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    dsOf (joinAssign f g) = deletes 0 f := by
  have h1 : eligibleLeft (joinAssign f g) = fun p => !(f p).1 := by
    funext p; simp [eligibleLeft,joinAssign]
  have h2 : tagLeft (joinAssign f g) = fun p => (p.val,(f p).2.val) := by
    funext p; simp [tagLeft,joinAssign]
  simp only [dsOf,deletes,List.ofFn_eq_map,List.map_id_fun',id_eq,h1,h2,Nat.zero_add]

theorem cs_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    csOf (joinAssign f g) = creates (I.sort (·≤·)).length g := by
  have h1 : eligibleRight (joinAssign f g) = fun p => (g p).1 := by
    funext p; simp [eligibleRight,joinAssign]
  have h2 : tagRight (joinAssign f g) = fun p => ((I.sort (·≤·)).length+p.val,(g p).2.val) := by
    funext p; simp [tagRight,joinAssign]
  simp only [csOf,creates,List.ofFn_eq_map,List.map_id_fun',id_eq,h1,h2]

theorem tagged_global {U I J : State} (f : Assign U I) (g : Assign U J)
    (α β : State) :
    taggedExpansion 0 (I.sort (·≤·)).length f g α β =
      ∑ M ∈ globalMatches (joinAssign f g),
        liftedBranchWeight (joinAssign f g)
          (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) M := by
  unfold taggedExpansion
  rw [← ds_join f g, ← cs_join f g, global_branch_sum]

end CrossingJoin
namespace CrossingMatching
open scoped BigOperators
open ShiftedWick
structure Term where
  pairs : List (Nat × Nat)
  d : Int
  scalar : Int

def diff (L : Nat) (k : Int) (b : Term) : Int :=
  match b.pairs with
  | [] => 0
  | ij::ps =>
    b.scalar * (multPow L (shiftCoeff b.d (contractManyInf (ij.1+ij.2) (contractionInf ij.1 ij.2) ps)) k -
    multPow L (shiftCoeff b.d (contractManyZero (contractionZero ij.1 ij.2) ps)) k)

theorem diff_partial (L : Nat) (k : Int) (b : Term) (h : pairOrder b.pairs ≤ L) :
    diff L k b = 0 := by
  rcases b with ⟨ps,d,w⟩
  cases ps with
  | nil => rfl
  | cons ij ps =>
    have hh : ij.1+ij.2+pairOrder ps+1≤L := by
      simpa [pairOrder,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    simp only [diff, contractions_partial L ij ps hh, sub_self, mul_zero]

theorem diff_full (L : Nat) (k : Int) (b : Term) (h : pairOrder b.pairs = L+1) :
    diff L k b = b.scalar * pairWeights b.pairs := by
  rcases b with ⟨ps,d,w⟩
  cases ps with
  | nil => simp [pairOrder] at h
  | cons ij ps =>
    have hh : L = ij.1+ij.2+pairOrder ps := by
      change ij.1+ij.2+1+pairOrder ps=L+1 at h
      omega
    simp only [diff,hh,contractions_full, pairWeights,List.map_cons,List.prod_cons]

theorem finite_residue {R : Type*} [Fintype R] (L : Nat) (k : Int) (b : R → Term)
    (h : ∀ r, pairOrder (b r).pairs ≤ L+1) :
    (∑ r, diff L k (b r)) = ∑ r, if pairOrder (b r).pairs=L+1 then
      (b r).scalar*pairWeights (b r).pairs else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  split
  · exact diff_full L k (b r) (by assumption)
  · exact diff_partial L k (b r) (by specialize h r; omega)


end CrossingMatching
namespace CrossingMatching
open scoped BigOperators
open ShiftedWick
theorem grade_omitted {A B : Finset Nat} (hs : A ⊆ B) (x : Nat) (hx : x∈B) (hxa : x∉A) :
    W A + 1 ≤ W B := by
  have hsub : insert x A ⊆ B := Finset.insert_subset hx hs
  have hsum : W (insert x A) ≤ W B := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  unfold W at *
  rw [Finset.sum_insert hxa] at hsum
  omega

theorem partial_order_from_grades (ps : List (Nat × Nat)) (I J : Finset Nat)
    (I' J' : Finset Nat) (hi : I' ⊆ I) (hj : J' ⊆ J)
    (x y : Nat) (hx : x∈I) (hxi : x∉I') (hy : y∈J) (hyj : y∉J')
    (horder : 2*pairOrder ps = W I'+W J') :
    pairOrder ps ≤ (W I+W J)/2-1 := by
  have h1 := grade_omitted hi x hx hxi
  have h2 := grade_omitted hj y hy hyj
  omega


end CrossingMatching

namespace CrossingMatching
open scoped BigOperators
open ShiftedWick

def fullPairs {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (σ : Equiv.Perm (Fin m)) :
    List (Nat × Nat) := List.ofFn (fun k => (CrossingPascal.layerEnum i (σ k), CrossingPascal.layerEnum j k))

theorem enum_sum {H m : Nat} (i : ↥(CrossingPascal.Layer H m)) (σ : Equiv.Perm (Fin m)) :
    (∑ k : Fin m, CrossingPascal.layerEnum i (σ k)) = ∑ x ∈ i.val, x := by
  classical
  calc
    _ = ∑ k : Fin m, CrossingPascal.layerEnum i k := Equiv.sum_comp σ _
    _ = ∑ x ∈ Finset.univ.image (CrossingPascal.layerEnum i), x := by
      rw [Finset.sum_image (fun _ _ _ _ h => (CrossingPascal.layerEnum i).injective h)]
    _ = _ := by
      rw [show Finset.univ.image (CrossingPascal.layerEnum i) = i.val from
        Finset.image_orderEmbOfFin_univ _ _]

theorem full_weight {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (σ : Equiv.Perm (Fin m)) :
    pairWeights (fullPairs i j σ) =
      (-1:Int)^(∑ x ∈ i.val, x) *
       ∏ k : Fin m, (((CrossingPascal.layerEnum i (σ k)+CrossingPascal.layerEnum j k).choose
        (CrossingPascal.layerEnum i (σ k))) : Int) := by
  classical
  unfold pairWeights fullPairs
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, pairWeight]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, enum_sum]

theorem full_sum {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) :
    (∑ σ : Equiv.Perm (Fin m), (-1:Int)^(m*(m-1)/2) *
       (Equiv.Perm.sign σ : Int) * pairWeights (fullPairs i j σ)) =
    CrossingPascal.layerSigned Int i j := by
  classical
  rw [CrossingAdapter.signed_top (K:=Int)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [full_weight, pow_add]
  push_cast
  ring



end CrossingMatching
namespace CrossingMatching
open scoped BigOperators
open ShiftedWick
theorem full_order {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (σ : Equiv.Perm (Fin m)) :
    pairOrder (fullPairs i j σ) = (∑ x ∈ i.val,x)+(∑ y ∈ j.val,y)+m := by
  classical
  unfold pairOrder fullPairs
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hJ := enum_sum j (Equiv.refl _)
  simp only [Equiv.refl_apply] at hJ
  rw [enum_sum,hJ]
  simp

theorem layer_W {H m : Nat} (i : ↥(CrossingPascal.Layer H m)) :
    CrossingCut.W i.val = 2*(∑ x ∈ i.val,x)+m := by
  have hm := (CrossingPascal.mem_Layer_iff i.val).1 i.property
  unfold CrossingCut.W
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,hm.2.2]
  simp

theorem full_order_grade {H m : Nat} (i j : ↥(CrossingPascal.Layer H m))
    (σ : Equiv.Perm (Fin m)) (hm : 0<m) :
    pairOrder (fullPairs i j σ) = (CrossingCut.W i.val+CrossingCut.W j.val)/2-1+1 := by
  rw [full_order, layer_W,layer_W]
  omega

end CrossingMatching

namespace CrossingMatching
open scoped BigOperators
open ShiftedWick
def L {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) : Nat :=
  (CrossingCut.W i.val+CrossingCut.W j.val)/2-1

def fullTerm {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (α β : Finset Nat)
    (σ : Equiv.Perm (Fin m)) : Term :=
  ⟨fullPairs i j σ,0,(-1:Int)^(m*(m-1)/2) * (Equiv.Perm.sign σ:Int) * if α=β then 1 else 0⟩

theorem sum_full_term {H m : Nat} (i j : ↥(CrossingPascal.Layer H m))
    (hm : 0<m) (α β : Finset Nat) (k : Int) :
    (∑ σ : Equiv.Perm (Fin m), diff (L i j) k (fullTerm i j α β σ)) =
    CrossingPascal.layerSigned Int i j * if α=β then 1 else 0 := by
  classical
  rw [← full_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [diff_full _ _ _ (full_order_grade i j σ hm)]
  unfold fullTerm
  ring

/-- Only the actual indexed finite Wick expansion bridge remains an assumption here.
The partial branch terms carry the exact unmatched coefficient from normal ordering.
The full terms are fixed, not arbitrary: they are enumerated by permutations. -/
theorem residue_from_matching {H E m : Nat} (hm : 0<m) (s : Int) (Bp Bm : Nat)
    (i j : CrossingCut.X H m) (α β : CrossingCut.Y E)
    (R : Type*) [Fintype R] (b : R → Term)
    (hPartial : ∀ r, pairOrder (b r).pairs ≤ L i j)
    (hexpand : CrossingAdapter.rawPlus (K:=Int) H E m Bp s i j α β +
      CrossingAdapter.rawMinus H E m Bm s i j α β =
      (∑ r, diff (L i j) (-s-1) (b r)) +
      ∑ σ, diff (L i j) (-s-1) (fullTerm i j α.val β.val σ)) :
    CrossingAdapter.rawPlus (K:=Int) H E m Bp s i j α β +
      CrossingAdapter.rawMinus H E m Bm s i j α β =
      CrossingPascal.layerSigned Int i j * if α=β then 1 else 0 := by
  classical
  rw [hexpand]
  have hz : (∑ r, diff (L i j) (-s-1) (b r))=0 :=
    Finset.sum_eq_zero fun r _ => diff_partial _ _ _ (hPartial r)
  rw [hz,zero_add]
  refine (sum_full_term (H:=H) (m:=m) i j hm α.val β.val (-s-1)).trans ?_
  by_cases h : α=β
  · subst β; simp
  · have hn : α.val ≠ β.val := fun h' => h (Subtype.ext h')
    simp [h,hn]


end CrossingMatching





namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick
open scoped BigOperators

abbrev PairIdx {n m : Nat} (M : GlobalMatching n m) := Fin M.card

noncomputable def pairEnum {n m : Nat} (M : GlobalMatching n m) :
    PairIdx M ≃ ↥M :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm

def matched {n m : Nat} (M : GlobalMatching n m) (x : Fin (n+m)) : Prop :=
  ∃ p ∈ M, x=Fin.castAdd m p.1 ∨ x=Fin.natAdd n p.2

abbrev Residual {n m : Nat} (M : GlobalMatching n m) := {x : Fin (n+m) // ¬ matched M x}

def pairPos {n m : Nat} (M : GlobalMatching n m) (p : ↥M) (b : Bool) : Fin (n+m) :=
  if b then Fin.natAdd n p.val.2 else Fin.castAdd m p.val.1

theorem pairPos_mem {n m : Nat} (M : GlobalMatching n m) (p : ↥M) (b : Bool) :
    matched M (pairPos M p b) := by
  refine ⟨p.val,p.prop,?_⟩
  cases b <;> simp [pairPos]

theorem pairPos_inj {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    Function.Injective (fun x : ↥M × Bool => pairPos M x.1 x.2) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  cases b <;> cases c
  · have he : p.val.1=q.val.1 := Fin.ext (congrArg (fun x : Fin (n+m) => x.val) h)
    have hp := Subtype.ext (hv.1 p.val p.prop q.val q.prop he)
    subst q; rfl
  · have hh := congrArg Fin.val h
    simp [pairPos] at hh
    omega
  · have hh := congrArg Fin.val h
    simp [pairPos] at hh
    omega
  · have he : p.val.2=q.val.2 := Fin.ext (Nat.add_left_cancel (congrArg (fun x : Fin (n+m) => x.val) h))
    have hp := Subtype.ext (hv.2 p.val p.prop q.val q.prop he)
    subst q; rfl

noncomputable def positionMap {n m : Nat} (M : GlobalMatching n m) :
    Position (Residual M) (PairIdx M) → Fin (n+m)
  | .inl a => a.val
  | .inr (p,b) => pairPos M (pairEnum M p) b

theorem positionMap_injective {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    Function.Injective (positionMap M) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => simp only [positionMap] at h; cases Subtype.ext h; rfl
    | inr b =>
      simp only [positionMap] at h
      exact False.elim (a.prop (h ▸ pairPos_mem M (pairEnum M b.1) b.2))
  | inr a =>
    cases b with
    | inl b =>
      simp only [positionMap] at h
      exact False.elim (b.prop (h ▸ pairPos_mem M (pairEnum M a.1) a.2))
    | inr b =>
      have hh := @pairPos_inj n m M hv (pairEnum M a.1,a.2) (pairEnum M b.1,b.2) h
      have hp := (pairEnum M).injective (congrArg Prod.fst hh)
      have hb := congrArg Prod.snd hh
      cases a; cases b
      simp at hp hb
      subst_vars; rfl

theorem positionMap_surjective {n m : Nat} (M : GlobalMatching n m) :
    Function.Surjective (positionMap M) := by
  intro x
  by_cases hx : matched M x
  · obtain ⟨p,hp,hx|hx⟩ := hx
    · refine ⟨.inr ((pairEnum M).symm ⟨p,hp⟩,false),?_⟩
      simp [positionMap,pairPos,hx]
    · refine ⟨.inr ((pairEnum M).symm ⟨p,hp⟩,true),?_⟩
      simp [positionMap,pairPos,hx]
  · exact ⟨.inl ⟨x,hx⟩,rfl⟩

noncomputable def layout {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    Position (Residual M) (PairIdx M) ≃ Fin (n+m) :=
  Equiv.ofBijective (positionMap M) ⟨positionMap_injective M hv,positionMap_surjective M⟩

noncomputable def fieldDeriv {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (u : Fin n → Nat) (v : Fin m → Nat) :
    Position (Residual M) (PairIdx M) → Nat :=
  (Fin.addCases u v) ∘ layout M hv

def residualLeft {n m : Nat} {M : GlobalMatching n m} (a : Residual M) : Bool :=
  decide (a.val.val < n)

def assignmentOf {U : ShiftedWick.State} {n m : Nat} (f : Fin (n+m) → Choice U) :
    Assignment n m := fun x => ((f x).1,(f x).2.val)

theorem compatible_layout {U : ShiftedWick.State} {n m : Nat} (M : GlobalMatching n m)
    (hv : GlobalValid M) (f : Fin (n+m) → Choice U) :
    GlobalCompatible (assignmentOf f) M ↔ CompatibleOn (layout M hv) false f := by
  constructor
  · rintro ⟨_,h⟩ p
    have hp := h _ (pairEnum M p).prop
    change (f (Fin.castAdd m (pairEnum M p).val.1)).1=false ∧
      (f (Fin.natAdd n (pairEnum M p).val.2)).1=true ∧
      (f (Fin.castAdd m (pairEnum M p).val.1)).2 =
      (f (Fin.natAdd n (pairEnum M p).val.2)).2
    change (!(f (Fin.castAdd m (pairEnum M p).val.1)).1)=true ∧
      (f (Fin.natAdd n (pairEnum M p).val.2)).1=true ∧
      (f (Fin.castAdd m (pairEnum M p).val.1)).2.val =
      (f (Fin.natAdd n (pairEnum M p).val.2)).2.val at hp
    exact ⟨Eq.mp (Bool.not_eq_true_eq_eq_false _) hp.1,hp.2.1,Subtype.ext hp.2.2⟩
  · intro h
    refine ⟨hv,?_⟩
    intro p hp
    have hh := h ((pairEnum M).symm ⟨p,hp⟩)
    change (f (Fin.castAdd m (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.1)).1=false ∧
      (f (Fin.natAdd n (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.2)).1=true ∧
      (f (Fin.castAdd m (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.1)).2 =
      (f (Fin.natAdd n (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.2)).2 at hh
    simp only [Equiv.apply_symm_apply] at hh
    change (!(f (Fin.castAdd m p.1)).1)=true ∧
      (f (Fin.natAdd n p.2)).1=true ∧
      (f (Fin.castAdd m p.1)).2.val=(f (Fin.natAdd n p.2)).2.val
    exact ⟨Eq.mpr (Bool.not_eq_true_eq_eq_false _) hh.1,hh.2.1,congrArg Subtype.val hh.2.2⟩

theorem opposite_layout {U : ShiftedWick.State} {n m : Nat} (M : GlobalMatching n m)
    (hv : GlobalValid M) (f : Fin (n+m) → Choice U) :
    OppositeCompatible (assignmentOf f) M ↔ CompatibleOn (layout M hv) true f := by
  constructor
  · rintro ⟨_,h⟩ p
    have hp := h _ (pairEnum M p).prop
    change (f (Fin.castAdd m (pairEnum M p).val.1)).1=true ∧
      (f (Fin.natAdd n (pairEnum M p).val.2)).1=false ∧
      (f (Fin.castAdd m (pairEnum M p).val.1)).2 =
      (f (Fin.natAdd n (pairEnum M p).val.2)).2
    change (f (Fin.castAdd m (pairEnum M p).val.1)).1=true ∧
      (f (Fin.natAdd n (pairEnum M p).val.2)).1=false ∧
      (f (Fin.castAdd m (pairEnum M p).val.1)).2.val =
      (f (Fin.natAdd n (pairEnum M p).val.2)).2.val at hp
    exact ⟨hp.1,hp.2.1,Subtype.ext hp.2.2⟩
  · intro h
    refine ⟨hv,?_⟩
    intro p hp
    have hh := h ((pairEnum M).symm ⟨p,hp⟩)
    change (f (Fin.castAdd m (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.1)).1=true ∧
      (f (Fin.natAdd n (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.2)).1=false ∧
      (f (Fin.castAdd m (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.1)).2 =
      (f (Fin.natAdd n (pairEnum M ((pairEnum M).symm ⟨p,hp⟩)).val.2)).2 at hh
    simp only [Equiv.apply_symm_apply] at hh
    change (f (Fin.castAdd m p.1)).1=true ∧
      (f (Fin.natAdd n p.2)).1=false ∧
      (f (Fin.castAdd m p.1)).2.val=(f (Fin.natAdd n p.2)).2.val
    exact ⟨hh.1,hh.2.1,congrArg Subtype.val hh.2.2⟩





end CrossingLayout


namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick
open scoped BigOperators

def firstProj {n m : Nat} (M : GlobalMatching n m) : ↥M → Fin n := fun p => p.val.1
def secondProj {n m : Nat} (M : GlobalMatching n m) : ↥M → Fin m := fun p => p.val.2

theorem firstProj_inj {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    Function.Injective (firstProj M) := fun p q h =>
      Subtype.ext (hv.1 p.val p.prop q.val q.prop h)

theorem secondProj_inj {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    Function.Injective (secondProj M) := fun p q h =>
      Subtype.ext (hv.2 p.val p.prop q.val q.prop h)

theorem card_le_first {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    M.card ≤ n := by
  simpa using Fintype.card_le_of_injective _ (firstProj_inj M hv)

theorem card_le_second {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M) :
    M.card ≤ m := by
  simpa using Fintype.card_le_of_injective _ (secondProj_inj M hv)

abbrev FullMatching (m : Nat) := {M : GlobalMatching m m // GlobalValid M ∧ M.card=m}

noncomputable def firstEquiv {m : Nat} (M : FullMatching m) : ↥M.val ≃ Fin m :=
  Equiv.ofBijective (firstProj M.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨firstProj_inj _ M.prop.1,by simpa using M.prop.2⟩)

noncomputable def secondEquiv {m : Nat} (M : FullMatching m) : ↥M.val ≃ Fin m :=
  Equiv.ofBijective (secondProj M.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨secondProj_inj _ M.prop.1,by simpa using M.prop.2⟩)

noncomputable def partnerPerm {m : Nat} (M : FullMatching m) : Equiv.Perm (Fin m) :=
  (secondEquiv M).symm.trans (firstEquiv M)

def graphEmbedding {m : Nat} (σ : Equiv.Perm (Fin m)) : Fin m ↪ (Fin m×Fin m) :=
  ⟨fun j => (σ j,j),fun i j h => congrArg Prod.snd h⟩

def graphMatching {m : Nat} (σ : Equiv.Perm (Fin m)) : GlobalMatching m m :=
  Finset.univ.map (graphEmbedding σ)

theorem mem_graphMatching {m : Nat} (σ : Equiv.Perm (Fin m)) (p : Fin m×Fin m) :
    p ∈ graphMatching σ ↔ p.1=σ p.2 := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · intro h
    exact Finset.mem_map.mpr ⟨p.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩

theorem graphMatching_valid {m : Nat} (σ : Equiv.Perm (Fin m)) :
    GlobalValid (graphMatching σ) := by
  constructor <;> intro p hp q hq he
  · have hp' := (mem_graphMatching σ p).mp hp
    have hq' := (mem_graphMatching σ q).mp hq
    exact Prod.ext he (σ.injective (hp'.symm.trans (he.trans hq')))
  · have hp' := (mem_graphMatching σ p).mp hp
    have hq' := (mem_graphMatching σ q).mp hq
    exact Prod.ext (hp'.trans ((congrArg σ he).trans hq'.symm)) he

theorem graphMatching_card {m : Nat} (σ : Equiv.Perm (Fin m)) :
    (graphMatching σ).card = m := by simp [graphMatching]

def graphFull {m : Nat} (σ : Equiv.Perm (Fin m)) : FullMatching m :=
  ⟨graphMatching σ,graphMatching_valid σ,graphMatching_card σ⟩

theorem partner_match {m : Nat} (M : FullMatching m) (j : Fin m) :
    (partnerPerm M j,j) ∈ M.val := by
  let p := (secondEquiv M).symm j
  have he : p.val.2=j := (secondEquiv M).apply_symm_apply j
  have he' : p.val.1=partnerPerm M j := rfl
  have h := p.prop
  rw [show p.val=(partnerPerm M j,j) from Prod.ext he' he] at h
  exact h

theorem graph_partner {m : Nat} (M : FullMatching m) :
    graphMatching (partnerPerm M)=M.val := by
  ext p
  constructor
  · intro h
    have hh := (mem_graphMatching _ _).mp h
    rw [show p=(partnerPerm M p.2,p.2) from Prod.ext hh rfl]
    exact partner_match M p.2
  · intro h
    apply (mem_graphMatching _ _).mpr
    have h' := partner_match M p.2
    have he : p=(partnerPerm M p.2,p.2) := M.prop.1.2 p h _ h' rfl
    change p.1 = partnerPerm M p.2
    have hf := congrArg (fun x : Fin m × Fin m => x.1) he
    exact hf

theorem partner_graph {m : Nat} (σ : Equiv.Perm (Fin m)) :
    partnerPerm (graphFull σ)=σ := by
  apply Equiv.ext
  intro j
  exact (mem_graphMatching σ _).mp (partner_match (graphFull σ) j)

noncomputable def fullEquiv (m : Nat) : FullMatching m ≃ Equiv.Perm (Fin m) where
  toFun := partnerPerm
  invFun := graphFull
  left_inv M := Subtype.ext (graph_partner M)
  right_inv := partner_graph

noncomputable def fullMatches (m : Nat) : Finset (GlobalMatching m m) := by
  classical exact (Finset.univ : Finset (Fin m×Fin m)).powerset.filter fun M => GlobalValid M ∧ M.card=m

theorem mem_fullMatches {m : Nat} (M : GlobalMatching m m) :
    M ∈ fullMatches m ↔ GlobalValid M ∧ M.card=m := by
  classical
  simp [fullMatches]

theorem full_matching_sum {m : Nat} (F : GlobalMatching m m → Int) :
    (∑ M ∈ fullMatches m, F M) = ∑ σ : Equiv.Perm (Fin m), F (graphMatching σ) := by
  classical
  refine Finset.sum_bij (fun M h => partnerPerm (⟨M,(mem_fullMatches M).mp h⟩ : FullMatching m)) ?_ ?_ ?_ ?_
  · intro M h; exact Finset.mem_univ _
  · intro M h N hn he
    simpa [graph_partner] using congrArg graphMatching he
  · intro σ _
    exact ⟨graphMatching σ,(mem_fullMatches _).mpr ⟨graphMatching_valid σ,graphMatching_card σ⟩,partner_graph σ⟩
  · intro M h
    rw [graph_partner]




end CrossingLayout


namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick
open scoped BigOperators

noncomputable def pairList {n m : Nat} (M : GlobalMatching n m)
    (u : Fin n → Nat) (v : Fin m → Nat) : List (Nat×Nat) :=
  List.ofFn fun k : PairIdx M => (u (pairEnum M k).val.1,v (pairEnum M k).val.2)

theorem sum_pairList {n m : Nat} (M : GlobalMatching n m)
    (u : Fin n → Nat) (v : Fin m → Nat) :
    pairOrder (pairList M u v) = ∑ p ∈ M, (u p.1+v p.2+1) := by
  classical
  unfold pairOrder pairList
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  calc
    _ = ∑ p : ↥M, (u p.val.1+v p.val.2+1) := Equiv.sum_comp (pairEnum M) _
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach M (fun p => u p.1+v p.2+1)

theorem pairOrder_grades {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (u : Fin n → Nat) (v : Fin m → Nat) :
    2*pairOrder (pairList M u v) =
      (∑ p ∈ M.image Prod.fst, (2*u p+1)) +
      (∑ p ∈ M.image Prod.snd, (2*v p+1)) := by
  classical
  rw [sum_pairList]
  rw [Finset.sum_image (fun p hp q hq he => hv.1 p hp q hq he),
      Finset.sum_image (fun p hp q hq he => hv.2 p hp q hq he)]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem partial_sum_lt {k : Nat} (R : Finset (Fin k)) (h : R.card < k) (u : Fin k → Nat) :
    (∑ i ∈ R, (2*u i+1)) + 1 ≤ ∑ i : Fin k, (2*u i+1) := by
  classical
  have hr : ∃ i : Fin k, i ∉ R := by
    by_contra! hh
    have he : R = Finset.univ := Finset.eq_univ_of_forall hh
    simp [he] at h
  obtain ⟨i,hi⟩ := hr
  have hsub : insert i R ⊆ Finset.univ := Finset.subset_univ _
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.zero_le (2*u i+1))
  rw [Finset.sum_insert hi] at hh
  omega

theorem partial_pairOrder {m : Nat} (M : GlobalMatching m m) (hv : GlobalValid M)
    (h : M.card<m) (u v : Fin m → Nat) :
    pairOrder (pairList M u v) ≤
      ((∑ i : Fin m, (2*u i+1)) + (∑ j : Fin m, (2*v j+1)))/2-1 := by
  have h1 := partial_sum_lt (M.image Prod.fst)
    (by rw [Finset.card_image_of_injOn (fun p hp q hq he => hv.1 p hp q hq he)]; exact h) u
  have h2 := partial_sum_lt (M.image Prod.snd)
    (by rw [Finset.card_image_of_injOn (fun p hp q hq he => hv.2 p hp q hq he)]; exact h) v
  have hh := pairOrder_grades M hv u v
  omega

theorem full_pairOrder {m : Nat} (M : FullMatching m) (u v : Fin m → Nat) :
    2*pairOrder (pairList M.val u v) =
      (∑ i : Fin m, (2*u i+1)) + (∑ j : Fin m, (2*v j+1)) := by
  classical
  rw [pairOrder_grades M.val M.prop.1]
  have hf : M.val.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨p,hp⟩ := (firstEquiv M).surjective i
    exact Finset.mem_image.mpr ⟨p.val,p.prop,hp⟩
  have hs : M.val.image Prod.snd = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨p,hp⟩ := (secondEquiv M).surjective i
    exact Finset.mem_image.mpr ⟨p.val,p.prop,hp⟩
  rw [hf,hs]



end CrossingLayout

namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick
open scoped BigOperators

theorem graph_pairList_prod {m : Nat} (σ : Equiv.Perm (Fin m))
    (u v : Fin m → Nat) (F : Nat×Nat → Int) :
    ((pairList (graphMatching σ) u v).map F).prod =
      ∏ k : Fin m, F (u (σ k),v k) := by
  classical
  unfold pairList
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  calc
    _ = ∏ p : ↥(graphMatching σ), F (u p.val.1,v p.val.2) :=
      Equiv.prod_comp (pairEnum (graphMatching σ)) _
    _ = ∏ k : Fin m, F (u (σ k), v k) := by
      refine Fintype.prod_equiv (secondEquiv (graphFull σ)) _ _ ?_
      intro p
      have hp := (mem_graphMatching σ p.val).mp p.prop
      change F (u p.val.1,v p.val.2) = F (u (σ p.val.2),v p.val.2)
      rw [hp]

theorem graph_pairList_weight {m : Nat} (σ : Equiv.Perm (Fin m)) (u v : Fin m → Nat) :
    pairWeights (pairList (graphMatching σ) u v) =
      ∏ k : Fin m, pairWeight (u (σ k),v k) := by
  exact graph_pairList_prod σ u v pairWeight




end CrossingLayout

namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick CrossingRaw CrossingJoin

def joinChoice {U I J : State} (f : Assign U I) (g : Assign U J) :
    Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U :=
  Fin.addCases f g

theorem assignmentOf_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    assignmentOf (joinChoice f g) = joinAssign f g := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;>
    simp [assignmentOf,joinChoice,joinAssign]

theorem compatible_join_layout {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (f : Assign U I) (g : Assign U J) :
    GlobalCompatible (joinAssign f g) M ↔ CompatibleOn (layout M hv) false (joinChoice f g) := by
  rw [← assignmentOf_join,compatible_layout M hv]

theorem opposite_join_layout {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (f : Assign U I) (g : Assign U J) :
    OppositeCompatible (joinAssign f g) M ↔ CompatibleOn (layout M hv) true (joinChoice f g) := by
  rw [← assignmentOf_join,opposite_layout M hv]



end CrossingLayout

namespace CrossingLayout
open GlobalWick CrossingMatching ShiftedWick

theorem layout_pair_left {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (p : PairIdx M) : layout M hv (.inr (p,false)) = Fin.castAdd m (pairEnum M p).val.1 := rfl

theorem layout_pair_right {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (p : PairIdx M) : layout M hv (.inr (p,true)) = Fin.natAdd n (pairEnum M p).val.2 := rfl

theorem pairList_layout {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (u : Fin n → Nat) (v : Fin m → Nat) :
    pairList M u v =
      List.ofFn (fun p : PairIdx M =>
        (fieldDeriv M hv u v (.inr (p,false)),fieldDeriv M hv u v (.inr (p,true)))) := by
  unfold pairList fieldDeriv
  congr 1
  funext p
  simp [layout_pair_left,layout_pair_right]

theorem full_matched {m : Nat} (M : FullMatching m) (x : Fin (m+m)) :
    matched M.val x := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · obtain ⟨p,hp⟩ := (firstEquiv M).surjective i
    exact ⟨p.val,p.prop,Or.inl (congrArg (Fin.castAdd m) hp.symm)⟩
  · obtain ⟨p,hp⟩ := (secondEquiv M).surjective j
    exact ⟨p.val,p.prop,Or.inr (congrArg (Fin.natAdd m) hp.symm)⟩

theorem full_residual_empty {m : Nat} (M : FullMatching m) : IsEmpty (Residual M.val) :=
  ⟨fun a => a.prop (full_matched M a.val)⟩

theorem graph_layer_weight {H m : Nat} (i j : ↥(CrossingPascal.Layer H m))
    (σ : Equiv.Perm (Fin m)) :
    pairWeights (pairList (graphMatching σ) (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j)) =
      pairWeights (fullPairs i j σ) := by
  rw [graph_pairList_weight]
  simp [fullPairs,pairWeights,List.map_ofFn,List.prod_ofFn,Function.comp_apply]





end CrossingLayout


namespace GlobalWick
open TaggedWick ShiftedWick

def blockLeft {n m : Nat} (f : Assignment n m) : List Tag := List.ofFn (tagLeft f)
def blockRight {n m : Nat} (f : Assignment n m) : List Tag := List.ofFn (tagRight f)
def polarity {n m : Nat} (f : Assignment n m) (t : Tag) : Bool :=
  if h : t.1 < n+m then (f ⟨t.1,h⟩).1 else false

@[simp] theorem polarity_left {n m : Nat} (f : Assignment n m) (i : Fin n) :
    polarity f (tagLeft f i) = (f (Fin.castAdd m i)).1 := by
  simp [polarity,tagLeft,show i.val < n+m by omega]
  congr

@[simp] theorem polarity_right {n m : Nat} (f : Assignment n m) (i : Fin m) :
    polarity f (tagRight f i) = (f (Fin.natAdd n i)).1 := by
  simp [polarity,tagRight,show n+i.val < n+m by omega]
  congr

theorem left_filter {n m : Nat} (f : Assignment n m) :
    (blockLeft f).filter (fun t => !polarity f t) = dsOf f := by
  simp only [blockLeft,dsOf,List.ofFn_eq_map,List.map_id_fun',id_eq,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [Function.comp_def,eligibleLeft]

theorem right_filter {n m : Nat} (f : Assignment n m) :
    (blockRight f).filter (polarity f) = csOf f := by
  simp only [blockRight,csOf,List.ofFn_eq_map,List.map_id_fun',id_eq,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [Function.comp_def,eligibleRight]

theorem blocks_positions {n m : Nat} (f : Assignment n m) :
    (blockLeft f++blockRight f).map Prod.fst =
      List.ofFn (fun i : Fin (n+m) => i.val) := by
  simp only [blockLeft,blockRight,List.map_append,List.map_ofFn,Function.comp_def,tagLeft,tagRight]
  rw [List.ofFn_add]
  rfl

theorem blocks_nodup {n m : Nat} (f : Assignment n m) :
    ((blockLeft f++blockRight f).map Prod.fst).Nodup := by
  rw [blocks_positions]; exact List.nodup_ofFn.mpr Fin.val_injective

theorem blocks_sorted {n m : Nat} (f : Assignment n m) :
    (blockLeft f++blockRight f).Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [← List.pairwise_map]
  rw [blocks_positions,List.pairwise_ofFn]
  intro i j h
  exact h.le

theorem globalBranch_valid {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    Valid (dsOf f) (csOf f) (globalBranch f M h) :=
  (valid_iff_expand _ _ _).mpr ((globalMatchingEquiv f).symm ⟨M,h⟩).prop

theorem globalBranch_pairs {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    (globalBranch f M h).pairs = canonical (M.map (pairEmb f)) (csOf f) := by
  change (branchOf (dsOf_nodup f) (csOf_nodup f) (M.map (pairEmb f)) ((mapped_global f M).mpr h)).pairs = _
  exact (branchOf_spec _ _ _ _).2

theorem globalBranch_pairs_finset {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    (globalBranch f M h).pairs.toFinset = M.map (pairEmb f) := by
  rw [globalBranch_pairs,canonical_toFinset _ _ _ ((mapped_global f M).mpr h)]

def matchedPos {n m : Nat} (M : GlobalMatching n m) (x : Nat) : Prop :=
  ∃ p ∈ M, x = p.1.val ∨ x = n+p.2.val

noncomputable def residual {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) : List Tag := by
  classical
  exact (blockLeft f++blockRight f).filter fun t => decide (¬ matchedPos M t.1)

theorem pair_position_mem {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) (x : Tag) :
    x ∈ flattenPairs (globalBranch f M h).pairs ↔
      ∃ p ∈ M, x=tagLeft f p.1 ∨ x=tagRight f p.2 := by
  simp only [flattenPairs,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨p,hp,hx⟩
    have hp' : p ∈ M.map (pairEmb f) := by
      rw [← globalBranch_pairs_finset f M h]
      exact List.mem_toFinset.mpr hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp'
    exact ⟨q,hq,hx⟩
  · rintro ⟨p,hp,hx⟩
    refine ⟨pairEmb f p,?_,hx⟩
    apply List.mem_toFinset.mp
    rw [globalBranch_pairs_finset]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩

theorem tag_unique {n m : Nat} (f : Assignment n m)
    {a b : Tag} (ha : a ∈ blockLeft f++blockRight f)
    (hb : b ∈ blockLeft f++blockRight f) (he : a.1=b.1) : a=b :=
  List.inj_on_of_nodup_map (blocks_nodup f) ha hb he

theorem left_mem_block {n m : Nat} (f : Assignment n m) (i : Fin n) :
    tagLeft f i ∈ blockLeft f++blockRight f := List.mem_append_left _
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
theorem right_mem_block {n m : Nat} (f : Assignment n m) (i : Fin m) :
    tagRight f i ∈ blockLeft f++blockRight f := List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem pair_position_iff {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) (x : Tag) (hx : x ∈ blockLeft f++blockRight f) :
    x ∈ flattenPairs (globalBranch f M h).pairs ↔ matchedPos M x.1 := by
  rw [pair_position_mem f M h]
  constructor
  · rintro ⟨p,hp,rfl|rfl⟩
    · exact ⟨p,hp,Or.inl rfl⟩
    · exact ⟨p,hp,Or.inr rfl⟩
  · rintro ⟨p,hp,he|he⟩
    · exact ⟨p,hp,Or.inl (tag_unique f hx (left_mem_block f p.1) he)⟩
    · exact ⟨p,hp,Or.inr (tag_unique f hx (right_mem_block f p.2) he)⟩

theorem global_residual_perm {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    let b := globalBranch f M h
    (((blockLeft f).filter (polarity f)++b.cs) ++
      (b.ds++(blockRight f).filter (fun x => !polarity f x))).Perm (residual f M) := by
  classical
  dsimp only
  let b := globalBranch f M h
  let xs := blockLeft f
  let ys := blockRight f
  let p := flattenPairs b.pairs
  let r := ((xs.filter (polarity f)++b.cs)++(b.ds++ys.filter (fun x => !polarity f x)))
  have hv := globalBranch_valid f M h
  rw [← left_filter f,←right_filter f] at hv
  have hp : (xs++ys).Perm (p++r) := by
    simpa [xs,ys,p,r,List.append_assoc] using (source_to_normal_crossing_sign (polarity f) xs ys b hv).perm_list
  have hn : (p++r).Nodup := hp.nodup_iff.mp (List.Nodup.of_map Prod.fst (blocks_nodup f))
  change r.Perm (residual f M)
  apply (List.perm_ext_iff_of_nodup hn.of_append_right (List.Nodup.filter _ (List.Nodup.of_map Prod.fst (blocks_nodup f)))).mpr
  intro x
  have hmem : x ∈ xs++ys ↔ x ∈ p ∨ x ∈ r := hp.mem_iff.trans List.mem_append
  have hdis : x ∈ r → x ∉ p := fun hx hp' => (List.nodup_append.mp hn).2.2 _ hp' _ hx rfl
  constructor
  · intro hr
    have hs := hmem.mpr (Or.inr hr)
    have hm : ¬ matchedPos M x.1 := fun hh => hdis hr ((pair_position_iff f M h x hs).mpr hh)
    exact List.mem_filter.mpr ⟨hs,by simpa using hm⟩
  · intro hr
    obtain ⟨hs,hh⟩ := List.mem_filter.mp hr
    have hm : ¬ matchedPos M x.1 := by simpa using hh
    rcases hmem.mp hs with hm'|hr
    · exact (hm ((pair_position_iff f M h x hs).mp hm')).elim
    · exact hr

theorem global_canonical_eval {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    let b := globalBranch f M h
    (((-1 : Int)^(normalInv (polarity f) (blockLeft f)+normalInv (polarity f) (blockRight f)))*b.sgn) •
      evalWord ((((blockLeft f).filter (polarity f))++b.cs).map (fun x => Op.create x.2) ++
        (b.ds++(blockRight f).filter (fun x => !polarity f x)).map (fun x => Op.delete x.2)) =
    posSign (flattenPairs b.pairs++residual f M) • signedNormalEval (polarity f) (residual f M) := by
  dsimp only
  apply branch_to_canonical_residual
  · rw [left_filter,right_filter]; exact globalBranch_valid f M h
  · exact blocks_nodup f
  · exact blocks_sorted f
  · exact global_residual_perm f M h


end GlobalWick

namespace GlobalWick
open TaggedWick ShiftedWick

def pairPositions (p : Tag × Tag) : Nat × Nat := (p.1.1,p.2.1)
def matchPositions {n m : Nat} (p : Fin n × Fin m) : Nat × Nat := (p.1.val,n+p.2.val)

theorem branch_positions_mem {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) (x : Nat × Nat) :
    x ∈ (globalBranch f M h).pairs.map pairPositions ↔
      ∃ p ∈ M, matchPositions p=x := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' : t ∈ M.map (pairEmb f) := by
      rw [← globalBranch_pairs_finset f M h]
      exact List.mem_toFinset.mpr ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ht'
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨pairEmb f p, ?_,rfl⟩
    apply List.mem_toFinset.mp
    rw [globalBranch_pairs_finset]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩

theorem right_sorted_strict {n m : Nat} (f : Assignment n m) :
    (csOf f).Pairwise (fun a b => a.1 < b.1) := by
  unfold csOf
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  rw [List.pairwise_ofFn]
  intro i j hij
  change n+i.val < n+j.val
  omega

theorem branch_positions_sorted {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) :
    ((globalBranch f M h).pairs.map pairPositions).Pairwise (fun a b => a.2 < b.2) := by
  rw [List.pairwise_map]
  have hv := valid_compatible (globalBranch_valid f M h) (dsOf_nodup f)
  have hp := (right_sorted_strict f).sublist hv.2.2.1
  rw [List.pairwise_map] at hp
  exact hp

theorem branch_positions_independent {n m : Nat} (f g : Assignment n m) (M : GlobalMatching n m)
    (hf : GlobalCompatible f M) (hg : GlobalCompatible g M) :
    (globalBranch f M hf).pairs.map pairPositions = (globalBranch g M hg).pairs.map pairPositions := by
  classical
  have sf := branch_positions_sorted f M hf
  have sg := branch_positions_sorted g M hg
  have nf : ((globalBranch f M hf).pairs.map pairPositions).Nodup := sf.imp (fun h he => by rw [he] at h; exact lt_irrefl _ h)
  have ng : ((globalBranch g M hg).pairs.map pairPositions).Nodup := sg.imp (fun h he => by rw [he] at h; exact lt_irrefl _ h)
  have hp := (List.perm_ext_iff_of_nodup nf ng).mpr
    (fun x => (branch_positions_mem f M hf x).trans (branch_positions_mem g M hg x).symm)
  exact hp.eq_of_pairwise (fun a b _ _ hab hba => (lt_asymm hab hba).elim) sf sg

theorem flatten_positions (ps qs : List (Tag × Tag))
    (h : ps.map pairPositions = qs.map pairPositions) :
    (flattenPairs ps).map Prod.fst = (flattenPairs qs).map Prod.fst := by
  have hh := congrArg (fun l : List (Nat × Nat) => l.flatMap (fun p => [p.1,p.2])) h
  simpa [flattenPairs,List.map_flatMap,List.flatMap_map,Function.comp_def,pairPositions] using hh

theorem residual_positions {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m) :
    (residual f M).map Prod.fst =
      (by classical exact (List.ofFn (fun i : Fin (n+m) => i.val)).filter (fun x => decide (¬ matchedPos M x))) := by
  classical
  unfold residual
  rw [← blocks_positions f,List.filter_map]
  rfl

theorem posSign_congr_fst {xs ys : List Tag} (h : xs.map Prod.fst = ys.map Prod.fst) :
    posSign xs = posSign ys := by
  have hz : posInv xs = posInv ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [posInv]
    | cons a xs ih =>
      cases ys with
      | nil => simp at h
      | cons b ys =>
        simp only [List.map_cons,List.cons.injEq] at h
        obtain ⟨h1,h2⟩ := h
        simp only [posInv,ih h2]
        have hh := congrArg (fun l : List Nat => (l.filter (· < a.1)).length) h2
        rw [List.filter_map,List.filter_map,List.length_map,List.length_map] at hh
        simp only [Function.comp_def] at hh
        rw [← h1,hh]
  simp [posSign,hz]

theorem layout_sign_independent {n m : Nat} (f g : Assignment n m)
    (M : GlobalMatching n m) (hf : GlobalCompatible f M) (hg : GlobalCompatible g M) :
    posSign (flattenPairs (globalBranch f M hf).pairs++residual f M) =
      posSign (flattenPairs (globalBranch g M hg).pairs++residual g M) := by
  apply posSign_congr_fst
  simp only [List.map_append,residual_positions]
  rw [flatten_positions _ _ (branch_positions_independent f g M hf hg)]

theorem residual_same_modes {n m : Nat} (f g : Assignment n m) (M : GlobalMatching n m)
    (h : ∀ i : Fin (n+m), ¬ matchedPos M i.val → f i = g i) :
    residual f M = residual g M := by
  classical
  unfold residual blockLeft blockRight
  simp only [List.filter_append,List.ofFn_eq_map,List.filter_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hh : ¬ matchedPos M (Fin.castAdd m i).val := by
      have hd := (List.mem_filter.mp hi).2
      change decide (¬ matchedPos M i.val) = true at hd
      exact of_decide_eq_true hd
    simp [tagLeft,h _ hh]
  · apply List.map_congr_left
    intro i hi
    have hh : ¬ matchedPos M (Fin.natAdd n i).val := by
      have hd := (List.mem_filter.mp hi).2
      change decide (¬ matchedPos M (n+i.val)) = true at hd
      exact of_decide_eq_true hd
    simp [tagRight,h _ hh]

theorem residual_pol_same {n m : Nat} (f g : Assignment n m) (M : GlobalMatching n m)
    (h : ∀ i : Fin (n+m), ¬ matchedPos M i.val → f i = g i)
    (x : Tag) (hx : x ∈ residual f M) : polarity f x = polarity g x := by
  classical
  have hm : ¬ matchedPos M x.1 := by simpa using (List.mem_filter.mp hx).2
  unfold polarity
  split
  next he =>
    simp [he,h ⟨x.1,he⟩ hm]
  next he => simp [he]

theorem signedNormalEval_congr_pol (P Q : Tag → Bool) (xs : List Tag)
    (h : ∀ x ∈ xs, P x = Q x) : signedNormalEval P xs = signedNormalEval Q xs := by
  have hp : xs.filter P = xs.filter Q := by
    apply List.filter_congr
    exact h
  have hn : xs.filter (fun t => !P t) = xs.filter (fun t => !Q t) := by
    apply List.filter_congr
    intro x hx; rw [h x hx]
  have hi : normalInv P xs = normalInv Q xs := by
    clear hp hn
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have hr : ∀ x ∈ xs, P x = Q x := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hf : xs.filter P = xs.filter Q := List.filter_congr hr
      simp only [normalInv,ih hr,h a (by simp),hf]
  simp [signedNormalEval,normalOps,hp,hn,hi]

theorem canonical_scalar_independent {n m : Nat} (f g : Assignment n m) (M : GlobalMatching n m)
    (hf : GlobalCompatible f M) (hg : GlobalCompatible g M)
    (h : ∀ i : Fin (n+m), ¬ matchedPos M i.val → f i = g i) :
    posSign (flattenPairs (globalBranch f M hf).pairs++residual f M) •
      signedNormalEval (polarity f) (residual f M) =
    posSign (flattenPairs (globalBranch g M hg).pairs++residual g M) •
      signedNormalEval (polarity g) (residual g M) := by
  rw [layout_sign_independent f g M hf hg]
  congr 1
  rw [← residual_same_modes f g M h]
  exact signedNormalEval_congr_pol _ _ _ (residual_pol_same f g M h)

end GlobalWick

namespace TaggedWick
open ShiftedWick
theorem normalInv_retag (P Q : Tag → Bool) (t : Tag → Tag) (xs : List Tag)
    (hp : ∀ x ∈ xs, Q (t x) = P x) :
    normalInv Q (xs.map t) = normalInv P xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hf : (xs.map t).filter Q = (xs.filter P).map t := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      exact ht
    simp only [List.map_cons,normalInv,hp a (by simp),ih ht,hf,List.length_map]

theorem signedNormalEval_retag (P Q : Tag → Bool) (t : Tag → Tag) (xs : List Tag)
    (hp : ∀ x ∈ xs, Q (t x) = P x) (hm : ∀ x ∈ xs, (t x).2=x.2) :
    signedNormalEval Q (xs.map t) = signedNormalEval P xs := by
  have hf : (xs.map t).filter Q = (xs.filter P).map t := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    exact hp
  have hg : (xs.map t).filter (fun x => !Q x) = (xs.filter (fun x => !P x)).map t := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x hx
    simp [hp x hx]
  have hc : ((xs.filter P).map t).map (fun x => Op.create x.2) =
      (xs.filter P).map (fun x => Op.create x.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx; simp [Function.comp_def,hm x (List.mem_filter.mp hx).1]
  have hd : ((xs.filter (fun x => !P x)).map t).map (fun x => Op.delete x.2) =
      (xs.filter (fun x => !P x)).map (fun x => Op.delete x.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx; simp [Function.comp_def,hm x (List.mem_filter.mp hx).1]
  simp [signedNormalEval,normalOps,normalInv_retag P Q t xs hp,hf,hg,hc,hd]

/-- A slot-indexed list with injective positions has exactly the finite permutation
sign of its position enumeration, insensitive to the mode labels. -/
theorem posSign_relabel {N : Nat} (σ τ : Equiv.Perm (Fin N)) (mode : Fin N → Nat) :
    posSign (List.ofFn (fun i => ((τ (σ i)).val,mode i))) =
      (Equiv.Perm.sign τ : Int) * posSign (List.ofFn (fun i => ((σ i).val,mode i))) := by
  rw [show (fun i => ((τ (σ i)).val,mode i)) =
      fun i => (((τ*σ) i).val,mode i) by rfl, posSign_perm_equiv,posSign_perm_equiv,
      Equiv.Perm.sign_mul, Units.val_mul]


end TaggedWick

namespace TaggedWick
theorem pairs_perm_signed {ps qs : List (Tag×Tag)} (h : ps.Perm qs) :
    SignedPerm 1 (flattenPairs ps) (flattenPairs qs) := by
  induction h with
  | nil => simp [flattenPairs]; exact .refl _
  | cons a h ih =>
    simpa [flattenPairs,List.append_assoc] using ih.prefix [a.1,a.2]
  | swap a b ps =>
    have h := SignedPerm.movePair a.1 a.2 [b.1,b.2] (flattenPairs ps)
    simpa [flattenPairs,List.append_assoc] using h
  | trans _ _ ih₁ ih₂ => simpa using ih₁.trans ih₂

theorem pairs_flip_signed (ps : List (Tag×Tag)) :
    SignedPerm ((-1 : Int)^ps.length) (flattenPairs ps)
      (flattenPairs (ps.map Prod.swap)) := by
  induction ps with
  | nil => simp [flattenPairs]; exact .refl _
  | cons a ps ih =>
    have hf := SignedPerm.swap a.1 a.2 [] (flattenPairs ps)
    have hh := ih.prefix [a.2,a.1]
    simpa [flattenPairs,List.append_assoc,pow_succ,mul_comm] using hf.trans hh

theorem pairs_flip_reorder_sign (ps qs : List (Tag×Tag)) (r : List Tag)
    (hp : (ps.map Prod.swap).Perm qs)
    (hn : ((flattenPairs ps++r).map Prod.fst).Nodup) :
    posSign (flattenPairs qs++r) = (-1 : Int)^ps.length * posSign (flattenPairs ps++r) := by
  have h := (pairs_flip_signed ps).trans (pairs_perm_signed hp)
  simpa using (h.suffix r).numeric hn

/-- For retagged reverse layout whose pair set is orientation-swapped, both pair
reordering and residual reordering are now discharged on the actual operator. -/
theorem reverse_pairs_residual (P : Tag → Bool) (ps qs : List (Tag×Tag))
    (r s : List Tag) (hp : (ps.map Prod.swap).Perm qs) (hr : r.Perm s)
    (hn : ((flattenPairs ps++r).map Prod.fst).Nodup) :
    posSign (flattenPairs qs++s) • signedNormalEval P s =
      ((-1 : Int)^ps.length) • (posSign (flattenPairs ps++r) • signedNormalEval P r) := by
  have h := ((pairs_flip_signed ps).trans (pairs_perm_signed hp)).suffix r
  have hn' : ((flattenPairs qs++r).map Prod.fst).Nodup :=
    (h.perm_list.map Prod.fst).nodup_iff.mp hn
  rw [residual_layout_invariant P _ _ _ hr hn',pairs_flip_reorder_sign ps qs r hp hn,smul_smul]

end TaggedWick

namespace GlobalWick
open TaggedWick CrossingMatching ShiftedWick

def blockIndex (n m : Nat) (k : Nat) : Nat :=
  if h : k < n+m then (blockSwap n m ⟨k,h⟩).val else k

def retag (n m : Nat) (t : Tag) : Tag := (blockIndex n m t.1,t.2)

theorem blockIndex_inj (n m : Nat) : Function.Injective (blockIndex n m) := by
  intro x y hh
  by_cases hx : x < n+m <;> by_cases hy : y < n+m
  · simp only [blockIndex,hx,hy,dite_true] at hh
    exact congrArg Fin.val ((blockSwap n m).injective (Fin.ext hh))
  · simp only [blockIndex,hx,hy,dite_true,dite_false] at hh
    have h := (blockSwap n m ⟨x,hx⟩).isLt
    omega
  · simp only [blockIndex,hx,hy,dite_true,dite_false] at hh
    have h := (blockSwap n m ⟨y,hy⟩).isLt
    omega
  · simpa [blockIndex,hx,hy] using hh

theorem retag_injective (n m : Nat) : Function.Injective (retag n m) := by
  intro a b h
  have hh := congrArg Prod.snd h
  exact Prod.ext (blockIndex_inj n m (congrArg Prod.fst h)) (by simpa [retag] using hh)

theorem blockIndex_left {n m : Nat} (j : Fin m) :
    blockIndex n m j.val = n+j.val := by
  have h : j.val < n+m := by omega
  simp only [blockIndex,h,dite_true,blockSwap,Equiv.trans_apply]
  have he : (finCongr (Nat.add_comm n m)) (⟨j.val,h⟩ : Fin (n+m)) = Fin.castAdd n j := by ext; rfl
  rw [he,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem blockIndex_right {n m : Nat} (i : Fin n) :
    blockIndex n m (m+i.val) = i.val := by
  have h : m+i.val < n+m := by omega
  simp only [blockIndex,h,dite_true,blockSwap,Equiv.trans_apply]
  have he : (finCongr (Nat.add_comm n m)) (⟨m+i.val,h⟩ : Fin (n+m)) = Fin.natAdd m i := by ext; rfl
  rw [he,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem retag_left {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (h : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2) (j : Fin m) :
    retag n m (tagLeft g j) = tagRight f j := by
  exact Prod.ext (blockIndex_left j) (h j)

theorem retag_right {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (h : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2) (i : Fin n) :
    retag n m (tagRight g i) = tagLeft f i := by
  exact Prod.ext (blockIndex_right i) (h i)

def retagPair (n m : Nat) (p : Tag×Tag) : Tag×Tag :=
  (retag n m p.1,retag n m p.2)

theorem retagPair_inj (n m : Nat) : Function.Injective (retagPair n m) := by
  intro a b h
  exact Prod.ext (retag_injective n m (congrArg Prod.fst h))
    (retag_injective n m (congrArg Prod.snd h))

theorem global_pairs_nodup {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) : (globalBranch f M h).pairs.Nodup :=
  List.Nodup.of_map Prod.fst (valid_compatible (globalBranch_valid f M h) (dsOf_nodup f)).1

theorem global_reverse_pairs {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m) (hf : GlobalCompatible f M)
    (hg : GlobalCompatible g (swappedMatching M))
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2) :
    ((globalBranch f M hf).pairs.map Prod.swap).Perm
      ((globalBranch g (swappedMatching M) hg).pairs.map (retagPair n m)) := by
  classical
  apply (List.perm_ext_iff_of_nodup
    ((global_pairs_nodup f M hf).map Prod.swap_injective)
    ((global_pairs_nodup g (swappedMatching M) hg).map (retagPair_inj n m))).mpr
  intro q
  simp only [List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hb : p ∈ M.map (pairEmb f) := by
      rw [← globalBranch_pairs_finset f M hf]
      exact List.mem_toFinset.mpr hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    refine ⟨pairEmb g (x.2,x.1),?_,?_⟩
    · apply List.mem_toFinset.mp
      rw [globalBranch_pairs_finset]
      apply Finset.mem_map.mpr
      exact ⟨(x.2,x.1),Finset.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
    · change (retag n m (tagLeft g x.2),retag n m (tagRight g x.1)) = (tagRight f x.2,tagLeft f x.1)
      rw [retag_left f g hl,retag_right f g hr]
  · rintro ⟨p,hp,rfl⟩
    have hb : p ∈ (swappedMatching M).map (pairEmb g) := by
      rw [← globalBranch_pairs_finset g (swappedMatching M) hg]
      exact List.mem_toFinset.mpr hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    refine ⟨pairEmb f y,?_,?_⟩
    · apply List.mem_toFinset.mp
      rw [globalBranch_pairs_finset]
      exact Finset.mem_map.mpr ⟨y,hy,rfl⟩
    · change (tagRight f y.2,tagLeft f y.1) =
        (retag n m (tagLeft g y.2),retag n m (tagRight g y.1))
      rw [retag_left f g hl,retag_right f g hr]


end GlobalWick

namespace GlobalWick
open TaggedWick CrossingMatching ShiftedWick

theorem layout_perm {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    (flattenPairs (globalBranch f M h).pairs++residual f M).Perm (blockLeft f++blockRight f) := by
  let b := globalBranch f M h
  have hv := globalBranch_valid f M h
  rw [←left_filter,←right_filter] at hv
  have hh := (source_to_normal_crossing_sign (polarity f) _ _ b hv).perm_list
  have hr := (global_residual_perm f M h).append_left (flattenPairs b.pairs)
  exact hr.symm.trans (by simpa [List.append_assoc,b] using hh.symm)

theorem map_retag_full {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2) :
    (blockLeft g++blockRight g).map (retag n m) = blockRight f++blockLeft f := by
  simp only [blockLeft,blockRight,List.map_append,List.map_ofFn]
  congr 1 <;> congr 1 <;> funext i
  · exact retag_left f g hl i
  · exact retag_right f g hr i

theorem flatten_map_retag (n m : Nat) (ps : List (Tag×Tag)) :
    (flattenPairs ps).map (retag n m) = flattenPairs (ps.map (retagPair n m)) := by
  simp [flattenPairs,retagPair,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem flatten_perm_pairs {ps qs : List (Tag×Tag)} (h : ps.Perm qs) :
    (flattenPairs ps).Perm (flattenPairs qs) := by
  apply List.Perm.flatMap h
  intro a ha
  exact List.Perm.refl _

theorem flatten_swap_perm (ps : List (Tag×Tag)) :
    (flattenPairs (ps.map Prod.swap)).Perm (flattenPairs ps) := by
  exact (pairs_flip_signed ps).perm_list.symm

theorem global_reverse_residual {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m) (hf : GlobalCompatible f M)
    (hg : GlobalCompatible g (swappedMatching M))
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2) :
    (residual g (swappedMatching M)).map (retag n m) |>.Perm (residual f M) := by
  let ps := (globalBranch f M hf).pairs
  let qs := (globalBranch g (swappedMatching M) hg).pairs
  have h1 := (layout_perm g (swappedMatching M) hg).map (retag n m)
  rw [map_retag_full f g hl hr,List.map_append,flatten_map_retag] at h1
  have h2 := layout_perm f M hf
  have h3 := (flatten_perm_pairs (global_reverse_pairs f g M hf hg hl hr)).symm.trans (flatten_swap_perm ps)
  have h4 := h3.append_right ((residual g (swappedMatching M)).map (retag n m))
  have hh := h4.symm.trans (h1.trans ((List.perm_append_comm).trans h2.symm))
  exact (List.perm_append_left_iff _).mp hh

theorem global_reverse_ret_pol {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m)
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2)
    (hpl : ∀ j : Fin m, ¬matchedPos (swappedMatching M) j.val →
      (g (Fin.castAdd n j)).1 = (f (Fin.natAdd n j)).1)
    (hpr : ∀ i : Fin n, ¬matchedPos (swappedMatching M) (m+i.val) →
      (g (Fin.natAdd m i)).1 = (f (Fin.castAdd m i)).1) :
    ∀ x ∈ residual g (swappedMatching M), polarity f (retag n m x) = polarity g x := by
  classical
  intro x hx
  obtain ⟨hx,hm⟩ := List.mem_filter.mp hx
  have hnot : ¬matchedPos (swappedMatching M) x.1 := of_decide_eq_true hm
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    rw [retag_left f g hl,polarity_right,polarity_left,hpl j hnot]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [retag_right f g hr,polarity_left,polarity_right,hpr i hnot]

theorem global_reverse_normalEval {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m)
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2)
    (hpl : ∀ j : Fin m, ¬matchedPos (swappedMatching M) j.val →
      (g (Fin.castAdd n j)).1 = (f (Fin.natAdd n j)).1)
    (hpr : ∀ i : Fin n, ¬matchedPos (swappedMatching M) (m+i.val) →
      (g (Fin.natAdd m i)).1 = (f (Fin.castAdd m i)).1) :
    signedNormalEval (polarity f) ((residual g (swappedMatching M)).map (retag n m)) =
      signedNormalEval (polarity g) (residual g (swappedMatching M)) :=
  signedNormalEval_retag _ _ _ _ (global_reverse_ret_pol f g M hl hr hpl hpr) (by intros; rfl)



end GlobalWick

namespace GlobalWick
open TaggedWick CrossingMatching ShiftedWick
open Equiv Equiv.Perm

theorem retag_sign_full (n m : Nat) (l : List Tag)
    (hl : l.length=n+m) (hn : (l.map Prod.fst).Nodup)
    (hb : ∀ x∈l, x.1<n+m) :
    posSign (l.map (retag n m)) = (-1 : Int)^(n*m)*posSign l := by
  let getTag : Fin (n+m) → Tag := fun i => l.get (Fin.cast hl.symm i)
  have ha : ∀ i, (getTag i).1<n+m := fun i => hb _ (List.get_mem _ _)
  let p : Fin (n+m) → Fin (n+m) := fun i => ⟨(getTag i).1,ha i⟩
  have hinj : Function.Injective p := by
    intro i j h
    have hh := (List.nodup_iff_injective_get.mp hn) (a₁ := Fin.cast (by simpa using hl.symm) i)
      (a₂ := Fin.cast (by simpa using hl.symm) j)
      (by simpa [p,getTag] using congrArg Fin.val h)
    apply Fin.ext
    have hval := congrArg (fun x : Fin (l.map Prod.fst).length => x.val) hh
    exact hval
  let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  have he : l = List.ofFn getTag := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp [getTag]
  have hp : ∀ i, (getTag i) = ((σ i).val,(getTag i).2) := fun i => rfl
  have hf : l = List.ofFn (fun i => ((σ i).val,(getTag i).2)) := by
    rw [he]
    apply congrArg List.ofFn
    funext i
    exact hp i
  have hg : l.map (retag n m) =
      List.ofFn (fun i => ((blockSwap n m (σ i)).val,(getTag i).2)) := by
    rw [he,List.map_ofFn]
    congr 1
    funext i
    apply Prod.ext
    · change blockIndex n m (getTag i).1 = _
      simp only [blockIndex,ha,dite_true]
      rfl
    · rfl
  rw [hg,TaggedWick.posSign_relabel,← hf,blockSwap_sign,Units.val_pow_eq_pow_val]
  rfl

theorem layout_nodup {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    ((flattenPairs (globalBranch f M h).pairs++residual f M).map Prod.fst).Nodup :=
  ((layout_perm f M h).map Prod.fst).nodup_iff.mpr (blocks_nodup f)

theorem layout_bound {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    ∀ x∈flattenPairs (globalBranch f M h).pairs++residual f M, x.1<n+m := by
  intro x hx
  have hh : x.1 ∈ (blockLeft f++blockRight f).map Prod.fst :=
    List.mem_map.mpr ⟨_,(layout_perm f M h).mem_iff.mp hx,rfl⟩
  rw [blocks_positions] at hh
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hh
  rw [←hi]
  exact i.isLt

theorem layout_length {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    (flattenPairs (globalBranch f M h).pairs++residual f M).length=n+m := by
  rw [(layout_perm f M h).length_eq]
  simp [blockLeft,blockRight]


end GlobalWick

namespace GlobalWick
open TaggedWick CrossingMatching ShiftedWick

theorem globalBranch_pair_count {n m : Nat} (f : Assignment n m)
    (M : GlobalMatching n m) (h : GlobalCompatible f M) :
    (globalBranch f M h).pairs.length = M.card := by
  rw [←List.toFinset_card_of_nodup (global_pairs_nodup f M h),globalBranch_pairs_finset,Finset.card_map]

/-- Canonical scalar reversal for actual forward/backward branches. Modes on both
matched endpoints are taken equal before reversing, and unmatched polarities
match under block reversal. The preceding independence lemma permits arbitrary
changes to matched modes before applying this result. -/
theorem global_canonical_reverse {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m) (hf : GlobalCompatible f M)
    (hg : GlobalCompatible g (swappedMatching M))
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2)
    (hpl : ∀ j : Fin m, ¬matchedPos (swappedMatching M) j.val →
      (g (Fin.castAdd n j)).1 = (f (Fin.natAdd n j)).1)
    (hpr : ∀ i : Fin n, ¬matchedPos (swappedMatching M) (m+i.val) →
      (g (Fin.natAdd m i)).1 = (f (Fin.castAdd m i)).1) :
    posSign (flattenPairs (globalBranch g (swappedMatching M) hg).pairs++
      residual g (swappedMatching M)) • signedNormalEval (polarity g) (residual g (swappedMatching M)) =
      ((-1 : Int)^(n*m+M.card)) •
      (posSign (flattenPairs (globalBranch f M hf).pairs++residual f M) •
        signedNormalEval (polarity f) (residual f M)) := by
  let ps := (globalBranch f M hf).pairs
  let qs := (globalBranch g (swappedMatching M) hg).pairs
  let r := residual f M
  let s := residual g (swappedMatching M)
  have hh := reverse_pairs_residual (polarity f) ps (qs.map (retagPair n m)) r
    (s.map (retag n m)) (global_reverse_pairs f g M hf hg hl hr)
    (global_reverse_residual f g M hf hg hl hr).symm (layout_nodup f M hf)
  rw [←flatten_map_retag,←List.map_append,global_reverse_normalEval f g M hl hr hpl hpr,
    globalBranch_pair_count f M hf] at hh
  have hsign := retag_sign_full n m (flattenPairs qs++s)
    (by rw [Nat.add_comm]; exact layout_length g _ hg)
    (layout_nodup g _ hg) (by rw [Nat.add_comm]; exact layout_bound g _ hg)
  rw [hsign, mul_smul] at hh
  change posSign (flattenPairs qs++s) • signedNormalEval (polarity g) s =
    _ • (posSign (flattenPairs ps++r) • signedNormalEval (polarity f) r)
  have hs : (-1 : Int)^(n*m) * (-1 : Int)^(n*m) = 1 := by rw [← pow_add,← two_mul,pow_mul]; norm_num
  let A := posSign (flattenPairs qs++s) • signedNormalEval (polarity g) s
  let B := posSign (flattenPairs ps++r) • signedNormalEval (polarity f) r
  change A = _ • B
  have hh0 : ((-1 : Int)^(n*m)) • A = ((-1 : Int)^M.card) • B := hh
  calc
    A = (((-1 : Int)^(n*m)) * ((-1 : Int)^(n*m))) • A := by rw [hs,one_smul]
    _ = ((-1 : Int)^(n*m)) • (((-1 : Int)^(n*m)) • A) := (smul_smul _ _ _).symm
    _ = ((-1 : Int)^(n*m)) • (((-1 : Int)^M.card) • B) := by rw [hh0]
    _ = _ := by rw [smul_smul,←pow_add]


end GlobalWick


namespace CrossingJoin
open ShiftedWick CrossingRaw TaggedWick GlobalWick CrossingMatching
open scoped BigOperators

theorem retag_expansion {U I J : State} (f : Assign U I) (g : Assign U J)
    (p q r t : Nat) (α β : State) :
    taggedExpansion p q f g α β = taggedExpansion r t f g α β := by
  rw [← wordCoeff_tagged p q f g, ← wordCoeff_tagged r t f g]

theorem reversed_tagged_global {U I J : State} (f : Assign U I) (g : Assign U J)
    (α β : State) :
    taggedExpansion (I.sort (·≤·)).length 0 g f α β =
      ∑ M ∈ globalMatches (joinAssign g f),
        liftedBranchWeight (joinAssign g f)
          (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) M := by
  rw [retag_expansion g f _ _ 0 (J.sort (·≤·)).length, tagged_global]

theorem join_swap {U I J : State} (f : Assign U I) (g : Assign U J) :
    swappedAssignment (joinAssign f g) = joinAssign g f := by
  funext p
  refine Fin.addCases ?_ ?_ p <;> intro x <;>
    simp [swappedAssignment, joinAssign]

end CrossingJoin
namespace CrossingAdapter
open scoped BigOperators
open CrossingCut
theorem collapsePlusFin (H E m B : Nat) (s : Int)
    (i j : X H m) (α β : Y E)
    (hi : W i.val ≤ H) (hj : W j.val ≤ H) :
    rawPlus (K:=Int) H E m B s i j α β =
      ∑ a : Fin (H+1), binCoeff (W i.val) (W j.val) a.val *
        ShiftedWick.coefficientPlus i.val j.val α.val β.val a.val s B := by
  classical
  unfold rawPlus ShiftedWick.coefficientPlus
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨W i.val,by omega⟩ : Fin (H+1))]
  · rw [Finset.sum_eq_single (⟨W j.val,by omega⟩ : Fin (H+1))]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_coe_sort (ShiftedWick.States B), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Int.cast_id, Fin.val_mk, true_and, and_true]
      split <;> simp_all [CrossingCut.W, ShiftedWick.W, mul_assoc]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro σ _
      have hn : W j.val ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [hn]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro σ _
    have hn : W i.val ≠ b.val := fun he => hb (Fin.ext he.symm)
    simp [hn]
  · simp

theorem collapseMinusFin (H E m B : Nat) (s : Int)
    (i j : X H m) (α β : Y E)
    (hi : W i.val ≤ H) (hj : W j.val ≤ H) :
    rawMinus (K:=Int) H E m B s i j α β =
      ∑ a : Fin (H+1), minusCoeff m (W i.val) (W j.val) a.val *
        ShiftedWick.coefficientMinus i.val j.val α.val β.val a.val s B := by
  classical
  unfold rawMinus ShiftedWick.coefficientMinus
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨W i.val,by omega⟩ : Fin (H+1))]
  · rw [Finset.sum_eq_single (⟨W j.val,by omega⟩ : Fin (H+1))]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_coe_sort (ShiftedWick.States B), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Int.cast_id, Fin.val_mk, true_and, and_true]
      split <;> simp_all [CrossingCut.W, ShiftedWick.W, mul_assoc, mul_comm, mul_left_comm]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro σ _
      have hn : W j.val ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [hn]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro σ _
    have hn : W i.val ≠ b.val := fun he => hb (Fin.ext he.symm)
    simp [hn]
  · simp

end CrossingAdapter






namespace CrossingJoin
open ShiftedWick CrossingRaw TaggedWick GlobalWick CrossingMatching
open scoped BigOperators
def joinChoices {U I J : State} : (Assign U I × Assign U J) ≃
    (Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U) where
  toFun fg := Fin.addCases fg.1 fg.2
  invFun h := (fun p => h (Fin.castAdd _ p), fun p => h (Fin.natAdd _ p))
  left_inv fg := by simp
  right_inv h := by
    funext p
    refine Fin.addCases ?_ ?_ p <;> intro x <;> simp

theorem sum_join {U I J : State} (F : Assign U I → Assign U J → Int) :
    (∑ f : Assign U I, ∑ g : Assign U J, F f g) =
      ∑ h : Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U,
        F (fun p => h (Fin.castAdd _ p)) (fun p => h (Fin.natAdd _ p)) := by
  classical
  rw [← Fintype.sum_prod_type (fun fg : Assign U I × Assign U J => F fg.1 fg.2)]
  apply Fintype.sum_equiv (joinChoices (U:=U) (I:=I) (J:=J))
  intro fg
  simp [joinChoices]

noncomputable def fixedMatches (n m : Nat) : Finset (GlobalMatching n m) := by
  classical exact (Finset.univ : Finset (Fin n × Fin m)).powerset.filter GlobalValid

theorem sum_fixed {n m : Nat} (f : Assignment n m) (w : TBranch → Int) :
    (∑ M ∈ globalMatches f, liftedBranchWeight f w M) =
      ∑ M ∈ fixedMatches n m, liftedBranchWeight f w M := by
  classical
  apply Finset.sum_subset
  · intro M hM
    have h := (mem_globalMatches f M).mp hM
    simp [fixedMatches,h.1]
  · intro M _ hm
    have hn : ¬ GlobalCompatible f M := fun h => hm ((mem_globalMatches _ _).mpr h)
    simp [liftedBranchWeight,hn]

theorem sum_swap_fixed {X : Type*} [Fintype X] {n m : Nat}
    (f : X → Assignment n m) (w : X → TBranch → Int) (c : X → Int) :
    (∑ x, c x * ∑ M ∈ globalMatches (f x), liftedBranchWeight (f x) (w x) M) =
      ∑ M ∈ fixedMatches n m, ∑ x, c x * liftedBranchWeight (f x) (w x) M := by
  classical
  simp only [sum_fixed,Finset.mul_sum]
  rw [Finset.sum_comm]
end CrossingJoin



namespace CrossingAdapter
open scoped BigOperators
open CrossingCut
theorem collapsePlus (H E m B : Nat) (s : Int)
    (i j : X H m) (α β : Y E)
    (hi : W i.val ≤ H) (hj : W j.val ≤ H) :
    rawPlus (K:=Int) H E m B s i j α β =
      ∑ a ∈ Finset.range ((W i.val+W j.val)/2), binCoeff (W i.val) (W j.val) a *
        ShiftedWick.coefficientPlus i.val j.val α.val β.val a s B := by
  classical
  rw [collapsePlusFin H E m B s i j α β hi hj, Finset.sum_fin_eq_sum_range]
  trans ∑ a ∈ Finset.range (H+1), binCoeff (W i.val) (W j.val) a *
    ShiftedWick.coefficientPlus i.val j.val α.val β.val a s B
  · apply Finset.sum_congr rfl
    intro a ha
    simp [Finset.mem_range.mp ha]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro a ha hn
  have hz : binCoeff (W i.val) (W j.val) a = 0 := by
    by_contra h
    have := coeff_support h
    have : ¬ a < (W i.val+W j.val)/2 := fun hlt => hn (Finset.mem_range.mpr hlt)
    omega
  rw [hz,zero_mul]

theorem collapseMinus (H E m B : Nat) (s : Int)
    (i j : X H m) (α β : Y E)
    (hi : W i.val ≤ H) (hj : W j.val ≤ H) :
    rawMinus (K:=Int) H E m B s i j α β =
      ∑ a ∈ Finset.range ((W i.val+W j.val)/2), minusCoeff m (W i.val) (W j.val) a *
        ShiftedWick.coefficientMinus i.val j.val α.val β.val a s B := by
  classical
  rw [collapseMinusFin H E m B s i j α β hi hj, Finset.sum_fin_eq_sum_range]
  trans ∑ a ∈ Finset.range (H+1), minusCoeff m (W i.val) (W j.val) a *
    ShiftedWick.coefficientMinus i.val j.val α.val β.val a s B
  · apply Finset.sum_congr rfl
    intro a ha
    simp [Finset.mem_range.mp ha]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro a ha hn
  have hz : binCoeff (W i.val) (W j.val) a = 0 := by
    by_contra h
    have := coeff_support h
    have : ¬ a < (W i.val+W j.val)/2 := fun hlt => hn (Finset.mem_range.mpr hlt)
    omega
  simp [minusCoeff,hz]
end CrossingAdapter


namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick
open scoped BigOperators

theorem plus_fixed_expansion {I J α β : State} {a E H l M : Nat} {s : Int}
    (hα : W α≤E) (hβ : W β≤E) (hJ : W J≤H) (ha : a≤l)
    (hl : 2*l+2=W I+W J) (hM : E≤M)
    (hMp : Int.toNat ((E:Int)+H+2*s) ≤ M) :
    let U := Finset.range (M+1)
    coefficientPlus I J α β a s (Int.toNat ((E:Int)+H+2*s)) =
      ∑ N ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
        ∑ f : Assign U I, ∑ g : Assign U J,
          (if fieldPow (fields U I f) = -((a:Int)+s+1) then
            pref (fields U I f) * pref (fields U J g) else 0) *
          liftedBranchWeight (joinAssign f g)
            (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) N := by
  classical
  dsimp only
  rw [coeffPlus_tagged_source hα hβ hJ ha hl hM hMp]
  simp_rw [tagged_global, sum_fixed]
  calc
    _ = ∑ f : Assign (Finset.range (M+1)) I, ∑ g : Assign (Finset.range (M+1)) J,
      ∑ N ∈ fixedMatches (I.sort (·≤·)).length (J.sort (·≤·)).length,
          (if fieldPow (fields (Finset.range (M+1)) I f) = -((a:Int)+s+1) then
            pref (fields (Finset.range (M+1)) I f) * pref (fields (Finset.range (M+1)) J g) else 0) *
          liftedBranchWeight (joinAssign f g)
            (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) N := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      split <;> simp_all [Finset.mul_sum]
    _ = _ := by
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=fixedMatches _ _)]
end CrossingJoin


namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick
open scoped BigOperators
theorem minus_fixed_expansion {I J α β : State} {a E H M : Nat} {s : Int}
    (hα : W α≤E) (hβ : W β≤E) (hI : W I≤H) (hM : E≤M)
    (hMm : Int.toNat ((E:Int)+H-2*s) ≤ M) :
    let U := Finset.range (M+1)
    coefficientMinus I J α β a s (Int.toNat ((E:Int)+H-2*s)) =
      ∑ N ∈ fixedMatches (J.sort (·≤·)).length (I.sort (·≤·)).length,
        ∑ f : Assign U I, ∑ g : Assign U J,
          (if fieldPow (fields U I f) = -((a:Int)+s+1) then
            pref (fields U J g) * pref (fields U I f) else 0) *
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) N := by
  classical
  dsimp only
  rw [coeffMinus_tagged_source hα hβ hI hM hMm]
  simp_rw [reversed_tagged_global, sum_fixed]
  calc
    _ = ∑ f : Assign (Finset.range (M+1)) I, ∑ g : Assign (Finset.range (M+1)) J,
      ∑ N ∈ fixedMatches (J.sort (·≤·)).length (I.sort (·≤·)).length,
          (if fieldPow (fields (Finset.range (M+1)) I f) = -((a:Int)+s+1) then
            pref (fields (Finset.range (M+1)) J g) * pref (fields (Finset.range (M+1)) I f) else 0) *
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β) N := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      split <;> simp_all [Finset.mul_sum]
    _ = _ := by
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=fixedMatches _ _)]
end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick
open scoped BigOperators
theorem plus_raw_fixed {H E m M l : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*l+2=W i.val+W j.val)
    (hM : E≤M) (hMp : Int.toNat ((E:Int)+H+2*s)≤M) :
    let U := Finset.range (M+1)
    CrossingAdapter.rawPlus (K:=Int) H E m (Int.toNat ((E:Int)+H+2*s)) s i j α β =
      ∑ a ∈ Finset.range (l+1), CrossingAdapter.binCoeff (W i.val) (W j.val) a *
        ∑ N ∈ fixedMatches (i.val.sort (·≤·)).length (j.val.sort (·≤·)).length,
          ∑ f : Assign U i.val, ∑ g : Assign U j.val,
          (if fieldPow (fields U i.val f) = -((a:Int)+s+1) then
            pref (fields U i.val f) * pref (fields U j.val g) else 0) *
          liftedBranchWeight (joinAssign f g)
            (fun b => branchValue (creates 0 f) (deletes (i.val.sort (·≤·)).length g) b α.val β.val) N := by
  classical
  have hi : W i.val≤H := ((CrossingPascal.mem_Layer_iff i.val).1 i.property).2.1
  have hj : W j.val≤H := ((CrossingPascal.mem_Layer_iff j.val).1 j.property).2.1
  have hα : W α.val≤E := (mem_States _ _).1 α.property
  have hβ : W β.val≤E := (mem_States _ _).1 β.property
  dsimp only
  rw [CrossingAdapter.collapsePlus H E m _ s i j α β hi hj]
  change (∑ a ∈ Finset.range ((W i.val+W j.val)/2), _) = _
  rw [show (W i.val+W j.val)/2=l+1 by omega]
  apply Finset.sum_congr rfl
  intro a ha
  rw [plus_fixed_expansion hα hβ hj (by have := Finset.mem_range.mp ha; omega) hl hM hMp]
  rfl
end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick
open scoped BigOperators
theorem minus_raw_fixed {H E m M l : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*l+2=W i.val+W j.val)
    (hM : E≤M) (hMm : Int.toNat ((E:Int)+H-2*s)≤M) :
    let U := Finset.range (M+1)
    CrossingAdapter.rawMinus (K:=Int) H E m (Int.toNat ((E:Int)+H-2*s)) s i j α β =
      ∑ a ∈ Finset.range (l+1), CrossingAdapter.minusCoeff m (W i.val) (W j.val) a *
        ∑ N ∈ fixedMatches (j.val.sort (·≤·)).length (i.val.sort (·≤·)).length,
          ∑ f : Assign U i.val, ∑ g : Assign U j.val,
          (if fieldPow (fields U i.val f) = -((a:Int)+s+1) then
            pref (fields U j.val g) * pref (fields U i.val f) else 0) *
          liftedBranchWeight (joinAssign g f)
            (fun b => branchValue (creates 0 g) (deletes (j.val.sort (·≤·)).length f) b α.val β.val) N := by
  classical
  have hi : W i.val≤H := ((CrossingPascal.mem_Layer_iff i.val).1 i.property).2.1
  have hj : W j.val≤H := ((CrossingPascal.mem_Layer_iff j.val).1 j.property).2.1
  have hα : W α.val≤E := (mem_States _ _).1 α.property
  have hβ : W β.val≤E := (mem_States _ _).1 β.property
  dsimp only
  rw [CrossingAdapter.collapseMinus H E m _ s i j α β hi hj]
  change (∑ a ∈ Finset.range ((W i.val+W j.val)/2), _) = _
  rw [show (W i.val+W j.val)/2=l+1 by omega]
  apply Finset.sum_congr rfl
  intro a ha
  rw [minus_fixed_expansion hα hβ hi hM hMm]
  rfl
end CrossingJoin

namespace CrossingJoin
open GlobalWick
open scoped BigOperators
theorem swap_matching_invol {n m : Nat} (N : GlobalMatching n m) :
    swappedMatching (swappedMatching N) = N := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hq
    exact hr
  · intro h
    exact Finset.mem_map.mpr ⟨(p.2,p.1), Finset.mem_map.mpr ⟨p,h,rfl⟩, by cases p; rfl⟩

theorem valid_swap {n m : Nat} (N : GlobalMatching n m) :
    GlobalValid (swappedMatching N) ↔ GlobalValid N := by
  classical
  constructor
  · rintro ⟨hf,hs⟩
    refine ⟨?_,?_⟩
    · intro p hp q hq he
      have h := hs (p.2,p.1) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
        (q.2,q.1) (Finset.mem_map.mpr ⟨q,hq,rfl⟩) he
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp q hq he
      have h := hf (p.2,p.1) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
        (q.2,q.1) (Finset.mem_map.mpr ⟨q,hq,rfl⟩) he
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨hf,hs⟩
    refine ⟨?_,?_⟩
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg _ (hs i hi j hj he)
    · intro p hp q hq he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg _ (hf i hi j hj he)

theorem fixed_swap_sum {n m : Nat} (F : GlobalMatching m n → Int) :
    (∑ M ∈ fixedMatches m n, F M) =
      ∑ N ∈ fixedMatches n m, F (swappedMatching N) := by
  classical
  symm
  apply Finset.sum_bij (fun N _ => swappedMatching N)
  · intro N hN
    simpa [fixedMatches,valid_swap] using hN
  · intro N hN M hM h
    exact (swap_matching_invol N).symm.trans ((congrArg swappedMatching h).trans (swap_matching_invol M))
  · intro M hM
    refine ⟨swappedMatching M, ?_, swap_matching_invol M⟩
    simpa [fixedMatches,valid_swap] using hM
  · intros; rfl
end CrossingJoin





set_option maxHeartbeats 4000000
open scoped BigOperators
namespace CrossingGlobalResidue
open ShiftedWick CrossingMatching TaggedWick
theorem mode_of_eval (P : Tag → Bool) (xs : List Tag) (α β : State)
    (h : (signedNormalEval P xs (Finsupp.single β 1)) α ≠ 0) :
    ∀ x ∈ xs, (if P x then x.2 ∈ α else x.2 ∈ β) := by
  unfold signedNormalEval at h
  rw [show (((-1:Int)^normalInv P xs) • evalWord (normalOps P xs))
        (Finsupp.single β 1) α =
      (-1:Int)^normalInv P xs * (evalWord (normalOps P xs) (Finsupp.single β 1)) α by
        change (((-1:Int)^normalInv P xs) • (evalWord (normalOps P xs) (Finsupp.single β 1))) α = _
        rw [Finsupp.smul_apply,smul_eq_mul],
      evalWord_coeff] at h
  have h0 := (mul_ne_zero_iff.mp h).2
  unfold wordCoeff at h0
  split at h0
  next he =>
    let c := (xs.filter P).map (fun x => Op.create x.2)
    let d := (xs.filter (fun x => !P x)).map (fun x => Op.delete x.2)
    change (run (c++d) β).1 ≠ 0 at h0
    change α = (run (c++d) β).2 at he
    rw [run_append] at h0 he
    have hc := run_creates c (run d β).2 (by intro o ho; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho; rfl) (mul_ne_zero_iff.mp h0).1
    have hd := run_deletes d β (by intro o ho; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho; rfl) (mul_ne_zero_iff.mp h0).2
    intro x hx
    cases hp : P x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact hd.2 (.delete x.2) (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [hp]⟩,rfl⟩)
    · simp only [hp, ↓reduceIte]
      rw [he]
      exact hc.2 (.create x.2) (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,hp⟩,rfl⟩)
  next => contradiction

theorem mode_le_grade (I : State) (x : Nat) (hx : x ∈ I) : x ≤ W I := by
  have h := Finset.single_le_sum (f := fun y : Nat => 2*y+1) (fun y _ => Nat.zero_le _) hx
  exact (by unfold W; omega)

theorem residual_interval {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (left : A → Bool) (f : A → Choice U)
    (E H : Nat) (hi : ∀ x, i x ≤ H) (hf : ∀ a, (f a).2.val ≤ E) :
    -((Fintype.card A * (E+H+1) : Nat) : Int) ≤ residualPower i left f ∧
    residualPower i left f ≤ (Fintype.card A * (E+H+1) : Nat) := by
  unfold residualPower
  have hp (a : A) : -((E+H+1 : Nat) : Int) ≤
      (if left a then leftExp (i (.inl a)) (CrossingMatching.op (f a)) else 0) ∧
      (if left a then leftExp (i (.inl a)) (CrossingMatching.op (f a)) else 0) ≤ (E+H+1 : Nat) := by
    have hi' := hi (.inl a)
    have hf' := hf a
    unfold CrossingMatching.op
    split <;> (try split) <;> (try simp only [leftExp]) <;> omega
  constructor
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => (hp a).1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] at h ⊢
    rwa [mul_neg] at h
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => (hp a).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using h

theorem uniform_cutoff {U : State} {A : Type*} [Fintype A] {n : Nat}
    (i : Position A (Fin n) → Nat) (left : A → Bool) (f : A → Choice U)
    (L E H : Nat) (k : Int) (hi : ∀ x, i x ≤ H) (hf : ∀ a, (f a).2.val ≤ E)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U) :
    (∀ a : Nat, a≤L → ∀ r : Nat, r≤Int.toNat (-(k-a-residualPower i left f)) → r∈U) ∧
    (∀ a : Nat, a≤L → ∀ p : Fin n, ∀ r : Nat,
      r≤Int.toNat (k-a-residualPower i left f+i (.inr (p,false))) → r∈U) := by
  obtain ⟨hlo,hhi⟩ := residual_interval i left f E H hi hf
  have hk1 : -(k.natAbs : Int) ≤ k := by omega
  have hk2 : k ≤ (k.natAbs : Int) := by omega
  constructor
  · intro a ha r hr
    apply hU
    omega
  · intro a ha p r hr
    have hp := hi (.inr (p,false))
    apply hU
    omega

theorem finite_cancel {R Q : Type*} [Fintype R] [Fintype Q]
    (f g : R → Int) (h j : Q → Int) (b : Q → Int)
    (hp : ∀ r, f r = g r) (hf : ∀ q, h q - j q = b q) :
    (∑ r, f r) + (∑ q, h q) - ((∑ r, g r) + (∑ q, j q)) = ∑ q, b q := by
  rw [show (∑ r, f r) = ∑ r, g r from Finset.sum_congr rfl (fun r _ => hp r)]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun q _ => hf q)



end CrossingGlobalResidue
namespace CrossingGlobalResidue
open ShiftedWick CrossingMatching
theorem weighted_partial {U : State} {A : Type*} [Fintype A] [DecidableEq A] {n : Nat}
    (i : Position A (Fin (n+1)) → Nat) (left : A → Bool) (c : (A → Choice U) → Int)
    (L E H : Nat) (k : Int) (hi : ∀ x, i x ≤ H)
    (hf : ∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) ≤ L) :
    (∑ f : A → Choice U, c f * multPow L (matchingCoeff false i left f) k) =
    ∑ f : A → Choice U, c f * multPow L (scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f)) k := by
  classical
  apply Finset.sum_congr rfl
  intro f _
  by_cases hc : c f = 0
  · simp [hc]
  · obtain ⟨hInf,hZero⟩ := uniform_cutoff i left f L E H k hi (hf f hc) hU
    rw [fixed_matching_partial i left f L k hOrd hInf hZero]

theorem weighted_full {U : State} {A : Type*} [Fintype A] [DecidableEq A] {n : Nat}
    (i : Position A (Fin (n+1)) → Nat) (left : A → Bool) (c : (A → Choice U) → Int)
    (L E H : Nat) (k : Int) (hi : ∀ x, i x ≤ H)
    (hf : ∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) = L+1) :
    (∑ f : A → Choice U, c f * multPow L (matchingCoeff false i left f) k) -
    (∑ f : A → Choice U, c f * multPow L (scaleCoeff ((-1:Int)^(n+1)) (matchingCoeff true i left f)) k) =
    (∑ f : A → Choice U, c f * residualWeight i f) *
    pairWeights (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) := by
  classical
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hc : c f = 0
  · simp [hc]
  · obtain ⟨hInf,hZero⟩ := uniform_cutoff i left f L E H k hi (hf f hc) hU
    rw [← mul_sub, fixed_matching_full i left f L k hOrd hInf hZero]
    ring

theorem weighted_empty {U : State} {A : Type*} [Fintype A] [DecidableEq A]
    (i : Position A (Fin 0) → Nat) (left : A → Bool) (c : (A → Choice U) → Int)
    (L : Nat) (k : Int) :
    (∑ f : A → Choice U, c f * multPow L (matchingCoeff false i left f) k) =
    ∑ f : A → Choice U, c f * multPow L (scaleCoeff ((-1:Int)^0) (matchingCoeff true i left f)) k := by
  classical
  apply Finset.sum_congr rfl
  intro f _
  apply congrArg (c f * ·)
  apply congrArg (fun z => multPow L z k)
  funext v
  unfold scaleCoeff
  simp only [pow_zero,one_mul]
  unfold matchingCoeff
  apply Finset.sum_congr rfl
  intro g _
  have h : expand false f g = expand true f g := by
    funext x
    cases x with
    | inl a => rfl
    | inr p => exact Fin.elim0 p.1
  unfold matchingPower matchingWeight
  rw [h]



end CrossingGlobalResidue
namespace CrossingGlobalResidue
open ShiftedWick TaggedWick CrossingMatching
theorem residual_mode_grade (P : Tag → Bool) (xs : List Tag) (α β : State) (E : Nat)
    (hα : W α ≤ E) (hβ : W β ≤ E)
    (h : (signedNormalEval P xs (Finsupp.single β 1)) α ≠ 0) :
    ∀ x ∈ xs, x.2 ≤ E := by
  intro x hx
  have hh := mode_of_eval P xs α β h x hx
  cases hp : P x
  · exact (mode_le_grade β x.2 (by simpa [hp] using hh)).trans hβ
  · exact (mode_le_grade α x.2 (by simpa [hp] using hh)).trans hα

theorem common_window {U : State} {A : Type*} [Fintype A] (N E H L : Nat) (k : Int)
    (hN : Fintype.card A ≤ N)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+N*(E+H+1)+H → r∈U) :
    ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U := by
  intro r hr
  apply hU
  exact hr.trans (by gcongr)


end CrossingGlobalResidue
namespace CrossingGlobalResidue
open ShiftedWick CrossingMatching
theorem full_permutation_sum {H m : Nat} (i j : ↥(CrossingPascal.Layer H m))
    (α β : State) (F G : Equiv.Perm (Fin m) → Int)
    (h : ∀ σ, F σ - G σ =
      ((-1:Int)^(m*(m-1)/2) * (Equiv.Perm.sign σ : Int)) *
      pairWeights (fullPairs i j σ) * (if α=β then 1 else 0)) :
    (∑ σ, F σ) - (∑ σ, G σ) =
      CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  classical
  rw [← Finset.sum_sub_distrib, ← full_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun σ _ => h σ)

theorem split_matching_sum {H m : Nat} (i j : ↥(CrossingPascal.Layer H m))
    (α β : State) {R : Type*} [Fintype R]
    (f g : R → Int) (F G : Equiv.Perm (Fin m) → Int)
    (hp : ∀ r, f r = g r)
    (hf : ∀ σ, F σ - G σ =
      ((-1:Int)^(m*(m-1)/2) * (Equiv.Perm.sign σ : Int)) *
      pairWeights (fullPairs i j σ) * (if α=β then 1 else 0)) :
    (∑ r, f r) + (∑ σ, F σ) - ((∑ r, g r) + ∑ σ, G σ) =
      CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  rw [show (∑ r, f r) = ∑ r, g r from Finset.sum_congr rfl (fun r _ => hp r)]
  rw [add_sub_add_left_eq_sub]
  exact full_permutation_sum i j α β F G hf

end CrossingGlobalResidue



open scoped BigOperators
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout
theorem normalInv_map (P : Tag → Bool) (xs : List Tag) :
    inversionCount (xs.map fun t => if P t then Op.create t.2 else Op.delete t.2) =
      normalInv P xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : (fun t : Tag => isCreate (if P t then Op.create t.2 else Op.delete t.2)) = P := by
      funext t; cases h : P t <;> simp [h,isCreate]
    simp only [List.map_cons,inversionCount,normalInv,ih,List.filter_map,Function.comp_def,
      List.length_map,hh]
    rw [congrFun hh x]
theorem left_ops_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    ((blockLeft (joinAssign f g)).map fun t =>
       if polarity (joinAssign f g) t then Op.create t.2 else Op.delete t.2) =
      (fields U I f).map Prod.snd := by
  simp only [blockLeft,List.map_ofFn,fields,listAssignment,Function.comp_def]
  congr 1
  funext x
  rw [polarity_left]
  simp [tagLeft,joinAssign,op]
theorem right_ops_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    ((blockRight (joinAssign f g)).map fun t =>
       if polarity (joinAssign f g) t then Op.create t.2 else Op.delete t.2) =
      (fields U J g).map Prod.snd := by
  simp only [blockRight,List.map_ofFn,fields,listAssignment,Function.comp_def]
  congr 1
  funext x
  rw [polarity_right]
  simp [tagRight,joinAssign,op]
theorem inv_left_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    inversionCount ((fields U I f).map Prod.snd) =
      normalInv (polarity (joinAssign f g)) (blockLeft (joinAssign f g)) := by
  rw [←left_ops_join f g,normalInv_map]
theorem inv_right_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    inversionCount ((fields U J g).map Prod.snd) =
      normalInv (polarity (joinAssign f g)) (blockRight (joinAssign f g)) := by
  rw [←right_ops_join f g,normalInv_map]

end CrossingJoin
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout

theorem creates_left_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    (blockLeft (joinAssign f g)).filter (polarity (joinAssign f g)) = creates 0 f := by
  simp only [blockLeft,creates,List.ofFn_eq_map,List.map_id_fun',id_eq,List.filter_map]
  congr 1
  · funext x
    simp [tagLeft,joinAssign]
  · apply List.filter_congr
    intro x _
    simp [Function.comp_def,joinAssign]

theorem deletes_right_join {U I J : State} (f : Assign U I) (g : Assign U J) :
    (blockRight (joinAssign f g)).filter (fun t => !polarity (joinAssign f g) t) =
      deletes (I.sort (·≤·)).length g := by
  simp only [blockRight,deletes,List.ofFn_eq_map,List.map_id_fun',id_eq,List.filter_map]
  congr 1
  · funext x
    simp [tagRight,joinAssign]
  · apply List.filter_congr
    intro x _
    simp [Function.comp_def,joinAssign]

noncomputable def canonicalScalar {n m : Nat} (f : Assignment n m) (M : GlobalMatching n m)
    (h : GlobalCompatible f M) (α β : State) : Int :=
  ((posSign (flattenPairs (globalBranch f M h).pairs++residual f M) •
     signedNormalEval (polarity f) (residual f M)) (Finsupp.single β 1)) α

theorem pref_branch_canonical {U I J : State} (f : Assign U I) (g : Assign U J)
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (h : GlobalCompatible (joinAssign f g) M) (α β : State) :
    pref (fields U I f) * pref (fields U J g) *
      liftedBranchWeight (joinAssign f g)
        (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) M =
    ((fields U I f).map (fun t => gbinom t.2 t.1)).prod *
      ((fields U J g).map (fun t => gbinom t.2 t.1)).prod *
      canonicalScalar (joinAssign f g) M h α β := by
  have he := global_canonical_eval (joinAssign f g) M h
  dsimp only at he
  rw [creates_left_join,deletes_right_join] at he
  have he' := congrArg (fun x : EndFock => (x (Finsupp.single β 1)) α) he
  simp only [LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul,evalWord_coeff] at he'
  unfold canonicalScalar
  simp only [pref, liftedBranchWeight, dif_pos h,branchValue,inv_left_join f g,inv_right_join f g]
  simp only [LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul,List.map_map,Function.comp_def]
  rw [← he',pow_add]
  ring

end CrossingJoin

namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout

theorem canonicalScalar_independent {n m : Nat} (f g : Assignment n m) (M : GlobalMatching n m)
    (hf : GlobalCompatible f M) (hg : GlobalCompatible g M)
    (h : ∀ i : Fin (n+m), ¬ matchedPos M i.val → f i = g i)
    (α β : State) :
    canonicalScalar f M hf α β = canonicalScalar g M hg α β := by
  exact congrArg (fun x : EndFock => (x (Finsupp.single β 1)) α)
    (canonical_scalar_independent f g M hf hg h)

theorem canonicalScalar_reverse {n m : Nat} (f : Assignment n m) (g : Assignment m n)
    (M : GlobalMatching n m) (hf : GlobalCompatible f M)
    (hg : GlobalCompatible g (swappedMatching M))
    (hl : ∀ j : Fin m, (g (Fin.castAdd n j)).2 = (f (Fin.natAdd n j)).2)
    (hr : ∀ i : Fin n, (g (Fin.natAdd m i)).2 = (f (Fin.castAdd m i)).2)
    (hpl : ∀ j : Fin m, ¬matchedPos (swappedMatching M) j.val →
      (g (Fin.castAdd n j)).1 = (f (Fin.natAdd n j)).1)
    (hpr : ∀ i : Fin n, ¬matchedPos (swappedMatching M) (m+i.val) →
      (g (Fin.natAdd m i)).1 = (f (Fin.castAdd m i)).1)
    (α β : State) :
    canonicalScalar g (swappedMatching M) hg α β =
      (-1:Int)^(n*m+M.card) * canonicalScalar f M hf α β := by
  have he := congrArg (fun x : EndFock => (x (Finsupp.single β 1)) α)
    (global_canonical_reverse f g M hf hg hl hr hpl hpr)
  simpa only [canonicalScalar, LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul] using he


end CrossingJoin



namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout

theorem not_matched_iff {n m : Nat} (M : GlobalMatching n m) (x : Fin (n+m)) :
    ¬ matchedPos M x.val ↔ ¬ CrossingLayout.matched M x := by
  unfold matchedPos CrossingLayout.matched
  simp only [Fin.ext_iff]
  push_neg
  rfl

noncomputable def expandOn {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (pol : Bool) (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) :
    Fin (n+m) → Choice U := expand pol f g ∘ (layout M hv).symm

theorem expandOn_compatible {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) :
    GlobalCompatible (assignmentOf (expandOn M hv false f g)) M := by
  rw [compatible_layout M hv]
  exact ((matchingEquivOn U (Residual M) (PairIdx M) (Fin (n+m)) (layout M hv) false) (f,g)).2

theorem expandOn_opposite {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) :
    OppositeCompatible (assignmentOf (expandOn M hv true f g)) M := by
  rw [opposite_layout M hv]
  exact ((matchingEquivOn U (Residual M) (PairIdx M) (Fin (n+m)) (layout M hv) true) (f,g)).2

theorem expandOn_residual {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (pol : Bool) (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) (a : Residual M) :
    expandOn M hv pol f g a.val = f a := by
  have h : layout M hv (.inl a) = a.val := rfl
  rw [←h]
  simp [expandOn,Function.comp_def,expand]

theorem expand_scalar_independent {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g g' : PairIdx M → {r : Nat // r ∈ U}) (α β : State) :
    canonicalScalar (assignmentOf (expandOn M hv false f g)) M
      (expandOn_compatible M hv f g) α β =
    canonicalScalar (assignmentOf (expandOn M hv false f g')) M
      (expandOn_compatible M hv f g') α β := by
  apply canonicalScalar_independent
  intro x hx
  let a : Residual M := ⟨x,(not_matched_iff M x).mp hx⟩
  change (assignmentOf (expandOn M hv false f g)) a.val =
    (assignmentOf (expandOn M hv false f g')) a.val
  unfold assignmentOf
  rw [expandOn_residual,expandOn_residual]

end CrossingJoin

namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout

theorem expandOn_modes {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) (x : Fin (n+m)) :
    (expandOn M hv false f g x).2 = (expandOn M hv true f g x).2 := by
  unfold expandOn
  simp only [Function.comp_apply]
  cases (layout M hv).symm x with
  | inl a => rfl
  | inr p => rfl

theorem reverse_compatible {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) :
    GlobalCompatible (swappedAssignment (assignmentOf (expandOn M hv true f g))) (swappedMatching M) :=
  (swapped_global _ _).2 (expandOn_opposite M hv f g)

theorem expand_scalar_reverse {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r ∈ U}) (α β : State) :
    canonicalScalar (swappedAssignment (assignmentOf (expandOn M hv true f g))) (swappedMatching M)
      (reverse_compatible M hv f g) α β =
    (-1:Int)^(n*m+M.card) * canonicalScalar (assignmentOf (expandOn M hv false f g))
      M (expandOn_compatible M hv f g) α β := by
  apply canonicalScalar_reverse
  · intro j
    simp [swappedAssignment,assignmentOf,expandOn_modes]
  · intro i
    simp [swappedAssignment,assignmentOf,expandOn_modes]
  · intro j hj
    have hj' : ¬ matchedPos M (n+j.val) := by
      intro hm
      apply hj
      rcases hm with ⟨p,hp,hh|hh⟩
      · omega
      · exact ⟨(p.2,p.1), by simpa [swappedMatching] using hp, Or.inl (by simpa using Nat.add_left_cancel hh)⟩
    let a : Residual M := ⟨Fin.natAdd n j,(not_matched_iff M _).mp hj'⟩
    simp only [swappedAssignment,Fin.addCases_left,assignmentOf]
    change (expandOn M hv true f g a.val).1 = (expandOn M hv false f g a.val).1
    rw [expandOn_residual,expandOn_residual]
  · intro i hi
    have hi' : ¬ matchedPos M i.val := by
      intro hm
      apply hi
      rcases hm with ⟨p,hp,hh|hh⟩
      · exact ⟨(p.2,p.1), by simpa [swappedMatching] using hp, Or.inr (by simpa using congrArg (fun x : Nat => m+x) hh)⟩
      · omega
    let a : Residual M := ⟨Fin.castAdd m i,(not_matched_iff M _).mp hi'⟩
    simp only [swappedAssignment,Fin.addCases_right,assignmentOf]
    change (expandOn M hv true f g a.val).1 = (expandOn M hv false f g a.val).1
    rw [expandOn_residual,expandOn_residual]

end CrossingJoin





namespace CrossingForward
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin
open scoped BigOperators

theorem expanded_power {U : State} {n m : Nat} (M : GlobalMatching n m)
    (hv : GlobalValid M) (pol : Bool) (u : Fin n → Nat) (v : Fin m → Nat)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ p : Fin n, leftExp (u p) (op (expandOn M hv pol f g (Fin.castAdd m p)))) =
      matchingPower pol (fieldDeriv M hv u v) residualLeft f g := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  let F : Fin (n+m) → Int := fun x =>
    if x.val<n then leftExp (Fin.addCases u v x) (op (expandOn M hv pol f g x)) else 0
  calc
    _ = ∑ x : Fin (n+m), F x := by
      rw [Fin.sum_univ_add]
      simp only [F,Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,↓reduceIte,Fin.addCases_left]
      have hz : (∑ x : Fin m, if n+x.val<n then
          leftExp (Fin.addCases u v (Fin.natAdd n x))
            (op (expandOn M hv pol f g (Fin.natAdd n x))) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [Nat.not_lt_of_ge (Nat.le_add_right n x.val)]
      rw [hz,add_zero]
    _ = ∑ x : Position (Residual M) (PairIdx M), F (layout M hv x) :=
      (Equiv.sum_comp (layout M hv) F).symm
    _ = _ := by
      unfold matchingPower
      apply Finset.sum_congr rfl
      intro x _
      have hx : expandOn M hv pol f g (layout M hv x) = expand pol f g x := by
        simp [expandOn,Function.comp_def]
      unfold F fieldDeriv
      simp only [Function.comp_apply,hx]
      cases x with
      | inl a =>
        change (if a.val.val<n then _ else _) = (if residualLeft a then _ else _)
        simp [residualLeft]
      | inr pb =>
        obtain ⟨p,b⟩ := pb
        cases b
        · rw [layout_pair_left]
          simp [Fin.isLt]
        · rw [layout_pair_right]
          simp [Nat.not_lt_of_ge (Nat.le_add_right n _)]

theorem expanded_weight {U : State} {n m : Nat} (M : GlobalMatching n m)
    (hv : GlobalValid M) (pol : Bool) (u : Fin n → Nat) (v : Fin m → Nat)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∏ p : Fin n, gbinom (op (expandOn M hv pol f g (Fin.castAdd m p))) (u p)) *
    (∏ q : Fin m, gbinom (op (expandOn M hv pol f g (Fin.natAdd n q))) (v q)) =
      matchingWeight pol (fieldDeriv M hv u v) f g := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  let F : Fin (n+m) → Int := fun x =>
    gbinom (op (expandOn M hv pol f g x)) (Fin.addCases u v x)
  calc
    _ = ∏ x : Fin (n+m), F x := by rw [Fin.prod_univ_add]; simp [F]
    _ = ∏ x : Position (Residual M) (PairIdx M), F (layout M hv x) :=
      (Equiv.prod_comp (layout M hv) F).symm
    _ = _ := by
      unfold matchingWeight
      apply Finset.prod_congr rfl
      intro x _
      have hx : expandOn M hv pol f g (layout M hv x) = expand pol f g x := by
        simp [expandOn,Function.comp_def]
      simp only [F,fieldDeriv,Function.comp_apply,hx]




end CrossingForward

namespace CrossingForward
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin
open scoped BigOperators

noncomputable def integrand {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (α β : State) (k : Int) (f : Assign U I) (g : Assign U J) : Int :=
  (if fieldPow (fields U I f) = k then
    pref (fields U I f) * pref (fields U J g) else 0) *
  liftedBranchWeight (joinAssign f g)
    (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) M

theorem integrand_incompatible {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (α β : State) (k : Int) (f : Assign U I) (g : Assign U J)
    (hn : ¬ GlobalCompatible (joinAssign f g) M) :
    integrand M α β k f g = 0 := by simp [integrand,liftedBranchWeight,hn]

theorem integrand_compatible {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (α β : State) (k : Int) (f : Assign U I) (g : Assign U J)
    (h : GlobalCompatible (joinAssign f g) M) :
    integrand M α β k f g =
      (if fieldPow (fields U I f)=k then
        (∏ p, gbinom (op (f p)) ((I.sort (·≤·)).get p)) *
        (∏ q, gbinom (op (g q)) ((J.sort (·≤·)).get q)) else 0) *
      canonicalScalar (joinAssign f g) M h α β := by
  unfold integrand
  split
  · rw [pref_branch_canonical f g M h α β]
    unfold fields
    rw [listAssignment_product,listAssignment_product]
  · simp

theorem join_of_splits {U I J : State}
    (h : Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U) :
    joinAssign (U:=U) (I:=I) (J:=J)
      (fun p => h (Fin.castAdd _ p)) (fun q => h (Fin.natAdd _ q)) = assignmentOf h := by
  rw [← assignmentOf_join]
  congr 1
  funext x
  refine Fin.addCases ?_ ?_ x <;> intro i <;> simp [joinChoice]

noncomputable def baseScalar {U : State} {n m : Nat} (M : GlobalMatching n m)
    (hv : GlobalValid M) (r : {r : Nat // r∈U})
    (f : Residual M → Choice U) (α β : State) : Int :=
  canonicalScalar (assignmentOf (expandOn M hv false f (fun _ => r))) M
    (expandOn_compatible M hv f (fun _ => r)) α β

theorem expanded_integrand {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length) (hv : GlobalValid M)
    (r : {r : Nat // r∈U}) (α β : State) (k : Int)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    let h := expandOn M hv false f g
    integrand (U:=U) (I:=I) (J:=J) M α β k
      (fun p => h (Fin.castAdd _ p)) (fun q => h (Fin.natAdd _ q)) =
      (if matchingPower false (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get)
        residualLeft f g=k then
        matchingWeight false (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get) f g
        else 0) * baseScalar M hv r f α β := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  dsimp only
  have hj := join_of_splits (U:=U) (I:=I) (J:=J) (expandOn M hv false f g)
  have hc : GlobalCompatible (joinAssign (U:=U) (I:=I) (J:=J)
      (fun p => expandOn M hv false f g (Fin.castAdd _ p))
      (fun q => expandOn M hv false f g (Fin.natAdd _ q))) M := by
    rw [hj]
    exact expandOn_compatible M hv f g
  rw [integrand_compatible M α β k _ _ hc]
  have hp := expanded_power M hv false (I.sort (·≤·)).get (J.sort (·≤·)).get f g
  have hw := expanded_weight M hv false (I.sort (·≤·)).get (J.sort (·≤·)).get f g
  unfold fieldPow fields
  rw [listAssignment_exponent,hp,hw]
  have hscalar : canonicalScalar
      (joinAssign (U:=U) (I:=I) (J:=J)
        (fun p => expandOn M hv false f g (Fin.castAdd _ p))
        (fun q => expandOn M hv false f g (Fin.natAdd _ q))) M hc α β =
      baseScalar M hv r f α β := by
    unfold baseScalar
    apply canonicalScalar_independent
    intro x hx
    rw [hj]
    let a : Residual M := ⟨x,(not_matched_iff M x).mp hx⟩
    change assignmentOf (expandOn M hv false f g) a.val =
      assignmentOf (expandOn M hv false f (fun _ => r)) a.val
    unfold assignmentOf
    rw [expandOn_residual,expandOn_residual]
  rw [hscalar]



end CrossingForward

namespace CrossingForward
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin
open scoped BigOperators

theorem forward_fixed {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length) (hv : GlobalValid M)
    (r : {r : Nat // r∈U}) (α β : State) (k : Int) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Assign U I, ∑ g : Assign U J, integrand M α β k f g) =
      ∑ f : Residual M → Choice U,
        baseScalar M hv r f α β *
        matchingCoeff false (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get)
          residualLeft f k := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  let X := Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U
  let P : X → Prop := CompatibleOn (layout M hv) false
  let F : X → Int := fun h => integrand (U:=U) (I:=I) (J:=J) M α β k
    (fun p => h (Fin.castAdd _ p)) (fun q => h (Fin.natAdd _ q))
  letI : Fintype {h : X // P h} := Fintype.ofFinite _
  letI : Fintype {h : X // ¬P h} := Fintype.ofFinite _
  have hz : (∑ h : {h : X // ¬P h}, F h.val)=0 := by
    apply Finset.sum_eq_zero
    intro h _
    unfold F
    apply integrand_incompatible
    rw [join_of_splits (U:=U) (I:=I) (J:=J),compatible_layout M hv]
    exact h.prop
  calc
    _ = ∑ h : X, F h := sum_join _ 
    _ = (∑ h : {h : X // P h}, F h.val) + ∑ h : {h : X // ¬P h}, F h.val :=
      by
        have hh := (Fintype.sum_subtype_add_sum_subtype P F).symm
        have h1 : Subtype.fintype P = (inferInstance : Fintype {x : X // P x}) := Subsingleton.elim _ _
        have h2 : Subtype.fintype (fun x : X => ¬ P x) =
            (inferInstance : Fintype {x : X // ¬ P x}) := Subsingleton.elim _ _
        rw [h1,h2] at hh
        exact hh
    _ = ∑ h : {h : X // P h}, F h.val := by rw [hz,add_zero]
    _ = ∑ f : Residual M → Choice U, ∑ g : PairIdx M → {r : Nat // r∈U},
        F (expandOn M hv false f g) := sum_matching_on (layout M hv) false F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      unfold matchingCoeff
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      unfold F
      rw [expanded_integrand M hv r α β k f g]
      ring

theorem forward_fixed_range {N : Nat} {I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length) (hv : GlobalValid M)
    (α β : State) (a : Nat) (s : Int) :
    let U := Finset.range (N+1)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Assign U I, ∑ g : Assign U J,
      (if fieldPow (fields U I f) = -((a:Int)+s+1) then
          pref (fields U I f) * pref (fields U J g) else 0) *
        liftedBranchWeight (joinAssign f g)
          (fun b => branchValue (creates 0 f) (deletes (I.sort (·≤·)).length g) b α β) M) =
      ∑ f : Residual M → Choice U,
        baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β *
        matchingCoeff false (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get)
          residualLeft f (-(a:Int)-s-1) := by
  simpa only [integrand,neg_add,sub_eq_add_neg,neg_neg,add_assoc] using
    forward_fixed (U:=Finset.range (N+1)) (I:=I) (J:=J) M hv
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ α β (-(a:Int)-s-1)




end CrossingForward

namespace CrossingForward
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout CrossingJoin
open scoped BigOperators

noncomputable def forwardContribution (N : Nat) {I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (α β : State) (k : Int) : Int := by
  classical
  let U := Finset.range (N+1)
  letI : Fintype (Residual M) := Fintype.ofFinite _
  exact if hv : GlobalValid M then
    ∑ f : Residual M → Choice U,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β *
      matchingCoeff false (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get)
        residualLeft f k
    else 0

theorem rawPlus_layout {H E m N l : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*l+2=W i.val+W j.val)
    (hN : E≤N) (hNp : Int.toNat ((E:Int)+H+2*s)≤N) :
    CrossingAdapter.rawPlus (K:=Int) H E m (Int.toNat ((E:Int)+H+2*s)) s i j α β =
      ∑ a ∈ Finset.range (l+1), CrossingAdapter.binCoeff (W i.val) (W j.val) a *
        ∑ M ∈ fixedMatches (i.val.sort (·≤·)).length (j.val.sort (·≤·)).length,
          forwardContribution N M α.val β.val (-(a:Int)-s-1) := by
  classical
  rw [plus_raw_fixed i j α β hl hN hNp]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro M hM
  have hv : GlobalValid M := by
    simpa [fixedMatches] using hM
  simp only [forwardContribution,dif_pos hv]
  exact forward_fixed_range M hv α.val β.val a s



end CrossingForward


open scoped BigOperators
namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout
set_option maxHeartbeats 4000000
open Classical in
theorem reverse_reindex {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (F : Assign U I → Assign U J → Int) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Assign U I, ∑ g : Assign U J,
      if GlobalCompatible (joinAssign g f) (swappedMatching M) then F f g else 0) =
    ∑ f : Residual M → Choice U, ∑ g : PairIdx M → {r : Nat // r ∈ U},
      F (fun p => expandOn M hv true f g (Fin.castAdd _ p))
        (fun p => expandOn M hv true f g (Fin.natAdd _ p)) := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  rw [sum_join]
  let G : (Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U) → Int :=
    fun h => F (fun p => h (Fin.castAdd _ p)) (fun p => h (Fin.natAdd _ p))
  have he (h : Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U) :
      GlobalCompatible (joinAssign (fun p => h (Fin.natAdd _ p)) (fun p => h (Fin.castAdd _ p)))
        (swappedMatching M) ↔ CompatibleOn (layout M hv) true h := by
    rw [← join_swap,swapped_global]
    have hh : joinAssign (fun p => h (Fin.castAdd _ p)) (fun p => h (Fin.natAdd _ p)) = assignmentOf h := by
      rw [← assignmentOf_join]
      congr 1
      exact (joinChoices (U:=U) (I:=I) (J:=J)).right_inv h
    rw [hh,opposite_layout]
  simp_rw [he]
  change (∑ h, if CompatibleOn (layout M hv) true h then G h else 0) = _
  letI : Fintype {h : Fin ((I.sort (·≤·)).length+(J.sort (·≤·)).length) → Choice U //
      CompatibleOn (layout M hv) true h} := Fintype.ofFinite _
  change _ = ∑ f : Residual M → Choice U, ∑ g : PairIdx M → {r : Nat // r∈U}, G (expand true f g ∘ (layout M hv).symm)
  rw [← sum_matching_on (layout M hv) true G]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) G)

end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout
open Classical in
theorem reverse_actual_expanded {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (z : {r : Nat // r ∈ U}) (α β : State) (k : Int) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Assign U I, ∑ g : Assign U J,
      (if fieldPow (fields U I f) = k then pref (fields U J g) * pref (fields U I f) else 0) *
      liftedBranchWeight (joinAssign g f)
        (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β)
        (swappedMatching M)) =
    ∑ f : Residual M → Choice U, ∑ g : PairIdx M → {r : Nat // r∈U},
      let ff : Assign U I := fun p => expandOn M hv true f g (Fin.castAdd _ p)
      let gg : Assign U J := fun p => expandOn M hv true f g (Fin.natAdd _ p)
      (if fieldPow (fields U I ff) = k then
        ((fields U J gg).map (fun t => gbinom t.2 t.1)).prod *
        ((fields U I ff).map (fun t => gbinom t.2 t.1)).prod else 0) *
      ((-1:Int)^((I.sort (·≤·)).length*(J.sort (·≤·)).length+M.card) *
        canonicalScalar (assignmentOf (expandOn M hv false f (fun _ => z))) M
          (expandOn_compatible M hv f (fun _ => z)) α β) := by
  classical
  dsimp only
  let F : Assign U I → Assign U J → Int := fun f g =>
      (if fieldPow (fields U I f) = k then pref (fields U J g) * pref (fields U I f) else 0) *
      liftedBranchWeight (joinAssign g f)
        (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β)
        (swappedMatching M)
  calc
    _ = ∑ f : Assign U I, ∑ g : Assign U J,
      if GlobalCompatible (joinAssign g f) (swappedMatching M) then F f g else 0 := by
      apply Finset.sum_congr rfl; intro f _
      apply Finset.sum_congr rfl; intro g _
      by_cases h : GlobalCompatible (joinAssign g f) (swappedMatching M)
      · simp [F,h]
      · simp [F,h,liftedBranchWeight]
    _ = _ := by
      rw [reverse_reindex M hv F]
      apply Finset.sum_congr rfl; intro f _
      apply Finset.sum_congr rfl; intro g _
      let h := expandOn M hv true f g
      let ff : Assign U I := fun p => h (Fin.castAdd _ p)
      let gg : Assign U J := fun p => h (Fin.natAdd _ p)
      have hh : joinAssign ff gg = assignmentOf h := by
        rw [← assignmentOf_join]
        congr 1
        exact (joinChoices (U:=U) (I:=I) (J:=J)).right_inv h
      have hs : joinAssign gg ff = swappedAssignment (assignmentOf h) := by
        rw [← join_swap,hh]
      have hc : GlobalCompatible (joinAssign gg ff) (swappedMatching M) := by
        rw [hs]
        exact reverse_compatible M hv f g
      have he := pref_branch_canonical gg ff (swappedMatching M) hc α β
      have hr : canonicalScalar (joinAssign gg ff) (swappedMatching M) hc α β =
          (-1:Int)^((I.sort (·≤·)).length*(J.sort (·≤·)).length+M.card) *
          canonicalScalar (assignmentOf (expandOn M hv false f (fun _ => z))) M
            (expandOn_compatible M hv f (fun _ => z)) α β := by
        have hx := expand_scalar_reverse M hv f g α β
        rw [expand_scalar_independent M hv f g (fun _ => z) α β] at hx
        -- dependent proof irrelevance via equality of indexed applications
        exact (by
          convert hx using 1
          congr 1)
      dsimp only [F]
      change ((if fieldPow (fields U I ff)=k then _ else 0) * _) = _
      by_cases hk : fieldPow (fields U I ff)=k
      · rw [if_pos hk,if_pos hk,he,hr]
      · rw [if_neg hk,if_neg hk,zero_mul,zero_mul]

end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout
open Classical in
theorem reverse_actual_matching {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (z : {r : Nat // r ∈ U}) (α β : State) (k : Int) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    (∑ f : Assign U I, ∑ g : Assign U J,
      (if fieldPow (fields U I f) = k then pref (fields U J g) * pref (fields U I f) else 0) *
      liftedBranchWeight (joinAssign g f)
        (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β)
        (swappedMatching M)) =
    (-1:Int)^((I.sort (·≤·)).length*(J.sort (·≤·)).length+M.card) *
    ∑ f : Residual M → Choice U,
        canonicalScalar (assignmentOf (expandOn M hv false f (fun _ => z))) M
          (expandOn_compatible M hv f (fun _ => z)) α β *
        matchingCoeff true (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get) residualLeft f k := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  rw [reverse_actual_expanded M hv z α β k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold matchingCoeff
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  dsimp only
  have hp := CrossingForward.expanded_power M hv true (I.sort (·≤·)).get (J.sort (·≤·)).get f g
  have hw := CrossingForward.expanded_weight M hv true (I.sort (·≤·)).get (J.sort (·≤·)).get f g
  simp only [fields,listAssignment,fieldPow,List.map_ofFn,List.sum_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [hp,mul_comm (∏ q : Fin (J.sort (·≤·)).length, _),hw]
  split <;> ring


theorem reverse_sign_factor (m p wi wj a : Nat) :
    CrossingAdapter.minusCoeff m wi wj a * (-1:Int)^(m*m+p) =
      -(CrossingAdapter.binCoeff wi wj a) * (-1:Int)^p := by
  have h : (-1:Int)^(m+m*m) = 1 := by
    rw [show m+m*m=m*(m+1) by ring]
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨q,hq⟩ := hm
      rw [hq,← two_mul,pow_mul]
      norm_num
    · obtain ⟨q,hq⟩ := hm
      rw [show m+1 = 2*(q+1) by omega,← Nat.mul_assoc,Nat.mul_comm m 2,pow_mul]
      norm_num
  unfold CrossingAdapter.minusCoeff
  rw [pow_add]
  calc
    _ = -(CrossingAdapter.binCoeff wi wj a) * ((-1:Int)^(m+m*m)) * (-1:Int)^p := by rw [pow_add]; ring
    _ = _ := by rw [h,mul_one]

end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout
open Classical in
theorem reverse_fixed_signed {U I J : State}
    (M : GlobalMatching (I.sort (·≤·)).length (J.sort (·≤·)).length)
    (hv : GlobalValid M) (z : {r : Nat // r ∈ U}) (α β : State) (s : Int)
    (a m : Nat) (hi : (I.sort (·≤·)).length=m) (hj : (J.sort (·≤·)).length=m) :
    letI : Fintype (Residual M) := Fintype.ofFinite _
    CrossingAdapter.minusCoeff m (W I) (W J) a *
      (∑ f : Assign U I, ∑ g : Assign U J,
      (if fieldPow (fields U I f) = -((a:Int)+s+1) then pref (fields U J g) * pref (fields U I f) else 0) *
      liftedBranchWeight (joinAssign g f)
        (fun b => branchValue (creates 0 g) (deletes (J.sort (·≤·)).length f) b α β)
        (swappedMatching M)) =
    -(CrossingAdapter.binCoeff (W I) (W J) a) *
      ∑ f : Residual M → Choice U,
        canonicalScalar (assignmentOf (expandOn M hv false f (fun _ => z))) M
          (expandOn_compatible M hv f (fun _ => z)) α β *
        scaleCoeff ((-1:Int)^M.card)
          (matchingCoeff true (fieldDeriv M hv (I.sort (·≤·)).get (J.sort (·≤·)).get) residualLeft f) (-((a:Int)+s+1)) := by
  classical
  letI : Fintype (Residual M) := Fintype.ofFinite _
  rw [reverse_actual_matching M hv z α β, ← mul_assoc]
  have hs : CrossingAdapter.minusCoeff m (W I) (W J) a *
      (-1:Int)^((I.sort (·≤·)).length*(J.sort (·≤·)).length+M.card) =
      -(CrossingAdapter.binCoeff (W I) (W J) a) * (-1:Int)^M.card := by
    have hprod : (I.sort (·≤·)).length*(J.sort (·≤·)).length = m*m := congrArg₂ (· * ·) hi hj
    rw [hprod,reverse_sign_factor]
  rw [hs,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold scaleCoeff
  ring

end CrossingJoin

namespace CrossingJoin
open ShiftedWick CrossingMatching CrossingRaw TaggedWick GlobalWick CrossingLayout
open Classical in
theorem minus_raw_matching {H E m M l : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*l+2=W i.val+W j.val)
    (hM : E≤M) (hMm : Int.toNat ((E:Int)+H-2*s)≤M) :
    let U := Finset.range (M+1)
    let z : {r : Nat // r∈U} := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
    CrossingAdapter.rawMinus (K:=Int) H E m (Int.toNat ((E:Int)+H-2*s)) s i j α β =
      ∑ a ∈ Finset.range (l+1),
        ∑ N ∈ fixedMatches (i.val.sort (·≤·)).length (j.val.sort (·≤·)).length,
          if hv : GlobalValid N then (
            letI : Fintype (Residual N) := Fintype.ofFinite _;
            -(CrossingAdapter.binCoeff (W i.val) (W j.val) a) *
              ∑ f : Residual N → Choice U,
                canonicalScalar (assignmentOf (expandOn N hv false f (fun _ => z))) N
                  (expandOn_compatible N hv f (fun _ => z)) α.val β.val *
                scaleCoeff ((-1:Int)^N.card)
                  (matchingCoeff true (fieldDeriv N hv (i.val.sort (·≤·)).get (j.val.sort (·≤·)).get) residualLeft f)
                  (-((a:Int)+s+1)))
          else 0 := by
  classical
  dsimp only
  rw [minus_raw_fixed i j α β hl hM hMm]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_swap_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N hN
  have hv : GlobalValid N := by simpa [fixedMatches] using hN
  rw [dif_pos hv]
  have hi : (i.val.sort (·≤·)).length=m := by
    rw [Finset.length_sort]
    exact ((CrossingPascal.mem_Layer_iff i.val).mp i.property).2.2
  have hj : (j.val.sort (·≤·)).length=m := by
    rw [Finset.length_sort]
    exact ((CrossingPascal.mem_Layer_iff j.val).mp j.property).2.2
  exact reverse_fixed_signed N hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩ α.val β.val s a m hi hj

end CrossingJoin


namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue
open scoped BigOperators

theorem residual_tag_mem {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) (a : Residual M) :
    (a.val.val,(f a).2.val) ∈ residual (assignmentOf (expandOn M hv false f g)) M := by
  classical
  let F := assignmentOf (expandOn M hv false f g)
  have ha : ¬ matchedPos M a.val.val := (not_matched_iff M a.val).mpr a.prop
  unfold GlobalWick.residual
  apply List.mem_filter.mpr
  refine ⟨?_,by simpa using ha⟩
  have hmode : (F a.val).2 = (f a).2.val := by simp [F,assignmentOf,expandOn_residual]
  have htag : (a.val.val,(F a.val).2) ∈ blockLeft F ++ blockRight F := by
    refine Fin.addCases ?_ ?_ a.val
    · intro i; exact left_mem_block F i
    · intro j; exact right_mem_block F j
  change (_,_) ∈ blockLeft F ++ blockRight F
  rw [← hmode]
  exact htag

theorem residual_tag_polarity {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) (a : Residual M) :
    polarity (assignmentOf (expandOn M hv false f g)) (a.val.val,(f a).2.val) = (f a).1 := by
  simp [polarity,a.val.isLt,assignmentOf,expandOn_residual]

theorem canonical_mode_grade {U : State} {n m : Nat} (M : GlobalMatching n m) (hv : GlobalValid M)
    (f : Residual M → Choice U) (g : PairIdx M → {r : Nat // r∈U}) (α β : State) (E : Nat)
    (hα : W α≤E) (hβ : W β≤E)
    (hc : canonicalScalar (assignmentOf (expandOn M hv false f g)) M
      (expandOn_compatible M hv f g) α β ≠ 0) :
    ∀ a : Residual M, (f a).2.val≤E := by
  let F := assignmentOf (expandOn M hv false f g)
  have hEval : (signedNormalEval (polarity F) (residual F M) (Finsupp.single β 1)) α ≠ 0 := by
    intro hz
    apply hc
    unfold canonicalScalar
    simp only [LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul]
    change _ * (signedNormalEval (polarity F) (residual F M) (Finsupp.single β 1)) α = 0
    rw [hz,mul_zero]
  intro a
  exact residual_mode_grade _ _ α β E hα hβ hEval _ (residual_tag_mem M hv f g a)

theorem layer_deriv_bound {H m : Nat} (I : CrossingCut.X H m) (p : Fin (I.val.sort (·≤·)).length) :
    (I.val.sort (·≤·)).get p ≤ H := by
  have h := (CrossingPascal.mem_Layer_iff I.val).1 I.property
  have hm : (I.val.sort (·≤·)).get p ∈ I.val := by
    rw [← Finset.mem_sort (r := (·≤·))]
    exact List.get_mem _ _
  exact (mode_le_grade _ _ hm).trans h.2.1

theorem actual_fieldDeriv_bound {H m : Nat} (I J : CrossingCut.X H m)
    (M : GlobalMatching (I.val.sort (·≤·)).length (J.val.sort (·≤·)).length)
    (hv : GlobalValid M) :
    ∀ x, fieldDeriv M hv (fun p => (I.val.sort (·≤·)).get p)
       (fun p => (J.val.sort (·≤·)).get p) x ≤ H := by
  intro x
  unfold fieldDeriv
  simp only [Function.comp_apply]
  refine Fin.addCases ?_ ?_ (layout M hv x)
  · intro p
    simpa only [Fin.addCases_left] using layer_deriv_bound I p
  · intro p
    simpa only [Fin.addCases_right] using layer_deriv_bound J p

theorem residual_card_bound {n m : Nat} (M : GlobalMatching n m)
    [Fintype (Residual M)] : Fintype.card (Residual M) ≤ n+m := by
  simpa using Fintype.card_le_of_injective (fun a : Residual M => a.val) Subtype.val_injective

theorem actual_window {n m : Nat} (M : GlobalMatching n m)
    [Fintype (Residual M)] (E H L M0 : Nat) (k : Int)
    (hM0 : k.natAbs+L+(n+m)*(E+H+1)+H ≤ M0) :
    ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card (Residual M)*(E+H+1)+H →
      r∈Finset.range (M0+1) := by
  apply common_window (N:=n+m) E H L k (residual_card_bound M)
  intro r hr
  exact Finset.mem_range.mpr (by omega)








end CrossingJoin
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue

theorem actual_cutoff_hypotheses {H m : Nat} (I J : CrossingCut.X H m)
    (M : GlobalMatching (I.val.sort (·≤·)).length (J.val.sort (·≤·)).length)
    (hv : GlobalValid M) [Fintype (Residual M)]
    (α β : State) (E L M0 : Nat) (k : Int)
    (hα : W α≤E) (hβ : W β≤E)
    (hM0 : k.natAbs+L+((I.val.sort (·≤·)).length+(J.val.sort (·≤·)).length)*(E+H+1)+H≤M0) :
    let U := Finset.range (M0+1)
    let g0 : PairIdx M → {r : Nat // r∈U} := fun _ => ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let c := fun f : Residual M → Choice U =>
      canonicalScalar (assignmentOf (expandOn M hv false f g0)) M
        (expandOn_compatible M hv f g0) α β
    (∀ x, fieldDeriv M hv (fun p => (I.val.sort (·≤·)).get p)
       (fun p => (J.val.sort (·≤·)).get p) x ≤ H) ∧
    (∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E) ∧
    (∀ r : Nat, r ≤ k.natAbs+L+Fintype.card (Residual M)*(E+H+1)+H → r∈U) := by
  dsimp only
  refine ⟨actual_fieldDeriv_bound I J M hv,?_, actual_window M E H L M0 k hM0⟩
  intro f hf a
  exact canonical_mode_grade M hv f _ α β E hα hβ hf a


end CrossingJoin


set_option maxHeartbeats 4000000
open scoped BigOperators
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout

theorem residual_nil_full {m : Nat} (M : FullMatching m) (f : Assignment m m) :
    residual f M.val = [] := by
  classical
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have h := List.mem_filter.mp hx
  have hm : x.1 < m+m := by
    have hz : x.1 ∈ (blockLeft f++blockRight f).map Prod.fst := List.mem_map.mpr ⟨x,h.1,rfl⟩
    rw [blocks_positions] at hz
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hz
    rw [←hi]
    exact i.isLt
  have hnot : ¬ matchedPos M.val x.1 := by simpa using h.2
  exact ((not_matched_iff M.val ⟨x.1,hm⟩).mp hnot) (full_matched M ⟨x.1,hm⟩)

theorem full_pair_perm {m : Nat} (M : FullMatching m) (f : Assignment m m)
    (h : GlobalCompatible f M.val) :
    (globalBranch f M.val h).pairs.Perm
      (List.ofFn fun a : Fin m => (tagLeft f a, tagRight f ((partnerPerm M).symm a))) := by
  classical
  have hn : (List.ofFn fun a : Fin m => (tagLeft f a, tagRight f ((partnerPerm M).symm a))).Nodup :=
    List.nodup_ofFn.mpr (fun a b he => Fin.ext (congrArg (fun p : Tag×Tag => p.1.1) he))
  apply (List.perm_ext_iff_of_nodup (global_pairs_nodup f M.val h) hn).mpr
  intro p
  rw [← List.mem_toFinset,globalBranch_pairs_finset,Finset.mem_map,List.mem_ofFn]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have he : q.1 = partnerPerm M q.2 := (mem_graphMatching _ _).mp (by rwa [graph_partner])
    refine ⟨q.1,?_⟩
    have hq' : (partnerPerm M).symm q.1 = q.2 := by rw [he,Equiv.symm_apply_apply]
    rw [hq']; rfl
  · rintro ⟨a,rfl⟩
    refine ⟨(a,(partnerPerm M).symm a),?_,rfl⟩
    rw [←graph_partner M]
    exact (mem_graphMatching _ _).mpr (by simp)

theorem full_list_sign {m : Nat} (f : Assignment m m) (τ : Equiv.Perm (Fin m)) :
    posSign (flattenPairs (List.ofFn fun a : Fin m => (tagLeft f a, tagRight f (τ a)))) =
      ((-1:Int)^(m*(m-1)/2)) * (Equiv.Perm.sign τ : Int) := by
  let σ := fullMatch m τ
  have hpos : (flattenPairs (List.ofFn fun a : Fin m => (tagLeft f a, tagRight f (τ a)))).map Prod.fst =
      (List.ofFn fun i : Fin (m*2) => ((σ i).val,0)).map Prod.fst := by
    rw [List.map_ofFn,List.ofFn_mul]
    simp only [flattenPairs,List.map_flatMap,List.flatMap_map,List.ofFn_eq_map,Function.comp_apply]
    -- return to ofFn to compare the two pairs at each index
    change _ = _
    simp only [List.flatten_eq_flatMap]
    rw [List.flatMap_map]
    congr 1
    funext a
    simp only [Function.comp_apply,id_eq,List.map_cons,List.map_nil]
    change _ = (List.ofFn fun j : Fin 2 => (σ ⟨a.val*2+j.val,by omega⟩).val)
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    have h := fullMatch_pair m τ a
    have h0 : (⟨a.val * 2 + 0, by omega⟩ : Fin (m*2)) = finProdFinEquiv (a,0) := by apply Fin.ext; simp [finProdFinEquiv]; omega
    have h1 : (⟨a.val * 2 + 1, by omega⟩ : Fin (m*2)) = finProdFinEquiv (a,1) := by apply Fin.ext; simp [finProdFinEquiv]; omega
    change _ = [ (σ ⟨a.val*2+0,by omega⟩).val,(σ ⟨a.val*2+1,by omega⟩).val]
    rw [h0,h1]
    change _ = [(fullMatch m τ (finProdFinEquiv (a,0))).val,(fullMatch m τ (finProdFinEquiv (a,1))).val]
    rw [h.1,h.2]
    rfl
  rw [posSign_congr_fst hpos,posSign_perm_equiv,fullMatch_sign,Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

theorem canonicalScalar_full {m : Nat} (M : FullMatching m) (f : Assignment m m)
    (h : GlobalCompatible f M.val) (α β : State) :
    canonicalScalar f M.val h α β =
      ((-1:Int)^(m*(m-1)/2)) * (Equiv.Perm.sign (partnerPerm M) : Int) * (if α=β then 1 else 0) := by
  classical
  have hr := residual_nil_full M f
  have hn := layout_nodup f M.val h
  rw [hr,List.append_nil] at hn
  have hs := (pairs_perm_signed (full_pair_perm M f h)).numeric hn
  simp only [one_mul] at hs
  unfold canonicalScalar
  rw [hr,List.append_nil,←hs,full_list_sign]
  have hδ : signedNormalEval (polarity f) [] = 1 := by
    simp [signedNormalEval,TaggedWick.normalOps,normalInv,evalWord]
  rw [hδ]
  change ((((-1:Int)^(m*(m-1)/2) * (Equiv.Perm.sign ((partnerPerm M).symm) : Int)) •
    (Finsupp.single β 1 : Fock)) α) = _
  rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
  simp [Equiv.Perm.sign_inv,eq_comm]

end CrossingJoin
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout
open scoped BigOperators
theorem sum_fixed_residue {H m : Nat} (i j : ↥(CrossingPascal.Layer H m)) (α β : State)
    (F G : GlobalMatching m m → Int)
    (hp : ∀ M, GlobalValid M → M.card < m → F M = G M)
    (hf : ∀ σ : Equiv.Perm (Fin m), F (graphMatching σ) - G (graphMatching σ) =
      ((-1:Int)^(m*(m-1)/2)) * (Equiv.Perm.sign σ : Int) *
      pairWeights (pairList (graphMatching σ) (CrossingPascal.layerEnum i) (CrossingPascal.layerEnum j)) *
      (if α=β then 1 else 0)) :
    (∑ M ∈ fixedMatches m m, F M) - (∑ M ∈ fixedMatches m m, G M) =
      CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hs : fullMatches m ⊆ fixedMatches m m := by
    intro M h
    have hh := (mem_fullMatches M).mp h
    simp [fixedMatches,hh.1]
  rw [← Finset.sum_subset hs (fun M hm hnot => by
    have hv : GlobalValid M := by simpa [fixedMatches] using hm
    have hlt : M.card < m := by
      have hc := card_le_first M hv
      by_contra hn
      exact hnot ((mem_fullMatches M).mpr ⟨hv,by omega⟩)
    exact sub_eq_zero.mpr (hp M hv hlt))]
  rw [full_matching_sum, ← full_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hf,graph_layer_weight]

end CrossingJoin
namespace CrossingJoin
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout
open Classical in
theorem full_residual_weighted {m : Nat} (M : FullMatching m) (U : State)
    (z : {r : Nat // r∈U}) (α β : State)
    (i : Position (Residual M.val) (PairIdx M.val) → Nat) :
    letI : Fintype (Residual M.val) := Fintype.ofFinite _
    (∑ f : Residual M.val → Choice U,
      canonicalScalar (assignmentOf (expandOn M.val M.prop.1 false f (fun _ => z))) M.val
        (expandOn_compatible M.val M.prop.1 f (fun _ => z)) α β *
      residualWeight i f) =
    ((-1:Int)^(m*(m-1)/2)) * (Equiv.Perm.sign (partnerPerm M) : Int) * (if α=β then 1 else 0) := by
  classical
  letI : Fintype (Residual M.val) := Fintype.ofFinite _
  letI : IsEmpty (Residual M.val) := full_residual_empty M
  simp only [canonicalScalar_full M]
  have hz : (Finset.univ : Finset (Residual M.val)) = ∅ := Finset.univ_eq_empty
  simp [residualWeight,hz,Fintype.card_fun]

end CrossingJoin



open scoped BigOperators
namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward

noncomputable def term (N : Nat) {n m : Nat} (u : Fin n → Nat) (v : Fin m → Nat)
    (M : GlobalMatching n m) (α β : State) (pol : Bool) (k : Int) : Int := by
  classical
  let U := Finset.range (N+1)
  letI : Fintype (Residual M) := Fintype.ofFinite _
  exact if hv : GlobalValid M then
    ∑ f : Residual M → Choice U,
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β *
      (if pol then scaleCoeff ((-1:Int)^M.card)
          (matchingCoeff true (fieldDeriv M hv u v) residualLeft f) k
       else matchingCoeff false (fieldDeriv M hv u v) residualLeft f k)
    else 0

theorem multPow_term (N : Nat) {n m : Nat} (u : Fin n → Nat) (v : Fin m → Nat)
    (M : GlobalMatching n m) (hv : GlobalValid M) (α β : State) (pol : Bool) (L : Nat) (k : Int) :
    let U := Finset.range (N+1)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    multPow L (term N u v M α β pol) k =
      ∑ f : Residual M → Choice U,
        baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β *
        multPow L (if pol then scaleCoeff ((-1:Int)^M.card)
          (matchingCoeff true (fieldDeriv M hv u v) residualLeft f)
        else matchingCoeff false (fieldDeriv M hv u v) residualLeft f) k := by
  classical
  dsimp only
  rw [mulPow_eq_sum]
  unfold term
  simp only [dif_pos hv]
  simp_rw [mulPow_eq_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro a _
  split <;> ring

end CrossingLast

namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward
theorem partial_dispatch {U : State} {A : Type*} [Fintype A] [DecidableEq A] {q : Nat}
    (i : Position A (Fin q) → Nat) (left : A → Bool) (c : (A → Choice U) → Int)
    (L E H : Nat) (k : Int) (hi : ∀ x, i x ≤ H)
    (hf : ∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) ≤ L) :
    (∑ f : A → Choice U, c f * multPow L (matchingCoeff false i left f) k) =
    ∑ f : A → Choice U, c f * multPow L (scaleCoeff ((-1:Int)^q) (matchingCoeff true i left f)) k := by
  cases q with
  | zero => exact weighted_empty i left c L k
  | succ q => exact weighted_partial i left c L E H k hi hf hU hOrd

theorem full_dispatch {U : State} {A : Type*} [Fintype A] [DecidableEq A] {q : Nat}
    (hq : 0<q) (i : Position A (Fin q) → Nat) (left : A → Bool) (c : (A → Choice U) → Int)
    (L E H : Nat) (k : Int) (hi : ∀ x, i x ≤ H)
    (hf : ∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E)
    (hU : ∀ r : Nat, r ≤ k.natAbs+L+Fintype.card A*(E+H+1)+H → r∈U)
    (hOrd : pairOrder (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) = L+1) :
    (∑ f : A → Choice U, c f * multPow L (matchingCoeff false i left f) k) -
    (∑ f : A → Choice U, c f * multPow L (scaleCoeff ((-1:Int)^q) (matchingCoeff true i left f)) k) =
    (∑ f : A → Choice U, c f * residualWeight i f) *
    pairWeights (tuplePairs (fun p => i (.inr (p,false))) (fun p=>i (.inr (p,true)))) := by
  cases q with
  | zero => omega
  | succ q => exact weighted_full i left c L E H k hi hf hU hOrd
end CrossingLast

namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward
def cutoffOK (N E H L : Nat) (k : Int) {n m : Nat} (u : Fin n → Nat) (v : Fin m → Nat)
    (α β : State) : Prop := by
  classical
  exact ∀ (M : GlobalMatching n m) (hv : GlobalValid M),
    let U := Finset.range (N+1)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    let c := fun f : Residual M → Choice U =>
      baseScalar M hv ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f α β
    (∀ x, fieldDeriv M hv u v x ≤ H) ∧
    (∀ f, c f ≠ 0 → ∀ a, (f a).2.val ≤ E) ∧
    (∀ r : Nat, r ≤ k.natAbs+L+Fintype.card (Residual M)*(E+H+1)+H → r∈U)

theorem generic_matching (N E H L : Nat) (k : Int) {m : Nat} (hm : 0<m)
    (u v : Fin m → Nat) (α β : State)
    (hgrade : 2*L+2 = (∑ i, (2*u i+1)) + ∑ j,(2*v j+1))
    (hcut : cutoffOK N E H L k u v α β) :
    (∑ M ∈ fixedMatches m m, multPow L (term N u v M α β false) k) -
      (∑ M ∈ fixedMatches m m, multPow L (term N u v M α β true) k) =
    ∑ σ : Equiv.Perm (Fin m), ((-1:Int)^(m*(m-1)/2)) *
      (Equiv.Perm.sign σ : Int) * pairWeights (pairList (graphMatching σ) u v) *
      (if α=β then 1 else 0) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hsub : fullMatches m ⊆ fixedMatches m m := by
    intro M h
    have hh := (mem_fullMatches M).mp h
    simp [fixedMatches,hh.1]
  rw [← Finset.sum_subset hsub (fun M hM hn => by
    have hv : GlobalValid M := by simpa [fixedMatches] using hM
    have hc := card_le_first M hv
    have hlt : M.card < m := by
      by_contra hn'
      exact hn ((mem_fullMatches M).mpr ⟨hv,by omega⟩)
    letI : Fintype (Residual M) := Fintype.ofFinite _
    rw [multPow_term N u v M hv, multPow_term N u v M hv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hd := hcut M hv
    dsimp only at hd
    obtain ⟨hi,hf,hU⟩ := hd
    rw [sub_eq_zero]
    apply partial_dispatch (E:=E) (H:=H) <;> try assumption
    have ho := partial_pairOrder M hv hlt u v
    rw [← hgrade] at ho
    rw [tuplePairs, ← pairList_layout]
    omega)]
  rw [full_matching_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let M := graphFull σ
  have hv := M.prop.1
  have hc := M.prop.2
  change multPow L (term N u v M.val α β false) k -
    multPow L (term N u v M.val α β true) k = _
  letI : Fintype (Residual M.val) := Fintype.ofFinite _
  rw [multPow_term N u v M.val hv,multPow_term N u v M.val hv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hd := hcut M.val hv
  dsimp only at hd
  obtain ⟨hi,hf,hU⟩ := hd
  have hq : 0 < M.val.card := by omega
  have hOrd : pairOrder (tuplePairs
      (fun p => fieldDeriv M.val hv u v (.inr (p,false)))
      (fun p => fieldDeriv M.val hv u v (.inr (p,true)))) = L+1 := by
    rw [tuplePairs, ← pairList_layout]
    have ho := full_pairOrder M u v
    omega
  rw [full_dispatch hq _ _ _ L E H k hi hf hU hOrd]
  rw [tuplePairs, ← pairList_layout]
  have hh := full_residual_weighted M (Finset.range (N+1))
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ α β (fieldDeriv M.val hv u v)
  change (∑ f : Residual M.val → Choice (Finset.range (N+1)), _)=_ at hh
  simp only [baseScalar] 
  rw [hh, show partnerPerm M = σ from partner_graph σ]
  change _ * pairWeights (pairList (graphMatching σ) u v) = _
  ring

end CrossingLast

namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward
theorem generic_cast (N E H L : Nat) (k : Int) {m n p : Nat} (hm : 0<m)
    (i j : ↥(CrossingPascal.Layer H m)) (α β : State)
    (u : Fin n → Nat) (v : Fin p → Nat) (hn : n=m) (hp : p=m)
    (hu : ∀ t : Fin m, u (Fin.cast hn.symm t) = CrossingPascal.layerEnum i t)
    (hv : ∀ t : Fin m, v (Fin.cast hp.symm t) = CrossingPascal.layerEnum j t)
    (hgrade : 2*L+2 = (∑ i, (2*u i+1)) + ∑ j,(2*v j+1))
    (hcut : cutoffOK N E H L k u v α β) :
    (∑ M ∈ fixedMatches n p, multPow L (term N u v M α β false) k) -
      (∑ M ∈ fixedMatches n p, multPow L (term N u v M α β true) k) =
    CrossingPascal.layerSigned Int i j * (if α=β then 1 else 0) := by
  subst n
  subst p
  have he : u = (CrossingPascal.layerEnum i : Fin m → Nat) := funext (by simpa using hu)
  have hf : v = (CrossingPascal.layerEnum j : Fin m → Nat) := funext (by simpa using hv)
  subst u
  subst v
  rw [generic_matching N E H L k hm _ _ α β hgrade hcut, ←Finset.sum_mul]
  simp_rw [graph_layer_weight]
  rw [full_sum]

end CrossingLast

namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward
theorem binCoeff_eq {wi wj L a : Nat} (h : 2*L+2=wi+wj) (ha : a≤L) :
    CrossingAdapter.binCoeff wi wj a = (-1:Int)^(L-a)*(L.choose a : Int) := by
  have hh : (wi+wj)/2-1=L := by omega
  have he : (wi+wj)%2=0 := by omega
  have ht : 2≤wi+wj := by omega
  simp [CrossingAdapter.binCoeff,hh,he,ht,ha]

theorem plus_to_term {H E m N L : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*L+2=W i.val+W j.val)
    (hN : E≤N) (hNp : Int.toNat ((E:Int)+H+2*s)≤N) :
    CrossingAdapter.rawPlus (K:=Int) H E m (Int.toNat ((E:Int)+H+2*s)) s i j α β =
      ∑ M ∈ fixedMatches (i.val.sort (·≤·)).length (j.val.sort (·≤·)).length,
        multPow L (term N (i.val.sort (·≤·)).get (j.val.sort (·≤·)).get M α.val β.val false) (-s-1) := by
  classical
  rw [rawPlus_layout i j α β hl hN hNp]
  simp_rw [mulPow_eq_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  apply Finset.sum_congr rfl
  intro a ha
  rw [binCoeff_eq hl (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  have harg : -(a:Int)-s-1 = -s-1-a := by ring
  rw [harg]
  rfl

theorem minus_to_term {H E m N L : Nat} {s : Int} (i j : CrossingCut.X H m)
    (α β : CrossingCut.Y E) (hl : 2*L+2=W i.val+W j.val)
    (hN : E≤N) (hNm : Int.toNat ((E:Int)+H-2*s)≤N) :
    CrossingAdapter.rawMinus (K:=Int) H E m (Int.toNat ((E:Int)+H-2*s)) s i j α β =
      -(∑ M ∈ fixedMatches (i.val.sort (·≤·)).length (j.val.sort (·≤·)).length,
        multPow L (term N (i.val.sort (·≤·)).get (j.val.sort (·≤·)).get M α.val β.val true) (-s-1)) := by
  classical
  rw [minus_raw_matching i j α β hl hN hNm]
  simp_rw [mulPow_eq_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro M hM
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hv : GlobalValid M := by simpa [fixedMatches] using hM
  rw [dif_pos hv,binCoeff_eq hl (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  unfold term
  rw [dif_pos hv]
  simp only [↓reduceIte,baseScalar]
  have harg : -((a:Int)+s+1) = -s-1-a := by ring
  rw [harg]
  ring


end CrossingLast

namespace CrossingLast
open ShiftedWick TaggedWick GlobalWick CrossingRaw CrossingMatching CrossingLayout CrossingGlobalResidue CrossingJoin CrossingForward

theorem grade_eq (I : State) : W I = 2*(∑ x ∈ I,x)+I.card := by
  classical
  unfold W
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp

theorem length_layer {H m : Nat} (i : CrossingCut.X H m) :
    (i.val.sort (·≤·)).length=m := by
  simpa using (CrossingPascal.mem_Layer_iff i.val).mp i.prop |>.2.2

theorem get_layer {H m : Nat} (i : CrossingCut.X H m) (t : Fin m) :
    (i.val.sort (·≤·)).get (Fin.cast (length_layer i).symm t) =
      CrossingPascal.layerEnum i t := by
  rfl

theorem sum_layer_grade {H m : Nat} (i : CrossingCut.X H m) :
    (∑ p : Fin (i.val.sort (·≤·)).length, (2*(i.val.sort (·≤·)).get p+1)) = W i.val := by
  classical
  rw [← Equiv.sum_comp (finCongr (length_layer i).symm)]
  simp only [finCongr_apply,get_layer]
  let j : ↥(CrossingPascal.Layer H m) := i
  change (∑ x : Fin m, (2*CrossingPascal.layerEnum j x+1)) = W j.val
  calc
    _ = ∑ x ∈ Finset.univ.image (CrossingPascal.layerEnum j), (2*x+1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => (CrossingPascal.layerEnum j).injective h)]
    _ = _ := by
      rw [show Finset.univ.image (CrossingPascal.layerEnum j) = j.val from
        Finset.image_orderEmbOfFin_univ _ _]
      rfl

theorem integerResidue : CrossingFinal.IntegerResidue := by
  classical
  intro H E m hm s hp hn i j α β
  have hci := (CrossingPascal.mem_Layer_iff i.val).mp i.prop |>.2.2
  have hcj := (CrossingPascal.mem_Layer_iff j.val).mp j.prop |>.2.2
  let L := (W i.val+W j.val)/2-1
  have hl : 2*L+2=W i.val+W j.val := by
    dsimp [L]
    rw [grade_eq i.val,grade_eq j.val,hci,hcj]
    omega
  let k := -s-1
  let N := E+Int.toNat ((E:Int)+H+2*s)+Int.toNat ((E:Int)+H-2*s)+
    k.natAbs+L+((i.val.sort (·≤·)).length+(j.val.sort (·≤·)).length)*(E+H+1)+H
  have hN : E≤N := by dsimp [N]; omega
  have hNp : Int.toNat ((E:Int)+H+2*s)≤N := by dsimp [N]; omega
  have hNm : Int.toNat ((E:Int)+H-2*s)≤N := by dsimp [N]; omega
  have hwindow : k.natAbs+L+((i.val.sort (·≤·)).length+(j.val.sort (·≤·)).length)*(E+H+1)+H≤N := by
    dsimp [N]
    omega
  have hα : W α.val≤E := by simpa [CrossingCut.States,CrossingCut.W,W] using (Finset.mem_filter.mp α.prop).2
  have hβ : W β.val≤E := by simpa [CrossingCut.States,CrossingCut.W,W] using (Finset.mem_filter.mp β.prop).2
  have hcut : cutoffOK N E H L k (i.val.sort (·≤·)).get (j.val.sort (·≤·)).get α.val β.val := by
    unfold cutoffOK
    intro M hv
    letI : Fintype (Residual M) := Fintype.ofFinite _
    simpa only [baseScalar] using actual_cutoff_hypotheses i j M hv α.val β.val E L N k hα hβ hwindow
  rw [plus_to_term i j α β hl hN hNp,minus_to_term i j α β hl hN hNm,←sub_eq_add_neg]
  have hres := generic_cast N E H L k hm
    (show ↥(CrossingPascal.Layer H m) from i) (show ↥(CrossingPascal.Layer H m) from j)
    α.val β.val (i.val.sort (·≤·)).get (j.val.sort (·≤·)).get (length_layer i) (length_layer j)
    (get_layer i) (get_layer j) (by rw [sum_layer_grade,sum_layer_grade]; exact hl) hcut
  change _ = _
  rw [hres]
  by_cases he : α=β
  · subst β; simp
  · have hn' : α.val≠β.val := fun h => he (Subtype.ext h)
    simp [he,hn']

end CrossingLast


theorem ShiftedCrossingIdentity : (
∀ (t u η : Real), 0 < t → 0 < u →
  let S := t ^ 2 + u ^ 2
  |η| < S →
  ∃ (n : Nat → Int) (dX dY : Nat → Nat)
    (errX errY errPlus errMinus : Nat → Real),
    let scale := fun j : Nat => (n j : Real)
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    Asymptotics.IsLittleO Filter.atTop errX scale ∧
    Asymptotics.IsLittleO Filter.atTop errY scale ∧
    Asymptotics.IsLittleO Filter.atTop errPlus scale ∧
    Asymptotics.IsLittleO Filter.atTop errMinus scale ∧
    (∀ j : Nat,
      0 < dX j ∧ 0 < dY j ∧
      Real.log (dX j : Real) = scale j * t + errX j ∧
      Real.log (dY j : Real) = scale j * u + errY j) ∧
    ∀ (K : Type*) [Field K] (j : Nat),
      let X := Fin (dX j)
      let Y := Fin (dY j)
      ∃ (Tplus Tminus : X → X → Y → Y → K),
        (∀ (xp xm : X) (yp ym : Y),
          (if xp = xm then (1 : K) else 0) * (if yp = ym then (1 : K) else 0) =
            Tplus xp xm yp ym + Tminus xp xm yp ym) ∧
        (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
          Tplus row.1 col.1 row.2 col.2)) : Real) ≤
            Real.exp (scale j * Real.sqrt (S + η) + errPlus j) ∧
        (Matrix.rank (Matrix.of (fun (row col : X × Y) =>
          Tminus row.1 col.1 col.2 row.2)) : Real) ≤
            Real.exp (scale j * Real.sqrt (S - η) + errMinus j)
) :=
(by
  intro t u η ht hu
  dsimp only
  intro hη
  exact CrossingFinal.assembled CrossingLast.integerResidue t u η ht hu hη)
