import Mathlib
import Proofs.MidpointInsertionCriterion

set_option maxHeartbeats 2000000

/- Source §12.1 p.52 equation (12.3), Sources/paper.tex lines 3840–3852, https://hexagonmath.org/pdf/2612.02867v1#page=52. The actual MIC.power/directSum/wire definitions from the registered prerequisite are used, with exact coordinate equivalences in both tensors. For each word the active binary indices at a and b are complementary, so one dimension is at most 2^r; the corresponding actual embedding supplies the wire. The small side tests that wire value, the other side decodes it and applies the original covector, and every party tests its word. This yields one contributing summand on common words and zero otherwise, including r=0, and preserves the literal palette 0/1/covector. The coordinate representation is an elaboration of the manuscript method, not a replacement premise. OpenAI Price/Movement.lean move_leg, actual source https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, Apache-2.0), inspires explicit dependent layout splitting only; no OpenAI theorem is imported, copied, or assumed. Only pinned Mathlib and compiled project-local MIC definitions supply the proof. No source defect identified. -/

noncomputable section
namespace MPR
open Classical SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]

abbrev Word (n : ℕ) := Fin n → Bool
def active (a b : B) {n : ℕ} (w : Word n) (q : Fin n) : B :=
  if w q then b else a
abbrev Bits (a b : B) {n : ℕ} (w : Word n) (i : B) :=
  (q : {q : Fin n // i = active a b w q}) → Fin 2
abbrev OldIdx (a b : B) (n : ℕ) (i : B) := Σ w : Word n, Bits a b w i
abbrev PIdx (n : ℕ) := Word n × (Fin n → Fin 2)

def oldBit (a b : B) {n : ℕ} {i : B} (x : OldIdx a b n i) (q : Fin n) : Fin 2 :=
  if h : i = active a b x.1 q then x.2 ⟨q,h⟩ else 0

def uval (a b : B) (n : ℕ) (t : PIdx n) (y : ∀ i, OldIdx a b n i) : k :=
  if (∀ i, (y i).1 = t.1) ∧ (∀ q, oldBit a b (y (active a b t.1 q)) q = t.2 q)
    then 1 else 0

abbrev WireBits (a b : B) (r : ℕ) (i : B) :=
  (q : {q : Fin r // i=a ∨ i=b}) → Fin 2
abbrev SIdx (a b : B) (r : ℕ) (i : B) := Word (2*r) × WireBits a b r i
def wireAtA (a b : B) (r : ℕ) (x : SIdx a b r a) (q : Fin r) : Fin 2 :=
  x.2 ⟨q,Or.inl rfl⟩
def wireAtB (a b : B) (r : ℕ) (x : SIdx a b r b) (q : Fin r) : Fin 2 :=
  x.2 ⟨q,Or.inr rfl⟩

def sval (a b : B) (r : ℕ) (x : ∀ i, SIdx a b r i) : k :=
  if (∀ i, (x i).1 = (x a).1) ∧
      (∀ q, wireAtA a b r (x a) q = wireAtB a b r (x b) q) then 1 else 0

abbrev U (a b : B) (r : ℕ) : Tensor (k:=k) (Option B) := MIC.power (MIC.Z a b) (2*r)
abbrev V (a b : B) (r : ℕ) : Tensor (k:=k) B := MIC.power (MIC.P a b) r

def ucoord (a b : B) (r : ℕ)
    (ep : Fin ((U (k:=k) a b r).1 none) ≃ PIdx (2*r))
    (eo : ∀ i : B, Fin ((U (k:=k) a b r).1 (some i)) ≃ OldIdx a b (2*r) i) :
    Prop := ∀ x : (j : Option B) → Fin ((U (k:=k) a b r).1 j),
      (U a b r).2 x = uval a b (2*r) (ep (x none)) (fun i => eo i (x (some i)))

def vcoord (a b : B) (r : ℕ)
    (e : ∀ i : B, Fin ((V (k:=k) a b r).1 i) ≃ SIdx a b r i) :
    Prop := ∀ x : (i : B) → Fin ((V (k:=k) a b r).1 i),
      (V a b r).2 x = sval a b r (fun i => e i (x i))

def canonicalRestriction (a b : B) (r : ℕ) (cov : PIdx (2*r) → k) : Prop :=
  ∃ M : ∀ i : B, OldIdx a b (2*r) i → SIdx a b r i → k,
    (∀ y : ∀ i : B, OldIdx a b (2*r) i,
      (∑ t : PIdx (2*r), cov t * uval a b (2*r) t y) =
        ∑ x : (∀ i, SIdx a b r i), sval a b r x * ∏ i : B,M i (y i) (x i)) ∧
    ∀ i y x, M i y x=0 ∨ M i y x=1 ∨ ∃ t, M i y x=cov t

def pFromOld (a b : B) (n : ℕ) (y : ∀ i, OldIdx a b n i) : PIdx n :=
  ((y a).1,fun q => oldBit a b (y (active a b (y a).1 q)) q)

def commonWords (a b : B) (n : ℕ) (y : ∀ i, OldIdx a b n i) : Prop :=
  ∀ i, (y i).1 = (y a).1

def canonicalKernel (a b : B) (r : ℕ) (cov : PIdx (2*r) → k) : Prop :=
  ∃ M : ∀ i : B, OldIdx a b (2*r) i → SIdx a b r i → k,
    (∀ i y x, M i y x=0 ∨ M i y x=1 ∨ ∃ t, M i y x=cov t) ∧
    (∀ y : ∀ i, OldIdx a b (2*r) i, commonWords a b (2*r) y →
      ∃ x₀ : ∀ i, SIdx a b r i, ∀ x,
        sval a b r x * ∏ i : B,M i (y i) (x i) =
          if x=x₀ then cov (pFromOld a b (2*r) y) else 0) ∧
    ∀ y : ∀ i, OldIdx a b (2*r) i, ¬ commonWords a b (2*r) y →
      ∀ x, sval a b r x * ∏ i : B,M i (y i) (x i)=0

end MPR
end
/- Source §12.1, paper.tex 3845–3862: exact word expansion of Z^n.
Explicit dependent local layout splitting is inspired strategically by
OpenAI math Price/Movement.lean move_leg, revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
No external theorem imported, copied or assumed. -/
namespace MPRWords
open Classical SpectralWidthBase MPR
open scoped BigOperators
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
set_option allowUnsafeReducibility true
attribute [local reducible] MIC.power SpectralWidthBase.tensorProduct SpectralWidthBase.one MIC.Z MIC.X MIC.Y MIC.wire SpectralWidthBase.directSum

def consEquiv (A : Type*) (n : ℕ) : (Fin n → A) × A ≃ (Fin (n+1) → A) where
  toFun x := Fin.cons x.2 x.1
  invFun x := (Fin.tail x,x 0)
  left_inv x := by simp
  right_inv x := by funext i; refine Fin.cases ?_ (fun j=>?_) i <;> rfl

def powCoord {I : Type v} (T : Tensor (k:=k) I) (i : I) :
    (n : ℕ) → Fin ((MIC.power T n).1 i) ≃ (Fin n → Fin (T.1 i))
  | 0 => {
      toFun := fun _ z => Fin.elim0 z
      invFun := fun _ => 0
      left_inv := fun x => by
        apply Fin.ext
        have hx := x.isLt
        change x.val<1 at hx
        change 0=x.val
        omega
      right_inv := fun _ => Subsingleton.elim _ _ }
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (powCoord T i n) (Equiv.refl _)).trans (consEquiv _ n))

theorem powCoord_zero {I : Type v} (T : Tensor (k:=k) I) (i : I) (n : ℕ)
    (x : Fin ((MIC.power T (n+1)).1 i)) :
    powCoord T i (n+1) x 0 = (finProdFinEquiv.symm x).2 := rfl

theorem powCoord_succ {I : Type v} (T : Tensor (k:=k) I) (i : I) (n : ℕ)
    (x : Fin ((MIC.power T (n+1)).1 i)) (j : Fin n) :
    powCoord T i (n+1) x j.succ =
      powCoord T i n (finProdFinEquiv.symm x).1 j := rfl

theorem pow_coeff {I : Type v} (T : Tensor (k:=k) I) (n : ℕ)
    (x : ∀ i,Fin ((MIC.power T n).1 i)) :
    (MIC.power T n).2 x = ∏ j : Fin n, T.2 (fun i => powCoord T i n (x i) j) := by
  induction n with
  | zero => simp [MIC.power,one]
  | succ n ih =>
    change (MIC.power T n).2 (fun i => (finProdFinEquiv.symm (x i)).1) *
      T.2 (fun i => (finProdFinEquiv.symm (x i)).2) = _
    rw [ih (fun i => (finProdFinEquiv.symm (x i)).1),Fin.prod_univ_succ]
    change (∏ j : Fin n,T.2 (fun i => powCoord T i n (finProdFinEquiv.symm (x i)).1 j)) *
      T.2 (fun i => (finProdFinEquiv.symm (x i)).2) =
      T.2 (fun i => (finProdFinEquiv.symm (x i)).2) *
      ∏ j : Fin n,T.2 (fun i => powCoord T i n (finProdFinEquiv.symm (x i)).1 j)
    exact mul_comm _ _

-- Exact decomposition of a finite sum index into a branch flag and its local digit.
def boolSum (m n : ℕ) : (Σ f : Bool, Fin (if f then n else m)) ≃ Fin (m+n) :=
  (Equiv.mk
    (fun x => match x with | ⟨false,j⟩ => Sum.inl j | ⟨true,j⟩ => Sum.inr j)
    (fun x => match x with | .inl j => ⟨false,j⟩ | .inr j => ⟨true,j⟩)
    (by rintro ⟨f,j⟩; cases f <;> rfl)
    (by intro x; cases x <;> rfl)).trans finSumFinEquiv

theorem boolSum_false (m n : ℕ) (j : Fin m) :
    boolSum m n ⟨false,j⟩ = Fin.castAdd n j := rfl
theorem boolSum_true (m n : ℕ) (j : Fin n) :
    boolSum m n ⟨true,j⟩ = Fin.natAdd m j := rfl

def oldDim (a b i : B) (f : Bool) : ℕ := if i = (if f then b else a) then 2 else 1
abbrev Letter (a b : B) (i : B) := Σ f : Bool, Fin (oldDim a b i f)

theorem dimX (a b : B) (i : B) :
    (MIC.X (k:=k) a).1 (some i) = oldDim a b i false := by
  simp [MIC.X,MIC.wire,diagonal,oldDim]

theorem dimY (a b : B) (i : B) :
    (MIC.Y (k:=k) b).1 (some i) = oldDim a b i true := by
  simp [MIC.Y,MIC.wire,diagonal,oldDim]

theorem dimXp (a : B) : (MIC.X (k:=k) a).1 none=2 := by
  simp [MIC.X,MIC.wire,diagonal]
theorem dimYp (b : B) : (MIC.Y (k:=k) b).1 none=2 := by
  simp [MIC.Y,MIC.wire,diagonal]

def letterOld (a b i : B) : Letter a b i ≃ Fin ((MIC.Z (k:=k) a b).1 (some i)) :=
  ((Equiv.sigmaCongrRight fun f => finCongr (by cases f <;> rfl)).trans
    (boolSum (oldDim a b i false) (oldDim a b i true))).trans
    (finCongr (by change oldDim a b i false + oldDim a b i true =
      (MIC.X (k:=k) a).1 (some i)+(MIC.Y (k:=k) b).1 (some i); rw [dimX a b i,dimY a b i]))

def letterP (a b : B) : (Bool × Fin 2) ≃ Fin ((MIC.Z (k:=k) a b).1 none) :=
  (Equiv.sigmaEquivProd Bool (Fin 2)).symm.trans
    ((Equiv.sigmaCongrRight (fun f => finCongr (by cases f <;> rfl))).trans
    ((boolSum 2 2).trans (finCongr (by
      change 2+2=(MIC.X (k:=k) a).1 none+(MIC.Y (k:=k) b).1 none
      rw [dimXp,dimYp]))))

theorem old_false_val (a b i : B) (j : Fin (oldDim a b i false)) :
    (letterOld (k:=k) a b i ⟨false,j⟩).val=j.val := by rfl
theorem old_true_val (a b i : B) (j : Fin (oldDim a b i true)) :
    (letterOld (k:=k) a b i ⟨true,j⟩).val=oldDim a b i false+j.val := by rfl
theorem p_false_val (a b : B) (j : Fin 2) :
    (letterP (k:=k) a b (false,j)).val=j.val := by rfl
theorem p_true_val (a b : B) (j : Fin 2) :
    (letterP (k:=k) a b (true,j)).val=2+j.val := by rfl

-- Each word records exactly the digits at copies active at the old party.
def wordsOld (a b i : B) (n : ℕ) :
    (Fin n → Letter a b i) ≃ OldIdx a b n i where
  toFun x := ⟨fun q => (x q).1, fun q =>
    Fin.cast (if_pos q.property) (x q.val).2⟩
  invFun y := fun q => ⟨y.1 q,
    if h : i=active a b y.1 q then Fin.cast (if_pos h).symm (y.2 ⟨q,h⟩)
      else Fin.cast (if_neg h).symm (0 : Fin 1)⟩
  left_inv x := by
    funext q
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      by_cases h : i=active a b (fun q => (x q).1) q
      · simp only [dif_pos h]
        rfl
      · simp only [dif_neg h]
        change 0=(x q).2.val
        have hd : oldDim a b i (x q).1=1 := by
          unfold oldDim
          exact if_neg h
        have ht := (x q).2.isLt
        omega
  right_inv y := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext q
      apply Fin.ext
      change (Fin.cast (if_pos (show i=active a b y.1 q.val from q.property)) (if h : i=active a b y.1 q.val then
        Fin.cast (if_pos h).symm (y.2 ⟨q.val,h⟩)
        else Fin.cast (if_neg h).symm (0 : Fin 1))).val = (y.2 q).val
      rw [dif_pos q.property]
      rfl

def wordsP (n : ℕ) : (Fin n → Bool × Fin 2) ≃ PIdx n where
  toFun x := (fun q => (x q).1,fun q => (x q).2)
  invFun x := fun q => (x.1 q,x.2 q)
  left_inv x := by funext q; rfl
  right_inv x := by cases x; rfl

def encOld (a b i : B) (n : ℕ) :
    Fin ((MIC.power (MIC.Z (k:=k) a b) n).1 (some i)) ≃ OldIdx a b n i :=
  (powCoord (MIC.Z a b) (some i) n).trans
    ((Equiv.piCongrRight fun _ => (letterOld (k:=k) a b i).symm).trans (wordsOld a b i n))

def encP (a b : B) (n : ℕ) :
    Fin ((MIC.power (MIC.Z (k:=k) a b) n).1 none) ≃ PIdx n :=
  (powCoord (MIC.Z a b) none n).trans
    ((Equiv.piCongrRight fun _ => (letterP (k:=k) a b).symm).trans (wordsP n))


def letterLayout (a b : B) (p : Bool × Fin 2) (x : ∀ i : B, Letter a b i) :
    ∀ j : Option B, Fin ((MIC.Z (k:=k) a b).1 j)
  | none => letterP a b p
  | some i => letterOld a b i (x i)

theorem wire_coeff {I : Type v} [Fintype I] [DecidableEq I] (a b : I)
    (x : ∀ i, Fin ((MIC.wire (k:=k) a b).1 i)) :
    (MIC.wire (k:=k) a b).2 x = if (x a).val=(x b).val then 1 else 0 := by
  classical
  have he : (∀ i j : ↥({a,b}:Finset I), (x i.val).val=(x j.val).val) ↔
      (x a).val=(x b).val := by
    constructor
    · intro h
      exact h ⟨a,by simp⟩ ⟨b,by simp⟩
    · intro h i j
      have hi : i.val=a ∨ i.val=b := (Finset.mem_insert.mp i.property).imp id Finset.mem_singleton.mp
      have hj : j.val=a ∨ j.val=b := (Finset.mem_insert.mp j.property).imp id Finset.mem_singleton.mp
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] <;> simp [h]
  change (@ite k _ (Classical.propDecidable _) 1 0) = _
  by_cases h : (x a).val=(x b).val
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun h' => h (he.mp h')),if_neg h]

theorem old_low (a b i : B) (x : Letter a b i) :
    (letterOld (k:=k) a b i x).val < (MIC.X (k:=k) a).1 (some i) ↔ x.1=false := by
  rcases x with ⟨f,j⟩
  cases f with
  | false => rw [old_false_val,dimX a b i]; simp
  | true => rw [old_true_val,dimX a b i]; simp

theorem p_low (a b : B) (x : Bool × Fin 2) :
    (letterP (k:=k) a b x).val < (MIC.X (k:=k) a).1 none ↔ x.1=false := by
  rcases x with ⟨f,j⟩
  cases f with
  | false => rw [p_false_val,dimXp]; exact iff_of_true j.isLt rfl
  | true => rw [p_true_val,dimXp]; simp; omega

theorem all_low (a b : B) (p : Bool × Fin 2) (x : ∀ i,Letter a b i) :
    (∀ j, ((letterLayout (k:=k) a b p x) j).val < (MIC.X (k:=k) a).1 j) ↔
      p.1=false ∧ ∀ i,(x i).1=false := by
  constructor
  · intro h
    exact ⟨(p_low a b p).mp (h none),fun i => (old_low a b i (x i)).mp (h (some i))⟩
  · rintro ⟨hp,hx⟩ j
    cases j with
    | none => exact (p_low a b p).mpr hp
    | some i => exact (old_low a b i (x i)).mpr (hx i)

theorem all_high (a b : B) (p : Bool × Fin 2) (x : ∀ i,Letter a b i) :
    (∀ j, (MIC.X (k:=k) a).1 j ≤ ((letterLayout (k:=k) a b p x) j).val) ↔
      p.1=true ∧ ∀ i,(x i).1=true := by
  constructor
  · intro h
    constructor
    · have hn : p.1≠false := fun he => (Nat.not_lt_of_ge (h none)) ((p_low a b p).mpr he)
      cases hp:p.1 <;> simp_all
    · intro i
      have hn : (x i).1≠false := fun he => (Nat.not_lt_of_ge (h (some i))) ((old_low a b i (x i)).mpr he)
      cases hi:(x i).1 <;> simp_all
  · rintro ⟨hp,hx⟩ j
    cases j with
    | none => exact le_of_not_gt (fun h => by simpa [hp] using (p_low a b p).mp h)
    | some i => exact le_of_not_gt (fun h => by simpa [hx i] using (old_low a b i (x i)).mp h)

theorem old_val_of_false (a b i : B) (x : Letter a b i) (h : x.1=false) :
    (letterOld (k:=k) a b i x).val=x.2.val := by
  rcases x with ⟨f,j⟩
  cases f with
  | false => exact old_false_val a b i j
  | true => contradiction
theorem old_val_of_true (a b i : B) (x : Letter a b i) (h : x.1=true) :
    (letterOld (k:=k) a b i x).val=oldDim a b i false+x.2.val := by
  rcases x with ⟨f,j⟩
  cases f with
  | false => contradiction
  | true => exact old_true_val a b i j

theorem letter_coeff (a b : B) (p : Bool × Fin 2) (x : ∀ i,Letter a b i) :
    (MIC.Z (k:=k) a b).2 (letterLayout a b p x) =
      if (∀ i,(x i).1=p.1) ∧ (x (if p.1 then b else a)).2.val=p.2.val then 1 else 0 := by
  classical
  rcases p with ⟨f,z⟩
  cases f with
  | false =>
    by_cases h : ∀ i,(x i).1=false
    · have hl := (all_low (k:=k) a b (false,z) x).mpr ⟨rfl,h⟩
      unfold MIC.Z
      dsimp only [directSum]
      rw [dif_pos hl]
      change (MIC.wire (k:=k) (some a) none).2 _ = _
      rw [wire_coeff]
      simp only [Bool.false_eq_true, if_false, true_and,h]
      -- Both castLT digits retain their original valuations.
      change (if (letterLayout (k:=k) a b (false,z) x (some a)).val =
        (letterLayout (k:=k) a b (false,z) x none).val then 1 else 0) = _
      change (if (letterOld (k:=k) a b a (x a)).val =
        (letterP (k:=k) a b (false,z)).val then 1 else 0) = _
      rw [old_val_of_false a b a _ (h a),p_false_val]
      simp
    · have hl : ¬∀ j, (letterLayout (k:=k) a b (false,z) x j).val < (MIC.X (k:=k) a).1 j :=
        fun h' => h ((all_low a b _ x).mp h').2
      have hh : ¬∀ j, (MIC.X (k:=k) a).1 j ≤ (letterLayout (k:=k) a b (false,z) x j).val :=
        fun h' => Bool.false_ne_true ((all_high a b _ x).mp h').1
      unfold MIC.Z
      dsimp only [directSum]
      rw [dif_neg hl,dif_neg hh]
      simp [h]
  | true =>
    have hl : ¬∀ j, (letterLayout (k:=k) a b (true,z) x j).val < (MIC.X (k:=k) a).1 j :=
      fun h' => (by decide : true ≠ false) ((all_low a b _ x).mp h').1
    by_cases h : ∀ i,(x i).1=true
    · have hh := (all_high (k:=k) a b (true,z) x).mpr ⟨rfl,h⟩
      unfold MIC.Z
      dsimp only [directSum]
      rw [dif_neg hl,dif_pos hh]
      change (MIC.wire (k:=k) none (some b)).2 _ = _
      rw [wire_coeff]
      simp only [if_true,true_and,h]
      change (if (letterLayout (k:=k) a b (true,z) x none).val-(MIC.X (k:=k) a).1 none =
        (letterLayout (k:=k) a b (true,z) x (some b)).val-(MIC.X (k:=k) a).1 (some b)
        then 1 else 0) = _
      change (if (letterP (k:=k) a b (true,z)).val-(MIC.X (k:=k) a).1 none =
        (letterOld (k:=k) a b b (x b)).val-(MIC.X (k:=k) a).1 (some b) then 1 else 0) = _
      rw [p_true_val,dimXp,old_val_of_true a b b _ (h b),dimX a b b]
      simp [eq_comm]
    · have hh : ¬∀ j, (MIC.X (k:=k) a).1 j ≤ (letterLayout (k:=k) a b (true,z) x j).val :=
        fun h' => h ((all_high a b _ x).mp h').2
      unfold MIC.Z
      dsimp only [directSum]
      rw [dif_neg hl,dif_neg hh]
      simp [h]

theorem wordsOld_bit (a b i : B) (n : ℕ) (x : Fin n → Letter a b i) (q : Fin n)
    (h : i=active a b (fun q => (x q).1) q) :
    (oldBit a b (wordsOld a b i n x) q).val = (x q).2.val := by
  have hh : i=active a b (wordsOld a b i n x).1 q := h
  unfold oldBit
  rw [dif_pos hh]
  rfl

theorem word_coeff (a b : B) (n : ℕ)
    (x : ∀ j : Option B,Fin ((MIC.power (MIC.Z (k:=k) a b) n).1 j)) :
    (MIC.power (MIC.Z a b) n).2 x =
      uval a b n (encP a b n (x none)) (fun i => encOld a b i n (x (some i))) := by
  let p : Fin n → Bool × Fin 2 := fun q =>
    (letterP (k:=k) a b).symm (powCoord (MIC.Z a b) none n (x none) q)
  let y : ∀ i : B, Fin n → Letter a b i := fun i q =>
    (letterOld (k:=k) a b i).symm (powCoord (MIC.Z a b) (some i) n (x (some i)) q)
  rw [pow_coeff]
  have hfun (q : Fin n) :
      (fun j => powCoord (MIC.Z (k:=k) a b) j n (x j) q) =
        letterLayout a b (p q) (fun i => y i q) := by
    funext j
    cases j with
    | none => exact (Equiv.apply_symm_apply _ _).symm
    | some i => exact (Equiv.apply_symm_apply _ _).symm
  have hprod : (∏ q : Fin n, (MIC.Z (k:=k) a b).2 (fun j => powCoord (MIC.Z a b) j n (x j) q)) =
      ∏ q : Fin n, if (∀ i,(y i q).1=(p q).1) ∧
        (y (if (p q).1 then b else a) q).2.val=(p q).2.val then (1:k) else 0 := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [hfun q]
    exact letter_coeff a b (p q) (fun i => y i q)
  rw [hprod]
  change (∏ q : Fin n, if (∀ i,(y i q).1=(p q).1) ∧
    (y (if (p q).1 then b else a) q).2.val=(p q).2.val then (1:k) else 0) =
      uval a b n (wordsP n p) (fun i => wordsOld a b i n (y i))
  have he : (∀ q : Fin n, (∀ i,(y i q).1=(p q).1) ∧
    (y (if (p q).1 then b else a) q).2.val=(p q).2.val) ↔
    ((∀ i,(wordsOld a b i n (y i)).1=(wordsP n p).1) ∧
      ∀ q, oldBit a b (wordsOld a b (active a b (wordsP n p).1 q) n
        (y (active a b (wordsP n p).1 q))) q=(wordsP n p).2 q) := by
    constructor
    · intro h
      refine ⟨fun i => funext (fun q => (h q).1 i),?_⟩
      intro q
      apply Fin.ext
      change (oldBit a b (wordsOld a b (if (p q).1 then b else a) n
        (y (if (p q).1 then b else a))) q).val=(p q).2.val
      rw [wordsOld_bit]
      · exact (h q).2
      · simp only [active,(h q).1]
    · rintro ⟨h,hb⟩ q
      refine ⟨fun i => congrFun (h i) q,?_⟩
      have hh := congrArg Fin.val (hb q)
      change (oldBit a b (wordsOld a b (if (p q).1 then b else a) n
        (y (if (p q).1 then b else a))) q).val=(p q).2.val at hh
      rw [wordsOld_bit] at hh
      · exact hh
      · have hx : (y (if (p q).1 then b else a) q).1 = (p q).1 := congrFun (h _) q
        change (if (p q).1 then b else a) = if (y (if (p q).1 then b else a) q).1 then b else a
        exact congrArg (fun f : Bool => if f then b else a) hx.symm
  unfold uval
  by_cases h : ∀ q : Fin n, (∀ i,(y i q).1=(p q).1) ∧
      (y (if (p q).1 then b else a) q).2.val=(p q).2.val
  · rw [if_pos (he.mp h)]
    simp [h]
  · rw [if_neg (fun h' => h (he.mpr h'))]
    push_neg at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    exact if_neg (fun e => hq e.1 e.2)

theorem coordinates (a b : B) (r : ℕ) :
    MPR.ucoord (k:=k) a b r (encP (k:=k) a b (2*r)) (fun i => encOld (k:=k) a b i (2*r)) :=
  word_coeff a b (2*r)

end
end MPRWords
namespace MPRSource
open Classical SpectralWidthBase
open scoped BigOperators
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
set_option maxHeartbeats 2000000

def pword (T : Tensor (k:=k) B) : (n : Nat) → (i : B) →
    Fin ((MIC.power T n).1 i) ≃ (Fin n → Fin (T.1 i))
  | 0,i => {
      toFun := fun _ q => Fin.elim0 q
      invFun := fun _ => ⟨0,by change 0<1; decide⟩
      left_inv := by intro x; apply Fin.ext; have h := x.isLt; change x.val < 1 at h; change 0=x.val; omega
      right_inv := fun w => funext (fun q => Fin.elim0 q) }
  | n+1,i =>
    (finProdFinEquiv.symm.trans ((Equiv.prodCongr (pword T n i) (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Fin (T.1 i))))))
lemma pword_succ (T : Tensor (k:=k) B) (n : Nat) (i : B) (x : Fin ((MIC.power T (n+1)).1 i)) :
    pword T (n+1) i x = Fin.snoc (pword T n i (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 := rfl
lemma power_eval (T : Tensor (k:=k) B) (n : Nat) (x : (i : B)→Fin ((MIC.power T n).1 i)) :
    (MIC.power T n).2 x = ∏ q : Fin n, T.2 (fun i=>pword T n i (x i) q) := by
  induction n with
  | zero => simp [MIC.power,one]
  | succ n ih =>
    let z : ∀ i,Fin ((MIC.power T n).1 i) := fun i=>(finProdFinEquiv.symm (x i)).1
    let y : ∀ i,Fin (T.1 i) := fun i=>(finProdFinEquiv.symm (x i)).2
    change (MIC.power T n).2 z * T.2 y = _
    rw [ih z,Fin.prod_univ_castSucc]
    simp [pword_succ,z,y]
abbrev D2 : Tensor (k:=k) B := diagonal Finset.univ 2
def dbit (i : B) : Fin ((D2 (k:=k) (B:=B)).1 i) ≃ Fin 2 := finCongr (by simp [D2,diagonal])
lemma diag_eval (a : B) (x : ∀ i,Fin ((D2 (k:=k) (B:=B)).1 i)) :
    D2.2 x = (if ∀ i, dbit i (x i)=dbit a (x a) then 1 else 0) := by
  unfold D2 diagonal
  dsimp only
  congr 1
  apply propext
  constructor
  · intro h i
    apply Fin.ext
    exact h ⟨i,Finset.mem_univ _⟩ ⟨a,Finset.mem_univ _⟩
  · intro h i j
    exact (congrArg Fin.val (h i.val)).trans ((congrArg Fin.val (h j.val)).symm)
lemma wire_dim (a b i : B) (h : i=a∨i=b) : (MIC.wire (k:=k) a b).1 i=2 := by
  unfold MIC.wire diagonal
  simp [h]
lemma wire_dim_off (a b i : B) (h : ¬(i=a∨i=b)) : (MIC.wire (k:=k) a b).1 i=1 := by
  unfold MIC.wire diagonal
  simp [h]
def wbit (a b i : B) (h : i=a∨i=b) :
    Fin ((MIC.wire (k:=k) a b).1 i) ≃ Fin 2 := finCongr (wire_dim a b i h)
lemma wire_eval (a b : B) (x : ∀ i,Fin ((MIC.wire (k:=k) a b).1 i)) :
    (MIC.wire a b).2 x =
      (if wbit a b a (Or.inl rfl) (x a) = wbit a b b (Or.inr rfl) (x b) then 1 else 0) := by
  change (@ite k (∀ i j : ↥({a,b}:Finset B), (x i.val).val=(x j.val).val) (Classical.propDecidable _) 1 0) = _
  congr 1
  apply propext
  constructor
  · intro h
    apply Fin.ext
    exact h ⟨a,by simp⟩ ⟨b,by simp⟩
  · intro h i j
    have hval : (x a).val=(x b).val := congrArg Fin.val h
    have hi : i.val=a∨i.val=b := Finset.mem_insert.mp i.property |>.elim Or.inl (fun h=>Or.inr (Finset.mem_singleton.mp h))
    have hj : j.val=a∨j.val=b := Finset.mem_insert.mp j.property |>.elim Or.inl (fun h=>Or.inr (Finset.mem_singleton.mp h))
    let g (i : B) : Nat := (x i).val
    change g a=g b at hval
    change g i.val=g j.val
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] <;> first | rfl | exact hval | exact hval.symm
def pcoord (a b i : B) :
    Fin ((MIC.P (k:=k) a b).1 i) ≃ ((Fin 2 → Fin 2) × Fin ((MIC.wire (k:=k) a b).1 i)) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr ((pword D2 2 i).trans (Equiv.piCongrRight fun _=>dbit i)) (Equiv.refl _))
lemma prod_indicator {I : Type*} [Fintype I] (p : I→Prop) :
    (∏ i : I, (if p i then (1:k) else 0)) = if ∀ i,p i then 1 else 0 := by
  classical
  by_cases hp : ∀ i,p i
  · simp [hp]
  · push_neg at hp
    obtain ⟨j,hj⟩ := hp
    rw [if_neg (fun h=>hj (h j)),Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
lemma P_eval (a b : B) (x : ∀ i,Fin ((MIC.P (k:=k) a b).1 i)) :
    (MIC.P a b).2 x =
      (if (∀ i q,(pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q) ∧
          wbit a b a (Or.inl rfl) (pcoord a b a (x a)).2 =
          wbit a b b (Or.inr rfl) (pcoord a b b (x b)).2 then 1 else 0) := by
  change (MIC.power (D2 (k:=k) (B:=B)) 2).2 (fun i=>(finProdFinEquiv.symm (x i)).1) *
    (MIC.wire a b).2 (fun i=>(finProdFinEquiv.symm (x i)).2) = _
  rw [power_eval,wire_eval,show (∏ q : Fin 2, D2.2 (fun i=>pword D2 2 i (finProdFinEquiv.symm (x i)).1 q)) =
      ∏ q : Fin 2, (if ∀ i, (pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q then (1:k) else 0) from by
        apply Finset.prod_congr rfl
        intro q hq
        exact diag_eval a _]
  change ((∏ q : Fin 2, (if ∀ i, (pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q then (1:k) else 0)) *
      (if wbit a b a (Or.inl rfl) (pcoord a b a (x a)).2 =
        wbit a b b (Or.inr rfl) (pcoord a b b (x b)).2 then 1 else 0)) = _
  by_cases hD : ∀ i q,(pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q
  · have hd (q : Fin 2) : ∀ i,(pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q :=
      fun i=>hD i q
    simp [hd,hD]
  · have hq : ∃ q : Fin 2, ¬∀ i,(pcoord a b i (x i)).1 q=(pcoord a b a (x a)).1 q := by
      push_neg at hD
      obtain ⟨i,q,hi⟩ := hD
      exact ⟨q,fun h=>hi (h i)⟩
    obtain ⟨q,hq⟩ := hq
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq),zero_mul,if_neg (fun h => hD h.1)]
end
end MPRSource
namespace MPRSource
open Classical SpectralWidthBase
open scoped BigOperators
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
set_option maxHeartbeats 2000000
def idx (r : Nat) : Fin (2*r) ≃ Fin r × Fin 2 :=
  (finCongr (Nat.mul_comm 2 r)).trans finProdFinEquiv.symm
def wordPack (r : Nat) : (Fin r → Fin 2 → Fin 2) ≃ MPR.Word (2*r) where
  toFun d p := finTwoEquiv (d (idx r p).1 (idx r p).2)
  invFun w q j := finTwoEquiv.symm (w ((idx r).symm (q,j)))
  left_inv d := by funext q j; simp
  right_inv w := by funext p; simp
def splitPi {I A C : Type*} : (I→A×C) ≃ (I→A)×(I→C) where
  toFun f := (fun i=>(f i).1,fun i=>(f i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv f := by funext i; rfl
  right_inv p := by cases p; rfl
def wirePack (a b : B) (r : Nat) (i : B) :
    (Fin r → Fin ((MIC.wire (k:=k) a b).1 i)) ≃ MPR.WireBits a b r i where
  toFun f q := wbit a b i q.property (f q.val)
  invFun g q := if h : i=a∨i=b then (wbit a b i h).symm (g ⟨q,h⟩)
    else Fin.cast (wire_dim_off (k:=k) a b i h).symm 0
  left_inv f := by
    funext q
    by_cases h : i=a∨i=b
    · dsimp only
      rw [dif_pos h]
      exact (wbit a b i h).symm_apply_apply (f q)
    · dsimp only
      rw [dif_neg h]
      apply Fin.ext
      have hh : (f q).val < 1 := (f q).isLt.trans_le (wire_dim_off (k:=k) a b i h).le
      change 0=(f q).val
      omega
  right_inv g := by
    funext q
    dsimp only
    rw [dif_pos q.property]
    exact (wbit a b i q.property).apply_symm_apply (g q)
def sourceEquiv (a b : B) (r : Nat) (i : B) :
    Fin ((MPR.V (k:=k) a b r).1 i) ≃ MPR.SIdx a b r i :=
  (pword (MIC.P a b) r i).trans ((Equiv.piCongrRight fun _=>pcoord a b i).trans
    (splitPi.trans (Equiv.prodCongr (wordPack r) (wirePack a b r i))))
lemma source_word (a b : B) (r : Nat) (i : B) (x : Fin ((MPR.V (k:=k) a b r).1 i)) (q : Fin r) (j : Fin 2) :
    (sourceEquiv a b r i x).1 ((idx r).symm (q,j)) =
      finTwoEquiv ((pcoord a b i (pword (MIC.P a b) r i x q)).1 j) := by
  simp [sourceEquiv,splitPi,wordPack]
lemma source_wire (a b : B) (r : Nat) (i : B) (x : Fin ((MPR.V (k:=k) a b r).1 i))
    (q : Fin r) (h : i=a∨i=b) :
    (sourceEquiv a b r i x).2 ⟨q,h⟩ =
      wbit a b i h (pcoord a b i (pword (MIC.P a b) r i x q)).2 := rfl

theorem source_coord (a b : B) (r : Nat) : MPR.vcoord (k:=k) a b r (sourceEquiv a b r) := by
  unfold MPR.vcoord MPR.sval
  intro x
  change (MIC.power (MIC.P a b) r).2 x = _
  rw [power_eval]
  simp_rw [P_eval a b]
  let P0 (q : Fin r) : Prop :=
    (∀ i j,(pcoord a b i (pword (MIC.P a b) r i (x i) q)).1 j =
        (pcoord a b a (pword (MIC.P a b) r a (x a) q)).1 j) ∧
    wbit a b a (Or.inl rfl) (pcoord a b a (pword (MIC.P a b) r a (x a) q)).2 =
      wbit a b b (Or.inr rfl) (pcoord a b b (pword (MIC.P a b) r b (x b) q)).2
  have heq : (∀ q,P0 q) ↔
      (∀ i,(sourceEquiv a b r i (x i)).1=(sourceEquiv a b r a (x a)).1) ∧
      (∀ q,MPR.wireAtA a b r (sourceEquiv a b r a (x a)) q =
        MPR.wireAtB a b r (sourceEquiv a b r b (x b)) q) := by
    constructor
    · intro h
      constructor
      · intro i
        funext p
        let q := (idx r p).1
        let j := (idx r p).2
        have hidx : (idx r).symm (q,j)=p := by simp [q,j]
        rw [← hidx,source_word,source_word]
        exact congrArg finTwoEquiv ((h q).1 i j)
      · intro q
        unfold MPR.wireAtA MPR.wireAtB
        rw [source_wire,source_wire]
        exact (h q).2
    · rintro ⟨hword,hwire⟩ q
      constructor
      · intro i j
        have he := congrFun (hword i) ((idx r).symm (q,j))
        rw [source_word,source_word] at he
        exact finTwoEquiv.injective he
      · have he := hwire q
        unfold MPR.wireAtA MPR.wireAtB at he
        rw [source_wire,source_wire] at he
        exact he
  by_cases hp : ∀ q,P0 q
  · rw [if_pos (heq.mp hp)]
    apply Finset.prod_eq_one
    intro q _
    exact if_pos (hp q)
  · rw [if_neg (fun h => hp (heq.mpr h))]
    push_neg at hp
    obtain ⟨q,hq⟩ := hp
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

end
end MPRSource

noncomputable section
namespace MPRKernel
open Classical MPR
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
variable (a b : B) (r : ℕ)
abbrev Small := ∀ w : Word (2*r), ∃ i : B, (i=a ∨ i=b) ∧ Nonempty (Bits a b w i ↪ (Fin r → Fin 2))
variable (hs : Small a b r)
def side (w : Word (2*r)) : B := (hs w).choose
theorem side_mem (w : Word (2*r)) : side a b r hs w = a ∨ side a b r hs w = b :=
  (hs w).choose_spec.1
def other (w : Word (2*r)) : B := if side a b r hs w = a then b else a
theorem other_mem (w : Word (2*r)) : other a b r hs w = a ∨ other a b r hs w = b := by
  unfold other
  split <;> simp
theorem side_ne_other (hab : a ≠ b) (w : Word (2*r)) :
    side a b r hs w ≠ other a b r hs w := by
  rcases side_mem a b r hs w with h|h <;> simp [other,h,hab,Ne.symm hab]
theorem active_cases (w : Word (2*r)) (q : Fin (2*r)) :
    active a b w q = side a b r hs w ∨ active a b w q = other a b r hs w := by
  by_cases h : side a b r hs w = a
  · cases hw : w q <;> simp [active,hw,other,h]
  · have h' := (side_mem a b r hs w).resolve_left h
    rw [other,if_neg h]
    cases hw : w q <;> simp [active,hw,h']
def enc (w : Word (2*r)) : Bits a b w (side a b r hs w) ↪ (Fin r → Fin 2) :=
  Classical.choice (hs w).choose_spec.2
def decode (w : Word (2*r)) (z : Fin r → Fin 2) : Bits a b w (side a b r hs w) :=
  if h : ∃ d, enc a b r hs w d = z then h.choose else fun _=>0
theorem decode_enc (w : Word (2*r)) (d : Bits a b w (side a b r hs w)) :
    decode a b r hs w (enc a b r hs w d) = d := by
  unfold decode
  split
  · rename_i h
    exact (enc a b r hs w).injective h.choose_spec
  · rename_i h
    exact (h ⟨d,rfl⟩).elim

def localWire {i : B} (x : SIdx a b r i) (h : i=a ∨ i=b) : Fin r → Fin 2 := fun q=>x.2 ⟨q,h⟩
def smallBits (w : Word (2*r)) (y : OldIdx a b (2*r) (side a b r hs w)) :
    Bits a b w (side a b r hs w) := fun q=>oldBit a b y q.val
def assembled (w : Word (2*r)) (z : Fin r → Fin 2)
    (y : OldIdx a b (2*r) (other a b r hs w)) : PIdx (2*r) :=
  (w,fun q=>if h : side a b r hs w = active a b w q then decode a b r hs w z ⟨q,h⟩ else oldBit a b y q)
def mat (cov : PIdx (2*r) → k) (i : B) (y : OldIdx a b (2*r) i) (x : SIdx a b r i) : k :=
  if hw : y.1 ≠ x.1 then 0 else
  if h : i = side a b r hs x.1 then
    if enc a b r hs x.1 (smallBits a b r hs x.1 (h ▸ y)) =
        localWire a b r x (h ▸ side_mem a b r hs x.1) then 1 else 0
  else if h : i = other a b r hs x.1 then
    cov (assembled a b r hs x.1 (localWire a b r x (h ▸ other_mem a b r hs x.1)) (h ▸ y))
  else 1

theorem mat_values (cov : PIdx (2*r) → k) (i : B) (y : OldIdx a b (2*r) i) (x : SIdx a b r i) :
    mat a b r hs cov i y x=0 ∨ mat a b r hs cov i y x=1 ∨ ∃ t, mat a b r hs cov i y x=cov t := by
  unfold mat
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr ⟨_,rfl⟩)
      · exact Or.inr (Or.inl rfl)
end MPRKernel
end
noncomputable section
namespace MPRKernel
open Classical MPR
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
variable (a b : B) (r : ℕ) (hs : Small a b r)
def sourceGood (x : ∀ i, SIdx a b r i) : Prop :=
  (∀ i, (x i).1 = (x a).1) ∧ ∀ q, wireAtA a b r (x a) q = wireAtB a b r (x b) q

theorem localWire_eq (x : ∀ i, SIdx a b r i) (hx : sourceGood a b r x)
    {i j : B} (hi : i=a ∨ i=b) (hj : j=a ∨ j=b) :
    localWire a b r (x i) hi = localWire a b r (x j) hj := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rfl
  · exact funext hx.2
  · exact (funext hx.2).symm
  · rfl

def canonicalX (w : Word (2*r)) (z : Fin r → Fin 2) : ∀ i, SIdx a b r i :=
  fun i => (w,fun q=>z q.val)
theorem canonicalX_good (w : Word (2*r)) (z : Fin r → Fin 2) :
    sourceGood a b r (canonicalX a b r w z) := ⟨fun _=>rfl,fun _=>rfl⟩
theorem canonicalX_unique (w : Word (2*r)) (z : Fin r → Fin 2) (x : ∀ i, SIdx a b r i)
    (hx : sourceGood a b r x) (hw : ∀ i,(x i).1=w)
    (hz : localWire a b r (x (side a b r hs w)) (side_mem a b r hs w) = z) :
    x = canonicalX a b r w z := by
  funext i
  apply Prod.ext (hw i)
  funext q
  exact congrFun ((localWire_eq a b r x hx q.property (side_mem a b r hs w)).trans hz) q.val

theorem mat_word_zero (cov : PIdx (2*r) → k) (i : B) (y : OldIdx a b (2*r) i)
    (x : SIdx a b r i) (h : y.1 ≠ x.1) :
    mat a b r hs cov i y x=0 := by simp [mat,h]

theorem mat_small (cov : PIdx (2*r) → k) (w : Word (2*r))
    (y : OldIdx a b (2*r) (side a b r hs w)) (x : SIdx a b r (side a b r hs w))
    (hy : y.1=w) (hx : x.1=w) :
    mat a b r hs cov _ y x = if enc a b r hs w (smallBits a b r hs w y) =
      localWire a b r x (side_mem a b r hs w) then 1 else 0 := by
  cases x with
  | mk wx xb =>
    change wx=w at hx
    subst wx
    simp [mat,hy]

theorem mat_other (hab : a≠b) (cov : PIdx (2*r) → k) (w : Word (2*r))
    (y : OldIdx a b (2*r) (other a b r hs w)) (x : SIdx a b r (other a b r hs w))
    (hy : y.1=w) (hx : x.1=w) :
    mat a b r hs cov _ y x = cov (assembled a b r hs w
      (localWire a b r x (other_mem a b r hs w)) y) := by
  cases x with
  | mk wx xb =>
    change wx=w at hx
    subst wx
    simp [mat,hy,(side_ne_other a b r hs hab w).symm]

theorem mat_rest (cov : PIdx (2*r) → k) (w : Word (2*r)) (i : B)
    (y : OldIdx a b (2*r) i) (x : SIdx a b r i)
    (hy : y.1=w) (hx : x.1=w) (h1 : i≠side a b r hs w) (h2 : i≠other a b r hs w) :
    mat a b r hs cov i y x=1 := by
  cases x with
  | mk wx xb =>
    change wx=w at hx
    subst wx
    simp [mat,hy,h1,h2]

theorem assembled_correct (y : ∀ i, OldIdx a b (2*r) i) (w : Word (2*r))
    (hw : (y a).1=w) :
    assembled a b r hs w
      (enc a b r hs w (smallBits a b r hs w (y (side a b r hs w))))
      (y (other a b r hs w)) = pFromOld a b (2*r) y := by
  apply Prod.ext hw.symm
  funext q
  unfold assembled pFromOld
  dsimp only
  rw [decode_enc]
  rw [hw]
  split
  · rename_i h
    exact congrArg (fun i=>oldBit a b (y i) q) h
  · rename_i h
    have e := (active_cases a b r hs w q).resolve_left (Ne.symm h)
    exact congrArg (fun i=>oldBit a b (y i) q) e.symm

theorem kernel_good (hab : a ≠ b) (cov : PIdx (2*r) → k)
    (y : ∀ i, OldIdx a b (2*r) i) (hy : commonWords a b (2*r) y) :
    ∃ x₀ : ∀ i, SIdx a b r i, ∀ x,
      sval a b r x * ∏ i : B,mat a b r hs cov i (y i) (x i) =
        if x=x₀ then cov (pFromOld a b (2*r) y) else 0 := by
  let w := (y a).1
  let z := enc a b r hs w (smallBits a b r hs w (y (side a b r hs w)))
  let x₀ := canonicalX a b r w z
  refine ⟨x₀,?_⟩
  intro x
  by_cases hx : sourceGood a b r x
  · have hsval : sval (k:=k) a b r x=1 := if_pos hx
    rw [hsval,one_mul]
    by_cases hw : ∀ i,(x i).1=w
    · by_cases he : localWire a b r (x (side a b r hs w)) (side_mem a b r hs w)=z
      · have heq : x=x₀ := canonicalX_unique a b r hs w z x hx hw he
        rw [if_pos heq]
        rw [Finset.prod_eq_single (other a b r hs w)]
        · rw [mat_other a b r hs hab cov w _ _ (hy _) (hw _),
            localWire_eq a b r x hx (other_mem a b r hs w) (side_mem a b r hs w),he]
          exact congrArg cov (assembled_correct a b r hs y w rfl)
        · intro i _ hi
          by_cases h : i=side a b r hs w
          · subst i
            rw [mat_small a b r hs cov w _ _ (hy _) (hw _)]
            exact if_pos he.symm
          · exact mat_rest a b r hs cov w i _ _ (hy _) (hw _) h hi
        · simp
      · have hne : x≠x₀ := by
          intro h
          apply he
          rw [h]
          rfl
        rw [if_neg hne]
        apply Finset.prod_eq_zero (Finset.mem_univ (side a b r hs w))
        rw [mat_small a b r hs cov w _ _ (hy _) (hw _)]
        exact if_neg (Ne.symm he)
    · push_neg at hw
      obtain ⟨i,hi⟩ := hw
      have hne : x≠x₀ := fun h=>hi (congrArg (fun t => (t i).1) h)
      rw [if_neg hne]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (mat_word_zero a b r hs cov i _ _ (by rw [hy i]; exact Ne.symm hi))
  · have hsval : sval (k:=k) a b r x=0 := if_neg hx
    have hne : x≠x₀ := fun h=>hx (h.symm ▸ canonicalX_good a b r w z)
    rw [hsval,zero_mul,if_neg hne]

theorem kernel_bad (cov : PIdx (2*r) → k)
    (y : ∀ i, OldIdx a b (2*r) i) (hy : ¬commonWords a b (2*r) y) :
    ∀ x : ∀ i, SIdx a b r i, sval a b r x * ∏ i : B,mat a b r hs cov i (y i) (x i)=0 := by
  intro x
  by_cases hx : sourceGood a b r x
  · have hsval : sval (k:=k) a b r x=1 := if_pos hx
    rw [hsval,one_mul]
    have h : ∃ i,(y i).1≠(x i).1 := by
      by_contra! h
      exact hy (fun i=>(h i).trans ((hx.1 i).trans (h a).symm))
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (mat_word_zero a b r hs cov i _ _ hi)
  · have hsval : sval (k:=k) a b r x=0 := if_neg hx
    rw [hsval,zero_mul]

theorem canonicalKernel (hs : Small a b r) (hab : a ≠ b) (cov : PIdx (2*r) → k) :
    MPR.canonicalKernel a b r cov :=
  ⟨mat a b r hs cov,mat_values a b r hs cov,
   kernel_good a b r hs hab cov,kernel_bad a b r hs cov⟩
end MPRKernel
end



namespace MPRFinish
open Classical SpectralWidthBase MPR
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
noncomputable section

theorem active_partition (a b : B) (hab : a≠ b) {n : Nat} (w : Word n) :
    Fintype.card {q : Fin n // a=active a b w q} +
      Fintype.card {q : Fin n // b=active a b w q}=n := by
  let p : Fin n→Prop := fun q=>a=active a b w q
  let e : {q : Fin n // ¬p q} ≃ {q : Fin n // b=active a b w q} :=
    Equiv.subtypeEquivRight (fun q=>by
      unfold p active
      cases h : w q <;> simp [h,hab,Ne.symm hab])
  have hc := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_congr e] at hc
  exact hc

theorem small_side (a b : B) (hab : a≠ b) (r : Nat) :
    ∀ w : Word (2*r), ∃ i : B, (i=a ∨ i=b) ∧
      Nonempty (Bits a b w i ↪ (Fin r→Fin 2)) := by
  intro w
  have hc := active_partition a b hab w
  have h : Fintype.card {q : Fin (2*r) // a=active a b w q}≤ r ∨
      Fintype.card {q : Fin (2*r) // b=active a b w q}≤ r := by omega
  rcases h with ha|hb
  · refine ⟨a,Or.inl rfl,Function.Embedding.nonempty_of_card_le ?_⟩
    simp only [Bits,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) ha
  · refine ⟨b,Or.inr rfl,Function.Embedding.nonempty_of_card_le ?_⟩
    simp only [Bits,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hb

theorem uval_indicator (a b : B) (n : Nat) (t : PIdx n) (y : ∀ i, OldIdx a b n i) :
    uval (k:=k) a b n t y =
      if commonWords a b n y ∧ t=pFromOld a b n y then 1 else 0 := by
  unfold uval
  congr 1
  apply propext
  constructor
  · rintro ⟨hw,hb⟩
    have he : t.1=(y a).1 := (hw a).symm
    refine ⟨fun i=>(hw i).trans he,?_⟩
    apply Prod.ext he
    funext q
    change t.2 q = oldBit a b (y (active a b (y a).1 q)) q
    rw [←he]
    exact (hb q).symm
  · rintro ⟨hw,rfl⟩
    exact ⟨hw,fun _=>rfl⟩

theorem kernel_to_restriction (a b : B) (r : Nat) (cov : PIdx (2*r)→k)
    (hK : canonicalKernel a b r cov) : canonicalRestriction a b r cov := by
  obtain ⟨M,hpal,hyes,hno⟩ := hK
  refine ⟨M,?_,hpal⟩
  intro y
  simp_rw [uval_indicator]
  by_cases hw : commonWords a b (2*r) y
  · obtain ⟨x₀,hx⟩ := hyes y hw
    simp only [hw,true_and]
    simp_rw [hx]
    rw [Finset.sum_eq_single (pFromOld a b (2*r) y),
        Finset.sum_eq_single x₀]
    · simp
    · intro x hx hne
      simp [hne]
    · simp
    · intro t ht hne
      simp [hne]
    · simp
  · simp [hw,hno y hw]

theorem transport (a b : B) (r : Nat)
    (ep : Fin ((MPR.U (k:=k) a b r).1 none) ≃ PIdx (2*r))
    (eo : ∀ i : B, Fin ((MPR.U (k:=k) a b r).1 (some i)) ≃ OldIdx a b (2*r) i)
    (e : ∀ i : B, Fin ((MPR.V (k:=k) a b r).1 i) ≃ SIdx a b r i)
    (hu : ucoord a b r ep eo) (hv : vcoord a b r e)
    (covector : Fin ((MPR.U (k:=k) a b r).1 none) → k)
    (h : canonicalRestriction a b r (covector ∘ ep.symm)) :
    ∃ maps : ∀ i : B, Matrix (Fin ((MPR.U (k:=k) a b r).1 (some i))) (Fin ((MPR.V (k:=k) a b r).1 i)) k,
      (∀ y : ∀ i : B, Fin ((MPR.U (k:=k) a b r).1 (some i)),
        (∑ t : Fin ((MPR.U (k:=k) a b r).1 none), covector t *
          (MPR.U (k:=k) a b r).2 (fun j=>match j with | none=>t | some i=>y i)) =
        ∑ x : ∀ i : B, Fin ((MPR.V (k:=k) a b r).1 i),
          (MPR.V (k:=k) a b r).2 x * ∏ i, maps i (y i) (x i)) ∧
      (∀ i j h, maps i j h=0 ∨ maps i j h=1 ∨ ∃ t, maps i j h=covector t) := by
  obtain ⟨M,heq,hpal⟩ := h
  let maps (i : B) (j : Fin ((MPR.U (k:=k) a b r).1 (some i)))
      (h : Fin ((MPR.V (k:=k) a b r).1 i)) : k := M i (eo i j) (e i h)
  refine ⟨maps,?_,?_⟩
  · intro y
    let yy := fun i=>eo i (y i)
    calc
      _ = ∑ t : PIdx (2*r), (covector ∘ ep.symm) t * uval a b (2*r) t yy := by
        apply Fintype.sum_equiv ep
        intro t
        rw [hu]
        simp [Function.comp_apply,Equiv.symm_apply_apply,yy]
      _ = ∑ x : (∀ i, SIdx a b r i), sval a b r x * ∏ i, M i (yy i) (x i) := heq yy
      _ = _ := by
        symm
        apply Fintype.sum_equiv (Equiv.piCongrRight e)
        intro x
        rw [hv]
        rfl
  · intro i j h
    rcases hpal i (eo i j) (e i h) with h0|h1|⟨t,ht⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨ep.symm t,ht⟩)

end
end MPRFinish


theorem MidpointPowerRestriction : (
∀ (k : Type*) (B : Type*) [_root_.Field k] [_root_.Fintype B],
  ∀ a b : B, a ≠ b →
  letI : _root_.DecidableEq B := _root_.Classical.decEq B
  let Tensor (I : Type _) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : Type _) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : Type _) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let J := _root_.Option B
  let p : J := _root_.Option.none
  let diagonal (I : Type _) [_root_.DecidableEq I]
      (S : _root_.Finset I) (r : _root_.Nat) : Tensor I :=
    ⟨fun i => if i ∈ S then r else 1, fun x =>
      @_root_.ite k (∀ i j : ↥S, (x i.val).val = (x j.val).val)
        (_root_.Classical.propDecidable _) 1 0⟩
  let wire (I : Type _) [_root_.DecidableEq I] (x y : I) : Tensor I :=
    diagonal I (_root_.Insert.insert x (_root_.Insert.insert y ∅)) 2
  let power (I : Type _) (U : Tensor I) (n : _root_.Nat) : Tensor I :=
    _root_.Nat.rec (one I) (fun _ V => tensorProduct I V U) n
  let X := wire J (_root_.Option.some a) p
  let Y := wire J p (_root_.Option.some b)
  let Z := directSum J X Y
  let P := tensorProduct B (power B (diagonal B _root_.Finset.univ 2) 2) (wire B a b)
  ∀ r : _root_.Nat,
    let U := power J Z (2 * r)
    let V := power B P r
    ∀ covector : _root_.Fin (U.1 p) → k,
      let outputDims (i : B) := U.1 (_root_.Option.some i)
      ∃ maps : ∀ i : B, _root_.Matrix (_root_.Fin (outputDims i)) (_root_.Fin (V.1 i)) k,
        (∀ y : ∀ i : B, _root_.Fin (outputDims i),
          let withNewIndex (t : _root_.Fin (U.1 p)) : ∀ j : J, _root_.Fin (U.1 j)
            | .none => t
            | .some i => y i
          _root_.Finset.sum _root_.Finset.univ (fun t => covector t * U.2 (withNewIndex t)) =
            _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : B, _root_.Fin (V.1 i) =>
              V.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : B => maps i (y i) (x i)))) ∧
        ∀ (i : B) (j : _root_.Fin (outputDims i)) (h : _root_.Fin (V.1 i)),
          maps i j h = 0 ∨ maps i j h = 1 ∨ ∃ t : _root_.Fin (U.1 p), maps i j h = covector t
) :=
(by
  intro k B _ _ a b hab
  letI : DecidableEq B := Classical.decEq B
  dsimp only
  intro r covector
  let ep := MPRWords.encP (k:=k) a b (2*r)
  let eo := fun i => MPRWords.encOld (k:=k) a b i (2*r)
  let e := fun i => MPRSource.sourceEquiv (k:=k) a b r i
  have hs : MPRKernel.Small a b r := MPRFinish.small_side a b hab r
  have hK := MPRKernel.canonicalKernel a b r hs hab (covector ∘ ep.symm)
  have h := MPRFinish.kernel_to_restriction a b r (covector ∘ ep.symm) hK
  exact MPRFinish.transport a b r ep eo e (MPRWords.coordinates a b r)
    (MPRSource.source_coord a b r) covector h
)
