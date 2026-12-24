import Mathlib
import Proofs.SignedTraceVerification

set_option maxHeartbeats 2000000

/- Article §A.7 p.105, Sources/paper.tex lines 7973–8022: use genuine source deterministic matching decomposition and mask-based accelerated colouring; BenesSlotPermutationNetwork gives polynomial Boolean-size (not linear-time) and SparseCompaction handles partial injective compaction (not greedy colouring). SignedTraceVerification is a verification result for a WType local-processor trace, not a native word-machine implementation theorem. These existing proofs are not credited as sufficient. Actual author-cited OpenAI source designs GridWiringNetwork (blob c67720db8961fde7986b245c540224f329bb5cbe) railPin/source_read/network_eval and RAMTranscript (blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e) localRecords/Validator/validators_iff at revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64, previously independently read raw bytes and verified Git blobs. Typed position layouts and exact local-to-global trace correspondence inspire proof structure only; no imported external proofs. No source defect currently identified; the endpoint requires both combinatorial decomposition and actual linear-cost VM witness. -/
namespace LCRNative
abbrev Instr (R : Nat) := Fin 15 × Fin R × Fin R × Fin R × Nat
abbrev WordState (R w : Nat) := Nat × (Fin R → BitVec w) × (BitVec w → BitVec w)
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


end LCRNative


namespace LCRLayout

def B (D : Nat) := D^6
def C (D : Nat) := 4*D^5
def K (D m : Nat) := (m+B D-1)/B D
def next (D m : Nat) := K D m*C D
abbrev GroupPos (D m : Nat) := Fin (K D m) × Fin (D*C D)
abbrev Coord (D m : Nat) := Fin D × Fin (K D m) × Fin (C D)
abbrev ChildPos (D m : Nat) := Fin D × Fin (next D m)

theorem B_pos {D} (hD : 0<D) : 0<B D := by unfold B; positivity
theorem C_pos {D} (hD : 0<D) : 0<C D := by unfold C; positivity
theorem DC_eq (D : Nat) : D*C D = 4*B D := by unfold C B; ring

theorem block_lt {D m} (hD : 0<D) (x : Fin m) : x.val/B D<K D m := by
  have hb := B_pos hD
  have h := Nat.mod_add_div (m+B D-1) (B D)
  have hr := Nat.mod_lt (m+B D-1) hb
  unfold K
  apply (Nat.div_lt_iff_lt_mul hb).2
  rw [Nat.mul_comm]
  omega

def block {D m} (hD : 0<D) (x : Fin m) : Fin (K D m) := ⟨x.val/B D,block_lt hD x⟩
def oldOff {D m} (hD : 0<D) (x : Fin m) : Fin (D*C D) :=
  ⟨x.val % B D, by rw [DC_eq]; have := Nat.mod_lt x.val (B_pos hD); omega⟩
def oldPos {D m} (hD : 0<D) : Fin m ↪ GroupPos D m where
  toFun x := (block hD x, oldOff hD x)
  inj' := by
    intro x y h
    have hb := congrArg (fun p : GroupPos D m => p.1.val) h
    have ho := congrArg (fun p : GroupPos D m => p.2.val) h
    change x.val/B D=y.val/B D at hb
    change x.val%B D=y.val%B D at ho
    apply Fin.ext
    calc
      x.val = x.val%B D+B D*(x.val/B D) := (Nat.mod_add_div _ _).symm
      _ = y.val%B D+B D*(y.val/B D) := by rw [hb,ho]
      _ = y.val := Nat.mod_add_div _ _

-- A fixed equivalence reorders the local color, block, rank coordinates.
def groupCoord (D m : Nat) : Coord D m ≃ GroupPos D m where
  toFun p := (p.2.1, finProdFinEquiv (p.1,p.2.2))
  invFun p := ((finProdFinEquiv.symm p.2).1,p.1,(finProdFinEquiv.symm p.2).2)
  left_inv := by rintro ⟨c,b,r⟩; simp
  right_inv := by
    rintro ⟨b,r⟩
    change (b,finProdFinEquiv (finProdFinEquiv.symm r))=(b,r)
    rw [Equiv.apply_symm_apply]

def childCoord (D m : Nat) : Coord D m ≃ ChildPos D m where
  toFun p := (p.1,finProdFinEquiv p.2)
  invFun p := (p.1,finProdFinEquiv.symm p.2)
  left_inv := by rintro ⟨c,b,r⟩; simp
  right_inv := by
    rintro ⟨c,z⟩
    unfold next at z ⊢
    change (c,finProdFinEquiv (finProdFinEquiv.symm z))=(c,z)
    rw [Equiv.apply_symm_apply]

def wire (D m : Nat) : GroupPos D m ≃ ChildPos D m :=
  (groupCoord D m).symm.trans (childCoord D m)

def fiber {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (b : Fin (K D m)) (c : Fin D) : Finset (Fin a) :=
  Finset.univ.filter (fun i => block hD (side i)=b ∧ color i=c)

def Admissible {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D) : Prop :=
  ∀ b c, (fiber hD side color b c).card ≤ C D

theorem mem_fiber {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (i : Fin a) : i ∈ fiber hD side color (block hD (side i)) (color i) := by simp [fiber]

def rank {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (i : Fin a) : Fin (C D) :=
  let S := fiber hD side color (block hD (side i)) (color i)
  let r := (S.orderIsoOfFin rfl).symm ⟨i,mem_fiber hD side color i⟩
  ⟨r.val, r.isLt.trans_le (h _ _)⟩

def assigned {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (i : Fin a) : Coord D m :=
  (color i,block hD (side i),rank hD side color h i)

theorem assigned_injective {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) : Function.Injective (assigned hD side color h) := by
  intro i j hij
  have hc := congrArg Prod.fst hij
  have hb := congrArg (fun p : Coord D m => p.2.1) hij
  have hr := congrArg (fun p : Coord D m => p.2.2.val) hij
  change color i = color j at hc
  change block hD (side i)=block hD (side j) at hb
  change (rank hD side color h i).val=(rank hD side color h j).val at hr
  let S := fiber hD side color (block hD (side i)) (color i)
  have hj : j∈S := by simp [S,fiber,hc,hb]
  have he : ((S.orderIsoOfFin rfl).symm ⟨i,mem_fiber hD side color i⟩).val =
      ((S.orderIsoOfFin rfl).symm ⟨j,hj⟩).val := by
    unfold rank at hr
    dsimp [S]
    simp only [Finset.orderIsoOfFin_symm_apply] at hr ⊢
    simpa only [← hb,← hc] using hr
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (Fin.ext he))

def assignedGroup {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) : Fin a ↪ GroupPos D m :=
  ⟨fun i => groupCoord D m (assigned hD side color h i), (groupCoord D m).injective.comp (assigned_injective hD side color h)⟩

def assignedChild {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) : Fin a ↪ ChildPos D m :=
  ⟨fun i => childCoord D m (assigned hD side color h i), (childCoord D m).injective.comp (assigned_injective hD side color h)⟩

theorem same_group {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (i : Fin a) :
    (oldPos hD (side i)).1 = (assignedGroup hD side color h i).1 := rfl

theorem same_child {D m a} (hD : 0<D) (left right : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (hl : Admissible hD left color) (hr : Admissible hD right color) (i : Fin a) :
    (assignedChild hD left color hl i).1 = (assignedChild hD right color hr i).1 := rfl

theorem wire_assigned {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (i : Fin a) :
    wire D m (assignedGroup hD side color h i) = assignedChild hD side color h i := by
  simp [wire,assignedGroup,assignedChild]

end LCRLayout
namespace LCRLayout
theorem cover {D m} (hD : 0<D) : m ≤ K D m * B D := by
  have hb := B_pos hD
  have h := Nat.mod_add_div (m+B D-1) (B D)
  have hr := Nat.mod_lt (m+B D-1) hb
  unfold K
  rw [Nat.mul_comm]
  omega

theorem cover_upper {D m} (hD : 0<D) : K D m * B D < m+B D := by
  have hb := B_pos hD
  have h := Nat.mod_add_div (m+B D-1) (B D)
  unfold K
  rw [Nat.mul_comm]
  omega

theorem next_lower {D m} (hD : 0<D) : m ≤ D*next D m := by
  calc
    m ≤ K D m * B D := cover hD
    _ ≤ K D m * (4*B D) := Nat.mul_le_mul_left _ (by omega)
    _ = D*next D m := by unfold next; rw [← DC_eq]; ring

theorem next_upper {D m} (hD : 0<D) (hm : B D ≤ m) : D*next D m ≤ 8*m := by
  calc
    D*next D m = 4*(K D m*B D) := by unfold next C B; ring
    _ ≤ 8*m := by have := cover_upper (m:=m) hD; omega

def levelLength (D m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => next D (levelLength D m j)

theorem length_lower {D m} (hD : 0<D) (r j : Nat) (hj : j≤r)
    (hm : D^r * B D ≤ m) : D^(r-j)*B D ≤ levelLength D m j := by
  induction j with
  | zero => simpa [levelLength] using hm
  | succ j ih =>
    have hprev := ih (by omega)
    have hstep := next_lower (m:=levelLength D m j) hD
    have hpow : r-j = (r-(j+1))+1 := by omega
    rw [hpow,pow_succ] at hprev
    change D^(r-(j+1))*B D ≤ next D (levelLength D m j)
    apply Nat.le_of_mul_le_mul_left (c:=D) _ hD
    calc
      _ = D^(r-(j+1))*D*B D := by ring
      _ ≤ levelLength D m j := hprev
      _ ≤ _ := hstep

theorem total_upper {D m} (hD : 0<D) (r j : Nat) (hj : j≤r)
    (hm : D^r * B D ≤ m) : D^j*levelLength D m j ≤ 8^j*m := by
  induction j with
  | zero => simp [levelLength]
  | succ j ih =>
    have hprev := ih (by omega)
    have hl := length_lower hD r j (by omega) hm
    have hpow : 1≤D^(r-j) := by
      have : 0<D^(r-j) := by positivity
      omega
    have hB : B D≤levelLength D m j := by
      calc
        B D = 1*B D := by simp
        _ ≤ D^(r-j)*B D := Nat.mul_le_mul_right _ hpow
        _ ≤ _ := hl
    have hs := next_upper hD hB
    rw [pow_succ,pow_succ,levelLength]
    calc
      _ = D^j*(D*next D (levelLength D m j)) := by ring
      _ ≤ D^j*(8*levelLength D m j) := Nat.mul_le_mul_left _ hs
      _ = 8*(D^j*levelLength D m j) := by ring
      _ ≤ 8*(8^j*m) := Nat.mul_le_mul_left _ hprev
      _ = _ := by ring

def rounds (d : Nat) := 6*(d-1)
theorem exact_stage_count (d : Nat) : 2*rounds d+1 = 12*(d-1)+1 := by unfold rounds; omega
end LCRLayout
namespace LCRLayout

def stageLevel (r : Nat) (s : Fin (2*r+1)) := min s.val (2*r-s.val)
theorem stageLevel_le (r : Nat) (s : Fin (2*r+1)) : stageLevel r s≤r := by
  unfold stageLevel
  omega

def groupCount (D m r : Nat) (s : Fin (2*r+1)) : Nat :=
  let j := stageLevel r s
  if j=r then D^j else D^j*K D (levelLength D m j)
def groupSize (D m r : Nat) (s : Fin (2*r+1)) : Nat :=
  let j := stageLevel r s
  if j=r then levelLength D m j else D*C D
def Position (D m r : Nat) (s : Fin (2*r+1)) := Σ _ : Fin (groupCount D m r s), Fin (groupSize D m r s)

theorem stage_bound {D m r} (hD : 0<D) (hm : D^r * B D ≤ m) (s : Fin (2*r+1)) :
    groupCount D m r s * groupSize D m r s ≤ (8^(r+1))*m := by
  let j := stageLevel r s
  have hj : j≤r := stageLevel_le r s
  have htotal := total_upper hD r j hj hm
  unfold groupCount groupSize
  change (if j=r then D^j else D^j*K D (levelLength D m j)) *
    (if j=r then levelLength D m j else D*C D) ≤ _
  split_ifs with he
  · have hpow : (8:Nat)^j≤8^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact htotal.trans (Nat.mul_le_mul_right _ hpow)
  · have hl := length_lower hD r j hj hm
    have hpow : 1≤D^(r-j) := by
      have : 0<D^(r-j) := by positivity
      omega
    have hB : B D≤levelLength D m j := by
      calc
        B D = 1*B D := by simp
        _ ≤ D^(r-j)*B D := Nat.mul_le_mul_right _ hpow
        _ ≤ _ := hl
    have hnext := next_upper hD hB
    have hpow' : (8:Nat)^(j+1)≤8^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ = D^j*(D*next D (levelLength D m j)) := by unfold next; ring
      _ ≤ D^j*(8*levelLength D m j) := Nat.mul_le_mul_left _ hnext
      _ = 8*(D^j*levelLength D m j) := by ring
      _ ≤ 8*(8^j*m) := Nat.mul_le_mul_left _ htotal
      _ = 8^(j+1)*m := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hpow'

theorem groupSize_lower {D m r} (hD : 0<D) (hm : D^r * B D ≤ m) (s : Fin (2*r+1)) :
    B D≤groupSize D m r s := by
  unfold groupSize
  dsimp only
  split_ifs with he
  · have h := length_lower hD r (stageLevel r s) (stageLevel_le r s) hm
    rw [he,Nat.sub_self,pow_zero,one_mul] at h
    simpa only [he] using h
  · rw [DC_eq]; omega

end LCRLayout

namespace LCRLayout
theorem central_upper {D m r Q} (hD : 0<D) (hm : D^r * B D ≤ m)
    (hM : m≤Q*(D^r*B D)) : levelLength D m r≤8^r*Q*B D := by
  have hl := total_upper hD r r (Nat.le_refl _) hm
  apply Nat.le_of_mul_le_mul_left (c:=D^r) _ (by positivity)
  calc
    _ ≤ 8^r*m := hl
    _ ≤ 8^r*(Q*(D^r*B D)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring

theorem groupSize_upper {D m r Q} (hD : 0<D) (hm : D^r * B D ≤ m)
    (hM : m≤Q*(D^r*B D)) (s : Fin (2*r+1)) :
    groupSize D m r s ≤ (4+8^r*Q)*B D := by
  unfold groupSize
  dsimp only
  split_ifs with he
  · rw [he]
    have h := central_upper hD hm hM
    exact h.trans (by rw [Nat.add_mul]; omega)
  · rw [DC_eq,Nat.add_mul]; omega

-- Exact next-row assignment in a chosen child, including empty children.
def colorFiber {D a} (color : Fin a → Fin D) (c : Fin D) : Finset (Fin a) :=
  Finset.univ.filter (fun i => color i=c)

def childSide {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (c : Fin D) :
    Fin (colorFiber color c).card ↪ Fin (next D m) where
  toFun i := (assignedChild hD side color h ((colorFiber color c).orderIsoOfFin rfl i).val).2
  inj' := by
    intro i j hij
    let e := (colorFiber color c).orderIsoOfFin rfl
    have hi : color (e i).val=c := by
      have hp := (e i).property
      change (e i).val ∈ Finset.univ.filter (fun k => color k=c) at hp
      exact (Finset.mem_filter.mp hp).2
    have hj : color (e j).val=c := by
      have hp := (e j).property
      change (e j).val ∈ Finset.univ.filter (fun k => color k=c) at hp
      exact (Finset.mem_filter.mp hp).2
    have he : assignedChild hD side color h (e i).val = assignedChild hD side color h (e j).val := by
      apply Prod.ext
      · change color (e i).val=color (e j).val
        rw [hi,hj]
      · exact hij
    exact e.injective (Subtype.ext ((assignedChild hD side color h).injective he))

-- Fixed embedding into the next round's blocks, and its partial reversal.
def wireNext {D m} (hD : 0<D) :
    GroupPos D m ↪ (Fin D × GroupPos D (next D m)) where
  toFun p := ((wire D m p).1,oldPos hD (wire D m p).2)
  inj' := by
    intro p q h
    apply (wire D m).injective
    apply Prod.ext
    · exact congrArg (fun x : Fin D × GroupPos D (next D m) => x.1) h
    · exact (oldPos hD).injective (congrArg (fun x : Fin D × GroupPos D (next D m) => x.2) h)

theorem wireNext_assigned {D m a} (hD : 0<D) (side : Fin a ↪ Fin m) (color : Fin a → Fin D)
    (h : Admissible hD side color) (i : Fin a) :
    wireNext hD (assignedGroup hD side color h i) =
      (color i,oldPos hD (assignedChild hD side color h i).2) := by
  change ((wire D m (assignedGroup hD side color h i)).1,
    oldPos hD (wire D m (assignedGroup hD side color h i)).2) = _
  rw [wire_assigned]
  rfl

end LCRLayout
namespace LCRLayout

theorem initial_bounds (d g : Nat) (hd : 0<d) :
    let D := 2^(g/(6*d))
    let r := rounds d
    D^r*B D≤2^g ∧ 2^g≤2^(6*d)*(D^r*B D) := by
  dsimp only
  have hr : rounds d+6=6*d := by unfold rounds; omega
  have hid : (2^(g/(6*d)))^(rounds d)*B (2^(g/(6*d))) =
      2^((g/(6*d))*(6*d)) := by
    unfold B
    rw [← pow_add,hr,← pow_mul]
  rw [hid,← pow_add]
  have hq := Nat.div_mul_le_self g (6*d)
  have hp : 0<6*d := by omega
  have hmod := Nat.mod_lt g hp
  have he := Nat.mod_add_div g (6*d)
  rw [Nat.mul_comm (6*d)] at he
  constructor
  · exact Nat.pow_le_pow_right (by decide) hq
  · apply Nat.pow_le_pow_right (by decide)
    omega

-- First and last exterior embeddings, independent of the permutation,
-- with group profile exact after the zero-depth cast.
def exterior {D m r} (hD : 0<D) (hr : 0<r) (s : Fin (2*r+1))
    (hs : stageLevel r s=0) : Fin m ↪ Position D m r s := by
  have hc : groupCount D m r s=K D m := by simp [groupCount,hs,levelLength,show 0≠r by omega]
  have hz : groupSize D m r s=D*C D := by simp [groupSize,hs,show 0≠r by omega]
  exact (oldPos hD).trans ⟨fun p => ⟨Fin.cast hc.symm p.1, Fin.cast hz.symm p.2⟩, by
    intro a b h
    have h1 := congrArg (fun p : Position D m r s => p.1.val) h
    have h2 := congrArg (fun p : Position D m r s => p.2.val) h
    apply Prod.ext <;> apply Fin.ext <;> assumption⟩

theorem stageLevel_first (r : Nat) : stageLevel r (0 : Fin (2*r+1))=0 := by simp [stageLevel]
theorem stageLevel_last (r : Nat) : stageLevel r (Fin.last (2*r))=0 := by simp [stageLevel]

def exteriorIn {D m r} (hD : 0<D) (hr : 0<r) : Fin m ↪ Position D m r 0 :=
  exterior hD hr _ (stageLevel_first r)
def exteriorOut {D m r} (hD : 0<D) (hr : 0<r) : Fin m ↪ Position D m r (Fin.last (2*r)) :=
  exterior hD hr _ (stageLevel_last r)

end LCRLayout

/- Source inspiration (not imported): OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0. GridWiringNetwork.lean c67720db8961fde7986b245c540224f329bb5cbe, railPin/source_read/network_eval: typed mask and bit-address semantics. RAMTranscript.lean a1a07cdde3d589f9b45ac200b695fdfeaa2c416e localRecords/Validator/validators_iff: local record constraints imply global correspondence. All proofs here independently constructed against pinned Mathlib; finite union bound follows manuscript A.7. -/
open scoped BigOperators
namespace LCRAdvice

def hits {D L : Nat} (S : Finset (Fin D)) (a : Fin L → Fin D) : Nat :=
  ((Finset.univ : Finset (Fin L)).filter (fun i => a i ∈ S)).card

def bad {D r : Nat} (S : Finset (Fin D)) : Finset (Fin (2*r) → Fin D) :=
  Finset.univ.filter (fun a => r ≤ hits S a)

theorem weight_sum {D L} (S : Finset (Fin D)) :
    ∑ a : Fin L → Fin D, 3^(hits S a) = (D+2*S.card)^L := by
  classical
  let w (x : Fin D) : Nat := if x ∈ S then 3 else 1
  have hw : ∑ x, w x = D+2*S.card := by
    simp only [w,Finset.sum_ite,Finset.sum_const,smul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D))) (p := (· ∈ S))
    simp at h
    omega
  have hp (a : Fin L → Fin D) : ∏ i, w (a i) = 3^(hits S a) := by
    simp [w,hits,Finset.prod_ite]
  simp only [← hp]
  rw [← Fintype.prod_sum]
  simp [hw]

theorem bad_weight {D r} (S : Finset (Fin D)) :
    3^r * (bad (r:=r) S).card ≤ (D+2*S.card)^(2*r) := by
  calc
    _ = ∑ a ∈ bad (r:=r) S, 3^r := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ bad (r:=r) S, 3^hits S a := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a : Fin (2*r) → Fin D, 3^hits S a := by
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := weight_sum S

theorem bad_tail {D r} (S : Finset (Fin D)) (hS : 4*S.card ≤ D) :
    4^r * (bad (r:=r) S).card ≤ 3^r * D^(2*r) := by
  have h := bad_weight (r:=r) S
  have h' : (2*(D+2*S.card))^(2*r) ≤ (3*D)^(2*r) := Nat.pow_le_pow_left (by omega) _
  simp only [mul_pow] at h'
  have hh := Nat.mul_le_mul_left (2^(2*r)) h
  have he : 2^(2*r) = 4^r := by rw [pow_mul]; rfl
  rw [he] at hh h'
  rw [pow_mul 3 2 r] at h'
  have h3 : 9^r = 3^r * 3^r := by rw [← mul_pow]; rfl
  change 4^r*(D+2*S.card)^(2*r) ≤ 9^r*D^(2*r) at h'
  rw [h3] at h'
  have hc : 3^r * (4^r*(bad (r:=r) S).card) ≤ 3^r * (3^r*D^(2*r)) := by
    calc
      _ = 4^r*(3^r*(bad (r:=r) S).card) := by ring
      _ ≤ _ := hh.trans (h'.trans_eq (by ring))
  exact Nat.le_of_mul_le_mul_left hc (by positivity)

theorem bad_exponential {D g} (S : Finset (Fin D)) (hS : 4*S.card ≤ D) :
    2^(2*g)*(bad (r:=8*g) S).card ≤ D^(2*(8*g)) := by
  have ht := bad_tail (r:=8*g) S hS
  have hpow : 2^(2*g)*3^(8*g) ≤ 4^(8*g) := by
    repeat rw [pow_mul]
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hh : 3^(8*g)*(2^(2*g)*(bad (r:=8*g) S).card) ≤ 3^(8*g)*D^(2*(8*g)) := by
    calc
      _ = (2^(2*g)*3^(8*g))*(bad (r:=8*g) S).card := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hpow).trans ht
  exact Nat.le_of_mul_le_mul_left hh (by positivity)
end LCRAdvice

namespace LCRAdvice
abbrev Str (D g : Nat) := Fin (2*(8*g)) → Fin D
abbrev Family (D g : Nat) := Fin (D^4) → Str D g

def event {D g} (S : Finset (Fin D)) (R : Finset (Fin (D^4))) : Finset (Family D g) :=
  Fintype.piFinset (fun i => if i ∈ R then bad (r:=8*g) S else Finset.univ)

theorem event_card {D g} (S : Finset (Fin D)) (R : Finset (Fin (D^4))) :
    (event (g:=g) S R).card =
    (bad (r:=8*g) S).card^R.card * (D^(2*(8*g)))^(D^4-R.card) := by
  classical
  rw [event,Fintype.card_piFinset]
  calc
    _ = ∏ i : Fin (D^4), (if i ∈ R then (bad (r:=8*g) S).card else D^(2*(8*g))) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ R <;> simp [h]
    _ = _ := by
      rw [Finset.prod_ite]
      have hh := Finset.card_filter_add_card_filter_not
        (s:=(Finset.univ : Finset (Fin (D^4)))) (p:=(· ∈ R))
      simp at hh
      have hcard : (Finset.univ.filter (fun x : Fin (D^4) => x ∉ R)).card = D^4-R.card := by omega
      simp [hcard]

theorem event_scaled {D g} (S : Finset (Fin D)) (R : Finset (Fin (D^4)))
    (hS : 4*S.card ≤ D) (hR : R.card=D) :
    (2^(2*g))^D * (event (g:=g) S R).card ≤ (D^(2*(8*g)))^(D^4) := by
  have h := bad_exponential (g:=g) S hS
  have hc : R.card ≤ D^4 := by simpa using Finset.card_le_univ R
  rw [event_card,hR]
  calc
    _ = (2^(2*g)*(bad (r:=8*g) S).card)^D * (D^(2*(8*g)))^(D^4-D) := by rw [mul_pow]; ring
    _ ≤ (D^(2*(8*g)))^D * (D^(2*(8*g)))^(D^4-D) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h D)
    _ = _ := by rw [← pow_add]; congr 1; omega

def indexSet (D : Nat) : Finset (Finset (Fin D) × Finset (Fin (D^4))) :=
  ((Finset.univ : Finset (Fin D)).powerset.filter (fun S => 4*S.card≤D)).product
  ((Finset.univ : Finset (Fin (D^4))).powersetCard D)

theorem indexSet_bound (D : Nat) : (indexSet D).card ≤ 2^D*(D^4)^D := by
  unfold indexSet
  change ((_ : Finset (Finset (Fin D))) ×ˢ (_ : Finset (Finset (Fin (D^4))))).card ≤ _
  rw [Finset.card_product,Finset.card_powersetCard]
  apply Nat.mul_le_mul
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · simp only [Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow _ _

def forbiddenFamilies (D g : Nat) : Finset (Family D g) :=
  (indexSet D).biUnion (fun p => event (g:=g) p.1 p.2)

theorem forbidden_scaled (D g : Nat) :
    (2^(2*g))^D*(forbiddenFamilies D g).card ≤
    (2^D*(D^4)^D)*(D^(2*(8*g)))^(D^4) := by
  unfold forbiddenFamilies
  have hs := Finset.card_biUnion_le (s:=indexSet D) (t:=fun p => event (g:=g) p.1 p.2)
  calc
    _ ≤ (2^(2*g))^D * ∑ p ∈ indexSet D, (event (g:=g) p.1 p.2).card :=
      Nat.mul_le_mul_left _ hs
    _ = ∑ p ∈ indexSet D, (2^(2*g))^D * (event (g:=g) p.1 p.2).card := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ indexSet D, (D^(2*(8*g)))^(D^4) := by
      apply Finset.sum_le_sum
      intro p hp
      have h := Finset.mem_product.mp hp
      exact event_scaled p.1 p.2 (Finset.mem_filter.mp h.1).2 (Finset.mem_powersetCard.mp h.2).2
    _ = (indexSet D).card * (D^(2*(8*g)))^(D^4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (indexSet_bound D)

theorem exists_advice_abstract (D g : Nat) (hD : 0<D) (hsmall : 2*D^4 < 2^(2*g)) :
    ∃ F : Family D g, ∀ S : Finset (Fin D), 4*S.card ≤ D →
      ((Finset.univ : Finset (Fin (D^4))).filter (fun i => 8*g ≤ hits S (F i))).card < D := by
  classical
  have htotal : Fintype.card (Family D g) = (D^(2*(8*g)))^(D^4) := by simp
  have htotalpos : 0 < Fintype.card (Family D g) := by rw [htotal]; positivity
  have hlt : 2^D*(D^4)^D < (2^(2*g))^D := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hsmall (by omega)
  have hh := forbidden_scaled D g
  rw [← htotal] at hh
  have hcard : (forbiddenFamilies D g).card < Fintype.card (Family D g) := by
    by_contra! h
    have h' := Nat.mul_le_mul_left ((2^(2*g))^D) h
    have h'' := Nat.mul_lt_mul_of_pos_right hlt htotalpos
    omega
  have hne : ((Finset.univ : Finset (Family D g)) \ forbiddenFamilies D g).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  obtain ⟨F,hF⟩ := hne
  refine ⟨F,?_⟩
  intro S hS
  by_contra! hbad
  obtain ⟨R,hR,hcardR⟩ := Finset.exists_subset_card_eq hbad
  have hidx : (S,R) ∈ indexSet D := by
    simp [indexSet,hS,hcardR]
  have hmem : F ∈ event (g:=g) S R := by
    rw [event,Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ R
    · simp only [if_pos hi,bad,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (Finset.mem_filter.mp (hR hi)).2
    · simp [hi]
  have hfor : F ∈ forbiddenFamilies D g := Finset.mem_biUnion.mpr ⟨(S,R),hidx,hmem⟩
  exact (Finset.mem_sdiff.mp hF).2 hfor
end LCRAdvice

namespace LCRAdvice
theorem exists_advice (d g : Nat) (hd : 0<d) (hg : 0<g) :
    let D := 2^(g/(6*d))
    ∃ F : Family D g, ∀ S : Finset (Fin D), S.card ≤ D/4 →
      ((Finset.univ : Finset (Fin (D^4))).filter (fun i => 8*g ≤ hits S (F i))).card < D := by
  let D := 2^(g/(6*d))
  have hh : 6*d*(g/(6*d)) ≤ g := Nat.mul_div_le _ _
  have hpow : 1+4*(g/(6*d)) < 2*g := by
    have hm : 6*(g/(6*d)) ≤ 6*d*(g/(6*d)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hs : 2*D^4 < 2^(2*g) := by
    dsimp [D]
    calc
      _ = 2^(1+(g/(6*d))*4) := by rw [pow_add,pow_mul]; rfl
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨F,hF⟩ := exists_advice_abstract D g (by dsimp [D]; positivity) hs
  exact ⟨F,fun S hS => hF S (by omega)⟩

theorem advice_mem_large (d g : Nat) (hd : 0<d) (hg : 6*d*(6*d) ≤ g) :
    g ≤ (2^(g/(6*d)))^2 := by
  let h := g/(6*d)
  have h6 : 0<6*d := by omega
  have hge : 6*d ≤ h := (Nat.le_div_iff_mul_le h6).mpr (by simpa [Nat.mul_comm] using hg)
  have h1 : h+1 ≤ 2^h := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [pow_succ]
      omega
  have h2 : 6*d ≤ 2^h := by omega
  have h3 : g < (h+1)*(6*d) := by
    exact (Nat.div_lt_iff_lt_mul h6).mp (by change h < h+1; omega)
  exact (Nat.le_of_lt h3).trans (by simpa [pow_two] using Nat.mul_le_mul h1 h2)

theorem occurrences_count (D g : Nat) (F : Family D g) :
    ∑ c : Fin D, ((Finset.univ : Finset (Fin (D^4) × Fin (2*(8*g)))).filter
      (fun p => F p.1 p.2 = c)).card = D^4*(2*(8*g)) := by
  classical
  simpa [Fintype.card_prod,Fintype.card_fin] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (s:= (Finset.univ : Finset (Fin (D^4) × Fin (2*(8*g)))))
      (t:= (Finset.univ : Finset (Fin D))) (g:=fun p => F p.1 p.2))

theorem memory_words (d g : Nat) (hd : 0<d) (hg : 6*d*(6*d) ≤ g) :
    let D := 2^(g/(6*d))
    D^4*(2*(8*g)) ≤ 16*D^6 := by
  dsimp
  have h := advice_mem_large d g hd hg
  calc
    _ = 16*(2^(g/(6*d)))^4*g := by ring
    _ ≤ 16*(2^(g/(6*d)))^4*(2^(g/(6*d)))^2 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem firstFreeTable_words (g : Nat) : 2^(g/2) ≤ 2^g :=
  Nat.pow_le_pow_right (by decide) (by omega)

end LCRAdvice

namespace LCRAdvice
def forbiddenMask {D L} (S : Finset (Fin D)) (a : Fin L → Fin D) : BitVec L :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (a i ∈ S)))).cast (by simp)

theorem forbiddenMask_bit {D L} (S : Finset (Fin D)) (a : Fin L → Fin D) (i : Fin L) :
    (forbiddenMask S a).getLsbD i.val = decide (a i ∈ S) := by
  unfold forbiddenMask
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem mask_union {D L} (S T : Finset (Fin D)) (a : Fin L → Fin D) (i : Fin L) :
    ((forbiddenMask S a) ||| (forbiddenMask T a)).getLsbD i.val = decide (a i ∈ S ∪ T) := by
  rw [BitVec.getLsbD_or,forbiddenMask_bit,forbiddenMask_bit]
  simp

def firstFree {w : Nat} (a : BitVec w) : Option (Fin w) :=
  (List.ofFn (fun i : Fin w => i)).find? (fun i => !(a.getLsbD i.val))

theorem firstFree_some {w} (a : BitVec w) (i : Fin w) (h : firstFree a = some i) :
    a.getLsbD i.val = false := by
  have hh := List.find?_some h
  simpa using hh

theorem firstFree_none {w} (a : BitVec w) (h : firstFree a = none) :
    ∀ i : Fin w, a.getLsbD i.val = true := by
  intro i
  have hh := List.find?_eq_none.mp h i (by simp)
  simpa using hh
end LCRAdvice

namespace LCRAdvice
theorem full_union_charge {D r} (S T : Finset (Fin D)) (a : Fin (2*r) → Fin D)
    (h : ∀ i, a i ∈ S ∪ T) : r ≤ hits S a ∨ r ≤ hits T a := by
  classical
  let s := (Finset.univ : Finset (Fin (2*r))).filter (fun i => a i ∈ S)
  let t := (Finset.univ : Finset (Fin (2*r))).filter (fun i => a i ∈ T)
  have hu : s ∪ t = Finset.univ := by
    ext i
    simpa [s,t] using h i
  have hc := Finset.card_union_le s t
  rw [hu,Finset.card_univ,Fintype.card_fin] at hc
  unfold hits
  change r ≤ s.card ∨ r ≤ t.card
  omega

-- For a fixed pair-of-residues string index, an endpoint's own residue
-- is fixed. Across the padded block, at most D^4 occurrences.
theorem residue_count (D : Nat) (r : Fin (D^2)) (hD : 0<D) :
    ((Finset.univ : Finset (Fin (D^6))).filter (fun i => i.val % D^2 = r.val)).card ≤ D^4 := by
  let S := (Finset.univ : Finset (Fin (D^6))).filter (fun i => i.val % D^2 = r.val)
  have hpos : 0<D^2 := by positivity
  let f (i : S) : Fin (D^4) := ⟨i.val.val / D^2, by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    have hi := i.val.isLt
    rw [← pow_add]
    exact hi⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Fin.ext
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have hq := congrArg Fin.val h
    change a.val.val / D^2 = b.val.val / D^2 at hq
    calc
      a.val.val = a.val.val % D^2 + D^2*(a.val.val / D^2) := (Nat.mod_add_div _ _).symm
      _ = b.val.val := by rw [ha,← hb,hq,Nat.mod_add_div]
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe,Fintype.card_fin] at hc
  exact hc

end LCRAdvice

namespace LCRAdvice
theorem succ_le_two_pow (g : Nat) : g+1 ≤ 2^g := by
  induction g with
  | zero => decide
  | succ g ih => rw [pow_succ]; omega

theorem occurrence_fits (d g : Nat) (hd : 0<d) (hg : 0<g) :
    let D := 2^(g/(6*d))
    D^4*(2*(8*g)) < 2^(16*g) := by
  dsimp
  have hh : 6*d*(g/(6*d)) ≤ g := Nat.mul_div_le _ _
  have h1 : 4*(g/(6*d)) ≤ g := by
    have hm := Nat.mul_le_mul_right (g/(6*d)) (show 4≤6*d by omega)
    omega
  have hD : (2^(g/(6*d)))^4 ≤ 2^g := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2*(8*g) ≤ 2^(5*g) := by
    calc
      _ ≤ 16*2^g := by have := succ_le_two_pow g; omega
      _ = 2^(4+g) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^g*2^(5*g) := Nat.mul_le_mul hD h2
    _ = 2^(g+5*g) := by rw [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem chunk_count (g : Nat) (hg : 2≤g) : 16*g ≤ 48*(g/2) := by omega

-- Encode the complete test string mask in one 16g-bit word.
theorem mask_fits {D g} (S : Finset (Fin D)) (a : Str D g) :
    (forbiddenMask S a).toNat < 2^(16*g) := by
  rw [show 16*g=2*(8*g) by omega]
  exact (forbiddenMask S a).isLt

end LCRAdvice

namespace LCRAdvice
theorem charge_work (D : Nat) (badRows : Finset (Fin (D^4)))
    (hbad : badRows.card < D) (counts : Fin (D^4) → Nat)
    (hcount : ∀ i ∈ badRows, counts i ≤ D^4) :
    D * (∑ i ∈ badRows, counts i) ≤ D^6 := by
  have hsum : (∑ i ∈ badRows, counts i) ≤ badRows.card*D^4 := by
    calc
      _ ≤ ∑ _i ∈ badRows, D^4 := Finset.sum_le_sum hcount
      _ = _ := by simp
  calc
    _ ≤ D*(badRows.card*D^4) := Nat.mul_le_mul_left _ hsum
    _ ≤ D*(D*D^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hbad))
    _ = _ := by ring

end LCRAdvice

namespace LCRGreedy
open scoped BigOperators
def blockSize (D : Nat) := D^6
def cap (D : Nat) := 4*D^5
abbrev Side := Bool
abbrev Ends (E : Type) := Side → E → Nat
def block {E} (D : Nat) (pos : Ends E) (s : Side) (e : E) := pos s e / blockSize D
structure State (E : Type) (D : Nat) where
  done : Finset E
  color : E → Fin D
  rank : Side → E → Nat

variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}
def bucket (pos : Ends E) (st : State E D) (s : Side) (b : Nat) (c : Fin D) :=
  st.done.filter (fun e => block D pos s e=b ∧ st.color e=c)
def count (pos : Ends E) (st : State E D) (s : Side) (b : Nat) (c : Fin D) :=
  (bucket pos st s b c).card
def forbidden (pos : Ends E) (st : State E D) (s : Side) (b : Nat) : Finset (Fin D) :=
  Finset.univ.filter (fun c => cap D ≤ count pos st s b c)
def available (pos : Ends E) (st : State E D) (e : E) (c : Fin D) : Bool :=
  decide (∀ s, count pos st s (block D pos s e) c < cap D)
def residue {E} (D : Nat) (hd : 0<D) (pos : Ends E) (e : E) : Fin (D^4) :=
  ⟨(pos false e % D^2)*D^2 + pos true e % D^2, by
    have hp : 0<D^2 := pow_pos hd _
    have ha := Nat.mod_lt (pos false e) hp
    have hb := Nat.mod_lt (pos true e) hp
    have hc := Nat.mul_le_mul_right (D^2) (show pos false e % D^2+1≤D^2 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hc
    rw [show D^4=D^2*D^2 by ring]
    omega⟩

def maskedChoice (pos : Ends E) (st : State E D) (e : E) (str : List (Fin D)) :=
  match str.find? (available pos st e) with
  | some c => some c
  | none => (List.ofFn (fun c : Fin D => c)).find? (available pos st e)

def advance (pos : Ends E) (st : State E D) (e : E) (c : Fin D) : State E D :=
  ⟨insert e st.done,Function.update st.color e c,
    fun s => Function.update (st.rank s) e (count pos st s (block D pos s e) c)⟩
def initial (hd : 0<D) : State E D := ⟨∅,fun _ => ⟨0,hd⟩,fun _ _ => 0⟩
def tick (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D)) (st : State E D) (e : E) :
    State E D :=
  match maskedChoice pos st e (strings (residue D hd pos e)) with
  | some c => advance pos st e c
  | none => st

def Valid (pos : Ends E) (st : State E D) : Prop :=
  (∀ s b c, count pos st s b c ≤ cap D) ∧
  (∀ s e, e ∈ st.done → st.rank s e < count pos st s (block D pos s e) (st.color e)) ∧
  (∀ s e f, e ∈ st.done → f ∈ st.done → block D pos s e=block D pos s f →
    st.color e=st.color f → st.rank s e=st.rank s f → e=f)

theorem block_card_le (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (st : State E D) (s : Side) (b : Nat) :
    (st.done.filter (fun e => block D pos s e=b)).card ≤ blockSize D := by
  rw [← Finset.card_range (blockSize D)]
  apply Finset.card_le_card_of_injOn (fun e => pos s e % blockSize D)
  · intro e he
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by unfold blockSize; positivity))
  · intro e he f hf h
    apply hinj s
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    unfold block at he' hf'
    have h₁ := Nat.mod_add_div (pos s e) (blockSize D)
    have h₂ := Nat.mod_add_div (pos s f) (blockSize D)
    change pos s e % blockSize D = pos s f % blockSize D at h
    rw [he',h] at h₁
    rw [hf'] at h₂
    omega

theorem count_sum (pos : Ends E) (st : State E D) (s : Side) (b : Nat) :
    ∑ c : Fin D, count pos st s b c = (st.done.filter (fun e => block D pos s e=b)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=st.color) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
  congr 1
  funext c
  unfold count bucket
  rw [Finset.filter_filter]

theorem forbidden_bound (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (st : State E D) (s : Side) (b : Nat) :
    (forbidden pos st s b).card ≤ D/4 := by
  have h₁ : (forbidden pos st s b).card * cap D ≤
      ∑ c ∈ forbidden pos st s b, count pos st s b c := by
    calc
      _ = ∑ _c ∈ forbidden pos st s b, cap D := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
  have h₂ : ∑ c ∈ forbidden pos st s b, count pos st s b c ≤ ∑ c : Fin D, count pos st s b c :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h₃ := block_card_le hd pos hinj st s b
  rw [← count_sum] at h₃
  have h₄ := h₁.trans (h₂.trans h₃)
  unfold cap blockSize at h₄
  have hp : 0 < D^5 := pow_pos hd _
  have h₅ : (forbidden pos st s b).card * 4 ≤ D := by
    apply Nat.le_of_mul_le_mul_right (c:=D^5) ?_ hp
    calc
      _ = (forbidden pos st s b).card * (4*D^5) := by ring
      _ ≤ D^6 := h₄
      _ = D*D^5 := by ring
  omega

theorem available_exists (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (st : State E D) (e : E) : ∃ c, available pos st e c=true := by
  let U := forbidden pos st false (block D pos false e) ∪ forbidden pos st true (block D pos true e)
  have h₁ := forbidden_bound hd pos hinj st false (block D pos false e)
  have h₂ := forbidden_bound hd pos hinj st true (block D pos true e)
  have hb : U.card < D := by
    have h := Finset.card_union_le (s:=forbidden pos st false (block D pos false e))
      (t:=forbidden pos st true (block D pos true e))
    change U.card ≤ _ at h
    omega
  have hc : ∃ c : Fin D, c ∉ U := by
    by_contra! h
    have he : U=Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ,Fintype.card_fin] at hb
    omega
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,?_⟩
  simp [U,forbidden] at hc
  simp [available]
  exact hc

theorem choice_exists (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (st : State E D) (e : E) (str : List (Fin D)) :
    ∃ c, maskedChoice pos st e str=some c ∧ available pos st e c=true := by
  unfold maskedChoice
  split
  · rename_i c h
    exact ⟨c,rfl,List.find?_some h⟩
  · obtain ⟨c,hc⟩ := available_exists hd pos hinj st e
    have hm : c ∈ List.ofFn (fun c : Fin D => c) := by simp
    have hsome : ((List.ofFn (fun c : Fin D => c)).find? (available pos st e)).isSome :=
      List.find?_isSome.mpr ⟨c,hm,hc⟩
    cases h : (List.ofFn (fun c : Fin D => c)).find? (available pos st e) with
    | none => simp [h] at hsome
    | some j => exact ⟨j,rfl,List.find?_some h⟩

theorem count_advance (pos : Ends E) (st : State E D) (e : E) (c : Fin D)
    (he : e ∉ st.done) (s : Side) (b : Nat) (k : Fin D) :
    count pos (advance pos st e c) s b k =
      count pos st s b k + if block D pos s e=b ∧ c=k then 1 else 0 := by
  have hset : bucket pos (advance pos st e c) s b k =
      if block D pos s e=b ∧ c=k then insert e (bucket pos st s b k) else bucket pos st s b k := by
    ext f
    by_cases hf : f=e
    · subst f; unfold bucket advance; split <;> simp_all [Finset.mem_filter,Function.update_self]
    · unfold bucket advance; split <;> simp_all [Finset.mem_filter,Function.update_of_ne hf]
  have hne : e ∉ bucket pos st s b k := by simp [bucket,he]
  unfold count
  rw [hset]
  split <;> simp [hne]

theorem initial_valid (hd : 0<D) (pos : Ends E) : Valid pos (initial hd) := by
  refine ⟨?_,?_,?_⟩
  · intro s b c; unfold count bucket initial; rw [Finset.filter_empty,Finset.card_empty]; omega
  · intro s e he; exact False.elim (Finset.notMem_empty e he)
  · intro s e f he; exact False.elim (Finset.notMem_empty e he)

theorem advance_valid (pos : Ends E) (st : State E D) (e : E) (c : Fin D)
    (he : e ∉ st.done) (hv : Valid pos st) (hc : available pos st e c=true) :
    Valid pos (advance pos st e c) := by
  have hc' : ∀ s, count pos st s (block D pos s e) c < cap D := of_decide_eq_true hc
  rcases hv with ⟨hcap,hr,huniq⟩
  refine ⟨?_,?_,?_⟩
  · intro s b k
    rw [count_advance pos st e c he]
    split
    · rename_i h
      rw [← h.1,← h.2]
      have := hc' s
      omega
    · simp; exact hcap s b k
  · intro s f hf
    by_cases hfe : f=e
    · subst f
      simp only [advance,Function.update_self]
      change count pos st s (block D pos s e) c < count pos (advance pos st e c) s (block D pos s e) c
      rw [count_advance pos st e c he]
      simp
    · have hf' : f ∈ st.done := by simpa [advance,hfe] using hf
      simp only [advance,Function.update_of_ne hfe]
      -- expose updated count without unfolding its state
      change st.rank s f < count pos (advance pos st e c) s (block D pos s f) (st.color f)
      rw [count_advance pos st e c he]
      have := hr s f hf'
      omega
  · intro s f j hf hj hb hcol hrank
    by_cases hf' : f=e
    · subst f
      by_cases hj' : j=e
      · exact hj'.symm
      · have hjd : j ∈ st.done := by simpa [advance,hj'] using hj
        simp [advance,Function.update_of_ne hj',hj'] at hcol hrank
        have hh := hr s j hjd
        rw [← hb,← hcol] at hh
        omega
    · by_cases hj' : j=e
      · subst j
        have hfd : f ∈ st.done := by simpa [advance,hf'] using hf
        simp [advance,Function.update_of_ne hf',hf'] at hcol hrank
        have hh := hr s f hfd
        rw [hb,hcol] at hh
        omega
      · have hfd : f ∈ st.done := by simpa [advance,hf'] using hf
        have hjd : j ∈ st.done := by simpa [advance,hj'] using hj
        simp [advance,Function.update_of_ne hf',Function.update_of_ne hj'] at hcol hrank
        exact huniq s f j hfd hjd hb hcol hrank
end LCRGreedy
namespace LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}
def run (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) := l.foldl (tick hd pos strings) st

theorem tick_spec (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (st : State E D) (e : E)
    (hv : Valid pos st) (he : e ∉ st.done) :
    (tick hd pos strings st e).done=insert e st.done ∧ Valid pos (tick hd pos strings st e) ∧
      (∀ s b, forbidden pos st s b ⊆ forbidden pos (tick hd pos strings st e) s b) := by
  obtain ⟨c,hc,hav⟩ := choice_exists hd pos hinj st e (strings (residue D hd pos e))
  unfold tick
  rw [hc]
  refine ⟨rfl,advance_valid pos st e c he hv hav,?_⟩
  intro s b k hk
  simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
  rw [count_advance pos st e c he]
  omega

theorem run_spec (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (st : State E D) (l : List E)
    (hv : Valid pos st) (hn : l.Nodup) (hh : ∀ e ∈ l, e ∉ st.done) :
    (run hd pos strings st l).done=st.done ∪ l.toFinset ∧
      Valid pos (run hd pos strings st l) ∧
      ∀ s b, forbidden pos st s b ⊆ forbidden pos (run hd pos strings st l) s b := by
  induction l generalizing st with
  | nil => simp [run,hv]
  | cons e l ih =>
    have hs := tick_spec hd pos hinj strings st e hv (hh e (by simp))
    have ht := ih (tick hd pos strings st e) hs.2.1 (List.nodup_cons.mp hn).2
      (fun f hf => by
        rw [hs.1]
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun hh' => (List.nodup_cons.mp hn).1 (hh' ▸ hf),hh f (by simp [hf])⟩)
    change (run hd pos strings (tick hd pos strings st e) l).done = _ ∧ _ ∧ _
    refine ⟨?_,ht.2.1,fun s b => (hs.2.2 s b).trans (ht.2.2 s b)⟩
    rw [ht.1,hs.1,List.toFinset_cons]
    ext x; simp

def bad {D : Nat} (F : Finset (Fin D)) (str : List (Fin D)) : Prop :=
  str.length ≤ 2*(str.filter (fun c => c ∈ F)).length
instance (F : Finset (Fin D)) (str : List (Fin D)) : Decidable (bad F str) := inferInstanceAs (Decidable (_ ≤ _))
def GoodStrings (D : Nat) (strings : Fin (D^4) → List (Fin D)) : Prop :=
  ∀ F : Finset (Fin D), F.card ≤ D/4 →
    (Finset.univ.filter (fun u => bad F (strings u))).card < D

theorem filter_cover {D : Nat} (F G : Finset (Fin D)) (l : List (Fin D))
    (h : ∀ c ∈ l, c ∈ F ∨ c ∈ G) :
    l.length ≤ (l.filter (fun c => c ∈ F)).length+(l.filter (fun c => c ∈ G)).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hi := ih (fun j hj => h j (by simp [hj]))
    have hc := h c (by simp)
    by_cases hF : c∈F <;> by_cases hG : c∈G <;> simp_all <;> omega

theorem fallback_bad (pos : Ends E) (st : State E D) (e : E) (str : List (Fin D))
    (hf : str.find? (available pos st e)=none) :
    bad (forbidden pos st false (block D pos false e)) str ∨
      bad (forbidden pos st true (block D pos true e)) str := by
  have h : ∀ c ∈ str, c ∈ forbidden pos st false (block D pos false e) ∨
      c ∈ forbidden pos st true (block D pos true e) := by
    intro c hc
    have hno := List.find?_eq_none.mp hf c hc
    simp [available] at hno
    simp [forbidden]
    omega
  have hl := filter_cover _ _ str h
  unfold bad
  omega

theorem bad_mono {D : Nat} {F G : Finset (Fin D)} (h : F⊆G) (l : List (Fin D))
    (hb : bad F l) : bad G l := by
  have hh : (l.filter (fun c => c ∈ F)).length ≤ (l.filter (fun c => c ∈ G)).length := by
    clear hb
    induction l with
    | nil => simp
    | cons c l ih =>
      by_cases hc : c∈F
      · have hg := h hc
        simp [hc,hg,ih]
      · by_cases hg : c∈G <;> simp_all <;> omega
  unfold bad at *
  omega

theorem residue_eq {E} (D : Nat) (hd : 0<D) (pos : Ends E) (e f : E)
    (hr : residue D hd pos e=residue D hd pos f) (s : Side) :
    pos s e % D^2 = pos s f % D^2 := by
  have h := congrArg Fin.val hr
  change (pos false e % D^2)*D^2+pos true e%D^2 =
    (pos false f % D^2)*D^2+pos true f%D^2 at h
  have hp : 0<D^2 := pow_pos hd _
  have h1 := Nat.mod_lt (pos true e) hp
  have h2 := Nat.mod_lt (pos true f) hp
  cases s
  · have hh := congrArg (fun k => k / D^2) h
    change ((pos false e % D^2)*D^2+pos true e%D^2)/D^2 = ((pos false f % D^2)*D^2+pos true f%D^2)/D^2 at hh
    rw [Nat.mul_comm (pos false e % D^2),Nat.mul_comm (pos false f % D^2),Nat.mul_add_div hp,Nat.mul_add_div hp] at hh
    rw [Nat.div_eq_of_lt h1,Nat.div_eq_of_lt h2] at hh
    simpa using hh
  · have hh := congrArg (fun k => k % D^2) h
    simpa [Nat.mod_mod] using hh

theorem same_block_residue_card (hd : 0<D) (pos : Ends E)
    (hinj : ∀ s, Function.Injective (pos s)) (s : Side) (b : Nat) (u : Fin (D^4))
    (S : Finset E) (hS : ∀ e ∈ S, block D pos s e=b ∧ residue D hd pos e=u) :
    S.card ≤ D^4 := by
  rw [← Finset.card_range (D^4)]
  have hp : 0<D^2 := pow_pos hd _
  have hp' : 0<blockSize D := by unfold blockSize; positivity
  have heq : blockSize D=D^4*D^2 := by unfold blockSize; ring
  apply Finset.card_le_card_of_injOn (fun e => (pos s e % blockSize D)/D^2)
  · intro e he
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [← heq]
    exact Nat.mod_lt _ hp'
  · intro e he f hf h
    change (pos s e % blockSize D)/D^2=(pos s f % blockSize D)/D^2 at h
    apply hinj s
    have he' := hS e he
    have hf' := hS f hf
    have hr := residue_eq D hd pos e f (he'.2.trans hf'.2.symm) s
    have hmod : D^2 ∣ blockSize D := ⟨D^4,by rw [heq]; ring⟩
    have hrem : (pos s e % blockSize D) % D^2 = (pos s f % blockSize D) % D^2 := by
      rw [Nat.mod_mod_of_dvd _ hmod,Nat.mod_mod_of_dvd _ hmod,hr]
    have ha := Nat.mod_add_div (pos s e % blockSize D) (D^2)
    have hb := Nat.mod_add_div (pos s f % blockSize D) (D^2)
    rw [hrem,h] at ha
    have hc := Nat.mod_add_div (pos s e) (blockSize D)
    have hd' := Nat.mod_add_div (pos s f) (blockSize D)
    have hbe := he'.1
    have hbf := hf'.1
    unfold block at hbe hbf
    have heq' : pos s e % blockSize D = pos s f % blockSize D := ha.symm.trans hb
    rw [hbe,heq'] at hc
    rw [hbf] at hd'
    exact hc.symm.trans hd'

theorem charged_bound (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (good : GoodStrings D strings)
    (final : State E D) (s : Side) (b : Nat) (charged : Finset E)
    (h : ∀ e ∈ charged, block D pos s e=b ∧ bad (forbidden pos final s b) (strings (residue D hd pos e))) :
    D*charged.card ≤ D^6 := by
  let B := Finset.univ.filter (fun u => bad (forbidden pos final s b) (strings u))
  have hB : B.card < D := good _ (forbidden_bound hd pos hinj final s b)
  have hsub : ∀ e ∈ charged, residue D hd pos e ∈ B := by
    intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h e he).2⟩
  have hsum : charged.card=∑ u ∈ B, (charged.filter (fun e => residue D hd pos e=u)).card :=
    Finset.card_eq_sum_card_fiberwise hsub
  have hc : charged.card ≤ B.card * D^4 := by
    rw [hsum,← Nat.nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun u hu => same_block_residue_card hd pos hinj s b u _
      (fun e he => ⟨(h e (Finset.mem_filter.mp he).1).1,(Finset.mem_filter.mp he).2⟩))
  have hc' : charged.card≤D*D^4 := hc.trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ D*(D*D^4) := Nat.mul_le_mul_left _ hc'
    _ = D^6 := by ring

end LCRGreedy
namespace LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}

def mask (F : Finset (Fin D)) (str : List (Fin D)) : Fin str.length → Bool :=
  fun i => decide (str[i] ∈ F)

theorem free_test (pos : Ends E) (st : State E D) (e : E) (str : List (Fin D))
    (i : Fin str.length) :
    !(mask (forbidden pos st false (block D pos false e)) str i ||
      mask (forbidden pos st true (block D pos true e)) str i) =
      available pos st e str[i] := by
  by_cases h₁ : cap D ≤ count pos st false (block D pos false e) str[i] <;>
    by_cases h₂ : cap D ≤ count pos st true (block D pos true e) str[i] <;> simp_all [mask,forbidden,available,not_le] <;> omega

theorem mask_insert (F : Finset (Fin D)) (str : List (Fin D)) (c : Fin D) (i : Fin str.length) :
    mask (insert c F) str i = (mask F str i || decide (str[i]=c)) := by
  simp [mask,Finset.mem_insert,Bool.or_comm]

-- Each occurrence is a string index together with an actual entry position.
def Occ (strings : Fin (D^4) → List (Fin D)) := Σ u, Fin (strings u).length
instance (strings : Fin (D^4) → List (Fin D)) : Fintype (Occ strings) :=
  inferInstanceAs (Fintype (Σ u : Fin (D^4), Fin (strings u).length))
instance (strings : Fin (D^4) → List (Fin D)) : DecidableEq (Occ strings) :=
  inferInstanceAs (DecidableEq (Σ u : Fin (D^4), Fin (strings u).length))
def occColor (strings : Fin (D^4) → List (Fin D)) (o : Occ strings) : Fin D :=
    (strings o.1)[o.2]
def occurrences (strings : Fin (D^4) → List (Fin D)) (c : Fin D) : Finset (Occ strings) :=
  Finset.univ.filter (fun o => occColor strings o=c)
def occurrenceCost (strings : Fin (D^4) → List (Fin D)) (F : Finset (Fin D)) :=
  ∑ c ∈ F, (occurrences strings c).card
theorem occ_total (strings : Fin (D^4) → List (Fin D)) (L : Nat)
    (hl : ∀ u, (strings u).length=L) :
    occurrenceCost strings Finset.univ=D^4*L := by
  unfold occurrenceCost occurrences
  rw [← Finset.card_eq_sum_card_fiberwise (f:=occColor strings) (s:=Finset.univ) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ]
  change Fintype.card (Σ u : Fin (D^4), Fin (strings u).length)=_
  simp [Fintype.card_sigma,hl]

theorem occurrence_le (strings : Fin (D^4) → List (Fin D)) (L : Nat)
    (hl : ∀ u, (strings u).length=L) (F : Finset (Fin D)) :
    occurrenceCost strings F ≤ D^4*L := by
  rw [← occ_total strings L hl]
  unfold occurrenceCost
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem occurrence_delta (strings : Fin (D^4) → List (Fin D)) {F G : Finset (Fin D)} (h : F⊆G) :
    occurrenceCost strings (G \ F)+occurrenceCost strings F=occurrenceCost strings G := by
  unfold occurrenceCost
  exact Finset.sum_sdiff h

def trace (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) : List E → List (State E D × E)
  | [] => []
  | e::l => (st,e)::trace hd pos strings (tick hd pos strings st e) l
def isFallback (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D)) (st : State E D) (e : E) : Bool :=
  ((strings (residue D hd pos e)).find? (available pos st e)).isNone
def chargeSide (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D)) (st : State E D) (e : E) : Side :=
  if bad (forbidden pos st false (block D pos false e)) (strings (residue D hd pos e)) then false else true

theorem trace_mono (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (st pre : State E D) (l : List E) (e : E)
    (hv : Valid pos st) (hn : l.Nodup) (hh : ∀ f ∈ l, f ∉ st.done)
    (hm : (pre,e) ∈ trace hd pos strings st l) :
    e ∈ l ∧ ∀ s b, forbidden pos pre s b ⊆ forbidden pos (run hd pos strings st l) s b := by
  induction l generalizing st with
  | nil => simp [trace] at hm
  | cons f l ih =>
    have hs := tick_spec hd pos hinj strings st f hv (hh f (by simp))
    simp only [trace,List.mem_cons,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|hm
    · exact ⟨by simp,(run_spec hd pos hinj strings pre (e::l) hv hn hh).2.2⟩
    · have hrest : ∀ j ∈ l, j ∉ (tick hd pos strings st f).done := by
        intro j hj
        rw [hs.1]
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun he => (List.nodup_cons.mp hn).1 (he ▸ hj),hh j (by simp [hj])⟩
      obtain ⟨he,hmono⟩ := ih (tick hd pos strings st f) hs.2.1 (List.nodup_cons.mp hn).2 hrest hm
      exact ⟨by simp [he],hmono⟩

theorem charge_valid (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (e : E) (h : isFallback hd pos strings st e=true) :
    bad (forbidden pos st (chargeSide hd pos strings st e)
      (block D pos (chargeSide hd pos strings st e) e)) (strings (residue D hd pos e)) := by
  have hf : (strings (residue D hd pos e)).find? (available pos st e)=none := by
    simpa [isFallback] using h
  have hb := fallback_bad pos st e _ hf
  unfold chargeSide
  split <;> tauto

theorem actual_charge_bound (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (good : GoodStrings D strings)
    (st : State E D) (l : List E) (hv : Valid pos st) (hn : l.Nodup)
    (hh : ∀ f ∈ l, f ∉ st.done) (s : Side) (b : Nat)
    (charged : Finset E)
    (hcharged : ∀ e ∈ charged, ∃ pre, (pre,e) ∈ trace hd pos strings st l ∧
      isFallback hd pos strings pre e=true ∧ chargeSide hd pos strings pre e=s ∧ block D pos s e=b) :
    D*charged.card≤D^6 := by
  apply charged_bound hd pos hinj strings good (run hd pos strings st l) s b charged
  intro e he
  obtain ⟨pre,hpre,hfallback,hside,hblock⟩ := hcharged e he
  have hm := (trace_mono hd pos hinj strings st pre l e hv hn hh hpre).2 s b
  have hb := charge_valid hd pos strings pre e hfallback
  rw [hside,hblock] at hb
  exact ⟨hblock,bad_mono hm _ hb⟩

def updateCost (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (s : Side) (b : Nat) (st : State E D) : List E → Nat
    | [] => 0
    | e::l =>
      let next := tick hd pos strings st e
      occurrenceCost strings (forbidden pos next s b \ forbidden pos st s b) +
        updateCost hd pos strings s b next l

theorem update_cost_telescopes (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (s : Side) (b : Nat)
    (st : State E D) (l : List E) (hv : Valid pos st) (hn : l.Nodup)
    (hh : ∀ f ∈ l, f ∉ st.done) :
    updateCost hd pos strings s b st l+occurrenceCost strings (forbidden pos st s b) =
      occurrenceCost strings (forbidden pos (run hd pos strings st l) s b) := by
  induction l generalizing st with
  | nil => simp [updateCost,run]
  | cons f l ih =>
    have hs := tick_spec hd pos hinj strings st f hv (hh f (by simp))
    have hrest : ∀ j ∈ l, j ∉ (tick hd pos strings st f).done := by
      intro j hj
      rw [hs.1]
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun he => (List.nodup_cons.mp hn).1 (he ▸ hj),hh j (by simp [hj])⟩
    have h₁ := ih (tick hd pos strings st f) hs.2.1 (List.nodup_cons.mp hn).2 hrest
    have h₂ := occurrence_delta strings (hs.2.2 s b)
    change occurrenceCost strings (forbidden pos (tick hd pos strings st f) s b \ forbidden pos st s b) +
      updateCost hd pos strings s b (tick hd pos strings st f) l + occurrenceCost strings (forbidden pos st s b) =
      occurrenceCost strings (forbidden pos (run hd pos strings (tick hd pos strings st f) l) s b)
    omega

theorem update_cost_bound (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (L : Nat) (hl : ∀ u, (strings u).length=L)
    (s : Side) (b : Nat) (st : State E D) (l : List E)
    (hv : Valid pos st) (hn : l.Nodup) (hh : ∀ f ∈ l, f ∉ st.done) :
    updateCost hd pos strings s b st l≤D^4*L := by
  have h := update_cost_telescopes hd pos hinj strings s b st l hv hn hh
  have h₂ := occurrence_le strings L hl (forbidden pos (run hd pos strings st l) s b)
  omega
end LCRGreedy
namespace LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}
def paddedIndex (st : State E D) (s : Side) (e : E) : Nat :=
  (st.color e).val * cap D + st.rank s e

theorem padded_lt (pos : Ends E) (st : State E D) (hv : Valid pos st)
    (s : Side) (e : E) (he : e∈st.done) : paddedIndex st s e < 4*D^6 := by
  have hr := hv.2.1 s e he
  have hc := hv.1 s (block D pos s e) (st.color e)
  have hh := Nat.mul_le_mul_right (cap D) (Nat.succ_le_of_lt (st.color e).isLt)
  rw [Nat.succ_mul] at hh
  have h₁ : paddedIndex st s e < D*cap D := by unfold paddedIndex; omega
  simpa [cap,show D*(4*D^5)=4*D^6 by ring] using h₁

theorem padded_injective (hd : 0<D) (pos : Ends E) (st : State E D) (hv : Valid pos st)
    (s : Side) (e f : E) (he : e∈st.done) (hf : f∈st.done)
    (hb : block D pos s e=block D pos s f) (hi : paddedIndex st s e=paddedIndex st s f) : e=f := by
  have he' : st.rank s e < cap D := lt_of_lt_of_le (hv.2.1 s e he) (hv.1 ..)
  have hf' : st.rank s f < cap D := lt_of_lt_of_le (hv.2.1 s f hf) (hv.1 ..)
  have hp : 0<cap D := by unfold cap; positivity
  have hcol : st.color e=st.color f := by
    apply Fin.ext
    have h := congrArg (fun k => k / cap D) hi
    change ((st.color e).val*cap D+st.rank s e)/cap D =
      ((st.color f).val*cap D+st.rank s f)/cap D at h
    rw [Nat.mul_comm (st.color e).val,Nat.mul_comm (st.color f).val,
      Nat.mul_add_div hp,Nat.mul_add_div hp,Nat.div_eq_of_lt he',Nat.div_eq_of_lt hf'] at h
    simpa using h
  apply hv.2.2 s e f he hf hb hcol
  unfold paddedIndex at hi
  rw [hcol] at hi
  omega
end LCRGreedy
namespace LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}
theorem trace_edges (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) :
    (trace hd pos strings st l).map Prod.snd=l := by
  induction l generalizing st with
  | nil => rfl
  | cons e l ih => simp [trace,ih]

def chargedEvents (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) (s : Side) (b : Nat) :=
  ((trace hd pos strings st l).filter (fun ev =>
     isFallback hd pos strings ev.1 ev.2 &&
     decide (chargeSide hd pos strings ev.1 ev.2=s ∧ block D pos s ev.2=b))).map Prod.snd

theorem chargedEvents_bound (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (good : GoodStrings D strings)
    (st : State E D) (l : List E) (hv : Valid pos st) (hn : l.Nodup)
    (hh : ∀ f ∈ l, f ∉ st.done) (s : Side) (b : Nat) :
    D*(chargedEvents hd pos strings st l s b).length≤D^6 := by
  let ce := chargedEvents hd pos strings st l s b
  have hnodup : ce.Nodup := by
    apply List.Sublist.nodup _ hn
    rw [← trace_edges hd pos strings st l]
    exact List.filter_sublist.map _
  rw [← List.toFinset_card_of_nodup hnodup]
  apply actual_charge_bound hd pos hinj strings good st l hv hn hh s b ce.toFinset
  intro e he
  have he' := List.mem_toFinset.mp he
  obtain ⟨⟨pre,f⟩,hm,hf⟩ := List.mem_map.mp he'
  simp only [Prod.snd] at hf
  subst f
  obtain ⟨hpre,hc⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨pre,hpre,hc.1,hc.2.1,hc.2.2⟩

theorem run_initial_all (hd : 0<D) (pos : Ends E) (hinj : ∀ s, Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (l : List E) (hn : l.Nodup) :
    let out := run hd pos strings (initial hd) l
    out.done=l.toFinset ∧ Valid pos out :=
  by
    have h := run_spec hd pos hinj strings (initial hd) l (initial_valid hd pos) hn
      (fun e _ => Finset.notMem_empty e)
    exact ⟨by simpa [initial] using h.1,h.2.1⟩
end LCRGreedy
namespace LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}
theorem forbidden_advance (pos : Ends E) (st : State E D) (e : E) (c : Fin D)
    (he : e∉st.done) (s : Side) (b : Nat) :
    forbidden pos (advance pos st e c) s b =
      if block D pos s e=b ∧ count pos st s b c+1=cap D then
        insert c (forbidden pos st s b) else forbidden pos st s b := by
  ext k
  simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and,count_advance pos st e c he]
  by_cases hk : c=k
  · subst k
    by_cases hb : block D pos s e=b <;>
      by_cases hc : count pos st s b c+1=cap D <;>
      simp [hb,hc] <;> omega
  · by_cases hb : block D pos s e=b ∧ count pos st s b c+1=cap D <;>
      simp [hb,hk,Ne.symm hk]

theorem update_mask_at_threshold (pos : Ends E) (st : State E D) (e : E) (c : Fin D)
    (he : e∉st.done) (s : Side) (b : Nat) (str : List (Fin D)) (i : Fin str.length) :
    mask (forbidden pos (advance pos st e c) s b) str i =
      if block D pos s e=b ∧ count pos st s b c+1=cap D then
        mask (forbidden pos st s b) str i || decide (str[i]=c)
      else mask (forbidden pos st s b) str i := by
  rw [forbidden_advance pos st e c he]
  split <;> simp [mask_insert]
end LCRGreedy


/- Source §A.7 p.105, paper.tex 7973–8022. OpenAI/math pinned 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0, LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64), GridWiringNetwork.lean blob c67720db8961fde7986b245c540224f329bb5cbe railPin/source_read/network_eval and RAMTranscript.lean blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e localRecords/Validator/validators_iff. Actual sources were fetched and Git blobs independently verified in preceding native helper jobs. Inspiration: explicit typed local semantics, local-to-global correspondence. No OpenAI imported or assumed theorems or copied code. Verified local Proofs.SparseCompaction supplies exactly the same 15-op word semantics; this project-local reuse is independent of its graph compaction theorem. -/
namespace LCRRam
abbrev Instr := LCRNative.Instr
abbrev State := LCRNative.WordState
abbrev step := @LCRNative.wordStep
abbrev run := @LCRNative.wordRun

theorem run_add {R w} (code : Array (Instr R)) (s : State R w) (a b : Nat) :
    run code s (a+b) = run code (run code s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step code (run code s (a+b)) = step code (run code (run code s a) b)
    rw [ih]

def initMem {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w)) :
    BitVec w → BitVec w := fun address =>
  match address.toNat with
  | 0 => BitVec.ofNat w g
  | 1 => BitVec.ofNat w n
  | 2 => BitVec.ofNat w advice.size
  | a+3 =>
      if ha : a<n then BitVec.ofNat w (π ⟨a,ha⟩).val
      else (advice[a-n]?).getD 0

theorem init_header {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w))
    (h : 2 < 2^w) :
    initMem g π advice (BitVec.ofNat w 0) = BitVec.ofNat w g ∧
    initMem g π advice (BitVec.ofNat w 1) = BitVec.ofNat w n ∧
    initMem g π advice (BitVec.ofNat w 2) = BitVec.ofNat w advice.size := by
  simp [initMem,LCRNative.ofNat_toNat_lt (show 0<2^w by omega),
    LCRNative.ofNat_toNat_lt (show 1<2^w by omega),LCRNative.ofNat_toNat_lt h]

theorem init_perm {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w))
    (i : Fin n) (h : 3+i.val < 2^w) :
    initMem g π advice (BitVec.ofNat w (3+i.val)) = BitVec.ofNat w (π i).val := by
  rw [show 3+i.val=i.val+3 by omega]
  simp [initMem,LCRNative.ofNat_toNat_lt (show i.val+3<2^w by omega),i.isLt]

theorem init_advice {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w))
    (i : Fin advice.size) (h : 3+n+i.val < 2^w) :
    initMem g π advice (BitVec.ofNat w (3+n+i.val)) = advice[i] := by
  rw [show 3+n+i.val=(n+i.val)+3 by omega]
  simp [initMem,LCRNative.ofNat_toNat_lt (show n+i.val+3<2^w by omega),show ¬n+i.val<n by omega]

theorem init_unwritten {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w))
    (a : Nat) (hlo : 3+n+advice.size ≤ a) (hhi : a < 2^w) :
    initMem g π advice (BitVec.ofNat w a) = 0 := by
  have ha : a = (a-3)+3 := by omega
  rw [initMem,LCRNative.ofNat_toNat_lt hhi,ha]
  simp [show ¬a-3<n by omega,Array.getElem?_eq_none (by omega : advice.size ≤ a-3-n)]

def ins (op : Fin 15) (dst x y : Fin 5) (imm : Nat := 0) : Instr 5 :=
  (op,dst,x,y,imm)

/-- Compare source address with exclusive limit; copy to destination and increment
both addresses. Registers: [source,destination,limit,one,scratch]. -/
def copyLoop (base exit : Nat) : List (Instr 5) :=
  [ins 13 0 0 2 (base+2), ins 14 0 0 0 exit,
    ins 2 4 0 0, ins 3 0 1 4, ins 4 0 0 3, ins 4 1 1 3,
    ins 14 0 0 0 base]

def copyAt (code : Array (Instr 5)) (base exit : Nat) : Prop :=
  ∀ i : Fin 7, code[base+i.val]? = (copyLoop base exit)[i.val]?

def copyRegs {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w) :=
  Function.update (Function.update (Function.update r 4 (m (r 0))) 0 (r 0+r 3)) 1 (r 1+r 3)

theorem copy_tick {w} (code : Array (Instr 5)) (base exit : Nat)
    (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (hcode : copyAt code base exit) (h : (r 0).toNat < (r 2).toNat) :
    run code (base,r,m) 6 = (base,copyRegs r m,Function.update m (r 1) (m (r 0))) := by
  have h0 := hcode 0; have h2 := hcode 2; have h3 := hcode 3
  have h4 := hcode 4; have h5 := hcode 5; have h6 := hcode 6
  simp [copyLoop,ins] at h0 h2 h3 h4 h5 h6
  change step code (step code (step code (step code (step code (step code (base,r,m)))))) = _
  simp [LCRNative.wordStep,h0,h2,h3,h4,h5,h6,h,copyRegs,Function.update_apply, Nat.add_assoc]

theorem copy_done {w} (code : Array (Instr 5)) (base exit : Nat)
    (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (hcode : copyAt code base exit) (h : ¬ (r 0).toNat < (r 2).toNat) :
    run code (base,r,m) 2 = (exit,r,m) := by
  have h0 := hcode 0; have h1 := hcode 1
  simp [copyLoop,ins] at h0 h1
  change step code (step code (base,r,m)) = _
  simp [LCRNative.wordStep,h0,h1,h]


def copied {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w) :
    Nat → (Fin 5 → BitVec w) × (BitVec w → BitVec w)
  | 0 => (r,m)
  | k+1 =>
    let s := copied r m k
    (copyRegs s.1 s.2,Function.update s.2 (s.1 1) (s.2 (s.1 0)))

theorem copyRegs_read {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w) :
    copyRegs r m 0 = r 0+r 3 ∧ copyRegs r m 1 = r 1+r 3 ∧
    copyRegs r m 2 = r 2 ∧ copyRegs r m 3 = r 3 := by
  simp [copyRegs]

theorem copied_regs {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (h : r 3 = 1) (k : Nat) :
    (copied r m k).1 0 = r 0+BitVec.ofNat w k ∧
    (copied r m k).1 1 = r 1+BitVec.ofNat w k ∧
    (copied r m k).1 2 = r 2 ∧ (copied r m k).1 3 = 1 := by
  induction k with
  | zero => simp [copied,h]
  | succ k ih =>
    simp only [copied,copyRegs_read,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    have ee : BitVec.ofNat w (k+1)=BitVec.ofNat w k+1 := by rw [BitVec.ofNat_add]; rfl
    simp [ee,add_assoc]

theorem copied_regsNat {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (h : r 3=1) (k : Nat) (h0 : (r 0).toNat+k<2^w) (h1 : (r 1).toNat+k<2^w) :
    ((copied r m k).1 0).toNat = (r 0).toNat+k ∧
    ((copied r m k).1 1).toNat = (r 1).toNat+k := by
  obtain ⟨e0,e1,_,_⟩ := copied_regs r m h k
  rw [e0,e1]
  constructor <;> simp [BitVec.toNat_add,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k<2^w by omega),Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1]

theorem copied_run {w} (code : Array (Instr 5)) (base exit : Nat)
    (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (hcode : copyAt code base exit) (h : r 3=1) (k : Nat)
    (h0 : (r 0).toNat+k ≤ (r 2).toNat) (h1 : (r 1).toNat+k<2^w) :
    run code (base,r,m) (6*k) = (base,(copied r m k).1,(copied r m k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0' := (r 2).isLt
    have e := copied_regsNat r m h k (by omega) (by omega)
    have e2 := (copied_regs r m h k).2.2.1
    have hcmp : ((copied r m k).1 0).toNat < ((copied r m k).1 2).toNat := by rw [e.1,e2]; omega
    rw [Nat.mul_succ,run_add,ih (by omega) (by omega),copy_tick code base exit _ _ hcode hcmp]
    rfl

theorem copy_run_to_exit {w} (code : Array (Instr 5)) (base exit : Nat)
    (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (hcode : copyAt code base exit) (h : r 3=1) (k : Nat)
    (h0 : (r 0).toNat+k = (r 2).toNat) (h1 : (r 1).toNat+k<2^w) :
    run code (base,r,m) (6*k+2) = (exit,(copied r m k).1,(copied r m k).2) := by
  rw [run_add,copied_run code base exit r m hcode h k (by omega) h1,copy_done code base exit _ _ hcode]
  have e := copied_regsNat r m h k (by rw [h0]; exact (r 2).isLt) h1
  rw [e.1,(copied_regs r m h k).2.2.1,h0]
  exact Nat.lt_irrefl _


theorem copied_preserve {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (h : r 3=1) (k : Nat) (hs : (r 0).toNat+k<2^w) (hd : (r 1).toNat+k<2^w)
    (addr : BitVec w) (ha : addr.toNat < (r 1).toNat ∨ (r 1).toNat+k≤addr.toNat) :
    (copied r m k).2 addr = m addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Function.update (copied r m k).2 ((copied r m k).1 1)
      ((copied r m k).2 ((copied r m k).1 0))) addr = _
    have ee := (copied_regsNat r m h k (by omega) (by omega)).2
    have hn : addr ≠ (copied r m k).1 1 := by
      intro e
      have e' := congrArg BitVec.toNat e
      rw [ee] at e'
      omega
    rw [Function.update_of_ne hn]
    exact ih (by omega) (by omega) (by omega)

theorem copied_read {w} (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (h : r 3=1) (k : Nat) (hs : (r 0).toNat+k<2^w) (hd : (r 1).toNat+k<2^w)
    (disjoint : (r 0).toNat+k≤(r 1).toNat ∨ (r 1).toNat+k≤(r 0).toNat)
    (i : Nat) (hi : i<k) :
    (copied r m k).2 (BitVec.ofNat w ((r 1).toNat+i)) =
      m (BitVec.ofNat w ((r 0).toNat+i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have er := copied_regsNat r m h k (by omega) (by omega)
    change (Function.update (copied r m k).2 ((copied r m k).1 1)
      ((copied r m k).2 ((copied r m k).1 0))) _ = _
    by_cases ei : i=k
    · subst i
      have ed : BitVec.ofNat w ((r 1).toNat+k) = (copied r m k).1 1 := by
        apply BitVec.eq_of_toNat_eq
        rw [LCRNative.ofNat_toNat_lt (by omega),er.2]
      have es : BitVec.ofNat w ((r 0).toNat+k) = (copied r m k).1 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [LCRNative.ofNat_toNat_lt (by omega),er.1]
      rw [ed,Function.update_self,es]
      exact copied_preserve r m h k (by omega) (by omega) _ (by rw [er.1]; omega)
    · have en : BitVec.ofNat w ((r 1).toNat+i) ≠ (copied r m k).1 1 := by
        intro hh
        have hh' := congrArg BitVec.toNat hh
        rw [LCRNative.ofNat_toNat_lt (by omega),er.2] at hh'
        omega
      rw [Function.update_of_ne en]
      exact ih (by omega) (by omega) (by omega) (by omega)

theorem copy_exit_read {w} (code : Array (Instr 5)) (base exit : Nat)
    (r : Fin 5 → BitVec w) (m : BitVec w → BitVec w)
    (hcode : copyAt code base exit) (h : r 3=1) (k : Nat)
    (h0 : (r 0).toNat+k = (r 2).toNat) (h1 : (r 1).toNat+k<2^w)
    (disjoint : (r 0).toNat+k≤(r 1).toNat ∨ (r 1).toNat+k≤(r 0).toNat)
    (i : Nat) (hi : i<k) :
    (run code (base,r,m) (6*k+2)).2.2 (BitVec.ofNat w ((r 1).toNat+i)) =
      m (BitVec.ofNat w ((r 0).toNat+i)) := by
  rw [copy_run_to_exit code base exit r m hcode h k h0 h1]
  exact copied_read r m h k (by rw [h0]; exact (r 2).isLt) h1 disjoint i hi


theorem g_le_pow (g : Nat) : g ≤ 2^g := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [pow_succ]
    have h : 0<(2:Nat)^g := by positivity
    omega

theorem width_uniform (g K : Nat) (hK : K≤g) (hg : 0<g) :
    K*2^g < 2^(3*g) ∧ 0<3*g ∧ g<2^(3*g) := by
  have hp : 1<(2:Nat)^g := by
    have hh := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤g by omega)
    change 2≤2^g at hh
    omega
  have hk : K≤2^g := hK.trans (g_le_pow g)
  have hh : 2^(3*g) = (2^g)^3 := by rw [Nat.mul_comm, pow_mul]
  rw [hh]
  constructor
  · calc
      _ ≤ (2^g)*(2^g) := Nat.mul_le_mul_right _ hk
      _ < (2^g)^3 := by nlinarith
  · constructor
    · omega
    · calc
        _ ≤ 2^g := g_le_pow g
        _ ≤ (2^g)^2 := by nlinarith
        _ < (2^g)^3 := by nlinarith

theorem address_budget (g N A codeLength maxImmediate adviceSize : Nat)
    (hg : 0<g) (hA : adviceSize≤A*2^g)
    (hG : 4+A+4*N+codeLength+maxImmediate≤g) :
    let w := 3*g
    0<w ∧ w≤3*g ∧ 3+2^g+adviceSize+4*N*2^g≤2^w ∧
    g<2^w ∧ codeLength<2^w ∧ maxImmediate<2^w := by
  let K := 4+A+4*N+codeLength+maxImmediate
  obtain ⟨hk,hpos,hgcap⟩ := width_uniform g K hG hg
  have hn : 1≤(2:Nat)^g := Nat.one_le_pow _ _ (by decide)
  have h1 : 3+2^g+adviceSize+4*N*2^g≤K*2^g := by
    dsimp [K]
    rw [show (4+A+4*N+codeLength+maxImmediate)*2^g =
       4*2^g+A*2^g+4*N*2^g+codeLength*2^g+maxImmediate*2^g by ring]
    omega
  have hc : codeLength≤K*2^g := by
    have hh : K*1≤K*2^g := Nat.mul_le_mul_left K hn
    dsimp [K] at *
    omega
  have hm : maxImmediate≤K*2^g := by
    have hh : K*1≤K*2^g := Nat.mul_le_mul_left K hn
    dsimp [K] at *
    omega
  exact ⟨hpos,le_rfl,h1.trans hk.le,hgcap,hc.trans_lt hk,hm.trans_lt hk⟩


def emitCode (R : Nat) (addr one a b c d : Fin R) : List (Instr R) :=
  [(3,addr,addr,a,0),(4,addr,addr,one,0),
   (3,addr,addr,b,0),(4,addr,addr,one,0),
   (3,addr,addr,c,0),(4,addr,addr,one,0),
   (3,addr,addr,d,0)]

def emitAt {R} (code : Array (Instr R)) (base : Nat) (addr one a b c d : Fin R) : Prop :=
  ∀ i : Fin 7, code[base+i.val]? = (emitCode R addr one a b c d)[i.val]?

def emitMem {w} (m : BitVec w → BitVec w) (addr a b c d : BitVec w) :=
  Function.update (Function.update (Function.update (Function.update m addr a)
    (addr+1) b) (addr+2) c) (addr+3) d

theorem emit_run {R w} (code : Array (Instr R)) (base : Nat)
    (addr one a b c d : Fin R) (r : Fin R → BitVec w) (m : BitVec w → BitVec w)
    (hcode : emitAt code base addr one a b c d)
    (ho : r one = 1) (hon : one≠addr) (ha : a≠addr) (hb : b≠addr) (hc : c≠addr) (hd : d≠addr) :
  run code (base,r,m) 7 = (base+7,Function.update r addr (r addr+3),emitMem m (r addr) (r a) (r b) (r c) (r d)) := by
  have e0 := hcode 0; have e1 := hcode 1; have e2 := hcode 2; have e3 := hcode 3
  have e4 := hcode 4; have e5 := hcode 5; have e6 := hcode 6
  simp [emitCode] at e0 e1 e2 e3 e4 e5 e6
  change step code (step code (step code (step code (step code (step code (step code (base,r,m))))))) = _
  have h2 : (1:BitVec w)+1=2 := by
    change BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w 2
    rw [← BitVec.ofNat_add]
  have h3 : (2:BitVec w)+1=3 := by
    change BitVec.ofNat w 2+BitVec.ofNat w 1=BitVec.ofNat w 3
    rw [← BitVec.ofNat_add]
  have p2 : r addr+1+1=r addr+2 := by rw [BitVec.add_assoc,h2]
  have p3 : r addr+2+1=r addr+3 := by rw [BitVec.add_assoc,h3]
  simp [LCRNative.wordStep,e0,e1,e2,e3,e4,e5,e6,Nat.add_assoc,ho,hon,hb,hc,hd,emitMem]
  change Function.update r addr (r addr+1+1+1) = Function.update r addr (r addr+3) ∧ _
  rw [p2,p3]
  simp only [show r addr + BitVec.ofNat w 1 + BitVec.ofNat w 1 = r addr + BitVec.ofNat w 2 from p2, show r addr+BitVec.ofNat w 2+BitVec.ofNat w 1=r addr+BitVec.ofNat w 3 from p3]
  exact ⟨trivial,trivial⟩

theorem emit_read {w} (m : BitVec w → BitVec w) (addr a b c d : BitVec w)
    (h : addr.toNat+3<2^w) :
    let mm := emitMem m addr a b c d
    mm addr = a ∧ mm (addr+1)=b ∧ mm (addr+2)=c ∧ mm (addr+3)=d := by
  have haddr (i : Nat) (hi : i≤3) : (addr+BitVec.ofNat w i).toNat=addr.toNat+i := by
    simp [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i<2^w by omega),Nat.mod_eq_of_lt (show addr.toNat+i<2^w by omega)]
  have neq (i j : Nat) (hi : i≤3) (hj : j≤3) (hn : i≠j) :
      addr+BitVec.ofNat w i ≠ addr+BitVec.ofNat w j := by
    intro e
    have ee := congrArg BitVec.toNat e
    rw [haddr i hi,haddr j hj] at ee
    omega
  have q01 := neq 0 1 (by decide) (by decide) (by decide)
  have q02 := neq 0 2 (by decide) (by decide) (by decide)
  have q03 := neq 0 3 (by decide) (by decide) (by decide)
  have q12 := neq 1 2 (by decide) (by decide) (by decide)
  have q13 := neq 1 3 (by decide) (by decide) (by decide)
  have q23 := neq 2 3 (by decide) (by decide) (by decide)
  simp [emitMem,Function.update_apply,show addr+BitVec.ofNat w 0=addr by simp] at q01 q02 q03 q12 q13 q23 ⊢
  simp [q01,q02,q03,q12,q13,q23]

end LCRRam

namespace LCRGlobal
open LCRLayout

abbrev Ends (E : Type) (P m : Nat) := Bool → E ↪ (Fin P × Fin m)
abbrev RoundPos (D P m : Nat) := (Fin P × Fin (K D m)) × (Fin D × Fin (C D))
abbrev Incoming (D P m : Nat) := (Fin P × Fin (K D m)) × Fin (D*C D)
abbrev NextPos (D P m : Nat) := (Fin P × Fin D) × Fin (next D m)

def inGroup {D P m} (hd : 0<D) (x : Fin P × Fin m) : Incoming D P m :=
  ((x.1,block hd x.2),oldOff hd x.2)

theorem inGroup_inj {D P m} (hd : 0<D) : Function.Injective (@inGroup D P m hd) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : Incoming D P m => z.1.1) h
  · apply (oldPos hd).injective
    apply Prod.ext
    · exact congrArg (fun z : Incoming D P m => z.1.2) h
    · exact congrArg (fun z : Incoming D P m => z.2) h

def pad {E D P m} (ends : Ends E P m) (s : Bool) (e : E) :=
  (ends s e).1.val*K D m*B D+(ends s e).2.val

theorem pad_block {E D P m} (hd : 0<D) (ends : Ends E P m) (s : Bool) (e : E) :
    LCRGreedy.block D (pad (D:=D) ends) s e =
      (ends s e).1.val*K D m+(block hd (ends s e).2).val := by
  unfold LCRGreedy.block pad LCRGreedy.blockSize
  change ((_ * _)*B D+_)/B D=_
  rw [Nat.mul_comm (_ * _) (B D),Nat.mul_add_div (B_pos hd)]
  rfl

theorem pad_inj {E D P m} (hd : 0<D) (ends : Ends E P m) (s : Bool) :
    Function.Injective (pad (D:=D) ends s) := by
  intro e f h
  have hb := congrArg (fun x : Nat => x/B D) h
  change LCRGreedy.block D (pad (D:=D) ends) s e =
    LCRGreedy.block D (pad (D:=D) ends) s f at hb
  rw [pad_block hd,pad_block hd] at hb
  have hk : 0<K D m := ((block hd (ends s e).2).isLt).pos
  have hpre := congrArg (fun x : Nat => x/K D m) hb
  rw [Nat.mul_comm (ends s e).1.val,Nat.mul_comm (ends s f).1.val,
      Nat.mul_add_div hk,Nat.mul_add_div hk,
      Nat.div_eq_of_lt (block hd (ends s e).2).isLt,
      Nat.div_eq_of_lt (block hd (ends s f).2).isLt] at hpre
  simp only [Nat.add_zero] at hpre
  apply (ends s).injective
  apply Prod.ext
  · exact Fin.ext hpre
  · apply Fin.ext
    unfold pad at h
    rw [hpre] at h
    omega

def greedy {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (strings : Fin (D^4) → List (Fin D)) (l : List E) : LCRGreedy.State E D :=
  LCRGreedy.run hd (pad (D:=D) ends) strings (LCRGreedy.initial hd) l

theorem greedy_valid {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (strings : Fin (D^4) → List (Fin D)) (l : List E)
    (hn : l.Nodup) (ha : ∀ e : E,e∈l) :
    let st := greedy hd ends strings l
    (∀ e : E,e∈st.done) ∧ LCRGreedy.Valid (pad (D:=D) ends) st := by
  have h := LCRGreedy.run_initial_all hd (pad (D:=D) ends) (pad_inj hd ends) strings l hn
  refine ⟨?_,h.2⟩
  intro e
  change e∈(greedy hd ends strings l).done
  rw [show (greedy hd ends strings l).done=l.toFinset from h.1]
  exact List.mem_toFinset.mpr (ha e)

def greedyRank {E D P m} [DecidableEq E] [Fintype E]
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done)
    (s : Bool) (e : E) : Fin (C D) :=
  ⟨st.rank s e, (hv.2.1 s e (ha e)).trans_le (hv.1 ..)⟩

def outCoord {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done)
    (s : Bool) (e : E) : RoundPos D P m :=
  (((ends s e).1,block hd (ends s e).2),(st.color e,greedyRank ends st hv ha s e))

theorem outCoord_inj {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done) (s : Bool) :
    Function.Injective (outCoord hd ends st hv ha s) := by
  intro e f h
  have hp := congrArg (fun x : RoundPos D P m => x.1.1.val) h
  have hb := congrArg (fun x : RoundPos D P m => x.1.2.val) h
  have hc := congrArg (fun x : RoundPos D P m => x.2.1) h
  have hr := congrArg (fun x : RoundPos D P m => x.2.2.val) h
  change (ends s e).1.val=(ends s f).1.val at hp
  change (block hd (ends s e).2).val=(block hd (ends s f).2).val at hb
  change st.color e=st.color f at hc
  change st.rank s e=st.rank s f at hr
  apply LCRGreedy.padded_injective hd (pad (D:=D) ends) st hv s e f (ha e) (ha f)
  · rw [pad_block hd,pad_block hd,hp,hb]
  · simp only [LCRGreedy.paddedIndex,hc,hr]

def encodeOut (D P m : Nat) : RoundPos D P m ≃ Incoming D P m :=
  Equiv.prodCongr (Equiv.refl _) finProdFinEquiv

def shuffle (D P m : Nat) : RoundPos D P m ≃ NextPos D P m where
  toFun x := ((x.1.1,x.2.1),finProdFinEquiv (x.1.2,x.2.2))
  invFun x := ((x.1.1,(finProdFinEquiv.symm x.2).1),(x.1.2,(finProdFinEquiv.symm x.2).2))
  left_inv := by rintro ⟨⟨p,b⟩,c,r⟩; simp
  right_inv := by
    rintro ⟨⟨p,c⟩,z⟩
    unfold next at z ⊢
    change ((p,c),finProdFinEquiv (finProdFinEquiv.symm z))=((p,c),z)
    rw [Equiv.apply_symm_apply]

-- Fixed forward relabelling, including unoccupied padded positions.
def globalWire (D P m : Nat) : Incoming D P m ≃ (Fin (P*D) × Fin (next D m)) :=
  (encodeOut D P m).symm.trans ((shuffle D P m).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))

def stepEnds {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done) :
    Ends E (P*D) (next D m) :=
  fun s => ⟨fun e => globalWire D P m (encodeOut D P m (outCoord hd ends st hv ha s e)),
    (globalWire D P m).injective.comp ((encodeOut D P m).injective.comp (outCoord_inj hd ends st hv ha s))⟩

theorem step_prefix {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done)
    (hp : ∀ e,(ends false e).1=(ends true e).1) (e : E) :
    (stepEnds hd ends st hv ha false e).1=(stepEnds hd ends st hv ha true e).1 := by
  simp [stepEnds,globalWire,shuffle,outCoord,hp]

theorem step_group {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (pad (D:=D) ends) st) (ha : ∀ e,e∈st.done)
    (s : Bool) (e : E) :
    (inGroup hd (ends s e)).1=(encodeOut D P m (outCoord hd ends st hv ha s e)).1 := rfl

end LCRGlobal

namespace LCRGlobal
open LCRLayout

def initialEnds (D n : Nat) (π : Fin n ≃ Fin n) : Ends (Fin n) (D^0) n :=
  fun s => ⟨fun e => (⟨0,by simp⟩,if s then e else π e), by
    intro e f h
    have hh := congrArg (fun z : Fin (D^0) × Fin n => z.2) h
    cases s
    · exact π.injective hh
    · exact hh⟩

def roundState {D P m n} (hd : 0<D) (ends : Ends (Fin n) P m)
    (strings : Fin (D^4) → List (Fin D)) : LCRGreedy.State (Fin n) D :=
  greedy hd ends strings (List.ofFn id)

theorem roundValid {D P m n} (hd : 0<D) (ends : Ends (Fin n) P m)
    (strings : Fin (D^4) → List (Fin D)) :
    (∀ e,e∈(roundState hd ends strings).done) ∧
    LCRGreedy.Valid (pad (D:=D) ends) (roundState hd ends strings) := by
  apply greedy_valid
  · exact List.nodup_ofFn.mpr Function.injective_id
  · intro e; simp

def castEnds {E P P' m m'} (hp : P=P') (hm : m=m') (ends : Ends E P m) :
    Ends E P' m' := fun s => (ends s).trans
      (Equiv.prodCongr (finCongr hp) (finCongr hm)).toEmbedding

def advanceLevel {D n j} (hd : 0<D) (strings : Fin (D^4) → List (Fin D))
    (ends : Ends (Fin n) (D^j) (levelLength D n j)) :
    Ends (Fin n) (D^(j+1)) (levelLength D n (j+1)) :=
  castEnds (pow_succ D j).symm rfl
    (stepEnds hd ends (roundState hd ends strings) (roundValid hd ends strings).2 (roundValid hd ends strings).1)

def levels {D n} (hd : 0<D) (π : Fin n ≃ Fin n) (strings : Fin (D^4) → List (Fin D)) :
    (j : Nat) → Ends (Fin n) (D^j) (levelLength D n j)
  | 0 => initialEnds D n π
  | j+1 => advanceLevel hd strings (levels hd π strings j)

theorem levels_prefix {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (e : Fin n) :
    (levels hd π strings j false e).1=(levels hd π strings j true e).1 := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    change _ = _
    exact congrArg (finCongr (pow_succ D j).symm)
      (step_prefix hd (levels hd π strings j) _ _ _ ih e)

end LCRGlobal

namespace LCRGlobal
open LCRLayout

abbrev Raw (D n j : Nat) := Fin (D^j) × Fin (levelLength D n j)
abbrev Outer (D n j : Nat) := Incoming D (D^j) (levelLength D n j)

def levelWire (D n j : Nat) : Outer D n j ↪ Raw D n (j+1) :=
  (globalWire D (D^j) (levelLength D n j)).toEmbedding.trans
    (Equiv.prodCongr (finCongr (pow_succ D j).symm) (Equiv.refl _)).toEmbedding

def incomingTile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (s : Bool) : Fin n ↪ Outer D n j :=
  (levels hd π strings j s).trans ⟨inGroup hd,inGroup_inj hd⟩

def outgoingTile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (s : Bool) : Fin n ↪ Outer D n j :=
  let ends := levels hd π strings j
  let st := roundState hd ends strings
  let hs := roundValid hd ends strings
  ⟨fun e => encodeOut D _ _ (outCoord hd ends st hs.2 hs.1 s e),
    (encodeOut D _ _).injective.comp (outCoord_inj hd ends st hs.2 hs.1 s)⟩

theorem tile_samegroup {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (s : Bool) (i : Fin n) :
    (incomingTile hd π strings j s i).1=(outgoingTile hd π strings j s i).1 := rfl

theorem levelWire_tile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (s : Bool) (i : Fin n) :
    levelWire D n j (outgoingTile hd π strings j s i) = levels hd π strings (j+1) s i := rfl

def forwardWire {D n} (hd : 0<D) (j : Nat) : Outer D n j ↪ Outer D n (j+1) :=
  (levelWire D n j).trans ⟨inGroup hd,inGroup_inj hd⟩

theorem forwardWire_tile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (s : Bool) (i : Fin n) :
    forwardWire hd j (outgoingTile hd π strings j s i) = incomingTile hd π strings (j+1) s i := rfl

-- A partial reverse of a fixed embedding; its graph is exactly the reverse
-- graph, including the absent reverse images of unoccupied padding.
noncomputable def reverseWire {A B : Type} (f : A ↪ B) (b : B) : Option A := by
  classical
  exact if h : ∃ a,f a=b then some (Classical.choose h) else none

theorem reverseWire_iff {A B : Type} (f : A ↪ B) (a : A) (b : B) :
    reverseWire f b=some a ↔ f a=b := by
  classical
  unfold reverseWire
  split
  · rename_i h
    constructor
    · intro hh
      have he := Option.some.inj hh
      rw [← he]
      exact Classical.choose_spec h
    · intro hh
      congr 1
      exact f.injective ((Classical.choose_spec h).trans hh.symm)
  · rename_i h
    constructor
    · simp
    · intro hh; exact False.elim (h ⟨a,hh⟩)

theorem reverseWire_inj {A B : Type} (f : A ↪ B) (b c : B) (a : A)
    (hb : reverseWire f b=some a) (hc : reverseWire f c=some a) : b=c :=
  ((reverseWire_iff f a b).mp hb).symm.trans ((reverseWire_iff f a c).mp hc)

theorem reverseWire_tile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (i : Fin n) :
    reverseWire (forwardWire (n:=n) hd j) (incomingTile hd π strings (j+1) true i) =
      some (outgoingTile hd π strings j true i) :=
  (reverseWire_iff ..).mpr (forwardWire_tile hd π strings j true i)

theorem reverseCenter_tile {D n} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (j : Nat) (i : Fin n) :
    reverseWire (levelWire D n j) (levels hd π strings (j+1) true i) =
      some (outgoingTile hd π strings j true i) :=
  (reverseWire_iff ..).mpr (levelWire_tile hd π strings j true i)

end LCRGlobal

namespace LCRGlobal
open LCRLayout

def prodSigma (a b : Nat) : Fin a × Fin b ≃ (Σ _ : Fin a, Fin b) where
  toFun p := ⟨p.1,p.2⟩
  invFun p := (p.1,p.2)
  left_inv := by rintro ⟨x,y⟩; rfl
  right_inv := by rintro ⟨x,y⟩; rfl

def outerAt (D n r : Nat) (s : Fin (2*r+1)) (hs : stageLevel r s≠r) :
    Outer D n (stageLevel r s) ≃ Position D n r s :=
  let j := stageLevel r s
  have hgc : D^j*K D (levelLength D n j)=groupCount D n r s := by simp [groupCount,j,hs]
  have hgs : D*C D=groupSize D n r s := by simp [groupSize,hs]
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    ((Equiv.prodCongr (finCongr hgc) (finCongr hgs)).trans (prodSigma _ _))

def centerAt (D n r : Nat) (s : Fin (2*r+1)) (hs : stageLevel r s=r) :
    Raw D n (stageLevel r s) ≃ Position D n r s :=
  let j := stageLevel r s
  have hgc : D^j=groupCount D n r s := by simp [groupCount,j,hs]
  have hgs : levelLength D n j=groupSize D n r s := by simp [groupSize,j,hs]
  (Equiv.prodCongr (finCongr hgc) (finCongr hgs)).trans (prodSigma _ _)

theorem outerAt_group {D n r} (s : Fin (2*r+1)) (hs : stageLevel r s≠r)
    (x y : Outer D n (stageLevel r s)) (h : x.1=y.1) :
    (outerAt D n r s hs x).1=(outerAt D n r s hs y).1 := by
  have he : D^stageLevel r s*K D (levelLength D n (stageLevel r s))=groupCount D n r s := by simp [groupCount,hs]
  change Fin.cast he (finProdFinEquiv x.1)=Fin.cast he (finProdFinEquiv y.1)
  rw [h]

theorem centerAt_group {D n r} (s : Fin (2*r+1)) (hs : stageLevel r s=r)
    (x y : Raw D n (stageLevel r s)) (h : x.1=y.1) :
    (centerAt D n r s hs x).1=(centerAt D n r s hs y).1 := by
  have he : D^stageLevel r s=groupCount D n r s := by simp [groupCount,hs]
  change Fin.cast he x.1=Fin.cast he y.1
  rw [h]

def tileIn {D n r} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Fin (2*r+1)) : Fin n ↪ Position D n r s :=
  if hs : stageLevel r s=r then
    (levels hd π strings (stageLevel r s) false).trans (centerAt D n r s hs).toEmbedding
  else if s.val<r then
    (incomingTile hd π strings (stageLevel r s) false).trans (outerAt D n r s hs).toEmbedding
  else
    (outgoingTile hd π strings (stageLevel r s) true).trans (outerAt D n r s hs).toEmbedding

def tileOut {D n r} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Fin (2*r+1)) : Fin n ↪ Position D n r s :=
  if hs : stageLevel r s=r then
    (levels hd π strings (stageLevel r s) true).trans (centerAt D n r s hs).toEmbedding
  else if s.val<r then
    (outgoingTile hd π strings (stageLevel r s) false).trans (outerAt D n r s hs).toEmbedding
  else
    (incomingTile hd π strings (stageLevel r s) true).trans (outerAt D n r s hs).toEmbedding

theorem tiles_same_group {D n r} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Fin (2*r+1)) (i : Fin n) :
    (tileIn hd π strings s i).1=(tileOut hd π strings s i).1 := by
  unfold tileIn tileOut
  split_ifs with hc hf
  · exact centerAt_group s hc _ _ (levels_prefix hd π strings _ i)
  · exact outerAt_group s hc _ _ (tile_samegroup hd π strings _ false i)
  · exact outerAt_group s hc _ _ (tile_samegroup hd π strings _ true i).symm

-- A transport for levels that arise from the stage-index arithmetic.
def rawCongr {D n j k} (h : j=k) : Raw D n j ≃ Raw D n k := by subst k; exact Equiv.refl _
def outerCongr {D n j k} (h : j=k) : Outer D n j ≃ Outer D n k := by subst k; exact Equiv.refl _

theorem rawCongr_levels {D n j k} (h : j=k) (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Bool) (i : Fin n) :
    rawCongr h (levels hd π strings j s i)=levels hd π strings k s i := by subst k; rfl

theorem outerCongr_incoming {D n j k} (h : j=k) (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Bool) (i : Fin n) :
    outerCongr h (incomingTile hd π strings j s i)=incomingTile hd π strings k s i := by subst k; rfl

end LCRGlobal

namespace LCRGlobal
open LCRLayout

def upWire {D n r} (hd : 0<D) (s t : Fin (2*r+1))
    (hs : stageLevel r s≠r) (h : stageLevel r s+1=stageLevel r t) :
    Position D n r s ↪ Position D n r t :=
  let e := (outerAt D n r s hs).symm.toEmbedding
  if ht : stageLevel r t=r then
    e.trans ((levelWire D n (stageLevel r s)).trans
      ((rawCongr h).toEmbedding.trans (centerAt D n r t ht).toEmbedding))
  else
    e.trans ((forwardWire hd (stageLevel r s)).trans
      ((outerCongr h).toEmbedding.trans (outerAt D n r t ht).toEmbedding))

theorem upWire_side {D n r} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s t : Fin (2*r+1))
    (hs : stageLevel r s≠r) (h : stageLevel r s+1=stageLevel r t)
    (side : Bool) (i : Fin n) :
    upWire hd s t hs h (outerAt D n r s hs (outgoingTile hd π strings _ side i)) =
      if ht : stageLevel r t=r then
        centerAt D n r t ht (levels hd π strings _ side i)
      else outerAt D n r t ht (incomingTile hd π strings _ side i) := by
  unfold upWire
  split_ifs with ht
  · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    rw [levelWire_tile,rawCongr_levels]
  · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    rw [forwardWire_tile,outerCongr_incoming]

theorem up_level {r} (h : Fin (2*r)) (hh : h.val<r) :
    stageLevel r h.castSucc +1=stageLevel r h.succ := by
  unfold stageLevel
  simp only [Fin.val_castSucc,Fin.val_succ]
  omega
theorem up_not_center {r} (h : Fin (2*r)) (hh : h.val<r) :
    stageLevel r h.castSucc ≠ r := by unfold stageLevel; simp only [Fin.val_castSucc]; omega

theorem down_level {r} (h : Fin (2*r)) (hh : ¬h.val<r) :
    stageLevel r h.succ +1=stageLevel r h.castSucc := by
  unfold stageLevel
  simp only [Fin.val_castSucc,Fin.val_succ]
  omega
theorem down_not_center {r} (h : Fin (2*r)) (hh : ¬h.val<r) :
    stageLevel r h.succ ≠ r := by unfold stageLevel; simp only [Fin.val_succ]; omega

noncomputable def connect {D n r} (hd : 0<D) (h : Fin (2*r)) :
    Position D n r h.castSucc → Option (Position D n r h.succ) :=
  if hh : h.val<r then
    fun x => some (upWire hd h.castSucc h.succ (up_not_center h hh) (up_level h hh) x)
  else reverseWire (upWire hd h.succ h.castSucc (down_not_center h hh) (down_level h hh))

theorem connect_inj {D n r} (hd : 0<D) (h : Fin (2*r))
    (a b : Position D n r h.castSucc) (c : Position D n r h.succ)
    (ha : connect hd h a=some c) (hb : connect hd h b=some c) : a=b := by
  unfold connect at ha hb
  split_ifs at ha hb with hh
  · exact (upWire hd _ _ (up_not_center h hh) (up_level h hh)).injective ((Option.some.inj ha).trans (Option.some.inj hb).symm)
  · exact reverseWire_inj _ _ _ _ ha hb

theorem connect_tile {D n r} (hd : 0<D) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (h : Fin (2*r)) (i : Fin n) :
    connect hd h (tileOut hd π strings h.castSucc i)=some (tileIn hd π strings h.succ i) := by
  unfold connect
  split_ifs with hh
  · have hs := up_not_center h hh
    unfold tileOut tileIn
    rw [dif_neg hs,if_pos (show h.castSucc.val<r from hh)]
    have hw := upWire_side hd π strings h.castSucc h.succ hs (up_level h hh) false i
    split_ifs with ht hlt
    · rw [dif_pos ht] at hw
      exact congrArg some hw
    · rw [dif_neg ht] at hw
      exact congrArg some hw
    · exfalso
      have hl := up_level h hh
      unfold stageLevel at ht hl
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  · apply (reverseWire_iff ..).mpr
    have ht := down_not_center h hh
    unfold tileOut tileIn
    rw [dif_neg ht, if_neg (show ¬h.succ.val<r by simp only [Fin.val_succ]; omega)]
    have hw := upWire_side hd π strings h.succ h.castSucc ht (down_level h hh) true i
    split_ifs with hs hlt
    · rw [dif_pos hs] at hw
      exact hw
    · exact False.elim (hh hlt)
    · rw [dif_neg hs] at hw
      exact hw

end LCRGlobal

namespace LCRGlobal
open LCRLayout

def exteriorAt {D n r} (hd : 0<D) (hr : 0<r) (s : Fin (2*r+1))
    (hs : stageLevel r s=0) : Fin n ↪ Position D n r s :=
  ((initialEnds D n (Equiv.refl _) false).trans (rawCongr hs.symm).toEmbedding).trans
    ((⟨inGroup hd,inGroup_inj hd⟩ : Raw D n (stageLevel r s) ↪ Outer D n (stageLevel r s)).trans
      (outerAt D n r s (by rw [hs]; omega)).toEmbedding)

def externalIn {D n r} (hd : 0<D) (hr : 0<r) : Fin n ↪ Position D n r 0 :=
  exteriorAt hd hr 0 (stageLevel_first r)

def externalOut {D n r} (hd : 0<D) (hr : 0<r) : Fin n ↪ Position D n r (Fin.last (2*r)) :=
  exteriorAt hd hr _ (stageLevel_last r)

theorem exterior_tile {D n r} (hd : 0<D) (hr : 0<r) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (s : Fin (2*r+1))
    (hs : stageLevel r s=0) (side : Bool) (i : Fin n) :
    outerAt D n r s (by rw [hs]; omega) (incomingTile hd π strings _ side i) =
      exteriorAt hd hr s hs (if side then i else π i) := by
  unfold exteriorAt incomingTile
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  have h : (initialEnds D n (Equiv.refl _) false (if side then i else π i)) =
      levels hd π strings 0 side i := by cases side <;> rfl
  have he : rawCongr hs.symm (initialEnds D n (Equiv.refl _) false (if side then i else π i)) =
      levels hd π strings (stageLevel r s) side i :=
    (congrArg (rawCongr hs.symm : Raw D n 0 → Raw D n (stageLevel r s)) h).trans
      (rawCongr_levels hs.symm hd π strings side i)
  exact congrArg (fun z : Raw D n (stageLevel r s) => outerAt D n r s (by rw [hs]; omega) (inGroup hd z)) he.symm

theorem tile_first {D n r} (hd : 0<D) (hr : 0<r) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (i : Fin n) :
    tileIn hd π strings (0 : Fin (2*r+1)) i=externalIn hd hr (π i) := by
  have hs := stageLevel_first r
  unfold tileIn externalIn
  rw [dif_neg (show stageLevel r (0 : Fin (2*r+1))≠r by rw [hs]; omega)]
  rw [if_pos (show (0 : Fin (2*r+1)).val<r from hr)]
  exact exterior_tile hd hr π strings 0 hs false i

theorem tile_last {D n r} (hd : 0<D) (hr : 0<r) (π : Fin n ≃ Fin n)
    (strings : Fin (D^4) → List (Fin D)) (i : Fin n) :
    tileOut hd π strings (Fin.last (2*r)) i=externalOut hd hr i := by
  have hs := stageLevel_last r
  unfold tileOut externalOut
  rw [dif_neg (show stageLevel r (Fin.last (2*r))≠r by rw [hs]; omega)]
  rw [if_neg (show ¬(Fin.last (2*r)).val<r by simp; omega)]
  exact exterior_tile hd hr π strings _ hs true i

end LCRGlobal

/- Source A.7. OpenAI/math source design inspiration, pinned revision and actual files already attributed in previous support; typed local address/read semantics and sorted record blocks motivate this independent size/advice bridge. No OpenAI code imported; all proofs checked with pinned Mathlib and prior independently verified local lemmas. -/
namespace LCRBridge
open LCRLayout
open scoped BigOperators
def exponentError (d : Nat) := 3*(rounds d)+6*d+3
def positionFactor (d : Nat) := 8^(rounds d+1)

theorem groupSize_real (d g : Nat) (hd : 0<d) (s : Fin (2*(rounds d)+1)) :
    let D := 2^(g/(6*d))
    Real.rpow 2 (1/(d:ℝ)*(g:ℝ)-(exponentError d:ℝ))  ≤  (groupSize D (2^g) (rounds d) s:ℝ) ∧
    (groupSize D (2^g) (rounds d) s:ℝ)  ≤  Real.rpow 2 (1/(d:ℝ)*(g:ℝ)+(exponentError d:ℝ)) := by
  dsimp only
  let D := 2^(g/(6*d))
  let r := rounds d
  let h := g/(6*d)
  let E := exponentError d
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hlow : (6*h:ℝ)  ≤  (g:ℝ)/d := by
    apply (le_div_iff₀ hdR).mpr
    have hh := Nat.div_mul_le_self g (6*d)
    change h*(6*d) ≤ g at hh
    have he : (6*h)*d  ≤  g := by
      calc
        _ = h*(6*d) := by ring
        _  ≤  _ := hh
    exact_mod_cast he
  have hupp : (g:ℝ)/d  ≤  (6*h:ℝ)+6 := by
    apply (div_le_iff₀ hdR).mpr
    have hh := (Nat.div_lt_iff_lt_mul (show 0<6*d by omega)).mp (show g/(6*d)<h+1 by omega)
    have hh' : g  ≤  (6*h+6)*d := by
      calc
        _  ≤  (h+1)*(6*d) := Nat.le_of_lt hh
        _ = _ := by ring
    exact_mod_cast hh'
  have hE : 6 ≤ E := by dsimp [E,exponentError,r]; omega
  have hD : 0<D := by dsimp [D]; positivity
  have hb := initial_bounds d g hd
  change D^r*B D ≤ 2^g ∧ 2^g ≤ 2^(6*d)*(D^r*B D) at hb
  have hbl := groupSize_lower hD hb.1 s
  have hub := groupSize_upper hD hb.1 hb.2 s
  have hB : B D = 2^(6*h) := by
    unfold B
    change (2^h)^6 = _
    rw [← pow_mul,Nat.mul_comm]
  have hcoeff : 4+8^r*2^(6*d)  ≤  2^E := by
    have hh : 8^r*2^(6*d)=2^(3*r+6*d) := by rw [pow_add,pow_mul 2 3 r]; rfl
    rw [hh]
    change 4+2^(3*r+6*d)  ≤  2^(3*r+6*d+3)
    have hh' : 0<(2:Nat)^(3*r+6*d) := by positivity
    calc
      _ ≤ 8*2^(3*r+6*d) := by omega
      _ = _ := by rw [pow_add]; ring
  rw [hB] at hbl hub
  have hgroup : groupSize D (2^g) r s  ≤  2^(E+6*h) := by
    rw [pow_add]
    exact hub.trans (Nat.mul_le_mul_right _ hcoeff)
  have h1 : 1/(d:ℝ)*(g:ℝ)-(E:ℝ)  ≤  ((6*h:Nat):ℝ) := by
    rw [show 1/(d:ℝ)*(g:ℝ)=(g:ℝ)/d by ring]
    push_cast
    have hE' : (6:ℝ) ≤ E := by exact_mod_cast hE
    linarith
  have h2 : ((E+6*h:Nat):ℝ)  ≤  1/(d:ℝ)*(g:ℝ)+(E:ℝ) := by
    rw [show 1/(d:ℝ)*(g:ℝ)=(g:ℝ)/d by ring]
    push_cast
    linarith
  constructor
  · calc
      _  ≤  Real.rpow 2 ((6*h:Nat):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2^(6*h):Nat):ℝ) := by change (2:ℝ)^((6*h:Nat):ℝ)=_; rw [Real.rpow_natCast]; norm_num
      _  ≤  _ := by exact_mod_cast hbl
  · calc
      _  ≤  ((2^(E+6*h):Nat):ℝ) := by exact_mod_cast hgroup
      _ = Real.rpow 2 ((E+6*h:Nat):ℝ) := by change _=(2:ℝ)^((E+6*h:Nat):ℝ); rw [Real.rpow_natCast]; norm_num
      _  ≤  _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

theorem group_sum (d g : Nat) (hd : 0<d) (s : Fin (2*(rounds d)+1)) :
    let D := 2^(g/(6*d))
    (∑ _a : Fin (groupCount D (2^g) (rounds d) s), groupSize D (2^g) (rounds d) s)  ≤  positionFactor d*2^g := by
  dsimp only
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have h := (initial_bounds d g hd).1
  exact stage_bound (by positivity) h s

theorem hits_list {D L} (S : Finset (Fin D)) (f : Fin L → Fin D) :
    ((List.ofFn f).filter (fun c => c ∈ S)).length = LCRAdvice.hits S f := by
  rw [← List.countP_eq_length_filter,List.countP_ofFn]
  simp [LCRAdvice.hits]

theorem goodStrings (d g : Nat) (hd : 0<d) (hg : 0<g) :
    let D := 2^(g/(6*d))
    ∃ strings : Fin (D^4) → List (Fin D), LCRGreedy.GoodStrings D strings ∧
      ∀ i, (strings i).length = 16*g := by
  dsimp only
  obtain ⟨F,hF⟩ := LCRAdvice.exists_advice d g hd hg
  refine ⟨fun i => List.ofFn (F i),?_,by intro i; simp;omega⟩
  intro S hS
  have he : (Finset.univ.filter (fun i => LCRGreedy.bad S (List.ofFn (F i)))) =
      (Finset.univ.filter (fun i => 8*g  ≤  LCRAdvice.hits S (F i))) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,LCRGreedy.bad,List.length_ofFn,hits_list]
    omega
  rw [he]
  exact hF S hS
end LCRBridge

namespace LCRBridge
abbrev Len (g : Nat) := 2*(8*g)
abbrev Code (D g : Nat) := Fin (D^4*Len g)
def encode {D g} (i : Fin (D^4)) (j : Fin (Len g)) : Code D g :=
  ⟨i.val*Len g+j.val,by
    have h : i.val*Len g+j.val < (i.val+1)*Len g := by rw [Nat.add_mul,Nat.one_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ i.isLt)⟩
def row {D g} (k : Code D g) : Fin (D^4) :=
  ⟨k.val/Len g,by
    have hp : 0<Len g := by
      have hh := k.isLt
      by_contra! he
      have hz : Len g=0 := by omega
      simp [hz] at hh
    exact (Nat.div_lt_iff_lt_mul hp).mpr k.isLt⟩
def bit {D g} (k : Code D g) : Fin (Len g) :=
  ⟨k.val%Len g,by
    have hp : 0<Len g := by
      have hh := k.isLt
      by_contra! he
      have hz : Len g=0 := by omega
      simp [hz] at hh
    exact Nat.mod_lt _ hp⟩

theorem row_encode {D g} (i : Fin (D^4)) (j : Fin (Len g)) : row (encode i j) = i := by
  apply Fin.ext
  change (i.val*Len g+j.val)/Len g=i.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt]
  simp

theorem bit_encode {D g} (i : Fin (D^4)) (j : Fin (Len g)) : bit (encode i j) = j := by
  apply Fin.ext
  change (i.val*Len g+j.val)%Len g=j.val
  simp [Nat.mod_eq_of_lt j.isLt]

theorem encode_decode {D g} (k : Code D g) : encode (row k) (bit k) = k := by
  apply Fin.ext
  change (k.val/Len g)*Len g+k.val%Len g=k.val
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

def occSet {D g} (F : LCRAdvice.Family D g) (c : Fin D) : Finset (Code D g) :=
  Finset.univ.filter (fun k => F (row k) (bit k)=c)
def occList {D g} (F : LCRAdvice.Family D g) (c : Fin D) : List (Code D g) :=
  (occSet F c).sort
def buckets {D g} (F : LCRAdvice.Family D g) := List.ofFn (occList F)
def occFlat {D g} (F : LCRAdvice.Family D g) := (buckets F).flatten
def occOffset {D g} (F : LCRAdvice.Family D g) (c : Nat) := ((buckets F).take c).flatten.length

theorem occList_mem {D g} (F : LCRAdvice.Family D g) (c : Fin D) (i : Fin (D^4)) (j : Fin (Len g)) :
    encode i j ∈ occList F c ↔ F i j=c := by
  simp [occList,occSet,row_encode,bit_encode]

theorem occFlat_length {D g} (F : LCRAdvice.Family D g) : (occFlat F).length=D^4*Len g := by
  unfold occFlat buckets
  rw [List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,occList,Finset.length_sort]
  rw [List.sum_ofFn]
  simpa [occSet] using (Finset.sum_card_fiberwise_eq_card_filter
    (s:=(Finset.univ : Finset (Code D g))) (t:=(Finset.univ : Finset (Fin D)))
    (g:=fun k => F (row k) (bit k)))

theorem occList_length {D g} (F : LCRAdvice.Family D g) (c : Fin D) :
    (occList F c).length = (occSet F c).card := by simp [occList]

end LCRBridge
namespace LCRBridge
theorem occFlat_unique {D g} (F : LCRAdvice.Family D g) :
    (occFlat F).Nodup := by
  unfold occFlat
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hl
    exact Finset.sort_nodup _ _
  · rw [buckets,List.pairwise_ofFn]
    intro i j hij
    apply List.disjoint_left.mpr
    intro k hk hk'
    have hi : F (row k) (bit k)=i := by simpa [occList,occSet] using hk
    have hj : F (row k) (bit k)=j := by simpa [occList,occSet] using hk'
    exact (ne_of_lt hij) (hi.symm.trans hj)

theorem occFlat_read {D g} (F : LCRAdvice.Family D g) (c : Fin D) (j : Nat)
    (hj : j<(occList F c).length) :
    (occFlat F)[occOffset F c.val+j]? = (occList F c)[j]? := by
  have hc : c.val < (buckets F).length := by simp [buckets]
  have hdrop : (buckets F).drop c.val = occList F c :: (buckets F).drop (c.val+1) := by
    rw [List.drop_eq_getElem_cons hc]
    simp [buckets]
  have hsplit : occFlat F = ((buckets F).take c.val).flatten ++ occList F c ++ ((buckets F).drop (c.val+1)).flatten := by
    unfold occFlat
    conv_lhs => rw [← List.take_append_drop c.val (buckets F),hdrop]
    simp
  rw [hsplit, List.append_assoc,List.getElem?_append_right (by simp [occOffset])]
  rw [show occOffset F c.val+j-((buckets F).take c.val).flatten.length=j by simp [occOffset]]
  exact List.getElem?_append_left hj

theorem occOffset_succ {D g} (F : LCRAdvice.Family D g) (c : Fin D) :
    occOffset F (c.val+1) = occOffset F c.val+(occList F c).length := by
  unfold occOffset
  have hc : c.val<(buckets F).length := by simp [buckets]
  rw [List.take_succ_eq_append_getElem hc]
  simp [buckets]

theorem occOffset_le {D g} (F : LCRAdvice.Family D g) (c : Nat) :
    occOffset F c ≤ D^4*Len g := by
  rw [← occFlat_length F]
  unfold occOffset occFlat
  have h := congrArg List.flatten (List.take_append_drop c (buckets F))
  rw [List.flatten_append] at h
  rw [← h,List.length_append]
  omega

theorem occIndex_lt {D g} (F : LCRAdvice.Family D g) (c : Fin D) (j : Nat)
    (hj : j<(occList F c).length) : occOffset F c.val+j<D^4*Len g := by
  have h := occOffset_le F (c.val+1)
  rw [occOffset_succ F c] at h
  omega

def firstFreeTable (g : Nat) : List Nat :=
  List.ofFn (fun x : Fin (2^(g/2)) =>
    ((LCRAdvice.firstFree (BitVec.ofNat (g/2) x.val)).map Fin.val).getD (g/2))
theorem firstFreeTable_length (g : Nat) : (firstFreeTable g).length = 2^(g/2) := by simp [firstFreeTable]
theorem firstFreeTable_read (g : Nat) (x : Fin (2^(g/2))) :
    (firstFreeTable g)[x.val]? =
      some (((LCRAdvice.firstFree (BitVec.ofNat (g/2) x.val)).map Fin.val).getD (g/2)) := by
  simp [firstFreeTable,x.isLt]

def adviceWords {D g} (F : LCRAdvice.Family D g) : List Nat :=
  List.ofFn (fun i : Fin (D+1) => occOffset F i.val) ++
  (occFlat F).map Fin.val ++ firstFreeTable g

theorem adviceWords_length {D g} (F : LCRAdvice.Family D g) :
    (adviceWords F).length = D+1+D^4*Len g+2^(g/2) := by
  simp [adviceWords,occFlat_length,firstFreeTable_length]; omega

theorem adviceWords_bound (d g : Nat) (hd : 0<d) (hg : 6*d*(6*d) ≤ g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) : (adviceWords F).length ≤ 19*2^g := by
  let D := 2^(g/(6*d))
  have hD : 0<D := by dsimp [D]; positivity
  have hB : D^6 ≤ 2^g := by
    dsimp [D]
    rw [← pow_mul]
    have h := Nat.div_mul_le_self g (6*d)
    have h' : (g/(6*d))*6 ≤ (g/(6*d))*(6*d) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.pow_le_pow_right (by decide) (h'.trans h)
  have hD' : D ≤ 2^g := by
    have h : D ≤ D^6 := by simpa using Nat.pow_le_pow_right hD (show 1≤6 by decide)
    exact h.trans hB
  have hm : D^4*Len g ≤ 16*D^6 := LCRAdvice.memory_words d g hd hg
  have hfree := LCRAdvice.firstFreeTable_words g
  have hpos : 0<(2:Nat)^g := by positivity
  have hs : D^4*Len g ≤ 16*2^g := hm.trans (Nat.mul_le_mul_left _ hB)
  rw [adviceWords_length]
  change D+1+D^4*Len g+2^(g/2) ≤ 19*2^g
  omega

end LCRBridge

namespace LCRBridge
theorem firstFree_earliest {w} (a : BitVec w) (i : Fin w)
    (hi : LCRAdvice.firstFree a=some i) :
    ∀ j : Fin w, j < i → a.getLsbD j.val=true := by
  intro j hj
  unfold LCRAdvice.firstFree at hi
  obtain ⟨hval,p,q,hlist,hprefix⟩ := List.find?_eq_some_iff_append.mp hi
  have hp : (List.ofFn (fun i : Fin w => i)).Pairwise (· < ·) := List.pairwise_ofFn.mpr (fun _ _ h => h)
  rw [hlist,List.pairwise_append] at hp
  have hm : j∈p := by
    have hh : j ∈ p++i::q := by rw [← hlist]; simp
    rcases List.mem_append.mp hh with h|h
    · exact h
    · rcases List.mem_cons.mp h with h|h
      · subst j; exact False.elim (lt_irrefl _ hj)
      · have hlt := (List.pairwise_cons.mp hp.2.1).1 j h
        exact False.elim ((not_lt_of_ge (le_of_lt hlt)) hj)
  simpa using hprefix j hm

theorem firstFreeValue_le {w} (a : BitVec w) :
    ((LCRAdvice.firstFree a).map Fin.val).getD w ≤ w := by
  cases h : LCRAdvice.firstFree a with
  | none => simp
  | some i => simpa using Nat.le_of_lt i.isLt

def stringWords {D g} (F : LCRAdvice.Family D g) : List Nat :=
  List.ofFn (fun k : Code D g => (F (row k) (bit k)).val)

theorem stringWords_read {D g} (F : LCRAdvice.Family D g) (i : Fin (D^4)) (j : Fin (Len g)) :
    (stringWords F)[(encode i j).val]?=some (F i j).val := by
  simp [stringWords, (encode i j).isLt,row_encode,bit_encode]

def completeAdvice {D g} (F : LCRAdvice.Family D g) : List Nat := stringWords F ++ adviceWords F

theorem completeAdvice_length {D g} (F : LCRAdvice.Family D g) :
    (completeAdvice F).length = 2*(D^4*Len g)+D+1+2^(g/2) := by
  simp [completeAdvice,stringWords,adviceWords_length]; omega

theorem completeAdvice_bound (d g : Nat) (hd : 0<d) (hg : 6*d*(6*d) ≤ g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) : (completeAdvice F).length ≤ 35*2^g := by
  let D := 2^(g/(6*d))
  have h := adviceWords_bound d g hd hg F
  have hm := LCRAdvice.memory_words d g hd hg
  change D^4*Len g ≤ 16*D^6 at hm
  have hB : D^6≤2^g := by
    dsimp [D]
    rw [← pow_mul]
    have h := Nat.div_mul_le_self g (6*d)
    have h' : (g/(6*d))*6 ≤ (g/(6*d))*(6*d) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.pow_le_pow_right (by decide) (h'.trans h)
  have hl := hm.trans (Nat.mul_le_mul_left _ hB)
  simp only [completeAdvice,List.length_append,stringWords,List.length_ofFn]
  change D^4*Len g+(adviceWords F).length ≤ _
  omega

theorem completeAdvice_value_lt (d g : Nat) (hd : 0<d) (hg : 0<g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) {x : Nat} (hx : x∈completeAdvice F) :
    x < 2^(32*g) := by
  let D := 2^(g/(6*d))
  have hfit := LCRAdvice.occurrence_fits d g hd hg
  change D^4*Len g<2^(16*g) at hfit
  have he : 2^(16*g)≤2^(32*g) := Nat.pow_le_pow_right (by decide) (by omega)
  have hD : D≤2^g := by dsimp [D]; exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  unfold completeAdvice at hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact (F (row k) (bit k)).isLt.trans_le (hD.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · unfold adviceWords at h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact (occOffset_le F i.val).trans_lt (hfit.trans_le he)
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
        exact k.isLt.trans (hfit.trans_le he)
    · unfold firstFreeTable at h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      have hh := firstFreeValue_le (BitVec.ofNat (g/2) i.val)
      have hg' := LCRAdvice.succ_le_two_pow g
      exact hh.trans_lt (show g/2<2^(32*g) by
        have hpow : 2^g≤2^(32*g) := Nat.pow_le_pow_right (by decide) (by omega)
        omega)

def adviceImage {D g} (F : LCRAdvice.Family D g) : Array (BitVec (32*g)) :=
  (completeAdvice F).map (BitVec.ofNat (32*g)) |>.toArray

theorem adviceImage_read (d g : Nat) (hd : 0<d) (hg : 0<g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) (i : Nat) (hi : i<(completeAdvice F).length) :
    ((adviceImage F)[i]'(by simpa [adviceImage] using hi)).toNat = (completeAdvice F)[i] := by
  simp [adviceImage,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (completeAdvice_value_lt d g hd hg F (List.getElem_mem hi))]
end LCRBridge
namespace LCRBridge
def stringBase (D g : Nat) := D^4*Len g
def occurrenceBase (D g : Nat) := stringBase D g+D+1
def freeBase (D g : Nat) := occurrenceBase D g+D^4*Len g

theorem completeAdvice_string {D g} (F : LCRAdvice.Family D g) (i : Fin (D^4)) (j : Fin (Len g)) :
    (completeAdvice F)[(encode i j).val]? = some (F i j).val := by
  unfold completeAdvice
  rw [List.getElem?_append_left (by simpa [stringWords] using (encode i j).isLt)]
  exact stringWords_read F i j

theorem completeAdvice_directory {D g} (F : LCRAdvice.Family D g) (c : Fin (D+1)) :
    (completeAdvice F)[stringBase D g+c.val]? = some (occOffset F c.val) := by
  unfold completeAdvice
  rw [List.getElem?_append_right (by simp [stringWords,stringBase])]
  rw [show stringBase D g+c.val-(stringWords F).length=c.val by simp [stringWords,stringBase]]
  unfold adviceWords
  rw [List.append_assoc]
  rw [List.getElem?_append_left (by simp [c.isLt])]
  rw [List.getElem?_ofFn]
  simp [c.isLt]

theorem completeAdvice_occurrence {D g} (F : LCRAdvice.Family D g) (c : Fin D)
    (j : Nat) (hj : j<(occList F c).length) :
    (completeAdvice F)[occurrenceBase D g+occOffset F c.val+j]? =
      ((occList F c)[j]?).map Fin.val := by
  unfold completeAdvice
  rw [List.getElem?_append_right (by simp [stringWords,occurrenceBase,stringBase]; omega)]
  have he : occurrenceBase D g+occOffset F c.val+j-(stringWords F).length =
      D+1+(occOffset F c.val+j) := by simp [occurrenceBase,stringBase,stringWords]; omega
  rw [he]
  unfold adviceWords
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  rw [show D+1+(occOffset F c.val+j)-(List.ofFn (fun i : Fin (D+1) => occOffset F i.val)).length=occOffset F c.val+j by simp]
  rw [List.getElem?_append_left (by simp [occFlat_length]; exact occIndex_lt F c j hj)]
  rw [List.getElem?_map,occFlat_read F c j hj]

theorem completeAdvice_free {D g} (F : LCRAdvice.Family D g) (x : Fin (2^(g/2))) :
    (completeAdvice F)[freeBase D g+x.val]? =
      some (((LCRAdvice.firstFree (BitVec.ofNat (g/2) x.val)).map Fin.val).getD (g/2)) := by
  unfold completeAdvice
  rw [List.getElem?_append_right (by simp [stringWords,freeBase,occurrenceBase,stringBase]; omega)]
  rw [show freeBase D g+x.val-(stringWords F).length=D+1+D^4*Len g+x.val by
    simp [freeBase,occurrenceBase,stringBase,stringWords]; omega]
  unfold adviceWords
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [show D+1+D^4*Len g+x.val-(List.ofFn (fun i : Fin (D+1) => occOffset F i.val)).length=
      D^4*Len g+x.val by simp;omega]
  rw [List.getElem?_append_right (by simp [occFlat_length])]
  rw [show D^4*Len g+x.val-((occFlat F).map Fin.val).length=x.val by simp [occFlat_length]]
  exact firstFreeTable_read g x

end LCRBridge
namespace LCRBridge
def minG (d : Nat) := max (6*d*(6*d)) (4*(2*LCRLayout.rounds d+1)+40)

theorem minG_large (d g : Nat) (hd : 0<d) (hg : minG d ≤ g) :
    0<g ∧ 2≤g ∧ 6*d*(6*d)≤g := by
  unfold minG at hg
  have hh := max_le_iff.mp hg
  omega

theorem adviceImage_size_bound (d g : Nat) (hd : 0<d) (hg : minG d ≤ g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) : (adviceImage F).size ≤ 35*2^g := by
  simp [adviceImage]
  exact completeAdvice_bound d g hd (minG_large d g hd hg).2.2 F

theorem native_address_bound (d g : Nat) (hd : 0<d) (hg : minG d ≤ g)
    (F : LCRAdvice.Family (2^(g/(6*d))) g) :
    3+2^g+(adviceImage F).size+4*(2*LCRLayout.rounds d+1)*2^g ≤ 2^(32*g) := by
  have h := adviceImage_size_bound d g hd hg F
  have hm := (max_le_iff.mp hg).2
  have hn : 0<(2:Nat)^g := by positivity
  have hm' : (4*(2*LCRLayout.rounds d+1)+40)*2^g ≤ g*2^g :=
    Nat.mul_le_mul_right _ hm
  have hg2 : g ≤ 2^g := by have := LCRAdvice.succ_le_two_pow g; omega
  calc
    _ ≤ (4*(2*LCRLayout.rounds d+1)+40)*2^g := by
      rw [Nat.add_mul]
      omega
    _ ≤ g*2^g := hm'
    _ ≤ 2^g*2^g := Nat.mul_le_mul_right _ hg2
    _ = 2^(g+g) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end LCRBridge

namespace LCRCode
open LCRNative
abbrev Data (R w : Nat) := (Fin R → BitVec w) × (BitVec w → BitVec w)
abbrev Reg (R : Nat) := Fin R

structure Prim (R : Nat) where
  op : Fin 11
  dst : Reg R
  x : Reg R
  y : Reg R
  arg : Nat

def Prim.instr {R : Nat} (p : Prim R) : Instr R :=
  (⟨p.op.val+1,by have := p.op.isLt; omega⟩,p.dst,p.x,p.y,p.arg)

def Prim.eval {R w : Nat} (p : Prim R) (d : Data R w) : Data R w :=
  let x := d.1 p.x
  let y := d.1 p.y
  let put := fun v => (Function.update d.1 p.dst v,d.2)
  match p.op.val with
  | 0 => put (BitVec.ofNat w p.arg)
  | 1 => put (d.2 x)
  | 2 => (d.1,Function.update d.2 x y)
  | 3 => put (x+y)
  | 4 => put (x-y)
  | 5 => put (BitVec.and x y)
  | 6 => put (BitVec.or x y)
  | 7 => put (BitVec.xor x y)
  | 8 => put (BitVec.not x)
  | 9 => put (BitVec.shiftLeft x y.toNat)
  | _ => put (BitVec.ushiftRight x y.toNat)

structure Cond (R : Nat) where
  lt : Bool
  x : Reg R
  y : Reg R

def Cond.test {R w : Nat} (c : Cond R) (d : Data R w) : Bool :=
  if c.lt then decide ((d.1 c.x).toNat < (d.1 c.y).toNat) else decide (d.1 c.x=d.1 c.y)
def Cond.instr {R} (c : Cond R) (target : Nat) : Instr R :=
  (if c.lt then 13 else 12,c.x,c.x,c.y,target)

def jump {R} (r : Reg R) (target : Nat) : Instr R := (14,r,r,r,target)

inductive Stmt (R : Nat) where
  | skip
  | atom (p : Prim R)
  | seq (a b : Stmt R)
  | branch (c : Cond R) (yes no : Stmt R)
  | loop (c : Cond R) (body : Stmt R)
deriving Inhabited

def size {R} : Stmt R → Nat
  | .skip => 0
  | .atom _ => 1
  | .seq a b => size a + size b
  | .branch _ yes no => size no + size yes + 2
  | .loop _ body => size body + 3

def compile {R} (dummy : Reg R) (base : Nat) : Stmt R → List (Instr R)
  | .skip => []
  | .atom p => [p.instr]
  | .seq a b => compile dummy base a ++ compile dummy (base+size a) b
  | .branch c yes no =>
      [c.instr (base+1+size no+1)] ++ compile dummy (base+1) no ++
      [jump dummy (base+size (.branch c yes no))] ++ compile dummy (base+1+size no+1) yes
  | .loop c body =>
      [c.instr (base+2),jump dummy (base+size (.loop c body))] ++
      compile dummy (base+2) body ++ [jump dummy base]

theorem compile_length {R} (dummy : Reg R) (base : Nat) (s : Stmt R) :
    (compile dummy base s).length = size s := by
  induction s generalizing base with
  | skip => rfl
  | atom p => rfl
  | seq a b ihA ihB => simp [compile,size,ihA,ihB]
  | branch c yes no ihY ihN => simp [compile,size,ihY,ihN]; omega
  | loop c body ih => simp [compile,size,ih]

inductive Eval {R w : Nat} : Stmt R → Data R w → Nat → Data R w → Prop
  | skip (d) : Eval .skip d 0 d
  | atom (p d) : Eval (.atom p) d 1 (p.eval d)
  | seq {a b d e f m n} : Eval a d m e → Eval b e n f → Eval (.seq a b) d (m+n) f
  | yes {c a b d e n} : c.test d=true → Eval a d n e → Eval (.branch c a b) d (1+n) e
  | no {c a b d e n} : c.test d=false → Eval b d n e → Eval (.branch c a b) d (1+n+1) e
  | done {c b d} : c.test d=false → Eval (.loop c b) d 2 d
  | more {c b d e f m n} : c.test d=true → Eval b d m e → Eval (.loop c b) e n f →
      Eval (.loop c b) d (1+m+1+n) f

def At {R} (code : Array (Instr R)) (base : Nat) (l : List (Instr R)) : Prop :=
  ∀ i : Nat, i<l.length → code[base+i]?=l[i]?

theorem At_append_left {R} {code : Array (Instr R)} {base : Nat} {a b : List (Instr R)}
    (h : At code base (a++b)) : At code base a := by
  intro i hi
  rw [h i (by simp; omega),List.getElem?_append_left hi]

theorem At_append_right {R} {code : Array (Instr R)} {base : Nat} {a b : List (Instr R)}
    (h : At code base (a++b)) : At code (base+a.length) b := by
  intro i hi
  rw [Nat.add_assoc,h (a.length+i) (by simp; omega),List.getElem?_append_right (by omega)]
  simp

theorem At_single {R} {code : Array (Instr R)} {base : Nat} {ins : Instr R}
    (h : At code base [ins]) : code[base]?=some ins := by
  simpa using h 0 (by simp)

theorem run_add {R w} (code : Array (Instr R)) (s : WordState R w) (a b : Nat) :
    wordRun code s (a+b)=wordRun code (wordRun code s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change wordStep code (wordRun code s (a+b)) = wordStep code (wordRun code (wordRun code s a) b)
    rw [ih]

theorem atom_step {R w} (code : Array (Instr R)) (base : Nat) (p : Prim R)
    (d : Data R w) (h : code[base]?=some p.instr) :
    wordStep code (base,d.1,d.2)=(base+1,(p.eval d).1,(p.eval d).2) := by
  rcases p with ⟨op,dst,x,y,arg⟩
  fin_cases op <;> simp [wordStep,h,Prim.instr,Prim.eval]

theorem cond_step {R w} (code : Array (Instr R)) (base target : Nat) (c : Cond R)
    (d : Data R w) (h : code[base]?=some (c.instr target)) :
    wordStep code (base,d.1,d.2)=(if c.test d then target else base+1,d.1,d.2) := by
  rcases c with ⟨lt,x,y⟩
  cases lt <;> simp [wordStep,h,Cond.instr,Cond.test]

theorem jump_step {R w} (code : Array (Instr R)) (base target : Nat) (r : Reg R)
    (d : Data R w) (h : code[base]?=some (jump r target)) :
    wordStep code (base,d.1,d.2)=(target,d.1,d.2) := by
  simp [wordStep,h,jump]

theorem eval_compile {R w} (dummy : Reg R) (code : Array (Instr R))
    {s : Stmt R} {d e : Data R w} {n : Nat} (h : Eval s d n e) :
    ∀ base, At code base (compile dummy base s) →
      wordRun code (base,d.1,d.2) n=(base+size s,e.1,e.2) := by
  induction h with
  | skip d => intro base ha; rfl
  | atom p d =>
    intro base ha
    exact atom_step code base p d (At_single ha)
  | @seq a b d e f m n ha hb ihA ihB =>
    intro base h
    have hA := At_append_left h
    have hB := At_append_right h
    rw [compile_length] at hB
    rw [run_add,ihA base hA,ihB _ hB]
    simp [size,Nat.add_assoc]
  | @yes c a b d e n hc he ih =>
    intro base h
    change At code base (([c.instr (base+1+size b+1)] ++ compile dummy (base+1) b ++
      [jump dummy (base+size (.branch c a b))]) ++ compile dummy (base+1+size b+1) a) at h
    have htest := At_single (At_append_left (At_append_left (At_append_left h)))
    have hA := At_append_right h
    simp only [List.length_append,List.length_singleton,compile_length] at hA
    have hA' : At code (base+1+size b+1) (compile dummy (base+1+size b+1) a) := by
      convert hA using 1 <;> omega
    rw [run_add]
    change wordRun code (wordStep code (base,d.1,d.2)) n = _
    rw [cond_step code base _ c d htest,hc,if_pos rfl,ih _ hA']
    simp [size]; omega
  | @no c a b d e n hc he ih =>
    intro base h
    change At code base (([c.instr (base+1+size b+1)] ++ compile dummy (base+1) b ++
      [jump dummy (base+size (.branch c a b))]) ++ compile dummy (base+1+size b+1) a) at h
    have htest := At_single (At_append_left (At_append_left (At_append_left h)))
    have hB := At_append_right (At_append_left (At_append_left h))
    simp only [List.length_singleton] at hB
    have hj := At_append_right (At_append_left h)
    simp only [List.length_append,List.length_singleton,compile_length] at hj
    have hj' : code[base+1+size b]?=some (jump dummy (base+size (.branch c a b))) := by
      simpa [Nat.add_assoc] using At_single hj
    rw [run_add,run_add]
    change wordStep code (wordRun code (wordStep code (base,d.1,d.2)) n) = _
    rw [cond_step code base _ c d htest,hc,if_neg (by decide),ih _ hB]
    exact jump_step code _ _ dummy e hj'
  | @done c b d hc =>
    intro base h
    have hhead := At_append_left (At_append_left h)
    have htest : code[base]?=some (c.instr (base+2)) := by simpa using hhead 0 (by simp)
    have hj : code[base+1]?=some (jump dummy (base+size (.loop c b))) := by simpa using hhead 1 (by simp)
    change wordStep code (wordStep code (base,d.1,d.2))=_
    rw [cond_step code base _ c d htest,hc,if_neg (by decide),jump_step code _ _ dummy d hj]
  | @more c b d e f m n hc hb hl ihB ihL =>
    intro base h
    have hhead := At_append_left (At_append_left h)
    have htest : code[base]?=some (c.instr (base+2)) := by simpa using hhead 0 (by simp)
    have hB := At_append_right (At_append_left h)
    simp only [List.length_cons,List.length_nil] at hB
    have hj := At_append_right h
    simp only [List.length_append,List.length_cons,List.length_nil,compile_length] at hj
    have hj' : code[base+2+size b]?=some (jump dummy base) := by
      simpa [Nat.add_assoc] using At_single hj
    rw [run_add,run_add,run_add]
    change wordRun code (wordStep code (wordRun code (wordStep code (base,d.1,d.2)) m)) n = _
    rw [cond_step code base _ c d htest,hc,if_pos rfl,ihB _ hB,jump_step code _ _ dummy e hj',ihL base h]

end LCRCode
namespace LCRCode
open LCRNative
def LiteralBound {R : Nat} (C : Nat) : Stmt R → Prop
  | .skip => True
  | .atom p => p.arg<C
  | .seq a b => LiteralBound C a ∧ LiteralBound C b
  | .branch _ a b => LiteralBound C a ∧ LiteralBound C b
  | .loop _ a => LiteralBound C a

def Legal {R} (C endAddr : Nat) (i : Instr R) : Prop :=
  i.2.2.2.2<C ∧ (12 ≤ i.1.val → i.2.2.2.2≤endAddr)

theorem legal_mono {R} {C a b : Nat} {i : Instr R} (h : Legal C a i) (hab : a≤b) :
    Legal C b i := ⟨h.1,fun hi => (h.2 hi).trans hab⟩

theorem compile_legal {R} (dummy : Reg R) (C : Nat) (s : Stmt R)
    (hl : LiteralBound C s) (base : Nat) (hb : base+size s<C) :
    ∀ i ∈ compile dummy base s, Legal C (base+size s) i := by
  induction s generalizing base with
  | skip => simp [compile]
  | atom p =>
    intro i hi
    simp only [compile,List.mem_singleton] at hi
    subst i
    have hp := p.op.isLt
    exact ⟨hl,fun h => by change 12 ≤ p.op.val+1 at h; omega⟩
  | seq a b ihA ihB =>
    intro i hi
    have htotal : base+size a+size b<C := by simpa [size,Nat.add_assoc] using hb
    simp only [compile,List.mem_append] at hi
    rcases hi with ha|hb'
    · exact legal_mono (ihA hl.1 base (by omega) i ha) (by simp [size] <;> omega)
    · exact legal_mono (ihB hl.2 (base+size a) htotal i hb') (by simp [size] <;> omega)
  | branch c a b ihA ihB =>
    intro i hi
    have htotal : base+size b+size a+2<C := by simpa [size,Nat.add_assoc] using hb
    simp only [compile,List.mem_append,List.mem_singleton] at hi
    rcases hi with ((hi|hi)|hi)|hi
    · subst i
      cases c with
      | mk lt x y => cases lt <;> simp [Cond.instr,Legal,size] <;> omega
    · exact legal_mono (ihB hl.2 (base+1) (by omega) i hi) (by simp [size] <;> omega)
    · subst i
      simp [jump,Legal,hb]
    · exact legal_mono (ihA hl.1 (base+1+size b+1) (by omega) i hi) (by simp [size] <;> omega)
  | loop c b ih =>
    intro i hi
    have htotal : base+size b+3<C := by simpa [size,Nat.add_assoc] using hb
    simp only [compile,List.mem_append,List.mem_cons,List.mem_nil_iff,false_or,or_false] at hi
    rcases hi with ((hi|hi)|hi)|hi
    · subst i
      cases c with
      | mk lt x y => cases lt <;> simp [Cond.instr,Legal,size] <;> omega
    · subst i
      simp [jump,Legal,hb]
    · exact legal_mono (ih hl (base+2) (by omega) i hi) (by simp [size] <;> omega)
    · subst i
      simp [jump,Legal,size]; omega

def program {R} (dummy : Reg R) (s : Stmt R) : Array (Instr R) :=
  (compile dummy 0 s).toArray

theorem program_size {R} (dummy : Reg R) (s : Stmt R) :
    (program dummy s).size=size s := by simp [program,compile_length]

theorem program_legal {R} (dummy : Reg R) (s : Stmt R) (C : Nat)
    (hl : LiteralBound C s) (hc : size s<C) :
    ∀ i ∈ (program dummy s).toList, Legal C (program dummy s).size i := by
  rw [program_size]
  intro i hi
  have h := compile_legal dummy C s hl 0 (by simpa using hc) i (by simpa [program] using hi)
  simpa using h

theorem program_run {R w} (dummy : Reg R) {s : Stmt R} {d e : Data R w} {k : Nat}
    (h : Eval s d k e) :
    wordRun (program dummy s) (0,d.1,d.2) k=((program dummy s).size,e.1,e.2) := by
  rw [program_size]
  simpa using eval_compile dummy (program dummy s) h 0
    (fun i hi => by simp [program])

-- Concatenations of fixed syntax only, no data-dependent generation.
def seqList {R} : List (Stmt R) → Stmt R
  | [] => .skip
  | s::ss => .seq s (seqList ss)
def literal {R} (dst : Reg R) (v : Nat) : Stmt R := .atom ⟨0,dst,dst,dst,v⟩
def load {R} (dst addr : Reg R) : Stmt R := .atom ⟨1,dst,addr,addr,0⟩
def store {R} (addr value : Reg R) : Stmt R := .atom ⟨2,addr,addr,value,0⟩
def add {R} (dst x y : Reg R) : Stmt R := .atom ⟨3,dst,x,y,0⟩
def sub {R} (dst x y : Reg R) : Stmt R := .atom ⟨4,dst,x,y,0⟩
def band {R} (dst x y : Reg R) : Stmt R := .atom ⟨5,dst,x,y,0⟩
def bor {R} (dst x y : Reg R) : Stmt R := .atom ⟨6,dst,x,y,0⟩
def bxor {R} (dst x y : Reg R) : Stmt R := .atom ⟨7,dst,x,y,0⟩
def bnot {R} (dst x : Reg R) : Stmt R := .atom ⟨8,dst,x,x,0⟩
def shl {R} (dst x y : Reg R) : Stmt R := .atom ⟨9,dst,x,y,0⟩
def shr {R} (dst x y : Reg R) : Stmt R := .atom ⟨10,dst,x,y,0⟩

theorem eval_literal {R w} (r : Reg R) (v : Nat) (d : Data R w) :
    Eval (literal r v) d 1 (Function.update d.1 r (BitVec.ofNat w v),d.2) :=
  Eval.atom _ _
theorem eval_load {R w} (r a : Reg R) (d : Data R w) :
    Eval (load r a) d 1 (Function.update d.1 r (d.2 (d.1 a)),d.2) :=
  Eval.atom _ _
theorem eval_store {R w} (a r : Reg R) (d : Data R w) :
    Eval (store a r) d 1 (d.1,Function.update d.2 (d.1 a) (d.1 r)) :=
  Eval.atom _ _
theorem eval_add {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (add dst x y) d 1 (Function.update d.1 dst (d.1 x+d.1 y),d.2) :=
  Eval.atom _ _
theorem eval_sub {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (sub dst x y) d 1 (Function.update d.1 dst (d.1 x-d.1 y),d.2) :=
  Eval.atom _ _
theorem eval_band {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (band dst x y) d 1 (Function.update d.1 dst (BitVec.and (d.1 x) (d.1 y)),d.2) :=
  Eval.atom _ _
theorem eval_bor {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (bor dst x y) d 1 (Function.update d.1 dst (BitVec.or (d.1 x) (d.1 y)),d.2) :=
  Eval.atom _ _
theorem eval_bxor {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (bxor dst x y) d 1 (Function.update d.1 dst (BitVec.xor (d.1 x) (d.1 y)),d.2) :=
  Eval.atom _ _
theorem eval_bnot {R w} (dst x : Reg R) (d : Data R w) :
    Eval (bnot dst x) d 1 (Function.update d.1 dst (BitVec.not (d.1 x)),d.2) :=
  Eval.atom _ _
theorem eval_shl {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (shl dst x y) d 1 (Function.update d.1 dst (BitVec.shiftLeft (d.1 x) (d.1 y).toNat),d.2) :=
  Eval.atom _ _
theorem eval_shr {R w} (dst x y : Reg R) (d : Data R w) :
    Eval (shr dst x y) d 1 (Function.update d.1 dst (BitVec.ushiftRight (d.1 x) (d.1 y).toNat),d.2) :=
  Eval.atom _ _

-- Iterate a fixed AST operation a structural constant number of times (no native multiplication).
def repeatStmt {R} (s : Stmt R) : Nat → Stmt R
  | 0 => .skip
  | n+1 => .seq s (repeatStmt s n)

theorem repeat_size {R} (s : Stmt R) (n : Nat) :
    size (repeatStmt s n)=n*size s := by
  induction n with
  | zero => simp [repeatStmt,size]
  | succ n ih => simp [repeatStmt,size,ih,Nat.succ_mul,Nat.add_comm]

-- Exact bounded-loop certificate from a concrete indexed data trace.
theorem eval_loop_iter {R w} (c : Cond R) (b : Stmt R) (T cost : Nat)
    (st : Nat → Data R w)
    (hguard : ∀ i<T,c.test (st i)=true)
    (hbody : ∀ i<T,Eval b (st i) cost (st (i+1)))
    (hstop : c.test (st T)=false) :
    Eval (.loop c b) (st 0) ((cost+2)*T+2) (st T) := by
  induction T generalizing st with
  | zero => exact Eval.done hstop
  | succ T ih =>
    have h := ih (fun i => st (i+1)) (fun i hi => hguard _ (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using hbody (i+1) (by omega)) (by simpa [Nat.add_comm] using hstop)
    have he := Eval.more (hguard 0 (by omega)) (hbody 0 (by omega)) h
    convert he using 1 <;> simp [Nat.mul_succ] <;> omega

end LCRCode
namespace LCRCode
open LCRNative

def regWrite {R w} (d : Data R w) (r : Reg R) (v : BitVec w) : Data R w :=
  (Function.update d.1 r v,d.2)
def loadData {R w} (d : Data R w) (dst addr : Reg R) := regWrite d dst (d.2 (d.1 addr))
def storeData {R w} (d : Data R w) (addr value : Reg R) : Data R w :=
  (d.1,Function.update d.2 (d.1 addr) (d.1 value))
def addData {R w} (d : Data R w) (dst x y : Reg R) := regWrite d dst (d.1 x+d.1 y)

def fillBody {R} (ptr val one : Reg R) : Stmt R :=
  .seq (store ptr val) (add ptr ptr one)
def fillData {R w} (d : Data R w) (ptr val one : Reg R) :=
  addData (storeData d ptr val) ptr ptr one

theorem fill_body_eval {R w} (ptr val one : Reg R) (d : Data R w) :
    Eval (fillBody ptr val one) d 2 (fillData d ptr val one) :=
  Eval.seq (eval_store ptr val d) (eval_add ptr ptr one _)

def fill {R} (ptr endReg val one : Reg R) : Stmt R :=
  .loop ⟨true,ptr,endReg⟩ (fillBody ptr val one)

theorem fill_eval {R w} (ptr endReg val one : Reg R) (d : Data R w) (T : Nat)
    (st : Nat → Data R w) (h0 : st 0=d)
    (hs : ∀ i<T,st (i+1)=fillData (st i) ptr val one)
    (hg : ∀ i<T,((st i).1 ptr).toNat < ((st i).1 endReg).toNat)
    (ht : ((st T).1 endReg).toNat ≤ ((st T).1 ptr).toNat) :
    Eval (fill ptr endReg val one) d (4*T+2) (st T) := by
  rw [← h0]
  apply eval_loop_iter (c:=⟨true,ptr,endReg⟩) (b:=fillBody ptr val one) (cost:=2)
  · intro i hi; simp [Cond.test,hg i hi]
  · intro i hi; rw [hs i hi]; exact fill_body_eval ptr val one (st i)
  · simp [Cond.test,not_lt.mpr ht]

def copyBody {R} (src dst one tmp : Reg R) : Stmt R :=
  .seq (load tmp src) (.seq (store dst tmp) (.seq (add src src one) (add dst dst one)))
def copyData {R w} (d : Data R w) (src dst one tmp : Reg R) : Data R w :=
  addData (addData (storeData (loadData d tmp src) dst tmp) src src one) dst dst one

theorem copy_body_eval {R w} (src dst one tmp : Reg R) (d : Data R w) :
    Eval (copyBody src dst one tmp) d 4 (copyData d src dst one tmp) :=
  Eval.seq (eval_load tmp src d) (Eval.seq (eval_store dst tmp _) (Eval.seq (eval_add src src one _) (eval_add dst dst one _)))

def copy {R} (src endReg dst one tmp : Reg R) : Stmt R :=
  .loop ⟨true,src,endReg⟩ (copyBody src dst one tmp)

theorem copy_eval {R w} (src endReg dst one tmp : Reg R) (d : Data R w) (T : Nat)
    (st : Nat → Data R w) (h0 : st 0=d)
    (hs : ∀ i<T,st (i+1)=copyData (st i) src dst one tmp)
    (hg : ∀ i<T,((st i).1 src).toNat < ((st i).1 endReg).toNat)
    (ht : ((st T).1 endReg).toNat ≤ ((st T).1 src).toNat) :
    Eval (copy src endReg dst one tmp) d (6*T+2) (st T) := by
  rw [← h0]
  apply eval_loop_iter (c:=⟨true,src,endReg⟩) (b:=copyBody src dst one tmp) (cost:=4)
  · intro i hi; simp [Cond.test,hg i hi]
  · intro i hi; rw [hs i hi]; exact copy_body_eval src dst one tmp (st i)
  · simp [Cond.test,not_lt.mpr ht]

def emitOne {R} (ptr one val : Reg R) := fillBody ptr val one
def emitFour {R} (ptr one a b c d : Reg R) : Stmt R :=
  .seq (emitOne ptr one a) (.seq (emitOne ptr one b) (.seq (emitOne ptr one c) (store ptr d)))
def emitData {R w} (st : Data R w) (ptr one a b c d : Reg R) : Data R w :=
  storeData (fillData (fillData (fillData st ptr a one) ptr b one) ptr c one) ptr d

theorem emit_four_eval {R w} (ptr one a b c d : Reg R) (st : Data R w) :
    Eval (emitFour ptr one a b c d) st 7 (emitData st ptr one a b c d) :=
  Eval.seq (fill_body_eval ptr a one _) (Eval.seq (fill_body_eval ptr b one _)
    (Eval.seq (fill_body_eval ptr c one _) (eval_store ptr d _)))

-- A scan reads one consecutive word, executes a fixed body, then advances.
def scanBody {R} (ptr one tmp : Reg R) (body : Stmt R) : Stmt R :=
  .seq (load tmp ptr) (.seq body (add ptr ptr one))
def scan {R} (ptr endReg one tmp : Reg R) (body : Stmt R) : Stmt R :=
  .loop ⟨true,ptr,endReg⟩ (scanBody ptr one tmp body)

theorem scan_body_eval {R w} (ptr one tmp : Reg R) (body : Stmt R)
    (d e : Data R w) (cost : Nat) (h : Eval body (loadData d tmp ptr) cost e) :
    Eval (scanBody ptr one tmp body) d (cost+2) (addData e ptr ptr one) := by
  have he := Eval.seq (eval_load tmp ptr d) (Eval.seq h (eval_add ptr ptr one e))
  have hh : 1+(cost+1)=cost+2 := by omega
  rw [hh] at he
  exact he

theorem scan_eval {R w} (ptr endReg one tmp : Reg R) (body : Stmt R)
    (T cost : Nat) (st mid : Nat → Data R w)
    (hb : ∀ i<T,Eval body (loadData (st i) tmp ptr) cost (mid i))
    (hs : ∀ i<T,st (i+1)=addData (mid i) ptr ptr one)
    (hg : ∀ i<T,((st i).1 ptr).toNat<((st i).1 endReg).toNat)
    (ht : ((st T).1 endReg).toNat≤((st T).1 ptr).toNat) :
    Eval (scan ptr endReg one tmp body) (st 0) ((cost+4)*T+2) (st T) := by
  have h := eval_loop_iter (c:=⟨true,ptr,endReg⟩) (b:=scanBody ptr one tmp body) T (cost+2) st
    (fun i hi => by simp [Cond.test,hg i hi])
    (fun i hi => by rw [hs i hi]; exact scan_body_eval ptr one tmp body _ _ cost (hb i hi))
    (by simp [Cond.test,not_lt.mpr ht])
  exact h

theorem eval_repeat {R w} (s : Stmt R) (T cost : Nat) (st : Nat → Data R w)
    (hs : ∀ i<T,Eval s (st i) cost (st (i+1))) :
    Eval (repeatStmt s T) (st 0) (T*cost) (st T) := by
  induction T generalizing st with
  | zero => simpa [repeatStmt] using Eval.skip (st 0)
  | succ T ih =>
    have h := ih (fun i => st (i+1)) (fun i hi => hs (i+1) (by omega))
    simpa [repeatStmt,Nat.succ_mul,Nat.add_comm] using Eval.seq (hs 0 (by omega)) h

def mulConst {R} (dst src : Reg R) (N : Nat) : Stmt R :=
  .seq (literal dst 0) (repeatStmt (add dst dst src) N)

theorem mul_const_eval {R w} (dst src : Reg R) (N : Nat) (d : Data R w)
    (st : Nat → Data R w) (h0 : st 0=regWrite d dst 0)
    (hs : ∀ i<N,st (i+1)=addData (st i) dst dst src) :
    Eval (mulConst dst src N) d (N+1) (st N) := by
  have h := eval_repeat (add dst dst src) N 1 st (fun i hi => by rw [hs i hi]; exact eval_add dst dst src _)
  rw [h0] at h
  simpa [mulConst,Nat.add_comm] using Eval.seq (eval_literal dst 0 d) h

end LCRCode
namespace LCRCode
open LCRNative
open scoped BigOperators
theorem eval_loop_costs {R w} (c : Cond R) (b : Stmt R) (T : Nat)
    (cost : Nat → Nat) (st : Nat → Data R w)
    (hguard : ∀ i<T,c.test (st i)=true)
    (hbody : ∀ i<T,Eval b (st i) (cost i) (st (i+1)))
    (hstop : c.test (st T)=false) :
    Eval (.loop c b) (st 0) ((∑ i ∈ Finset.range T,cost i)+2*T+2) (st T) := by
  induction T generalizing cost st with
  | zero => simpa using Eval.done hstop
  | succ T ih =>
    have h := ih (fun i => cost (i+1)) (fun i => st (i+1))
      (fun i hi => hguard _ (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using hbody (i+1) (by omega))
      (by simpa [Nat.add_comm] using hstop)
    have he := Eval.more (hguard 0 (by omega)) (hbody 0 (by omega)) h
    rw [Finset.sum_range_succ']
    have hh : 1+cost 0+1+((∑ i ∈ Finset.range T,cost (i+1))+2*T+2) =
      (∑ i ∈ Finset.range T,cost (i+1))+cost 0+2*(T+1)+2 := by omega
    simpa only [hh] using he

theorem mul_const_closed {R w} (dst src : Reg R) (N : Nat) (d : Data R w)
    (hne : src≠dst) :
    Eval (mulConst dst src N) d (N+1) (regWrite d dst (BitVec.ofNat w N * d.1 src)) := by
  let st (i : Nat) := regWrite d dst (BitVec.ofNat w i * d.1 src)
  have h0 : st 0 = regWrite d dst 0 := by
    simp [st,BitVec.zero_mul]
  have hs : ∀ i<N,st (i+1)=addData (st i) dst dst src := by
    intro i hi
    have h : BitVec.ofNat w (i+1) * d.1 src = BitVec.ofNat w i * d.1 src + d.1 src := by
      rw [BitVec.ofNat_add,BitVec.add_mul]
      simp [BitVec.one_mul]
    simp [st,addData,regWrite,Function.update_of_ne hne,h]
  exact mul_const_eval dst src N d st h0 hs

-- A variable-cost streaming scan: every body invocation may branch or loop.
theorem scan_eval_costs {R w} (ptr endReg one tmp : Reg R) (body : Stmt R)
    (T : Nat) (cost : Nat → Nat) (st mid : Nat → Data R w)
    (hb : ∀ i<T,Eval body (loadData (st i) tmp ptr) (cost i) (mid i))
    (hs : ∀ i<T,st (i+1)=addData (mid i) ptr ptr one)
    (hg : ∀ i<T,((st i).1 ptr).toNat<((st i).1 endReg).toNat)
    (ht : ((st T).1 endReg).toNat≤((st T).1 ptr).toNat) :
    Eval (scan ptr endReg one tmp body) (st 0) ((∑ i ∈ Finset.range T,cost i)+4*T+2) (st T) := by
  have h := eval_loop_costs (c:=⟨true,ptr,endReg⟩) (b:=scanBody ptr one tmp body) T (fun i => cost i+2) st
    (fun i hi => by simp [Cond.test,hg i hi])
    (fun i hi => by rw [hs i hi]; exact scan_body_eval ptr one tmp body _ _ (cost i) (hb i hi))
    (by simp [Cond.test,not_lt.mpr ht])
  have heq : (∑ i ∈ Finset.range T,(cost i+2))+2*T+2 =
      (∑ i ∈ Finset.range T,cost i)+4*T+2 := by
    simp [Finset.sum_add_distrib]; omega
  rwa [heq] at h

end LCRCode


/- Paper §A.7 p.105, paper.tex lines 7973–8022. Source strategy: residue-string lookup, counter increments and occurrence lists on newly saturated colors. OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 lean/LICENSE 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64; actual inspected GridWiringNetwork.lean c67720db8961fde7986b245c540224f329bb5cbe railPin/source_read/network_eval and RAMTranscript.lean a1a07cdde3d589f9b45ac200b695fdfeaa2c416e localRecords/Validator/validators_iff. Prior verified blob inspection; semantic typed address maps and local-to-global correspondence inspire proof organization only. No imported external proofs/code. -/
namespace LCRMachine

abbrev Key (M : Nat) := Fin 8 × Fin M
def address {M} (base : Nat) (k : Key M) := base+k.1.val*M+k.2.val

theorem address_lt {M} (base : Nat) (k : Key M) : address base k < base+8*M := by
  have h := k.2.isLt
  have h' := Nat.mul_le_mul_right M (show k.1.val+1≤8 by have := k.1.isLt; omega)
  rw [Nat.add_mul,Nat.one_mul] at h'
  unfold address
  omega

theorem address_inj {M} (base : Nat) : Function.Injective (@address M base) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hs : s.val*M+i.val=t.val*M+j.val := by simp only [address] at h; omega
  have hi := i.isLt; have hj := j.isLt
  have hst : s=t := by
    apply Fin.ext
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hmul := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at hmul
      omega
    · have hmul := Nat.mul_le_mul_right M hgt
      rw [Nat.succ_mul] at hmul
      omega
  subst t
  have hij : i=j := Fin.ext (by omega)
  subst j
  rfl

def wordAddr {M w} (base : Nat) (k : Key M) := BitVec.ofNat w (address base k)
theorem wordAddr_inj {M w} (base : Nat) (h : base+8*M≤2^w) :
    Function.Injective (@wordAddr M w base) := by
  intro a b hab
  apply address_inj base
  have hh := congrArg BitVec.toNat hab
  unfold wordAddr at hh
  rw [LCRNative.ofNat_toNat_lt ((address_lt base a).trans_le h),
      LCRNative.ofNat_toNat_lt ((address_lt base b).trans_le h)] at hh
  exact hh

def read {M w} (base : Nat) (m : BitVec w → BitVec w) (k : Key M) :=
  m (wordAddr base k)
def write {M w} (base : Nat) (m : BitVec w → BitVec w) (k : Key M) (v : BitVec w) :=
  Function.update m (wordAddr base k) v

theorem read_write {M w} (base : Nat) (m : BitVec w → BitVec w) (k j : Key M)
    (v : BitVec w) (h : base+8*M≤2^w) :
    read base (write base m k v) j = if j=k then v else read base m j := by
  by_cases hj : j=k
  · subst j; simp [read,write]
  · simp [read,write,Function.update_of_ne (fun e => hj (wordAddr_inj base h e)),hj]

def bankCounter {M} (i : Fin M) : Key M := (0,i)
def bankMask {M} (i : Fin M) : Key M := (1,i)
def bankString {M} (i : Fin M) : Key M := (2,i)
def bankDirectory {M} (i : Fin M) : Key M := (3,i)
def bankOccurrence {M} (i : Fin M) : Key M := (4,i)
def bankEndpoint {M} (i : Fin M) : Key M := (5,i)
def bankColor {M} (i : Fin M) : Key M := (6,i)
def bankRank {M} (i : Fin M) : Key M := (7,i)

def flat {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A*B) :=
  ⟨a.val*B+b.val, by
    have h := Nat.mul_le_mul_right B (show a.val+1≤A by have := a.isLt; omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have := b.isLt
    omega⟩

theorem flat_inj {A B : Nat} : Function.Injective
    (fun ab : Fin A × Fin B => flat ab.1 ab.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have h : a.val*B+b.val=c.val*B+d.val := congrArg Fin.val eq
  have ha : a=c := by
    apply Fin.ext
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hh := Nat.mul_le_mul_right B hlt
      rw [Nat.succ_mul] at hh
      have := b.isLt
      omega
    · have hh := Nat.mul_le_mul_right B hgt
      rw [Nat.succ_mul] at hh
      have := d.isLt
      omega
  subst c
  have hb : b=d := Fin.ext (by omega)
  subst d
  rfl

def extend {n M} (h : n≤M) (i : Fin n) : Fin M := ⟨i.val,i.isLt.trans_le h⟩
theorem extend_inj {n M} (h : n≤M) : Function.Injective (extend h) := by
  intro i j he; exact Fin.ext (congrArg (fun x : Fin M => x.val) he)

def sideFin (s : Bool) : Fin 2 := ⟨s.toNat,by cases s <;> decide⟩
theorem sideFin_inj : Function.Injective sideFin := by decide

def triple {B D} (s : Bool) (b : Fin B) (c : Fin D) : Fin ((2*B)*D) :=
  flat (flat (sideFin s) b) c
theorem triple_inj {B D} :
    Function.Injective (fun p : Bool × Fin B × Fin D => triple p.1 p.2.1 p.2.2) := by
  rintro ⟨s,b,c⟩ ⟨t,d,e⟩ h
  have h1 : (flat (sideFin s) b,c) = (flat (sideFin t) d,e) := @flat_inj (2*B) D _ _ h
  have h2 : (sideFin s,b) = (sideFin t,d) := @flat_inj 2 B _ _ (congrArg Prod.fst h1)
  have hs := sideFin_inj (congrArg Prod.fst h2)
  have hb := congrArg Prod.snd h2
  have hc := congrArg Prod.snd h1
  cases hs; cases hb; cases hc; rfl

def countKey {B D M} (h : (2*B)*D≤M) (s : Bool) (b : Fin B) (c : Fin D) :=
  bankCounter (extend h (triple s b c))

theorem countKey_eq {B D M} (h : (2*B)*D≤M)
    (s t : Bool) (b j : Fin B) (c k : Fin D) :
    countKey h s b c = countKey h t j k ↔ s=t ∧ b=j ∧ c=k := by
  constructor
  · intro he
    have he' : (s,b,c)=(t,j,k) := @triple_inj B D _ _ (@extend_inj ((2*B)*D) M h _ _ (congrArg Prod.snd he))
    exact ⟨congrArg Prod.fst he',congrArg (fun x => x.2.1) he',congrArg (fun x => x.2.2) he'⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl


namespace Counter
open LCRGreedy
variable {E : Type} [DecidableEq E] [Fintype E] {D B M w : Nat}
def CountRep (base : Nat) (H : (2*B)*D≤M) (m : BitVec w → BitVec w)
    (pos : Ends E) (st : State E D) : Prop :=
  ∀ s (b : Fin B) c, (read base m (countKey H s b c)).toNat=count pos st s b.val c

def updateCounters (base : Nat) (H : (2*B)*D≤M)
    (m : BitVec w → BitVec w) (b₀ b₁ : Fin B) (c : Fin D) :=
  let k₀ := countKey H false b₀ c
  let k₁ := countKey H true b₁ c
  write base (write base m k₀ (read base m k₀+1)) k₁ (read base m k₁+1)

theorem counter_update (base : Nat) (H : (2*B)*D≤M)
    (m : BitVec w → BitVec w) (pos : Ends E) (st : State E D) (e : E) (c : Fin D)
    (b₀ b₁ : Fin B) (hb₀ : b₀.val=block D pos false e) (hb₁ : b₁.val=block D pos true e)
    (hmem : base+8*M≤2^w) (hcap : cap D<2^w) (hpos : 0<D)
    (hv : Valid pos st) (he : e∉st.done) (hav : available pos st e c=true)
    (rep : CountRep base H m pos st) :
    CountRep base H (updateCounters base H m b₀ b₁ c) pos (advance pos st e c) := by
  intro s b k
  have ha := of_decide_eq_true hav
  rw [count_advance pos st e c he]
  unfold updateCounters
  rw [read_write _ _ _ _ _ hmem,read_write _ _ _ _ _ hmem]
  simp only [countKey_eq]
  have hword : 1 < 2^w := by
    have hh : 0<D^5 := pow_pos hpos _
    unfold cap at hcap
    omega
  have add_read (s : Bool) (b : Fin B) (hb : b.val=block D pos s e) :
      (read base m (countKey H s b c)+1).toNat = count pos st s b.val c+1 := by
    rw [BitVec.toNat_add,rep]
    have hlt : count pos st s b.val c < cap D := by rw [hb]; exact ha s
    change (count pos st s b.val c+(BitVec.ofNat w 1).toNat)%2^w=_
    rw [LCRNative.ofNat_toNat_lt hword,Nat.mod_eq_of_lt (by omega)]
  cases s <;> simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,if_false]
  · by_cases hb : b=b₀ <;> by_cases hk : k=c
    · subst b; subst k; simp [hb₀]
      simpa [hb₀] using add_read false b₀ hb₀
    · have hn : c≠k := Ne.symm hk
      simp [hk,hn]
      exact rep _ _ _
    · have hn : block D pos false e≠b.val := by intro ee; apply hb; exact Fin.ext (ee.symm.trans hb₀.symm)
      simp [hb,hn]
      exact rep _ _ _
    · have hn : c≠k := Ne.symm hk
      simp [hk,hn]
      exact rep _ _ _
  · by_cases hb : b=b₁ <;> by_cases hk : k=c
    · subst b; subst k; simp [hb₁]
      simpa [hb₁] using add_read true b₁ hb₁
    · have hn : c≠k := Ne.symm hk
      simp [hk,hn]
      exact rep _ _ _
    · have hn : block D pos true e≠b.val := by intro ee; apply hb; exact Fin.ext (ee.symm.trans hb₁.symm)
      simp [hb,hn]
      exact rep _ _ _
    · have hn : c≠k := Ne.symm hk
      simp [hk,hn]
      exact rep _ _ _
end Counter

def modifyCode {R} (op : Fin 15) (addr temp value : Fin R) : List (LCRNative.Instr R) :=
  [(2,temp,addr,addr,0),(op,temp,temp,value,0),(3,addr,addr,temp,0)]
def modifyAt {R} (code : Array (LCRNative.Instr R)) (base : Nat)
    (op : Fin 15) (addr temp value : Fin R) :=
  ∀ i : Fin 3, code[base+i.val]? = (modifyCode op addr temp value)[i.val]?

theorem inc_run {R w} (code : Array (LCRNative.Instr R)) (base : Nat)
    (addr temp value : Fin R) (r : Fin R → BitVec w) (m : BitVec w → BitVec w)
    (h : modifyAt code base 4 addr temp value) (ha : addr≠temp) (hv : value≠temp) :
    LCRNative.wordRun code (base,r,m) 3 =
      (base+3,Function.update r temp (m (r addr)+r value),
        Function.update m (r addr) (m (r addr)+r value)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [modifyCode] at h0 h1 h2
  change LCRNative.wordStep code (LCRNative.wordStep code (LCRNative.wordStep code (base,r,m))) = _
  simp [LCRNative.wordStep,h0,h1,h2,ha,hv,Nat.add_assoc]

theorem maskOr_run {R w} (code : Array (LCRNative.Instr R)) (base : Nat)
    (addr temp value : Fin R) (r : Fin R → BitVec w) (m : BitVec w → BitVec w)
    (h : modifyAt code base 7 addr temp value) (ha : addr≠temp) (hv : value≠temp) :
    LCRNative.wordRun code (base,r,m) 3 =
      (base+3,Function.update r temp (m (r addr) ||| r value),
        Function.update m (r addr) (m (r addr) ||| r value)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [modifyCode] at h0 h1 h2
  change LCRNative.wordStep code (LCRNative.wordStep code (LCRNative.wordStep code (base,r,m))) = _
  simp [LCRNative.wordStep,h0,h1,h2,ha,hv,Nat.add_assoc]

theorem mask_or_bit {w} (m a : BitVec w) (i : Nat) :
    (m ||| a).getLsbD i = (m.getLsbD i || a.getLsbD i) := by
  exact BitVec.getLsbD_or

end LCRMachine
namespace LCRMachine

def setBitAt {M w} (base : Nat) (m : BitVec w → BitVec w) (o : Key M × Fin w) :=
  write base m o.1 (read base m o.1 ||| BitVec.ofNat w (2^o.2.val))
theorem setBitAt_read {M w} (base : Nat) (h : base+8*M≤2^w)
    (m : BitVec w → BitVec w) (o : Key M × Fin w) (k : Key M) (i : Fin w) :
    (read base (setBitAt base m o) k).getLsbD i.val =
      ((read base m k).getLsbD i.val || decide ((k,i)=o)) := by
  unfold setBitAt
  rw [read_write _ _ _ _ _ h]
  by_cases hk : k=o.1
  · rw [if_pos hk,BitVec.getLsbD_or]
    rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
    rcases o with ⟨j,u⟩
    subst k
    simp [i.isLt,Fin.ext_iff,eq_comm]
  · rw [if_neg hk]
    have hn : (k,i)≠o := fun e => hk (congrArg Prod.fst e)
    simp [hn]

def setBits {M w} (base : Nat) (m : BitVec w → BitVec w)
    (os : List (Key M × Fin w)) :=
  os.foldl (setBitAt base) m

theorem setBits_read {M w} (base : Nat) (h : base+8*M≤2^w)
    (m : BitVec w → BitVec w) (os : List (Key M × Fin w)) (k : Key M) (i : Fin w) :
    (read base (setBits base m os) k).getLsbD i.val =
      ((read base m k).getLsbD i.val || decide ((k,i)∈os)) := by
  induction os generalizing m with
  | nil => simp [setBits]
  | cons o os ih =>
    change (read base (setBits base (setBitAt base m o) os) k).getLsbD i.val = _
    rw [ih,setBitAt_read base h]
    simp [Bool.or_assoc]

end LCRMachine
namespace LCRMachine
open LCRGreedy
def maskKey {B D M} (H : (2*B)*D^4≤M) (s : Bool) (b : Fin B) (u : Fin (D^4)) :=
  bankMask (extend H (triple s b u))
theorem maskKey_eq {B D M} (H : (2*B)*D^4≤M)
    (s t : Bool) (b j : Fin B) (u v : Fin (D^4)) :
    maskKey H s b u = maskKey H t j v ↔ s=t ∧ b=j ∧ u=v := by
  constructor
  · intro he
    have he' : (s,b,u)=(t,j,v) := @triple_inj B (D^4) _ _ (@extend_inj ((2*B)*D^4) M H _ _ (congrArg Prod.snd he))
    exact ⟨congrArg Prod.fst he',congrArg (fun x => x.2.1) he',congrArg (fun x => x.2.2) he'⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

def occWrites {B D M w} (H : (2*B)*D^4≤M)
    (strings : Fin (D^4) → List (Fin D)) (hw : ∀ u, (strings u).length≤w)
    (s : Bool) (b : Fin B) (os : List (Occ strings)) : List (Key M × Fin w) :=
  os.map (fun o => (maskKey H s b o.1,extend (hw o.1) o.2))

theorem occWrites_mem {B D M w} (H : (2*B)*D^4≤M)
    (strings : Fin (D^4) → List (Fin D)) (hw : ∀ u, (strings u).length≤w)
    (s t : Bool) (b j : Fin B) (os : List (Occ strings))
    (u : Fin (D^4)) (i : Fin (strings u).length) :
    (maskKey H t j u,extend (hw u) i) ∈ occWrites H strings hw s b os ↔
      t=s ∧ j=b ∧ (⟨u,i⟩ : Occ strings)∈os := by
  constructor
  · intro hm
    obtain ⟨⟨v,a⟩,ha,he⟩ := List.mem_map.mp hm
    have he₁ := (maskKey_eq H s t b j v u).mp (congrArg Prod.fst he)
    obtain ⟨rfl,rfl,rfl⟩ := he₁
    have ee : a=i := extend_inj (hw _) (congrArg Prod.snd he)
    subst a
    exact ⟨rfl,rfl,ha⟩
  · rintro ⟨rfl,rfl,hi⟩
    exact List.mem_map.mpr ⟨⟨u,i⟩,hi,rfl⟩

theorem threshold_write {B D M w} (H : (2*B)*D^4≤M) (base : Nat) (hmem : base+8*M≤2^w)
    (strings : Fin (D^4) → List (Fin D)) (hw : ∀ u, (strings u).length≤w)
    (s t : Bool) (b j : Fin B) (c : Fin D)
    (m : BitVec w → BitVec w) (u : Fin (D^4)) (i : Fin (strings u).length)
    (os : List (Occ strings)) (hos : ∀ o, o∈os ↔ occColor strings o=c) :
    (read base (setBits base m (occWrites H strings hw s b os)) (maskKey H t j u)).getLsbD i.val =
      ((read base m (maskKey H t j u)).getLsbD i.val ||
        decide (t=s ∧ j=b ∧ (strings u)[i.val]=c)) := by
  change (read base (setBits base m (occWrites H strings hw s b os)) (maskKey H t j u)).getLsbD (extend (hw u) i).val = _
  rw [setBits_read base hmem]
  have hiff := occWrites_mem H strings hw s t b j os u i
  have hiff' : (maskKey H t j u,extend (hw u) i) ∈ occWrites H strings hw s b os ↔
      t=s ∧ j=b ∧ (strings u)[i.val]=c := by
    constructor
    · intro hm
      obtain ⟨ht,hj,ho⟩ := hiff.mp hm
      exact ⟨ht,hj,(hos (⟨u,i⟩ : Occ strings)).mp ho⟩
    · rintro ⟨ht,hj,ho⟩
      exact hiff.mpr ⟨ht,hj,(hos (⟨u,i⟩ : Occ strings)).mpr ho⟩
  by_cases hh : t=s ∧ j=b ∧ (strings u)[i.val]=c
  · have hm := hiff'.mpr hh
    rw [decide_eq_true hm,decide_eq_true hh]; rfl
  · have hm := fun hm => hh (hiff'.mp hm)
    rw [decide_eq_false hm,decide_eq_false hh]; rfl

end LCRMachine
namespace LCRMachine
def chunk {w} (h : Nat) (a : BitVec w) (j : Nat) : BitVec h :=
  a.extractLsb' (j*h) h
theorem chunk_bit {w h} (a : BitVec w) (j : Nat) (i : Fin h) :
    (chunk h a j).getLsbD i.val = a.getLsbD (j*h+i.val) := by
  simp [chunk,BitVec.getLsbD_extractLsb',i.isLt,Nat.add_comm]

/-- A fixed advice lookup returns the first free bit of a chunk. The scan tests
only K chunks, not individual string entries. -/
def chunkScan {w h} (K : Nat) (a : BitVec w) (lookup : BitVec h → Option (Fin h)) :
    Option Nat :=
  match (List.ofFn (fun j : Fin K => j)).find? (fun j => (lookup (chunk h a j.val)).isSome) with
  | none => none
  | some j => (lookup (chunk h a j.val)).map (fun i => j.val*h+i.val)

theorem chunkScan_some {w h} (K : Nat) (a : BitVec w) (lookup : BitVec h → Option (Fin h))
    (spec : ∀ q, lookup q = LCRAdvice.firstFree q) (i : Nat) (hi : chunkScan K a lookup=some i) :
    a.getLsbD i=false := by
  unfold chunkScan at hi
  split at hi
  · contradiction
  · rename_i j hj
    cases e : lookup (chunk h a j.val) with
    | none => simp [e] at hi
    | some k =>
      simp [e] at hi
      subst i
      rw [← chunk_bit a j.val k]
      exact LCRAdvice.firstFree_some _ _ ((spec _).symm.trans e)

theorem chunkScan_none {w h} (K : Nat) (a : BitVec w) (lookup : BitVec h → Option (Fin h))
    (spec : ∀ q, lookup q = LCRAdvice.firstFree q) (hpos : 0<h)
    (hn : chunkScan K a lookup=none) :
    ∀ i<K*h, a.getLsbD i=true := by
  unfold chunkScan at hn
  split at hn
  · rename_i ef
    intro i hi
    let j : Fin K := ⟨i/h,(Nat.div_lt_iff_lt_mul hpos).mpr hi⟩
    let k : Fin h := ⟨i%h,Nat.mod_lt _ hpos⟩
    have he := List.find?_eq_none.mp ef j (by simp)
    have en : lookup (chunk h a j.val)=none := by
      cases ee : lookup (chunk h a j.val) <;> simp [ee] at he ⊢
    have e := LCRAdvice.firstFree_none _ ((spec _).symm.trans en) k
    rw [chunk_bit] at e
    have hi' : j.val*h+k.val=i := by dsimp [j,k]; rw [Nat.mul_comm,Nat.add_comm]; exact Nat.mod_add_div i h
    simpa only [hi'] using e
  · rename_i j ej
    have e := List.find?_some ej
    cases he : lookup (chunk h a j.val) <;> simp [he] at e hn

end LCRMachine

namespace LCRExecAdvice
open LCRLayout

def h (d g : Nat) := g/(6*d)
def D (d g : Nat) := 2^h d g
def exp (d g j : Nat) := g+2*j-j*h d g
def kExp (d g j : Nat) := exp d g j-6*h d g
def totalBlocks (d g j : Nat) := D d g^j*K (D d g) (levelLength (D d g) (2^g) j)

theorem exp_ge {d g j} (hd : 0<d) (hj : j≤rounds d) :
    6*h d g≤exp d g j := by
  have hq := Nat.div_mul_le_self g (6*d)
  change h d g*(6*d)≤g at hq
  have hr : j+6≤6*d := by unfold rounds at hj; omega
  have hh := Nat.mul_le_mul_right (h d g) hr
  rw [Nat.add_mul,Nat.mul_comm (6*d)] at hh
  unfold exp
  omega

theorem B_pow (d g : Nat) : B (D d g)=2^(6*h d g) := by unfold B D; rw [← pow_mul,Nat.mul_comm]
theorem C_pow (d g : Nat) : C (D d g)=2^(5*h d g+2) := by
  unfold C D
  rw [← pow_mul,pow_add,Nat.mul_comm (h d g),Nat.mul_comm]
  rfl

theorem K_pow {d g e} (he : 6*h d g≤e) : K (D d g) (2^e)=2^(e-6*h d g) := by
  unfold K
  rw [B_pow]
  have hp : 0<(2:Nat)^(6*h d g) := by positivity
  have hh : (2:Nat)^e=2^(6*h d g)*2^(e-6*h d g) := by rw [← pow_add,Nat.add_sub_of_le he]
  rw [hh,show 2^(6*h d g)*2^(e-6*h d g)+2^(6*h d g)-1 =
      2^(6*h d g)*2^(e-6*h d g)+(2^(6*h d g)-1) by omega]
  rw [Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega)]
  simp

theorem exp_step {d g j} (hd : 0<d) (hj : j≤rounds d) :
    exp d g j-6*h d g+(5*h d g+2)=exp d g (j+1) := by
  have hg := exp_ge (g:=g) hd hj
  have hq := Nat.div_mul_le_self g (6*d)
  change h d g*(6*d)≤g at hq
  have hr : j+6≤6*d := by unfold rounds at hj; omega
  have hh := Nat.mul_le_mul_right (h d g) hr
  rw [Nat.add_mul,Nat.mul_comm (6*d)] at hh
  unfold exp at *
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem level_pow {d g} (hd : 0<d) (j : Nat) (hj : j≤rounds d) :
    levelLength (D d g) (2^g) j=2^exp d g j := by
  induction j with
  | zero => simp [levelLength,exp]
  | succ j ih =>
    rw [levelLength,ih (by omega),next,K_pow (exp_ge hd (by omega : j≤rounds d)),C_pow,← pow_add,exp_step hd (by omega)]

theorem level_K_pow {d g j} (hd : 0<d) (hj : j≤rounds d) :
    K (D d g) (levelLength (D d g) (2^g) j)=2^kExp d g j := by
  rw [level_pow hd j hj,K_pow (exp_ge hd hj)]
  rfl

theorem no_padding {d g j} (hd : 0<d) (hj : j≤rounds d) :
    K (D d g) (levelLength (D d g) (2^g) j)*B (D d g)=levelLength (D d g) (2^g) j := by
  rw [level_K_pow hd hj,B_pow,level_pow hd j hj,← pow_add]
  unfold kExp
  rw [Nat.sub_add_cancel (exp_ge hd hj)]

theorem totalBlocks_pow {d g j} (hd : 0<d) (hj : j≤rounds d) :
    totalBlocks d g j = 2^(j*h d g+kExp d g j) := by
  unfold totalBlocks D
  rw [← pow_mul,Nat.mul_comm (h d g)]
  rw [show K (2^h d g) (levelLength (2^h d g) (2^g) j)=2^kExp d g j from level_K_pow hd hj,← pow_add]

-- Exact word operations, with a capacity hypothesis ruling out wraparound.
theorem nat_shift {w x k} (h : x*2^k < 2^w) :
    (BitVec.shiftLeft (BitVec.ofNat w x) k).toNat = x*2^k := by
  change ((BitVec.ofNat w x) <<< k).toNat = _
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  have hx : x<2^w := by
    have hh : 1≤2^k := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (Nat.le_mul_of_pos_right x (by omega)).trans_lt h
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt h]

theorem nat_ushift {w x k} (h : x<2^w) :
    (BitVec.ushiftRight (BitVec.ofNat w x) k).toNat = x/2^k := by
  change ((BitVec.ofNat w x) >>> k).toNat = _
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow]

theorem nat_mask {w x k} (hx : x<2^w) (hk : k≤w) :
    (BitVec.and (BitVec.ofNat w x) (BitVec.ofNat w (2^k-1))).toNat=x%2^k := by
  change ((BitVec.ofNat w x) &&& (BitVec.ofNat w (2^k-1))).toNat = _
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  have hpow : (2:Nat)^k≤2^w := Nat.pow_le_pow_right (by decide) hk
  have hpos : 0<(2:Nat)^k := by positivity
  rw [Nat.mod_eq_of_lt (show 2^k-1<2^w by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod x k

end LCRExecAdvice

namespace LCRExecAdvice
open LCRLayout LCRBridge

-- Entire layout relative to advice start, with explicit absolute row pointers.
def adviceBase (g : Nat) := 3+2^g
def metadataRel := 24
def pointerRel (d : Nat) := metadataRel+4*(rounds d+1)
def stringRel (d g : Nat) := pointerRel d+(D d g)^4
def directoryRel (d g : Nat)  := stringRel d g+(D d g)^4*Len g
def occRowRel (d g : Nat)  := directoryRel d g+D d g+1
def occBitRel (d g : Nat) := occRowRel d g+(D d g)^4*Len g
def freeRel (d g : Nat) := occBitRel d g+(D d g)^4*Len g
def adviceSize (d g : Nat) := freeRel d g+2^(g/2)
def outputBase (d g : Nat) := adviceBase g+adviceSize d g
def workspaceBase (d g : Nat) := outputBase d g+4*(2*rounds d+1)*2^g
def M (d g : Nat) := 2^(g+3*rounds d+8)

def headerWord (d g : Nat) (i : Nat) : Nat :=
  match i with
  | 0 => h d g
  | 1 => D d g
  | 2 => C (D d g)
  | 3 => g/2
  | 4 => 2^(g/2)-1
  | 5 => Len g
  | 6 => adviceBase g+pointerRel d
  | 7 => adviceBase g+directoryRel d g
  | 8 => adviceBase g+occRowRel d g
  | 9 => adviceBase g+occBitRel d g
  | 10 => adviceBase g+freeRel d g
  | 11 => adviceBase g+metadataRel
  | 12 => M d g
  | 13 => workspaceBase d g
  | 14 => workspaceBase d g+M d g
  | 15 => workspaceBase d g
  | 16 => rounds d
  | 17 => adviceSize d g
  | 18 => outputBase d g
  | 19 => 2^g
  | 20 => g
  | _ => 0

def roundWord (d g j field : Nat) : Nat :=
  match field with
  | 0 => exp d g j
  | 1 => kExp d g j
  | 2 => totalBlocks d g j
  | 3 => j*h d g
  | _ => 0

def adviceAt (d g : Nat) (F : LCRAdvice.Family (D d g) g) (i : Nat) : Nat :=
  if i < metadataRel then headerWord d g i
  else if i<pointerRel d then roundWord d g ((i-metadataRel)/4) ((i-metadataRel)%4)
  else if i<stringRel d g then adviceBase g+stringRel d g+(i-pointerRel d)*Len g
  else if i<directoryRel d g then (stringWords F)[i-stringRel d g]?.getD 0
  else if i<occRowRel d g then occOffset F (i-directoryRel d g)
  else if i<occBitRel d g then (((occFlat F)[i-occRowRel d g]?).map (fun k => (row k).val)).getD 0
  else if i<freeRel d g then (((occFlat F)[i-occBitRel d g]?).map (fun k => (bit k).val)).getD 0
  else (firstFreeTable g)[i-freeRel d g]?.getD 0

def repacked (d g : Nat) (F : LCRAdvice.Family (D d g) g) : Array (BitVec (32*g)) :=
  (List.ofFn (fun i : Fin (adviceSize d g) => BitVec.ofNat (32*g) (adviceAt d g F i.val))).toArray

theorem size_repacked (d g : Nat) (F : LCRAdvice.Family (D d g) g) :
    (repacked d g F).size=adviceSize d g := by simp [repacked]

theorem read_repacked (d g : Nat) (F : LCRAdvice.Family (D d g) g) (i : Nat)
    (hi : i<adviceSize d g) (hv : adviceAt d g F i<2^(32*g)) :
    ((repacked d g F)[i]'(by simpa [size_repacked] using hi)).toNat=adviceAt d g F i := by
  simp [repacked,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]

theorem advice_header (d g : Nat) (F : LCRAdvice.Family (D d g) g) (i : Fin 24) :
    adviceAt d g F i.val=headerWord d g i.val := by simp [adviceAt,metadataRel,i.isLt]

theorem advice_round (d g : Nat) (F : LCRAdvice.Family (D d g) g) (j : Fin (rounds d+1)) (k : Fin 4) :
    adviceAt d g F (metadataRel+4*j.val+k.val)=roundWord d g j.val k.val := by
  have hj := j.isLt; have hk := k.isLt
  unfold adviceAt
  rw [if_neg (by omega),if_pos (by unfold pointerRel; omega)]
  rw [show metadataRel+4*j.val+k.val-metadataRel=4*j.val+k.val by omega,
    Nat.mul_add_div (by decide : 0<4),Nat.div_eq_of_lt hk]
  simp [Nat.mod_eq_of_lt hk]

theorem advice_pointer (d g : Nat) (F : LCRAdvice.Family (D d g) g) (i : Fin ((D d g)^4)) :
    adviceAt d g F (pointerRel d+i.val)=adviceBase g+stringRel d g+i.val*Len g := by
  have hi := i.isLt
  unfold adviceAt
  rw [if_neg (by unfold pointerRel; omega),if_neg (by omega),if_pos (by unfold stringRel; omega)]
  rw [show pointerRel d+i.val-pointerRel d=i.val by omega]

theorem advice_string (d g : Nat) (F : LCRAdvice.Family (D d g) g) (i : Fin ((D d g)^4)) (j : Fin (Len g)) :
    adviceAt d g F (stringRel d g+(encode i j).val)=(F i j).val := by
  have he := (encode i j).isLt
  unfold adviceAt
  rw [if_neg (by unfold stringRel pointerRel; omega),if_neg (by unfold stringRel; omega),
      if_neg (by omega),if_pos (by unfold directoryRel; exact Nat.add_lt_add_left he _)]
  rw [show stringRel d g+(encode i j).val-stringRel d g=(encode i j).val by omega,stringWords_read]
  rfl

theorem advice_directory (d g : Nat) (F : LCRAdvice.Family (D d g) g) (c : Fin (D d g+1)) :
    adviceAt d g F (directoryRel d g+c.val)=occOffset F c.val := by
  have hc := c.isLt
  unfold adviceAt
  rw [if_neg (by unfold directoryRel stringRel pointerRel; omega),
    if_neg (by unfold directoryRel stringRel; omega),if_neg (by unfold directoryRel; omega),if_neg (by omega),
    if_pos (by unfold occRowRel; omega)]
  congr 1; omega

theorem advice_occRow (d g : Nat) (F : LCRAdvice.Family (D d g) g) (c : Fin (D d g))
    (j : Nat) (hj : j<(occList F c).length) :
    adviceAt d g F (occRowRel d g+occOffset F c.val+j) =
      (((occList F c)[j]?).map (fun k => (row k).val)).getD 0 := by
  have hi := occIndex_lt F c j hj
  unfold adviceAt
  rw [if_neg (by unfold occRowRel directoryRel stringRel pointerRel; omega),
    if_neg (by unfold occRowRel directoryRel stringRel; omega),
    if_neg (by unfold occRowRel directoryRel; omega),if_neg (by unfold occRowRel; omega),if_neg (by omega),
    if_pos (by unfold occBitRel; omega)]
  rw [show occRowRel d g+occOffset F c.val+j-occRowRel d g=occOffset F c.val+j by omega,occFlat_read F c j hj]

theorem advice_occBit (d g : Nat) (F : LCRAdvice.Family (D d g) g) (c : Fin (D d g))
    (j : Nat) (hj : j<(occList F c).length) :
    adviceAt d g F (occBitRel d g+occOffset F c.val+j) =
      (((occList F c)[j]?).map (fun k => (bit k).val)).getD 0 := by
  have hi := occIndex_lt F c j hj
  unfold adviceAt
  rw [if_neg (by unfold occBitRel occRowRel directoryRel stringRel pointerRel; omega),
    if_neg (by unfold occBitRel occRowRel directoryRel stringRel; omega),
    if_neg (by unfold occBitRel occRowRel directoryRel; omega),if_neg (by unfold occBitRel occRowRel; omega),
    if_neg (by unfold occBitRel; omega),if_neg (by omega),
    if_pos (by unfold freeRel; omega)]
  rw [show occBitRel d g+occOffset F c.val+j-occBitRel d g=occOffset F c.val+j by omega,occFlat_read F c j hj]

theorem advice_free (d g : Nat) (F : LCRAdvice.Family (D d g) g) (x : Fin (2^(g/2))) :
    adviceAt d g F (freeRel d g+x.val)=
      (((LCRAdvice.firstFree (BitVec.ofNat (g/2) x.val)).map Fin.val).getD (g/2)) := by
  unfold adviceAt
  rw [if_neg (by unfold freeRel occBitRel occRowRel directoryRel stringRel pointerRel; omega),
    if_neg (by unfold freeRel occBitRel occRowRel directoryRel stringRel; omega),
    if_neg (by unfold freeRel occBitRel occRowRel directoryRel; omega),
    if_neg (by unfold freeRel occBitRel occRowRel; omega),
    if_neg (by unfold freeRel occBitRel; omega),if_neg (by unfold freeRel; omega),if_neg (by omega)]
  rw [show freeRel d g+x.val-freeRel d g=x.val by omega,firstFreeTable_read]
  rfl

end LCRExecAdvice

namespace LCRExecAdvice
open LCRLayout LCRBridge

theorem D6_le (d g : Nat) (hd : 0<d) : D d g^6≤2^g := by
  unfold D h
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (show 6≤6*d by omega)).trans (Nat.div_mul_le_self g (6*d)))

theorem advice_bound {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) :
    adviceSize d g≤55*2^g := by
  have hg' := (max_le_iff.mp hg).1
  have hsmall := minG_large d g hd hg'
  have hD : 0<D d g := by unfold D; positivity
  have h6 := D6_le d g hd
  have h4 : D d g^4≤2^g := (Nat.pow_le_pow_right hD (by decide : 4≤6)).trans h6
  have hD6 : D d g≤D d g^6 := by simpa using Nat.pow_le_pow_right hD (by decide : 1≤6)
  have hD' : D d g≤2^g := hD6.trans h6
  have hs : D d g^4*Len g≤16*2^g := (LCRAdvice.memory_words d g hd hsmall.2.2).trans (Nat.mul_le_mul_left _ h6)
  have hf := LCRAdvice.firstFreeTable_words g
  have hn : g+1≤2^g := LCRAdvice.succ_le_two_pow g
  have hm := (max_le_iff.mp hg').2
  have hheader : pointerRel d≤2*2^g := by unfold pointerRel metadataRel; omega
  unfold adviceSize freeRel occBitRel occRowRel directoryRel stringRel
  omega

theorem capacity_bound {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) :
    workspaceBase d g+8*M d g≤2^(32*g) := by
  have hg' := (max_le_iff.mp hg).1
  have hab := advice_bound hd hg
  have hg2 := LCRAdvice.succ_le_two_pow g
  have hm := (max_le_iff.mp hg').2
  have hg64 := (max_le_iff.mp hg).2
  have hcoef : 3+56+4*(2*rounds d+1)≤2*g := by omega
  have hbase : workspaceBase d g≤2^(2*g+1) := by
    unfold workspaceBase outputBase adviceBase
    have hpos : 1≤(2:Nat)^g := by
      have hh : 0<(2:Nat)^g := by positivity
      omega
    calc
      _ ≤ (3+56+4*(2*rounds d+1))*2^g := by rw [Nat.add_mul,Nat.add_mul]; omega
      _ ≤ (2*g)*2^g := Nat.mul_le_mul_right _ hcoef
      _ ≤ (2*2^g)*2^g := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(2*g+1) := by rw [show 2*g+1=g+g+1 by omega,pow_succ,pow_add]; ring
  have hb : 8*M d g≤2^(2*g+3) := by
    unfold M
    rw [show 8=(2:Nat)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(2*g+1)+2^(2*g+3) := Nat.add_le_add hbase hb
    _ ≤ 2^(2*g+4) := by
      rw [show (2:Nat)^(2*g+1)=2^(2*g)*2 by rw [pow_succ],
          show (2:Nat)^(2*g+3)=2^(2*g)*8 by rw [pow_add]; rfl,
          show (2:Nat)^(2*g+4)=2^(2*g)*16 by rw [pow_add]; rfl]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem pad_eq {d g j E} (hd : 0<d) (hj : j≤rounds d)
    (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j)) (s : Bool) (e : E) :
    LCRGlobal.pad (D:=D d g) ends s e =
      (ends s e).1.val*2^exp d g j+(ends s e).2.val := by
  unfold LCRGlobal.pad
  rw [Nat.mul_assoc,no_padding hd hj]
  exact congrArg (fun k : Nat => (ends s e).1.val*k+(ends s e).2.val) (level_pow hd j hj)

theorem block_shift {d g j E w} (hd : 0<d) (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j))
    (s : Bool) (e : E) (hf : LCRGlobal.pad (D:=D d g) ends s e<2^w) :
    (BitVec.ushiftRight (BitVec.ofNat w (LCRGlobal.pad (D:=D d g) ends s e)) (6*h d g)).toNat =
      LCRGreedy.block (D d g) (LCRGlobal.pad (D:=D d g) ends) s e := by
  rw [nat_ushift hf]
  unfold LCRGreedy.block LCRGreedy.blockSize
  rw [← B_pow]; rfl

theorem residue_mask {d g j E w} (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j))
    (s : Bool) (e : E) (hf : LCRGlobal.pad (D:=D d g) ends s e<2^w) (hw : 2*h d g≤w) :
    (BitVec.and (BitVec.ofNat w (LCRGlobal.pad (D:=D d g) ends s e)) (BitVec.ofNat w (2^(2*h d g)-1))).toNat =
      LCRGlobal.pad (D:=D d g) ends s e%(D d g)^2 := by
  rw [nat_mask hf hw]
  apply congrArg (fun k : Nat => LCRGlobal.pad (D:=D d g) ends s e%k)
  unfold D
  rw [← pow_mul,Nat.mul_comm]

end LCRExecAdvice

namespace LCRExecAdvice
open LCRLayout LCRBridge

theorem bank_count_bound {d g j} (hd : 0<d) (hj : j≤rounds d) :
    2*totalBlocks d g j*(D d g)^4≤M d g := by
  have hD : 0<D d g := by unfold D; positivity
  have hm := (initial_bounds d g hd).1
  change D d g^rounds d*B (D d g)≤2^g at hm
  have ht := total_upper hD (rounds d) j hj hm
  have hpow : D d g^4≤B (D d g) := Nat.pow_le_pow_right hD (by decide)
  have h8 : (8:Nat)^j≤8^rounds d := Nat.pow_le_pow_right (by decide) hj
  calc
    _ ≤ 2*totalBlocks d g j*B (D d g) := Nat.mul_le_mul_left _ hpow
    _ = 2*(D d g^j*(K (D d g) (levelLength (D d g) (2^g) j)*B (D d g))) := by unfold totalBlocks; ring
    _ = 2*(D d g^j*levelLength (D d g) (2^g) j) := by rw [no_padding hd hj]
    _ ≤ 2*(8^j*2^g) := Nat.mul_le_mul_left _ ht
    _ ≤ 2*(8^rounds d*2^g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h8)
    _ ≤ M d g := by
      unfold M
      rw [show (8:Nat)=2^3 by decide,← pow_mul]
      have hb : 2*(2^(3*rounds d)*2^g) = 2^(1+3*rounds d+g) := by rw [pow_add,pow_add]; ring
      rw [hb]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bank_counter_bound {d g j} (hd : 0<d) (hj : j≤rounds d) :
    2*totalBlocks d g j*(D d g)≤M d g :=
  (Nat.mul_le_mul_left _ (show D d g≤D d g^4 by
    have hD : 0<D d g := by unfold D; positivity
    simpa using Nat.pow_le_pow_right hD (by decide : 1≤4))).trans (bank_count_bound hd hj)

end LCRExecAdvice

namespace LCRExecAdvice
open LCRLayout LCRBridge

theorem M_lower (d g : Nat) : 256*2^g≤M d g := by
  unfold M
  rw [show (256:Nat)=2^8 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem header_fits {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (i : Nat) :
    headerWord d g i<2^(32*g) := by
  have hcap := capacity_bound hd hg
  have hM := M_lower d g
  have hn := LCRAdvice.succ_le_two_pow g
  have hD : 0<D d g := by unfold D; positivity
  have hD6 := D6_le d g hd
  have hD' : D d g≤2^g := (show D d g≤D d g^6 by simpa using Nat.pow_le_pow_right hD (by decide : 1≤6)).trans hD6
  have hC : C (D d g)≤4*2^g := by
    unfold C
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hD (by decide : 5≤6)).trans hD6)
  have hh : h d g≤g := Nat.div_le_self _ _
  have hfree := LCRAdvice.firstFreeTable_words g
  have hr := (max_le_iff.mp (max_le_iff.mp hg).1).2
  have hMpos : 0<M d g := by unfold M; positivity
  have hw : workspaceBase d g+M d g<2^(32*g) := by omega
  have hrel : adviceBase g+freeRel d g≤workspaceBase d g := by
    simp only [workspaceBase,outputBase,adviceSize,← Nat.add_assoc]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hbase : 2^g≤workspaceBase d g := by unfold workspaceBase outputBase adviceBase; omega
  have ho : outputBase d g≤workspaceBase d g := by unfold workspaceBase; omega
  have hs : adviceSize d g≤workspaceBase d g := by unfold workspaceBase outputBase; omega
  unfold headerWord
  split <;>
    simp only [freeRel,occBitRel,occRowRel,directoryRel,stringRel,pointerRel,metadataRel,Len] at hrel ⊢ <;> omega

theorem round_fits {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j≤rounds d) (k : Nat) :
    roundWord d g j k<2^(32*g) := by
  have hcap := capacity_bound hd hg
  have hM := M_lower d g
  have hn := LCRAdvice.succ_le_two_pow g
  have hD : 0<D d g := by unfold D; positivity
  have hb := bank_counter_bound (g:=g) hd hj
  have hb' : totalBlocks d g j≤M d g := by
    calc
      _ ≤ 2*totalBlocks d g j := by omega
      _ ≤ 2*totalBlocks d g j*D d g := Nat.le_mul_of_pos_right _ hD
      _ ≤ _ := hb
  have hq := Nat.div_mul_le_self g (6*d)
  change h d g*(6*d)≤g at hq
  have hr : j≤6*d := by unfold rounds at hj; omega
  have hh := Nat.mul_le_mul_right (h d g) hr
  rw [Nat.mul_comm (6*d)] at hh
  have hmin := (max_le_iff.mp (max_le_iff.mp hg).1).2
  unfold roundWord
  split <;> (try simp only [kExp,exp]) <;> omega

theorem getD_lt_of_mem {xs : List Nat} {b : Nat} (hb : 0<b)
    (h : ∀ x∈xs,x<b) (i : Nat) : xs[i]?.getD 0<b := by
  cases he : xs[i]? with
  | none => simpa [he] using hb
  | some x =>
    have hx := List.mem_of_getElem? he
    simpa [he] using h x hx

theorem adviceAt_fits {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (i : Nat) : adviceAt d g F i<2^(32*g) := by
  have hcap := capacity_bound hd hg
  have hM := M_lower d g
  have hn := LCRAdvice.succ_le_two_pow g
  have hD : 0<D d g := by unfold D; positivity
  have hD6 := D6_le d g hd
  have hD' : D d g≤2^g := (show D d g≤D d g^6 by simpa using Nat.pow_le_pow_right hD (by decide : 1≤6)).trans hD6
  have h4 : D d g^4≤2^g := (Nat.pow_le_pow_right hD (by decide : 4≤6)).trans hD6
  have hsmall := minG_large d g hd (max_le_iff.mp hg).1
  have hLen : D d g^4*Len g≤16*2^g := (LCRAdvice.memory_words d g hd hsmall.2.2).trans (Nat.mul_le_mul_left _ hD6)
  have hpos : 0<(2:Nat)^(32*g) := by positivity
  unfold adviceAt
  split_ifs with h0 h1 h2 h3 h4a h5 h6
  · exact header_fits hd hg i
  · apply round_fits hd hg
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr
    unfold pointerRel at h1
    omega
  · have hu : i-pointerRel d≤D d g^4 := by unfold stringRel at h2; omega
    have hm := Nat.mul_le_mul_right (Len g) hu
    have hp : adviceBase g+directoryRel d g≤workspaceBase d g := by
      simp only [workspaceBase,outputBase,adviceSize,freeRel,occBitRel,occRowRel,← Nat.add_assoc]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
    have hmpos : 0<M d g := by unfold M; positivity
    unfold directoryRel at hp
    omega
  · apply getD_lt_of_mem hpos
    intro x hx
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    exact (F (row k) (bit k)).isLt.trans_le (by omega)
  · have ho := occOffset_le F (i-directoryRel d g)
    omega
  · cases he : (occFlat F)[i-occRowRel d g]? with
    | none => simpa [he] using hpos
    | some k => simpa [he] using (row k).isLt.trans_le (show D d g^4≤2^(32*g) by omega)
  · cases he : (occFlat F)[i-occBitRel d g]? with
    | none => simpa [he] using hpos
    | some k => simpa [he] using (bit k).isLt.trans_le (show Len g≤2^(32*g) by unfold Len; omega)
  · apply getD_lt_of_mem hpos
    intro x hx
    unfold firstFreeTable at hx
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    exact (firstFreeValue_le _).trans_lt (by omega)

theorem read_repacked_exact {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (i : Nat) (hi : i<adviceSize d g) :
    ((repacked d g F)[i]'(by simpa [size_repacked] using hi)).toNat=adviceAt d g F i :=
  read_repacked d g F i hi (adviceAt_fits hd hg F i)

end LCRExecAdvice

namespace LCRExecAdvice
open LCRLayout LCRBridge

def initialMemory (d g : Nat) (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    BitVec (32*g) → BitVec (32*g) :=
  fun address => match address.toNat with
  | 0 => BitVec.ofNat (32*g) g
  | 1 => BitVec.ofNat (32*g) (2^g)
  | 2 => BitVec.ofNat (32*g) (repacked d g F).size
  | a+3 => if ha : a<2^g then BitVec.ofNat (32*g) (π ⟨a,ha⟩).val
      else (repacked d g F)[a-2^g]?.getD 0

theorem initialAdvice_read {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g))
    (i : Nat) (hi : i<adviceSize d g) :
    (initialMemory d g F π (BitVec.ofNat (32*g) (adviceBase g+i))).toNat=adviceAt d g F i := by
  have hc := capacity_bound hd hg
  have ha : adviceBase g+i < 2^(32*g) := by
    unfold workspaceBase outputBase at hc
    omega
  unfold initialMemory
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
  unfold adviceBase
  rw [show 3+2^g+i=(2^g+i)+3 by omega]
  simp only
  rw [dif_neg (show ¬2^g+i<2^g by omega),show 2^g+i-2^g=i by omega]
  have hi' : i<(repacked d g F).size := by rw [size_repacked]; exact hi
  rw [Array.getElem?_eq_getElem hi']
  exact read_repacked_exact hd hg F i hi

end LCRExecAdvice

namespace LCRChoose
open LCRCode
abbrev Reg := Fin 128
abbrev P := Prim 128
abbrev S := Stmt 128
abbrev Dta (w : Nat) := Data 128 w

def p (op : Fin 11) (dst x y : Reg) (v : Nat := 0) : P := ⟨op,dst,x,y,v⟩
def mov (dst x : Reg) : P := p 3 dst x 0
def put (dst : Reg) (v : Nat) : P := p 0 dst 0 0 v
def rd (dst addr : Reg) : P := p 1 dst addr 0
def plus (dst x y : Reg) : P := p 3 dst x y
def left (dst x y : Reg) : P := p 9 dst x y
def right (dst x y : Reg) : P := p 10 dst x y
def aand (dst x y : Reg) : P := p 5 dst x y
def oor (dst x y : Reg) : P := p 6 dst x y
def eqc (x y : Reg) : Cond 128 := ⟨false,x,y⟩
def ltc (x y : Reg) : Cond 128 := ⟨true,x,y⟩

def atoms : List P → S
  | [] => .skip
  | a::l => .seq (.atom a) (atoms l)
def runAtoms {w : Nat} (l : List P) (d : Dta w) : Dta w :=
  l.foldl (fun d a => a.eval d) d

theorem atoms_eval {w} (l : List P) (d : Dta w) :
    Eval (atoms l) d l.length (runAtoms l d) := by
  induction l generalizing d with
  | nil => exact Eval.skip d
  | cons a l ih =>
    have hh := Eval.seq (Eval.atom a d) (ih (a.eval d))
    simpa [atoms,runAtoms,Nat.add_comm] using hh

def isReadOnly (a : P) : Prop := a.op.val ≠ 2
def safeReg (i : Reg) : Prop := i.val=19 ∨ (32 ≤ i.val ∧ i.val < 64)

theorem prim_frame {w} (a : P) (d : Dta w) (ha : isReadOnly a) :
    (a.eval d).2=d.2 ∧ ∀ i, i≠a.dst → (a.eval d).1 i=d.1 i := by
  unfold Prim.eval isReadOnly at *
  split <;> simp_all [Function.update_of_ne]

theorem atoms_frame {w} (l : List P) (d : Dta w)
    (h : ∀ a∈l, isReadOnly a ∧ safeReg a.dst) :
    (runAtoms l d).2=d.2 ∧ ∀ i, ¬safeReg i → (runAtoms l d).1 i=d.1 i := by
  induction l generalizing d with
  | nil => simp [runAtoms]
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := prim_frame a d ha.1
    have hc := ih (a.eval d) (fun x hx => h x (by simp [hx]))
    change (runAtoms l (a.eval d)).2=d.2 ∧ _
    refine ⟨hc.1.trans hb.1,?_⟩
    intro i hi
    exact (hc.2 i hi).trans (hb.2 i (fun e=>hi (e ▸ ha.2)))

def prefixAtoms : List P :=
  [plus 32 5 17, left 33 16 2, plus 33 33 6,
   left 34 32 2, plus 34 34 6,
   put 50 2,left 37 2 50,
   left 35 16 37,plus 35 35 7,plus 35 35 18,
   left 36 32 37,plus 36 36 7,plus 36 36 18,
   rd 35 35,rd 36 36,oor 38 35 36,
   put 39 0,mov 43 15,mov 19 3]

def chunkAtoms : List P :=
  [right 40 38 39,aand 40 40 14,plus 41 12 40,rd 41 41,plus 42 39 41]
def chunkSelect : S :=
  .branch (eqc 43 15)
    (.branch (ltc 41 13)
       (.branch (ltc 42 15) (.atom (mov 43 42)) .skip) .skip) .skip
def chunkBody : S := .seq (atoms chunkAtoms) (.seq chunkSelect (.atom (plus 39 39 13)))
def takeColorAtoms : List P := [plus 44 8 18,rd 44 44,plus 44 44 43,rd 19 44]

def scanAtoms : List P :=
  [plus 48 33 45,rd 46 48,plus 49 34 45,rd 47 49]
def scanSelect : S :=
  .branch (eqc 19 3) (.branch (ltc 46 4) (.branch (ltc 47 4) (.atom (mov 19 45)) .skip) .skip) .skip
def scanBody : S := .seq (atoms scanAtoms) (.seq scanSelect (.atom (plus 45 45 1)))
def rareCode : S := .seq (.atom (put 45 0)) (.loop (ltc 45 3) scanBody)
def chooseCode : S :=
  .seq (atoms prefixAtoms)
    (.seq (repeatStmt chunkBody 48)
      (.branch (ltc 43 15) (atoms takeColorAtoms) rareCode))

end LCRChoose

namespace LCRChoose
open LCRCode
def Safe : S → Prop
  | .skip => True
  | .atom a => isReadOnly a ∧ safeReg a.dst
  | .seq a b => Safe a ∧ Safe b
  | .branch _ a b => Safe a ∧ Safe b
  | .loop _ b => Safe b

def LoopFree : S → Prop
  | .skip => True
  | .atom _ => True
  | .seq a b => LoopFree a ∧ LoopFree b
  | .branch _ a b => LoopFree a ∧ LoopFree b
  | .loop _ _ => False

instance (a : P) : Decidable (isReadOnly a) := inferInstanceAs (Decidable (a.op.val ≠ 2))
instance (i : Reg) : Decidable (safeReg i) := inferInstanceAs (Decidable (i.val = 19 ∨ (32 ≤ i.val ∧ i.val < 64)))
instance safeDec : (s : S) → Decidable (Safe s)
  | .skip => isTrue trivial
  | .atom a => inferInstanceAs (Decidable (isReadOnly a ∧ safeReg a.dst))
  | .seq a b => @instDecidableAnd _ _ (safeDec a) (safeDec b)
  | .branch _ a b => @instDecidableAnd _ _ (safeDec a) (safeDec b)
  | .loop _ b => safeDec b
instance freeDec : (s : S) → Decidable (LoopFree s)
  | .skip => isTrue trivial
  | .atom _ => isTrue trivial
  | .seq a b => @instDecidableAnd _ _ (freeDec a) (freeDec b)
  | .branch _ a b => @instDecidableAnd _ _ (freeDec a) (freeDec b)
  | .loop _ _ => isFalse (fun h => h)
def runFree {w} : S → Dta w → Nat × Dta w
  | .skip,d => (0,d)
  | .atom a,d => (1,a.eval d)
  | .seq a b,d =>
      let (k,e) := runFree a d
      let (l,f) := runFree b e
      (k+l,f)
  | .branch c a b,d =>
    if c.test d then
      let (k,e) := runFree a d; (1+k,e)
    else let (k,e) := runFree b d; (1+k+1,e)
  | .loop _ _,d => (0,d)

theorem runFree_eval {w} (s : S) (d : Dta w) (hs : LoopFree s) :
    Eval s d (runFree s d).1 (runFree s d).2 ∧ (runFree s d).1 ≤ size s := by
  induction s generalizing d with
  | skip => exact ⟨Eval.skip d,le_refl 0⟩
  | atom a => exact ⟨Eval.atom a d,le_refl 1⟩
  | seq a b ia ib =>
    have ha := ia d hs.1
    have hb := ib (runFree a d).2 hs.2
    exact ⟨Eval.seq ha.1 hb.1,Nat.add_le_add ha.2 hb.2⟩
  | branch c a b ia ib =>
    by_cases h : c.test d=true
    · have ha := ia d hs.1
      simp only [runFree,h,if_true]
      exact ⟨Eval.yes h ha.1,by simp [size]; omega⟩
    · have h' : c.test d=false := by cases hc:c.test d <;> simp_all
      have hb := ib d hs.2
      simp only [runFree,h',Bool.false_eq_true,if_false]
      exact ⟨Eval.no h' hb.1,by simp [size]; omega⟩
  | loop c b ib => exact False.elim hs

theorem eval_frame {w} {s : S} {d e : Dta w} {k : Nat}
    (he : Eval s d k e) (hs : Safe s) :
    e.2=d.2 ∧ ∀ i, ¬safeReg i → e.1 i=d.1 i := by
  induction he with
  | skip d => simp
  | atom a d =>
    have h := prim_frame a d hs.1
    exact ⟨h.1,fun i hi => h.2 i (fun e=>hi (e ▸ hs.2))⟩
  | seq a b ia ib =>
    have ha := ia hs.1
    have hb := ib hs.2
    exact ⟨hb.1.trans ha.1,fun i hi => (hb.2 i hi).trans (ha.2 i hi)⟩
  | yes h e ih => exact ih hs.1
  | no h e ih => exact ih hs.2
  | done h => simp
  | more hg hb hr ib ir =>
    have ha := ib hs
    have hc := ir hs
    exact ⟨hc.1.trans ha.1,fun i hi => (hc.2 i hi).trans (ha.2 i hi)⟩

theorem prefix_safe : Safe (atoms prefixAtoms) := by decide
theorem chunk_safe : Safe chunkBody := by decide
theorem scan_safe : Safe scanBody := by decide
theorem take_safe : Safe (atoms takeColorAtoms) := by decide
theorem chunk_free : LoopFree chunkBody := by decide
theorem scan_free : LoopFree scanBody := by decide

theorem repeatSafe (s:S) (hs:Safe s) (n:Nat) : Safe (repeatStmt s n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hs,ih⟩

theorem choose_safe : Safe chooseCode := by
  exact ⟨prefix_safe,repeatSafe _ chunk_safe 48,take_safe,by decide⟩

def iterateFree {w} (s : S) (d : Dta w) : Nat → Dta w
  | 0 => d
  | n+1 => (runFree s (iterateFree s d n)).2

theorem iterateFree_shift {w} (s:S) (d:Dta w) (N:Nat) :
    iterateFree s (runFree s d).2 N=iterateFree s d (N+1) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (runFree s (iterateFree s (runFree s d).2 N)).2 =
      (runFree s (iterateFree s d (N+1))).2
    rw [ih]

theorem repeatFree_eval {w} (s : S) (hs : LoopFree s) (N : Nat) (d : Dta w) :
    ∃ k, Eval (repeatStmt s N) d k (iterateFree s d N) ∧ k ≤ N*size s := by
  induction N generalizing d with
  | zero => exact ⟨0,Eval.skip _,by simp⟩
  | succ N ih =>
    have he := runFree_eval s d hs
    obtain ⟨k,hk,hb⟩ := ih (runFree s d).2
    have hshift : iterateFree s (runFree s d).2 N=iterateFree s d (N+1) := iterateFree_shift s d N
    refine ⟨(runFree s d).1+k,?_,?_⟩
    · rw [repeatStmt,←hshift]; exact Eval.seq he.1 hk
    · rw [Nat.succ_mul]; omega

end LCRChoose
namespace LCRChoose
open LCRCode
def preState {w} (d : Dta w) := runAtoms prefixAtoms d
def leftCountBase {w} (d : Dta w) := BitVec.shiftLeft (d.1 16) (d.1 2).toNat + d.1 6
def rightCountBase {w} (d : Dta w) := BitVec.shiftLeft (d.1 5+d.1 17) (d.1 2).toNat + d.1 6
def leftMaskAddr {w} (d : Dta w) :=
  BitVec.shiftLeft (d.1 16) (BitVec.shiftLeft (d.1 2) (BitVec.ofNat w 2).toNat).toNat + d.1 7+d.1 18
def rightMaskAddr {w} (d : Dta w) :=
  BitVec.shiftLeft (d.1 5+d.1 17) (BitVec.shiftLeft (d.1 2) (BitVec.ofNat w 2).toNat).toNat + d.1 7+d.1 18

theorem preState_spec {w} (d : Dta w) (hz : d.1 0=0) :
    (preState d).1 33=leftCountBase d ∧ (preState d).1 34=rightCountBase d ∧
    (preState d).1 38=BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d)) ∧
    (preState d).1 39=0 ∧ (preState d).1 43=d.1 15 ∧ (preState d).1 19=d.1 3 := by
  simp [preState,runAtoms,prefixAtoms,p,put,plus,left,rd,mov,oor,Prim.eval,leftCountBase,rightCountBase,leftMaskAddr,rightMaskAddr,hz,Function.update]

def chunkMid {w} (d : Dta w) := runAtoms chunkAtoms d
def chunkWord {w} (d : Dta w) := BitVec.and (BitVec.ushiftRight (d.1 38) (d.1 39).toNat) (d.1 14)
def freeValue {w} (d : Dta w) := d.2 (d.1 12+chunkWord d)

theorem chunkMid_spec {w} (d : Dta w) :
    (chunkMid d).1 41=freeValue d ∧ (chunkMid d).1 42=d.1 39+freeValue d ∧
    (chunkMid d).1 43=d.1 43 ∧ (chunkMid d).1 15=d.1 15 ∧
    (chunkMid d).1 13=d.1 13 ∧ (chunkMid d).1 39=d.1 39 ∧ (chunkMid d).1 0=d.1 0 := by
  simp [chunkMid,runAtoms,chunkAtoms,p,right,aand,plus,rd,Prim.eval,chunkWord,freeValue,Function.update]

def scanMid {w} (d : Dta w) := runAtoms scanAtoms d
theorem scanMid_spec {w} (d : Dta w) :
    (scanMid d).1 46=d.2 (d.1 33+d.1 45) ∧ (scanMid d).1 47=d.2 (d.1 34+d.1 45) ∧
    (scanMid d).1 19=d.1 19 ∧ (scanMid d).1 45=d.1 45 ∧
    (scanMid d).1 3=d.1 3 ∧ (scanMid d).1 4=d.1 4 ∧ (scanMid d).1 1=d.1 1 ∧ (scanMid d).1 0=d.1 0 := by
  simp [scanMid,runAtoms,scanAtoms,p,plus,rd,Prim.eval,Function.update]
end LCRChoose
namespace LCRChoose
open LCRCode
theorem runFree_atoms {w} (l : List P) (d : Dta w) :
    (runFree (atoms l) d).2 = runAtoms l d := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => exact ih (a.eval d)

def chunkNext {w} (d : Dta w) := (runFree chunkBody d).2

theorem chunkNext_spec {w} (d : Dta w) (hz : d.1 0=0) :
    (chunkNext d).1 39=d.1 39+d.1 13 ∧
    (chunkNext d).1 43= if d.1 43=d.1 15 ∧ (freeValue d).toNat < (d.1 13).toNat ∧
      (d.1 39+freeValue d).toNat < (d.1 15).toNat then d.1 39+freeValue d else d.1 43 := by
  let m := chunkMid d
  have hm := chunkMid_spec d
  have h41 : m.1 41=freeValue d := hm.1
  have h42 : m.1 42=d.1 39+freeValue d := hm.2.1
  have h43 : m.1 43=d.1 43 := hm.2.2.1
  have h15 : m.1 15=d.1 15 := hm.2.2.2.1
  have h13 : m.1 13=d.1 13 := hm.2.2.2.2.1
  have h39 : m.1 39=d.1 39 := hm.2.2.2.2.2.1
  have h0 : m.1 0=d.1 0 := hm.2.2.2.2.2.2
  unfold chunkNext chunkBody
  simp only [runFree,runFree_atoms]
  change ((runFree (.atom (plus 39 39 13)) (runFree chunkSelect m).2).2).1 39 = _ ∧
    ((runFree (.atom (plus 39 39 13)) (runFree chunkSelect m).2).2).1 43 = _
  unfold chunkSelect
  simp only [runFree,eqc,ltc,Cond.test,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,h43,h15,h41,h42,h13]
  split <;> rename_i h₁
  · split <;> rename_i h₂
    · split <;> rename_i h₃
      · simp only [BitVec.toNat_add] at h₃
        simp [plus,mov,p,Prim.eval,Function.update,h39,h13,h42,h0,hz,h₁,h₂,h₃]
      · simp only [BitVec.toNat_add] at h₃
        simp [plus,p,Prim.eval,Function.update,h39,h13,h43,h₁,h₂,h₃]
    · simp [plus,p,Prim.eval,Function.update,h39,h13,h43,h₁,h₂]
  · simp [plus,p,Prim.eval,Function.update,h39,h13,h43,h₁]

def scanNext {w} (d : Dta w) := (runFree scanBody d).2

theorem scanNext_spec {w} (d : Dta w) (hz : d.1 0=0) :
    (scanNext d).1 45=d.1 45+d.1 1 ∧
    (scanNext d).1 19= if d.1 19=d.1 3 ∧
      (d.2 (d.1 33+d.1 45)).toNat < (d.1 4).toNat ∧
      (d.2 (d.1 34+d.1 45)).toNat < (d.1 4).toNat
      then d.1 45 else d.1 19 := by
  let m := scanMid d
  have hm := scanMid_spec d
  have h46 : m.1 46=d.2 (d.1 33+d.1 45) := hm.1
  have h47 : m.1 47=d.2 (d.1 34+d.1 45) := hm.2.1
  have h19 : m.1 19=d.1 19 := hm.2.2.1
  have h45 : m.1 45=d.1 45 := hm.2.2.2.1
  have h3 : m.1 3=d.1 3 := hm.2.2.2.2.1
  have h4 : m.1 4=d.1 4 := hm.2.2.2.2.2.1
  have h1 : m.1 1=d.1 1 := hm.2.2.2.2.2.2.1
  have h0 : m.1 0=d.1 0 := hm.2.2.2.2.2.2.2
  unfold scanNext scanBody
  simp only [runFree,runFree_atoms]
  change ((runFree (.atom (plus 45 45 1)) (runFree scanSelect m).2).2).1 45 = _ ∧
    ((runFree (.atom (plus 45 45 1)) (runFree scanSelect m).2).2).1 19 = _
  unfold scanSelect
  simp only [runFree,eqc,ltc,Cond.test,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,h19,h3,h46,h47,h4]
  split <;> rename_i h₁
  · split <;> rename_i h₂
    · split <;> rename_i h₃
      · simp [plus,mov,p,Prim.eval,Function.update,h45,h1,h0,hz,h₁,h₂,h₃]
      · simp [plus,p,Prim.eval,Function.update,h45,h1,h19,h₁,h₂,h₃]
    · simp [plus,p,Prim.eval,Function.update,h45,h1,h19,h₁,h₂]
  · simp [plus,p,Prim.eval,Function.update,h45,h1,h19,h₁]

end LCRChoose
namespace LCRChoose
open LCRCode
def Keeps (r : Reg) : S → Prop
  | .skip => True
  | .atom a => isReadOnly a ∧ r≠a.dst
  | .seq a b => Keeps r a ∧ Keeps r b
  | .branch _ a b => Keeps r a ∧ Keeps r b
  | .loop _ b => Keeps r b

instance keepsDec (r:Reg) : (s:S) → Decidable (Keeps r s)
  | .skip => isTrue trivial
  | .atom a => inferInstanceAs (Decidable (isReadOnly a ∧ r≠a.dst))
  | .seq a b => @instDecidableAnd _ _ (keepsDec r a) (keepsDec r b)
  | .branch _ a b => @instDecidableAnd _ _ (keepsDec r a) (keepsDec r b)
  | .loop _ b => keepsDec r b

theorem eval_keep {w} {s : S} {d e : Dta w} {k : Nat} (r : Reg)
    (he : Eval s d k e) (hs : Keeps r s) : e.1 r=d.1 r := by
  induction he with
  | skip d => rfl
  | atom a d => exact (prim_frame a d hs.1).2 _ hs.2
  | seq a b ia ib => exact (ib hs.2).trans (ia hs.1)
  | yes h e ih => exact ih hs.1
  | no h e ih => exact ih hs.2
  | done h => rfl
  | more hg hb hr ib ir => exact (ir hs).trans (ib hs)

theorem iter_keep {w} (s : S) (hs : LoopFree s) (r : Reg) (hr : Keeps r s)
    (d : Dta w) (N : Nat) : (iterateFree s d N).1 r=d.1 r := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact (eval_keep r (runFree_eval s (iterateFree s d N) hs).1 hr).trans ih

theorem iter_mem {w} (s : S) (hs : LoopFree s) (hr : Safe s)
    (d : Dta w) (N : Nat) : (iterateFree s d N).2=d.2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact ((eval_frame (runFree_eval s (iterateFree s d N) hs).1 hr).1).trans ih

theorem toNat_add_noWrap {w} (x y : BitVec w) (h : x.toNat+y.toNat < 2^w) :
    (x+y).toNat=x.toNat+y.toNat := by simp [BitVec.toNat_add,Nat.mod_eq_of_lt h]

theorem rareEval {w} (d : Dta w) (D : Nat) (hD : D < 2^w) (hR : (d.1 3).toNat=D)
    (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1) :
    ∃ k e, Eval rareCode d k e ∧ k ≤ (size scanBody+2)*D+3 ∧
      e=iterateFree scanBody ((put 45 0).eval d) D := by
  let a := (put 45 0).eval d
  let st := iterateFree scanBody a
  have hreg3 (i : Nat) : ((st i).1 3).toNat=D := by
    rw [iter_keep _ scan_free _ (by decide)]; simpa [a,put,p,Prim.eval,Function.update] using hR
  have hreg0 (i : Nat) : (st i).1 0=0 := by
    rw [iter_keep _ scan_free _ (by decide)]; simpa [a,put,p,Prim.eval,Function.update] using h0
  have hreg1 (i : Nat) : ((st i).1 1).toNat=1 := by
    rw [iter_keep _ scan_free _ (by decide)]; simpa [a,put,p,Prim.eval,Function.update] using h1
  have hc (i : Nat) (hi : i ≤ D) : ((st i).1 45).toNat=i := by
    induction i with
    | zero =>
      change (((put 45 0).eval d).1 45).toNat = 0
      simp [put,p,Prim.eval,Function.update]
    | succ i ih =>
      change ((scanNext (st i)).1 45).toNat = i+1
      rw [(scanNext_spec _ (hreg0 i)).1,toNat_add_noWrap,ih (by omega),hreg1]
      · rw [ih (by omega),hreg1]; omega
  let cost (i : Nat) := (runFree scanBody (st i)).1
  have he := eval_loop_costs (c:=ltc 45 3) (b:=scanBody) D cost st
    (fun i hi => by simp [Cond.test,ltc,hreg3,hc i (by omega),hi])
    (fun i _ => (runFree_eval scanBody (st i) scan_free).1)
    (by simp [Cond.test,ltc,hreg3,hc D (le_refl _)])
  have hsum : (∑ i ∈ Finset.range D,cost i) ≤ D*size scanBody := by
    calc
      _ ≤ ∑ _i ∈ Finset.range D,size scanBody := Finset.sum_le_sum (fun i _=> (runFree_eval scanBody (st i) scan_free).2)
      _ = _ := by simp
  refine ⟨1+((∑ i ∈ Finset.range D,cost i)+2*D+2),st D,?_,?_,rfl⟩
  · exact Eval.seq (Eval.atom _ d) he
  · rw [Nat.add_mul,Nat.mul_comm (size scanBody) D]; omega

end LCRChoose
namespace LCRChoose
open LCRCode
@[irreducible] def afterChunks {w} (d : Dta w) := iterateFree chunkBody (preState d) 48
def fallback {w} (d : Dta w) : Prop := ¬((afterChunks d).1 43).toNat < ((afterChunks d).1 15).toNat

theorem takeColor_spec {w} (d : Dta w) :
    (runAtoms takeColorAtoms d).1 19=d.2 (d.2 (d.1 8+d.1 18)+d.1 43) := by
  simp [runAtoms,takeColorAtoms,plus,rd,p,Prim.eval,Function.update]

theorem chooseFrom {w} (d a b : Dta w) (kc : Nat)
    (hp : Eval (atoms prefixAtoms) d prefixAtoms.length a)
    (hc : Eval (repeatStmt chunkBody 48) a kc b) (hbound : kc ≤ 48*size chunkBody)
    (D : Nat) (hD : D < 2^w) (hR : (d.1 3).toNat=D)
    (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1) :
    ∃ k e, Eval chooseCode d k e ∧
    k ≤ 1000*(1+if (b.1 43).toNat < (b.1 15).toNat then 0 else D) ∧
    e.2=d.2 ∧ (∀ i, ¬safeReg i → e.1 i=d.1 i) ∧
    (if (b.1 43).toNat < (b.1 15).toNat
      then e.1 19=b.2 (b.2 (b.1 8+b.1 18)+b.1 43)
      else e=iterateFree scanBody ((put 45 0).eval b) D) := by
  have hpre := eval_frame hp prefix_safe
  have hchunks := eval_frame hc (repeatSafe _ chunk_safe 48)
  have hkeep (i : Reg) (hi : ¬safeReg i) : b.1 i=d.1 i :=
    (hchunks.2 i hi).trans (hpre.2 i hi)
  by_cases h : (b.1 43).toNat < (b.1 15).toNat
  · let e := runAtoms takeColorAtoms b
    have he := Eval.seq hp (Eval.seq hc (Eval.yes (c:=ltc 43 15) (b:=rareCode)
      (by simp [Cond.test,ltc,h]) (atoms_eval takeColorAtoms b)))
    have hf := eval_frame he choose_safe
    refine ⟨prefixAtoms.length+(kc+(1+takeColorAtoms.length)),e,he,?_,hf.1,hf.2,?_⟩
    · have hsize : 48*size chunkBody+prefixAtoms.length+1+takeColorAtoms.length ≤ 1000 := by decide
      simp [h]; omega
    · simpa [h,e] using takeColor_spec b
  · have h0' : b.1 0=0 := (hkeep 0 (by decide)).trans h0
    have h1' : (b.1 1).toNat=1 := by rw [hkeep 1 (by decide)]; exact h1
    have hR' : (b.1 3).toNat=D := by rw [hkeep 3 (by decide)]; exact hR
    obtain ⟨kr,e,hr,hrbound,hre⟩ := rareEval b D hD hR' h0' h1'
    have he := Eval.seq hp (Eval.seq hc (Eval.no (c:=ltc 43 15) (a:=atoms takeColorAtoms)
      (by simp [Cond.test,ltc,h]) hr))
    have hf := eval_frame he choose_safe
    refine ⟨prefixAtoms.length+(kc+(1+kr+1)),e,he,?_,hf.1,hf.2,?_⟩
    · have hsize : 48*size chunkBody+prefixAtoms.length+5 ≤ 1000 := by decide
      have hrsize : size scanBody+2 ≤ 1000 := by decide
      have hm := Nat.mul_le_mul_right D hrsize
      simp [h,Nat.mul_add]; omega
    · simpa [h] using hre

theorem chooseEval {w} (d : Dta w) (D : Nat) (hD : D < 2^w) (hR : (d.1 3).toNat=D)
    (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1) :
    ∃ k e, Eval chooseCode d k e ∧
    k ≤ 1000*(1+if ((afterChunks d).1 43).toNat < ((afterChunks d).1 15).toNat then 0 else D) ∧
    e.2=d.2 ∧ (∀ i, ¬safeReg i → e.1 i=d.1 i) ∧
    (if ((afterChunks d).1 43).toNat < ((afterChunks d).1 15).toNat
      then e.1 19=(afterChunks d).2 ((afterChunks d).2 ((afterChunks d).1 8+(afterChunks d).1 18)+(afterChunks d).1 43)
      else e=iterateFree scanBody ((put 45 0).eval (afterChunks d)) D) := by
  obtain ⟨kc,hc,hbound⟩ := repeatFree_eval chunkBody chunk_free 48 (preState d)
  unfold afterChunks
  exact chooseFrom d (preState d) (iterateFree chunkBody (preState d) 48) kc (atoms_eval prefixAtoms d) hc hbound D hD hR h0 h1
end LCRChoose
namespace LCRChoose
open LCRCode
def CounterFree {w} (d:Dta w) (i:Nat) : Prop :=
  (d.2 (d.1 33+BitVec.ofNat w i)).toNat < (d.1 4).toNat ∧
  (d.2 (d.1 34+BitVec.ofNat w i)).toNat < (d.1 4).toNat

theorem rareResult {w} (d : Dta w) (D c : Nat) (hD : D < 2^w) (hcD : c < D)
    (hR : (d.1 3).toNat=D) (hinit : d.1 19=d.1 3)
    (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1)
    (hfree : CounterFree d c) (hmin : ∀ i < c, ¬CounterFree d i) :
    ((iterateFree scanBody ((put 45 0).eval d) D).1 19).toNat=c := by
  let a := (put 45 0).eval d
  let st := iterateFree scanBody a
  have hk (i : Nat) (r : Reg) (hr : Keeps r scanBody) (hr' : r≠45) : (st i).1 r=d.1 r := by
    rw [iter_keep _ scan_free _ hr]
    simp [a,put,p,Prim.eval,Function.update_of_ne hr']
  have hmem (i : Nat) : (st i).2=d.2 := by
    rw [iter_mem _ scan_free scan_safe]; rfl
  have hreg0 (i : Nat) : (st i).1 0=0 := (hk i 0 (by decide) (by decide)).trans h0
  have hreg1 (i : Nat) : ((st i).1 1).toNat=1 := by rw [hk i 1 (by decide) (by decide),h1]
  have hreg3 (i : Nat) : (st i).1 3=d.1 3 := hk i 3 (by decide) (by decide)
  have hi45 (i : Nat) (hi : i ≤ D) : ((st i).1 45).toNat=i := by
    induction i with
    | zero =>
      change (((put 45 0).eval d).1 45).toNat=0
      simp [put,p,Prim.eval,Function.update]
    | succ i ih =>
      change ((scanNext (st i)).1 45).toNat=i+1
      rw [(scanNext_spec _ (hreg0 i)).1,toNat_add_noWrap,ih (by omega),hreg1]
      · rw [ih (by omega),hreg1]; omega
  have hiword (i : Nat) (hi : i ≤ D) : (st i).1 45=BitVec.ofNat w i := by
    apply BitVec.eq_of_toNat_eq
    rw [hi45 i hi,LCRNative.ofNat_toNat_lt (by omega)]
  have hfree' (i : Nat) (hi : i ≤ D) :
      ((st i).2 ((st i).1 33+(st i).1 45)).toNat < ((st i).1 4).toNat ∧
      ((st i).2 ((st i).1 34+(st i).1 45)).toNat < ((st i).1 4).toNat ↔ CounterFree d i := by
    rw [hmem,hk i 33 (by decide) (by decide),hk i 34 (by decide) (by decide),hk i 4 (by decide) (by decide),hiword i hi]
    rfl
  have hsent (i : Nat) (hi : i ≤ c) : (st i).1 19=d.1 3 := by
    induction i with
    | zero =>
      change ((put 45 0).eval d).1 19=d.1 3
      simpa [put,p,Prim.eval,Function.update] using hinit
    | succ i ih =>
      change (scanNext (st i)).1 19=d.1 3
      rw [(scanNext_spec _ (hreg0 i)).2]
      have hf := hmin i (by omega)
      have hf' := mt (hfree' i (by omega)).mp hf
      simp [hf',ih (by omega)]
  have hhit : (st (c+1)).1 19=BitVec.ofNat w c := by
    change (scanNext (st c)).1 19=_
    rw [(scanNext_spec _ (hreg0 c)).2,if_pos ⟨(hsent c (le_refl _)).trans (hreg3 c).symm,(hfree' c (by omega)).mpr hfree⟩,hiword c (by omega)]
  have hneq : BitVec.ofNat w c≠d.1 3 := by
    intro he
    have h := congrArg BitVec.toNat he
    rw [LCRNative.ofNat_toNat_lt (by omega),hR] at h
    omega
  have hafter (i : Nat) (hi : c+1 ≤ i) (hiD : i ≤ D) : (st i).1 19=BitVec.ofNat w c := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i=c
      · subst i; exact hhit
      · have hp := ih (by omega) (by omega)
        change (scanNext (st i)).1 19=_
        rw [(scanNext_spec _ (hreg0 i)).2,if_neg]
        · exact hp
        · intro h; exact hneq (hp.symm.trans (h.1.trans (hreg3 i)))
  change ((st D).1 19).toNat=c
  rw [hafter D (by omega) (le_refl _),LCRNative.ofNat_toNat_lt (by omega)]
end LCRChoose
namespace LCRChoose
open LCRCode
def chunkIndex {w} (mask : BitVec w) (off b : Nat) :=
  ((LCRAdvice.firstFree (mask.extractLsb' off b)).map Fin.val).getD b

theorem chunkIndex_le {w} (mask : BitVec w) (off b : Nat) :
    chunkIndex mask off b ≤ b := LCRBridge.firstFreeValue_le _

theorem chunkIndex_bit {w} (mask : BitVec w) (off b : Nat)
    (h : chunkIndex mask off b < b) :
    mask.getLsbD (off+chunkIndex mask off b)=false := by
  unfold chunkIndex at *
  cases he : LCRAdvice.firstFree (mask.extractLsb' off b) with
  | none => simp [he] at h
  | some i =>
    simp [he]
    have hb := LCRAdvice.firstFree_some _ i he
    rw [BitVec.getLsbD_extractLsb'] at hb
    simpa [i.isLt] using hb

theorem chunkIndex_earliest {w} (mask : BitVec w) (off b j : Nat)
    (hj : j < chunkIndex mask off b) :
    mask.getLsbD (off+j)=true := by
  have hjb : j < b := hj.trans_le (chunkIndex_le ..)
  unfold chunkIndex at hj
  cases he : LCRAdvice.firstFree (mask.extractLsb' off b) with
  | none =>
    have hb := LCRAdvice.firstFree_none _ he ⟨j,hjb⟩
    simpa [BitVec.getLsbD_extractLsb',hjb] using hb
  | some i =>
    have hji : (⟨j,hjb⟩ : Fin b) < i := by change j < i.val; simpa [he] using hj
    have hb := LCRBridge.firstFree_earliest _ i he ⟨j,hjb⟩ hji
    simpa [BitVec.getLsbD_extractLsb',hjb] using hb

theorem chunkWord_extract {w} (d : Dta w) (b : Nat)
    (hm : (d.1 14).toNat=2^b-1) :
    (chunkWord d).toNat=((d.1 38).extractLsb' (d.1 39).toNat b).toNat := by
  unfold chunkWord
  change (((d.1 38) >>> (d.1 39).toNat) &&& d.1 14).toNat = _
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,hm,Nat.and_two_pow_sub_one_eq_mod,BitVec.extractLsb'_toNat]

-- Table entries are actual first-free offsets for every b-bit word.
def FreeRep {w} (d : Dta w) (b : Nat) : Prop :=
  ∀ x : Fin (2^b), (d.2 (d.1 12+BitVec.ofNat w x.val)).toNat =
    ((LCRAdvice.firstFree (BitVec.ofNat b x.val)).map Fin.val).getD b

theorem freeValue_exact {w} (d : Dta w) (b : Nat)
    (hm : (d.1 14).toNat=2^b-1) (hr : FreeRep d b) :
    (freeValue d).toNat=chunkIndex (d.1 38) (d.1 39).toNat b := by
  let x := ((d.1 38).extractLsb' (d.1 39).toNat b)
  have hword : chunkWord d=BitVec.ofNat w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [LCRNative.ofNat_toNat_lt]
    · exact chunkWord_extract d b hm
    · rw [← chunkWord_extract d b hm]; exact (chunkWord d).isLt
  unfold freeValue chunkIndex
  rw [hword, hr ⟨x.toNat,x.isLt⟩]
  change ((LCRAdvice.firstFree (BitVec.ofNat b x.toNat)).map Fin.val).getD b = ((LCRAdvice.firstFree x).map Fin.val).getD b
  simp
end LCRChoose

namespace LCRChoose
open LCRCode

-- For an arbitrary mask whose first n bits have first zero t (t=n means
-- none), this fixed 48-invocation program picks exactly that t.
theorem chunkResultN {w} (d : Dta w) (N b n t : Nat)
    (hb : 0 < b) (hcover : n ≤ N*b) (hfit : (N+1)*b < 2^w)
    (h13 : (d.1 13).toNat=b) (h14 : (d.1 14).toNat=2^b-1)
    (h15 : (d.1 15).toNat=n) (h39 : (d.1 39).toNat=0)
    (h43 : d.1 43=d.1 15) (h0 : d.1 0=0) (hFree : FreeRep d b)
    (ht : t ≤ n) (hbefore : ∀ j < t,(d.1 38).getLsbD j=true)
    (hzero : t < n → (d.1 38).getLsbD t=false) :
    ((iterateFree chunkBody d N).1 43).toNat=t := by
  let st := iterateFree chunkBody d
  have hk (i : Nat) (r : Reg) (hr : Keeps r chunkBody) : (st i).1 r=d.1 r :=
    iter_keep chunkBody chunk_free r hr d i
  have hmem (i : Nat) : (st i).2=d.2 := iter_mem _ chunk_free chunk_safe _ _
  have h0' (i : Nat) : (st i).1 0=0 := (hk i 0 (by decide)).trans h0
  have h13' (i : Nat) : ((st i).1 13).toNat=b := by rw [hk i 13 (by decide),h13]
  have h15' (i : Nat) : ((st i).1 15).toNat=n := by rw [hk i 15 (by decide),h15]
  have h38' (i : Nat) : (st i).1 38=d.1 38 := hk i 38 (by decide)
  have hoff (i:Nat) (hi:i ≤ N) : ((st i).1 39).toNat=i*b := by
    induction i with
    | zero => simpa [st,iterateFree] using h39
    | succ i ih =>
      change ((chunkNext (st i)).1 39).toNat=(i+1)*b
      rw [(chunkNext_spec _ (h0' i)).1,toNat_add_noWrap,ih (by omega),h13',Nat.succ_mul]
      have hmul : (i+1)*b ≤ (N+1)*b := Nat.mul_le_mul_right _ (by omega)
      rw [ih (by omega),h13']
      rw [Nat.succ_mul] at hmul
      omega
  have hvalue (i : Nat) (hi:i ≤ N) : (freeValue (st i)).toNat=chunkIndex (d.1 38) (i*b) b := by
    rw [freeValue_exact (st i) b (by rw [hk i 14 (by decide),h14]) (by
      intro x; rw [hmem,hk i 12 (by decide)]; exact hFree x)]
    rw [h38',hoff i hi]
  have hstep (i : Nat) (hi:i < N) :
      ((st (i+1)).1 43).toNat =
        if ((st i).1 43).toNat=n ∧ chunkIndex (d.1 38) (i*b) b < b ∧
          i*b+chunkIndex (d.1 38) (i*b) b<n
        then i*b+chunkIndex (d.1 38) (i*b) b else ((st i).1 43).toNat := by
    let v := chunkIndex (d.1 38) (i*b) b
    have hsum : ((st i).1 39+freeValue (st i)).toNat=i*b+v := by
      rw [toNat_add_noWrap,hoff i (by omega),hvalue i (by omega)]
      rw [hoff i (by omega),hvalue i (by omega)]
      have hv := chunkIndex_le (d.1 38) (i*b) b
      have hh := Nat.mul_le_mul_right b (show i+1≤(N+1) by omega)
      rw [Nat.succ_mul] at hh
      omega
    have heq : (st i).1 43=(st i).1 15 ↔ ((st i).1 43).toNat=n := by
      constructor
      · intro he; rw [he,h15']
      · intro he; apply BitVec.eq_of_toNat_eq; rw [he,h15']
    change ((chunkNext (st i)).1 43).toNat=_
    rw [(chunkNext_spec _ (h0' i)).2]
    by_cases hcond : ((st i).1 43).toNat=n ∧ v < b ∧ i*b+v < n
    · have hh : (st i).1 43=(st i).1 15 ∧ (freeValue (st i)).toNat < ((st i).1 13).toNat ∧
          ((st i).1 39+freeValue (st i)).toNat < ((st i).1 15).toNat := by
        rw [heq,hvalue i (by omega),h13',hsum,h15']; exact hcond
      rw [if_pos hh,if_pos hcond,hsum]
    · have hh : ¬((st i).1 43=(st i).1 15 ∧ (freeValue (st i)).toNat < ((st i).1 13).toNat ∧
          ((st i).1 39+freeValue (st i)).toNat < ((st i).1 15).toNat) := by
        rw [heq,hvalue i (by omega),h13',hsum,h15']; exact hcond
      rw [if_neg hh,if_neg hcond]
  have hsel (i:Nat) (hi:i ≤ N) :
      ((st i).1 43).toNat = if t < i*b ∧ t < n then t else n := by
    induction i with
    | zero => simp [st,iterateFree,h43,h15]
    | succ i ih =>
      let v := chunkIndex (d.1 38) (i*b) b
      rw [hstep i (by omega),ih (by omega)]
      change (if (if t < i*b ∧ t < n then t else n)=n ∧ v < b ∧ i*b+v < n
        then i*b+v else if t < i*b ∧ t < n then t else n) =
        (if t < (i+1)*b ∧ t < n then t else n)
      rw [Nat.succ_mul]
      by_cases hprev : t < i*b ∧ t < n
      · have hn : t≠n := ne_of_lt hprev.2
        have hnext : t < i*b+b ∧ t < n := by omega
        simp [hprev,hnext,hn]
      · by_cases hnext : t < i*b+b ∧ t < n
        · have htlo : i*b ≤ t := by omega
          have hv : v=t-i*b := by
            apply Nat.le_antisymm
            · by_contra! hgt
              have hbit := chunkIndex_earliest (d.1 38) (i*b) b (t-i*b) hgt
              rw [show i*b+(t-i*b)=t by omega,hzero hnext.2] at hbit
              contradiction
            · by_contra! hlt
              have hbit := chunkIndex_bit (d.1 38) (i*b) b (by omega : v < b)
              rw [hbefore (i*b+v) (by omega)] at hbit
              contradiction
          have hc : v < b ∧ i*b+v < n := by omega
          simp [hprev,hnext,hc.1,hc.2,hv,htlo] <;> omega
        · have hn : ¬(v < b ∧ i*b+v < n) := by
            rintro ⟨hv,hidx⟩
            have hlt : i*b+v < t := by omega
            have hbit := chunkIndex_bit (d.1 38) (i*b) b hv
            rw [hbefore (i*b+v) hlt] at hbit
            contradiction
          simp [hprev,hnext,hn]
  have hlast := hsel N (by omega)
  have he : (if t < N*b ∧ t < n then t else n)=t := by
    by_cases hh : t < n
    · have hh' : t < N*b ∧ t < n := by omega
      simp [hh']
    · have he : t=n := by omega
      simp [hh,he]
  exact hlast.trans he

theorem chunkResult {w} (d : Dta w) (b n t : Nat)
    (hb : 0 < b) (hcover : n ≤ 48*b) (hfit : 49*b < 2^w)
    (h13 : (d.1 13).toNat=b) (h14 : (d.1 14).toNat=2^b-1)
    (h15 : (d.1 15).toNat=n) (h39 : (d.1 39).toNat=0)
    (h43 : d.1 43=d.1 15) (h0 : d.1 0=0) (hFree : FreeRep d b)
    (ht : t ≤ n) (hbefore : ∀ j < t,(d.1 38).getLsbD j=true)
    (hzero : t < n → (d.1 38).getLsbD t=false) :
    ((iterateFree chunkBody d 48).1 43).toNat=t :=
  chunkResultN d 48 b n t hb hcover hfit h13 h14 h15 h39 h43 h0 hFree ht hbefore hzero

end LCRChoose
namespace LCRChoose
open LCRCode

theorem find_ofFn_first {α : Type} {n : Nat} (f : Fin n→α) (q : α→Bool) (i : Fin n)
    (h : q (f i)=true) (hmin : ∀ j < i, q (f j)=false) :
    (List.ofFn f).find? q=some (f i) := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨h, (List.ofFn f).take i.val, (List.ofFn f).drop (i.val+1), ?_,?_⟩
  · have hi : i.val < (List.ofFn f).length := by simp [i.isLt]
    have hd := List.drop_eq_getElem_cons hi
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn f),hd]
    simp
  · intro a ha
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
    have hj' : j < i.val := by simpa [List.length_take,i.isLt] using hj
    have hval : ((List.ofFn f).take i.val).getD j (f i)=f ⟨j,by omega⟩ := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt,hj',List.getElem?_ofFn,show j < n by omega]
    have he' : a=f ⟨j,by omega⟩ := by
      rw [← hval,← he]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [he']
    simpa using hmin ⟨j,by omega⟩ hj'

theorem find_ofFn_none {α : Type} {n} (f : Fin n→α) (q : α→Bool)
    (h : ∀ j, q (f j)=false) : (List.ofFn f).find? q=none := by
  apply List.find?_eq_none.mpr
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  simp [h]

def CountRep {w D} (d : Dta w) (L R : Fin D→Nat) : Prop :=
  ∀ c : Fin D,
    (d.2 (leftCountBase d+BitVec.ofNat w c.val)).toNat=L c ∧
    (d.2 (rightCountBase d+BitVec.ofNat w c.val)).toNat=R c

def MaskRep {w D n} (d : Dta w) (f : Fin n→Fin D) (available : Fin D→Bool) : Prop :=
  ∀ j : Fin n,
    (BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD j.val= !(available (f j))

def StringRep {w D n} (d : Dta w) (f : Fin n→Fin D) : Prop :=
  ∀ j : Fin n, (d.2 (d.2 (d.1 8+d.1 18)+BitVec.ofNat w j.val)).toNat=(f j).val

theorem afterChunks_keep {w} (d : Dta w) (r:Reg) (hr:Keeps r chunkBody) :
    (afterChunks d).1 r=(preState d).1 r := by
  unfold afterChunks
  exact iter_keep chunkBody chunk_free r hr (preState d) 48

theorem afterChunks_mem {w} (d : Dta w) : (afterChunks d).2=(preState d).2 := by
  unfold afterChunks
  exact iter_mem chunkBody chunk_free chunk_safe (preState d) 48

theorem choiceAfter {w} (d : Dta w) (D b n t : Nat)
    (hD : D < 2^w) (hb : 0 < b) (hcover : n ≤ 48*b) (hfit : 49*b < 2^w)
    (hR : (d.1 3).toNat=D) (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1)
    (h13 : (d.1 13).toNat=b) (h14 : (d.1 14).toNat=2^b-1) (h15 : (d.1 15).toNat=n)
    (hFree : FreeRep d b) (ht : t ≤ n)
    (hbefore : ∀ j < t,(BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD j=true)
    (hzero : t < n → (BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD t=false) :
    ∃ k e, Eval chooseCode d k e ∧ k ≤ 1000*(1+if t < n then 0 else D) ∧
      e.2=d.2 ∧ (∀ i, ¬safeReg i → e.1 i=d.1 i) ∧
      (if t < n then e.1 19=d.2 (d.2 (d.1 8+d.1 18)+BitVec.ofNat w t)
        else e=iterateFree scanBody ((put 45 0).eval (afterChunks d)) D) := by
  let a := preState d
  let z := afterChunks d
  have hp := preState_spec d h0
  have hk (r : Reg) (hr : ¬safeReg r) : a.1 r=d.1 r :=
    (eval_frame (atoms_eval prefixAtoms d) prefix_safe).2 r hr
  have hm : a.2=d.2 := (eval_frame (atoms_eval prefixAtoms d) prefix_safe).1
  have hkeep (r : Reg) (hr : Keeps r chunkBody) : z.1 r=a.1 r :=
    afterChunks_keep d r hr
  have hzmem : z.2=d.2 := (afterChunks_mem d).trans hm
  have hA13 : (a.1 13).toNat=b := by rw [hk 13 (by decide),h13]
  have hA14 : (a.1 14).toNat=2^b-1 := by rw [hk 14 (by decide),h14]
  have hA15 : (a.1 15).toNat=n := by rw [hk 15 (by decide),h15]
  have hA39 : (a.1 39).toNat=0 := by rw [hp.2.2.2.1]; simp
  have hA43 : a.1 43=a.1 15 := by rw [hp.2.2.2.2.1,hk 15 (by decide)]
  have hA0 : a.1 0=0 := by rw [hk 0 (by decide),h0]
  have hAF : FreeRep a b := by intro x; rw [hm,hk 12 (by decide)]; exact hFree x
  have hAbefore : ∀ j < t,(a.1 38).getLsbD j=true := by rw [hp.2.2.1]; exact hbefore
  have hAzero : t < n → (a.1 38).getLsbD t=false := by rw [hp.2.2.1]; exact hzero
  have ht' : (z.1 43).toNat=t := by
    have hc := chunkResult a b n t hb hcover hfit hA13 hA14 hA15 hA39 hA43 hA0 hAF ht hAbefore hAzero
    dsimp only [z,a] at hc ⊢
    unfold afterChunks
    exact hc
  have hn' : (z.1 15).toNat=n := by rw [hkeep 15 (by decide),hk 15 (by decide),h15]
  have hword : z.1 43=BitVec.ofNat w t := by
    apply BitVec.eq_of_toNat_eq
    rw [ht',LCRNative.ofNat_toNat_lt]
    omega
  obtain ⟨k,e,he,hcost,heMem,hframe,hres⟩ := chooseEval d D hD hR h0 h1
  change k ≤ 1000*(1+if (z.1 43).toNat < (z.1 15).toNat then 0 else D) at hcost
  rw [ht',hn'] at hcost
  refine ⟨k,e,he,hcost,heMem,hframe,?_⟩
  change (if (z.1 43).toNat < (z.1 15).toNat then _ else _) at hres
  rw [ht',hn'] at hres
  by_cases hh : t < n
  · rw [if_pos hh] at hres ⊢
    rw [hzmem,hkeep 8 (by decide),hkeep 18 (by decide),hk 8 (by decide),hk 18 (by decide),hword] at hres
    exact hres
  · rw [if_neg hh] at hres ⊢; exact hres

end LCRChoose
namespace LCRChoose
open LCRCode

theorem leastTrue {n : Nat} (q : Fin n→Bool) :
    (∃ i : Fin n, q i=true) →
    ∃ i : Fin n, q i=true ∧ ∀ j < i,q j=false := by
  intro h
  classical
  let s := (Finset.univ : Finset (Fin n)).filter (fun i => q i=true)
  obtain ⟨i,hi⟩ := h
  have hs : s.Nonempty := ⟨i,by simp [s,hi]⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2,?_⟩
  intro j hj
  cases hq : q j with
  | false => rfl
  | true =>
    have hm : j∈s := by simp [s,hq]
    exact False.elim (not_lt_of_ge (Finset.min'_le s j hm) hj)

def avail {D} (cap : Nat) (L R : Fin D→Nat) (c : Fin D) : Bool :=
  decide (L c < cap ∧ R c < cap)

def orderedChoice {D n} (f : Fin n→Fin D) (q : Fin D→Bool) : Option (Fin D) :=
  match (List.ofFn f).find? q with
  | some c => some c
  | none => (List.ofFn (fun c : Fin D=>c)).find? q

theorem choice_correct {w} (d : Dta w) (D b n cap : Nat)
    (f : Fin n→Fin D) (L R : Fin D→Nat)
    (hD : D < 2^w) (hb : 0 < b) (hcover : n ≤ 48*b) (hfit : 49*b < 2^w)
    (hR : (d.1 3).toNat=D) (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1)
    (hcap : (d.1 4).toNat=cap)
    (h13 : (d.1 13).toNat=b) (h14 : (d.1 14).toNat=2^b-1) (h15 : (d.1 15).toNat=n)
    (hFree : FreeRep d b) (hCount : CountRep d L R)
    (hMask : MaskRep d f (avail cap L R)) (hStr : StringRep d f)
    (hExists : ∃ c : Fin D, avail cap L R c=true) :
    ∃ (k : Nat) (e : Dta w) (c : Fin D), Eval chooseCode d k e ∧
      k ≤ 1000*(1+if (List.ofFn f).find? (avail cap L R)=none then D else 0) ∧
      orderedChoice f (avail cap L R)=some c ∧ (e.1 19).toNat=c.val ∧
      e.2=d.2 ∧ (∀ i, ¬safeReg i → e.1 i=d.1 i) := by
  by_cases h : ∃ j : Fin n, avail cap L R (f j)=true
  · obtain ⟨j,hj,hm⟩ := leastTrue (fun i => avail cap L R (f i)) h
    have hbefore (i : Nat) (hi : i < j.val) :
        (BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD i=true := by
      have hmi := hm (⟨i,by omega⟩ : Fin n) (by exact hi)
      simpa [hmi] using hMask ⟨i,by omega⟩
    have hz : (BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD j.val=false := by
      simpa [hj] using hMask j
    obtain ⟨k,e,he,hcost,hmem,hframe,hr⟩ := choiceAfter d D b n j.val hD hb hcover hfit hR h0 h1
      h13 h14 h15 hFree (Nat.le_of_lt j.isLt) hbefore (fun _=>hz)
    have hfind := find_ofFn_first f (avail cap L R) j hj hm
    rw [if_pos j.isLt] at hr hcost
    refine ⟨k,e,f j,he,?_,?_,?_,hmem,hframe⟩
    · simp [hfind,hcost]
    · simp [orderedChoice,hfind]
    · rw [hr]; exact hStr j
  · have hn : ∀ i : Fin n, avail cap L R (f i)=false := by
      intro i
      cases hh : avail cap L R (f i) with
      | false => rfl
      | true => exact False.elim (h ⟨i,hh⟩)
    have hbefore (i : Nat) (hi : i < n) :
        (BitVec.or (d.2 (leftMaskAddr d)) (d.2 (rightMaskAddr d))).getLsbD i=true := by simpa [hn ⟨i,hi⟩] using hMask ⟨i,hi⟩
    obtain ⟨k,e,he,hcost,hmem,hframe,hr⟩ := choiceAfter d D b n n hD hb hcover hfit hR h0 h1
      h13 h14 h15 hFree (le_refl _) hbefore (fun h=>False.elim (lt_irrefl _ h))
    simp only [lt_irrefl,if_false] at hr hcost
    obtain ⟨c,hc,hmin⟩ := leastTrue (avail cap L R) hExists
    let a := preState d
    let z := afterChunks d
    have hp := preState_spec d h0
    have hk (r : Reg) (h : ¬safeReg r) : a.1 r=d.1 r :=
      (eval_frame (atoms_eval prefixAtoms d) prefix_safe).2 r h
    have hkeep (r : Reg) (h : Keeps r chunkBody) : z.1 r=a.1 r := afterChunks_keep d r h
    have hzmem : z.2=d.2 := (afterChunks_mem d).trans (eval_frame (atoms_eval prefixAtoms d) prefix_safe).1
    have hf (i : Fin D) : CounterFree z i.val ↔ avail cap L R i=true := by
      unfold CounterFree avail
      rw [hzmem,hkeep 33 (by decide),hkeep 34 (by decide),hp.1,hp.2.1,
          hkeep 4 (by decide),hk 4 (by decide),hcap,(hCount i).1,(hCount i).2]
      simp
    have hR' : (z.1 3).toNat=D := by rw [hkeep 3 (by decide),hk 3 (by decide),hR]
    have h0' : z.1 0=0 := by rw [hkeep 0 (by decide),hk 0 (by decide),h0]
    have h1' : (z.1 1).toNat=1 := by rw [hkeep 1 (by decide),hk 1 (by decide),h1]
    have h19 : z.1 19=z.1 3 := by rw [hkeep 19 (by decide),hkeep 3 (by decide),hp.2.2.2.2.2,hk 3 (by decide)]
    have hrare := rareResult z D c.val hD c.isLt hR' h19 h0' h1' ((hf c).mpr hc)
      (fun i hi => by
        have hh := hmin ⟨i,hi.trans c.isLt⟩ (by exact hi)
        exact fun hf' => by have hcontra := (hf ⟨i,hi.trans c.isLt⟩).mp hf'; simp [hh] at hcontra)
    have hfind := find_ofFn_none f (avail cap L R) hn
    have hfind2 := find_ofFn_first (fun c : Fin D=>c) (avail cap L R) c hc hmin
    refine ⟨k,e,c,he,?_,?_,?_,hmem,hframe⟩
    · simpa [hfind] using hcost
    · simp [orderedChoice,hfind,hfind2]
    · rw [hr]
      exact hrare
end LCRChoose
namespace LCRChoose
open LCRCode LCRGreedy

theorem avail_eq {E : Type} [DecidableEq E] [Fintype E] {D}
    (pos : Ends E) (st : State E D) (e : E) (c : Fin D) :
    avail (cap D) (count pos st false (block D pos false e))
      (count pos st true (block D pos true e)) c = available pos st e c := by
  unfold avail available
  congr 1
  apply propext
  constructor
  · rintro ⟨hL,hR⟩ s
    cases s <;> assumption
  · intro h
    exact ⟨h false,h true⟩

theorem choice_greedy {E : Type} [DecidableEq E] [Fintype E] {D w}
    (d : Dta w) (pos : Ends E) (st : State E D) (edge : E)
    (n b : Nat) (f : Fin n→Fin D)
    (hd : 0 < D) (hinj : ∀ s, Function.Injective (pos s))
    (hD : D < 2^w) (hb : 0 < b) (hcover : n ≤ 48*b) (hfit : 49*b < 2^w)
    (hR : (d.1 3).toNat=D) (h0 : d.1 0=0) (h1 : (d.1 1).toNat=1)
    (hcap : (d.1 4).toNat=cap D)
    (h13 : (d.1 13).toNat=b) (h14 : (d.1 14).toNat=2^b-1) (h15 : (d.1 15).toNat=n)
    (hFree : FreeRep d b)
    (hCount : CountRep d (count pos st false (block D pos false edge)) (count pos st true (block D pos true edge)))
    (hMask : MaskRep d f (available pos st edge)) (hStr : StringRep d f) :
    ∃ (k : Nat) (e : Dta w) (c : Fin D), Eval chooseCode d k e ∧
      k ≤ 1000*(1+if (List.ofFn f).find? (available pos st edge)=none then D else 0) ∧
      maskedChoice pos st edge (List.ofFn f)=some c ∧ (e.1 19).toNat=c.val ∧
      e.2=d.2 ∧ (∀ i, ¬safeReg i → e.1 i=d.1 i) := by
  have ha : avail (cap D) (count pos st false (block D pos false edge))
      (count pos st true (block D pos true edge)) = available pos st edge := funext (avail_eq pos st edge)
  have he := available_exists hd pos hinj st edge
  obtain ⟨k,e,c,hev,hcost,hchosen,hr,hmem,hframe⟩ := choice_correct d D b n (cap D) f
    _ _ hD hb hcover hfit hR h0 h1 hcap h13 h14 h15 hFree hCount
      (by rwa [ha]) hStr (by rwa [ha])
  rw [ha] at hcost hchosen
  exact ⟨k,e,c,hev,hcost,hchosen,hr,hmem,hframe⟩

end LCRChoose
namespace LCRChoose
theorem shiftLeft_nat {w} (x : BitVec w) (h : Nat) (hf : x.toNat*2^h < 2^w) :
    (BitVec.shiftLeft x h).toNat=x.toNat*2^h := by
  change (x <<< h).toNat=_
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hf]

theorem counterBase_exact {w} (d : Dta w) (h D totalBlocks L R base : Nat)
    (hpow : D=2^h) (hh : (d.1 2).toNat=h) (ht : (d.1 5).toNat=totalBlocks)
    (hl : (d.1 16).toNat=L) (hr : (d.1 17).toNat=R) (hbase : (d.1 6).toNat=base)
    (hfit : base+(totalBlocks+R)*D+D < 2^w) (hL : L ≤ totalBlocks+R) :
    (leftCountBase d).toNat=base+L*D ∧ (rightCountBase d).toNat=base+(totalBlocks+R)*D := by
  have hpos : 0<D := by rw [hpow]; positivity
  have hm : L*D ≤ (totalBlocks+R)*D := Nat.mul_le_mul_right _ hL
  have hsum : (d.1 5+d.1 17).toNat=totalBlocks+R := by
    rw [toNat_add_noWrap,ht,hr]
    rw [ht,hr]
    have hh' : (totalBlocks+R)*1 ≤ (totalBlocks+R)*D := Nat.mul_le_mul_left _ (by omega)
    omega
  have hleft : (BitVec.shiftLeft (d.1 16) (d.1 2).toNat).toNat=L*D := by
    rw [shiftLeft_nat,hl,hh,←hpow]
    rw [hl,hh,←hpow];omega
  have hright : (BitVec.shiftLeft (d.1 5+d.1 17) (d.1 2).toNat).toNat=(totalBlocks+R)*D := by
    rw [shiftLeft_nat,hsum,hh,←hpow]
    rw [hsum,hh,←hpow];omega
  unfold leftCountBase rightCountBase
  constructor
  · rw [toNat_add_noWrap,hleft,hbase,Nat.add_comm]
    rw [hleft,hbase];omega
  · rw [toNat_add_noWrap,hright,hbase,Nat.add_comm]
    rw [hright,hbase];omega

end LCRChoose
namespace LCRChoose

theorem maskAddr_exact {w} (d : Dta w) (h D totalBlocks L R base u : Nat)
    (hpow : D=2^h) (hh : (d.1 2).toNat=h) (ht : (d.1 5).toNat=totalBlocks)
    (hl : (d.1 16).toNat=L) (hr : (d.1 17).toNat=R) (hbase : (d.1 7).toNat=base)
    (hu : (d.1 18).toNat=u) (hw : 2 ≤ w) (hshift : 4*h < 2^w)
    (hfit : base+(totalBlocks+R)*D^4+D^4 < 2^w) (hL : L ≤ totalBlocks+R) (hu' : u < D^4) :
    (leftMaskAddr d).toNat=base+L*D^4+u ∧ (rightMaskAddr d).toNat=base+(totalBlocks+R)*D^4+u := by
  have hD : 0<D := by rw [hpow]; positivity
  have hm := Nat.mul_le_mul_right (D^4) hL
  have hsum : (d.1 5+d.1 17).toNat=totalBlocks+R := by
    rw [toNat_add_noWrap,ht,hr]
    rw [ht,hr]
    have hpos : 0<D^4 := by positivity
    have hh' : (totalBlocks+R) * 1 ≤ (totalBlocks+R)*D^4 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 : (BitVec.ofNat w 2).toNat=2 := LCRNative.ofNat_toNat_lt (by
    have hp : 2^2 ≤ (2:Nat)^w := Nat.pow_le_pow_right (by decide) hw
    omega)
  have hs : (BitVec.shiftLeft (d.1 2) (BitVec.ofNat w 2).toNat).toNat=4*h := by
    rw [h2,shiftLeft_nat,hh]
    · norm_num; ring
    · rw [hh]; norm_num; omega
  have hp4 : D^4=2^(4*h) := by rw [hpow,←pow_mul,Nat.mul_comm]
  have hleft : (BitVec.shiftLeft (d.1 16) (BitVec.shiftLeft (d.1 2) (BitVec.ofNat w 2).toNat).toNat).toNat=L*D^4 := by
    rw [hs,shiftLeft_nat,hl,←hp4]
    rw [hl,←hp4];omega
  have hright : (BitVec.shiftLeft (d.1 5+d.1 17) (BitVec.shiftLeft (d.1 2) (BitVec.ofNat w 2).toNat).toNat).toNat=(totalBlocks+R)*D^4 := by
    rw [hs,shiftLeft_nat,hsum,←hp4]
    rw [hsum,←hp4];omega
  unfold leftMaskAddr rightMaskAddr
  constructor
  · rw [toNat_add_noWrap,toNat_add_noWrap,hleft,hbase,hu]
    · omega
    · rw [hleft,hbase]; omega
    · rw [toNat_add_noWrap,hleft,hbase,hu]
      · omega
      · rw [hleft,hbase]; omega
  · rw [toNat_add_noWrap,toNat_add_noWrap,hright,hbase,hu]
    · omega
    · rw [hright,hbase]; omega
    · rw [toNat_add_noWrap,hright,hbase,hu]
      · omega
      · rw [hright,hbase]; omega
end LCRChoose

namespace LCRUpdate
open LCRCode LCRNative
abbrev R := Fin 128
abbrev Dta (w : Nat) := Data 128 w
abbrev P := Prim 128
abbrev S := Stmt 128
def plus (d a b : R) : P := ⟨3,d,a,b,0⟩
def shift (d a b : R) : P := ⟨9,d,a,b,0⟩
def get (d a : R) : P := ⟨1,d,a,a,0⟩
def put (a b : R) : P := ⟨2,a,a,b,0⟩
def orp (d a b : R) : P := ⟨6,d,a,b,0⟩
def straight (ps : List P) : S := seqList (ps.map Stmt.atom)
def execute {w} (ps : List P) (d : Dta w) : Dta w := ps.foldl (fun d p => p.eval d) d
theorem straight_eval {w} (ps : List P) (d : Dta w) : Eval (straight ps) d ps.length (execute ps d) := by
  induction ps generalizing d with
  | nil => exact Eval.skip d
  | cons p ps ih =>
    have h := Eval.seq (Eval.atom p d) (ih (p.eval d))
    simpa [straight,seqList,execute,Nat.add_comm] using h

def blockReg (s : Bool) : R := if s then 17 else 16
def rankReg (s : Bool) : R := if s then 21 else 20
def offsetReg (s : Bool) : R := if s then 5 else 0
def counterPrefix (s : Bool) : List P :=
  [plus 64 (blockReg s) (offsetReg s),shift 65 64 2,plus 65 65 19,plus 65 65 6,
   get (rankReg s) 65,plus 66 (rankReg s) 1,put 65 66]
def setup : List P :=
  [plus 67 2 2,plus 68 67 67,shift 69 64 68,plus 69 69 7,
   plus 70 9 19,get 71 70,plus 70 70 1,get 72 70]
def body : List P :=
  [plus 73 10 71,get 74 73,plus 75 11 71,get 76 75,
   plus 77 69 74,get 78 77,shift 79 1 76,orp 78 78 79,
   put 77 78,plus 71 71 1]
def loop : S := .loop ⟨true,71,72⟩ (straight body)
def saturate : S := .seq (straight setup) loop
def sideCode (s : Bool) : S :=
  .seq (straight (counterPrefix s)) (.branch ⟨false,66,4⟩ saturate .skip)
def updateCode : S := .seq (sideCode false) (sideCode true)

def blockWord {w} (s : Bool) (d : Dta w) := d.1 (blockReg s)+d.1 (offsetReg s)
def countAddr {w} (s : Bool) (d : Dta w) :=
  (BitVec.shiftLeft (blockWord s d) (d.1 2).toNat + d.1 19)+d.1 6
def oldCount {w} (s : Bool) (d : Dta w) := d.2 (countAddr s d)
def newCount {w} (s : Bool) (d : Dta w) := oldCount s d + d.1 1

set_option maxHeartbeats 2000000 in
theorem prefix_spec {w} (s : Bool) (d : Dta w) :
    let e := execute (counterPrefix s) d
    e.1 64=blockWord s d ∧ e.1 65=countAddr s d ∧ e.1 (rankReg s)=oldCount s d ∧
      e.1 66=newCount s d ∧ e.2=Function.update d.2 (countAddr s d) (newCount s d) ∧
      (∀ i : R, i≠64 → i≠65 → i≠66 → i≠rankReg s → e.1 i=d.1 i) := by
  cases s <;>
    simp [counterPrefix,execute,plus,shift,get,put,Prim.eval,blockWord,countAddr,oldCount,newCount,
      blockReg,offsetReg,rankReg,Function.update_apply] <;> 
    intros <;> simp_all

def maskBlock {w} (d : Dta w) :=
  BitVec.shiftLeft (d.1 64) ((d.1 2+d.1 2)+(d.1 2+d.1 2)).toNat + d.1 7
def dirStart {w} (d : Dta w) := d.2 (d.1 9+d.1 19)
def dirEnd {w} (d : Dta w) := d.2 ((d.1 9+d.1 19)+d.1 1)

set_option maxHeartbeats 2000000 in
theorem setup_spec {w} (d : Dta w) :
    let e := execute setup d
    e.1 69=maskBlock d ∧ e.1 71=dirStart d ∧ e.1 72=dirEnd d ∧ e.2=d.2 ∧
    (∀ i : R, i.val < 67 ∨ 72 < i.val → e.1 i=d.1 i) := by
  simp [setup,execute,plus,shift,get,Prim.eval,maskBlock,dirStart,dirEnd,Function.update_apply]
  intro i hi
  have h67 : i≠67 := by intro h; subst i; simp at hi
  have h68 : i≠68 := by intro h; subst i; simp at hi
  have h69 : i≠69 := by intro h; subst i; simp at hi
  have h70 : i≠70 := by intro h; subst i; simp at hi
  have h71 : i≠71 := by intro h; subst i; simp at hi
  have h72 : i≠72 := by intro h; subst i; simp at hi
  simp [h67,h68,h69,h70,h71,h72]

def rowWord {w} (d : Dta w) := d.2 (d.1 10+d.1 71)
def bitWord {w} (d : Dta w) := d.2 (d.1 11+d.1 71)
def maskAddr {w} (d : Dta w) := d.1 69+rowWord d
def bodyMem {w} (d : Dta w) :=
  Function.update d.2 (maskAddr d) (BitVec.or (d.2 (maskAddr d)) (BitVec.shiftLeft (d.1 1) (bitWord d).toNat))

set_option maxHeartbeats 2000000 in
theorem body_spec {w} (d : Dta w) :
    let e := execute body d
    e.1 71=d.1 71+d.1 1 ∧ e.2=bodyMem d ∧
    (∀ i : R, (i.val < 73 ∨ 79 < i.val) → i≠71 → e.1 i=d.1 i) := by
  simp [body,execute,plus,shift,get,put,orp,Prim.eval,rowWord,bitWord,maskAddr,bodyMem,Function.update_apply]
  intro i hi h71
  have h73 : i≠73 := by intro h; subst i; simp at hi
  have h74 : i≠74 := by intro h; subst i; simp at hi
  have h75 : i≠75 := by intro h; subst i; simp at hi
  have h76 : i≠76 := by intro h; subst i; simp at hi
  have h77 : i≠77 := by intro h; subst i; simp at hi
  have h78 : i≠78 := by intro h; subst i; simp at hi
  have h79 : i≠79 := by intro h; subst i; simp at hi
  simp [h71,h73,h74,h75,h76,h77,h78,h79]

end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative
def trace {w} (d : Dta w) : Nat → Dta w
  | 0 => d
  | i+1 => execute body (trace d i)

theorem trace_regs {w} (d : Dta w) (n : Nat) (i : R)
    (hi : i.val < 73 ∨ 79 < i.val) (hne : i≠71) :
    (trace d n).1 i=d.1 i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((body_spec (trace d n)).2.2 i hi hne).trans ih

theorem trace_cursor {w} (d : Dta w) (n : Nat) (hone : d.1 1=1) :
    (trace d n).1 71=d.1 71+BitVec.ofNat w n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    change (execute body (trace d n)).1 71=_
    rw [(body_spec (trace d n)).1,ih,trace_regs d n 1 (by decide) (by decide),hone]
    change d.1 71 + BitVec.ofNat w n + 1 = d.1 71 + BitVec.ofNat w (n+1)
    rw [BitVec.ofNat_add]
    simp [BitVec.add_assoc]

theorem trace_cursor_nat {w} (d : Dta w) (n : Nat) (hone : d.1 1=1)
    (hb : (d.1 71).toNat+n<2^w) :
    ((trace d n).1 71).toNat=(d.1 71).toNat+n := by
  rw [trace_cursor d n hone,BitVec.toNat_add,ofNat_toNat_lt (by omega : n<2^w),
    Nat.mod_eq_of_lt hb]

theorem loop_eval {w} (d : Dta w) (T : Nat)
    (hone : d.1 1=1) (hT : (d.1 71).toNat+T=(d.1 72).toNat) :
    Eval loop d (12*T+2) (trace d T) := by
  change Eval (.loop ⟨true,71,72⟩ (straight body)) (trace d 0) (12*T+2) (trace d T)
  apply eval_loop_iter (cost:=10)
  · intro i hi
    unfold Cond.test
    simp only [↓reduceIte,decide_eq_true_eq]
    rw [trace_cursor_nat d i hone (by have := (d.1 72).isLt; omega),
        trace_regs d i 72 (by decide) (by decide)]
    omega
  · intro i hi
    exact straight_eval body (trace d i)
  · unfold Cond.test
    simp only [↓reduceIte,decide_eq_false_iff_not,not_lt]
    rw [trace_cursor_nat d T hone (by have := (d.1 72).isLt; omega),
        trace_regs d T 72 (by decide) (by decide),hT]

def sideResult {w} (s : Bool) (d : Dta w) : Dta w :=
  let p := execute (counterPrefix s) d
  let q := execute setup p
  if p.1 66=p.1 4 then trace q ((q.1 72).toNat-(q.1 71).toNat) else p
def sideCost {w} (s : Bool) (d : Dta w) : Nat :=
  let p := execute (counterPrefix s) d
  let q := execute setup p
  if p.1 66=p.1 4 then 18+12*((q.1 72).toNat-(q.1 71).toNat) else 9

theorem side_eval {w} (s : Bool) (d : Dta w) (hone : d.1 1=1)
    (hdir : let p := execute (counterPrefix s) d
      p.1 66=p.1 4 → (dirStart p).toNat ≤ (dirEnd p).toNat) :
    Eval (sideCode s) d (sideCost s d) (sideResult s d) := by
  let p := execute (counterPrefix s) d
  let q := execute setup p
  have hp := straight_eval (counterPrefix s) d
  have hp1 : p.1 1=1 := by
    rw [(prefix_spec s d).2.2.2.2.2 1 (by decide) (by decide) (by decide) (by cases s <;> decide),hone]
  have hq1 : q.1 1=1 := ((setup_spec p).2.2.2.2 1 (by decide)).trans hp1
  unfold sideCode sideResult sideCost
  change Eval (.seq (straight (counterPrefix s)) (.branch ⟨false,66,4⟩ saturate .skip)) d
    (if p.1 66=p.1 4 then 18+12*((q.1 72).toNat-(q.1 71).toNat) else 9)
    (if p.1 66=p.1 4 then trace q ((q.1 72).toNat-(q.1 71).toNat) else p)
  by_cases hsat : p.1 66=p.1 4
  · rw [if_pos hsat,if_pos hsat]
    let T := (q.1 72).toNat-(q.1 71).toNat
    have hle := hdir hsat
    have hT : (q.1 71).toNat+T=(q.1 72).toNat := by
      have hq := setup_spec p
      have hle' : (q.1 71).toNat ≤ (q.1 72).toNat := by rw [hq.2.1,hq.2.2.1]; exact hle
      dsimp [T]; omega
    have hsatEval : Eval saturate p (8+(12*T+2)) (trace q T) :=
      Eval.seq (straight_eval setup p) (loop_eval q T hq1 hT)
    have hh := Eval.seq hp (Eval.yes (b:=Stmt.skip) (c:=⟨false,66,4⟩) (show Cond.test ⟨false,66,4⟩ p=true by simp [Cond.test,hsat]) hsatEval)
    change Eval _ _ (18+12*T) _
    have heq : (counterPrefix s).length+(1+(8+(12*T+2))) = 18+12*T := by simp [counterPrefix]; omega
    rw [heq] at hh
    exact hh
  · rw [if_neg hsat,if_neg hsat]
    have hh := Eval.seq hp (Eval.no (a:=saturate) (c:=⟨false,66,4⟩) (show Cond.test ⟨false,66,4⟩ p=false by simp [Cond.test,hsat]) (Eval.skip p))
    exact hh

end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative
abbrev Mem (w : Nat) := BitVec w → BitVec w
def setMask {w} (m : Mem w) (a bit : BitVec w) : Mem w :=
  Function.update m a (BitVec.or (m a) (BitVec.shiftLeft (1 : BitVec w) bit.toNat))
def tableAddress {w} (d : Dta w) (r : R) (i : Nat) :=
  d.1 r + (d.1 71+BitVec.ofNat w i)
def maskAt {w} (d : Dta w) (row : Nat → BitVec w) (i : Nat) :=
  d.1 69+row i
def foldMasks {w} (d : Dta w) (row bit : Nat → BitVec w) : Nat → Mem w
  | 0 => d.2
  | i+1 => setMask (foldMasks d row bit i) (maskAt d row i) (bit i)

theorem foldMasks_frame {w} (d : Dta w) (row bit : Nat → BitVec w) (n : Nat)
    (a : BitVec w) (h : ∀ i<n, a≠maskAt d row i) :
    foldMasks d row bit n a=d.2 a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldMasks,setMask,Function.update_of_ne (h n (by omega))]
    exact ih (fun i hi => h i (by omega))

theorem trace_memory {w} (d : Dta w) (T : Nat) (row bit : Nat → BitVec w)
    (hone : d.1 1=1)
    (hrow : ∀ i<T,d.2 (tableAddress d 10 i)=row i)
    (hbit : ∀ i<T,d.2 (tableAddress d 11 i)=bit i)
    (hsepR : ∀ i<T,∀ j<T,tableAddress d 10 j≠maskAt d row i)
    (hsepB : ∀ i<T,∀ j<T,tableAddress d 11 j≠maskAt d row i) :
    ∀ n≤T,(trace d n).2=foldMasks d row bit n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm := ih (by omega)
    have h10 := trace_regs d n 10 (by decide) (by decide)
    have h11 := trace_regs d n 11 (by decide) (by decide)
    have h69 := trace_regs d n 69 (by decide) (by decide)
    have h1 := trace_regs d n 1 (by decide) (by decide)
    have h71 := trace_cursor d n hone
    have hr : rowWord (trace d n)=row n := by
      unfold rowWord
      rw [hm,h10,h71]
      change foldMasks d row bit n (tableAddress d 10 n)=_
      rw [foldMasks_frame d row bit n _ (fun i hi => hsepR i (by omega) n (by omega))]
      exact hrow n (by omega)
    have hb : bitWord (trace d n)=bit n := by
      unfold bitWord
      rw [hm,h11,h71]
      change foldMasks d row bit n (tableAddress d 11 n)=_
      rw [foldMasks_frame d row bit n _ (fun i hi => hsepB i (by omega) n (by omega))]
      exact hbit n (by omega)
    change (execute body (trace d n)).2=_
    rw [(body_spec (trace d n)).2.1]
    unfold bodyMem maskAddr
    rw [h69,hr,hb,hm,h1,hone]
    rfl

theorem side_regs {w} (s : Bool) (d : Dta w) (i : R)
    (hi : i.val < 64) (hne : i≠rankReg s) :
    (sideResult s d).1 i=d.1 i := by
  have h64 : i≠64 := by intro h; subst i; simp at hi
  have h65 : i≠65 := by intro h; subst i; simp at hi
  have h66 : i≠66 := by intro h; subst i; simp at hi
  have hp := (prefix_spec s d).2.2.2.2.2 i h64 h65 h66 hne
  dsimp only [sideResult]
  split
  · rw [trace_regs _ _ i (by omega) (by intro h; subst i; simp at hi)]
    exact ((setup_spec _).2.2.2.2 i (by omega)).trans hp
  · exact hp

theorem side_rank {w} (s : Bool) (d : Dta w) :
    (sideResult s d).1 (rankReg s)=oldCount s d := by
  have hi : (rankReg s).val < 64 := by cases s <;> decide
  dsimp only [sideResult]
  split
  · rw [trace_regs _ _ _ (by omega) (by cases s <;> decide)]
    exact ((setup_spec _).2.2.2.2 _ (by omega)).trans (prefix_spec s d).2.2.1
  · exact (prefix_spec s d).2.2.1

theorem update_eval {w} (d : Dta w) (hone : d.1 1=1)
    (hL : let p := execute (counterPrefix false) d
      p.1 66=p.1 4 → (dirStart p).toNat ≤ (dirEnd p).toNat)
    (hR : let p := execute (counterPrefix true) (sideResult false d)
      p.1 66=p.1 4 → (dirStart p).toNat ≤ (dirEnd p).toNat) :
    Eval updateCode d (sideCost false d+sideCost true (sideResult false d))
      (sideResult true (sideResult false d)) :=
  Eval.seq (side_eval false d hone hL)
    (side_eval true (sideResult false d) ((side_regs false d 1 (by decide) (by decide)).trans hone) hR)

theorem update_regs {w} (d : Dta w) (i : R) (hi : i.val < 20) :
    (sideResult true (sideResult false d)).1 i=d.1 i := by
  rw [side_regs true _ i (by omega) (by intro h; subst i; simp [rankReg] at hi)]
  exact side_regs false _ i (by omega) (by intro h; subst i; simp [rankReg] at hi)

theorem update_rank_left {w} (d : Dta w) :
    (sideResult true (sideResult false d)).1 20=oldCount false d := by
  rw [side_regs true _ 20 (by decide) (by decide)]
  exact side_rank false d
end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative LCRMachine

theorem shift_one_pow {w} (hw : 0<w) (b : Nat) :
    BitVec.shiftLeft (1 : BitVec w) b=BitVec.ofNat w (2^b) := by
  apply BitVec.toNat_inj.mp
  change ((1 : BitVec w) <<< b).toNat = _
  rw [BitVec.toNat_shiftLeft]
  change ((1#w).toNat <<< b) % 2^w = _
  rw [BitVec.toNat_one hw,Nat.shiftLeft_eq,one_mul,BitVec.toNat_ofNat]

theorem setMask_key {M w} (hw : 0<w) (base : Nat) (m : Mem w) (o : Key M × Fin w)
    (a bit : BitVec w) (ha : a=wordAddr base o.1) (hb : bit.toNat=o.2.val) :
    setMask m a bit=setBitAt base m o := by
  unfold setMask setBitAt write LCRMachine.read
  rw [ha,hb,shift_one_pow hw]
  rfl

theorem foldMasks_keys {M w} (hw : 0<w) (base : Nat) (d : Dta w)
    (row bit : Nat → BitVec w) (os : List (Key M × Fin w))
    (ha : ∀ i (hi : i<os.length),maskAt d row i=wordAddr base os[i].1)
    (hb : ∀ i (hi : i<os.length),(bit i).toNat=os[i].2.val) :
    foldMasks d row bit os.length=setBits base d.2 os := by
  have hh : ∀ i≤os.length,foldMasks d row bit i=setBits base d.2 (os.take i) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [foldMasks,ih (by omega),List.take_succ_eq_append_getElem (by omega : i<os.length)]
      rw [setMask_key hw base _ os[i] _ _ (ha i (by omega)) (hb i (by omega))]
      simp only [setBits,List.take_succ_eq_append_getElem (by omega : i<os.length),List.foldl_append,List.foldl_cons,List.foldl_nil]
  simpa using hh os.length (by omega)

theorem side_memory_nosat {M w} (base : Nat) (s : Bool) (d : Dta w) (k : Key M)
    (hone : d.1 1=1) (ha : countAddr s d=wordAddr base k)
    (hn : newCount s d≠d.1 4) :
    (sideResult s d).2=write base d.2 k (LCRMachine.read base d.2 k+1) := by
  have hp := prefix_spec s d
  have h4 : (execute (counterPrefix s) d).1 4=d.1 4 :=
    hp.2.2.2.2.2 4 (by decide) (by decide) (by decide) (by cases s <;> decide)
  dsimp only [sideResult]
  rw [if_neg (by rw [hp.2.2.2.1,h4]; exact hn),hp.2.2.2.2.1]
  simp [oldCount,newCount,ha,hone,write,LCRMachine.read]

theorem side_memory_sat {M w} (hw : 0<w) (base : Nat) (s : Bool) (d : Dta w) (k : Key M)
    (hone : d.1 1=1) (ha : countAddr s d=wordAddr base k)
    (hsat : newCount s d=d.1 4) (os : List (Key M × Fin w))
    (row bit : Nat → BitVec w)
    (hT : let q := execute setup (execute (counterPrefix s) d)
      (q.1 72).toNat=(q.1 71).toNat+os.length)
    (hr : let q := execute setup (execute (counterPrefix s) d)
      ∀ i<os.length,q.2 (tableAddress q 10 i)=row i)
    (hb : let q := execute setup (execute (counterPrefix s) d)
      ∀ i<os.length,q.2 (tableAddress q 11 i)=bit i)
    (hsepR : let q := execute setup (execute (counterPrefix s) d)
      ∀ i<os.length,∀ j<os.length,tableAddress q 10 j≠maskAt q row i)
    (hsepB : let q := execute setup (execute (counterPrefix s) d)
      ∀ i<os.length,∀ j<os.length,tableAddress q 11 j≠maskAt q row i)
    (hkeys : let q := execute setup (execute (counterPrefix s) d)
      ∀ i (hi : i<os.length),maskAt q row i=wordAddr base os[i].1)
    (hbits : ∀ i (hi : i<os.length),(bit i).toNat=os[i].2.val) :
    (sideResult s d).2=setBits base (write base d.2 k (LCRMachine.read base d.2 k+1)) os := by
  let p := execute (counterPrefix s) d
  let q := execute setup p
  have hp := prefix_spec s d
  have h4 : p.1 4=d.1 4 :=
    hp.2.2.2.2.2 4 (by decide) (by decide) (by decide) (by cases s <;> decide)
  have hsat' : p.1 66=p.1 4 := by rw [hp.2.2.2.1,h4]; exact hsat
  have hq1 : q.1 1=1 := by
    rw [(setup_spec p).2.2.2.2 1 (by decide),
      hp.2.2.2.2.2 1 (by decide) (by decide) (by decide) (by cases s <;> decide),hone]
  have hLen : (q.1 72).toNat-(q.1 71).toNat=os.length := by change (q.1 72).toNat=(q.1 71).toNat+os.length at hT; omega
  dsimp only [sideResult]
  rw [if_pos hsat',hLen,trace_memory q os.length row bit hq1 hr hb hsepR hsepB _ (by omega),
    foldMasks_keys hw base q row bit os hkeys hbits]
  rw [(setup_spec p).2.2.2.1,hp.2.2.2.2.1]
  simp [oldCount,newCount,ha,hone,write,LCRMachine.read]

theorem setBits_frame {M w} (base : Nat) (m : Mem w) (os : List (Key M × Fin w)) (a : BitVec w)
    (h : ∀ o∈os,a≠wordAddr base o.1) :
    setBits base m os a=m a := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    change setBits base (setBitAt base m o) os a=m a
    rw [ih _ (fun p hp => h p (by simp [hp]))]
    exact Function.update_of_ne (h o (by simp)) _ _

end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative LCRMachine
theorem setBits_write_comm {M w} (base : Nat) (m : Mem w) (os : List (Key M × Fin w))
    (k : Key M) (v : BitVec w) (h : ∀ o∈os,wordAddr (w:=w) base k≠wordAddr base o.1) :
    setBits base (write base m k v) os=write base (setBits base m os) k v := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    have ho := h o (by simp)
    have he : setBitAt base (write base m k v) o=write base (setBitAt base m o) k v := by
      unfold setBitAt write LCRMachine.read
      rw [Function.update_of_ne (Ne.symm ho)]
      exact Function.update_comm ho _ _ m
    change setBits base (setBitAt base (write base m k v) o) os =
      write base (setBits base (setBitAt base m o) os) k v
    rw [he,ih _ (fun p hp => h p (by simp [hp]))]

theorem count_mask_distinct {B D M w} (base : Nat) (hmem : base+8*M≤2^w)
    (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M)
    (s t : Bool) (b j : Fin B) (c : Fin D) (u : Fin (D^4)) :
    wordAddr (w:=w) base (countKey H s b c) ≠ wordAddr base (maskKey HM t j u) := by
  intro he
  have hh := congrArg Prod.fst (wordAddr_inj base hmem he)
  change (0 : Fin 8)=1 at hh
  contradiction

theorem two_side_model {B D M w} (base : Nat) (hmem : base+8*M≤2^w)
    (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M) (d : Dta w)
    (b₀ b₁ : Fin B) (c : Fin D) (os₀ os₁ : List (Key M × Fin w))
    (ho₀ : ∀ o∈os₀, ∃ u, o.1=maskKey HM false b₀ u)
    (ho₁ : ∀ o∈os₁, ∃ u, o.1=maskKey HM true b₁ u)
    (hL : (sideResult false d).2=setBits base
      (write base d.2 (countKey H false b₀ c) (LCRMachine.read base d.2 (countKey H false b₀ c)+1)) os₀)
    (hR : (sideResult true (sideResult false d)).2=setBits base
      (write base (sideResult false d).2 (countKey H true b₁ c)
        (LCRMachine.read base (sideResult false d).2 (countKey H true b₁ c)+1)) os₁) :
    (sideResult true (sideResult false d)).2 =
      setBits base (setBits base (Counter.updateCounters base H d.2 b₀ b₁ c) os₀) os₁ := by
  let k₀ := countKey H false b₀ c
  let k₁ := countKey H true b₁ c
  have hdisj : ∀ o∈os₀,wordAddr (w:=w) base k₁≠wordAddr base o.1 := by
    intro o ho
    obtain ⟨u,hu⟩ := ho₀ o ho
    rw [hu]
    exact count_mask_distinct base hmem H HM true false b₁ b₀ c u
  have hcnt : k₁≠k₀ := by
    intro he
    have h := (countKey_eq H true false b₁ b₀ c c).mp he
    exact Bool.noConfusion h.1
  rw [hR,hL]
  have hv : LCRMachine.read base (setBits base (write base d.2 k₀ (LCRMachine.read base d.2 k₀+1)) os₀) k₁ =
      LCRMachine.read base d.2 k₁ := by
    unfold LCRMachine.read
    rw [setBits_frame _ _ _ _ hdisj]
    exact Function.update_of_ne (fun he => hcnt (wordAddr_inj base hmem he)) _ _
  change setBits base (write base (setBits base (write base d.2 k₀ (LCRMachine.read base d.2 k₀+1)) os₀) k₁
    (LCRMachine.read base (setBits base (write base d.2 k₀ (LCRMachine.read base d.2 k₀+1)) os₀) k₁+1)) os₁ = _
  rw [hv,← setBits_write_comm base _ os₀ k₁ _ hdisj]
  rfl

theorem count_rep_update {E : Type} [DecidableEq E] [Fintype E] {B D M w}
    (base : Nat) (hmem : base+8*M≤2^w) (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M)
    (d : Dta w) (pos : LCRGreedy.Ends E) (st : LCRGreedy.State E D) (e : E)
    (b₀ b₁ : Fin B) (c : Fin D) (hb₀ : b₀.val=LCRGreedy.block D pos false e)
    (hb₁ : b₁.val=LCRGreedy.block D pos true e)
    (hcap : LCRGreedy.cap D<2^w) (hd : 0<D)
    (hv : LCRGreedy.Valid pos st) (he : e∉st.done) (hav : LCRGreedy.available pos st e c=true)
    (rep : Counter.CountRep base H d.2 pos st)
    (os₀ os₁ : List (Key M × Fin w))
    (ho₀ : ∀ o∈os₀, ∃ u, o.1=maskKey HM false b₀ u)
    (ho₁ : ∀ o∈os₁, ∃ u, o.1=maskKey HM true b₁ u)
    (hm : (sideResult true (sideResult false d)).2 =
      setBits base (setBits base (Counter.updateCounters base H d.2 b₀ b₁ c) os₀) os₁) :
    Counter.CountRep base H (sideResult true (sideResult false d)).2 pos (LCRGreedy.advance pos st e c) := by
  intro s b j
  rw [hm]
  unfold LCRMachine.read
  rw [setBits_frame _ _ _ _ (fun o ho => by
    obtain ⟨u,hu⟩ := ho₁ o ho
    rw [hu]
    exact count_mask_distinct base hmem H HM s true b b₁ j u)]
  rw [setBits_frame _ _ _ _ (fun o ho => by
    obtain ⟨u,hu⟩ := ho₀ o ho
    rw [hu]
    exact count_mask_distinct base hmem H HM s false b b₀ j u)]
  exact Counter.counter_update base H d.2 pos st e c b₀ b₁ hb₀ hb₁ hmem hcap hd hv he hav rep s b j

end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative LCRMachine LCRGreedy
def MaskRep {E : Type} [DecidableEq E] {B D M w} (base : Nat) (HM : (2*B)*D^4≤M)
    (strings : Fin (D^4) → List (Fin D)) (m : Mem w) (pos : Ends E) (st : State E D) : Prop :=
  ∀ s (b : Fin B) (u : Fin (D^4)) (i : Fin (strings u).length),
    (LCRMachine.read base m (maskKey HM s b u)).getLsbD i.val =
      mask (forbidden pos st s b.val) (strings u) i

theorem counter_mask_frame {B D M w} (base : Nat) (hmem : base+8*M≤2^w)
    (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M) (m : Mem w)
    (b₀ b₁ b : Fin B) (c : Fin D) (s : Bool) (u : Fin (D^4)) :
    LCRMachine.read base (Counter.updateCounters base H m b₀ b₁ c) (maskKey HM s b u) =
      LCRMachine.read base m (maskKey HM s b u) := by
  unfold Counter.updateCounters LCRMachine.read write
  rw [Function.update_of_ne (Ne.symm (count_mask_distinct base hmem H HM true s b₁ b c u)),
    Function.update_of_ne (Ne.symm (count_mask_distinct base hmem H HM false s b₀ b c u))]

theorem mask_rep_update {E : Type} [DecidableEq E] [Fintype E] {B D M w}
    (base : Nat) (hmem : base+8*M≤2^w) (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M)
    (strings : Fin (D^4) → List (Fin D)) (hw : ∀ u,(strings u).length≤w)
    (d : Dta w) (pos : Ends E) (st : State E D) (e : E)
    (b₀ b₁ : Fin B) (c : Fin D) (hb₀ : b₀.val=block D pos false e)
    (hb₁ : b₁.val=block D pos true e) (he : e∉st.done)
    (rep : MaskRep base HM strings d.2 pos st)
    (os : List (Occ strings)) (hos : ∀ o,o∈os ↔ occColor strings o=c)
    (os₀ os₁ : List (Key M × Fin w))
    (ho₀ : os₀=if count pos st false b₀.val c+1=cap D then occWrites HM strings hw false b₀ os else [])
    (ho₁ : os₁=if count pos st true b₁.val c+1=cap D then occWrites HM strings hw true b₁ os else [])
    (hm : (sideResult true (sideResult false d)).2 =
      setBits base (setBits base (Counter.updateCounters base H d.2 b₀ b₁ c) os₀) os₁) :
    MaskRep base HM strings (sideResult true (sideResult false d)).2 pos (advance pos st e c) := by
  intro s b u i
  rw [hm]
  change (LCRMachine.read base (setBits base (setBits base (Counter.updateCounters base H d.2 b₀ b₁ c) os₀) os₁)
    (maskKey HM s b u)).getLsbD (extend (hw u) i).val = _
  rw [setBits_read base hmem,setBits_read base hmem,counter_mask_frame base hmem H HM d.2 b₀ b₁ b c s u]
  change ((LCRMachine.read base d.2 (maskKey HM s b u)).getLsbD i.val ||
    decide ((maskKey HM s b u,extend (hw u) i)∈os₀) ||
    decide ((maskKey HM s b u,extend (hw u) i)∈os₁)) = _
  rw [rep,update_mask_at_threshold pos st e c he]
  have hm₀ : (maskKey HM s b u,extend (hw u) i)∈os₀ ↔
      count pos st false b₀.val c+1=cap D ∧ s=false ∧ b=b₀ ∧ (strings u)[i.val]=c := by
    rw [ho₀]
    split
    · rename_i h
      rw [occWrites_mem HM strings hw false s b₀ b os u i]
      have hh : (⟨u,i⟩ : Occ strings) ∈ os ↔ (strings u)[i.val]=c := hos _
      rw [hh,h]; simp
    · rename_i h; simp [h]
  have hm₁ : (maskKey HM s b u,extend (hw u) i)∈os₁ ↔
      count pos st true b₁.val c+1=cap D ∧ s=true ∧ b=b₁ ∧ (strings u)[i.val]=c := by
    rw [ho₁]
    split
    · rename_i h
      rw [occWrites_mem HM strings hw true s b₁ b os u i]
      have hh : (⟨u,i⟩ : Occ strings) ∈ os ↔ (strings u)[i.val]=c := hos _
      rw [hh,h]; simp
    · rename_i h; simp [h]
  simp only [hm₀,hm₁]
  cases s
  · by_cases hb : b=b₀
    · subst b; rw [hb₀]
      by_cases ht : count pos st false (block D pos false e) c+1=cap D <;> simp [ht,hb₀]
    · have hne : block D pos false e≠b.val := by intro h; apply hb; exact Fin.ext (h.symm.trans hb₀.symm)
      simp [hb,hne]
  · by_cases hb : b=b₁
    · subst b; rw [hb₁]
      by_cases ht : count pos st true (block D pos true e) c+1=cap D <;> simp [ht,hb₁]
    · have hne : block D pos true e≠b.val := by intro h; apply hb; exact Fin.ext (h.symm.trans hb₁.symm)
      simp [hb,hne]

end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative LCRMachine
theorem shift_word {w} (x h : Nat) (hx : x<2^w) :
    BitVec.shiftLeft (BitVec.ofNat w x) h=BitVec.ofNat w (x*2^h) := by
  apply BitVec.toNat_inj.mp
  change ((BitVec.ofNat w x) <<< h).toNat=_
  rw [BitVec.toNat_shiftLeft,ofNat_toNat_lt hx,Nat.shiftLeft_eq,BitVec.toNat_ofNat]

theorem blockWord_nat {B w} (s : Bool) (d : Dta w) (b : Fin B)
    (hz : d.1 0=0) (hB : d.1 5=BitVec.ofNat w B)
    (hb : d.1 (blockReg s)=BitVec.ofNat w b.val) :
    blockWord s d=BitVec.ofNat w (s.toNat*B+b.val) := by
  cases s
  · simp [blockWord,offsetReg,hz,hb]
  · change d.1 (blockReg true)+d.1 5=_
    rw [hb,hB,← BitVec.ofNat_add]
    simp [Nat.add_comm]

theorem countAddr_key {B D M w} (base h : Nat) (H : (2*B)*D≤M) (s : Bool)
    (d : Dta w) (b : Fin B) (c : Fin D)
    (hd : D=2^h) (hshift : (d.1 2).toNat=h)
    (hz : d.1 0=0) (hB : d.1 5=BitVec.ofNat w B)
    (hb : d.1 (blockReg s)=BitVec.ofNat w b.val)
    (hc : d.1 19=BitVec.ofNat w c.val) (hbase : d.1 6=BitVec.ofNat w base)
    (hfit : s.toNat*B+b.val<2^w) :
    countAddr s d=wordAddr base (countKey H s b c) := by
  unfold countAddr
  rw [blockWord_nat s d b hz hB hb,hshift,shift_word _ _ hfit,hc,hbase,← BitVec.ofNat_add,← BitVec.ofNat_add]
  unfold wordAddr address countKey bankCounter extend triple flat sideFin
  congr 1
  simp only [Fin.val_mk,Fin.isValue,zero_mul,Nat.zero_add]
  rw [← hd]
  omega

theorem maskAddr_key {B D M w} (base h : Nat) (HM : (2*B)*D^4≤M) (s : Bool)
    (d : Dta w) (b : Fin B) (u : Fin (D^4))
    (hd : D=2^h)
    (h64 : d.1 64=BitVec.ofNat w (s.toNat*B+b.val))
    (h2 : d.1 2=BitVec.ofNat w h)
    (hbase : d.1 7=BitVec.ofNat w (base+M))
    (hfit : s.toNat*B+b.val<2^w) (hh : 4*h<2^w) :
    maskBlock d+BitVec.ofNat w u.val=wordAddr base (maskKey HM s b u) := by
  unfold maskBlock
  rw [h64,h2,hbase,← BitVec.ofNat_add,← BitVec.ofNat_add,
    ofNat_toNat_lt (by omega : h+h+(h+h)<2^w),shift_word _ _ hfit,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  unfold wordAddr address maskKey bankMask extend triple flat sideFin
  congr 1
  simp only [Fin.val_mk,Fin.isValue,one_mul]
  have hpow : h+h+(h+h)=h*4 := by omega
  rw [hpow,Nat.pow_mul,← hd]
  omega
end LCRUpdate
namespace LCRUpdate
open LCRCode LCRNative LCRMachine
theorem update_rank_right {M B D w} (base : Nat) (hmem : base+8*M≤2^w)
    (H : (2*B)*D≤M) (HM : (2*B)*D^4≤M) (d : Dta w)
    (b₀ b₁ : Fin B) (c : Fin D) (os₀ : List (Key M × Fin w))
    (haddr : countAddr true d=wordAddr base (countKey H true b₁ c))
    (ho₀ : ∀ o∈os₀, ∃ u,o.1=maskKey HM false b₀ u)
    (hL : (sideResult false d).2=setBits base
      (write base d.2 (countKey H false b₀ c) (LCRMachine.read base d.2 (countKey H false b₀ c)+1)) os₀) :
    (sideResult true (sideResult false d)).1 21=oldCount true d := by
  have h := side_rank true (sideResult false d)
  change (sideResult true (sideResult false d)).1 21=oldCount true (sideResult false d) at h
  rw [h]
  have heq : countAddr true (sideResult false d)=countAddr true d := by
    unfold countAddr blockWord
    simp only [blockReg,offsetReg,if_true]
    rw [side_regs false _ 17 (by decide) (by decide),side_regs false _ 5 (by decide) (by decide),
      side_regs false _ 2 (by decide) (by decide),side_regs false _ 19 (by decide) (by decide),
      side_regs false _ 6 (by decide) (by decide)]
  unfold oldCount
  rw [heq,haddr,hL,setBits_frame _ _ _ _ (fun o ho => by
    obtain ⟨u,hu⟩ := ho₀ o ho
    rw [hu]
    exact count_mask_distinct base hmem H HM true false b₁ b₀ c u)]
  unfold write
  apply Function.update_of_ne
  intro he
  have h := (countKey_eq H true false b₁ b₀ c c).mp (wordAddr_inj base hmem he)
  exact Bool.noConfusion h.1

theorem side_cost_bound {w} (s : Bool) (d : Dta w) (T : Nat)
    (hT : let p := execute (counterPrefix s) d
      let q := execute setup p
      p.1 66=p.1 4 → (q.1 72).toNat-(q.1 71).toNat=T) :
    sideCost s d ≤ 18+12*T := by
  dsimp only [sideCost,hT] at *
  split
  · rename_i h
    rw [hT h]
  · omega

theorem update_cost_bound {w} (d : Dta w) (T₀ T₁ : Nat)
    (h₀ : let p := execute (counterPrefix false) d
      let q := execute setup p
      p.1 66=p.1 4 → (q.1 72).toNat-(q.1 71).toNat=T₀)
    (h₁ : let p := execute (counterPrefix true) (sideResult false d)
      let q := execute setup p
      p.1 66=p.1 4 → (q.1 72).toNat-(q.1 71).toNat=T₁) :
    sideCost false d+sideCost true (sideResult false d)≤36+12*(T₀+T₁) := by
  have hL := side_cost_bound false d T₀ h₀
  have hR := side_cost_bound true (sideResult false d) T₁ h₁
  omega

theorem update_mem_frame {B D M w} (base : Nat) (H : (2*B)*D≤M) (d : Dta w)
    (b₀ b₁ : Fin B) (c : Fin D) (os₀ os₁ : List (Key M × Fin w))
    (hm : (sideResult true (sideResult false d)).2 =
      setBits base (setBits base (Counter.updateCounters base H d.2 b₀ b₁ c) os₀) os₁)
    (a : BitVec w) (ha₀ : a≠wordAddr base (countKey H false b₀ c))
    (ha₁ : a≠wordAddr base (countKey H true b₁ c))
    (ho₀ : ∀ o∈os₀,a≠wordAddr base o.1) (ho₁ : ∀ o∈os₁,a≠wordAddr base o.1) :
    (sideResult true (sideResult false d)).2 a=d.2 a := by
  rw [hm,setBits_frame _ _ _ _ ho₁,setBits_frame _ _ _ _ ho₀]
  unfold Counter.updateCounters write
  rw [Function.update_of_ne ha₁,Function.update_of_ne ha₀]

end LCRUpdate


namespace LCRDriver
open LCRCode
abbrev R := Fin 128
abbrev Data := LCRCode.Data 128
abbrev Code := Stmt 128

def primLit (dst : R) (v : Nat) : Prim 128 := ⟨0,dst,dst,dst,v⟩
def prim (op : Fin 11) (dst x y : R) : Prim 128 := ⟨op,dst,x,y,0⟩
def straight (p : List (Prim 128)) : Code := seqList (p.map Stmt.atom)
def exec {w} (p : List (Prim 128)) (st : Data w) : Data w := p.foldl (fun d p => p.eval d) st

theorem eval_straight {w} (p : List (Prim 128)) (st : Data w) :
    Eval (straight p) st p.length (exec p st) := by
  induction p generalizing st with
  | nil => exact Eval.skip _
  | cons a p ih =>
    have h := Eval.seq (Eval.atom a st) (ih (a.eval st))
    simpa [straight,exec,seqList,Nat.add_comm] using h

def headerMap : List (R × Nat) :=
  [(2,0),(3,1),(4,2),(13,3),(14,4),(15,5),(8,6),(9,7),(10,8),(11,9),
   (12,10),(22,11),(23,12),(6,13),(7,14),(24,15),(25,16),(26,17),(27,18),(28,19),(29,20)]

-- Address of advice begins at n+3; r96 temporary pointer; r30 holds base.
def loadHeader : List (Prim 128) :=
  [primLit 0 0,primLit 1 1,primLit 96 1,prim 1 30 96 96,
    primLit 96 3,prim 3 30 30 96] ++
  headerMap.flatMap (fun (r,k) => [primLit 96 k,prim 3 96 30 96,prim 1 r 96 96])

theorem header_eval {w} (st : Data w) :
    Eval (straight loadHeader) st loadHeader.length (exec loadHeader st) := eval_straight _ _

-- Inputs r96=prefix, r97=left local offset,r98=right local offset;
-- r99=6h,r100=K exponent. Scratch r101..109.
def beforeEdge : List (Prim 128) :=
  [prim 9 101 96 100, -- prefix*K
   prim 10 102 97 99,prim 10 103 98 99, -- local blocks
   prim 3 16 101 102,prim 3 17 101 103, -- global block indexes
   prim 3 104 2 2, -- 2h
   prim 9 105 1 104,prim 4 105 105 1, -- D²-1
   prim 5 106 97 105,prim 5 107 98 105,
   prim 9 106 106 104,prim 3 18 106 107]

theorem beforeEdge_eval {w} (st : Data w) :
    Eval (straight beforeEdge) st 12 (exec beforeEdge st) := eval_straight _ _

theorem beforeEdge_values {w} (st : Data w) (ho : st.1 1=1) :
    let e := exec beforeEdge st
    e.1 16 = BitVec.shiftLeft (st.1 96) (st.1 100).toNat +
      BitVec.ushiftRight (st.1 97) (st.1 99).toNat ∧
    e.1 17 = BitVec.shiftLeft (st.1 96) (st.1 100).toNat +
      BitVec.ushiftRight (st.1 98) (st.1 99).toNat ∧
    e.1 18 = (let t := st.1 2+st.1 2
      let mask := BitVec.shiftLeft 1 t.toNat-1
      BitVec.shiftLeft (st.1 97 &&& mask) t.toNat + (st.1 98 &&& mask)) ∧
    e.2=st.2 := by
  simp [exec,beforeEdge,prim,Prim.eval,ho]

-- Compute tile offsets and next level positions. r110=cap exponent.
-- r111=left old offset,112=left routed offset,113/right old,114/right routed;
-- r115=next prefix,116=next left offset,117=next right offset.
def afterEdge : List (Prim 128) :=
  [prim 9 105 1 99,prim 4 105 105 1,
   prim 5 111 97 105,prim 5 113 98 105,
   prim 9 108 19 110,prim 3 112 108 20,prim 3 114 108 21,
   prim 9 115 96 2,prim 3 115 115 19,
   prim 9 116 102 110,prim 3 116 116 20,
   prim 9 117 103 110,prim 3 117 117 21]

theorem afterEdge_eval {w} (st : Data w) :
    Eval (straight afterEdge) st 13 (exec afterEdge st) := eval_straight _ _

theorem afterEdge_values {w} (st : Data w) (ho : st.1 1=1) :
    let e := exec afterEdge st
    e.1 111 = (st.1 97 &&& (BitVec.shiftLeft 1 (st.1 99).toNat-1)) ∧
    e.1 113 = (st.1 98 &&& (BitVec.shiftLeft 1 (st.1 99).toNat-1)) ∧
    e.1 112 = BitVec.shiftLeft (st.1 19) (st.1 110).toNat+st.1 20 ∧
    e.1 114 = BitVec.shiftLeft (st.1 19) (st.1 110).toNat+st.1 21 ∧
    e.1 115 = BitVec.shiftLeft (st.1 96) (st.1 2).toNat+st.1 19 ∧
    e.1 116 = BitVec.shiftLeft (st.1 102) (st.1 110).toNat+st.1 20 ∧
    e.1 117 = BitVec.shiftLeft (st.1 103) (st.1 110).toNat+st.1 21 ∧
    e.2=st.2 := by
  simp [exec,afterEdge,prim,Prim.eval,ho]


-- bank base addresses: workspace+2M,+3M,+4M. Selected label i in r118.
def setupArrays : List (Prim 128) :=
  [prim 3 119 24 23,prim 3 119 119 23,
   prim 3 120 119 23,prim 3 121 120 23,
   primLit 118 0]

theorem setupArrays_values {w} (st : Data w) :
    let e := exec setupArrays st
    e.1 119=st.1 24+st.1 23+st.1 23 ∧
    e.1 120=st.1 24+st.1 23+st.1 23+st.1 23 ∧
    e.1 121=st.1 24+st.1 23+st.1 23+st.1 23+st.1 23 ∧
    e.1 118=0 ∧ e.2=st.2 := by simp [exec,setupArrays,prim,primLit,Prim.eval]

def initEdge : List (Prim 128) :=
  [primLit 122 3,prim 3 122 122 118,prim 1 123 122 122,
   prim 3 122 119 118,prim 2 122 122 0,
   prim 3 122 120 118,prim 2 122 122 123,
   prim 3 122 121 118,prim 2 122 122 118,
   prim 3 118 118 1]

theorem initEdge_eval {w} (st : Data w) : Eval (straight initEdge) st 10 (exec initEdge st) :=
  eval_straight _ _

theorem initEdge_mem {w} (st : Data w) :
    (exec initEdge st).2 =
      Function.update (Function.update (Function.update st.2 (st.1 119+st.1 118) (st.1 0))
        (st.1 120+st.1 118) (st.2 (BitVec.ofNat w 3+st.1 118))) (st.1 121+st.1 118) (st.1 118) := by
  simp [exec,initEdge,prim,primLit,Prim.eval]

theorem initEdge_regs {w} (st : Data w) :
    let e := exec initEdge st
    e.1 118=st.1 118+st.1 1 ∧
    e.1 119=st.1 119 ∧ e.1 120=st.1 120 ∧ e.1 121=st.1 121 ∧
    e.1 28=st.1 28 ∧ e.1 0=st.1 0 ∧ e.1 1=st.1 1 := by
  simp [exec,initEdge,prim,primLit,Prim.eval]

def initLoop : Code := .loop ⟨true,118,28⟩ (straight initEdge)

theorem initLoop_eval {w} (st : Nat → Data w) (n : Nat)
    (hstep : ∀ i<n,st (i+1)=exec initEdge (st i))
    (hg : ∀ i<n,((st i).1 118).toNat < ((st i).1 28).toNat)
    (hend : ((st n).1 28).toNat ≤ ((st n).1 118).toNat) :
    Eval initLoop (st 0) (12*n+2) (st n) := by
  have h := eval_loop_costs (c:=⟨true,118,28⟩) (b:=straight initEdge) n (fun _=>10) st
      (fun i hi => by simp [Cond.test,hg i hi])
      (fun i hi => by rw [hstep i hi]; exact initEdge_eval _)
      (by simp [Cond.test,not_lt.mpr hend])
  simpa [initLoop,show n*10+2*n+2=12*n+2 by omega] using h


def loadEdge : List (Prim 128) :=
  [prim 3 122 119 118,prim 1 96 122 122,
   prim 3 122 120 118,prim 1 97 122 122,
   prim 3 122 121 118,prim 1 98 122 122]

theorem loadEdge_values {w} (st : Data w) :
    let e := exec loadEdge st
    e.1 96=st.2 (st.1 119+st.1 118) ∧
    e.1 97=st.2 (st.1 120+st.1 118) ∧
    e.1 98=st.2 (st.1 121+st.1 118) ∧ e.2=st.2 := by
  simp [exec,loadEdge,prim,Prim.eval]

def storeEdge : List (Prim 128) :=
  [prim 3 122 119 118,prim 2 122 122 115,
   prim 3 122 120 118,prim 2 122 122 116,
   prim 3 122 121 118,prim 2 122 122 117,
   prim 3 118 118 1]

theorem storeEdge_mem {w} (st : Data w) :
    (exec storeEdge st).2 =
      Function.update (Function.update (Function.update st.2 (st.1 119+st.1 118) (st.1 115))
        (st.1 120+st.1 118) (st.1 116)) (st.1 121+st.1 118) (st.1 117) := by
  simp [exec,storeEdge,prim,Prim.eval]

def roundHeader (j : Nat) : List (Prim 128) :=
  [primLit 122 (4*j+1),prim 3 122 22 122,prim 1 100 122 122,
   primLit 122 (4*j+2),prim 3 122 22 122,prim 1 5 122 122,
   prim 3 99 2 2,prim 3 99 99 99,prim 3 99 99 2,prim 3 99 99 2,
   prim 3 110 2 2,prim 3 110 110 110,prim 3 110 110 2,primLit 122 2,
   prim 3 110 110 122,
   prim 3 122 6 0,prim 3 123 7 23,
   primLit 118 0]

theorem roundHeader_values {w} (j : Nat) (st : Data w) (hzero : st.1 0=0) :
    let e := exec (roundHeader j) st
    e.1 100 = st.2 (st.1 22+BitVec.ofNat w (4*j+1)) ∧
    e.1 5 = st.2 (st.1 22+BitVec.ofNat w (4*j+2)) ∧
    e.1 99 = (st.1 2+st.1 2)+(st.1 2+st.1 2)+st.1 2+st.1 2 ∧
    e.1 110 = (st.1 2+st.1 2)+(st.1 2+st.1 2)+st.1 2+BitVec.ofNat w 2 ∧
    e.1 122=st.1 6 ∧ e.1 123=st.1 7+st.1 23 ∧ e.1 118=0 ∧ e.2=st.2 := by
  simp [exec,roundHeader,prim,primLit,Prim.eval,hzero]

def clearRound : Code := fill 122 123 0 1

def outputAddr (stage : Nat) : Code :=
  .seq (mulConst 124 28 stage) (straight
    [prim 3 124 124 118,primLit 125 2,prim 9 124 124 125,prim 3 124 27 124])

theorem outputAddr_eval {w} (stage : Nat) (st : Data w) :
    let mid := regWrite st 124 (BitVec.ofNat w stage * st.1 28)
    Eval (outputAddr stage) st (stage+1+4) (exec
      [prim 3 124 124 118,primLit 125 2,prim 9 124 124 125,prim 3 124 27 124] mid) := by
  exact Eval.seq (mul_const_closed 124 28 stage st (by decide)) (eval_straight _ _)

def emitEnter (stage : Nat) : Code :=
  .seq (outputAddr stage) (emitFour 124 1 16 111 16 112)
def emitLeave (stage : Nat) : Code :=
  .seq (outputAddr stage) (emitFour 124 1 17 114 17 113)
def emitCenter (stage : Nat) : Code :=
  .seq (outputAddr stage) (emitFour 124 1 96 97 96 98)

def roundBody (j rounds : Nat) (chooseCode updateCode : Code) : Code :=
  seqList [straight loadEdge,straight beforeEdge,chooseCode,updateCode,
    straight afterEdge,emitEnter j,emitLeave (2*rounds-j),straight storeEdge]

def roundCode (j rounds : Nat) (chooseCode updateCode : Code) : Code :=
  seqList [straight (roundHeader j),clearRound,.loop ⟨true,118,28⟩ (roundBody j rounds chooseCode updateCode)]

def centerBody (rounds : Nat) : Code :=
  seqList [straight loadEdge,emitCenter rounds,add 118 118 1]

def driver (rounds : Nat) (chooseCode updateCode : Code) : Code :=
  seqList ([straight loadHeader,straight setupArrays,initLoop] ++
    (List.range rounds).map (fun j => roundCode j rounds chooseCode updateCode) ++
    [literal 118 0,.loop ⟨true,118,28⟩ (centerBody rounds)])

def program (rounds : Nat) (chooseCode updateCode : Code) : Array (LCRNative.Instr 128) :=
  LCRCode.program 0 (driver rounds chooseCode updateCode)

-- Exact compiler bridge; evaluation still needs the concrete loop invariant.
theorem driver_native {w} (rounds : Nat) (chooseCode updateCode : Code)
    (d e : Data w) (k : Nat) (h : Eval (driver rounds chooseCode updateCode) d k e) :
    LCRNative.wordRun (program rounds chooseCode updateCode) (0,d.1,d.2) k =
      ((program rounds chooseCode updateCode).size,e.1,e.2) := by
  exact program_run 0 h


def outputData {w} (stage : Nat) (st : Data w) : Data w :=
  exec [prim 3 124 124 118,primLit 125 2,prim 9 124 124 125,prim 3 124 27 124]
    (regWrite st 124 (BitVec.ofNat w stage * st.1 28))

theorem outputData_values {w} (stage : Nat) (st : Data w) (hc : 2<2^w) :
    (outputData stage st).1 124 =
      st.1 27+BitVec.shiftLeft (BitVec.ofNat w stage*st.1 28+st.1 118) 2 ∧
      (outputData stage st).2 = st.2 := by
  simp [outputData,exec,prim,primLit,Prim.eval,regWrite,Nat.mod_eq_of_lt hc]

def enterData {w} (stage : Nat) (st : Data w) :=
  emitData (outputData stage st) 124 1 16 111 16 112
def leaveData {w} (stage : Nat) (st : Data w) :=
  emitData (outputData stage st) 124 1 17 114 17 113
def centerData {w} (stage : Nat) (st : Data w) :=
  emitData (outputData stage st) 124 1 96 97 96 98

theorem enter_eval {w} (stage : Nat) (st : Data w) :
    Eval (emitEnter stage) st (stage+12) (enterData stage st) := by
  have h := Eval.seq (outputAddr_eval stage st) (emit_four_eval 124 1 16 111 16 112 (outputData stage st))
  simpa [emitEnter,enterData,outputData,Nat.add_assoc] using h
theorem leave_eval {w} (stage : Nat) (st : Data w) :
    Eval (emitLeave stage) st (stage+12) (leaveData stage st) := by
  have h := Eval.seq (outputAddr_eval stage st) (emit_four_eval 124 1 17 114 17 113 (outputData stage st))
  simpa [emitLeave,leaveData,outputData,Nat.add_assoc] using h
theorem center_eval {w} (stage : Nat) (st : Data w) :
    Eval (emitCenter stage) st (stage+12) (centerData stage st) := by
  have h := Eval.seq (outputAddr_eval stage st) (emit_four_eval 124 1 96 97 96 98 (outputData stage st))
  simpa [emitCenter,centerData,outputData,Nat.add_assoc] using h

def beforeData {w} (st : Data w) := exec beforeEdge (exec loadEdge st)
def nextData {w} (j rounds : Nat) (st : Data w) :=
    exec storeEdge (leaveData (2*rounds-j) (enterData j (exec afterEdge st)))

theorem roundBody_eval {w} (j rounds : Nat) (chooseCode updateCode : Code)
    (st chosen updated : Data w) (kc ku : Nat)
    (hchoose : Eval chooseCode (beforeData st) kc chosen)
    (hupdate : Eval updateCode chosen ku updated) :
    Eval (roundBody j rounds chooseCode updateCode) st
      (6+12+kc+ku+13+(j+12)+(2*rounds-j+12)+7) (nextData j rounds updated) := by
  have e := Eval.seq (eval_straight loadEdge st)
      (Eval.seq (beforeEdge_eval (exec loadEdge st))
        (Eval.seq hchoose (Eval.seq hupdate
         (Eval.seq (afterEdge_eval updated)
          (Eval.seq (enter_eval j (exec afterEdge updated))
           (Eval.seq (leave_eval (2*rounds-j) (enterData j (exec afterEdge updated)))
             (Eval.seq (eval_straight storeEdge _) (Eval.skip _))))))))
  convert e using 1 <;> simp [roundBody,beforeData,nextData,seqList,loadEdge,storeEdge] <;> omega

theorem centerBody_eval {w} (rounds : Nat) (st : Data w) :
    Eval (centerBody rounds) st (6+rounds+12+1)
      (addData (centerData rounds (exec loadEdge st)) 118 118 1) := by
  have e := Eval.seq (eval_straight loadEdge st)
    (Eval.seq (center_eval rounds (exec loadEdge st))
      (Eval.seq (eval_add 118 118 1 _) (Eval.skip _)))
  simpa [centerBody,seqList,addData,regWrite,Nat.add_assoc,loadEdge] using e

end LCRDriver
namespace LCRDriver
open LCRCode
open scoped BigOperators
theorem roundLoop_eval {w} (j rounds n : Nat) (chooseCode updateCode : Code)
    (st chosen updated : Nat → Data w) (kc ku : Nat → Nat)
    (hchoose : ∀ i<n,Eval chooseCode (beforeData (st i)) (kc i) (chosen i))
    (hupdate : ∀ i<n,Eval updateCode (chosen i) (ku i) (updated i))
    (hnxt : ∀ i<n,st (i+1)=nextData j rounds (updated i))
    (hg : ∀ i<n,((st i).1 118).toNat < ((st i).1 28).toNat)
    (ht : ((st n).1 28).toNat≤((st n).1 118).toNat) (hj : j≤2*rounds) :
    Eval (.loop ⟨true,118,28⟩ (roundBody j rounds chooseCode updateCode))
      (st 0) ((∑ i∈Finset.range n,(kc i+ku i))+ (64+2*rounds)*n+2) (st n) := by
  let cost (i : Nat) := 6+12+kc i+ku i+13+(j+12)+(2*rounds-j+12)+7
  have e := eval_loop_costs (c:=⟨true,118,28⟩) (b:=roundBody j rounds chooseCode updateCode) n cost st
    (fun i hi => by simp [Cond.test,hg i hi])
    (fun i hi => by rw [hnxt i hi]; exact roundBody_eval j rounds chooseCode updateCode _ _ _ _ _ (hchoose i hi) (hupdate i hi))
    (by simp [Cond.test,not_lt.mpr ht])
  have eq : ∀ i,cost i=kc i+ku i+(62+2*rounds) := by intro i; dsimp [cost]; omega
  have hsum : (∑ i∈Finset.range n,cost i)+2*n+2 =
      (∑ i∈Finset.range n,(kc i+ku i))+(64+2*rounds)*n+2 := by
    simp only [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    simp only [Nat.cast_id]; ring
  rwa [hsum] at e
end LCRDriver

namespace LCRFinal
open LCRExecAdvice
abbrev Data (g : Nat) := LCRCode.Data 128 (32*g)
def rv {g} (s : Data g) (r : Fin 128) := (s.1 r).toNat
def mv {g} (s : Data g) (a : Nat) := (s.2 (BitVec.ofNat (32*g) a)).toNat
def HeaderRep (d g : Nat) (s : Data g) : Prop :=
  rv s 0=0 ∧ rv s 1=1 ∧ rv s 30=adviceBase g ∧
  (∀ p ∈ LCRDriver.headerMap, rv s p.1=headerWord d g p.2) ∧
  rv s 119=workspaceBase d g+2*M d g ∧
  rv s 120=workspaceBase d g+3*M d g ∧
  rv s 121=workspaceBase d g+4*M d g
def AdviceRep (d g : Nat) (F : LCRAdvice.Family (D d g) g) (s : Data g) :=
  ∀ i < adviceSize d g, mv s (adviceBase g+i)=adviceAt d g F i
def ArrayRep (d g : Nat) (s : Data g)
    (pref left right : Fin (2^g) → Nat) : Prop :=
  ∀ i, mv s (workspaceBase d g+2*M d g+i.val)=pref i ∧
       mv s (workspaceBase d g+3*M d g+i.val)=left i ∧
       mv s (workspaceBase d g+4*M d g+i.val)=right i
def RoundRep (d g j : Nat) (s : Data g) : Prop :=
  rv s 5=totalBlocks d g j ∧ rv s 99=6*h d g ∧
  rv s 100=kExp d g j ∧ rv s 110=5*h d g+2
def RecordRep (d g : Nat) (s : Data g) (stage : Nat) (i : Fin (2^g)) (a b c e : Nat) : Prop :=
  let p := outputBase d g + 4*(stage*2^g+i.val)
  mv s p=a ∧ mv s (p+1)=b ∧ mv s (p+2)=c ∧ mv s (p+3)=e
end LCRFinal

namespace LCRFinal
open LCRExecAdvice
def BankRep (d g j : Nat) (s : Data g) (pos : LCRGreedy.Ends (Fin (2^g)))
    (F : LCRAdvice.Family (D d g) g) (st : LCRGreedy.State (Fin (2^g)) (D d g)) : Prop :=
  (∀ (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g)),
      mv s (workspaceBase d g+(side.toNat*totalBlocks d g j+b.val)*D d g+c.val)
        = LCRGreedy.count pos st side b.val c) ∧
  (∀ (side : Bool) (b : Fin (totalBlocks d g j)) (u : Fin ((D d g)^4))
      (i : Fin (LCRBridge.Len g)),
      (s.2 (BitVec.ofNat (32*g)
         (workspaceBase d g+M d g+(side.toNat*totalBlocks d g j+b.val)*(D d g)^4+u.val))).getLsbD i.val
        = decide (F u i ∈ LCRGreedy.forbidden pos st side b.val))
def FrameOutsideBanks (d g : Nat) (a b : Data g) :=
  ∀ p : Nat, p < workspaceBase d g ∨ workspaceBase d g+2*M d g ≤ p → mv b p = mv a p
end LCRFinal

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

abbrev W (g : Nat) := BitVec (32*g)
def start {d g} (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    LCRFinal.Data g := (fun _ => 0,initialMemory d g F π)

def Frame (d g : Nat) (a b : LCRFinal.Data g) :=
  ∀ p : Nat, p<2^(32*g) → p < workspaceBase d g ∨ workspaceBase d g+2*M d g ≤ p → mv b p=mv a p

theorem word_eq {w} {a : BitVec w} {x : Nat} (h : a.toNat=x) :
    a=BitVec.ofNat w x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,← h,Nat.mod_eq_of_lt a.isLt]

theorem word_add {w} {a b : Nat} :
    BitVec.ofNat w a+BitVec.ofNat w b=BitVec.ofNat w (a+b) := by rw [BitVec.ofNat_add]

theorem word_read_fit {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) (i : Nat) (hi : i<adviceSize d g) :
    initialMemory d g F π (BitVec.ofNat (32*g) (adviceBase g+i))=BitVec.ofNat (32*g) (adviceAt d g F i) :=
  word_eq (initialAdvice_read hd hg F π i hi)

theorem start_advice {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    AdviceRep d g F (start F π) :=
  fun i hi => initialAdvice_read hd hg F π i hi

theorem start_n {d g} (hg : 0<g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    (start F π).2 1=BitVec.ofNat (32*g) (2^g) := by
  have h : 1<(2:Nat)^(32*g) := by
    have hh : (2:Nat)^1≤2^(32*g) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  change initialMemory d g F π (BitVec.ofNat (32*g) 1)=_
  simp [initialMemory,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem start_perm {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) (i : Fin (2^g)) :
    (start F π).2 (BitVec.ofNat (32*g) (3+i.val))=BitVec.ofNat (32*g) (π i).val := by
  have hc := capacity_bound hd hg
  have hi := i.isLt
  have h : 3+i.val<2^(32*g) := by unfold workspaceBase outputBase adviceBase at hc; omega
  change initialMemory d g F π _=_
  unfold initialMemory
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show 3+i.val=i.val+3 by omega]
  simp [hi]

-- The literal header loads, independently of the initial registers.
theorem header_regs {w} (s : LCRDriver.Data w) :
    let t := exec loadHeader s
    t.1 0=0 ∧ t.1 1=1 ∧ t.1 30=s.2 1+BitVec.ofNat w 3 ∧ t.2=s.2 ∧
    ∀ p∈headerMap,t.1 p.1=s.2 (s.2 1+BitVec.ofNat w 3+BitVec.ofNat w p.2) := by
  simp only [loadHeader,headerMap,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
  dsimp only [exec,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp [primLit,prim,Prim.eval,headerMap]

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

def headers {d g} (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :=
  exec setupArrays (exec loadHeader (start F π))

theorem setup_preserve {w} (s : LCRDriver.Data w) (x : Fin 128)
    (h0 : x≠118) (h1 : x≠119) (h2 : x≠120) (h3 : x≠121) :
    (exec setupArrays s).1 x=s.1 x := by
  simp [exec,setupArrays,prim,primLit,Prim.eval,h0,h1,h2,h3]

theorem headers_mem {d g} (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    (headers F π).2=(start F π).2 := by
  rw [headers,(setupArrays_values _).2.2.2.2,(header_regs _).2.2.2.1]

theorem header_index_lt {d g} (k : Nat) (hk : k<24) : k<adviceSize d g := by
  unfold adviceSize freeRel occBitRel occRowRel directoryRel stringRel pointerRel metadataRel
  have hpos : 0<(2:Nat)^(g/2) := by positivity
  omega

theorem load_values {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    let s := exec loadHeader (start F π)
    s.1 0=0 ∧ s.1 1=1 ∧ s.1 30=BitVec.ofNat (32*g) (adviceBase g) ∧
    (∀ p∈headerMap,s.1 p.1=BitVec.ofNat (32*g) (headerWord d g p.2)) := by
  have hpos : 0<g := by have := (max_le_iff.mp hg).2; omega
  have hh := header_regs (start F π)
  rw [start_n hpos F π] at hh
  refine ⟨hh.1,hh.2.1,?_,?_⟩
  · rw [hh.2.2.1,word_add]
    congr 1; unfold adviceBase; omega
  · intro p hp
    have hk : p.2<24 := by
      have hall : ∀ p∈headerMap,p.2<24 := by decide
      exact hall p hp
    rw [hh.2.2.2.2 p hp,word_add,word_add]
    have ha : 2^g+3=adviceBase g := by unfold adviceBase; omega
    rw [ha]
    change initialMemory d g F π _ = _
    rw [word_read_fit hd hg F π p.2 (header_index_lt p.2 hk)]
    congr 1
    exact advice_header d g F ⟨p.2,hk⟩

theorem headers_correct {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    HeaderRep d g (headers F π) ∧ AdviceRep d g F (headers F π) ∧ rv (headers F π) 118=0 := by
  let s := exec loadHeader (start F π)
  have hh := load_values hd hg F π
  have hs := setupArrays_values s
  have hc := capacity_bound hd hg
  have hm : 0<M d g := by unfold M; positivity
  have hbase : adviceBase g<2^(32*g) := by unfold workspaceBase outputBase at hc; omega
  have h1 : 1<2^(32*g) := by have := (max_le_iff.mp hg).2; have hpow := Nat.pow_le_pow_right (show (1:Nat)≤2 by decide) (show 1≤32*g by omega); omega
  have he24 := hh.2.2.2 (24,15) (by decide)
  have he23 := hh.2.2.2 (23,12) (by decide)
  change s.1 24=BitVec.ofNat (32*g) (workspaceBase d g) at he24
  change s.1 23=BitVec.ofNat (32*g) (M d g) at he23
  have hassist : ∀ k : Nat, k≤4 → workspaceBase d g+k*M d g<2^(32*g) := by
    intro k hk
    have hkm := Nat.mul_le_mul_right (M d g) hk
    omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold headers rv
    rw [setup_preserve _ _ (by decide) (by decide) (by decide) (by decide),hh.1]
    rfl
  · unfold headers rv
    rw [setup_preserve _ _ (by decide) (by decide) (by decide) (by decide),hh.2.1]
    exact Nat.mod_eq_of_lt h1
  · unfold headers rv
    rw [setup_preserve _ _ (by decide) (by decide) (by decide) (by decide),hh.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hbase]
  · intro p hp
    have hne : ∀ p∈headerMap, p.1≠118 ∧ p.1≠119 ∧ p.1≠120 ∧ p.1≠121 := by decide
    have hn := hne p hp
    unfold headers rv
    rw [setup_preserve _ _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2,hh.2.2.2 p hp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (header_fits hd hg p.2)]
  · change ((exec setupArrays s).1 119).toNat = _
    rw [hs.1,he24,he23,word_add,word_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := hassist 2 (by decide); omega)]
    omega
  · change ((exec setupArrays s).1 120).toNat = _
    rw [hs.2.1,he24,he23,word_add,word_add,word_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := hassist 3 (by decide); omega)]
    omega
  · change ((exec setupArrays s).1 121).toNat = _
    rw [hs.2.2.1,he24,he23,word_add,word_add,word_add,word_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := hassist 4 (by decide); omega)]
    omega
  · intro i hi
    unfold mv
    rw [headers_mem]
    exact start_advice hd hg F π i hi
  · change ((exec setupArrays s).1 118).toNat = _
    rw [hs.2.2.2.1]; rfl

theorem headers_eval {d g} (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    Eval (.seq (straight loadHeader) (straight setupArrays)) (start F π) 74 (headers F π) := by
  exact Eval.seq (eval_straight _ _) (eval_straight _ _)

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode
theorem header_congr {d g} {s t : LCRFinal.Data g} (hs : HeaderRep d g s)
    (h : ∀ x, x∈([0,1,30,119,120,121] : List (Fin 128)) ∨ (∃ p∈headerMap,p.1=x) → t.1 x=s.1 x) :
    HeaderRep d g t := by
  rcases hs with ⟨h0,h1,h30,hm,h119,h120,h121⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [rv,h 0 (Or.inl (by decide))] using h0
  · simpa [rv,h 1 (Or.inl (by decide))] using h1
  · simpa [rv,h 30 (Or.inl (by decide))] using h30
  · intro p hp; simpa [rv,h p.1 (Or.inr ⟨p,hp,rfl⟩)] using hm p hp
  · simpa [rv,h 119 (Or.inl (by decide))] using h119
  · simpa [rv,h 120 (Or.inl (by decide))] using h120
  · simpa [rv,h 121 (Or.inl (by decide))] using h121

theorem header_122_ne (x : Fin 128) (hx : x∈([0,1,30,119,120,121] : List (Fin 128)) ∨ (∃ p∈headerMap,p.1=x)) :
    x≠122 := by
  rcases hx with h|⟨p,hp,rfl⟩
  · exact (by decide : ∀ x∈([0,1,30,119,120,121] : List (Fin 128)), x≠122) x h
  · exact (by decide : ∀ p∈headerMap,p.1≠122) p hp

theorem round_preserve {w} (s : LCRDriver.Data w) (j : Nat) (x : Fin 128)
    (hx : x∈([0,1,30,119,120,121] : List (Fin 128)) ∨ (∃ p∈headerMap,p.1=x)) :
    (exec (roundHeader j) s).1 x=s.1 x := by
  have h : x≠5 ∧ x≠99 ∧ x≠100 ∧ x≠110 ∧ x≠118 ∧ x≠122 ∧ x≠123 := by
    rcases hx with h|⟨p,hp,rfl⟩
    · exact (by decide : ∀ x∈([0,1,30,119,120,121] : List (Fin 128)), x≠5 ∧ x≠99 ∧ x≠100 ∧ x≠110 ∧ x≠118 ∧ x≠122 ∧ x≠123) x h
    · exact (by decide : ∀ p∈headerMap,p.1≠5 ∧ p.1≠99 ∧ p.1≠100 ∧ p.1≠110 ∧ p.1≠118 ∧ p.1≠122 ∧ p.1≠123) p hp
  rcases h with ⟨h5,h99,h100,h110,h118,h122,h123⟩
  simp [exec,roundHeader,prim,primLit,Prim.eval,h5,h99,h100,h110,h118,h122,h123]

theorem headerWord_eq {d g} {s : LCRFinal.Data g} (hs : HeaderRep d g s) (p : Fin 128 × Nat) (hp : p∈headerMap) :
    s.1 p.1=BitVec.ofNat (32*g) (headerWord d g p.2) := word_eq (hs.2.2.2.1 p hp)

theorem round_header_correct {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (s : LCRFinal.Data g)
    (hs : HeaderRep d g s) (ha : AdviceRep d g F s) (hj : j<LCRLayout.rounds d) :
    let t := exec (roundHeader j) s
    HeaderRep d g t ∧ AdviceRep d g F t ∧ RoundRep d g j t ∧ rv t 118=0 ∧
    rv t 122=workspaceBase d g ∧ rv t 123=workspaceBase d g+2*M d g ∧ t.2=s.2 := by
  have h0 : s.1 0=0 := word_eq hs.1
  have hv := roundHeader_values j s h0
  have hhead : HeaderRep d g (exec (roundHeader j) s) := header_congr hs (round_preserve s j)
  have h2 := headerWord_eq hs (2,0) (by decide)
  have h22 := headerWord_eq hs (22,11) (by decide)
  have h6 := headerWord_eq hs (6,13) (by decide)
  have h7 := headerWord_eq hs (7,14) (by decide)
  have h23 := headerWord_eq hs (23,12) (by decide)
  change s.1 2=BitVec.ofNat (32*g) (h d g) at h2
  change s.1 22=BitVec.ofNat (32*g) (adviceBase g+metadataRel) at h22
  change s.1 6=BitVec.ofNat (32*g) (workspaceBase d g) at h6
  change s.1 7=BitVec.ofNat (32*g) (workspaceBase d g+M d g) at h7
  change s.1 23=BitVec.ofNat (32*g) (M d g) at h23
  have hc := capacity_bound hd hg
  have hm : 0<M d g := by unfold M; positivity
  have hlo := M_lower d g
  have hn := LCRAdvice.succ_le_two_pow g
  have hh : h d g≤g := Nat.div_le_self _ _
  have hmeta : ∀ k : Fin 4, metadataRel+4*j+k.val<adviceSize d g := by
    intro k
    have hk := k.isLt
    have hpos : 0<(2:Nat)^(g/2) := by positivity
    unfold adviceSize freeRel occBitRel occRowRel directoryRel stringRel pointerRel
    omega
  have hread (k : Fin 4) :
      s.2 (BitVec.ofNat (32*g) (adviceBase g+metadataRel+ (4*j+k.val))) =
        BitVec.ofNat (32*g) (roundWord d g j k.val) := by
    rw [Nat.add_assoc]
    apply word_eq
    change mv s (adviceBase g+(metadataRel+ (4*j+k.val)))=_
    rw [show metadataRel+(4*j+k.val)=metadataRel+4*j+k.val by omega,ha _ (hmeta k),
      advice_round d g F ⟨j,by omega⟩ k]
  refine ⟨hhead,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,hv.2.2.2.2.2.2.2⟩
  · intro i hi; unfold mv; rw [hv.2.2.2.2.2.2.2]; exact ha i hi
  · unfold rv
    have hr2 : s.2 (BitVec.ofNat (32*g) (adviceBase g+metadataRel+(4*j+2))) = BitVec.ofNat (32*g) (roundWord d g j 2) := hread (2 : Fin 4)
    rw [hv.2.1,h22,word_add,hr2,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (round_fits hd hg (by omega) 2)]
    rfl
  · unfold rv
    rw [hv.2.2.1,h2]
    simp only [word_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold rv
    have hr1 : s.2 (BitVec.ofNat (32*g) (adviceBase g+metadataRel+(4*j+1))) = BitVec.ofNat (32*g) (roundWord d g j 1) := hread (1 : Fin 4)
    rw [hv.1,h22,word_add,hr1,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (round_fits hd hg (by omega) 1)]
    rfl
  · unfold rv
    rw [hv.2.2.2.1,h2]
    simp only [word_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold rv; rw [hv.2.2.2.2.2.2.1]; rfl
  · unfold rv; rw [hv.2.2.2.2.1,h6,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · unfold rv; rw [hv.2.2.2.2.2.1,h7,h23,word_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

def filled {g} (s : LCRFinal.Data g) (base i : Nat) : LCRFinal.Data g :=
  (Function.update s.1 122 (BitVec.ofNat (32*g) (base+i)),
    fun a => if base≤a.toNat ∧ a.toNat<base+i then 0 else s.2 a)

theorem filled_eval {g} (s : LCRFinal.Data g) (base T : Nat)
    (hcap : base+T<2^(32*g))
    (hp : s.1 122=BitVec.ofNat (32*g) base) (he : s.1 123=BitVec.ofNat (32*g) (base+T))
    (h0 : s.1 0=0) (h1 : s.1 1=1) :
    Eval clearRound s (4*T+2) (filled s base T) := by
  apply fill_eval 122 123 0 1 s T (filled s base)
  · unfold filled
    rw [Nat.add_zero,← hp]
    congr
    · exact Function.update_eq_self _ _
    · funext a
      simp [show ¬(base≤a.toNat ∧ a.toNat<base) by omega]
  · intro i hi
    have ha : base+i<2^(32*g) := by omega
    unfold filled fillData addData storeData regWrite
    simp only [Function.update_self,Function.update_of_ne (by decide : (0:Fin 128)≠122),
      Function.update_of_ne (by decide : (1:Fin 128)≠122),h0,h1]
    congr 1
    · rw [show (1 : BitVec (32*g))=BitVec.ofNat (32*g) 1 by rfl,word_add]
      simp only [Function.update_idem,Nat.add_assoc,Nat.add_comm 1]
    · funext a
      by_cases hx : a=BitVec.ofNat (32*g) (base+i)
      · subst a
        rw [Function.update_self,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,if_pos (by omega)]
      · rw [Function.update_of_ne hx]
        have hne : a.toNat≠base+i := by
          intro hh; exact hx (word_eq hh)
        by_cases hcond : base≤a.toNat ∧ a.toNat<base+i
        · rw [if_pos hcond,if_pos (by omega)]
        · rw [if_neg hcond,if_neg (by omega)]
  · intro i hi
    simp [filled,he,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show base+i<2^(32*g) by omega),Nat.mod_eq_of_lt hcap]
    omega
  · simp [filled,he,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hcap]

theorem filled_frame {d g} (s : LCRFinal.Data g) (hcap : workspaceBase d g+2*M d g<2^(32*g)) :
    Frame d g s (filled s (workspaceBase d g) (2*M d g)) := by
  intro p hp ho
  unfold mv filled
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]
  rw [if_neg (by omega)]

theorem filled_header {d g} (s : LCRFinal.Data g) (hs : HeaderRep d g s) (base T : Nat) :
    HeaderRep d g (filled s base T) := by
  apply header_congr hs
  intro x hx
  exact Function.update_of_ne (header_122_ne x hx) _ _

theorem filled_round {d g j} (s : LCRFinal.Data g) (hs : RoundRep d g j s) (base T : Nat) :
    RoundRep d g j (filled s base T) := by
  simpa [RoundRep,rv,filled] using hs

theorem initial_count_zero {d g} (hd : 0<D d g) (pos : LCRGreedy.Ends (Fin (2^g))) (side : Bool) (b : Nat) (c : Fin (D d g)) :
    LCRGreedy.count pos (LCRGreedy.initial hd) side b c=0 := by
  unfold LCRGreedy.count LCRGreedy.bucket
  change (Finset.filter _ (∅ : Finset (Fin (2^g)))).card = 0
  rw [Finset.filter_empty]; rfl
theorem initial_forbidden_empty {d g} (hd : 0<D d g) (pos : LCRGreedy.Ends (Fin (2^g))) (side : Bool) (b : Nat) :
    LCRGreedy.forbidden pos (LCRGreedy.initial hd) side b=∅ := by
  have hcap : 0<LCRGreedy.cap (D d g) := by unfold LCRGreedy.cap; positivity
  ext c; simp [LCRGreedy.forbidden,initial_count_zero hd,hcap.not_ge]

theorem cleared_BankRep {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (hj : j≤LCRLayout.rounds d) (s : LCRFinal.Data g)
    (F : LCRAdvice.Family (D d g) g) (pos : LCRGreedy.Ends (Fin (2^g))) :
    BankRep d g j (filled s (workspaceBase d g) (2*M d g)) pos F
      (LCRGreedy.initial (show 0<D d g by unfold D; positivity)) := by
  have hD : 0<D d g := by unfold D; positivity
  have hc := capacity_bound hd hg
  have hm : 0<M d g := by unfold M; positivity
  have hcb := bank_counter_bound (g:=g) hd hj
  have hmb := bank_count_bound (g:=g) hd hj
  constructor
  · intro side b c
    have hh : (side.toNat*totalBlocks d g j+b.val)*D d g+c.val<M d g := by
      have hx := b.isLt
      have hy := c.isLt
      have hs : side.toNat≤1 := by cases side <;> decide
      have hA : side.toNat*totalBlocks d g j+b.val+1≤2*totalBlocks d g j := by
        have := Nat.mul_le_mul_right (totalBlocks d g j) hs
        omega
      have hz := Nat.mul_le_mul_right (D d g) hA
      rw [Nat.add_mul,Nat.one_mul] at hz
      omega
    unfold mv filled
    simp only [Prod.snd]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),if_pos (by omega),initial_count_zero hD]
    rfl
  · intro side b u i
    have hh : (side.toNat*totalBlocks d g j+b.val)*(D d g)^4+u.val<M d g := by
      have hx := b.isLt
      have hy := u.isLt
      have hs : side.toNat≤1 := by cases side <;> decide
      have hA : side.toNat*totalBlocks d g j+b.val+1≤2*totalBlocks d g j := by
        have := Nat.mul_le_mul_right (totalBlocks d g j) hs
        omega
      have hz := Nat.mul_le_mul_right ((D d g)^4) hA
      rw [Nat.add_mul,Nat.one_mul] at hz
      omega
    unfold filled
    simp only [Prod.snd]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),if_pos (by omega),initial_forbidden_empty hD]
    simp

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

set_option maxHeartbeats 1000000 in
theorem clear_eval_correct {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (s : LCRFinal.Data g)
    (hs : HeaderRep d g s) (ha : AdviceRep d g F s) (hj : j<LCRLayout.rounds d)
    (pos : LCRGreedy.Ends (Fin (2^g))) :
    ∃ t : LCRFinal.Data g,
      Eval (.seq (straight (roundHeader j)) clearRound) s (8*M d g+20) t ∧
      HeaderRep d g t ∧ AdviceRep d g F t ∧ RoundRep d g j t ∧ rv t 118=0 ∧
      BankRep d g j t pos F (LCRGreedy.initial (show 0<D d g by unfold D; positivity)) ∧ Frame d g s t := by
  let a := exec (roundHeader j) s
  have hh := round_header_correct hd hg F s hs ha hj
  obtain ⟨ah,aa,ar,ac,ap,ae,am⟩ := hh
  have hc := capacity_bound hd hg
  have hm : 0<M d g := by unfold M; positivity
  have hf : workspaceBase d g+2*M d g<2^(32*g) := by omega
  have h0 : a.1 0=0 := word_eq ah.1
  have h1 : a.1 1=1 := word_eq ah.2.1
  let t := filled a (workspaceBase d g) (2*M d g)
  refine ⟨t,?_,filled_header a ah _ _,?_,filled_round a ar _ _,?_,cleared_BankRep hd hg (by omega) a F pos,?_⟩
  · have hev := Eval.seq (eval_straight (roundHeader j) s)
      (filled_eval a (workspaceBase d g) (2*M d g) hf (word_eq ap) (word_eq ae) h0 h1)
    simpa [a,t,roundHeader,show 18+ (4*(2*M d g)+2)=8*M d g+20 by omega] using hev
  · intro i hi
    have haddr : adviceBase g+i<workspaceBase d g := by unfold workspaceBase outputBase; omega
    have haddr' : adviceBase g+i<2^(32*g) := haddr.trans (by omega)
    have he := filled_frame a hf (adviceBase g+i) haddr' (Or.inl haddr)
    exact he.trans (aa i hi)
  · dsimp only [t,filled,rv,Prod.fst]
    rw [Function.update_of_ne (by decide : (118:Fin 128)≠122)]
    exact ac
  · intro p hp ho
    have he := filled_frame a hf p hp ho
    unfold mv at *
    exact he.trans (congrArg (fun m => (m (BitVec.ofNat (32*g) p)).toNat) am)

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

theorem addr_ne {w a b} (ha : a<2^w) (hb : b<2^w) (h : a≠b) :
    BitVec.ofNat w a≠BitVec.ofNat w b := by
  intro he
  apply h
  have hv := congrArg BitVec.toNat he
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hv

def initIter {g} (s : LCRFinal.Data g) : Nat → LCRFinal.Data g
  | 0 => s
  | i+1 => exec initEdge (initIter s i)

def InitRep {d g} (s0 s : LCRFinal.Data g) (π : Fin (2^g) ≃ Fin (2^g)) (i : Nat) :=
  HeaderRep d g s ∧ rv s 118=i ∧
  (∀ p<2^(32*g), p < workspaceBase d g+2*M d g ∨ workspaceBase d g+5*M d g≤p →
      s.2 (BitVec.ofNat (32*g) p)=s0.2 (BitVec.ofNat (32*g) p)) ∧
  (∀ k : Fin (2^g), k.val < i →
      mv s (workspaceBase d g+2*M d g+k.val)=0 ∧
      mv s (workspaceBase d g+3*M d g+k.val)=(π k).val ∧
      mv s (workspaceBase d g+4*M d g+k.val)=k.val)

theorem init_preserve {w} (s : LCRDriver.Data w) (x : Fin 128)
    (hx : x∈([0,1,30,119,120,121] : List (Fin 128)) ∨ (∃ p∈headerMap,p.1=x)) :
    (exec initEdge s).1 x=s.1 x := by
  have h : x≠118 ∧ x≠122 ∧ x≠123 := by
    rcases hx with h|⟨p,hp,rfl⟩
    · exact (by decide : ∀ x∈([0,1,30,119,120,121] : List (Fin 128)), x≠118 ∧ x≠122 ∧ x≠123) x h
    · exact (by decide : ∀ p∈headerMap,p.1≠118 ∧ p.1≠122 ∧ p.1≠123) p hp
  rcases h with ⟨h118,h122,h123⟩
  simp [exec,initEdge,prim,primLit,Prim.eval,h118,h122,h123]

set_option maxHeartbeats 1000000 in
theorem init_step {d g i} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g))
    (s : LCRFinal.Data g) (hi : i<2^g) (hs : InitRep (d:=d) (headers F π) s π i) :
    InitRep (d:=d) (headers F π) (exec initEdge s) π (i+1) := by
  rcases hs with ⟨hh,hcur,hframe,harr⟩
  have hc := capacity_bound hd hg
  have hlo := M_lower d g
  have hn : 2^g<M d g := by
    have hp : 0<(2:Nat)^g := by positivity
    omega
  have ha : 3+i<workspaceBase d g+2*M d g := by unfold workspaceBase outputBase adviceBase; omega
  have ha' : 3+i<2^(32*g) := by omega
  have hcap (k : Nat) (hk : k<2^g) (l : Nat) (hl : l≤4) : workspaceBase d g+l*M d g+k<2^(32*g) := by
    have := Nat.mul_le_mul_right (M d g) hl
    omega
  have h0 : s.1 0=0 := word_eq hh.1
  have h1 : s.1 1=1 := word_eq hh.2.1
  have hx := word_eq hcur
  have h119 := word_eq hh.2.2.2.2.1
  have h120 := word_eq hh.2.2.2.2.2.1
  have h121 := word_eq hh.2.2.2.2.2.2
  have hmem := initEdge_mem s
  rw [h119,h120,h121,hx,h0,word_add,word_add,word_add,word_add] at hmem
  have hp : s.2 (BitVec.ofNat (32*g) (3+i))=BitVec.ofNat (32*g) (π ⟨i,hi⟩).val := by
    rw [hframe _ ha' (Or.inl ha),headers_mem]
    exact start_perm hd hg F π ⟨i,hi⟩
  rw [hp] at hmem
  let a := workspaceBase d g+2*M d g+i
  let b := workspaceBase d g+3*M d g+i
  let c := workspaceBase d g+4*M d g+i
  have hmem' : (exec initEdge s).2 =
      Function.update (Function.update (Function.update s.2 (BitVec.ofNat (32*g) a) 0)
        (BitVec.ofNat (32*g) b) (BitVec.ofNat (32*g) (π ⟨i,hi⟩).val))
        (BitVec.ofNat (32*g) c) (BitVec.ofNat (32*g) i) := hmem
  have hca := hcap i hi 2 (by decide)
  have hcb := hcap i hi 3 (by decide)
  have hcc := hcap i hi 4 (by decide)
  refine ⟨header_congr hh (init_preserve s),?_,?_,?_⟩
  · unfold rv
    rw [(initEdge_regs s).1,hx,h1,show (1 : BitVec (32*g))=BitVec.ofNat (32*g) 1 by rfl,word_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · intro p hp ho
    rw [hmem',Function.update_of_ne (addr_ne hp hcc (by dsimp [c]; omega)),
      Function.update_of_ne (addr_ne hp hcb (by dsimp [b]; omega)),
      Function.update_of_ne (addr_ne hp hca (by dsimp [a]; omega))]
    exact hframe p hp ho
  · intro k hk
    have hka := hcap k.val k.isLt 2 (by decide)
    have hkb := hcap k.val k.isLt 3 (by decide)
    have hkc := hcap k.val k.isLt 4 (by decide)
    by_cases he : k.val=i
    · have hki : k=⟨i,hi⟩ := Fin.ext he
      subst k
      unfold mv
      change ((exec initEdge s).2 (BitVec.ofNat (32*g) a)).toNat=0 ∧
        ((exec initEdge s).2 (BitVec.ofNat (32*g) b)).toNat=(π ⟨i,hi⟩).val ∧
        ((exec initEdge s).2 (BitVec.ofNat (32*g) c)).toNat=i
      rw [hmem']
      rw [Function.update_of_ne (addr_ne hca hcc (by dsimp [a,c]; omega)),
        Function.update_of_ne (addr_ne hca hcb (by dsimp [a,b]; omega)),Function.update_self]
      rw [Function.update_of_ne (addr_ne hcb hcc (by dsimp [b,c]; omega)),Function.update_self,Function.update_self]
      simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (π ⟨i,hi⟩).val<2^(32*g) by have := (π ⟨i,hi⟩).isLt; omega),Nat.mod_eq_of_lt (show i<2^(32*g) by omega)]
    · have hki : k.val < i := by omega
      obtain ⟨hP,hL,hR⟩ := harr k hki
      unfold mv at *
      rw [hmem']
      constructor
      · rw [Function.update_of_ne (addr_ne hka hcc (by dsimp [c]; omega)),
          Function.update_of_ne (addr_ne hka hcb (by dsimp [b]; omega)),
          Function.update_of_ne (addr_ne hka hca (by dsimp [a]; omega))]
        exact hP
      constructor
      · rw [Function.update_of_ne (addr_ne hkb hcc (by dsimp [c]; omega)),
          Function.update_of_ne (addr_ne hkb hcb (by dsimp [b]; omega)),
          Function.update_of_ne (addr_ne hkb hca (by dsimp [a]; omega))]
        exact hL
      · rw [Function.update_of_ne (addr_ne hkc hcc (by dsimp [c]; omega)),
          Function.update_of_ne (addr_ne hkc hcb (by dsimp [b]; omega)),
          Function.update_of_ne (addr_ne hkc hca (by dsimp [a]; omega))]
        exact hR

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

theorem init_iter_spec {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) (i : Nat) (hi : i≤2^g) :
    InitRep (d:=d) (headers F π) (initIter (headers F π) i) π i := by
  induction i with
  | zero =>
    have hh := headers_correct hd hg F π
    exact ⟨hh.1,hh.2.2,fun _ _ _ => rfl,fun k h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ i ih => exact init_step hd hg F π _ (by omega) (ih (by omega))

theorem init_eval_correct {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (F : LCRAdvice.Family (D d g) g) (π : Fin (2^g) ≃ Fin (2^g)) :
    ∃ t : LCRFinal.Data g, Eval (.seq (.seq (straight loadHeader) (straight setupArrays)) initLoop)
      (start F π) (12*2^g+76) t ∧ HeaderRep d g t ∧ AdviceRep d g F t ∧
      ArrayRep d g t (fun _ => 0) (fun i => (π i).val) (fun i => i.val) ∧
      (∀ p<2^(32*g), p < workspaceBase d g+2*M d g ∨ workspaceBase d g+5*M d g≤p →
        mv t p=mv (start F π) p) := by
  let ss := initIter (headers F π)
  have hspec := init_iter_spec hd hg F π (2^g) (Nat.le_refl _)
  have hr28 (i : Nat) (hi : i≤2^g) : rv (ss i) 28=2^g :=
    (init_iter_spec hd hg F π i hi).1.2.2.2.1 (28,19) (by decide)
  have hloop : Eval initLoop (headers F π) (12*2^g+2) (ss (2^g)) :=
    initLoop_eval ss _ (fun _ _=>rfl)
      (fun i hi => by change rv (ss i) 118 < rv (ss i) 28; rw [(init_iter_spec hd hg F π i (by omega)).2.1,hr28 i (by omega)]; exact hi)
      (by change rv (ss (2^g)) 28≤rv (ss (2^g)) 118; rw [hr28 _ (Nat.le_refl _),hspec.2.1])
  refine ⟨ss (2^g),?_,hspec.1,?_,?_,?_⟩
  · have he := Eval.seq (headers_eval F π) hloop
    simpa only [show 74+(12*2^g+2)=12*2^g+76 by omega] using he
  · intro i hi
    have hc := capacity_bound hd hg
    have hadd : adviceBase g+i<workspaceBase d g := by unfold workspaceBase outputBase; omega
    have haddr : adviceBase g+i<2^(32*g) := by omega
    unfold mv
    rw [hspec.2.2.1 _ haddr (Or.inl (by omega)),headers_mem]
    exact initialAdvice_read hd hg F π i hi
  · intro k; exact hspec.2.2.2 k k.isLt
  · intro p hp ho
    unfold mv
    rw [hspec.2.2.1 p hp ho,headers_mem]

theorem init_clear_cost {d g} (hd : 0<d) :
    8*M d g+20≤(8*2^(3*LCRLayout.rounds d+8)+20)*2^g := by
  unfold M
  have hp : 0<(2:Nat)^g := by positivity
  rw [show g+3*LCRLayout.rounds d+8=g+(3*LCRLayout.rounds d+8) by omega,pow_add]
  have hh : 20≤20*2^g := by omega
  calc
    _ ≤ 8*(2^g*2^(3*LCRLayout.rounds d+8))+20*2^g := Nat.add_le_add_left hh _
    _ = (8*2^(3*LCRLayout.rounds d+8)+20)*2^g := by ring

end LCRFinalInit

namespace LCRFinalInit
open LCRExecAdvice LCRFinal LCRDriver LCRCode

theorem header_literals : ∀ p ∈ loadHeader, p.arg≤20 := by decide
theorem setup_literals : ∀ p ∈ setupArrays, p.arg≤20 := by decide
theorem init_literals : ∀ p ∈ initEdge, p.arg≤20 := by decide
theorem round_literals (j : Nat) : ∀ p ∈ roundHeader j, p.arg≤4*j+2 := by
  simp [roundHeader,primLit,prim]

theorem literal_capacity {d g} (hg : max (LCRBridge.minG d) 64≤g) (j : Nat) (hj : j≤LCRLayout.rounds d) :
    (∀ p∈loadHeader,p.arg<2^(32*g)) ∧ (∀ p∈setupArrays,p.arg<2^(32*g)) ∧
    (∀ p∈initEdge,p.arg<2^(32*g)) ∧ (∀ p∈roundHeader j,p.arg<2^(32*g)) := by
  have hmin := (max_le_iff.mp (max_le_iff.mp hg).1).2
  have h64 := (max_le_iff.mp hg).2
  have hpow := LCRAdvice.succ_le_two_pow g
  have hcap : g<2^(32*g) := (show g<2^g by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨fun p hp => (header_literals p hp).trans_lt (by omega),fun p hp => (setup_literals p hp).trans_lt (by omega),
    fun p hp => (init_literals p hp).trans_lt (by omega),fun p hp => (round_literals j p hp).trans_lt (by omega)⟩

end LCRFinalInit

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy
open LCRChoose (CountRep MaskRep StringRep FreeRep)

theorem headerReg {d g} {s : Data g} (H : HeaderRep d g s)
    (r : Fin 128) (i : Nat) (hi : (r,i) ∈ LCRDriver.headerMap) :
    rv s r=headerWord d g i := H.2.2.2.1 (r,i) hi

theorem word_of_rv {g} (s : Data g) (r : Fin 128) {a : Nat} (h : rv s r=a) :
    s.1 r=BitVec.ofNat (32*g) a := by rw [← h]; simp [rv]

theorem word_of_mv {g} (s : Data g) (a : Nat) {v : Nat} (h : mv s a=v) :
    s.2 (BitVec.ofNat (32*g) a)=BitVec.ofNat (32*g) v := by rw [←h]; simp [mv]

theorem add_word {w} (a b : BitVec w) (ha : a.toNat+b.toNat < 2^w) :
    a+b=BitVec.ofNat w (a.toNat+b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [LCRChoose.toNat_add_noWrap _ _ ha,LCRNative.ofNat_toNat_lt ha]

theorem base_fits {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64            ≤           g) :
    adviceBase g+adviceSize d g <  2^(32*g) := by
  have hh := capacity_bound hd hg
  have hM : 0<M d g := by unfold M; positivity
  unfold workspaceBase outputBase at hh
  omega

theorem counter_mask_capacity {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64            ≤           g)
    (hj : j            ≤           rounds d) (b : Fin (totalBlocks d g j)) :
    workspaceBase d g+(totalBlocks d g j+b.val)*D d g+D d g < 2^(32*g) ∧
    workspaceBase d g+M d g+(totalBlocks d g j+b.val)*(D d g)^4+(D d g)^4 < 2^(32*g) := by
  have H := bank_counter_bound (g:=g) hd hj
  have HM := bank_count_bound (g:=g) hd hj
  have hf := capacity_bound hd hg
  have hM : 0<M d g := by unfold M; positivity
  have h1 := Nat.mul_le_mul_right (D d g) (show totalBlocks d g j+b.val+1            ≤           2*totalBlocks d g j by omega)
  have h2 := Nat.mul_le_mul_right ((D d g)^4) (show totalBlocks d g j+b.val+1            ≤           2*totalBlocks d g j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h1 h2
  omega

theorem choice_countRep {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64            ≤           g)
    (hj : j            ≤           rounds d) (s : Data g) (pos : Ends (Fin (2^g)))
    (F : LCRAdvice.Family (D d g) g) (st : State (Fin (2^g)) (D d g)) (e : Fin (2^g))
    (H : HeaderRep d g s) (Q : RoundRep d g j s) (B : BankRep d g j s pos F st)
    (bl br : Fin (totalBlocks d g j))
    (hbl : bl.val=block (D d g) pos false e) (hbr : br.val=block (D d g) pos true e)
    (h16 : rv s 16=bl.val) (h17 : rv s 17=br.val) :
    LCRChoose.CountRep s (count pos st false (block (D d g) pos false e))
      (count pos st true (block (D d g) pos true e)) := by
  have hfit := (counter_mask_capacity hd hg hj br).1
  have h2 : rv s 2=h d g := headerReg H 2 0 (by decide)
  have h6 : rv s 6=workspaceBase d g := headerReg H 6 13 (by decide)
  have hbc := LCRChoose.counterBase_exact s (h d g) (D d g) (totalBlocks d g j) bl.val br.val
    (workspaceBase d g) rfl h2 Q.1 h16 h17 h6 hfit (by omega)
  intro c
  have hc := c.isLt
  have hcfit : c.val < 2^(32*g) := by omega
  have hLfit : workspaceBase d g+bl.val*D d g+c.val < 2^(32*g) := by
    have hh := Nat.mul_le_mul_right (D d g) (show bl.val            ≤           totalBlocks d g j+br.val by omega)
    omega
  have hRfit : workspaceBase d g+(totalBlocks d g j+br.val)*D d g+c.val < 2^(32*g) := by omega
  have hLeft : LCRChoose.leftCountBase s+BitVec.ofNat (32*g) c.val =
      BitVec.ofNat (32*g) (workspaceBase d g+bl.val*D d g+c.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [LCRChoose.toNat_add_noWrap,hbc.1,LCRNative.ofNat_toNat_lt hcfit,LCRNative.ofNat_toNat_lt hLfit]
    rw [hbc.1,LCRNative.ofNat_toNat_lt hcfit]; exact hLfit
  have hRight : LCRChoose.rightCountBase s+BitVec.ofNat (32*g) c.val =
      BitVec.ofNat (32*g) (workspaceBase d g+(totalBlocks d g j+br.val)*D d g+c.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [LCRChoose.toNat_add_noWrap,hbc.2,LCRNative.ofNat_toNat_lt hcfit,LCRNative.ofNat_toNat_lt hRfit]
    rw [hbc.2,LCRNative.ofNat_toNat_lt hcfit]; exact hRfit
  rw [hLeft,hRight]
  exact ⟨by simpa [mv,hbl] using B.1 false bl c,by simpa [mv,hbr] using B.1 true br c⟩

theorem choice_maskRep {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64            ≤           g)
    (hj : j            ≤           rounds d) (s : Data g) (pos : Ends (Fin (2^g)))
    (F : LCRAdvice.Family (D d g) g) (st : State (Fin (2^g)) (D d g)) (e : Fin (2^g))
    (H : HeaderRep d g s) (Q : RoundRep d g j s) (B : BankRep d g j s pos F st)
    (bl br : Fin (totalBlocks d g j)) (u : Fin ((D d g)^4))
    (hbl : bl.val=block (D d g) pos false e) (hbr : br.val=block (D d g) pos true e)
    (h16 : rv s 16=bl.val) (h17 : rv s 17=br.val) (h18 : rv s 18=u.val) :
    LCRChoose.MaskRep s (F u) (available pos st e) := by
  have hfit := (counter_mask_capacity hd hg hj br).2
  have h2 : rv s 2=h d g := headerReg H 2 0 (by decide)
  have h7 : rv s 7=workspaceBase d g+M d g := headerReg H 7 14 (by decide)
  have h64 := (max_le_iff.mp hg).2
  have hh := Nat.div_le_self g (6*d)
  have hp := LCRAdvice.succ_le_two_pow (32*g)
  have hmask := LCRChoose.maskAddr_exact s (h d g) (D d g) (totalBlocks d g j) bl.val br.val
    (workspaceBase d g+M d g) u.val rfl h2 Q.1 h16 h17 h7 h18 (by omega) (by unfold h; omega) hfit (by omega) u.isLt
  have hl : LCRChoose.leftMaskAddr s =
      BitVec.ofNat (32*g) (workspaceBase d g+M d g+bl.val*(D d g)^4+u.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [hmask.1,LCRNative.ofNat_toNat_lt]
    have hmul := Nat.mul_le_mul_right ((D d g)^4) (show bl.val            ≤           totalBlocks d g j+br.val by omega)
    have hu := u.isLt; omega
  have hr : LCRChoose.rightMaskAddr s =
      BitVec.ofNat (32*g) (workspaceBase d g+M d g+(totalBlocks d g j+br.val)*(D d g)^4+u.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [hmask.2,LCRNative.ofNat_toNat_lt]
    have hu := u.isLt; omega
  intro i
  change ((s.2 (LCRChoose.leftMaskAddr s)) ||| (s.2 (LCRChoose.rightMaskAddr s))).getLsbD i.val = _
  rw [hl,hr,BitVec.getLsbD_or]
  have hL := B.2 false bl u i
  have hR := B.2 true br u i
  simp only [Bool.toNat_false,Bool.toNat_true,zero_mul,zero_add,one_mul,hbl,hbr] at hL hR
  rw [hbl,hbr,hL,hR]
  simp [forbidden,available]
  by_cases ha : count pos st false (block (D d g) pos false e) (F u i) < cap (D d g) <;>
    by_cases hb : count pos st true (block (D d g) pos true e) (F u i) < cap (D d g) <;>
    simp_all
end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy
theorem wordAddNat {w} (a : BitVec w) (x y : Nat) (ha : a.toNat=x) (hfit : x+y < 2^w) :
    a+BitVec.ofNat w y=BitVec.ofNat w (x+y) := by
  apply BitVec.eq_of_toNat_eq
  have hy : y < 2^w := by omega
  rw [LCRChoose.toNat_add_noWrap,ha,LCRNative.ofNat_toNat_lt hy,LCRNative.ofNat_toNat_lt hfit]
  rw [ha,LCRNative.ofNat_toNat_lt hy]; exact hfit

theorem choice_freeRep {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64           ≤          g)
    (s : Data g) (F : LCRAdvice.Family (D d g) g) (H : HeaderRep d g s) (A : AdviceRep d g F s) :
    LCRChoose.FreeRep s (g/2) := by
  intro x
  have hbase := base_fits hd hg
  have h12 : rv s 12=adviceBase g+freeRel d g := headerReg H 12 10 (by decide)
  have hi : freeRel d g+x.val < adviceSize d g := by unfold adviceSize; have := x.isLt; omega
  have hf : adviceBase g+freeRel d g+x.val < 2^(32*g) := by omega
  rw [wordAddNat _ _ _ h12 hf]
  change mv s (adviceBase g+freeRel d g+x.val)=_
  have ha := A (freeRel d g+x.val) hi
  rw [advice_free] at ha
  simpa [Nat.add_assoc] using ha

theorem directory_le_advice (d g : Nat) : directoryRel d g          ≤          adviceSize d g := by
  calc
    _          ≤          occRowRel d g := by unfold occRowRel; omega
    _          ≤          occBitRel d g := by unfold occBitRel; omega
    _          ≤          freeRel d g := by unfold freeRel; omega
    _          ≤          _ := Nat.le_add_right _ _

theorem string_le_advice (d g : Nat) : stringRel d g          ≤          adviceSize d g :=
  (show stringRel d g          ≤          directoryRel d g by unfold directoryRel; omega).trans (directory_le_advice d g)

theorem choice_stringRep {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64           ≤          g)
    (s : Data g) (F : LCRAdvice.Family (D d g) g) (H : HeaderRep d g s) (A : AdviceRep d g F s)
    (u : Fin ((D d g)^4)) (hu : rv s 18=u.val) :
    LCRChoose.StringRep s (F u) := by
  intro i
  have hbase := base_fits hd hg
  have h8 : rv s 8=adviceBase g+pointerRel d := headerReg H 8 6 (by decide)
  have hi : pointerRel d+u.val < adviceSize d g := by
    have hu' := u.isLt
    calc
      _ < stringRel d g := by unfold stringRel; omega
      _          ≤          adviceSize d g := string_le_advice d g
  have hfit : adviceBase g+pointerRel d+u.val < 2^(32*g) := by omega
  have hinner : s.1 8+s.1 18=BitVec.ofNat (32*g) (adviceBase g+pointerRel d+u.val) := by
    rw [word_of_rv s 18 hu,wordAddNat _ _ _ h8 hfit]
  rw [hinner]
  have hp : mv s (adviceBase g+pointerRel d+u.val)=adviceBase g+stringRel d g+u.val*Len g := by
    simpa [Nat.add_assoc,advice_pointer] using A (pointerRel d+u.val) hi
  have henc := (encode u i).isLt
  have hf : adviceBase g+stringRel d g+u.val*Len g+i.val < 2^(32*g) := by
    change u.val*Len g+i.val < (D d g)^4*Len g at henc
    have hdir := directory_le_advice d g
    have hsum : stringRel d g+u.val*Len g+i.val < directoryRel d g := by unfold directoryRel; omega
    omega
  rw [wordAddNat _ _ _ hp hf]
  change mv s (adviceBase g+stringRel d g+u.val*Len g+i.val)=_
  have hs : stringRel d g+(encode u i).val < adviceSize d g := by
    calc
      _ < directoryRel d g := by unfold directoryRel; exact Nat.add_lt_add_left henc _
      _          ≤          adviceSize d g := directory_le_advice d g
  have ha := A (stringRel d g+(encode u i).val) hs
  rw [advice_string] at ha
  simpa [encode,Nat.add_assoc] using ha

end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy
theorem choice_supply {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64          ≤          g)
    (hj : j          ≤          rounds d) (s : Data g) (pos : Ends (Fin (2^g)))
    (F : LCRAdvice.Family (D d g) g) (st : State (Fin (2^g)) (D d g)) (e : Fin (2^g))
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s) (B : BankRep d g j s pos F st)
    (hinj : ∀ side, Function.Injective (pos side))
    (bl br : Fin (totalBlocks d g j))
    (hbl : bl.val=block (D d g) pos false e) (hbr : br.val=block (D d g) pos true e)
    (h16 : rv s 16=bl.val) (h17 : rv s 17=br.val)
    (h18 : rv s 18=(residue (D d g) (by unfold D;positivity) pos e).val) :
    ∃ (k : Nat) (t : Data g) (c : Fin (D d g)), LCRCode.Eval LCRChoose.chooseCode s k t ∧
      k          ≤          1000*(1+if (List.ofFn (F (residue (D d g) (by unfold D;positivity) pos e))).find? (available pos st e)=none then D d g else 0) ∧
      maskedChoice pos st e (List.ofFn (F (residue (D d g) (by unfold D;positivity) pos e)))=some c ∧
      rv t 19=c.val ∧ t.2=s.2 ∧ (∀ i, ¬LCRChoose.safeReg i → t.1 i=s.1 i) := by
  have hD : 0 < D d g := by unfold D; positivity
  let u := residue (D d g) hD pos e
  have h64 := (max_le_iff.mp hg).2
  have hs D : headerWord d g D < 2^(32*g) := header_fits hd hg D
  have hpow : D d g < 2^(32*g) := hs 1
  have hcover : Len g          ≤          48*(g/2) := by unfold Len; have hh:=LCRAdvice.chunk_count g (by omega); omega
  have hfit : 49*(g/2 ) < 2^(32*g) := by
    have hh := LCRAdvice.succ_le_two_pow g
    have hp : (2:Nat)^(g+6)          ≤          2^(32*g) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hp
    norm_num at hp
    omega
  exact LCRChoose.choice_greedy s pos st e (Len g) (g/2) (F u) hD hinj hpow
    (by omega) hcover hfit (headerReg H 3 1 (by decide)) (by apply BitVec.eq_of_toNat_eq; simpa [rv] using H.1) H.2.1
    (headerReg H 4 2 (by decide)) (headerReg H 13 3 (by decide))
    (headerReg H 14 4 (by decide)) (headerReg H 15 5 (by decide))
    (choice_freeRep hd hg s F H A)
    (choice_countRep hd hg hj s pos F st e H Q B bl br hbl hbr h16 h17)
    (choice_maskRep hd hg hj s pos F st e H Q B bl br u hbl hbr h16 h17 h18)
    (choice_stringRep hd hg s F H A u h18)
end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy

theorem directory_read {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64          ≤          g) (s:Data g)
    (F : LCRAdvice.Family (D d g) g) (A : AdviceRep d g F s) (c : Fin (D d g+1)) :
    mv s (adviceBase g+directoryRel d g+c.val)=occOffset F c.val := by
  have hc := c.isLt
  have hi : directoryRel d g+c.val < adviceSize d g := by
    calc
      _ < occRowRel d g := by unfold occRowRel; omega
      _          ≤          adviceSize d g := by
        exact (Nat.le_add_right (occRowRel d g) _).trans ((Nat.le_add_right (occBitRel d g) _).trans (Nat.le_add_right (freeRel d g) _))
  have HH := A (directoryRel d g+c.val) hi
  rw [advice_directory] at HH
  simpa [Nat.add_assoc] using HH

theorem occ_row_read {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64          ≤          g) (s:Data g)
    (F : LCRAdvice.Family (D d g) g) (A : AdviceRep d g F s) (c : Fin (D d g))
    (i : Nat) (hi : i < (occList F c).length) :
    mv s (adviceBase g+occRowRel d g+occOffset F c.val+i)=
      (row ((occList F c)[i])).val := by
  have hh := occIndex_lt F c i hi
  have hidx : occRowRel d g+occOffset F c.val+i < adviceSize d g := by
    calc
      _ < occBitRel d g := by unfold occBitRel; omega
      _          ≤          adviceSize d g := by exact (Nat.le_add_right (occBitRel d g) _).trans (Nat.le_add_right (freeRel d g) _)
  have ha := A (occRowRel d g+occOffset F c.val+i) hidx
  rw [advice_occRow d g F c i hi,List.getElem?_eq_getElem hi] at ha
  simpa [Nat.add_assoc] using ha

theorem occ_bit_read {d g} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64          ≤          g) (s:Data g)
    (F : LCRAdvice.Family (D d g) g) (A : AdviceRep d g F s) (c : Fin (D d g))
    (i : Nat) (hi : i < (occList F c).length) :
    mv s (adviceBase g+occBitRel d g+occOffset F c.val+i)=
      (bit ((occList F c)[i])).val := by
  have hh := occIndex_lt F c i hi
  have hidx : occBitRel d g+occOffset F c.val+i < adviceSize d g := by
    calc
      _ < freeRel d g := by unfold freeRel; omega
      _          ≤          adviceSize d g := Nat.le_add_right _ _
  have ha := A (occBitRel d g+occOffset F c.val+i) hidx
  rw [advice_occBit d g F c i hi,List.getElem?_eq_getElem hi] at ha
  simpa [Nat.add_assoc] using ha

def occToGreedy {D g} (F : LCRAdvice.Family D g) (k : Code D g) :
    Occ (fun u => List.ofFn (F u)) :=
  ⟨row k,⟨(bit k).val,by simpa using (bit k).isLt⟩⟩

theorem occToGreedy_color {D g} (F : LCRAdvice.Family D g) (k : Code D g) :
    occColor (fun u => List.ofFn (F u)) (occToGreedy F k)=F (row k) (bit k) := by
  simp [occColor,occToGreedy]

theorem occToGreedy_inj {D g} (F : LCRAdvice.Family D g) :
    Function.Injective (occToGreedy F) := by
  intro a b h
  have hr : row a=row b := congrArg Sigma.fst h
  have hb : (bit a).val=(bit b).val := congrArg (fun x : Occ (fun u => List.ofFn (F u)) => x.2.val) h
  calc
    a = encode (row a) (bit a) := (encode_decode a).symm
    _ = encode (row b) (bit b) := by rw [hr,Fin.ext hb]
    _ = b := encode_decode b

def occGreedyList {D g} (F : LCRAdvice.Family D g) (c : Fin D) :
    List (Occ (fun u => List.ofFn (F u))) := (occList F c).map (occToGreedy F)
theorem occGreedyList_mem {D g} (F : LCRAdvice.Family D g) (c : Fin D)
    (o : Occ (fun u => List.ofFn (F u))) :
    o ∈ occGreedyList F c ↔ occColor (fun u => List.ofFn (F u)) o=c := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    rw [occToGreedy_color]
    simpa [occList,occSet] using hk
  · intro h
    let i : Fin (Len g) := ⟨o.2.val,by simpa using o.2.isLt⟩
    let k := encode o.1 i
    have he : occToGreedy F k=o := by
      apply Sigma.ext
      · exact row_encode o.1 i
      · apply (Fin.heq_ext_iff (by simp)).mpr
        exact congrArg Fin.val (bit_encode o.1 i)
    refine List.mem_map.mpr ⟨k,?_,he⟩
    have hc := congrArg (occColor (fun u => List.ofFn (F u))) he
    rw [occToGreedy_color,h] at hc
    simpa [occList,occSet] using hc

theorem occGreedyList_nodup {D g} (F : LCRAdvice.Family D g) (c : Fin D) :
    (occGreedyList F c).Nodup := by
  apply List.Nodup.map (occToGreedy_inj F)
  exact Finset.sort_nodup _ _

theorem occGreedyList_card {D g} (F : LCRAdvice.Family D g) (c : Fin D) :
    (occGreedyList F c).length=(occurrences (fun u => List.ofFn (F u)) c).card := by
  rw [← List.toFinset_card_of_nodup (occGreedyList_nodup F c)]
  congr 1
  ext o
  simp [occGreedyList_mem,occurrences]

end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine

theorem bank_count_key_addr {B D M} (base : Nat) (H : (2*B)*D         ≤         M)
    (side : Bool) (b : Fin B) (c : Fin D) :
    address base (countKey H side b c)=base+(side.toNat*B+b.val)*D+c.val := by
  simp [address,countKey,bankCounter,extend,triple,flat,sideFin,Nat.add_assoc]

theorem bank_mask_key_addr {B D M} (base : Nat) (HM : (2*B)*D^4         ≤         M)
    (side : Bool) (b : Fin B) (c : Fin (D^4)) :
    address base (maskKey HM side b c)=base+M+(side.toNat*B+b.val)*D^4+c.val := by
  simp [address,maskKey,bankMask,extend,triple,flat,sideFin,Nat.add_assoc]

theorem bank_count_adapter {d g j} (s : Data g) (pos : Ends (Fin (2^g))) (F : LCRAdvice.Family (D d g) g)
    (st : State (Fin (2^g)) (D d g)) (H : (2*totalBlocks d g j)*D d g         ≤         M d g)
    (B : BankRep d g j s pos F st) :
    Counter.CountRep (workspaceBase d g) H s.2 pos st := by
  intro side b c
  unfold LCRMachine.read wordAddr
  rw [bank_count_key_addr]
  exact B.1 side b c

theorem bank_mask_adapter {d g j} (s : Data g) (pos : Ends (Fin (2^g))) (F : LCRAdvice.Family (D d g) g)
    (st : State (Fin (2^g)) (D d g)) (HM : (2*totalBlocks d g j)*(D d g)^4         ≤         M d g)
    (B : BankRep d g j s pos F st) :
    LCRUpdate.MaskRep (workspaceBase d g) HM (fun u => List.ofFn (F u)) s.2 pos st := by
  intro side b u i
  unfold LCRMachine.read wordAddr
  rw [bank_mask_key_addr]
  let i' : Fin (Len g) := ⟨i.val,by simpa using i.isLt⟩
  have hh := B.2 side b u i'
  simpa [i',mask] using hh

theorem bank_reassemble {d g j} (s : Data g) (pos : Ends (Fin (2^g))) (F : LCRAdvice.Family (D d g) g)
    (st : State (Fin (2^g)) (D d g)) (H : (2*totalBlocks d g j)*D d g         ≤         M d g)
    (HM : (2*totalBlocks d g j)*(D d g)^4         ≤         M d g)
    (hc : Counter.CountRep (workspaceBase d g) H s.2 pos st)
    (hm : LCRUpdate.MaskRep (workspaceBase d g) HM (fun u => List.ofFn (F u)) s.2 pos st) :
    BankRep d g j s pos F st := by
  constructor
  · intro side b c
    have h := hc side b c
    unfold LCRMachine.read wordAddr at h
    rw [bank_count_key_addr] at h
    exact h
  · intro side b u i
    let i' : Fin (List.ofFn (F u)).length := ⟨i.val,by simpa using i.isLt⟩
    have h := hm side b u i'
    unfold LCRMachine.read wordAddr at h
    rw [bank_mask_key_addr] at h
    simpa [i',mask] using h

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (counterPrefix prefix_spec setup_spec countAddr blockWord oldCount newCount maskBlock dirStart dirEnd)

theorem advice_addr_lt_workspace {d g} {i : Nat} (hi : i < adviceSize d g) :
    adviceBase g+i < workspaceBase d g := by
  unfold workspaceBase outputBase
  omega

theorem wordAddr_nat {w M} (base : Nat) (k : Key M) (h : base+8*M        ≤        2^w) :
    (wordAddr (w:=w) base k).toNat=address base k :=
  LCRNative.ofNat_toNat_lt ((address_lt base k).trans_le h)

theorem memory_write_below {w M} (base : Nat) (k : Key M) (m : BitVec w→BitVec w) (v : BitVec w)
    (hcap : base+8*M        ≤        2^w) (p : Nat) (hp:p < base) :
    write base m k v (BitVec.ofNat w p)=m (BitVec.ofNat w p) := by
  unfold write
  apply Function.update_of_ne
  intro he
  have hh := congrArg BitVec.toNat he
  rw [LCRNative.ofNat_toNat_lt (by omega),wordAddr_nat base k hcap] at hh
  unfold address at hh; omega

theorem setBits_below {w M} (base : Nat) (m : BitVec w→BitVec w) (os : List (Key M × Fin w))
    (hcap : base+8*M        ≤        2^w) (p : Nat) (hp : p < base) :
    setBits base m os (BitVec.ofNat w p)=m (BitVec.ofNat w p) := by
  apply LCRUpdate.setBits_frame
  intro o ho he
  have hh := congrArg BitVec.toNat he
  rw [LCRNative.ofNat_toNat_lt (by omega),wordAddr_nat base o.1 hcap] at hh
  unfold address at hh; omega

theorem countAddr_key {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64        ≤        g)
    (hj : j        ≤        rounds d) (s : Data g) (H : HeaderRep d g s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (LCRUpdate.blockReg side)=b.val) (hc : rv s 19=c.val) :
    countAddr side s=wordAddr (workspaceBase d g)
      (countKey (bank_counter_bound (g:=g) hd hj) side b c) := by
  have hf := capacity_bound hd hg
  have cap := (counter_mask_capacity hd hg hj b).1
  have h2 : (s.1 2).toNat=h d g := headerReg H 2 0 (by decide)
  have h6 : (s.1 6).toNat=workspaceBase d g := headerReg H 6 13 (by decide)
  have h5 : (s.1 5).toNat=totalBlocks d g j := Q.1
  have h19 : (s.1 19).toNat=c.val := hc
  have hblock : (blockWord side s).toNat=side.toNat*totalBlocks d g j+b.val := by
    unfold blockWord
    cases side
    · change (s.1 16+s.1 0).toNat=_
      have hb' : (s.1 16).toNat=b.val := hb
      rw [word_of_rv s 0 H.1]
      simp [hb']
    · change (s.1 17+s.1 5).toNat=_
      have hb' : (s.1 17).toNat=b.val := hb
      rw [LCRChoose.toNat_add_noWrap,hb',h5]
      · simp [Nat.add_comm]
      · rw [hb',h5]
        have hD : 0 < D d g := by unfold D;positivity
        have hh := Nat.mul_le_mul_left (totalBlocks d g j+b.val) (show 1        ≤        D d g by omega)
        omega
  have hblockle : side.toNat*totalBlocks d g j+b.val        ≤        totalBlocks d g j+b.val := by cases side <;> simp
  have hmul := Nat.mul_le_mul_right (D d g) hblockle
  have hs : (BitVec.shiftLeft (blockWord side s) (s.1 2).toNat).toNat=(side.toNat*totalBlocks d g j+b.val)*D d g := by
    rw [LCRChoose.shiftLeft_nat,hblock,h2,← show D d g=2^h d g from rfl]
    rw [hblock,h2,←show D d g=2^h d g from rfl];omega
  apply BitVec.eq_of_toNat_eq
  unfold countAddr
  rw [LCRChoose.toNat_add_noWrap,LCRChoose.toNat_add_noWrap,hs,h19,h6,wordAddr_nat _ _ hf,bank_count_key_addr]
  · omega
  · rw [hs,h19]; have hh:=c.isLt; omega
  · rw [LCRChoose.toNat_add_noWrap,hs,h19,h6]; have hh:=c.isLt; omega
    rw [hs,h19]; have hh:=c.isLt; omega

end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec countAddr blockWord oldCount newCount maskBlock dirStart dirEnd setup rankReg blockReg offsetReg)

theorem side_prefix_frame {w} (side : Bool) (s : LCRCode.Data 128 w)
    (i : Fin 128) (hi : i.val < 20 ∨ 21 < i.val) (h64 : i≠64) (h65 : i≠65) (h66 : i≠66) :
    (execute (counterPrefix side) s).1 i=s.1 i := by
  apply (prefix_spec side s).2.2.2.2.2 i h64 h65 h66
  intro he
  cases side <;> simp [rankReg] at he <;> subst i <;> simp at hi

theorem side_dir_exact {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64       ≤       g)
    (hj : j        ≤        rounds d) (s : Data g) (F : LCRAdvice.Family (D d g) g) (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    let p := execute (counterPrefix side) s
    (dirStart p).toNat=occOffset F c.val ∧ (dirEnd p).toNat=occOffset F (c.val+1) := by
  let p := execute (counterPrefix side) s
  have hf := capacity_bound hd hg
  have hbase := base_fits hd hg
  have haddr := countAddr_key hd hg hj s H Q side b c hb hc
  have hp := prefix_spec side s
  have hmem : p.2=Function.update s.2 (countAddr side s) (newCount side s) := hp.2.2.2.2.1
  have h9 : p.1 9=s.1 9 := side_prefix_frame side s 9 (by decide) (by decide) (by decide) (by decide)
  have h19 : p.1 19=s.1 19 := side_prefix_frame side s 19 (by decide) (by decide) (by decide) (by decide)
  have h1 : p.1 1=s.1 1 := side_prefix_frame side s 1 (by decide) (by decide) (by decide) (by decide)
  have h9n : (s.1 9).toNat=adviceBase g+directoryRel d g := headerReg H 9 7 (by decide)
  have hone : s.1 1=BitVec.ofNat (32*g) 1 := word_of_rv s 1 H.2.1
  have hcn : (s.1 19).toNat=c.val := hc
  have hi : c.val+1 < D d g+1 := by have := c.isLt; omega
  have hdirfit : adviceBase g+directoryRel d g+c.val+1 < 2^(32*g) := by
    have hh : directoryRel d g+c.val+1 < occRowRel d g := by unfold occRowRel; omega
    have hr : occRowRel d g       ≤       adviceSize d g :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right (freeRel d g) _))
    omega
  have hdirbelow : adviceBase g+directoryRel d g+c.val+1 < workspaceBase d g := by
    have hh : directoryRel d g+c.val+1 < occRowRel d g := by unfold occRowRel; omega
    have hr : occRowRel d g       ≤       adviceSize d g :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right (freeRel d g) _))
    simpa [Nat.add_assoc] using (advice_addr_lt_workspace (d:=d) (g:=g) (hh.trans_le hr))
  have hx : s.1 9+s.1 19=BitVec.ofNat (32*g) (adviceBase g+directoryRel d g+c.val) := by
    rw [word_of_rv s 19 hc,wordAddNat _ _ _ h9n (by omega)]
  have hy : (s.1 9+s.1 19)+s.1 1=BitVec.ofNat (32*g) (adviceBase g+directoryRel d g+c.val+1) := by
    rw [hx,hone,wordAddNat]
    · exact LCRNative.ofNat_toNat_lt (by omega)
    · exact hdirfit
  change (dirStart p).toNat=occOffset F c.val ∧ (dirEnd p).toNat=occOffset F (c.val+1)
  unfold dirStart dirEnd
  rw [h9,h19,h1,hy,hx,hmem,haddr]
  change (write (workspaceBase d g) s.2 _ (newCount side s) (BitVec.ofNat (32*g) (adviceBase g+directoryRel d g+c.val))).toNat=_ ∧ (write (workspaceBase d g) s.2 _ (newCount side s) (BitVec.ofNat (32*g) (adviceBase g+directoryRel d g+c.val+1))).toNat=_
  rw [memory_write_below _ _ _ _ hf _ (by omega),memory_write_below _ _ _ _ hf _ hdirbelow]
  exact ⟨directory_read hd hg s F A ⟨c.val,by omega⟩,directory_read hd hg s F A ⟨c.val+1,hi⟩⟩

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec countAddr blockWord oldCount newCount maskBlock dirStart dirEnd setup rankReg blockReg offsetReg)

theorem side_maskBlock_exact {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64      ≤      g)
    (hj : j      ≤      rounds d) (s : Data g) (H : HeaderRep d g s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (hb : rv s (blockReg side)=b.val) :
    let p := execute (counterPrefix side) s
    (maskBlock p).toNat=workspaceBase d g+M d g+(side.toNat*totalBlocks d g j+b.val)*(D d g)^4 := by
  let p := execute (counterPrefix side) s
  have cap := (counter_mask_capacity hd hg hj b).2
  have hf := capacity_bound hd hg
  have h2 : (s.1 2).toNat=h d g := headerReg H 2 0 (by decide)
  have h7 : (s.1 7).toNat=workspaceBase d g+M d g := headerReg H 7 14 (by decide)
  have h5 : (s.1 5).toNat=totalBlocks d g j := Q.1
  have hblock : (blockWord side s).toNat=side.toNat*totalBlocks d g j+b.val := by
    unfold blockWord
    cases side
    · change (s.1 16+s.1 0).toNat=_
      have hb' : (s.1 16).toNat=b.val := hb
      rw [word_of_rv s 0 H.1]; simp [hb']
    · change (s.1 17+s.1 5).toNat=_
      have hb' : (s.1 17).toNat=b.val := hb
      rw [LCRChoose.toNat_add_noWrap,hb',h5]
      · simp [Nat.add_comm]
      · rw [hb',h5]
        have hD : 0 < D d g := by unfold D;positivity
        have hh := Nat.mul_le_mul_left (totalBlocks d g j+b.val) (show 1     ≤     (D d g)^4 by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
        omega
  have hblockle : side.toNat*totalBlocks d g j+b.val      ≤      totalBlocks d g j+b.val := by cases side <;> simp
  have hmul := Nat.mul_le_mul_right ((D d g)^4) hblockle
  have h64 : p.1 64=blockWord side s := (prefix_spec side s).1
  have hp2 : p.1 2=s.1 2 := side_prefix_frame side s 2 (by decide) (by decide) (by decide) (by decide)
  have hp7 : p.1 7=s.1 7 := side_prefix_frame side s 7 (by decide) (by decide) (by decide) (by decide)
  have hg64 := (max_le_iff.mp hg).2
  have hh := Nat.div_le_self g (6*d)
  have hpow := LCRAdvice.succ_le_two_pow (32*g)
  have hshift : ((s.1 2+s.1 2)+(s.1 2+s.1 2)).toNat=4*h d g := by
    have hh' : 4*h d g < 2^(32*g) := by unfold h; omega
    have hpair : (s.1 2+s.1 2).toNat=2*h d g := by
      rw [LCRChoose.toNat_add_noWrap,h2]; omega
      rw [h2];omega
    rw [LCRChoose.toNat_add_noWrap,hpair]; omega
    rw [hpair]; omega
  have hp4 : (D d g)^4=2^(4*h d g) := by unfold D; rw [←pow_mul,Nat.mul_comm]
  have hmask : (BitVec.shiftLeft (blockWord side s) (4*h d g)).toNat=
    (side.toNat*totalBlocks d g j+b.val)*(D d g)^4 := by
    rw [LCRChoose.shiftLeft_nat,hblock,←hp4]
    rw [hblock,←hp4];omega
  change (maskBlock p).toNat=_
  unfold maskBlock
  rw [h64,hp2,hp7,hshift,LCRChoose.toNat_add_noWrap,hmask,h7]
  · omega
  · rw [hmask,h7];omega

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec countAddr blockWord oldCount newCount maskBlock dirStart dirEnd setup rankReg blockReg offsetReg tableAddress maskAt)

theorem occRow_below {d g} (F : LCRAdvice.Family (D d g) g) (c : Fin (D d g))
    (i:Nat) (hi:i < (occList F c).length) :
    adviceBase g+occRowRel d g+occOffset F c.val+i < workspaceBase d g := by
  have h := occIndex_lt F c i hi
  have h1 : occRowRel d g+occOffset F c.val+i<occBitRel d g := by unfold occBitRel;omega
  have h2 : occBitRel d g     ≤     adviceSize d g :=
    (Nat.le_add_right (occBitRel d g) _).trans (Nat.le_add_right (freeRel d g) _)
  simpa [Nat.add_assoc] using (advice_addr_lt_workspace (d:=d) (g:=g) (h1.trans_le h2))

theorem occBit_below {d g} (F : LCRAdvice.Family (D d g) g) (c : Fin (D d g))
    (i:Nat) (hi:i < (occList F c).length) :
    adviceBase g+occBitRel d g+occOffset F c.val+i < workspaceBase d g := by
  have h := occIndex_lt F c i hi
  have h1 : occBitRel d g+occOffset F c.val+i<freeRel d g := by unfold freeRel;omega
  have h2 : freeRel d g     ≤     adviceSize d g := Nat.le_add_right _ _
  simpa [Nat.add_assoc] using (advice_addr_lt_workspace (d:=d) (g:=g) (h1.trans_le h2))

theorem side_mem_exact {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64     ≤     g)
    (hj : j     ≤     rounds d) (s : Data g) (F : LCRAdvice.Family (D d g) g)
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    let Hc := bank_counter_bound (g:=g) hd hj
    let Hm := bank_count_bound (g:=g) hd hj
    let strings := fun u => List.ofFn (F u)
    let hw : ∀ u, (strings u).length     ≤     32*g := by intro u; simp [strings]; omega
    let os := if newCount side s=s.1 4 then occWrites Hm strings hw side b (occGreedyList F c) else []
    (LCRUpdate.sideResult side s).2=setBits (workspaceBase d g)
      (write (workspaceBase d g) s.2 (countKey Hc side b c)
        (LCRMachine.read (workspaceBase d g) s.2 (countKey Hc side b c)+1)) os := by
  let Hc := bank_counter_bound (g:=g) hd hj
  let Hm := bank_count_bound (g:=g) hd hj
  let strings := fun u => List.ofFn (F u)
  let hw : ∀ u, (strings u).length     ≤     32*g := by intro u; simp [strings]; omega
  let os := occWrites Hm strings hw side b (occGreedyList F c)
  have hlen : os.length=(occList F c).length := by simp [os,occWrites,occGreedyList]
  have haddr := countAddr_key hd hg hj s H Q side b c hb hc
  have hf := capacity_bound hd hg
  have hone : s.1 1=1 := by rw [word_of_rv s 1 H.2.1]; rfl
  have hwhole := side_dir_exact hd hg hj s F H A Q side b c hb hc
  have hmask := side_maskBlock_exact hd hg hj s H Q side b hb
  by_cases hsat : newCount side s=s.1 4
  · change (LCRUpdate.sideResult side s).2= setBits _ _ (if newCount side s=s.1 4 then os else [])
    rw [if_pos hsat]
    let p := execute (counterPrefix side) s
    let q := execute setup p
    let rowVal (i:Nat) := (((occList F c)[i]?).map (fun k => (row k).val)).getD 0
    let bitVal (i:Nat) := (((occList F c)[i]?).map (fun k => (bit k).val)).getD 0
    let rowW (i:Nat) := BitVec.ofNat (32*g) (rowVal i)
    let bitW (i:Nat) := BitVec.ofNat (32*g) (bitVal i)
    have hq71 : (q.1 71).toNat=occOffset F c.val := by rw [(setup_spec p).2.1]; exact hwhole.1
    have hq72 : (q.1 72).toNat=occOffset F (c.val+1) := by rw [(setup_spec p).2.2.1]; exact hwhole.2
    have hq69 : (q.1 69).toNat=workspaceBase d g+M d g+(side.toNat*totalBlocks d g j+b.val)*(D d g)^4 := by
      rw [(setup_spec p).1]; exact hmask
    have hqmem : q.2=Function.update s.2 (countAddr side s) (newCount side s) := by
      rw [(setup_spec p).2.2.2.1]; exact (prefix_spec side s).2.2.2.2.1
    have hq10 : (q.1 10).toNat=adviceBase g+occRowRel d g := by
      rw [(setup_spec p).2.2.2.2 10 (by decide),side_prefix_frame side s 10 (by decide) (by decide) (by decide) (by decide)]
      exact headerReg H 10 8 (by decide)
    have hq11 : (q.1 11).toNat=adviceBase g+occBitRel d g := by
      rw [(setup_spec p).2.2.2.2 11 (by decide),side_prefix_frame side s 11 (by decide) (by decide) (by decide) (by decide)]
      exact headerReg H 11 9 (by decide)
    have hT : (q.1 72).toNat=(q.1 71).toNat+os.length := by
      rw [hq72,hq71,hlen,occOffset_succ]
    have htableR (i:Nat) (hi:i < os.length) :
        tableAddress q 10 i=BitVec.ofNat (32*g) (adviceBase g+occRowRel d g+occOffset F c.val+i) := by
      have hbelow := occRow_below F c i (by rwa [hlen] at hi)
      have hfit : adviceBase g+occRowRel d g+occOffset F c.val+i < 2^(32*g) := by omega
      unfold tableAddress
      rw [wordAddNat _ _ _ hq71 (by omega)]
      rw [wordAddNat _ _ _ hq10 (by omega)]
      congr 1; omega
    have htableB (i:Nat) (hi:i < os.length) :
        tableAddress q 11 i=BitVec.ofNat (32*g) (adviceBase g+occBitRel d g+occOffset F c.val+i) := by
      have hbelow := occBit_below F c i (by rwa [hlen] at hi)
      have hfit : adviceBase g+occBitRel d g+occOffset F c.val+i < 2^(32*g) := by omega
      unfold tableAddress
      rw [wordAddNat _ _ _ hq71 (by omega)]
      rw [wordAddNat _ _ _ hq11 (by omega)]
      congr 1; omega
    have hr (i:Nat) (hi:i < os.length) : q.2 (tableAddress q 10 i)=rowW i := by
      have hi' : i < (occList F c).length := by rwa [←hlen]
      have hh := occRow_below F c i hi'
      rw [htableR i hi,hqmem,haddr]
      change write (workspaceBase d g) s.2 _ _ _=_
      rw [memory_write_below _ _ _ _ hf _ hh]
      apply word_of_mv
      simp [rowW,rowVal,List.getElem?_eq_getElem hi',occ_row_read hd hg s F A c i hi']
    have hb' (i:Nat) (hi:i < os.length) : q.2 (tableAddress q 11 i)=bitW i := by
      have hi' : i < (occList F c).length := by rwa [←hlen]
      have hh := occBit_below F c i hi'
      rw [htableB i hi,hqmem,haddr]
      change write (workspaceBase d g) s.2 _ _ _=_
      rw [memory_write_below _ _ _ _ hf _ hh]
      apply word_of_mv
      simp [bitW,bitVal,List.getElem?_eq_getElem hi',occ_bit_read hd hg s F A c i hi']
    have hrow (i:Nat) (hi:i < os.length) : rowVal i=(row ((occList F c)[i]'(by rwa [←hlen]))).val := by
      simp [rowVal,List.getElem?_eq_getElem (show i < (occList F c).length by rwa [←hlen])]
    have hbit (i:Nat) (hi:i < os.length) : bitVal i=(bit ((occList F c)[i]'(by rwa [←hlen]))).val := by
      simp [bitVal,List.getElem?_eq_getElem (show i < (occList F c).length by rwa [←hlen])]
    have hkey (i:Nat) (hi:i < os.length) :
      os[i].1=maskKey Hm side b (row ((occList F c)[i]'(by rwa [←hlen]))) := by
      simp [os,occWrites,occGreedyList,occToGreedy]
    have hbits (i:Nat) (hi:i < os.length) : (bitW i).toNat=os[i].2.val := by
      have h := (bit ((occList F c)[i]'(by rwa [←hlen]))).isLt
      unfold bitW
      rw [LCRNative.ofNat_toNat_lt,hbit i hi]
      · simp [os,occWrites,occGreedyList,occToGreedy,extend]
      · rw [hbit i hi]
        have hh := LCRAdvice.succ_le_two_pow (32*g)
        have hg64 := (max_le_iff.mp hg).2
        unfold Len at h; omega
    have hkeys (i:Nat) (hi:i < os.length) : maskAt q rowW i=wordAddr (workspaceBase d g) os[i].1 := by
      rw [hkey i hi]
      have hh := (row ((occList F c)[i]'(by rwa [←hlen]))).isLt
      have hcap := (counter_mask_capacity hd hg hj b).2
      have hblockle : side.toNat*totalBlocks d g j+b.val     ≤     totalBlocks d g j+b.val := by cases side <;> simp
      have hmul := Nat.mul_le_mul_right ((D d g)^4) hblockle
      unfold maskAt rowW
      rw [hrow i hi,wordAddNat _ _ _ hq69 (by omega)]
      unfold wordAddr
      rw [bank_mask_key_addr]
    have hsepR : ∀ i < os.length,∀ j < os.length,tableAddress q 10 j≠maskAt q rowW i := by
      intro i hi j hj he
      rw [htableR j hj,hkeys i hi] at he
      have hnat := congrArg BitVec.toNat he
      have hbelow := occRow_below F c j (by rwa [hlen] at hj)
      rw [LCRNative.ofNat_toNat_lt (by omega),wordAddr_nat _ _ hf] at hnat
      unfold address at hnat;omega
    have hsepB : ∀ i < os.length,∀ j < os.length,tableAddress q 11 j≠maskAt q rowW i := by
      intro i hi j hj he
      rw [htableB j hj,hkeys i hi] at he
      have hnat := congrArg BitVec.toNat he
      have hbelow := occBit_below F c j (by rwa [hlen] at hj)
      rw [LCRNative.ofNat_toNat_lt (by omega),wordAddr_nat _ _ hf] at hnat
      unfold address at hnat;omega
    exact LCRUpdate.side_memory_sat (by have := (max_le_iff.mp hg).2; omega) (workspaceBase d g) side s _ hone haddr hsat os rowW bitW
      hT hr hb' hsepR hsepB hkeys hbits
  · change (LCRUpdate.sideResult side s).2= setBits _ _ (if newCount side s=s.1 4 then os else [])
    rw [if_neg hsat]
    exact LCRUpdate.side_memory_nosat _ side s _ hone haddr hsat
end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec setup rankReg sideResult)

theorem side_regs_wide {w} (side : Bool) (s : LCRCode.Data 128 w) (i : Fin 128)
    (hi : i.val < 64 ∨ 95 < i.val) (hne : i≠rankReg side) :
    (sideResult side s).1 i=s.1 i := by
  rcases hi with hl|hh
  · exact LCRUpdate.side_regs side s i hl hne
  · have hp := (prefix_spec side s).2.2.2.2.2 i
      (by intro he; subst i; simp at hh) (by intro he; subst i; simp at hh)
      (by intro he; subst i; simp at hh) hne
    dsimp only [sideResult]
    split
    · rw [LCRUpdate.trace_regs _ _ i (by omega) (by intro he;subst i;simp at hh)]
      exact ((setup_spec _).2.2.2.2 i (by omega)).trans hp
    · exact hp

theorem side_header {d g} (s : Data g) (side : Bool) (H : HeaderRep d g s) :
    HeaderRep d g (sideResult side s) := by
  have hk (i : Fin 128) (hi : i.val < 20∨i.val=22∨i.val=23∨i.val=24∨i.val=25∨i.val=26∨i.val=27∨i.val=28∨i.val=29∨i.val=30∨i.val > 95) :
    (sideResult side s).1 i=s.1 i := by
    apply side_regs_wide side s i (by omega)
    intro he
    cases side <;> simp [rankReg] at he <;> subst i <;> simp at hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold rv; rw [hk 0 (by decide)]; exact H.1
  · unfold rv; rw [hk 1 (by decide)]; exact H.2.1
  · unfold rv; rw [hk 30 (by decide)]; exact H.2.2.1
  · intro p hp
    unfold rv
    rw [hk p.1]
    · exact H.2.2.2.1 p hp
    · have hi : ∀ p ∈ LCRDriver.headerMap, p.1.val < 20∨p.1.val=22∨p.1.val=23∨p.1.val=24∨p.1.val=25∨p.1.val=26∨p.1.val=27∨p.1.val=28∨p.1.val=29∨p.1.val=30∨p.1.val > 95 := by decide
      exact hi p hp
  · unfold rv; rw [hk 119 (by decide)]; exact H.2.2.2.2.1
  · unfold rv; rw [hk 120 (by decide)]; exact H.2.2.2.2.2.1
  · unfold rv; rw [hk 121 (by decide)]; exact H.2.2.2.2.2.2

theorem side_round {d g j} (s : Data g) (side : Bool) (Q : RoundRep d g j s) :
    RoundRep d g j (sideResult side s) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold rv; rw [side_regs_wide side s 5 (by decide) (by cases side <;> decide)]; exact Q.1
  · unfold rv; rw [side_regs_wide side s 99 (by decide) (by cases side <;> decide)]; exact Q.2.1
  · unfold rv; rw [side_regs_wide side s 100 (by decide) (by cases side <;> decide)]; exact Q.2.2.1
  · unfold rv; rw [side_regs_wide side s 110 (by decide) (by cases side <;> decide)]; exact Q.2.2.2
end LCRFinalTick
namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec setup rankReg sideResult newCount oldCount countAddr blockReg sideCost dirStart dirEnd)

theorem side_advice {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64    ≤    g) (hj : j    ≤    rounds d)
    (s : Data g) (F : LCRAdvice.Family (D d g) g)
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    AdviceRep d g F (sideResult side s) := by
  intro i hi
  unfold mv
  have h := side_mem_exact hd hg hj s F H A Q side b c hb hc
  dsimp only at h
  rw [h,setBits_below _ _ _ (capacity_bound hd hg) _ (advice_addr_lt_workspace hi),
      memory_write_below _ _ _ _ (capacity_bound hd hg) _ (advice_addr_lt_workspace hi)]
  exact A i hi

theorem side_dir_order {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64    ≤    g) (hj : j    ≤    rounds d)
    (s : Data g) (F : LCRAdvice.Family (D d g) g)
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    let p := execute (counterPrefix side) s
    p.1 66=p.1 4 → (dirStart p).toNat     ≤     (dirEnd p).toNat := by
  have h := side_dir_exact hd hg hj s F H A Q side b c hb hc
  dsimp only at h ⊢
  intro _
  rw [h.1,h.2,occOffset_succ]
  omega

theorem side_cost_bound {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64    ≤    g) (hj : j    ≤    rounds d)
    (s : Data g) (F : LCRAdvice.Family (D d g) g)
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    sideCost side s     ≤     18+12*(if newCount side s=s.1 4 then (occList F c).length else 0) := by
  let p := execute (counterPrefix side) s
  let q := execute setup p
  have hd' := side_dir_exact hd hg hj s F H A Q side b c hb hc
  have hq71 : (q.1 71).toNat=occOffset F c.val := by rw [(setup_spec p).2.1]; exact hd'.1
  have hq72 : (q.1 72).toNat=occOffset F (c.val+1) := by rw [(setup_spec p).2.2.1]; exact hd'.2
  have hsat : p.1 66=p.1 4 ↔ newCount side s=s.1 4 := by
    rw [(prefix_spec side s).2.2.2.1,(prefix_spec side s).2.2.2.2.2 4 (by decide) (by decide) (by decide) (by cases side <;> decide)]
  change (if p.1 66=p.1 4 then 18+12*((q.1 72).toNat-(q.1 71).toNat) else 9)     ≤     _
  rw [hq71,hq72,occOffset_succ]
  by_cases hs : newCount side s=s.1 4
  · rw [if_pos (hsat.mpr hs),if_pos hs]; omega
  · rw [if_neg (mt hsat.mp hs),if_neg hs]; omega

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec setup rankReg sideResult newCount oldCount countAddr blockReg sideCost dirStart dirEnd)

def FrameOutsideBanksBounded (d g : Nat) (a b : Data g) :=
  ∀ p : Nat, p < 2^(32*g) → p < workspaceBase d g ∨ workspaceBase d g+2*M d g   ≤   p → mv b p=mv a p

theorem countKey_lt_twoBanks {B D M} (base:Nat) (H : (2*B)*D   ≤   M) (s:Bool) (b:Fin B) (c:Fin D) :
    base   ≤   address base (countKey H s b c) ∧ address base (countKey H s b c) < base+2*M := by
  have hh : (triple s b c).val < M := (triple s b c).isLt.trans_le H
  change base   ≤   base+0*M+(triple s b c).val ∧ _ 
  change base   ≤   base+0*M+(triple s b c).val ∧ base+0*M+(triple s b c).val<base+2*M
  omega

theorem maskKey_lt_twoBanks {B D M} (base:Nat) (HM : (2*B)*D^4   ≤   M) (s:Bool) (b:Fin B) (c:Fin (D^4)) :
    base   ≤   address base (maskKey HM s b c) ∧ address base (maskKey HM s b c) < base+2*M := by
  have hh : (triple s b c).val < M := (triple s b c).isLt.trans_le HM
  change base   ≤   base+1*M+(triple s b c).val ∧ base+1*M+(triple s b c).val<base+2*M
  omega

theorem side_frame {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64   ≤   g) (hj : j   ≤   rounds d)
    (s : Data g) (F : LCRAdvice.Family (D d g) g)
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    FrameOutsideBanksBounded d g s (sideResult side s) := by
  intro p hp houtside
  unfold mv
  have hm := side_mem_exact hd hg hj s F H A Q side b c hb hc
  dsimp only at hm
  rw [hm]
  rw [LCRUpdate.setBits_frame]
  · unfold write
    rw [Function.update_of_ne]
    intro he
    have hh := congrArg BitVec.toNat he
    rw [LCRNative.ofNat_toNat_lt hp,wordAddr_nat _ _ (capacity_bound hd hg)] at hh
    have hrange := countKey_lt_twoBanks (workspaceBase d g) (bank_counter_bound (g:=g) hd hj) side b c
    omega
  · intro o ho he
    have hh := congrArg BitVec.toNat he
    rw [LCRNative.ofNat_toNat_lt hp,wordAddr_nat _ _ (capacity_bound hd hg)] at hh
    split at ho
    · unfold occWrites at ho
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho
      have hr := maskKey_lt_twoBanks (workspaceBase d g) (bank_count_bound (g:=g) hd hj) side b x.1
      change p=address (workspaceBase d g) (maskKey (bank_count_bound (g:=g) hd hj) side b x.1) at hh
      omega
    · simp at ho

theorem side_oldCount {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64   ≤   g) (hj : j   ≤   rounds d)
    (s : Data g) (pos : Ends (Fin (2^g))) (st : State (Fin (2^g)) (D d g))
    (H : HeaderRep d g s) (Q : RoundRep d g j s)
    (C : Counter.CountRep (workspaceBase d g) (bank_counter_bound (g:=g) hd hj) s.2 pos st)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) :
    (oldCount side s).toNat=count pos st side b.val c := by
  unfold oldCount
  rw [countAddr_key hd hg hj s H Q side b c hb hc]
  exact C side b c

theorem side_saturation {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64   ≤   g)
    (hj : j   ≤   rounds d) (s : Data g) (pos : Ends (Fin (2^g))) (st : State (Fin (2^g)) (D d g))
    (H : HeaderRep d g s) (Q : RoundRep d g j s)
    (C : Counter.CountRep (workspaceBase d g) (bank_counter_bound (g:=g) hd hj) s.2 pos st)
    (side : Bool) (b : Fin (totalBlocks d g j)) (c : Fin (D d g))
    (hb : rv s (blockReg side)=b.val) (hc : rv s 19=c.val) (hsmall : count pos st side b.val c < cap (D d g)) :
    newCount side s=s.1 4 ↔ count pos st side b.val c+1=cap (D d g) := by
  have hold := side_oldCount hd hg hj s pos st H Q C side b c hb hc
  have hcap : (s.1 4).toNat=cap (D d g) := headerReg H 4 2 (by decide)
  have hfit : cap (D d g) < 2^(32*g) := header_fits hd hg 2
  change (oldCount side s+s.1 1 = s.1 4) ↔ _
  have h1 : (s.1 1).toNat=1 := H.2.1
  rw [←BitVec.toNat_inj,LCRChoose.toNat_add_noWrap,hold,h1,hcap]
  rw [hold,h1];omega

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy LCRMachine
open LCRUpdate (execute counterPrefix prefix_spec setup_spec setup rankReg sideResult newCount oldCount countAddr blockReg sideCost dirStart dirEnd)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2000 in
theorem update_supply {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64  ≤  g) (hj : j  ≤  rounds d)
    (s : Data g) (F : LCRAdvice.Family (D d g) g) (pos : Ends (Fin (2^g)))
    (st : State (Fin (2^g)) (D d g)) (e : Fin (2^g)) (c : Fin (D d g))
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s) (B : BankRep d g j s pos F st)
    (bl br : Fin (totalBlocks d g j))
    (hbl : bl.val=block (D d g) pos false e) (hbr : br.val=block (D d g) pos true e)
    (h16 : rv s 16=bl.val) (h17 : rv s 17=br.val) (h19 : rv s 19=c.val)
    (hv : Valid pos st) (he : e ∉ st.done) (hav : available pos st e c=true) :
    ∃ (k : Nat) (t : Data g), LCRCode.Eval LCRUpdate.updateCode s k t ∧
      k  ≤  36+12*((if count pos st false bl.val c+1=cap (D d g) then (occList F c).length else 0)+
        (if count pos st true br.val c+1=cap (D d g) then (occList F c).length else 0)) ∧
      rv t 20=count pos st false bl.val c ∧ rv t 21=count pos st true br.val c ∧
      BankRep d g j t pos F (advance pos st e c) ∧ HeaderRep d g t ∧ AdviceRep d g F t ∧
      RoundRep d g j t ∧ FrameOutsideBanksBounded d g s t ∧
      (∀ i : Fin 128, i.val < 20∨(21 < i.val∧i.val < 64)∨95 < i.val → t.1 i=s.1 i) := by
  let D' := D d g
  let Hc := bank_counter_bound (g:=g) hd hj
  let Hm := bank_count_bound (g:=g) hd hj
  let base := workspaceBase d g
  let strings := fun u => List.ofFn (F u)
  let hw : ∀ u,(strings u).length  ≤  32*g := by intro u;simp [strings];omega
  let os := occGreedyList F c
  let os₀ := if count pos st false bl.val c+1=cap D' then occWrites Hm strings hw false bl os else []
  let os₁ := if count pos st true br.val c+1=cap D' then occWrites Hm strings hw true br os else []
  let s1 := sideResult false s
  let t := sideResult true s1
  have hcap := capacity_bound hd hg
  have hD : 0 < D' := by unfold D' D;positivity
  have hcapfit : cap D'<2^(32*g) := header_fits hd hg 2
  have hcount := bank_count_adapter s pos F st Hc B
  have hmask := bank_mask_adapter s pos F st Hm B
  have hav' : ∀ side,count pos st side (block D' pos side e) c < cap D' := by simpa [available] using hav
  have hsmall₀ : count pos st false bl.val c < cap D' := by rw [hbl]; exact hav' false
  have hsmall₁ : count pos st true br.val c < cap D' := by rw [hbr]; exact hav' true
  have hSat₀ := side_saturation hd hg hj s pos st H Q hcount false bl c h16 h19 hsmall₀
  have hL := side_mem_exact hd hg hj s F H A Q false bl c h16 h19
  have hL' : s1.2=setBits base (write base s.2 (countKey Hc false bl c)
      (LCRMachine.read base s.2 (countKey Hc false bl c)+1)) os₀ := by
    dsimp only at hL
    simpa only [s1,base,Hc,Hm,strings,hw,os₀,os,D',hSat₀] using hL
  have H1 := side_header s false H
  have A1 := side_advice hd hg hj s F H A Q false bl c h16 h19
  have Q1 := side_round s false Q
  have h17' : rv s1 17=br.val := by unfold rv; rw [LCRUpdate.side_regs false _ 17 (by decide) (by decide)]; exact h17
  have h19' : rv s1 19=c.val := by unfold rv; rw [LCRUpdate.side_regs false _ 19 (by decide) (by decide)]; exact h19
  have hR := side_mem_exact hd hg hj s1 F H1 A1 Q1 true br c h17' h19'
  have ho₀ : ∀ o ∈ os₀, ∃ u, o.1=maskKey Hm false bl u := by
    intro o ho
    dsimp only [os₀] at ho
    split at ho
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      exact ⟨a.1,rfl⟩
    · simp at ho
  have ho₁ : ∀ o ∈ os₁, ∃ u, o.1=maskKey Hm true br u := by
    intro o ho
    dsimp only [os₁] at ho
    split at ho
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      exact ⟨a.1,rfl⟩
    · simp at ho
  have hright : LCRMachine.read base s1.2 (countKey Hc true br c)=LCRMachine.read base s.2 (countKey Hc true br c) := by
    rw [hL']
    unfold LCRMachine.read
    rw [LCRUpdate.setBits_frame]
    · unfold write
      rw [Function.update_of_ne]
      intro hh
      have he := wordAddr_inj base hcap hh
      have h := (countKey_eq Hc true false br bl c c).mp he
      exact Bool.noConfusion h.1
    · intro o ho
      obtain ⟨u,hu⟩ := ho₀ o ho
      rw [hu]
      exact LCRUpdate.count_mask_distinct base hcap Hc Hm true false br bl c u
  have hold₁ : (oldCount true s1).toNat=count pos st true br.val c := by
    unfold oldCount
    rw [countAddr_key hd hg hj s1 H1 Q1 true br c h17' h19']
    change (LCRMachine.read base s1.2 (countKey Hc true br c)).toNat=_
    rw [hright]
    exact hcount true br c
  have hSat₁ : newCount true s1=s1.1 4 ↔ count pos st true br.val c+1=cap D' := by
    change (oldCount true s1+s1.1 1=s1.1 4) ↔ _
    have hcapn : (s1.1 4).toNat=cap D' := headerReg H1 4 2 (by decide)
    have h1n : (s1.1 1).toNat=1 := H1.2.1
    rw [←BitVec.toNat_inj,LCRChoose.toNat_add_noWrap,hold₁,h1n,hcapn]
    rw [hold₁,h1n];omega
  have hR' : t.2=setBits base (write base s1.2 (countKey Hc true br c)
      (LCRMachine.read base s1.2 (countKey Hc true br c)+1)) os₁ := by
    dsimp only at hR
    simpa only [t,base,Hc,Hm,strings,hw,os₁,os,D',hSat₁] using hR
  have hm := LCRUpdate.two_side_model base hcap Hc Hm s bl br c os₀ os₁ ho₀ ho₁ hL' hR'
  have hcnew := LCRUpdate.count_rep_update base hcap Hc Hm s pos st e bl br c hbl hbr
    hcapfit hD hv he hav hcount os₀ os₁ ho₀ ho₁ hm
  have hmnew := LCRUpdate.mask_rep_update base hcap Hc Hm strings hw s pos st e bl br c hbl hbr he hmask
    os (occGreedyList_mem F c) os₀ os₁ rfl rfl hm
  have hbank := bank_reassemble t pos F (advance pos st e c) Hc Hm hcnew hmnew
  have hEval := LCRUpdate.update_eval s (by rw [word_of_rv s 1 H.2.1];rfl)
    (side_dir_order hd hg hj s F H A Q false bl c h16 h19)
    (side_dir_order hd hg hj s1 F H1 A1 Q1 true br c h17' h19')
  have hcost0 := side_cost_bound hd hg hj s F H A Q false bl c h16 h19
  have hcost1 := side_cost_bound hd hg hj s1 F H1 A1 Q1 true br c h17' h19'
  simp only [hSat₀] at hcost0
  simp only [hSat₁] at hcost1
  have hframe0 := side_frame hd hg hj s F H A Q false bl c h16 h19
  have hframe1 := side_frame hd hg hj s1 F H1 A1 Q1 true br c h17' h19'
  refine ⟨_,t,hEval,?_,?_,?_,hbank,side_header s1 true H1,side_advice hd hg hj s1 F H1 A1 Q1 true br c h17' h19',side_round s1 true Q1,?_,?_⟩
  · dsimp only [D'] at hcost1
    change sideCost false s+sideCost true s1  ≤  _
    omega
  · unfold rv
    rw [LCRUpdate.update_rank_left]
    exact side_oldCount hd hg hj s pos st H Q hcount false bl c h16 h19
  · change ((sideResult true s1).1 (rankReg true)).toNat=_
    rw [LCRUpdate.side_rank true s1]
    exact hold₁
  · intro p hp ho
    exact (hframe1 p hp ho).trans (hframe0 p hp ho)
  · intro i hi
    exact (side_regs_wide true s1 i (by omega) (by intro he; subst i; simp [rankReg] at hi)).trans
       (side_regs_wide false s i (by omega) (by intro he; subst i; simp [rankReg] at hi))

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy

theorem delta_occurrence_cost {d g} (pos : Ends (Fin (2^g))) (st : State (Fin (2^g)) (D d g))
    (F : LCRAdvice.Family (D d g) g) (e : Fin (2^g)) (side : Bool) (c : Fin (D d g))
    (he : e ∉ st.done) (hav : available pos st e c=true) :
    occurrenceCost (fun u => List.ofFn (F u))
      (forbidden pos (advance pos st e c) side (block (D d g) pos side e) \
       forbidden pos st side (block (D d g) pos side e)) =
    if count pos st side (block (D d g) pos side e) c+1=cap (D d g)
      then (occList F c).length else 0 := by
  have hh : count pos st side (block (D d g) pos side e) c < cap (D d g) := by
    have hv : ∀ side, count pos st side (block (D d g) pos side e) c < cap (D d g) := by simpa [available] using hav
    exact hv side
  rw [forbidden_advance pos st e c he]
  simp only [true_and]
  split <;> rename_i h
  · have hnot : c ∉ forbidden pos st side (block (D d g) pos side e) := by simp [forbidden,not_le,hh]
    have heq : insert c (forbidden pos st side (block (D d g) pos side e)) \
        forbidden pos st side (block (D d g) pos side e) = {c} := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      by_cases hi : i=c <;> simp_all
    rw [heq,occurrenceCost,Finset.sum_singleton,←occGreedyList_card F c]
    simp [occGreedyList,h]
  · simp [occurrenceCost,h]

end LCRFinalTick

namespace LCRFinalTick
open LCRFinal LCRExecAdvice LCRLayout LCRBridge LCRGreedy

theorem choice_header {d g} (s t : Data g) (H : HeaderRep d g s)
    (hf : ∀ i, ¬LCRChoose.safeReg i → t.1 i=s.1 i) : HeaderRep d g t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold rv; rw [hf 0 (by decide)]; exact H.1
  · unfold rv; rw [hf 1 (by decide)]; exact H.2.1
  · unfold rv; rw [hf 30 (by decide)]; exact H.2.2.1
  · intro p hp
    unfold rv
    rw [hf p.1]
    · exact H.2.2.2.1 p hp
    · have h : ∀ p ∈ LCRDriver.headerMap, ¬LCRChoose.safeReg p.1 := by decide
      exact h p hp
  · unfold rv; rw [hf 119 (by decide)]; exact H.2.2.2.2.1
  · unfold rv; rw [hf 120 (by decide)]; exact H.2.2.2.2.2.1
  · unfold rv; rw [hf 121 (by decide)]; exact H.2.2.2.2.2.2

theorem choice_round {d g j} (s t : Data g) (Q : RoundRep d g j s)
    (hf : ∀ i, ¬LCRChoose.safeReg i → t.1 i=s.1 i) : RoundRep d g j t := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold rv; rw [hf 5 (by decide)]; exact Q.1
  · unfold rv; rw [hf 99 (by decide)]; exact Q.2.1
  · unfold rv; rw [hf 100 (by decide)]; exact Q.2.2.1
  · unfold rv; rw [hf 110 (by decide)]; exact Q.2.2.2

set_option maxHeartbeats 2000000 in
theorem tick_supply {d g j} (hd : 0 < d) (hg : max (LCRBridge.minG d) 64 ≤ g)
    (hj : j ≤ rounds d) (s : Data g) (pos : Ends (Fin (2^g)))
    (F : LCRAdvice.Family (D d g) g) (st : State (Fin (2^g)) (D d g)) (e : Fin (2^g))
    (H : HeaderRep d g s) (A : AdviceRep d g F s) (Q : RoundRep d g j s) (B : BankRep d g j s pos F st)
    (hinj : ∀ side, Function.Injective (pos side))
    (bl br : Fin (totalBlocks d g j)) (hbl : bl.val=block (D d g) pos false e) (hbr : br.val=block (D d g) pos true e)
    (h16 : rv s 16=bl.val) (h17 : rv s 17=br.val)
    (h18 : rv s 18=(residue (D d g) (by unfold D;positivity) pos e).val)
    (hv : Valid pos st) (he : e ∉ st.done) :
    let strings := fun u => List.ofFn (F u)
    let hd' : 0 < D d g := by unfold D;positivity
    let str := strings (residue (D d g) hd' pos e)
    ∃ (k : Nat) (t : Data g) (c : Fin (D d g)),
      LCRCode.Eval (.seq LCRChoose.chooseCode LCRUpdate.updateCode) s k t ∧
      k ≤ 2000*(1+
        (if str.find? (available pos st e)=none then D d g else 0)+
        occurrenceCost strings (forbidden pos (advance pos st e c) false bl.val \ forbidden pos st false bl.val)+
        occurrenceCost strings (forbidden pos (advance pos st e c) true br.val \ forbidden pos st true br.val)) ∧
      maskedChoice pos st e str=some c ∧ rv t 19=c.val ∧
      rv t 20=count pos st false bl.val c ∧ rv t 21=count pos st true br.val c ∧
      BankRep d g j t pos F (tick hd' pos strings st e) ∧ HeaderRep d g t ∧ AdviceRep d g F t ∧
      RoundRep d g j t ∧ FrameOutsideBanksBounded d g s t ∧
      (∀ i : Fin 128, i.val < 19∨(21 < i.val∧i.val < 32)∨95 < i.val → t.1 i=s.1 i) := by
  let hd' : 0 < D d g := by unfold D;positivity
  let strings := fun u => List.ofFn (F u)
  let str := strings (residue (D d g) hd' pos e)
  obtain ⟨k,a,c,hchoose,hcost,hchosen,h19,hm,hkeep⟩ := choice_supply hd hg hj s pos F st e H A Q B hinj bl br hbl hbr h16 h17 h18
  have hav : available pos st e c=true := by
    obtain ⟨c',hc',hav'⟩ := choice_exists hd' pos hinj st e str
    have hc : c'=c := Option.some.inj (hc'.symm.trans hchosen)
    simpa [hc] using hav'
  have HA := choice_header s a H hkeep
  have QA := choice_round s a Q hkeep
  have AA : AdviceRep d g F a := by intro i hi; unfold mv; rw [hm]; exact A i hi
  have BA : BankRep d g j a pos F st := by
    unfold BankRep
    constructor
    · intro side b c'
      unfold mv; rw [hm]; exact B.1 side b c'
    · intro side b u i
      rw [hm]; exact B.2 side b u i
  have h16' : rv a 16=bl.val := by unfold rv; rw [hkeep 16 (by decide)]; exact h16
  have h17' : rv a 17=br.val := by unfold rv; rw [hkeep 17 (by decide)]; exact h17
  obtain ⟨l,t,hupdate,hcost',h20,h21,hBank,hHeader,hAdvice,hRound,hFrame,hkeep'⟩ :=
    update_supply hd hg hj a F pos st e c HA AA QA BA bl br hbl hbr h16' h17' h19 hv he hav
  have hdelta0 := delta_occurrence_cost pos st F e false c he hav
  have hdelta1 := delta_occurrence_cost pos st F e true c he hav
  rw [←hbl] at hdelta0
  rw [←hbr] at hdelta1
  refine ⟨k+l,t,c,LCRCode.Eval.seq hchoose hupdate,?_,hchosen,?_,h20,h21,?_,hHeader,hAdvice,hRound,?_,?_⟩
  · change k+l ≤ 2000*(1+(if str.find? (available pos st e)=none then D d g else 0)+_+_)
    rw [hdelta0,hdelta1]
    change k ≤ 1000*(1+if str.find? (available pos st e)=none then D d g else 0) at hcost
    omega
  · unfold rv; rw [hkeep' 19 (by decide)]; exact h19
  · have hh : tick hd' pos strings st e=advance pos st e c := by unfold tick; rw [hchosen]
    rw [hh]; exact hBank
  · intro p hp ho
    unfold mv at *
    exact (hFrame p hp ho).trans (by unfold mv; rw [hm])
  · intro i hi
    exact (hkeep' i (by omega)).trans (hkeep i (by unfold LCRChoose.safeReg; omega))

end LCRFinalTick

namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
abbrev Wd (g : Nat) := BitVec (32*g)

def Frame (d g : Nat) (a b : LCRFinal.Data g) : Prop :=
  ∀ p < 2^(32*g), p < workspaceBase d g ∨ workspaceBase d g+2*M d g ≤ p → mv b p=mv a p

theorem word_eq {g} (a : Wd g) (n : Nat) (h : a.toNat=n) : a=BitVec.ofNat (32*g) n := by
  rw [← h]
  simp

theorem add_nat {w} (a b : BitVec w) (h : a.toNat+b.toNat<2^w) :
    (a+b).toNat=a.toNat+b.toNat := by rw [BitVec.toNat_add,Nat.mod_eq_of_lt h]

theorem shift_nat {w} (a : BitVec w) (k : Nat) (h : a.toNat*2^k<2^w) :
    (BitVec.shiftLeft a k).toNat=a.toNat*2^k := by
  change (a <<< k).toNat=_
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]

theorem shr_nat {w} (a : BitVec w) (k : Nat) :
    (BitVec.ushiftRight a k).toNat=a.toNat/2^k := by
  change (a >>> k).toNat=_
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem mask_nat {w} (a : BitVec w) (k : Nat) (hk : k<w) :
    (BitVec.and a (BitVec.shiftLeft 1 k-1)).toNat=a.toNat%2^k := by
  have hw : 0<w := by omega
  have hp : 2^k<2^w := Nat.pow_lt_pow_right (by decide) hk
  have hshift : BitVec.shiftLeft (1 : BitVec w) k=BitVec.ofNat w (2^k) := LCRUpdate.shift_one_pow hw k
  rw [hshift]
  have hmask : BitVec.ofNat w (2^k)-1=BitVec.ofNat w (2^k-1) := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_sub]
    rw [LCRNative.ofNat_toNat_lt hp]
    change (2^w-(1#w).toNat+2^k)%2^w=_
    rw [BitVec.toNat_one hw,LCRNative.ofNat_toNat_lt ((Nat.sub_le ..).trans_lt hp : 2^k-1<2^w)]
    have hpos : 0<2^k := by positivity
    have hh : 2^w-1+2^k=2^w+(2^k-1) := by omega
    rw [hh,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  rw [hmask]
  change (a &&& BitVec.ofNat w (2^k-1)).toNat=_
  rw [BitVec.toNat_and,LCRNative.ofNat_toNat_lt ((Nat.sub_le ..).trans_lt hp : 2^k-1<2^w)]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem header_read {d g} {s : LCRFinal.Data g} (hrep : HeaderRep d g s) (r : R) (k : Nat)
    (hm : (r,k) ∈ headerMap) : rv s r=headerWord d g k := hrep.2.2.2.1 _ hm

theorem arr_bound {d g} (hc : workspaceBase d g+8*M d g≤2^(32*g)) (i : Fin (2^g))
    (bank : Nat) (hb : bank≤4) : workspaceBase d g+bank*M d g+i.val<2^(32*g) := by
  have hm := M_lower d g
  have hi := i.isLt
  have hmul := Nat.mul_le_mul_right (M d g) hb
  omega

theorem load_frame {w} (st : LCRDriver.Data w) (i : R)
    (h96 : i≠96) (h97 : i≠97) (h98 : i≠98) (h122 : i≠122) :
    (exec loadEdge st).1 i=st.1 i := by
  simp [exec,loadEdge,prim,LCRCode.Prim.eval,Function.update_apply,h96,h97,h98,h122]

theorem before_frame {w} (st : LCRDriver.Data w) (i : R)
    (h16 : i≠16) (h17 : i≠17) (h18 : i≠18)
    (hlo : i.val < 101 ∨ 107 < i.val) :
    (exec beforeEdge st).1 i=st.1 i := by
  have h101 : i≠101 := by intro h; subst i; simp at hlo
  have h102 : i≠102 := by intro h; subst i; simp at hlo
  have h103 : i≠103 := by intro h; subst i; simp at hlo
  have h104 : i≠104 := by intro h; subst i; simp at hlo
  have h105 : i≠105 := by intro h; subst i; simp at hlo
  have h106 : i≠106 := by intro h; subst i; simp at hlo
  have h107 : i≠107 := by intro h; subst i; simp at hlo
  simp [exec,beforeEdge,prim,LCRCode.Prim.eval,Function.update_apply,h16,h17,h18,h101,h102,h103,h104,h105,h106,h107]

theorem before_local_frame {w} (st : LCRDriver.Data w) (i : R)
    (hlo : i.val < 96 ∨ 98 < i.val) (h122 : i≠122)
    (h16 : i≠16) (h17 : i≠17) (h18 : i≠18) (hmid : i.val < 101 ∨ 107 < i.val) :
    (beforeData st).1 i=st.1 i := by
  have h96 : i≠96 := by intro h; subst i; simp at hlo
  have h97 : i≠97 := by intro h; subst i; simp at hlo
  have h98 : i≠98 := by intro h; subst i; simp at hlo
  unfold beforeData
  rw [before_frame _ i h16 h17 h18 hmid,load_frame st i h96 h97 h98 h122]

theorem load_array {d g} (s : LCRFinal.Data g) (hr : HeaderRep d g s)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g s pref left right)
    (i : Fin (2^g)) (hi : rv s 118=i.val) :
    rv (exec loadEdge s) 96=pref i ∧ rv (exec loadEdge s) 97=left i ∧
      rv (exec loadEdge s) 98=right i := by
  have hh := loadEdge_values s
  have h119 := word_eq (s.1 119) _ hr.2.2.2.2.1
  have h120 := word_eq (s.1 120) _ hr.2.2.2.2.2.1
  have h121 := word_eq (s.1 121) _ hr.2.2.2.2.2.2
  have h118 := word_eq (s.1 118) _ hi
  rcases ha i with ⟨hp,hl,hr'⟩
  unfold rv
  rw [hh.1,hh.2.1,hh.2.2.1,h119,h120,h121,h118]
  simp only [← BitVec.ofNat_add]
  exact ⟨hp,hl,hr'⟩

theorem before_inputs {d g j} (s : LCRFinal.Data g) (hr : HeaderRep d g s)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g s pref left right)
    (i : Fin (2^g)) (hi : rv s 118=i.val) (hj : RoundRep d g j s) :
    let e := exec loadEdge s
    rv e 96=pref i ∧ rv e 97=left i ∧ rv e 98=right i ∧
    rv e 99=6*h d g ∧ rv e 100=kExp d g j ∧ rv e 2=h d g ∧ e.1 1=1 := by
  have hh := load_array s hr hc pref left right ha i hi
  refine ⟨hh.1,hh.2.1,hh.2.2,?_,?_,?_,?_⟩
  · unfold rv; rw [load_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hj.2.1
  · unfold rv; rw [load_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hj.2.2.1
  · unfold rv; rw [load_frame _ _ (by decide) (by decide) (by decide) (by decide)]
    exact header_read hr 2 0 (by decide)
  · rw [load_frame _ _ (by decide) (by decide) (by decide) (by decide)]
    exact word_eq _ 1 hr.2.1

end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
theorem before_numbers {w} (st : LCRDriver.Data w) (p x y H K : Nat)
    (h₁ : st.1 1=1) (hp : (st.1 96).toNat=p) (hx : (st.1 97).toNat=x)
    (hy : (st.1 98).toNat=y) (hh : (st.1 2).toNat=H) (h99 : (st.1 99).toNat=6*H)
    (h100 : (st.1 100).toNat=K)
    (hL : p*2^K+x/2^(6*H)<2^w) (hR : p*2^K+y/2^(6*H)<2^w)
    (hH : 2*H<w) (hHH : 2*H<2^w) (hr : 2^(4*H)<2^w) :
    let e := exec beforeEdge st
    (e.1 16).toNat=p*2^K+x/2^(6*H) ∧
    (e.1 17).toNat=p*2^K+y/2^(6*H) ∧
    (e.1 18).toNat=(x%2^(2*H))*2^(2*H)+y%2^(2*H) ∧
    (e.1 102).toNat=x/2^(6*H) ∧ (e.1 103).toNat=y/2^(6*H) := by
  have h := beforeEdge_values st h₁
  have hsh : (BitVec.shiftLeft (st.1 96) (st.1 100).toNat).toNat=p*2^K := by
    rw [h100,shift_nat _ _ (by rw [hp]; exact (Nat.le_add_right _ _).trans_lt hL),hp]
  have hshrL : (BitVec.ushiftRight (st.1 97) (st.1 99).toNat).toNat=x/2^(6*H) := by rw [shr_nat,hx,h99]
  have hshrR : (BitVec.ushiftRight (st.1 98) (st.1 99).toNat).toNat=y/2^(6*H) := by rw [shr_nat,hy,h99]
  have ht : (st.1 2+st.1 2).toNat=2*H := by
    rw [add_nat _ _ (by rw [hh]; omega),hh]; omega
  have hmx : (BitVec.and (st.1 97) (BitVec.shiftLeft 1 (2*H)-1)).toNat=x%2^(2*H) := by rw [mask_nat _ _ hH,hx]
  have hmy : (BitVec.and (st.1 98) (BitVec.shiftLeft 1 (2*H)-1)).toNat=y%2^(2*H) := by rw [mask_nat _ _ hH,hy]
  have hres : (x%2^(2*H))*2^(2*H)+y%2^(2*H)<2^(4*H) := by
    have hpos : 0<2^(2*H) := by positivity
    have h₀ := Nat.mod_lt x hpos
    have h₁ := Nat.mod_lt y hpos
    have h₂ := Nat.mul_le_mul_right (2^(2*H)) (show x%2^(2*H)+1≤2^(2*H) by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₂
    rw [show 4*H=2*H+2*H by omega,Nat.pow_add]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.1,add_nat _ _ (by rw [hsh,hshrL]; exact hL),hsh,hshrL]
  · rw [h.2.1,add_nat _ _ (by rw [hsh,hshrR]; exact hR),hsh,hshrR]
  · rw [h.2.2.1]
    dsimp only
    rw [ht]
    change (BitVec.shiftLeft (BitVec.and (st.1 97) (BitVec.shiftLeft 1 (2*H)-1)) (2*H)+
      BitVec.and (st.1 98) (BitVec.shiftLeft 1 (2*H)-1)).toNat=_
    have hfit : (x%2^(2*H))*2^(2*H)+y%2^(2*H)<2^w := hres.trans hr
    have hshift := (Nat.le_add_right ((x%2^(2*H))*2^(2*H)) (y%2^(2*H))).trans_lt hfit
    have hval := shift_nat (BitVec.and (st.1 97) (BitVec.shiftLeft 1 (2*H)-1)) (2*H) (by rw [hmx]; exact hshift)
    rw [add_nat _ _ (by rw [hval,hmx,hmy]; exact hfit),hval,hmx,hmy]
  · have he : (exec beforeEdge st).1 102=BitVec.ushiftRight (st.1 97) (st.1 99).toNat := by
      simp [exec,beforeEdge,prim,LCRCode.Prim.eval]
    rw [he,hshrL]
  · have he : (exec beforeEdge st).1 103=BitVec.ushiftRight (st.1 98) (st.1 99).toNat := by
      simp [exec,beforeEdge,prim,LCRCode.Prim.eval]
    rw [he,hshrR]

theorem pad_residue {d g j E} (hd : 0<d) (hj : j≤rounds d)
    (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j)) (s : Bool) (e : E) :
    LCRGlobal.pad (D:=D d g) ends s e%(D d g)^2 =
      (ends s e).2.val%(D d g)^2 := by
  unfold LCRGlobal.pad
  have hdiv : (D d g)^2 ∣ B (D d g) := ⟨(D d g)^4,by unfold B; ring⟩
  have hh : (D d g)^2 ∣ (ends s e).1.val*K (D d g) (levelLength (D d g) (2^g) j)*B (D d g) :=
    dvd_mul_of_dvd_right hdiv _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hh,zero_add,Nat.mod_mod]

theorem before_pad {d g j E} (hd : 0<d) (hj : j≤rounds d)
    (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j)) (i : E)
    (hp : (ends false i).1=(ends true i).1) (st : LCRFinal.Data g)
    (h₁ : st.1 1=1) (h96 : rv st 96=(ends false i).1.val)
    (h97 : rv st 97=(ends false i).2.val) (h98 : rv st 98=(ends true i).2.val)
    (h2 : rv st 2=h d g) (h99 : rv st 99=6*h d g) (h100 : rv st 100=kExp d g j)
    (hL : (ends false i).1.val*2^kExp d g j+(ends false i).2.val/2^(6*h d g)<2^(32*g))
    (hR : (ends false i).1.val*2^kExp d g j+(ends true i).2.val/2^(6*h d g)<2^(32*g))
    (hH : 2*h d g<32*g) (hHH : 2*h d g<2^(32*g)) (hr : 2^(4*h d g)<2^(32*g)) :
    let e := exec beforeEdge st
    rv e 16=LCRGreedy.block (D d g) (LCRGlobal.pad (D:=D d g) ends) false i ∧
    rv e 17=LCRGreedy.block (D d g) (LCRGlobal.pad (D:=D d g) ends) true i ∧
    rv e 18=(LCRGreedy.residue (D d g) (by unfold D; positivity) (LCRGlobal.pad (D:=D d g) ends) i).val ∧
    rv e 102=(LCRLayout.block (by unfold D; positivity : 0<D d g) (ends false i).2).val ∧
    rv e 103=(LCRLayout.block (by unfold D; positivity : 0<D d g) (ends true i).2).val := by
  have he := before_numbers st _ _ _ _ _ h₁ h96 h97 h98 h2 h99 h100 hL hR hH hHH hr
  have hh : 2^(2*h d g)=(D d g)^2 := by unfold D; rw [← Nat.pow_mul,Nat.mul_comm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [LCRGlobal.pad_block (by unfold D; positivity)]
    change rv (exec beforeEdge st) 16 = _ * K _ _ + (ends false i).2.val / B (D d g)
    rw [level_K_pow hd hj,B_pow]
    exact he.1
  · rw [LCRGlobal.pad_block (by unfold D; positivity)]
    change rv (exec beforeEdge st) 17 = _ * K _ _ + (ends true i).2.val / B (D d g)
    rw [level_K_pow hd hj,B_pow,← hp]
    exact he.2.1
  · change rv (exec beforeEdge st) 18 =
      (LCRGlobal.pad (D:=D d g) ends false i%(D d g)^2)*(D d g)^2 +
      LCRGlobal.pad (D:=D d g) ends true i%(D d g)^2
    rw [pad_residue hd hj,pad_residue hd hj,← hh]
    exact he.2.2.1
  · simpa [rv,LCRLayout.block,B_pow] using he.2.2.2.1
  · simpa [rv,LCRLayout.block,B_pow] using he.2.2.2.2
end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative LCRCode

def write4 {w} (m : BitVec w → BitVec w) (ptr a b c d : BitVec w) :=
  Function.update (Function.update (Function.update (Function.update m ptr a) (ptr+1) b)
    (ptr+1+1) c) (ptr+1+1+1) d

theorem output_frame {w} (s : LCRDriver.Data w) (stage : Nat) (i : R)
    (h124 : i≠124) (h125 : i≠125) : (outputData stage s).1 i=s.1 i := by
  simp [outputData,LCRDriver.exec,prim,primLit,Prim.eval,regWrite,Function.update_apply,h124,h125]

theorem emit_mem {w} (st : LCRDriver.Data w) (a b c d : R)
    (ha : a≠124) (hb : b≠124) (hc : c≠124) (hd : d≠124) (ho : st.1 1=1) :
    (emitData st 124 1 a b c d).2=write4 st.2 (st.1 124) (st.1 a) (st.1 b) (st.1 c) (st.1 d) := by
  simp [emitData,fillData,storeData,addData,regWrite,write4,Function.update_apply,ha,hb,hc,hd,ho]

theorem emit_frame {w} (st : LCRDriver.Data w) (a b c d i : R) (hi : i≠124) :
    (emitData st 124 1 a b c d).1 i=st.1 i := by
  simp [emitData,fillData,storeData,addData,regWrite,Function.update_apply,hi]

theorem emitData_mem {w} (stage : Nat) (st : LCRDriver.Data w) (a b c d : R)
    (ha : a≠124 ∧ a≠125) (hb : b≠124 ∧ b≠125)
    (hc : c≠124 ∧ c≠125) (hd : d≠124 ∧ d≠125)
    (ho : st.1 1=1) (hw : 2<2^w) :
    (emitData (outputData stage st) 124 1 a b c d).2 =
      write4 st.2 (st.1 27+BitVec.shiftLeft (BitVec.ofNat w stage*st.1 28+st.1 118) 2)
      (st.1 a) (st.1 b) (st.1 c) (st.1 d) := by
  rw [emit_mem _ _ _ _ _ ha.1 hb.1 hc.1 hd.1
    (by rw [output_frame _ _ 1 (by decide) (by decide),ho])]
  rw [(outputData_values stage st hw).1,(outputData_values stage st hw).2]
  rw [output_frame _ _ _ ha.1 ha.2,output_frame _ _ _ hb.1 hb.2,
    output_frame _ _ _ hc.1 hc.2,output_frame _ _ _ hd.1 hd.2]

theorem output_address {g} (stage n i base : Nat) (st : LCRFinal.Data g)
    (hN : rv st 28=n) (hi : rv st 118=i) (hb : rv st 27=base)
    (hstage : stage<2^(32*g)) (hf : base+4*(stage*n+i)+3<2^(32*g)) :
    st.1 27+BitVec.shiftLeft (BitVec.ofNat (32*g) stage*st.1 28+st.1 118) 2 =
      BitVec.ofNat (32*g) (base+4*(stage*n+i)) := by
  unfold rv at hN hi hb
  apply BitVec.toNat_inj.mp
  have hn : stage*n<2^(32*g) := by omega
  have hmul : (BitVec.ofNat (32*g) stage*st.1 28).toNat=stage*n := by
    rw [BitVec.toNat_mul,ofNat_toNat_lt hstage,hN,Nat.mod_eq_of_lt hn]
  have hadd : (BitVec.ofNat (32*g) stage*st.1 28+st.1 118).toNat=stage*n+i := by
    rw [add_nat _ _ (by rw [hmul,hi]; omega),hmul,hi]
  have hshift : (BitVec.shiftLeft (BitVec.ofNat (32*g) stage*st.1 28+st.1 118) 2).toNat=4*(stage*n+i) := by
    rw [shift_nat _ _ (by rw [hadd]; simp; omega),hadd]; simp; omega
  rw [add_nat _ _ (by rw [hb,hshift]; omega),hb,hshift,ofNat_toNat_lt (by omega)]

theorem output_fit {d g} (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (stage : Nat) (hs : stage≤2*rounds d) (i : Fin (2^g)) :
    outputBase d g+4*(stage*2^g+i.val)+3<2^(32*g) := by
  have hi := i.isLt
  have h := Nat.mul_le_mul_right (2^g) hs
  unfold workspaceBase at hc
  have he : 4*(2*rounds d+1)*2^g=4*(2*rounds d*2^g+2^g) := by ring
  rw [he] at hc
  omega

theorem write4_spec {g} (m : Wd g → Wd g) (p a b c d : Nat) (hp : p+3<2^(32*g))
    (ha : a<2^(32*g)) (hb : b<2^(32*g)) (hc : c<2^(32*g)) (hd : d<2^(32*g)) :
    let q := write4 m (BitVec.ofNat (32*g) p) (BitVec.ofNat (32*g) a)
      (BitVec.ofNat (32*g) b) (BitVec.ofNat (32*g) c) (BitVec.ofNat (32*g) d)
    (q (BitVec.ofNat (32*g) p)).toNat=a ∧
      (q (BitVec.ofNat (32*g) (p+1))).toNat=b ∧
      (q (BitVec.ofNat (32*g) (p+2))).toNat=c ∧
      (q (BitVec.ofNat (32*g) (p+3))).toNat=d ∧
      ∀ r<2^(32*g), (r<p ∨ p+3<r) → q (BitVec.ofNat (32*g) r)=m (BitVec.ofNat (32*g) r) := by
  have h1 : BitVec.ofNat (32*g) p+1=BitVec.ofNat (32*g) (p+1) := by rw [BitVec.ofNat_add]; rfl
  have h2 : BitVec.ofNat (32*g) p+1+1=BitVec.ofNat (32*g) (p+2) := by
    rw [h1,show p+2=p+1+1 by omega]
    exact (BitVec.ofNat_add (p+1) 1).symm
  have h3 : BitVec.ofNat (32*g) p+1+1+1=BitVec.ofNat (32*g) (p+3) := by
    rw [h2,show p+3=p+2+1 by omega]
    exact (BitVec.ofNat_add (p+2) 1).symm
  have hne (x y : Nat) (hx : x<2^(32*g)) (hy : y<2^(32*g)) (hxy : x≠y) :
    BitVec.ofNat (32*g) x≠BitVec.ofNat (32*g) y := by
    intro h; apply hxy
    have hh := congrArg BitVec.toNat h
    rwa [ofNat_toNat_lt hx,ofNat_toNat_lt hy] at hh
  dsimp only
  unfold write4
  rw [h3,h2,h1]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Function.update_of_ne (hne p (p+3) (by omega) hp (by omega)),
      Function.update_of_ne (hne p (p+2) (by omega) (by omega) (by omega)),
      Function.update_of_ne (hne p (p+1) (by omega) (by omega) (by omega)),ofNat_toNat_lt ha]
  · simp [Function.update_of_ne (hne (p+1) (p+3) (by omega) hp (by omega)),
      Function.update_of_ne (hne (p+1) (p+2) (by omega) (by omega) (by omega)),ofNat_toNat_lt hb]
  · simp [Function.update_of_ne (hne (p+2) (p+3) (by omega) hp (by omega)),ofNat_toNat_lt hc]
  · simp [ofNat_toNat_lt hd]
  · intro r hr hsep
    rw [Function.update_of_ne (hne r (p+3) hr hp (by omega)),
      Function.update_of_ne (hne r (p+2) hr (by omega) (by omega)),
      Function.update_of_ne (hne r (p+1) hr (by omega) (by omega)),
      Function.update_of_ne (hne r p hr (by omega) (by omega))]

end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative LCRCode

theorem emit_record {d g} (st : LCRFinal.Data g) (stage : Nat) (i : Fin (2^g))
    (a b c f : R) (ha : a≠124 ∧ a≠125) (hb : b≠124 ∧ b≠125)
    (hc : c≠124 ∧ c≠125) (hf : f≠124 ∧ f≠125)
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (hs : stage≤2*rounds d)
    (hstage : stage<2^(32*g)) (hw : 2<2^(32*g)) :
    let e := emitData (outputData stage st) 124 1 a b c f
    RecordRep d g e stage i (rv st a) (rv st b) (rv st c) (rv st f) ∧
    (∀ p<2^(32*g), (p<outputBase d g+4*(stage*2^g+i.val) ∨
       outputBase d g+4*(stage*2^g+i.val)+3<p) → mv e p=mv st p) ∧
    (∀ r : R, r≠124 → r≠125 → e.1 r=st.1 r) := by
  let p := outputBase d g+4*(stage*2^g+i.val)
  have hp : p+3<2^(32*g) := output_fit hcap stage hs i
  have hN : rv st 28=2^g := header_read hr 28 19 (by decide)
  have hbase : rv st 27=outputBase d g := header_read hr 27 18 (by decide)
  have hone := word_eq (st.1 1) 1 hr.2.1
  have hm := emitData_mem stage st a b c f ha hb hc hf hone hw
  rw [output_address stage (2^g) i.val (outputBase d g) st hN hi hbase hstage hp] at hm
  let e := emitData (outputData stage st) 124 1 a b c f
  have hv (r : R) : st.1 r=BitVec.ofNat (32*g) (rv st r) := by simp [rv]
  have ham := write4_spec st.2 p (rv st a) (rv st b) (rv st c) (rv st f) hp
    (st.1 a).isLt (st.1 b).isLt (st.1 c).isLt (st.1 f).isLt
  change e.2=_ at hm
  rw [hv a,hv b,hv c,hv f] at hm
  refine ⟨?_,?_,?_⟩
  · unfold RecordRep mv
    rw [hm]
    exact ⟨ham.1,ham.2.1,ham.2.2.1,ham.2.2.2.1⟩
  · intro r hr' hsep
    unfold mv
    rw [hm,ham.2.2.2.2 r hr' hsep]
  · intro r h124 h125
    exact (emit_frame (outputData stage st) a b c f r h124).trans (output_frame st stage r h124 h125)

theorem enter_record {d g} (st : LCRFinal.Data g) (stage : Nat) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (hs : stage≤2*rounds d)
    (hstage : stage<2^(32*g)) (hw : 2<2^(32*g)) :
    RecordRep d g (enterData stage st) stage i (rv st 16) (rv st 111) (rv st 16) (rv st 112) ∧
    (∀ p<2^(32*g), (p<outputBase d g+4*(stage*2^g+i.val) ∨
       outputBase d g+4*(stage*2^g+i.val)+3<p) → mv (enterData stage st) p=mv st p) ∧
    (∀ r : R, r≠124 → r≠125 → (enterData stage st).1 r=st.1 r) :=
  emit_record st stage i 16 111 16 112 (by decide) (by decide) (by decide) (by decide)
    hr hi hcap hs hstage hw

theorem leave_record {d g} (st : LCRFinal.Data g) (stage : Nat) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (hs : stage≤2*rounds d)
    (hstage : stage<2^(32*g)) (hw : 2<2^(32*g)) :
    RecordRep d g (leaveData stage st) stage i (rv st 17) (rv st 114) (rv st 17) (rv st 113) ∧
    (∀ p<2^(32*g), (p<outputBase d g+4*(stage*2^g+i.val) ∨
       outputBase d g+4*(stage*2^g+i.val)+3<p) → mv (leaveData stage st) p=mv st p) ∧
    (∀ r : R, r≠124 → r≠125 → (leaveData stage st).1 r=st.1 r) :=
  emit_record st stage i 17 114 17 113 (by decide) (by decide) (by decide) (by decide)
    hr hi hcap hs hstage hw

theorem center_record {d g} (st : LCRFinal.Data g) (stage : Nat) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (hs : stage≤2*rounds d)
    (hstage : stage<2^(32*g)) (hw : 2<2^(32*g)) :
    RecordRep d g (centerData stage st) stage i (rv st 96) (rv st 97) (rv st 96) (rv st 98) ∧
    (∀ p<2^(32*g), (p<outputBase d g+4*(stage*2^g+i.val) ∨
       outputBase d g+4*(stage*2^g+i.val)+3<p) → mv (centerData stage st) p=mv st p) ∧
    (∀ r : R, r≠124 → r≠125 → (centerData stage st).1 r=st.1 r) :=
  emit_record st stage i 96 97 96 98 (by decide) (by decide) (by decide) (by decide)
    hr hi hcap hs hstage hw

theorem record_disjoint {d g} (j k : Nat) (i f : Fin (2^g)) (hne : j≠k ∨ i≠f) :
    let p := outputBase d g+4*(j*2^g+i.val)
    let q := outputBase d g+4*(k*2^g+f.val)
    p+3<q ∨ q+3<p := by
  have hi := i.isLt
  have hf := f.isLt
  rcases hne with hj|hif
  · rcases lt_or_gt_of_ne hj with h|h
    · have hh := Nat.mul_le_mul_right (2^g) (show j+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      dsimp; omega
    · have hh := Nat.mul_le_mul_right (2^g) (show k+1≤j by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      dsimp; omega
  · by_cases hj : j=k
    · subst k
      have hh : i.val≠f.val := fun h => hif (Fin.ext h)
      dsimp; omega
    · rcases lt_or_gt_of_ne hj with h|h
      · have hh := Nat.mul_le_mul_right (2^g) (show j+1≤k by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        dsimp; omega
      · have hh := Nat.mul_le_mul_right (2^g) (show k+1≤j by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        dsimp; omega

end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
theorem after_numbers {w} (st : LCRDriver.Data w) (H p x y bL bR c rL rR : Nat)
    (ho : st.1 1=1) (h96 : (st.1 96).toNat=p) (h97 : (st.1 97).toNat=x) (h98 : (st.1 98).toNat=y)
    (h102 : (st.1 102).toNat=bL) (h103 : (st.1 103).toNat=bR)
    (h19 : (st.1 19).toNat=c) (h20 : (st.1 20).toNat=rL) (h21 : (st.1 21).toNat=rR)
    (h2 : (st.1 2).toNat=H) (h99 : (st.1 99).toNat=6*H) (h110 : (st.1 110).toNat=5*H+2)
    (hMask : 6*H<w) (hcL : c*2^(5*H+2)+rL<2^w) (hcR : c*2^(5*H+2)+rR<2^w)
    (hp : p*2^H+c<2^w) (hbL : bL*2^(5*H+2)+rL<2^w) (hbR : bR*2^(5*H+2)+rR<2^w) :
    let e := exec afterEdge st
    (e.1 111).toNat=x%2^(6*H) ∧ (e.1 113).toNat=y%2^(6*H) ∧
    (e.1 112).toNat=c*2^(5*H+2)+rL ∧ (e.1 114).toNat=c*2^(5*H+2)+rR ∧
    (e.1 115).toNat=p*2^H+c ∧
    (e.1 116).toNat=bL*2^(5*H+2)+rL ∧ (e.1 117).toNat=bR*2^(5*H+2)+rR := by
  have he := afterEdge_values st ho
  have hsh (a b : R) (x y k : Nat) (ha : (st.1 a).toNat=x)
      (hb : (st.1 b).toNat=y) (hf : x*2^k+y<2^w) :
      (BitVec.shiftLeft (st.1 a) k + st.1 b).toNat=x*2^k+y := by
    have hs : (BitVec.shiftLeft (st.1 a) k).toNat=x*2^k := by
      rw [shift_nat _ _ (by rw [ha]; exact (Nat.le_add_right _ _).trans_lt hf),ha]
    rw [add_nat _ _ (by rw [hs,hb]; exact hf),hs,hb]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he.1,h99]; change (BitVec.and (st.1 97) (BitVec.shiftLeft 1 (6*H)-1)).toNat=_
    rw [mask_nat _ _ hMask,h97]
  · rw [he.2.1,h99]; change (BitVec.and (st.1 98) (BitVec.shiftLeft 1 (6*H)-1)).toNat=_
    rw [mask_nat _ _ hMask,h98]
  · rw [he.2.2.1,h110]; exact hsh 19 20 c rL _ h19 h20 hcL
  · rw [he.2.2.2.1,h110]; exact hsh 19 21 c rR _ h19 h21 hcR
  · rw [he.2.2.2.2.1,h2]; exact hsh 96 19 p c _ h96 h19 hp
  · rw [he.2.2.2.2.2.1,h110]; exact hsh 102 20 bL rL _ h102 h20 hbL
  · rw [he.2.2.2.2.2.2.1,h110]; exact hsh 103 21 bR rR _ h103 h21 hbR

-- Concrete coordinate identities, not assumptions on a completed matching.
theorem outCoord_values {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : LCRGlobal.Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (LCRGlobal.pad (D:=D) ends) st) (ha : ∀ e,e∈st.done) (s : Bool) (e : E) :
    let x := LCRGlobal.encodeOut D P m (LCRGlobal.outCoord hd ends st hv ha s e)
    x.1.1.val=(ends s e).1.val ∧ x.1.2.val=(ends s e).2.val/B D ∧
      x.2.val=(st.color e).val*C D+st.rank s e := by
  simp [LCRGlobal.encodeOut,LCRGlobal.outCoord,LCRGlobal.greedyRank,LCRLayout.block,finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]

theorem stepEnds_values {E D P m} [DecidableEq E] [Fintype E] (hd : 0<D)
    (ends : LCRGlobal.Ends E P m) (st : LCRGreedy.State E D)
    (hv : LCRGreedy.Valid (LCRGlobal.pad (D:=D) ends) st) (ha : ∀ e,e∈st.done) (s : Bool) (e : E) :
    (LCRGlobal.stepEnds hd ends st hv ha s e).1.val=(ends s e).1.val*D+(st.color e).val ∧
      (LCRGlobal.stepEnds hd ends st hv ha s e).2.val=((ends s e).2.val/B D)*C D+st.rank s e := by
  simp [LCRGlobal.stepEnds,LCRGlobal.globalWire,LCRGlobal.shuffle,LCRGlobal.outCoord,
    LCRGlobal.greedyRank,LCRLayout.block,finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm,id]

theorem after_frame {w} (st : LCRDriver.Data w) (i : R)
    (hi : i.val < 105 ∨ 117 < i.val) (h108 : i≠108) :
    (exec afterEdge st).1 i=st.1 i := by
  have h105 : i≠105 := by intro h; subst i; simp at hi
  have h111 : i≠111 := by intro h; subst i; simp at hi
  have h112 : i≠112 := by intro h; subst i; simp at hi
  have h113 : i≠113 := by intro h; subst i; simp at hi
  have h114 : i≠114 := by intro h; subst i; simp at hi
  have h115 : i≠115 := by intro h; subst i; simp at hi
  have h116 : i≠116 := by intro h; subst i; simp at hi
  have h117 : i≠117 := by intro h; subst i; simp at hi
  simp [exec,afterEdge,prim,LCRCode.Prim.eval,Function.update_apply,h105,h108,h111,h112,h113,h114,h115,h116,h117]

end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
def arrAddr (d g bank : Nat) (i : Fin (2^g)) := workspaceBase d g+bank*M d g+i.val
theorem arrAddr_inj {d g} (a b : Nat) (i j : Fin (2^g)) (h : arrAddr d g a i=arrAddr d g b j) :
    a=b ∧ i=j := by
  have hm := M_lower d g
  have hi := i.isLt
  have hj := j.isLt
  unfold arrAddr at h
  have hab : a=b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh := Nat.mul_le_mul_right (M d g) (show a+1≤b by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh; omega
    · have hh := Nat.mul_le_mul_right (M d g) (show b+1≤a by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh; omega
  subst b
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem word_ne {g} {x y : Nat} (hx : x<2^(32*g)) (hy : y<2^(32*g)) (h : x≠y) :
    BitVec.ofNat (32*g) x≠BitVec.ofNat (32*g) y := by
  intro he; apply h
  have hh := congrArg BitVec.toNat he
  rwa [ofNat_toNat_lt hx,ofNat_toNat_lt hy] at hh

theorem store_mem_nat {d g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val) :
    (exec storeEdge st).2 =
    Function.update (Function.update (Function.update st.2
      (BitVec.ofNat (32*g) (arrAddr d g 2 i)) (st.1 115))
      (BitVec.ofNat (32*g) (arrAddr d g 3 i)) (st.1 116))
      (BitVec.ofNat (32*g) (arrAddr d g 4 i)) (st.1 117) := by
  rw [storeEdge_mem]
  rw [word_eq (st.1 119) _ hr.2.2.2.2.1,word_eq (st.1 120) _ hr.2.2.2.2.2.1,
    word_eq (st.1 121) _ hr.2.2.2.2.2.2,word_eq (st.1 118) _ hi]
  simp only [← BitVec.ofNat_add,arrAddr]

theorem store_array {d g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g st pref left right) :
    ArrayRep d g (exec storeEdge st) (Function.update pref i (rv st 115))
      (Function.update left i (rv st 116)) (Function.update right i (rv st 117)) := by
  intro j
  have hne (a b : Nat) (ha : a≤4) (hb : b≤4) (hne : a≠b ∨ j≠i) :
      BitVec.ofNat (32*g) (arrAddr d g a j) ≠ BitVec.ofNat (32*g) (arrAddr d g b i) := by
    apply word_ne (arr_bound hcap j a ha) (arr_bound hcap i b hb)
    intro h; obtain ⟨h₁,h₂⟩ := arrAddr_inj a b j i h
    exact hne.elim (fun h => h h₁) (fun h => h h₂)
  change ((exec storeEdge st).2 (BitVec.ofNat (32*g) (arrAddr d g 2 j))).toNat=_ ∧
    ((exec storeEdge st).2 (BitVec.ofNat (32*g) (arrAddr d g 3 j))).toNat=_ ∧
    ((exec storeEdge st).2 (BitVec.ofNat (32*g) (arrAddr d g 4 j))).toNat=_
  rw [store_mem_nat st i hr hi]
  by_cases hj : j=i
  · subst j
    simp [Function.update_of_ne (hne 2 4 (by decide) (by decide) (Or.inl (by decide))),
      Function.update_of_ne (hne 2 3 (by decide) (by decide) (Or.inl (by decide))),
      Function.update_of_ne (hne 3 4 (by decide) (by decide) (Or.inl (by decide))),rv]
  · rw [Function.update_of_ne (hne 2 4 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 2 3 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 2 2 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 3 4 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 3 3 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 3 2 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 4 4 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 4 3 (by decide) (by decide) (Or.inr hj)),
      Function.update_of_ne (hne 4 2 (by decide) (by decide) (Or.inr hj))]
    simpa [Function.update_of_ne hj,arrAddr,mv] using ha j

theorem store_cursor {g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hi : rv st 118=i.val) (ho : st.1 1=1) (hfit : i.val+1<2^(32*g)) :
    rv (exec storeEdge st) 118=i.val+1 := by
  have h : (exec storeEdge st).1 118=st.1 118+st.1 1 := by
    simp [exec,storeEdge,prim,LCRCode.Prim.eval]
  have hw : 0<32*g := by
    by_contra h
    have hg : g=0 := by omega
    simp [hg] at hfit
  have h1 : (st.1 1).toNat=1 := by rw [ho]; exact BitVec.toNat_one hw
  unfold rv at *
  rw [h,add_nat _ _ (by rw [hi,h1]; exact hfit),hi,h1]

theorem store_frame {d g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (p : Nat) (hp : p<2^(32*g))
    (hne : ∀ a, 2≤a → a≤4 → p≠arrAddr d g a i) :
    (exec storeEdge st).2 (BitVec.ofNat (32*g) p)=st.2 (BitVec.ofNat (32*g) p) := by
  have hh (a : Nat) (ha : 2≤a) (hb : a≤4) : BitVec.ofNat (32*g) p ≠ BitVec.ofNat (32*g) (arrAddr d g a i) :=
    word_ne hp (arr_bound hcap i a hb) (hne a ha hb)
  rw [store_mem_nat st i hr hi,Function.update_of_ne (hh 4 (by decide) (by decide)),
    Function.update_of_ne (hh 3 (by decide) (by decide)),Function.update_of_ne (hh 2 (by decide) (by decide))]

theorem store_bank_frame {d g} (st : LCRFinal.Data g) (i : Fin (2^g)) (hr : HeaderRep d g st)
    (hi : rv st 118=i.val) (hcap : workspaceBase d g+8*M d g≤2^(32*g)) (p : Nat)
    (hp : p<workspaceBase d g+2*M d g) :
    (exec storeEdge st).2 (BitVec.ofNat (32*g) p)=st.2 (BitVec.ofNat (32*g) p) := by
  apply store_frame st i hr hi hcap p (by omega)
  intro a ha hb
  have hmul := Nat.mul_le_mul_right (M d g) ha
  unfold arrAddr
  omega

theorem store_regs {w} (st : LCRDriver.Data w) (r : R) (h118 : r≠118) (h122 : r≠122) :
    (exec storeEdge st).1 r=st.1 r := by
  simp [exec,storeEdge,prim,LCRCode.Prim.eval,Function.update_apply,h118,h122]

end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
theorem header_frame {d g} (a b : LCRFinal.Data g) (hr : HeaderRep d g a)
    (h : ∀ r : R, r.val<31 ∨ r=119 ∨ r=120 ∨ r=121 → b.1 r=a.1 r) :
    HeaderRep d g b := by
  rcases hr with ⟨h0,h1,h30,hm,h119,h120,h121⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold rv; rw [h 0 (by decide)]; exact h0
  · unfold rv; rw [h 1 (by decide)]; exact h1
  · unfold rv; rw [h 30 (by decide)]; exact h30
  · intro p hp
    have hh : ∀ p∈headerMap,p.1.val<31 := by decide
    unfold rv; rw [h p.1 (Or.inl (hh p hp))]; exact hm p hp
  · unfold rv; rw [h 119 (by decide)]; exact h119
  · unfold rv; rw [h 120 (by decide)]; exact h120
  · unfold rv; rw [h 121 (by decide)]; exact h121

theorem load_header {d g} (st : LCRFinal.Data g) (hr : HeaderRep d g st) :
    HeaderRep d g (exec loadEdge st) := by
  apply header_frame st _ hr
  intro r hh
  apply load_frame
  all_goals intro h; subst r; simp at hh

theorem emit_header {d g} (st : LCRFinal.Data g) (hr : HeaderRep d g st)
    (stage : Nat) (a b c f : R) :
    HeaderRep d g (LCRCode.emitData (outputData stage st) 124 1 a b c f) := by
  apply header_frame st _ hr
  intro r hh
  have h124 : r≠124 := by intro h; subst r; simp at hh
  have h125 : r≠125 := by intro h; subst r; simp at hh
  exact (emit_frame (outputData stage st) a b c f r h124).trans (output_frame st stage r h124 h125)

theorem store_header {d g} (st : LCRFinal.Data g) (hr : HeaderRep d g st) :
    HeaderRep d g (exec storeEdge st) := by
  apply header_frame st _ hr
  intro r hh
  apply store_regs
  all_goals intro h; subst r; simp at hh

theorem after_header {d g} (st : LCRFinal.Data g) (hr : HeaderRep d g st) :
    HeaderRep d g (exec afterEdge st) := by
  apply header_frame st _ hr
  intro r hh
  apply after_frame
  · rcases hh with h|h|h|h
    · exact Or.inl (by omega)
    · subst r; decide
    · subst r; decide
    · subst r; decide
  · intro h; subst r; simp at hh

theorem center_body_record {d g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hcap : workspaceBase d g+8*M d g≤2^(32*g))
    (hstage : rounds d<2^(32*g)) (hw : 2<2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g st pref left right)
    (hiFit : i.val+1<2^(32*g)) :
    let e := LCRCode.addData (centerData (rounds d) (exec loadEdge st)) 118 118 1
    RecordRep d g e (rounds d) i (pref i) (left i) (pref i) (right i) ∧
    rv e 118=i.val+1 ∧ HeaderRep d g e ∧ ArrayRep d g e pref left right ∧
    (∀ p<2^(32*g), (p<outputBase d g+4*(rounds d*2^g+i.val) ∨
      outputBase d g+4*(rounds d*2^g+i.val)+3<p) → mv e p=mv st p) := by
  let a := exec loadEdge st
  let b := centerData (rounds d) a
  let e := LCRCode.addData b 118 118 1
  have haMem : a.2=st.2 := (loadEdge_values st).2.2.2
  have haH : HeaderRep d g a := load_header st hr
  have hi' : rv a 118=i.val := by unfold rv; rw [load_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hi
  have hv := load_array st hr hcap pref left right ha i hi
  have hEmit := center_record a (rounds d) i haH hi' hcap (by omega) hstage hw
  have heMem : e.2=b.2 := rfl
  have hFrame : ∀ p<2^(32*g), (p<outputBase d g+4*(rounds d*2^g+i.val) ∨
      outputBase d g+4*(rounds d*2^g+i.val)+3<p) → mv e p=mv st p := by
    intro p hp hsep
    change mv b p=mv st p
    rw [hEmit.2.1 p hp hsep]
    unfold mv; rw [haMem]
  have hHP : HeaderRep d g b := emit_header a haH (rounds d) 96 97 96 98
  refine ⟨?_,?_,?_,?_,hFrame⟩
  · have h := hEmit.1
    rw [hv.1,hv.2.1,hv.2.2] at h
    exact h
  · have hb118 : rv b 118=i.val := by unfold rv; rw [hEmit.2.2 118 (by decide) (by decide)]; exact hi'
    have h1 : (b.1 1).toNat=1 := hHP.2.1
    change (Function.update b.1 118 (b.1 118+b.1 1) 118).toNat=_
    rw [Function.update_self,add_nat _ _ (by change rv b 118+rv b 1<_; rw [hb118,hHP.2.1]; exact hiFit)]
    exact congrArg₂ Nat.add hb118 h1
  · apply header_frame b e hHP
    intro r hh
    have hn : r≠118 := by intro h; subst r; simp at hh
    exact Function.update_of_ne hn _ _
  · intro j
    have hsep (bank : Nat) (hb : 2≤bank) :
      outputBase d g+4*(rounds d*2^g+i.val)+3<arrAddr d g bank j := by
      have hfit' : outputBase d g+4*(rounds d*2^g+i.val)+3<workspaceBase d g := by
        unfold workspaceBase
        have hi' := i.isLt
        have hj : rounds d*2^g≤2*rounds d*2^g := Nat.mul_le_mul_right _ (by omega)
        have he : 4*(2*rounds d+1)*2^g=4*(2*rounds d*2^g+2^g) := by ring
        rw [he]; omega
      unfold arrAddr
      omega
    change mv e (arrAddr d g 2 j)=pref j ∧ mv e (arrAddr d g 3 j)=left j ∧ mv e (arrAddr d g 4 j)=right j
    exact ⟨(hFrame _ (arr_bound hcap j 2 (by decide)) (Or.inr (hsep 2 (by decide)))).trans (ha j).1,
      (hFrame _ (arr_bound hcap j 3 (by decide)) (Or.inr (hsep 3 (by decide)))).trans (ha j).2.1,
      (hFrame _ (arr_bound hcap j 4 (by decide)) (Or.inr (hsep 4 (by decide)))).trans (ha j).2.2⟩
end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
theorem after_coordinates {d g j E} [DecidableEq E] [Fintype E]
    (hd : 0<d) (hj : j≤rounds d)
    (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j))
    (st : LCRGreedy.State E (D d g))
    (hv : LCRGreedy.Valid (LCRGlobal.pad (D:=D d g) ends) st) (ha : ∀ e,e∈st.done)
    (i : E) (hp : (ends false i).1=(ends true i).1) (q : LCRFinal.Data g)
    (ho : q.1 1=1) (h96 : rv q 96=(ends false i).1.val)
    (h97 : rv q 97=(ends false i).2.val) (h98 : rv q 98=(ends true i).2.val)
    (h102 : rv q 102=(ends false i).2.val/B (D d g))
    (h103 : rv q 103=(ends true i).2.val/B (D d g))
    (h19 : rv q 19=(st.color i).val) (h20 : rv q 20=st.rank false i) (h21 : rv q 21=st.rank true i)
    (h2 : rv q 2=h d g) (h99 : rv q 99=6*h d g) (h110 : rv q 110=5*h d g+2)
    (hMask : 6*h d g<32*g) (hcL : (st.color i).val*C (D d g)+st.rank false i<2^(32*g))
    (hcR : (st.color i).val*C (D d g)+st.rank true i<2^(32*g))
    (hP : (ends false i).1.val*D d g+(st.color i).val<2^(32*g))
    (hbL : ((ends false i).2.val/B (D d g))*C (D d g)+st.rank false i<2^(32*g))
    (hbR : ((ends true i).2.val/B (D d g))*C (D d g)+st.rank true i<2^(32*g)) :
    let e := exec afterEdge q
    rv e 111=(LCRGlobal.inGroup (D:=D d g) (by unfold D; positivity) (ends false i)).2.val ∧
    rv e 113=(LCRGlobal.inGroup (D:=D d g) (by unfold D; positivity) (ends true i)).2.val ∧
    rv e 112=(LCRGlobal.encodeOut (D d g) _ _ (LCRGlobal.outCoord (by unfold D; positivity) ends st hv ha false i)).2.val ∧
    rv e 114=(LCRGlobal.encodeOut (D d g) _ _ (LCRGlobal.outCoord (by unfold D; positivity) ends st hv ha true i)).2.val ∧
    rv e 115=(LCRGlobal.stepEnds (by unfold D; positivity) ends st hv ha false i).1.val ∧
    rv e 116=(LCRGlobal.stepEnds (by unfold D; positivity) ends st hv ha false i).2.val ∧
    rv e 117=(LCRGlobal.stepEnds (by unfold D; positivity) ends st hv ha true i).2.val := by
  have he := after_numbers q _ _ _ _ _ _ _ _ _ ho h96 h97 h98 h102 h103 h19 h20 h21 h2 h99 h110 hMask
      (by rw [← C_pow]; exact hcL) (by rw [← C_pow]; exact hcR)
      hP (by rw [← C_pow]; exact hbL) (by rw [← C_pow]; exact hbR)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [rv,LCRGlobal.inGroup,LCRLayout.oldOff,B_pow] using he.1
  · simpa [rv,LCRGlobal.inGroup,LCRLayout.oldOff,B_pow] using he.2.1
  · rw [(outCoord_values (by unfold D; positivity) ends st hv ha false i).2.2]
    simpa [rv,C_pow] using he.2.2.1
  · rw [(outCoord_values (by unfold D; positivity) ends st hv ha true i).2.2]
    simpa [rv,C_pow] using he.2.2.2.1
  · rw [(stepEnds_values (by unfold D; positivity) ends st hv ha false i).1]
    exact he.2.2.2.2.1
  · rw [(stepEnds_values (by unfold D; positivity) ends st hv ha false i).2]
    simpa [rv,C_pow] using he.2.2.2.2.2.1
  · rw [(stepEnds_values (by unfold D; positivity) ends st hv ha true i).2]
    simpa [rv,C_pow] using he.2.2.2.2.2.2
end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
def recAddr (d g j : Nat) (i : Fin (2^g)) := outputBase d g+4*(j*2^g+i.val)
def RecFrame (d g : Nat) (j : Nat) (i : Fin (2^g)) (a b : LCRFinal.Data g) :=
  ∀ p<2^(32*g), (p<recAddr d g j i ∨ recAddr d g j i+3<p) → mv b p=mv a p

theorem recFrame_record {d g j k} {i f : Fin (2^g)} {a b : LCRFinal.Data g}
    (h : RecFrame d g j i a b) (hne : j≠k ∨ i≠f)
    (hc : workspaceBase d g+8*M d g≤2^(32*g)) (hk : k≤2*rounds d)
    (x y u v : Nat) (hr : RecordRep d g a k f x y u v) :
    RecordRep d g b k f x y u v := by
  have hsep := record_disjoint (d:=d) j k i f hne
  change recAddr d g j i+3<recAddr d g k f ∨ recAddr d g k f+3<recAddr d g j i at hsep
  have hfit : recAddr d g k f+3<2^(32*g) := output_fit hc k hk f
  have hf (t : Nat) (ht : t≤3) :
      mv b (recAddr d g k f+t)=mv a (recAddr d g k f+t) :=
    h _ (by omega) (by omega)
  change mv b (recAddr d g k f)=_ ∧ mv b (recAddr d g k f+1)=_ ∧ mv b (recAddr d g k f+2)=_ ∧ mv b (recAddr d g k f+3)=_
  have h0 := hf 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0,hf 1 (by decide),hf 2 (by decide),hf 3 (by decide)]
  exact hr

theorem recAddr_lt_workspace {d g} (j : Nat) (hj : j≤2*rounds d) (i : Fin (2^g)) :
    recAddr d g j i+3<workspaceBase d g := by
  unfold recAddr workspaceBase
  have hi := i.isLt
  have hh := Nat.mul_le_mul_right (2^g) hj
  have he : 4*(2*rounds d+1)*2^g=4*(2*rounds d*2^g+2^g) := by ring
  rw [he]
  omega

theorem recFrame_array {d g j} {i : Fin (2^g)} {a b : LCRFinal.Data g}
    (h : RecFrame d g j i a b) (hj : j≤2*rounds d)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g a pref left right) :
    ArrayRep d g b pref left right := by
  intro f
  have hp := recAddr_lt_workspace (d:=d) j hj i
  have hh (k : Nat) (hk : k≤4) : mv b (arrAddr d g k f)=mv a (arrAddr d g k f) :=
    h _ (arr_bound hc f k hk) (Or.inr (by unfold arrAddr; omega))
  exact ⟨(hh 2 (by decide)).trans (ha f).1,(hh 3 (by decide)).trans (ha f).2.1,
    (hh 4 (by decide)).trans (ha f).2.2⟩

theorem store_record_frame {d g} (st : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g st) (hi : rv st 118=i.val)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (k : Nat) (hk : k≤2*rounds d) (f : Fin (2^g))
    (x y u v : Nat) (h : RecordRep d g st k f x y u v) :
    RecordRep d g (exec storeEdge st) k f x y u v := by
  have hp := recAddr_lt_workspace (d:=d) k hk f
  have hf (t : Nat) (ht : t≤3) : mv (exec storeEdge st) (recAddr d g k f+t)=
      mv st (recAddr d g k f+t) := by
    unfold mv
    rw [store_bank_frame st i hr hi hc _ (by omega)]
  change mv (exec storeEdge st) (recAddr d g k f)=_ ∧
    mv (exec storeEdge st) (recAddr d g k f+1)=_ ∧
    mv (exec storeEdge st) (recAddr d g k f+2)=_ ∧
    mv (exec storeEdge st) (recAddr d g k f+3)=_
  have h0 := hf 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0,hf 1 (by decide),hf 2 (by decide),hf 3 (by decide)]
  exact h

theorem next_data_spec {d g j} (q : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g q) (hi : rv q 118=i.val)
    (hc : workspaceBase d g+8*M d g≤2^(32*g)) (hj : j<rounds d)
    (hstage : 2*rounds d<2^(32*g)) (hw : 2<2^(32*g)) (hiFit : i.val+1<2^(32*g))
    (pref left right : Fin (2^g) → Nat) (ha : ArrayRep d g q pref left right) :
    let a := exec afterEdge q
    let e := nextData j (rounds d) q
    RecordRep d g e j i (rv a 16) (rv a 111) (rv a 16) (rv a 112) ∧
    RecordRep d g e (2*rounds d-j) i (rv a 17) (rv a 114) (rv a 17) (rv a 113) ∧
    ArrayRep d g e (Function.update pref i (rv a 115)) (Function.update left i (rv a 116))
      (Function.update right i (rv a 117)) ∧ rv e 118=i.val+1 ∧ HeaderRep d g e ∧
    (∀ k≤2*rounds d,∀ f : Fin (2^g), (k≠j ∨ f≠i) → (k≠2*rounds d-j ∨ f≠i) →
      ∀ x y u v, RecordRep d g q k f x y u v → RecordRep d g e k f x y u v) := by
  let a := exec afterEdge q
  let b := enterData j a
  let c := leaveData (2*rounds d-j) b
  let e := exec storeEdge c
  have haH := after_header q hr
  have haI : rv a 118=i.val := by unfold rv; rw [after_frame _ _ (by decide) (by decide)]; exact hi
  have haMem : a.2=q.2 := (afterEdge_values q (word_eq _ 1 hr.2.1)).2.2.2.2.2.2.2
  have haA : ArrayRep d g a pref left right := by simpa [ArrayRep,mv,haMem] using ha
  have hEnter := enter_record a j i haH haI hc (by omega) (by omega) hw
  have hbH : HeaderRep d g b := emit_header a haH j 16 111 16 112
  have hbI : rv b 118=i.val := by unfold rv; rw [hEnter.2.2 118 (by decide) (by decide)]; exact haI
  have hbA : ArrayRep d g b pref left right := recFrame_array hEnter.2.1 (by omega) hc _ _ _ haA
  have hLeave := leave_record b (2*rounds d-j) i hbH hbI hc (by omega) (by omega) hw
  have hcH : HeaderRep d g c := emit_header b hbH _ 17 114 17 113
  have hcI : rv c 118=i.val := by unfold rv; rw [hLeave.2.2 118 (by decide) (by decide)]; exact hbI
  have hcA : ArrayRep d g c pref left right := recFrame_array hLeave.2.1 (by omega) hc _ _ _ hbA
  have heA := store_array c i hcH hcI hc pref left right hcA
  have heI := store_cursor c i hcI (word_eq _ 1 hcH.2.1) hiFit
  have heH := store_header c hcH
  have hreg (r : R) (h124 : r≠124) (h125 : r≠125) : rv c r=rv a r := by
    unfold rv
    rw [hLeave.2.2 r h124 h125,hEnter.2.2 r h124 h125]
  have hregB (r : R) (h124 : r≠124) (h125 : r≠125) : rv b r=rv a r := by
    unfold rv
    rw [hEnter.2.2 r h124 h125]
  change RecordRep d g e j i _ _ _ _ ∧ RecordRep d g e (2*rounds d-j) i _ _ _ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,heI,heH,?_⟩
  · have h := recFrame_record hLeave.2.1 (Or.inl (show 2*rounds d-j≠j by omega)) hc (by omega) _ _ _ _ hEnter.1
    exact store_record_frame c i hcH hcI hc j (by omega) i _ _ _ _ h
  · have h := hLeave.1
    rw [hregB 17 (by decide) (by decide),hregB 114 (by decide) (by decide),hregB 113 (by decide) (by decide)] at h
    exact store_record_frame c i hcH hcI hc (2*rounds d-j) (by omega) i _ _ _ _ h
  · rw [hreg 115 (by decide) (by decide),hreg 116 (by decide) (by decide),hreg 117 (by decide) (by decide)] at heA
    exact heA
  · intro k hk f hne₀ hne₁ x y u v hq
    have h : RecordRep d g a k f x y u v := by simpa [RecordRep,mv,haMem] using hq
    have h' := recFrame_record hEnter.2.1 (hne₀.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) hc hk _ _ _ _ h
    have h'' := recFrame_record hLeave.2.1 (hne₁.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) hc hk _ _ _ _ h'
    exact store_record_frame c i hcH hcI hc k hk f _ _ _ _ h''
end LCRFinalEdge
namespace LCRFinalEdge
open LCRFinal LCRExecAdvice LCRLayout LCRDriver LCRNative
theorem next_bank_words {d g j} (q : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g q) (hi : rv q 118=i.val)
    (hc : workspaceBase d g+8*M d g≤2^(32*g)) (hj : j<rounds d)
    (hstage : 2*rounds d<2^(32*g)) (hw : 2<2^(32*g)) :
    ∀ p, workspaceBase d g≤p → p<workspaceBase d g+2*M d g →
      (nextData j (rounds d) q).2 (BitVec.ofNat (32*g) p)=q.2 (BitVec.ofNat (32*g) p) := by
  let a := exec afterEdge q
  let b := enterData j a
  let c := leaveData (2*rounds d-j) b
  have haH := after_header q hr
  have haI : rv a 118=i.val := by unfold rv; rw [after_frame _ _ (by decide) (by decide)]; exact hi
  have haMem : a.2=q.2 := (afterEdge_values q (word_eq _ 1 hr.2.1)).2.2.2.2.2.2.2
  have hEnter := enter_record a j i haH haI hc (by omega) (by omega) hw
  have hbH : HeaderRep d g b := emit_header a haH j 16 111 16 112
  have hbI : rv b 118=i.val := by unfold rv; rw [hEnter.2.2 118 (by decide) (by decide)]; exact haI
  have hLeave := leave_record b (2*rounds d-j) i hbH hbI hc (by omega) (by omega) hw
  have hcH : HeaderRep d g c := emit_header b hbH _ 17 114 17 113
  have hcI : rv c 118=i.val := by unfold rv; rw [hLeave.2.2 118 (by decide) (by decide)]; exact hbI
  intro p hp hp'
  change (exec storeEdge c).2 _=_
  rw [store_bank_frame c i hcH hcI hc p hp']
  apply BitVec.toNat_inj.mp
  change mv c p=mv q p
  have hL := recAddr_lt_workspace (d:=d) (2*rounds d-j) (by omega) i
  have hE := recAddr_lt_workspace (d:=d) j (by omega) i
  rw [hLeave.2.1 p (by omega) (Or.inr (show recAddr d g (2*rounds d-j) i+3<p by omega)),
    hEnter.2.1 p (by omega) (Or.inr (show recAddr d g j i+3<p by omega))]
  unfold mv; rw [haMem]

theorem next_bank_rep {d g j} (hd : 0<d) (q : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g q) (hi : rv q 118=i.val)
    (hc : workspaceBase d g+8*M d g≤2^(32*g)) (hj : j<rounds d)
    (hstage : 2*rounds d<2^(32*g)) (hw : 2<2^(32*g))
    (pos : LCRGreedy.Ends (Fin (2^g))) (F : LCRAdvice.Family (D d g) g)
    (st : LCRGreedy.State (Fin (2^g)) (D d g)) (hrep : BankRep d g j q pos F st) :
    BankRep d g j (nextData j (rounds d) q) pos F st := by
  have hM := bank_count_bound (g:=g) hd (show j≤rounds d by omega)
  have hD : 0<D d g := by unfold D; positivity
  have hD4 : D d g≤D d g^4 := by simpa using Nat.pow_le_pow_right hD (by decide : 1≤4)
  have hM' : (2*totalBlocks d g j)*D d g≤M d g :=
    (Nat.mul_le_mul_left _ hD4).trans hM
  have haddr (side : Bool) (b : Fin (totalBlocks d g j)) (C x : Nat)
      (hx : x<C) (hC : (2*totalBlocks d g j)*C≤M d g) :
      (side.toNat*totalBlocks d g j+b.val)*C+x<M d g := by
    have hB : side.toNat*totalBlocks d g j+b.val<2*totalBlocks d g j := by
      have := b.isLt
      cases side <;> simp <;> omega
    have hh := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hB)
    rw [Nat.succ_mul] at hh
    omega
  constructor
  · intro side b c
    let p := workspaceBase d g+(side.toNat*totalBlocks d g j+b.val)*D d g+c.val
    have hp : p<workspaceBase d g+M d g := by
      have hh := haddr side b (D d g) c.val c.isLt hM'
      dsimp [p]; omega
    change ((nextData j (rounds d) q).2 (BitVec.ofNat (32*g) p)).toNat=_
    rw [next_bank_words q i hr hi hc hj hstage hw p (by dsimp [p]; omega) (by omega)]
    exact hrep.1 side b c
  · intro side b u k
    let p := workspaceBase d g+M d g+(side.toNat*totalBlocks d g j+b.val)*(D d g)^4+u.val
    have hp : p<workspaceBase d g+2*M d g := by
      have hh := haddr side b ((D d g)^4) u.val u.isLt hM
      dsimp [p]; omega
    change ((nextData j (rounds d) q).2 (BitVec.ofNat (32*g) p)).getLsbD k.val=_
    rw [next_bank_words q i hr hi hc hj hstage hw p (by dsimp [p]; omega) hp]
    exact hrep.2 side b u k

end LCRFinalEdge


namespace LCRFinalProof
open LCRGreedy
open scoped BigOperators
variable {E : Type} [DecidableEq E] [Fintype E] {D : Nat}

theorem run_append (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l m : List E) :
    run hd pos strings st (l++m) = run hd pos strings (run hd pos strings st l) m := by
  simp [run,List.foldl_append]

theorem tick_preserve (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (e f : E) (h : f≠e) :
    (tick hd pos strings st e).color f=st.color f ∧
    ∀ s,(tick hd pos strings st e).rank s f=st.rank s f := by
  unfold tick
  split <;> simp [advance,Function.update_of_ne h]

theorem run_preserve (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) (f : E) (h : f∉l) :
    (run hd pos strings st l).color f=st.color f ∧
    ∀ s,(run hd pos strings st l).rank s f=st.rank s f := by
  induction l generalizing st with
  | nil => simp [run]
  | cons e l ih =>
    have hh : f≠e ∧ f∉l := by simpa using h
    have hp := tick_preserve hd pos strings st e f hh.1
    have ht := ih (tick hd pos strings st e) hh.2
    exact ⟨ht.1.trans hp.1,fun s => (ht.2 s).trans (hp.2 s)⟩

def prefixState {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) (i : Nat) : State (Fin n) D :=
  run hd pos strings (initial hd) ((List.ofFn (fun e : Fin n => e)).take i)

theorem prefix_valid {n : Nat} (hd : 0<D) (pos : Ends (Fin n)) (hinj : ∀ s,Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (i : Nat) :
    Valid pos (prefixState hd pos strings i) ∧
    ∀ e : Fin n, e∈(prefixState hd pos strings i).done ↔ e.val < i := by
  let l := List.ofFn (fun e : Fin n => e)
  have hh : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  obtain ⟨he,hv,_⟩ := run_spec hd pos hinj strings (initial hd) (l.take i)
    (initial_valid hd pos) (hh.sublist (List.take_sublist i l)) (fun e he => by simp [initial])
  refine ⟨hv,?_⟩
  intro e
  change e∈(run hd pos strings (initial hd) (l.take i)).done ↔ _
  rw [he]
  simp only [initial,Finset.empty_union,List.mem_toFinset]
  constructor
  · intro hm
    obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hm
    have hk' : k<l.length := by rw [List.length_take] at hk; omega
    rw [List.getElem_take,show l[k]=⟨k,by simpa [l] using hk'⟩ by simp [l]] at hget
    have e' : k=e.val := congrArg Fin.val hget
    rw [List.length_take] at hk
    omega
  · intro hi
    have hk : e.val<(l.take i).length := by rw [List.length_take]; simp [l]; exact hi
    exact List.mem_iff_getElem.mpr ⟨e.val,hk,by simp [l]⟩

theorem prefix_succ {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) (i : Fin n) :
    prefixState hd pos strings (i.val+1)=tick hd pos strings (prefixState hd pos strings i.val) i := by
  unfold prefixState
  rw [List.take_succ_eq_append_getElem (by simp : i.val < (List.ofFn (fun e : Fin n => e)).length)]
  rw [run_append]
  simp [run]

theorem prefix_full {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) :
    prefixState hd pos strings n=run hd pos strings (initial hd) (List.ofFn (fun e : Fin n => e)) := by
  unfold prefixState
  rw [List.take_of_length_le (by simp)]

theorem prefix_color_rank_final {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) (i : Fin n) :
    (prefixState hd pos strings n).color i=(prefixState hd pos strings (i.val+1)).color i ∧
    ∀ s,(prefixState hd pos strings n).rank s i=(prefixState hd pos strings (i.val+1)).rank s i := by
  rw [prefix_full]
  let l := List.ofFn (fun e : Fin n => e)
  have hl : l=l.take (i.val+1)++l.drop (i.val+1) := (List.take_append_drop ..).symm
  have hn : i∉l.drop (i.val+1) := by
    intro hm
    obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_drop] at hget
    simp [l] at hget
    have hval := congrArg Fin.val hget
    simp at hval
    omega
  change (run hd pos strings (initial hd) l).color i=_ ∧
    ∀ s, (run hd pos strings (initial hd) l).rank s i=_
  rw [hl,run_append]
  exact run_preserve hd pos strings _ _ i hn

end LCRFinalProof
namespace LCRFinalProof
open LCRGreedy
open scoped BigOperators
variable {E : Type} [DecidableEq E] [Fintype E] {D B : Nat}

theorem filter_partition {A K : Type} [DecidableEq K] [Fintype K]
    (key : A → K) (flag : A → Bool) (l : List A) :
    (∑ k : K,(l.filter fun a => flag a && decide (key a=k)).length) = (l.filter flag).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : flag a=true
    · have hlen (k : K) :
          ((a::l).filter fun a => flag a && decide (key a=k)).length =
            (l.filter fun a => flag a && decide (key a=k)).length + if key a=k then 1 else 0 := by
          by_cases hk : key a=k <;> simp [List.filter_cons,h,hk]
      simp only [hlen,Finset.sum_add_distrib,ih]
      simp [List.filter_cons,h,eq_comm]
    · have hf : flag a=false := Bool.eq_false_iff.mpr h
      simp [List.filter_cons,hf,ih]

def eventKey (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (hb : ∀ s e,block D pos s e < B) (ev : State E D × E) : Bool × Fin B :=
  let side := chargeSide hd pos strings ev.1 ev.2
  (side,⟨block D pos side ev.2,hb side ev.2⟩)

theorem eventKey_eq (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (hb : ∀ s e,block D pos s e < B) (ev : State E D × E) (p : Bool × Fin B) :
    eventKey hd pos strings hb ev = p ↔ chargeSide hd pos strings ev.1 ev.2=p.1 ∧
      block D pos p.1 ev.2=p.2.val := by
  rcases p with ⟨s,b⟩
  unfold eventKey
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by simpa [h₁] using congrArg Fin.val h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,Fin.ext (by simpa [h₁] using h₂)⟩

theorem charged_sum (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (hb : ∀ s e,block D pos s e < B) (st : State E D) (l : List E) :
    (∑ p : Bool × Fin B,(chargedEvents hd pos strings st l p.1 p.2.val).length) =
      ((trace hd pos strings st l).filter (fun ev => isFallback hd pos strings ev.1 ev.2)).length := by
  rw [← filter_partition (eventKey hd pos strings hb) (fun ev => isFallback hd pos strings ev.1 ev.2)]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [chargedEvents,List.length_map]
  congr 1
  apply List.filter_congr
  intro ev he
  simp [eventKey_eq]

theorem aggregate_fallback (hd : 0<D) (pos : Ends E) (hinj : ∀ s,Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (good : GoodStrings D strings)
    (hb : ∀ s e,block D pos s e < B) (st : State E D) (l : List E)
    (hv : Valid pos st) (hn : l.Nodup) (hh : ∀ e∈l,e∉st.done) :
    D*((trace hd pos strings st l).filter (fun ev => isFallback hd pos strings ev.1 ev.2)).length
      ≤ 2*B*D^6 := by
  rw [← charged_sum hd pos strings hb st l,Finset.mul_sum]
  calc
    _ ≤ ∑ _p : Bool × Fin B,D^6 := Finset.sum_le_sum (fun p _ => chargedEvents_bound hd pos hinj strings good st l hv hn hh p.1 p.2.val)
    _ = _ := by simp [Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]

theorem aggregate_updates (hd : 0<D) (pos : Ends E) (hinj : ∀ s,Function.Injective (pos s))
    (strings : Fin (D^4) → List (Fin D)) (L : Nat) (hl : ∀ u,(strings u).length=L)
    (st : State E D) (l : List E) (hv : Valid pos st) (hn : l.Nodup) (hh : ∀ e∈l,e∉st.done)
    (hL : L≤16*D^2) :
    (∑ p : Bool × Fin B,updateCost hd pos strings p.1 p.2.val st l) ≤ 32*B*D^6 := by
  calc
    _ ≤ ∑ _p : Bool × Fin B,D^4*L := Finset.sum_le_sum (fun p _ => update_cost_bound hd pos hinj strings L hl p.1 p.2.val st l hv hn hh)
    _ = 2*B*(D^4*L) := by simp [Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    _ ≤ 2*B*(D^4*(16*D^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL)
    _ = _ := by ring

end LCRFinalProof
namespace LCRFinalProof
open LCRGreedy
open scoped BigOperators
variable {E : Type} [DecidableEq E] [Fintype E] {D B : Nat}

theorem trace_length (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) : (trace hd pos strings st l).length=l.length := by
  induction l generalizing st with
  | nil => rfl
  | cons e l ih => simp [trace,ih]

theorem trace_at (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) (i : Nat) (hi : i<l.length) :
    (trace hd pos strings st l)[i]'(by rw [trace_length]; exact hi) =
      (run hd pos strings st (l.take i),l[i]) := by
  induction l generalizing st i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (tick hd pos strings st e) i (by simpa using hi)

theorem trace_prefix {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) :
    trace hd pos strings (initial hd) (List.ofFn (fun e : Fin n => e)) =
      List.ofFn (fun e : Fin n => (prefixState hd pos strings e.val,e)) := by
  apply List.ext_getElem
  · simp [trace_length]
  · intro i hi hj
    rw [trace_at hd pos strings (initial hd) _ _ (by rwa [trace_length] at hi),List.getElem_ofFn]
    simp [prefixState]

def tickOcc (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (e : E) (s : Bool) (b : Nat) :=
  occurrenceCost strings (forbidden pos (tick hd pos strings st e) s b \ forbidden pos st s b)

theorem trace_occ_sum (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (l : List E) (s : Bool) (b : Nat) :
    ((trace hd pos strings st l).map (fun ev => tickOcc hd pos strings ev.1 ev.2 s b)).sum =
      updateCost hd pos strings s b st l := by
  induction l generalizing st with
  | nil => rfl
  | cons e l ih =>
    simp only [trace,List.map_cons,List.sum_cons,updateCost]
    rw [ih]; rfl

theorem prefix_occ_sum {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (strings : Fin (D^4) → List (Fin D)) (s : Bool) (b : Nat) :
    (∑ i : Fin n,tickOcc hd pos strings (prefixState hd pos strings i.val) i s b) =
      updateCost hd pos strings s b (initial hd) (List.ofFn (fun e : Fin n=>e)) := by
  rw [← trace_occ_sum,trace_prefix]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

end LCRFinalProof
namespace LCRFinalProof
open LCRGreedy
open scoped BigOperators
variable {E : Type} [DecidableEq E] [Fintype E] {D B : Nat}

theorem tickOcc_other (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (st : State E D) (e : E) (he : e∉st.done) (s : Bool) (b : Nat)
    (h : block D pos s e≠b) :
    tickOcc hd pos strings st e s b=0 := by
  unfold tickOcc tick
  split
  · rename_i c hc
    rw [forbidden_advance pos st e c he]
    simp [h,occurrenceCost]
  · simp [occurrenceCost]

theorem tickOcc_partition (hd : 0<D) (pos : Ends E) (strings : Fin (D^4) → List (Fin D))
    (hb : ∀ s e,block D pos s e<B) (st : State E D) (e : E) (he : e∉st.done) :
    (∑ p : Bool × Fin B,tickOcc hd pos strings st e p.1 p.2.val) =
      tickOcc hd pos strings st e false (block D pos false e) +
        tickOcc hd pos strings st e true (block D pos true e) := by
  rw [Fintype.sum_prod_type]
  have hsum (s : Bool) : (∑ b : Fin B,tickOcc hd pos strings st e s b.val) =
      tickOcc hd pos strings st e s (block D pos s e) := by
    let bb : Fin B := ⟨block D pos s e,hb s e⟩
    rw [Finset.sum_eq_single bb]
    · intro b hb' hne
      exact tickOcc_other hd pos strings st e he s b.val (fun h => hne (Fin.ext h.symm))
    · simp
  simp only [hsum]
  rw [Fintype.sum_bool]
  omega

theorem aggregate_prefix_updates {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (hinj : ∀ s,Function.Injective (pos s)) (strings : Fin (D^4) → List (Fin D))
    (L : Nat) (hl : ∀ u,(strings u).length=L) (hb : ∀ s e,block D pos s e<B)
    (hL : L≤16*D^2) :
    (∑ e : Fin n,(tickOcc hd pos strings (prefixState hd pos strings e.val) e false (block D pos false e) +
      tickOcc hd pos strings (prefixState hd pos strings e.val) e true (block D pos true e))) ≤ 32*B*D^6 := by
  have he (e : Fin n) : e∉(prefixState hd pos strings e.val).done :=
    fun h => Nat.lt_irrefl _ (((prefix_valid hd pos hinj strings _).2 e).mp h)
  simp_rw [← tickOcc_partition hd pos strings hb _ _ (he _)]
  rw [Finset.sum_comm]
  simp_rw [prefix_occ_sum]
  exact aggregate_updates hd pos hinj strings L hl (initial hd) (List.ofFn id)
    (initial_valid hd pos) (List.nodup_ofFn.mpr Function.injective_id) (by simp [initial]) hL

theorem filter_length_sum {A : Type} (flag : A → Bool) (l : List A) :
    (l.filter flag).length=(l.map fun e => if flag e then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : flag e <;> simp [h,ih,Nat.add_comm]

theorem aggregate_prefix_fallback {n : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (hinj : ∀ s,Function.Injective (pos s)) (strings : Fin (D^4) → List (Fin D))
    (good : GoodStrings D strings) (hb : ∀ s e,block D pos s e<B) :
    (∑ e : Fin n, (if isFallback hd pos strings (prefixState hd pos strings e.val) e then D else 0)) ≤ 2*B*D^6 := by
  have h := aggregate_fallback hd pos hinj strings good hb (initial hd) (List.ofFn id)
    (initial_valid hd pos) (List.nodup_ofFn.mpr Function.injective_id) (by simp [initial])
  change D*((trace hd pos strings (initial hd) (List.ofFn (fun e : Fin n => e))).filter _).length ≤ _ at h
  rw [trace_prefix,filter_length_sum,List.map_ofFn,List.sum_ofFn,Finset.mul_sum] at h
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans h
  simp

end LCRFinalProof
namespace LCRFinalProof
open LCRExecAdvice LCRGreedy
open scoped BigOperators

theorem block_work_exact (d g j : Nat) (hd : 0<d) (hj : j≤LCRLayout.rounds d) :
    totalBlocks d g j * (D d g)^6 = 4^j*2^g := by
  rw [totalBlocks_pow hd hj,D,← pow_mul,← pow_add,show (4:Nat)=2^2 by decide,←pow_mul,←pow_add]
  congr 1
  have hg := exp_ge (g:=g) hd hj
  have hh : h d g*(6*d)≤g := Nat.div_mul_le_self g (6*d)
  have hj' : j≤6*d := by unfold LCRLayout.rounds at hj; omega
  have hle := Nat.mul_le_mul_right (h d g) hj'
  rw [Nat.mul_comm (6*d)] at hle
  unfold kExp exp at *
  rw [Nat.mul_comm (h d g) 6]
  omega

theorem aggregate_native_cost {n D B : Nat} (hd : 0<D) (pos : Ends (Fin n))
    (hinj : ∀ s,Function.Injective (pos s)) (strings : Fin (D^4) → List (Fin D))
    (good : GoodStrings D strings) (hb : ∀ s e,block D pos s e<B)
    (L : Nat) (hl : ∀ u,(strings u).length=L) (hL : L≤16*D^2)
    (kc ku : Fin n → Nat)
    (hkc : ∀ e, kc e ≤ 1000*(1+if isFallback hd pos strings (prefixState hd pos strings e.val) e then D else 0))
    (hku : ∀ e, ku e ≤ 36+12*(tickOcc hd pos strings (prefixState hd pos strings e.val) e false (block D pos false e)+
      tickOcc hd pos strings (prefixState hd pos strings e.val) e true (block D pos true e))) :
    (∑ e : Fin n,(kc e+ku e)) ≤ 1036*n+2384*B*D^6 := by
  have hf := aggregate_prefix_fallback hd pos hinj strings good hb
  have hu := aggregate_prefix_updates hd pos hinj strings L hl hb hL
  rw [Finset.sum_add_distrib]
  have hc : (∑ e,kc e)≤1000*n+1000*(2*B*D^6) := by
    calc
      _ ≤ ∑ e : Fin n,1000*(1+if isFallback hd pos strings (prefixState hd pos strings e.val) e then D else 0) :=
        Finset.sum_le_sum (fun e _ => hkc e)
      _ = 1000*n+1000*(∑ e : Fin n, if isFallback hd pos strings (prefixState hd pos strings e.val) e then D else 0) := by
        simp only [Nat.mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum,Nat.cast_id,Nat.mul_one]
        ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _
  have hu' : (∑ e,ku e)≤36*n+12*(32*B*D^6) := by
    calc
      _ ≤ ∑ e : Fin n,(36+12*(tickOcc hd pos strings (prefixState hd pos strings e.val) e false (block D pos false e)+
          tickOcc hd pos strings (prefixState hd pos strings e.val) e true (block D pos true e))) :=
        Finset.sum_le_sum (fun e _ => hku e)
      _ = 36*n+12*(∑ e : Fin n,(tickOcc hd pos strings (prefixState hd pos strings e.val) e false (block D pos false e)+
          tickOcc hd pos strings (prefixState hd pos strings e.val) e true (block D pos true e))) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp [nsmul_eq_mul,Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
  calc
    _ ≤ (1000*n+1000*(2*B*D^6))+(36*n+12*(32*B*D^6)) := Nat.add_le_add hc hu'
    _ = _ := by ring

end LCRFinalProof

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal
abbrev Strings (d g : Nat) := Fin ((D d g)^4) → List (Fin (D d g))
def strings {d g} (F : LCRAdvice.Family (D d g) g) : Strings d g := fun u => List.ofFn (F u)
theorem Dpos (d g : Nat) : 0<D d g := by unfold D; positivity
def lev {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g) (j : Nat) :=
  LCRGlobal.levels (Dpos d g) π (strings F) j
def LevelRep {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g) (j : Nat) (s : Data g) :=
  ArrayRep d g s (fun i => (lev π F j false i).1.val) (fun i => (lev π F j false i).2.val)
    (fun i => (lev π F j true i).2.val)
def MixedRep {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g) (j k : Nat) (s : Data g) :=
  ArrayRep d g s (fun i => (lev π F (if i.val<k then j+1 else j) false i).1.val)
    (fun i => (lev π F (if i.val<k then j+1 else j) false i).2.val)
    (fun i => (lev π F (if i.val<k then j+1 else j) true i).2.val)
def TileRecord {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : Data g) (stage : Fin (2*rounds d+1)) (i : Fin (2^g)) :=
  let a := LCRGlobal.tileIn (r:=rounds d) (Dpos d g) π (strings F) stage i
  let b := LCRGlobal.tileOut (r:=rounds d) (Dpos d g) π (strings F) stage i
  RecordRep d g s stage.val i a.1.val a.2.val b.1.val b.2.val
def DoneRep {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (j k : Nat) (s : Data g) :=
  ∀ stage : Fin (2*rounds d+1), ∀ i : Fin (2^g),
    stage.val<j ∨ 2*rounds d-j<stage.val ∨
    ((stage.val=j ∨ stage.val=2*rounds d-j) ∧ i.val<k) → TileRecord π F s stage i
def PrefixRep {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (j k : Nat) (s : Data g) :=
  HeaderRep d g s ∧ AdviceRep d g F s ∧ RoundRep d g j s ∧ rv s 118=k ∧
  MixedRep π F j k s ∧ DoneRep π F j k s ∧
  BankRep d g j s (LCRGlobal.pad (D:=D d g) (lev π F j)) F
    (LCRFinalProof.prefixState (Dpos d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) (strings F) k)
end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal
def localCost {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (j : Nat) (i : Fin (2^g)) : Nat :=
  let pos := LCRGlobal.pad (D:=D d g) (lev π F j)
  let st := LCRFinalProof.prefixState (Dpos d g) pos (strings F) i.val
  2000*(1+(if LCRGreedy.isFallback (Dpos d g) pos (strings F) st i then D d g else 0)+
    LCRFinalProof.tickOcc (Dpos d g) pos (strings F) st i false (LCRGreedy.block (D d g) pos false i)+
    LCRFinalProof.tickOcc (Dpos d g) pos (strings F) st i true (LCRGreedy.block (D d g) pos true i))+
    (62+2*rounds d)
def StepSupplier : Prop :=
  ∀ {d g j : Nat}, 0<d → max (LCRBridge.minG d) 64≤g → j<rounds d →
  ∀ (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (i : Fin (2^g)) (s : Data g), PrefixRep π F j i.val s →
    ∃ k t, LCRCode.Eval (LCRDriver.roundBody j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode) s k t ∧
      k≤localCost π F j i ∧ PrefixRep π F j (i.val+1) t
def roundBound (d g j : Nat) :=
  8*M d g+20+(2000*(1+34*4^j)+64+2*rounds d)*2^g+2
def RoundSupplier : Prop :=
  ∀ {d g j : Nat}, 0<d → max (LCRBridge.minG d) 64≤g → j<rounds d →
  ∀ (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g) (s : Data g),
    LCRGreedy.GoodStrings (D d g) (strings F) → HeaderRep d g s → AdviceRep d g F s →
    LevelRep π F j s → DoneRep π F j 0 s →
    ∃ k t, LCRCode.Eval (LCRDriver.roundCode j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode) s k t ∧
      k≤roundBound d g j ∧ HeaderRep d g t ∧ AdviceRep d g F t ∧ LevelRep π F (j+1) t ∧
      DoneRep π F (j+1) 0 t
def DriverSupplier : Prop :=
  ∀ d : Nat, 0<d → ∃ C : Nat, 0<C ∧ ∀ g, max (LCRBridge.minG d) 64≤g →
    ∀ (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g),
      LCRGreedy.GoodStrings (D d g) (strings F) →
      ∃ k t, LCRCode.Eval (LCRDriver.driver (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode)
        (LCRFinalInit.start F π) k t ∧ k≤C*2^g ∧
        ∀ stage : Fin (2*rounds d+1),∀ i : Fin (2^g), TileRecord π F t stage i
end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode
open LCRGreedy

theorem pad_block_lt {d g j E} (ends : LCRGlobal.Ends E ((D d g)^j) (levelLength (D d g) (2^g) j))
    (s : Bool) (e : E) :
    LCRGreedy.block (D d g) (LCRGlobal.pad (D:=D d g) ends) s e<totalBlocks d g j := by
  rw [LCRGlobal.pad_block (Dpos d g)]
  have hp := (ends s e).1.isLt
  have hb := (LCRLayout.block (Dpos d g) (ends s e).2).isLt
  have hm := Nat.mul_le_mul_right (K (D d g) (levelLength (D d g) (2^g) j)) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at hm
  unfold totalBlocks
  omega

theorem capacity_numbers {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j≤rounds d) :
    2*rounds d<2^(32*g) ∧ 2<2^(32*g) ∧ 2^g<2^(32*g) ∧
    6*h d g<32*g ∧ 2*h d g<32*g ∧ 2*h d g<2^(32*g) ∧ 2^(4*h d g)<2^(32*g) ∧
    totalBlocks d g j<2^(32*g) := by
  have hc := capacity_bound hd hg
  have hm := M_lower d g
  have hp : 0<M d g := by unfold M; positivity
  have hn := LCRAdvice.succ_le_two_pow g
  have hs := (max_le_iff.mp (max_le_iff.mp hg).1).2
  have h64 := (max_le_iff.mp hg).2
  have hh : h d g≤g := Nat.div_le_self _ _
  have h4 : 2^(4*h d g)<2^(32*g) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB := bank_counter_bound (g:=g) hd hj
  have hD := Dpos d g
  have htot : totalBlocks d g j≤M d g := by
    calc
      _ ≤ 2*totalBlocks d g j := by omega
      _ ≤ 2*totalBlocks d g j*D d g := Nat.le_mul_of_pos_right _ hD
      _ ≤ _ := hB
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,h4,by omega⟩

theorem before_mem {w} (s : LCRDriver.Data w) : (beforeData s).2=s.2 := by
  simp [beforeData,exec,loadEdge,beforeEdge,prim,Prim.eval]

theorem before_header {d g} (s : LCRFinal.Data g) (H : HeaderRep d g s) :
    HeaderRep d g (beforeData s) := by
  apply LCRFinalInit.header_congr H
  intro x hx
  have h : x≠16 ∧ x≠17 ∧ x≠18 ∧ x≠122 ∧ (x.val<96 ∨ 98<x.val) ∧ (x.val<101 ∨ 107<x.val) := by
    rcases hx with h|⟨p,hp,rfl⟩
    · exact (by decide : ∀ x∈([0,1,30,119,120,121] : List (Fin 128)),x≠16 ∧ x≠17 ∧ x≠18 ∧ x≠122 ∧ (x.val<96 ∨ 98<x.val) ∧ (x.val<101 ∨ 107<x.val)) x h
    · exact (by decide : ∀ p∈headerMap,p.1≠16 ∧ p.1≠17 ∧ p.1≠18 ∧ p.1≠122 ∧ (p.1.val<96 ∨ 98<p.1.val) ∧ (p.1.val<101 ∨ 107<p.1.val)) p hp
  exact before_local_frame s x h.2.2.2.2.1 h.2.2.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2.2.2

theorem before_round {d g j} (s : LCRFinal.Data g) (Q : RoundRep d g j s) :
    RoundRep d g j (beforeData s) := by
  rcases Q with ⟨h5,h99,h100,h110⟩
  constructor
  · unfold rv; rw [before_local_frame _ 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5
  constructor
  · unfold rv; rw [before_local_frame _ 99 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h99
  constructor
  · unfold rv; rw [before_local_frame _ 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h100
  · unfold rv; rw [before_local_frame _ 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h110

theorem before_bank {d g j} (s : LCRFinal.Data g) (pos : Ends (Fin (2^g))) (F : LCRAdvice.Family (D d g) g)
    (st : State (Fin (2^g)) (D d g)) (B : BankRep d g j s pos F st) :
    BankRep d g j (beforeData s) pos F st := by
  simpa [BankRep,mv,before_mem] using B

theorem next_round {d g j} (s : LCRFinal.Data g) (Q : RoundRep d g j s) :
    RoundRep d g j (nextData j (rounds d) s) := by
  have hreg (r : Fin 128) (hr : r=5 ∨ r=99 ∨ r=100 ∨ r=110) :
      (nextData j (rounds d) s).1 r=s.1 r := by
    rcases hr with h|h|h|h <;> subst r <;>
      simp [nextData,leaveData,enterData,outputData,emitData,fillData,addData,storeData,regWrite,exec,
        afterEdge,storeEdge,prim,primLit,Prim.eval]
  rcases Q with ⟨h5,h99,h100,h110⟩
  exact ⟨by unfold rv; rw [hreg 5 (by decide)]; exact h5,
    by unfold rv; rw [hreg 99 (by decide)]; exact h99,
    by unfold rv; rw [hreg 100 (by decide)]; exact h100,
    by unfold rv; rw [hreg 110 (by decide)]; exact h110⟩
end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem length_fit {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j≤rounds d) :
    D d g^j<2^(32*g) ∧ levelLength (D d g) (2^g) j<2^(32*g) ∧ D d g*C (D d g)<2^(32*g) := by
  have hD := Dpos d g
  have hm := (initial_bounds d g hd).1
  change D d g^rounds d*B (D d g)≤2^g at hm
  have ht := total_upper hD (rounds d) j hj hm
  have hl := length_lower hD (rounds d) j hj hm
  have hn : 0<levelLength (D d g) (2^g) j := (by have h := B_pos hD; positivity : 0<D d g^(rounds d-j)*B (D d g)).trans_le hl
  have hp : 0<D d g^j := by positivity
  have h8 : (8:Nat)^j≤8^rounds d := Nat.pow_le_pow_right (by decide) hj
  have hM : 8^rounds d*2^g≤M d g := by
    unfold M
    rw [show (8:Nat)=2^3 by decide,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbig := ht.trans ((Nat.mul_le_mul_right _ h8).trans hM)
  have hc := capacity_bound hd hg
  have hMp : 0<M d g := by unfold M; positivity
  have hMc : M d g<2^(32*g) := by omega
  have hB := D6_le d g hd
  have hlow := M_lower d g
  exact ⟨(Nat.le_mul_of_pos_right _ hn).trans_lt (hbig.trans_lt hMc),
    (Nat.le_mul_of_pos_left _ hp).trans_lt (hbig.trans_lt hMc),
    by rw [DC_eq]; change 4*D d g^6<_; omega⟩

theorem roundState_final {d g j} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g) :
    LCRFinalProof.prefixState (Dpos d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) (strings F) (2^g) =
      LCRGlobal.roundState (Dpos d g) (lev π F j) (strings F) := by
  rw [prefix_full]; rfl

theorem mixed_at {d g j k} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (H : MixedRep π F j k s) (i : Fin (2^g)) (hi : ¬i.val<k) :
    mv s (workspaceBase d g+2*M d g+i.val)=(lev π F j false i).1.val ∧
    mv s (workspaceBase d g+3*M d g+i.val)=(lev π F j false i).2.val ∧
    mv s (workspaceBase d g+4*M d g+i.val)=(lev π F j true i).2.val := by
  have he : (if i.val < k then j+1 else j)=j := if_neg hi
  have hh := H i
  exact ⟨hh.1.trans (congrArg (fun l => (lev π F l false i).1.val) he),
    hh.2.1.trans (congrArg (fun l => (lev π F l false i).2.val) he),
    hh.2.2.trans (congrArg (fun l => (lev π F l true i).2.val) he)⟩

theorem mixed_update {d g j} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (i : Fin (2^g))
    (H : ArrayRep d g s
      (Function.update (fun e => (lev π F (if e.val < i.val then j+1 else j) false e).1.val) i (lev π F (j+1) false i).1.val)
      (Function.update (fun e => (lev π F (if e.val < i.val then j+1 else j) false e).2.val) i (lev π F (j+1) false i).2.val)
      (Function.update (fun e => (lev π F (if e.val < i.val then j+1 else j) true e).2.val) i (lev π F (j+1) true i).2.val)) :
    MixedRep π F j (i.val+1) s := by
  intro e
  by_cases he : e=i
  · subst e
    have hi : (if i.val < i.val+1 then j+1 else j)=j+1 := if_pos (by omega)
    have hh := H i
    simp only [Function.update_self] at hh
    exact ⟨hh.1.trans (congrArg (fun l => (lev π F l false i).1.val) hi.symm),
      hh.2.1.trans (congrArg (fun l => (lev π F l false i).2.val) hi.symm),
      hh.2.2.trans (congrArg (fun l => (lev π F l true i).2.val) hi.symm)⟩
  · have hn : (e.val < i.val+1)=(e.val < i.val) := by
      apply propext
      have hn : e.val≠i.val := fun h => he (Fin.ext h)
      omega
    have hh := H e
    simp only [Function.update_of_ne he] at hh
    have hif : (if e.val < i.val then j+1 else j)=(if e.val < i.val+1 then j+1 else j) := by
      by_cases hx : e.val < i.val
      · rw [if_pos hx,if_pos (by omega)]
      · rw [if_neg hx,if_neg (by have hne : e.val≠i.val := fun h => he (Fin.ext h); omega)]
    exact ⟨hh.1.trans (congrArg (fun l => (lev π F l false e).1.val) hif),
      hh.2.1.trans (congrArg (fun l => (lev π F l false e).2.val) hif),
      hh.2.2.trans (congrArg (fun l => (lev π F l true e).2.val) hif)⟩

theorem frame_array {d g} {a b : LCRFinal.Data g} (H : FrameOutsideBanksBounded d g a b)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (pref left right : Fin (2^g) → Nat) (h : ArrayRep d g a pref left right) :
    ArrayRep d g b pref left right := by
  intro i
  have hf (l : Nat) (hl : 2≤l) (hu : l≤4) :
      mv b (arrAddr d g l i)=mv a (arrAddr d g l i) := by
    apply H _ (arr_bound hc i l hu)
    right
    have : 2*M d g≤l*M d g := Nat.mul_le_mul_right _ hl
    have := Nat.mul_le_mul_right (M d g) hl
    omega
  exact ⟨(hf 2 (by decide) (by decide)).trans (h i).1,
    (hf 3 (by decide) (by decide)).trans (h i).2.1,
    (hf 4 (by decide) (by decide)).trans (h i).2.2⟩

theorem frame_record {d g} {a b : LCRFinal.Data g} (H : FrameOutsideBanksBounded d g a b)
    (hc : workspaceBase d g+8*M d g≤2^(32*g))
    (k : Nat) (hk : k≤2*rounds d) (f : Fin (2^g)) (x y u v : Nat)
    (h : RecordRep d g a k f x y u v) : RecordRep d g b k f x y u v := by
  have hp := recAddr_lt_workspace (d:=d) k hk f
  have hfit := output_fit hc k hk f
  have hf (t : Nat) (ht : t≤3) : mv b (recAddr d g k f+t)=mv a (recAddr d g k f+t) :=
    H _ (by omega) (Or.inl (by omega))
  have hf0 := hf 0 (by decide)
  rw [Nat.add_zero] at hf0
  exact ⟨hf0.trans h.1,(hf 1 (by decide)).trans h.2.1,(hf 2 (by decide)).trans h.2.2.1,(hf 3 (by decide)).trans h.2.2.2⟩

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem before_rep {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j≤rounds d)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (i : Fin (2^g)) (s : LCRFinal.Data g) (H : PrefixRep π F j i.val s) :
    let ends := lev π F j
    let p := beforeData s
    rv p 16=block (D d g) (LCRGlobal.pad (D:=D d g) ends) false i ∧
    rv p 17=block (D d g) (LCRGlobal.pad (D:=D d g) ends) true i ∧
    rv p 18=(residue (D d g) (Dpos d g) (LCRGlobal.pad (D:=D d g) ends) i).val ∧
    rv p 96=(ends false i).1.val ∧ rv p 97=(ends false i).2.val ∧ rv p 98=(ends true i).2.val ∧
    rv p 102=(ends false i).2.val/B (D d g) ∧ rv p 103=(ends true i).2.val/B (D d g) ∧
    rv p 118=i.val := by
  let ends := lev π F j
  let a := exec loadEdge s
  let p := beforeData s
  obtain ⟨HH,HA,HQ,HI,HM,HR,HB⟩ := H
  have hc := capacity_bound hd hg
  have hnums := capacity_numbers hd hg hj
  have hi : ¬i.val < i.val := Nat.lt_irrefl _
  have hv := before_inputs s HH hc _ _ _ HM i HI HQ
  have hcur : (if i.val < i.val then j+1 else j)=j := if_neg hi
  have hP : rv a 96=(ends false i).1.val := hv.1.trans (congrArg (fun l => (lev π F l false i).1.val) hcur)
  have hL : rv a 97=(ends false i).2.val := hv.2.1.trans (congrArg (fun l => (lev π F l false i).2.val) hcur)
  have hR : rv a 98=(ends true i).2.val := hv.2.2.1.trans (congrArg (fun l => (lev π F l true i).2.val) hcur)
  have hp : (ends false i).1=(ends true i).1 := LCRGlobal.levels_prefix (Dpos d g) π (strings F) j i
  have hFit (side : Bool) : (ends side i).1.val*2^kExp d g j+(ends side i).2.val/2^(6*h d g)<2^(32*g) := by
    have he := pad_block_lt ends side i
    rw [LCRGlobal.pad_block (Dpos d g)] at he
    change (ends side i).1.val*K (D d g) (levelLength (D d g) (2^g) j)+(ends side i).2.val/B (D d g)<_ at he
    rw [level_K_pow hd hj,B_pow] at he
    exact he.trans hnums.2.2.2.2.2.2.2
  have hFitR : (ends false i).1.val*2^kExp d g j+(ends true i).2.val/2^(6*h d g)<2^(32*g) := by
    rw [hp]; exact hFit true
  have hh := before_pad hd hj ends i hp a hv.2.2.2.2.2.2 hP hL hR
    hv.2.2.2.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 (hFit false) hFitR
    hnums.2.2.2.2.1 hnums.2.2.2.2.2.1 hnums.2.2.2.2.2.2.1
  refine ⟨hh.1,hh.2.1,hh.2.2.1,?_,?_,?_,?_,?_,?_⟩
  · unfold rv; change ((exec beforeEdge a).1 96).toNat = _
    rw [before_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hP
  · unfold rv; change ((exec beforeEdge a).1 97).toNat = _
    rw [before_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hL
  · unfold rv; change ((exec beforeEdge a).1 98).toNat = _
    rw [before_frame _ _ (by decide) (by decide) (by decide) (by decide)]; exact hR
  · exact hh.2.2.2.1
  · exact hh.2.2.2.2
  · unfold rv; rw [before_local_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact HI

end LCRFinish
namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem exact_tick {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j<rounds d)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (i : Fin (2^g)) (s : LCRFinal.Data g) (H : PrefixRep π F j i.val s) :
    let ends := lev π F j
    let st := LCRGlobal.roundState (Dpos d g) ends (strings F)
    let pos := LCRGlobal.pad (D:=D d g) ends
    ∃ (kc ku : Nat) (chosen q : LCRFinal.Data g),
      Eval LCRChoose.chooseCode (beforeData s) kc chosen ∧ Eval LCRUpdate.updateCode chosen ku q ∧
      kc+ku+(62+2*rounds d)≤localCost π F j i ∧
      HeaderRep d g q ∧ AdviceRep d g F q ∧ RoundRep d g j q ∧ rv q 118=i.val ∧
      BankRep d g j q pos F (prefixState (Dpos d g) pos (strings F) (i.val+1)) ∧
      FrameOutsideBanksBounded d g s q ∧
      rv q 16=block (D d g) pos false i ∧ rv q 17=block (D d g) pos true i ∧
      rv q 96=(ends false i).1.val ∧ rv q 97=(ends false i).2.val ∧ rv q 98=(ends true i).2.val ∧
      rv q 102=(ends false i).2.val/B (D d g) ∧ rv q 103=(ends true i).2.val/B (D d g) ∧
      rv q 19=(st.color i).val ∧ rv q 20=st.rank false i ∧ rv q 21=st.rank true i := by
  let ends := lev π F j
  let st := LCRGlobal.roundState (Dpos d g) ends (strings F)
  let pos := LCRGlobal.pad (D:=D d g) ends
  let pre := prefixState (Dpos d g) pos (strings F) i.val
  let p := beforeData s
  have hb := before_rep hd hg (by omega : j≤rounds d) π F i s H
  obtain ⟨HH,HA,HQ,HI,HM,HR,HB⟩ := H
  have hH := before_header s HH
  have hA : AdviceRep d g F p := by intro k hk; unfold mv; rw [before_mem]; exact HA k hk
  have hQ := before_round s HQ
  have hB := before_bank s pos F pre HB
  have hinj := LCRGlobal.pad_inj (Dpos d g) ends
  have hv := prefix_valid (Dpos d g) pos hinj (strings F) i.val
  have he : i∉pre.done := fun hi => Nat.lt_irrefl _ ((hv.2 i).mp hi)
  let bl : Fin (totalBlocks d g j) := ⟨block (D d g) pos false i,pad_block_lt ends false i⟩
  let br : Fin (totalBlocks d g j) := ⟨block (D d g) pos true i,pad_block_lt ends true i⟩
  obtain ⟨k,q,c,hEval,hCost,hChosen,h19,h20,h21,hBank,hHeader,hAdvice,hRound,hFrame,hkeep⟩ :=
    tick_supply hd hg (by omega) p pos F pre i hH hA hQ hB hinj bl br rfl rfl hb.1 hb.2.1 hb.2.2.1 hv.1 he
  have hChosen' : maskedChoice pos pre i (strings F (residue (D d g) (Dpos d g) pos i))=some c := hChosen
  have ht : tick (Dpos d g) pos (strings F) pre i=advance pos pre i c := by unfold tick; rw [hChosen']
  have hf := prefix_color_rank_final (Dpos d g) pos (strings F) i
  rw [roundState_final π F,prefix_succ,ht] at hf
  have hf19 : (st.color i).val=c.val := by rw [hf.1]; simp [advance]
  have hf20 : st.rank false i=count pos pre false bl.val c := by rw [hf.2 false]; simp [advance,bl]
  have hf21 : st.rank true i=count pos pre true br.val c := by rw [hf.2 true]; simp [advance,br]
  have hreg (r : Fin 128) (hr : r.val < 19∨(21 < r.val∧r.val < 32)∨95 < r.val) : rv q r=rv p r :=
    congrArg BitVec.toNat (hkeep r hr)
  have hframe : FrameOutsideBanksBounded d g s q := by
    intro a ha hh
    exact (hFrame a ha hh).trans (by unfold mv; rw [before_mem])
  have hbound : k+(62+2*rounds d)≤localCost π F j i := by
    unfold localCost
    dsimp only
    change k+(62+2*rounds d)≤2000*(1+(if isFallback (Dpos d g) pos (strings F) pre i then D d g else 0)+
      tickOcc (Dpos d g) pos (strings F) pre i false bl.val+
      tickOcc (Dpos d g) pos (strings F) pre i true br.val)+(62+2*rounds d)
    have hleft : tickOcc (Dpos d g) pos (strings F) pre i false bl.val =
      occurrenceCost (strings F) (forbidden pos (advance pos pre i c) false bl.val \ forbidden pos pre false bl.val) :=
        congrArg (fun st => occurrenceCost (strings F) (forbidden pos st false bl.val \ forbidden pos pre false bl.val)) ht
    have hright : tickOcc (Dpos d g) pos (strings F) pre i true br.val =
      occurrenceCost (strings F) (forbidden pos (advance pos pre i c) true br.val \ forbidden pos pre true br.val) :=
        congrArg (fun st => occurrenceCost (strings F) (forbidden pos st true br.val \ forbidden pos pre true br.val)) ht
    have hfallback : (if isFallback (Dpos d g) pos (strings F) pre i then D d g else 0) =
      (if ((strings F (residue (D d g) (Dpos d g) pos i)).find? (available pos pre i))=none then D d g else 0) := by
        unfold isFallback
        cases (strings F (residue (D d g) (Dpos d g) pos i)).find? (available pos pre i) <;> rfl
    rw [hleft,hright,hfallback]
    exact Nat.add_le_add_right hCost _
  cases hEval with
  | seq hchoose hupdate =>
    refine ⟨_,_,_,q,hchoose,hupdate,hbound,hHeader,hAdvice,hRound,?_,?_,hframe,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (hreg 118 (by decide)).trans hb.2.2.2.2.2.2.2.2
    · rw [prefix_succ]; exact hBank
    · exact (hreg 16 (by decide)).trans hb.1
    · exact (hreg 17 (by decide)).trans hb.2.1
    · exact (hreg 96 (by decide)).trans hb.2.2.2.1
    · exact (hreg 97 (by decide)).trans hb.2.2.2.2.1
    · exact (hreg 98 (by decide)).trans hb.2.2.2.2.2.1
    · exact (hreg 102 (by decide)).trans hb.2.2.2.2.2.2.1
    · exact (hreg 103 (by decide)).trans hb.2.2.2.2.2.2.2.1
    · exact h19.trans hf19.symm
    · exact h20.trans hf20.symm
    · exact h21.trans hf21.symm
end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem after_exact {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g) (hj : j<rounds d)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (i : Fin (2^g)) (q : LCRFinal.Data g)
    (H : HeaderRep d g q) (Q : RoundRep d g j q)
    (h96 : rv q 96=(lev π F j false i).1.val) (h97 : rv q 97=(lev π F j false i).2.val)
    (h98 : rv q 98=(lev π F j true i).2.val)
    (h102 : rv q 102=(lev π F j false i).2.val/B (D d g))
    (h103 : rv q 103=(lev π F j true i).2.val/B (D d g))
    (h19 : rv q 19=((LCRGlobal.roundState (Dpos d g) (lev π F j) (strings F)).color i).val)
    (h20 : rv q 20=(LCRGlobal.roundState (Dpos d g) (lev π F j) (strings F)).rank false i)
    (h21 : rv q 21=(LCRGlobal.roundState (Dpos d g) (lev π F j) (strings F)).rank true i) :
    let a := exec afterEdge q
    rv a 111=(LCRGlobal.incomingTile (Dpos d g) π (strings F) j false i).2.val ∧
    rv a 113=(LCRGlobal.incomingTile (Dpos d g) π (strings F) j true i).2.val ∧
    rv a 112=(LCRGlobal.outgoingTile (Dpos d g) π (strings F) j false i).2.val ∧
    rv a 114=(LCRGlobal.outgoingTile (Dpos d g) π (strings F) j true i).2.val ∧
    rv a 115=(lev π F (j+1) false i).1.val ∧
    rv a 116=(lev π F (j+1) false i).2.val ∧
    rv a 117=(lev π F (j+1) true i).2.val := by
  let ends := lev π F j
  let st := LCRGlobal.roundState (Dpos d g) ends (strings F)
  have hv := (LCRGlobal.roundValid (Dpos d g) ends (strings F)).2
  have ha := (LCRGlobal.roundValid (Dpos d g) ends (strings F)).1
  have hp : (ends false i).1=(ends true i).1 := LCRGlobal.levels_prefix (Dpos d g) π (strings F) j i
  have hnums := capacity_numbers hd hg (by omega : j≤rounds d)
  have hfit := length_fit hd hg (by omega : j≤rounds d)
  have hfit' := length_fit hd hg (by omega : j+1≤rounds d)
  have hcL (s : Bool) : (st.color i).val*C (D d g)+st.rank s i<2^(32*g) := by
    rw [← (outCoord_values (Dpos d g) ends st hv ha s i).2.2]
    exact (LCRGlobal.encodeOut (D d g) _ _ (LCRGlobal.outCoord (Dpos d g) ends st hv ha s i)).2.isLt.trans hfit.2.2
  have hP : (ends false i).1.val*D d g+(st.color i).val<2^(32*g) := by
    rw [← (stepEnds_values (Dpos d g) ends st hv ha false i).1]
    exact (LCRGlobal.stepEnds (Dpos d g) ends st hv ha false i).1.isLt.trans (by rw [←pow_succ]; exact hfit'.1)
  have hb (s : Bool) : ((ends s i).2.val/B (D d g))*C (D d g)+st.rank s i<2^(32*g) := by
    rw [← (stepEnds_values (Dpos d g) ends st hv ha s i).2]
    exact (LCRGlobal.stepEnds (Dpos d g) ends st hv ha s i).2.isLt.trans hfit'.2.1
  have he := after_coordinates hd (by omega) ends st hv ha i hp q
    (word_eq _ 1 H.2.1) h96 h97 h98 h102 h103 h19 h20 h21
    (header_read H 2 0 (by decide)) Q.2.1 Q.2.2.2 hnums.2.2.2.1 (hcL false) (hcL true) hP (hb false) (hb true)
  exact he

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem outer_values {D n r} (s : Fin (2*r+1)) (hs : stageLevel r s≠r)
    (x : LCRGlobal.Outer D n (stageLevel r s)) :
    (LCRGlobal.outerAt D n r s hs x).1.val=
      x.1.1.val*K D (levelLength D n (stageLevel r s))+x.1.2.val ∧
    (LCRGlobal.outerAt D n r s hs x).2.val=x.2.val := by
  constructor
  · change (finProdFinEquiv x.1).val=_
    rw [finProdFinEquiv_apply_val]
    ring
  · rfl

theorem incoming_group {d g j} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (side : Bool) (i : Fin (2^g)) :
    let x := LCRGlobal.incomingTile (Dpos d g) π (strings F) j side i
    x.1.1.val*K (D d g) (levelLength (D d g) (2^g) j)+x.1.2.val =
      block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) side i := by
  rw [LCRGlobal.pad_block (Dpos d g)]
  rfl

theorem outgoing_group {d g j} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (side : Bool) (i : Fin (2^g)) :
    let x := LCRGlobal.outgoingTile (Dpos d g) π (strings F) j side i
    x.1.1.val*K (D d g) (levelLength (D d g) (2^g) j)+x.1.2.val =
      block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) side i := by
  have he := LCRGlobal.tile_samegroup (Dpos d g) π (strings F) j side i
  have hh := incoming_group (j:=j) π F side i
  dsimp only at hh ⊢
  rw [he] at hh
  exact hh

theorem enter_tile_record {d g j} (hj : j<rounds d) (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (i : Fin (2^g))
    (h : RecordRep d g s j i
      (block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) false i)
      (LCRGlobal.incomingTile (Dpos d g) π (strings F) j false i).2.val
      (block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) false i)
      (LCRGlobal.outgoingTile (Dpos d g) π (strings F) j false i).2.val) :
    TileRecord π F s ⟨j,by omega⟩ i := by
  let t : Fin (2*rounds d+1) := ⟨j,by omega⟩
  have hl : stageLevel (rounds d) t=j := by unfold stageLevel; dsimp [t]; omega
  have hn : stageLevel (rounds d) t≠rounds d := by omega
  change RecordRep d g s t.val i _ _ _ _
  unfold LCRGlobal.tileIn LCRGlobal.tileOut
  rw [dif_neg hn,dif_neg hn,if_pos (show t.val<rounds d from hj),if_pos (show t.val<rounds d from hj)]
  have ha := outer_values t hn (LCRGlobal.incomingTile (Dpos d g) π (strings F) _ false i)
  have hb := outer_values t hn (LCRGlobal.outgoingTile (Dpos d g) π (strings F) _ false i)
  have hA := incoming_group (j:=stageLevel (rounds d) t) π F false i
  have hB := outgoing_group (j:=stageLevel (rounds d) t) π F false i
  change RecordRep d g s t.val i (LCRGlobal.outerAt _ _ _ _ hn _).1.val (LCRGlobal.outerAt _ _ _ _ hn _).2.val
    (LCRGlobal.outerAt _ _ _ _ hn _).1.val (LCRGlobal.outerAt _ _ _ _ hn _).2.val
  rw [ha.1,ha.2,hb.1,hb.2,hA,hB]
  have hg := congrArg (fun l => block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F l)) false i) hl
  have hi := congrArg (fun l => (LCRGlobal.incomingTile (Dpos d g) π (strings F) l false i).2.val) hl
  have ho := congrArg (fun l => (LCRGlobal.outgoingTile (Dpos d g) π (strings F) l false i).2.val) hl
  rw [hg,hi,ho]; exact h

theorem leave_tile_record {d g j} (hj : j<rounds d) (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (i : Fin (2^g))
    (h : RecordRep d g s (2*rounds d-j) i
      (block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) true i)
      (LCRGlobal.outgoingTile (Dpos d g) π (strings F) j true i).2.val
      (block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) true i)
      (LCRGlobal.incomingTile (Dpos d g) π (strings F) j true i).2.val) :
    TileRecord π F s ⟨2*rounds d-j,by omega⟩ i := by
  let t : Fin (2*rounds d+1) := ⟨2*rounds d-j,by omega⟩
  have hl : stageLevel (rounds d) t=j := by unfold stageLevel; dsimp [t]; omega
  have hn : stageLevel (rounds d) t≠rounds d := by omega
  have hnot : ¬t.val<rounds d := by dsimp [t]; omega
  change RecordRep d g s t.val i _ _ _ _
  unfold LCRGlobal.tileIn LCRGlobal.tileOut
  rw [dif_neg hn,dif_neg hn,if_neg hnot,if_neg hnot]
  have ha := outer_values t hn (LCRGlobal.outgoingTile (Dpos d g) π (strings F) _ true i)
  have hb := outer_values t hn (LCRGlobal.incomingTile (Dpos d g) π (strings F) _ true i)
  have hA := outgoing_group (j:=stageLevel (rounds d) t) π F true i
  have hB := incoming_group (j:=stageLevel (rounds d) t) π F true i
  change RecordRep d g s t.val i (LCRGlobal.outerAt _ _ _ _ hn _).1.val (LCRGlobal.outerAt _ _ _ _ hn _).2.val
    (LCRGlobal.outerAt _ _ _ _ hn _).1.val (LCRGlobal.outerAt _ _ _ _ hn _).2.val
  rw [ha.1,ha.2,hb.1,hb.2,hA,hB]
  have hg := congrArg (fun l => block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F l)) true i) hl
  have hi := congrArg (fun l => (LCRGlobal.incomingTile (Dpos d g) π (strings F) l true i).2.val) hl
  have ho := congrArg (fun l => (LCRGlobal.outgoingTile (Dpos d g) π (strings F) l true i).2.val) hl
  rw [hg,hi,ho]; exact h

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

theorem next_advice {d g j} (q : LCRFinal.Data g) (i : Fin (2^g))
    (hr : HeaderRep d g q) (hi : rv q 118=i.val)
    (hc : workspaceBase d g+8*M d g≤2^(32*g)) (hj : j<rounds d)
    (hstage : 2*rounds d<2^(32*g)) (hw : 2<2^(32*g))
    (F : LCRAdvice.Family (D d g) g) (hA : AdviceRep d g F q) :
    AdviceRep d g F (nextData j (rounds d) q) := by
  let a := exec afterEdge q
  let b := enterData j a
  let c := leaveData (2*rounds d-j) b
  have haH := after_header q hr
  have haI : rv a 118=i.val := by unfold rv; rw [after_frame _ _ (by decide) (by decide)]; exact hi
  have haMem : a.2=q.2 := (afterEdge_values q (word_eq _ 1 hr.2.1)).2.2.2.2.2.2.2
  have hEnter := enter_record a j i haH haI hc (by omega) (by omega) hw
  have hbH : HeaderRep d g b := emit_header a haH j 16 111 16 112
  have hbI : rv b 118=i.val := by unfold rv; rw [hEnter.2.2 118 (by decide) (by decide)]; exact haI
  have hLeave := leave_record b (2*rounds d-j) i hbH hbI hc (by omega) (by omega) hw
  have hcH : HeaderRep d g c := emit_header b hbH _ 17 114 17 113
  have hcI : rv c 118=i.val := by unfold rv; rw [hLeave.2.2 118 (by decide) (by decide)]; exact hbI
  intro k hk
  let p := adviceBase g+k
  have hp : p<outputBase d g := by unfold p outputBase; omega
  have hp' : p<workspaceBase d g := by unfold workspaceBase; omega
  change mv (exec storeEdge c) p=_
  have hmem : mv (exec storeEdge c) p=mv c p := by unfold mv; rw [store_bank_frame c i hcH hcI hc p (by omega)]
  rw [hmem,hLeave.2.1 p (by omega) (Or.inl (by omega)),hEnter.2.1 p (by omega) (Or.inl (by omega))]
  unfold mv
  rw [haMem]
  exact hA k hk

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRDriver LCRFinalEdge LCRFinalProof LCRFinalTick
open LCRCode LCRGreedy

set_option maxHeartbeats 2000000 in
theorem stepSupplier : StepSupplier := by
  intro d g j hd hg hj π F i s H
  have hcap := capacity_bound hd hg
  have hnums := capacity_numbers hd hg (by omega : j≤rounds d)
  have hiFit : i.val+1<2^(32*g) := (Nat.succ_le_of_lt i.isLt).trans_lt hnums.2.2.1
  obtain ⟨kc,ku,chosen,q,hchoose,hupdate,hcost,hH,hA,hQ,hI,hBank,hFrame,h16,h17,h96,h97,h98,h102,h103,h19,h20,h21⟩ :=
    exact_tick hd hg hj π F i s H
  have hafter := after_exact hd hg hj π F i q hH hQ h96 h97 h98 h102 h103 h19 h20 h21
  let pref := fun e : Fin (2^g) => (lev π F (if e.val < i.val then j+1 else j) false e).1.val
  let left := fun e : Fin (2^g) => (lev π F (if e.val < i.val then j+1 else j) false e).2.val
  let right := fun e : Fin (2^g) => (lev π F (if e.val < i.val then j+1 else j) true e).2.val
  have ha : ArrayRep d g q pref left right := frame_array hFrame hcap pref left right H.2.2.2.2.1
  have hn := next_data_spec q i hH hI hcap hj hnums.1 hnums.2.1 hiFit pref left right ha
  let a := exec afterEdge q
  let t := nextData j (rounds d) q
  have h16' : rv a 16=rv q 16 := congrArg BitVec.toNat (after_frame q 16 (by decide) (by decide))
  have h17' : rv a 17=rv q 17 := congrArg BitVec.toNat (after_frame q 17 (by decide) (by decide))
  have henter := hn.1
  have hleave := hn.2.1
  rw [h16',h16,hafter.1,hafter.2.2.1] at henter
  rw [h17',h17,hafter.2.2.2.1,hafter.2.1] at hleave
  have htEnter := enter_tile_record hj π F t i henter
  have htLeave := leave_tile_record hj π F t i hleave
  have harray := hn.2.2.1
  rw [hafter.2.2.2.2.1,hafter.2.2.2.2.2.1,hafter.2.2.2.2.2.2] at harray
  have hdone : DoneRep π F j (i.val+1) t := by
    intro stage f hs
    by_cases he : stage.val=j ∧ f=i
    · obtain ⟨he,hf⟩ := he
      have hh : stage=(⟨j,by omega⟩ : Fin (2*rounds d+1)) := Fin.ext he
      rw [hh,hf]; exact htEnter
    by_cases hl : stage.val=2*rounds d-j ∧ f=i
    · obtain ⟨hl,hf⟩ := hl
      have hh : stage=(⟨2*rounds d-j,by omega⟩ : Fin (2*rounds d+1)) := Fin.ext hl
      rw [hh,hf]; exact htLeave
    have hold : stage.val<j ∨ 2*rounds d-j<stage.val ∨
      ((stage.val=j ∨ stage.val=2*rounds d-j) ∧ f.val < i.val) := by
      have hne : f≠i ∨ (stage.val≠j ∧ stage.val≠2*rounds d-j) := by by_cases hh : f=i <;> simp_all
      have hne' : f.val≠i.val ∨ (stage.val≠j ∧ stage.val≠2*rounds d-j) := by
        rcases hne with h|h
        · exact Or.inl (fun e => h (Fin.ext e))
        · exact Or.inr h
      omega
    have hrec := H.2.2.2.2.2.1 stage f hold
    have hqrec := frame_record hFrame hcap stage.val (by have := stage.isLt; omega) f _ _ _ _ hrec
    exact hn.2.2.2.2.2 stage.val (by have := stage.isLt; omega) f
      (by by_contra h; push_neg at h; exact he h) (by by_contra h; push_neg at h; exact hl h) _ _ _ _ hqrec
  refine ⟨6+12+kc+ku+13+(j+12)+(2*rounds d-j+12)+7,t,
    roundBody_eval j (rounds d) _ _ s chosen q kc ku hchoose hupdate,by omega,?_⟩
  exact ⟨hn.2.2.2.2.1,next_advice q i hH hI hcap hj hnums.1 hnums.2.1 F hA,next_round q hQ,
    hn.2.2.2.1,mixed_update π F t i harray,hdone,next_bank_rep hd q i hH hI hcap hj hnums.1 hnums.2.1 _ F _ hBank⟩

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRCode
open scoped BigOperators

theorem frame_arrays {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    {s t : LCRFinal.Data g} (hf : LCRFinalInit.Frame d g s t)
    {a b c : Fin (2^g) → Nat} (hs : ArrayRep d g s a b c) : ArrayRep d g t a b c := by
  intro i
  have hm := M_lower d g
  have hc := capacity_bound hd hg
  have hi := i.isLt
  obtain ⟨ha,hb,he⟩ := hs i
  exact ⟨(hf _ (by omega) (Or.inr (by omega))).trans ha,
    (hf _ (by omega) (Or.inr (by omega))).trans hb,
    (hf _ (by omega) (Or.inr (by omega))).trans he⟩

theorem clear_frame_record {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    {s t : LCRFinal.Data g} (hf : LCRFinalInit.Frame d g s t)
    {stage : Fin (2*rounds d+1)} {i : Fin (2^g)} {a b c e : Nat}
    (hs : RecordRep d g s stage.val i a b c e) : RecordRep d g t stage.val i a b c e := by
  have hc := capacity_bound hd hg
  have hm := M_lower d g
  have hi := i.isLt
  have hst := stage.isLt
  have hmul := Nat.mul_le_mul_right (2^g) (show stage.val+1≤2*rounds d+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hbase : outputBase d g+4*(stage.val*2^g+i.val)+3<workspaceBase d g := by
    unfold workspaceBase
    rw [Nat.mul_assoc]
    omega
  obtain ⟨ha,hb,he,hf'⟩ := hs
  exact ⟨(hf _ (by omega) (Or.inl (by omega))).trans ha,
    (hf _ (by omega) (Or.inl (by omega))).trans hb,
    (hf _ (by omega) (Or.inl (by omega))).trans he,
    (hf _ (by omega) (Or.inl (by omega))).trans hf'⟩

theorem block_bound_finish {d g j} (π : Fin (2^g) ≃ Fin (2^g))
    (F : LCRAdvice.Family (D d g) g) (s : Bool) (i : Fin (2^g)) :
    LCRGreedy.block (D d g) (LCRGlobal.pad (D:=D d g) (lev π F j)) s i < totalBlocks d g j := by
  rw [LCRGlobal.pad_block (Dpos d g)]
  unfold totalBlocks
  let z := lev π F j s i
  have h1 := z.1.isLt
  have h2 := (LCRLayout.block (Dpos d g) z.2).isLt
  have h3 := Nat.mul_le_mul_right (LCRLayout.K (D d g) (LCRLayout.levelLength (D d g) (2^g) j))
    (show z.1.val+1≤(D d g)^j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h3
  change z.1.val*_+_ < _
  omega

theorem sum_cost_finish {d g j} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (hj : j<rounds d) (π : Fin (2^g) ≃ Fin (2^g))
    (F : LCRAdvice.Family (D d g) g) (good : LCRGreedy.GoodStrings (D d g) (strings F)) :
    (∑ i : Fin (2^g), localCost π F j i) ≤
      (2000*(1+34*4^j)+62+2*rounds d)*2^g := by
  let pos := LCRGlobal.pad (D:=D d g) (lev π F j)
  have hinj := LCRGlobal.pad_inj (Dpos d g) (lev π F j)
  have hb := block_bound_finish (j:=j) π F
  have hL : 16*g≤16*(D d g)^2 := Nat.mul_le_mul_left _ (LCRAdvice.advice_mem_large d g hd (by
    exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hg)))
  have hf := LCRFinalProof.aggregate_prefix_fallback (Dpos d g) pos hinj (strings F) good hb
  have hu := LCRFinalProof.aggregate_prefix_updates (Dpos d g) pos hinj (strings F) (16*g)
    (fun u => by simp [strings,LCRBridge.Len]; omega) hb hL
  have hw := LCRFinalProof.block_work_exact d g j hd (by omega)
  let fallback (i : Fin (2^g)) := if LCRGreedy.isFallback (Dpos d g) pos (strings F)
      (LCRFinalProof.prefixState (Dpos d g) pos (strings F) i.val) i then D d g else 0
  let upd (i : Fin (2^g)) := LCRFinalProof.tickOcc (Dpos d g) pos (strings F)
      (LCRFinalProof.prefixState (Dpos d g) pos (strings F) i.val) i false (LCRGreedy.block (D d g) pos false i) +
    LCRFinalProof.tickOcc (Dpos d g) pos (strings F)
      (LCRFinalProof.prefixState (Dpos d g) pos (strings F) i.val) i true (LCRGreedy.block (D d g) pos true i)
  change (∑ i, fallback i) ≤ _ at hf
  change (∑ i, upd i) ≤ _ at hu
  rw [Nat.mul_assoc 2,hw] at hf
  rw [Nat.mul_assoc 32,hw] at hu
  have hsum : (∑ i : Fin (2^g),localCost π F j i) =
      2000*((2^g)+(∑ i, fallback i)+(∑ i, upd i))+(62+2*rounds d)*2^g := by
    have hh (i : Fin (2^g)) : localCost π F j i = 2000*(1+fallback i+upd i)+(62+2*rounds d) := by
      simp [localCost,fallback,upd,pos,Nat.add_assoc]
    simp_rw [hh]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [Nat.cast_id]
    ring
  rw [hsum]
  calc
    _ ≤ 2000*(2^g+2*(4^j*2^g)+32*(4^j*2^g))+(62+2*rounds d)*2^g :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

end LCRFinish

namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRCode
open scoped BigOperators
noncomputable section

theorem roundSupplier (hstep : StepSupplier) : RoundSupplier := by
  intro d g j hd hg hj π F s good hs ha hl hdone
  let n := 2^g
  let body := LCRDriver.roundBody j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode
  obtain ⟨a,he,ah,aa,ar,az,ab,af⟩ :=
    LCRFinalInit.clear_eval_correct hd hg F s hs ha hj (LCRGlobal.pad (D:=D d g) (lev π F j))
  have hstart : PrefixRep π F j 0 a := by
    refine ⟨ah,aa,ar,az,?_,?_,?_⟩
    · unfold LevelRep at hl
      have hh := frame_arrays hd hg af hl
      unfold MixedRep ArrayRep
      intro i
      simp only [if_neg (Nat.not_lt_zero i.val)]
      exact hh i
    · intro stage i h
      exact clear_frame_record hd hg af (hdone stage i h)
    · simpa [LCRFinalProof.prefixState,LCRGreedy.run] using ab
  let St (i : Nat) := {t : LCRFinal.Data g // PrefixRep π F j (min i n) t}
  have hnext (i : Nat) (t : St i) : ∃ (u : St (i+1)) (c : Nat), ∀ hi : i<n,
      Eval body t.val c u.val ∧ c≤localCost π F j ⟨i,hi⟩ := by
    by_cases hi : i<n
    · have hp : PrefixRep π F j i t.val := by simpa [Nat.min_eq_left (Nat.le_of_lt hi)] using t.property
      obtain ⟨c,u,ev,co,rep⟩ := hstep hd hg hj π F ⟨i,hi⟩ t.val hp
      refine ⟨⟨u,by simpa [Nat.min_eq_left (show i+1 ≤ n by omega)] using rep⟩,c,?_⟩
      intro _
      exact ⟨ev,co⟩
    · refine ⟨⟨t.val,?_⟩,0,fun hh => (hi hh).elim⟩
      simpa [Nat.min_eq_right (show n ≤ i+1 by omega),Nat.min_eq_right (show n ≤ i by omega)] using t.property
  let step (i : Nat) (t : St i) : St (i+1) := Classical.choose (hnext i t)
  let states : (i : Nat) → St i := Nat.rec ⟨a,by simpa using hstart⟩ step
  let c (i : Nat) := Classical.choose (Classical.choose_spec (hnext i (states i)))
  let st (i : Nat) := (states i).val
  have hev (i : Nat) (hi : i<n) : Eval body (st i) (c i) (st (i+1)) ∧
      c i≤localCost π F j ⟨i,hi⟩ :=
    Classical.choose_spec (Classical.choose_spec (hnext i (states i))) hi
  have hrep (i : Nat) (hi : i≤n) : PrefixRep π F j i (st i) := by
    simpa [st,Nat.min_eq_left hi] using (states i).property
  have hguard (i : Nat) (hi : i<n) : (LCRCode.Cond.test ⟨true,118,28⟩ (st i))=true := by
    have hr := hrep i (by omega)
    have hh := hr.1.2.2.2.1 (28,19) (by decide)
    have hc := hr.2.2.2.1
    change decide (rv (st i) 118 < rv (st i) 28)=true
    change rv (st i) 28 = n at hh
    rw [hh,hc]
    exact decide_eq_true hi
  have hstop : (LCRCode.Cond.test ⟨true,118,28⟩ (st n))=false := by
    have hr := hrep n le_rfl
    have hh := hr.1.2.2.2.1 (28,19) (by decide)
    have hc := hr.2.2.2.1
    change decide (rv (st n) 118 < rv (st n) 28)=false
    change rv (st n) 28 = n at hh
    rw [hh,hc]
    simp
  have el := eval_loop_costs ⟨true,118,28⟩ body n c st hguard (fun i hi => (hev i hi).1) hstop
  have hn := hrep n le_rfl
  have hsum : (∑ i ∈ Finset.range n,c i) ≤ (∑ i : Fin n,localCost π F j i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum (fun i _ => (hev i.val i.isLt).2)
  have hsum' := sum_cost_finish hd hg hj π F good
  have ecost : (8*M d g+20)+((∑ i ∈ Finset.range n,c i)+2*n+2)≤roundBound d g j := by
    unfold roundBound
    change (∑ i : Fin n,localCost π F j i)≤_ at hsum'
    have hh := hsum.trans hsum'
    dsimp [n] at *
    simp only [Nat.add_mul] at hh ⊢
    omega
  refine ⟨_,st n,?_,ecost,hn.1,hn.2.1,?_,?_⟩
  · have hcomp {x z t : LCRFinal.Data g} {a b : LCRCode.Stmt 128} {p q : Nat} {lp : LCRCode.Stmt 128}
        (hab : Eval (.seq a b) x p z) (hlp : Eval lp z q t) :
        Eval (.seq a (.seq b (.seq lp .skip))) x (p+q) t := by
      cases hab with
      | seq h1 h2 => simpa [Nat.add_assoc] using Eval.seq h1 (Eval.seq h2 (Eval.seq hlp (Eval.skip _)))
    exact hcomp he el
  · have hm := hn.2.2.2.2.1
    unfold LevelRep ArrayRep
    intro i
    have hi : i.val<n := i.isLt
    unfold MixedRep ArrayRep at hm
    have hmi := hm i
    simp only at hmi
    rw [if_pos hi] at hmi
    exact hmi
  · intro stage i h
    apply hn.2.2.2.2.2.1 stage i
    have hi := i.isLt
    omega

end
end LCRFinish


namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRFinalEdge LCRDriver LCRCode
open scoped BigOperators

theorem eval_list_append {R w} {a b : List (Stmt R)} {s t u : LCRCode.Data R w} {k l : Nat}
    (ha : Eval (seqList a) s k t) (hb : Eval (seqList b) t l u) :
    Eval (seqList (a++b)) s (k+l) u := by
  induction a generalizing s t k with
  | nil => cases ha; simpa using hb
  | cons p ps ih =>
    cases ha with
    | seq h₁ h₂ =>
      have h₃ := ih h₂ hb
      simpa [seqList,Nat.add_assoc] using Eval.seq h₁ h₃

theorem eval_init_list {w} (s t : LCRDriver.Data w) (k : Nat)
    (h : Eval (.seq (.seq (LCRDriver.straight loadHeader) (LCRDriver.straight setupArrays)) initLoop) s k t) :
    Eval (seqList [LCRDriver.straight loadHeader,LCRDriver.straight setupArrays,initLoop]) s k t := by
  cases h with
  | seq h₁ h₂ =>
    cases h₁ with
    | seq h₃ h₄ =>
      simpa [seqList,Nat.add_assoc] using Eval.seq h₃ (Eval.seq h₄ (Eval.seq h₂ (Eval.skip t)))

theorem level_zero {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (ha : ArrayRep d g s (fun _ => 0) (fun i => (π i).val) (fun i => i.val)) :
    LevelRep π F 0 s := by
  exact ha

theorem done_zero {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) : DoneRep π F 0 0 s := by
  intro stage i h
  have hs := stage.isLt
  omega

def roundCoef (d : Nat) := 8*2^(3*rounds d+8)+22+2000*(1+34*4^rounds d)+64+2*rounds d

theorem round_bound_coef (d g j : Nat) (hj : j≤rounds d) :
    roundBound d g j≤roundCoef d*2^g := by
  have hg : 1≤2^g := Nat.one_le_pow _ _ (by decide)
  have hp : 4^j≤4^rounds d := Nat.pow_le_pow_right (by decide) hj
  unfold roundCoef roundBound M
  rw [show 2^(g+3*rounds d+8)=2^g*2^(3*rounds d+8) by rw [show g+3*rounds d+8=g+(3*rounds d+8) by omega,Nat.pow_add]]
  have hmul : (2000*(1+34*4^j)+64+2*rounds d)*2^g ≤
      (2000*(1+34*4^rounds d)+64+2*rounds d)*2^g := Nat.mul_le_mul_right _ (by omega)
  have hsmall : 22≤22*2^g := by simpa using Nat.mul_le_mul_left 22 hg
  calc
    _ ≤ 8*(2^g*2^(3*rounds d+8))+22*2^g+(2000*(1+34*4^rounds d)+64+2*rounds d)*2^g := by omega
    _ = _ := by ring

def roundsList (d j : Nat) : List (Stmt 128) :=
  (List.range j).map (fun j => roundCode j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode)

theorem rounds_eval (hrnd : RoundSupplier) {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (good : LCRGreedy.GoodStrings (D d g) (strings F)) (s : LCRFinal.Data g)
    (hH : HeaderRep d g s) (hA : AdviceRep d g F s) (hL : LevelRep π F 0 s)
    (j : Nat) (hj : j≤rounds d) :
    ∃ k t, Eval (seqList (roundsList d j)) s k t ∧ k≤j*roundCoef d*2^g ∧
      HeaderRep d g t ∧ AdviceRep d g F t ∧ LevelRep π F j t ∧ DoneRep π F j 0 t := by
  induction j with
  | zero =>
    refine ⟨0,s,Eval.skip s,by simp,hH,hA,hL,done_zero π F s⟩
  | succ j ih =>
    obtain ⟨k,t,he,hk,hH',hA',hL',hD'⟩ := ih (by omega)
    obtain ⟨l,u,hr,hl,hHu,hAu,hLu,hDu⟩ := hrnd hd hg (by omega) π F t good hH' hA' hL' hD'
    have hlist : roundsList d (j+1)=roundsList d j++[roundCode j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode] := by
      simp [roundsList,List.range_succ,List.map_append]
    have hr' : Eval (seqList [roundCode j (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode]) t l u := by
      simpa [seqList] using Eval.seq hr (Eval.skip u)
    refine ⟨k+l,u,?_ ,?_,hHu,hAu,hLu,hDu⟩
    · rw [hlist]; exact eval_list_append he hr'
    · have hb := round_bound_coef d g j (by omega)
      rw [Nat.succ_mul,Nat.add_mul]
      omega

theorem center_tile_vals {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (stage : Fin (2*rounds d+1)) (hs : stage.val=rounds d) (i : Fin (2^g)) :
    let a := LCRGlobal.tileIn (r:=rounds d) (Dpos d g) π (strings F) stage i
    let b := LCRGlobal.tileOut (r:=rounds d) (Dpos d g) π (strings F) stage i
    a.1.val=(lev π F (rounds d) false i).1.val ∧ a.2.val=(lev π F (rounds d) false i).2.val ∧
      b.1.val=(lev π F (rounds d) false i).1.val ∧ b.2.val=(lev π F (rounds d) true i).2.val := by
  have hlev : stageLevel (rounds d) stage=rounds d := by
    unfold stageLevel
    rw [hs,show 2*rounds d-rounds d=rounds d by omega,Nat.min_self]
  have hgroup := LCRGlobal.levels_prefix (Dpos d g) π (strings F) (rounds d) i
  dsimp only
  unfold LCRGlobal.tileIn LCRGlobal.tileOut
  rw [dif_pos hlev,dif_pos hlev]
  change (lev π F (stageLevel (rounds d) stage) false i).1.val = _ ∧
    (lev π F (stageLevel (rounds d) stage) false i).2.val = _ ∧
    (lev π F (stageLevel (rounds d) stage) true i).1.val = _ ∧
    (lev π F (stageLevel (rounds d) stage) true i).2.val = _
  rw [hlev]
  exact ⟨rfl,rfl,congrArg Fin.val hgroup.symm,rfl⟩

def centerNext {g} (r : Nat) (s : LCRFinal.Data g) : LCRFinal.Data g :=
  addData (centerData r (exec loadEdge s)) 118 118 1

def CenterRep {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (k : Nat) (s : LCRFinal.Data g) : Prop :=
  HeaderRep d g s ∧ LevelRep π F (rounds d) s ∧ rv s 118=k ∧
  ∀ stage : Fin (2*rounds d+1),∀ i : Fin (2^g), stage.val≠rounds d ∨ i.val<k → TileRecord π F s stage i

theorem center_step {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (k : Nat) (hk : k<2^g) (s : LCRFinal.Data g) (hs : CenterRep π F k s) :
    CenterRep π F (k+1) (centerNext (rounds d) s) := by
  let i : Fin (2^g) := ⟨k,hk⟩
  have hcap := capacity_bound hd hg
  have hg64 := (max_le_iff.mp hg).2
  have hgmin := (max_le_iff.mp hg).1
  have hrG := (max_le_iff.mp hgmin).2
  have hp : 2^g<2^(32*g) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : rounds d<2^(32*g) := by
    have hgg := LCRAdvice.succ_le_two_pow g
    omega
  have hw : 2<2^(32*g) := by
    have hgg := LCRAdvice.succ_le_two_pow g
    omega
  have hiFit : i.val+1<2^(32*g) := by
    exact (Nat.succ_le_of_lt hk).trans_lt hp
  have h := center_body_record s i hs.1 hs.2.2.1 hcap hh hw _ _ _ hs.2.1 hiFit
  refine ⟨h.2.2.1,h.2.2.2.1,h.2.1,?_⟩
  intro stage f hnew
  by_cases hstage : stage.val=rounds d
  · by_cases hf : f.val=k
    · have heq : f=i := Fin.ext hf
      subst f
      have hvals := center_tile_vals π F stage hstage i
      unfold TileRecord
      dsimp only
      rw [hstage,hvals.1,hvals.2.1,hvals.2.2.1,hvals.2.2.2]
      exact h.1
    · have hf' : f.val<k := by omega
      have hprev := hs.2.2.2 stage f (Or.inr hf')
      have hr : RecFrame d g (rounds d) i s (centerNext (rounds d) s) := h.2.2.2.2
      exact recFrame_record hr (Or.inr (fun he => hf (congrArg Fin.val he).symm)) hcap (by have := stage.isLt; omega) _ _ _ _ hprev
  · have hprev := hs.2.2.2 stage f (Or.inl hstage)
    have hr : RecFrame d g (rounds d) i s (centerNext (rounds d) s) := h.2.2.2.2
    exact recFrame_record hr (Or.inl (Ne.symm hstage)) hcap (by have := stage.isLt; omega) _ _ _ _ hprev

def centerIter {g} (r : Nat) (s : LCRFinal.Data g) : Nat → LCRFinal.Data g
  | 0 => s
  | i+1 => centerNext r (centerIter r s i)

theorem center_iter_rep {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (h0 : CenterRep π F 0 s) :
    ∀ i≤2^g, CenterRep π F i (centerIter (rounds d) s i) := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    exact center_step hd hg π F i (by omega) _ (ih (by omega))

theorem center_loop_eval {d g} (hd : 0<d) (hg : max (LCRBridge.minG d) 64≤g)
    (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (h0 : CenterRep π F 0 s) :
    Eval (.loop ⟨true,118,28⟩ (centerBody (rounds d))) s ((rounds d+21)*2^g+2)
      (centerIter (rounds d) s (2^g)) := by
  let tr := centerIter (rounds d) s
  have hRep := center_iter_rep hd hg π F s h0
  have hN (i : Nat) (hi : i≤2^g) : rv (tr i) 28=2^g :=
    header_read (hRep i hi).1 28 19 (by decide)
  have h := eval_loop_iter (R:=128) (w:=32*g) ⟨true,118,28⟩ (centerBody (rounds d))
    (2^g) (rounds d+19) tr
    (fun i hi => by
      have hI := (hRep i (by omega)).2.2.1
      change decide (rv (tr i) 118<rv (tr i) 28)=true
      rw [hI,hN i (Nat.le_of_lt hi)]
      exact decide_eq_true hi)
    (fun i hi => by
      have he := centerBody_eval (rounds d) (tr i)
      change Eval (centerBody (rounds d)) (tr i) (rounds d+19) (centerNext (rounds d) (tr i))
      simpa [centerNext,show 6+rounds d+12+1=rounds d+19 by omega] using he)
    (by
      change decide (rv (tr (2^g)) 118<rv (tr (2^g)) 28)=false
      rw [(hRep (2^g) (Nat.le_refl _)).2.2.1,hN (2^g) (Nat.le_refl _)]
      simp)
  exact h

end LCRFinish
namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRFinalEdge LCRDriver LCRCode

theorem center_start {d g} (π : Fin (2^g) ≃ Fin (2^g)) (F : LCRAdvice.Family (D d g) g)
    (s : LCRFinal.Data g) (hH : HeaderRep d g s) (hL : LevelRep π F (rounds d) s)
    (hD : DoneRep π F (rounds d) 0 s) :
    CenterRep π F 0 (regWrite s 118 0) := by
  refine ⟨?_,hL,?_,?_⟩
  · apply header_frame s _ hH
    intro r hr
    have hn : r≠118 := by intro he; subst r; simp at hr
    exact Function.update_of_ne hn _ _
  · simp [rv,regWrite]
  · intro stage i hi
    have hs := stage.isLt
    have hh : stage.val<rounds d ∨ 2*rounds d-rounds d<stage.val ∨
      ((stage.val=rounds d ∨ stage.val=2*rounds d-rounds d) ∧ i.val<0) := by omega
    exact hD stage i hh

theorem driverSupplier (hrnd : RoundSupplier) : DriverSupplier := by
  intro d hd
  let r := rounds d
  let C := 100+r*roundCoef d+r+30
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro g hg π F good
  obtain ⟨s,hinit,hH,hA,hinitArr,_⟩ := LCRFinalInit.init_eval_correct hd hg F π
  have hinitList := eval_init_list _ _ _ hinit
  obtain ⟨kr,t,he,hcost,hH',hA',hL',hD'⟩ :=
    rounds_eval hrnd hd hg π F good s hH hA (level_zero π F s hinitArr) r (Nat.le_refl _)
  let reset := regWrite t 118 0
  have hstart := center_start π F t hH' hL' hD'
  have hreset : Eval (literal 118 0) t 1 reset := eval_literal 118 0 t
  have hcenter := center_loop_eval hd hg π F reset hstart
  let fin := centerIter r reset (2^g)
  have hfin := center_iter_rep hd hg π F reset hstart (2^g) (Nat.le_refl _)
  have htail : Eval (seqList [literal 118 0,.loop ⟨true,118,28⟩ (centerBody r)])
      t ((r+21)*2^g+3) fin := by
    have h := Eval.seq hreset (Eval.seq hcenter (Eval.skip fin))
    convert h using 1 <;> simp [seqList,r] <;> omega
  have hpre := eval_list_append hinitList he
  have hall := eval_list_append hpre htail
  let k := 12*2^g+76+kr+((r+21)*2^g+3)
  refine ⟨k,fin,?_,?_,?_⟩
  · change Eval (driver r LCRChoose.chooseCode LCRUpdate.updateCode) (LCRFinalInit.start F π) k fin
    simpa only [driver,roundsList,k,List.append_assoc] using hall
  · dsimp [k,C]
    have hn : 1≤2^g := Nat.one_le_pow _ _ (by decide)
    have h₁ : 79≤79*2^g := by simpa using Nat.mul_le_mul_left 79 hn
    calc
      _ ≤ 12*2^g+79*2^g+r*roundCoef d*2^g+(r+21)*2^g := by omega
      _ ≤ _ := by simp only [Nat.add_mul]; omega
  · intro stage i
    exact hfin.2.2.2 stage i (Or.inr i.isLt)
end LCRFinish


/- Source §A.7 p.105, manuscript paper.tex 7973–8022. Exact conditional endpoint assembles actual checked geometry and driver, preserving literal native VM. Conceptual proof-organization reference only: OpenAI/math https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean pinned revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Actual inspected GridWiringNetwork.lean c67720db8961fde7986b245c540224f329bb5cbe railPin/source_read/network_eval and RAMTranscript.lean a1a07cdde3d589f9b45ac200b695fdfeaa2c416e localRecords/Validator/validators_iff, previously fetched raw and independently Git-blob verified. Typed local-to-global maps inspire organization only; no imports or assumptions from external Lean package. -/
namespace LCRFinish
open LCRExecAdvice LCRLayout LCRFinal LCRCode

def literalMax {R : Nat} : Stmt R → Nat
  | .skip => 0
  | .atom p => p.arg
  | .seq a b => max (literalMax a) (literalMax b)
  | .branch _ a b => max (literalMax a) (literalMax b)
  | .loop _ a => literalMax a

theorem literalBound_of_lt {R : Nat} (s : Stmt R) (C : Nat) (h : literalMax s<C) :
    LiteralBound C s := by
  induction s with
  | skip => trivial
  | atom p => exact h
  | seq a b ia ib =>
    exact ⟨ia ((le_max_left ..).trans_lt h),ib ((le_max_right ..).trans_lt h)⟩
  | branch c a b ia ib =>
    exact ⟨ia ((le_max_left ..).trans_lt h),ib ((le_max_right ..).trans_lt h)⟩
  | loop c a ia => exact ia h
def Core (d H : Nat) : Prop :=
  ∃ (minG exponentError positionFactor timeFactor adviceFactor registers : Nat),
    0 < positionFactor ∧ 0 < timeFactor ∧ 0 < adviceFactor ∧
    ∃ code : Array (LCRNative.Instr registers), ∀ g : Nat, minG≤g →
      ∃ (groupCount : Fin (H+1) → Nat)
          (groupLength : (s : Fin (H+1)) → Fin (groupCount s) → Nat),
        let Pos (s : Fin (H+1)) := Σ a : Fin (groupCount s), Fin (groupLength s a)
        (∀ s a, Real.rpow 2 (1/(d:Real)*(g:Real)-(exponentError:Real))≤(groupLength s a:Real) ∧
            (groupLength s a:Real)≤Real.rpow 2 (1/(d:Real)*(g:Real)+(exponentError:Real))) ∧
        (∀ s, Finset.sum Finset.univ (groupLength s) ≤ positionFactor*2^g) ∧
        ∃ (connect : (s : Fin H) → Pos s.castSucc → Option (Pos s.succ))
          (externalIn : Fin (2^g) ↪ Pos 0) (externalOut : Fin (2^g) ↪ Pos (Fin.last H))
          (w : Nat),
          (∀ (s : Fin H) (a b : Pos s.castSucc) (c : Pos s.succ),
            connect s a=some c → connect s b=some c → a=b) ∧
          0<w ∧ w≤32*g ∧
          ∃ advice : Array (BitVec w),
            advice.size≤adviceFactor*2^g ∧
            3+2^g+advice.size+4*(H+1)*2^g≤2^w ∧ g<2^w ∧ code.size<2^w ∧
            (∀ instruction ∈ code.toList,LCRCode.Legal (2^w) code.size instruction) ∧
            ∀ π : Fin (2^g) ≃ Fin (2^g),
              ∃ (steps : Nat) (tileIn tileOut : (s : Fin (H+1)) → Fin (2^g) ↪ Pos s),
                steps≤timeFactor*2^g ∧
                let final := LCRNative.wordRun code (0,fun _=>0,(fun a => LCRRam.initMem g π advice a)) steps
                final.1=code.size ∧
                (∀ s i,(tileIn s i).1=(tileOut s i).1) ∧
                (∀ i,tileIn 0 i=externalIn (π i) ∧ tileOut (Fin.last H) i=externalOut i) ∧
                (∀ s i,connect s (tileOut s.castSucc i)=some (tileIn s.succ i)) ∧
                ∀ s i, let a := 3+2^g+advice.size+4*(s.val*2^g+i.val)
                  let read := fun a => (final.2.2 (BitVec.ofNat w a)).toNat
                  read a=(tileIn s i).1.val ∧ read (a+1)=(tileIn s i).2.val ∧
                  read (a+2)=(tileOut s i).1.val ∧ read (a+3)=(tileOut s i).2.val

theorem endpointCore (hdriver : DriverSupplier) (d : Nat) (hd : 0<d) (hr : 0<rounds d) : Core d (2*rounds d) := by
  unfold Core
  obtain ⟨C,hC,run⟩ := hdriver d hd
  let P := LCRDriver.driver (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode
  let code := LCRDriver.program (rounds d) LCRChoose.chooseCode LCRUpdate.updateCode
  let G := max (max (LCRBridge.minG d) 64) (max (literalMax P) (LCRCode.size P)+1)
  refine ⟨G,LCRBridge.exponentError d,LCRBridge.positionFactor d,C,55,128,by unfold LCRBridge.positionFactor; positivity,hC,by decide,code,?_⟩
  intro g hg
  have hg0 : max (LCRBridge.minG d) 64 ≤ g := (le_max_left ..).trans hg
  have hpos : 0<g := by have := (le_max_right (LCRBridge.minG d) 64).trans hg0; omega
  have hcoeff : max (literalMax P) (LCRCode.size P)+1≤g := (le_max_right ..).trans hg
  have hcapg : g < 2^(32*g) := by
    have hp := LCRAdvice.succ_le_two_pow g
    exact (show g<2^g by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsize : code.size<2^(32*g) := by
    change (LCRCode.program 0 P).size<_
    rw [LCRCode.program_size]
    exact (show LCRCode.size P≤g by omega).trans_lt hcapg
  have hlit : LiteralBound (2^(32*g)) P := literalBound_of_lt P _ ((show literalMax P≤g by omega).trans_lt hcapg)
  have hlegal := LCRCode.program_legal 0 P _ hlit ((show LCRCode.size P≤g by omega).trans_lt hcapg)
  let D' := D d g
  let r := rounds d
  let n := 2^g
  have hD : 0<D' := Dpos d g
  refine ⟨groupCount D' n r, (fun s _ => groupSize D' n r s),?_,?_,LCRGlobal.connect hD,LCRGlobal.externalIn hD hr,LCRGlobal.externalOut hD hr,32*g,?_,?_,le_rfl,?_⟩
  · intro s a
    exact LCRBridge.groupSize_real d g hd s
  · intro s
    exact LCRBridge.group_sum d g hd s
  · exact LCRGlobal.connect_inj hD
  · omega
  · obtain ⟨F,hF⟩ := LCRAdvice.exists_advice d g hd hpos
    change LCRAdvice.Family (D d g) g at F
    have hgood : LCRGreedy.GoodStrings D' (strings F) := by
      intro S hS
      have he : (Finset.univ.filter (fun i => LCRGreedy.bad S (List.ofFn (F i)))) =
        (Finset.univ.filter (fun i => 8*g ≤ LCRAdvice.hits S (F i))) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,LCRGreedy.bad,List.length_ofFn,LCRBridge.hits_list,LCRBridge.Len,LCRAdvice.Str]
        omega
      change (Finset.univ.filter (fun i => LCRGreedy.bad S (List.ofFn (F i)))).card < D'
      rw [he]
      exact hF S hS
    refine ⟨repacked d g F,?_,?_,hcapg,hsize,hlegal,?_⟩
    · rw [size_repacked d g F]
      exact advice_bound hd hg0
    · rw [size_repacked d g F]
      have h := capacity_bound hd hg0
      unfold workspaceBase outputBase adviceBase at h
      omega
    · intro π
      obtain ⟨k,t,he,hk,hrec⟩ := run g hg0 π F hgood
      have execution := LCRDriver.driver_native r LCRChoose.chooseCode LCRUpdate.updateCode (LCRFinalInit.start F π) t k he
      refine ⟨k,LCRGlobal.tileIn hD π (strings F),LCRGlobal.tileOut hD π (strings F),hk,?_⟩
      have execution' : LCRNative.wordRun code (0,fun _=>0, (fun a => LCRRam.initMem g π (repacked d g F) a)) k =
          (code.size,t.1,t.2) := by
        exact execution
      dsimp only
      rw [execution']
      refine ⟨rfl,LCRGlobal.tiles_same_group hD π (strings F),?_,LCRGlobal.connect_tile hD π (strings F),?_⟩
      · intro i
        exact ⟨LCRGlobal.tile_first hD hr π (strings F) i,LCRGlobal.tile_last hD hr π (strings F) i⟩
      · intro s i
        rw [size_repacked d g F]
        exact hrec s i
def rawStep {R w : Nat} (code : Array (LCRNative.Instr R)) : LCRNative.WordState R w → LCRNative.WordState R w :=
  fun (pc, reg, mem) =>
    match _root_.GetElem?.getElem? code pc with
    | _root_.Option.none => (pc, reg, mem)
    | _root_.Option.some (op, dst, src₁, src₂, arg) =>
      let x := reg src₁
      let y := reg src₂
      let put := fun (v : BitVec w) => (pc+1,Function.update reg dst v,mem)
      let jump := fun (target : Nat) => (target,reg,mem)
      match op.val with
      | 0 => jump code.size
      | 1 => put (BitVec.ofNat w arg)
      | 2 => put (mem x)
      | 3 => (pc+1,reg,Function.update mem x y)
      | 4 => put (x+y)
      | 5 => put (x-y)
      | 6 => put (BitVec.and x y)
      | 7 => put (BitVec.or x y)
      | 8 => put (BitVec.xor x y)
      | 9 => put (BitVec.not x)
      | 10 => put (BitVec.shiftLeft x (BitVec.toNat y))
      | 11 => put (BitVec.ushiftRight x (BitVec.toNat y))
      | 12 => jump (if x=y then arg else pc+1)
      | 13 => jump (if BitVec.toNat x < BitVec.toNat y then arg else pc+1)
      | _ => jump arg

def rawInit {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w)) : BitVec w→BitVec w :=
  fun address =>
    match _root_.BitVec.toNat address with
    | 0 => BitVec.ofNat w g
    | 1 => BitVec.ofNat w n
    | 2 => BitVec.ofNat w advice.size
    | a+3 =>
      if ha : a<n then BitVec.ofNat w (π ⟨a,ha⟩).val
      else _root_.Option.getD (_root_.GetElem?.getElem? advice (a-n)) 0

theorem rawStep_eq {R w : Nat} (code : Array (LCRNative.Instr R)) :
    @rawStep R w code = LCRNative.wordStep code := by
  funext st
  rcases st with ⟨pc,r,m⟩
  unfold rawStep LCRNative.wordStep
  cases h : code[pc]? with
  | none => simp [h]
  | some i =>
    rcases i with ⟨op,d,x,y,a⟩
    simp only [h] <;> fin_cases op <;> rfl

theorem rawInit_eq {w n : Nat} (g : Nat) (π : Fin n ≃ Fin n) (advice : Array (BitVec w)) :
    rawInit g π advice = LCRRam.initMem g π advice := by
  funext addr
  unfold rawInit LCRRam.initMem
  cases ha : addr.toNat with
  | zero => simp
  | succ k => cases k with
    | zero => simp
    | succ k => cases k with
      | zero => simp
      | succ k => simp

def rawRun {R w n : Nat} (code : Array (LCRNative.Instr R)) (g : Nat)
    (π : Fin n ≃ Fin n) (advice : Array (BitVec w)) (steps : Nat) : LCRNative.WordState R w :=
  Nat.rec (0,fun _=>0,rawInit g π advice) (fun _ st => rawStep code st) steps

theorem rawRun_eq {R w n : Nat} (code : Array (LCRNative.Instr R)) (g : Nat)
    (π : Fin n ≃ Fin n) (advice : Array (BitVec w)) (steps : Nat) :
    rawRun code g π advice steps =
      LCRNative.wordRun code (0, fun _=>0,fun a=>LCRRam.initMem g π advice a) steps := by
  unfold rawRun LCRNative.wordRun
  rw [rawInit_eq,rawStep_eq]


theorem endpoint (hdriver : DriverSupplier) :
∀ (κ : _root_.Real), 0 < κ → κ < 1 →
  ∀ (p₀ : _root_.Rat), 1 < p₀ → (p₀ : _root_.Real) < 1 + κ / 2 →
    ∃ (minW bitFactor : _root_.Nat), 0 < bitFactor ∧
    ∀ W : _root_.Nat, minW ≤ W →
      (∃ q : _root_.Int, (W : _root_.Rat) * p₀ = (q : _root_.Rat)) →
      let d : _root_.Nat := 2 ^ W
      let t : _root_.Real := 1 / (d : _root_.Real)
      let hops := 12 * (d - 1)
      let N := hops + 1
      let Stage := _root_.Fin N
      let Hop := _root_.Fin hops
      ∃ (minG exponentError positionFactor timeFactor adviceFactor registers : _root_.Nat),
        0 < positionFactor ∧ 0 < timeFactor ∧ 0 < adviceFactor ∧
        let Register := _root_.Fin registers
        let Instruction := _root_.Fin 15 × Register × Register × Register × _root_.Nat
        ∃ code : _root_.Array Instruction,
        ∀ g : _root_.Nat, minG ≤ g →
          let n : _root_.Nat := 2 ^ g
          let Index := _root_.Fin n
          ∃ (groupCount : Stage → _root_.Nat)
            (groupLength : (s : Stage) → _root_.Fin (groupCount s) → _root_.Nat),
            let Position (s : Stage) := _root_.Sigma (fun a => _root_.Fin (groupLength s a))
            (∀ s a,
              _root_.Real.rpow 2 (t * (g : _root_.Real) - (exponentError : _root_.Real)) ≤
                (groupLength s a : _root_.Real) ∧
              (groupLength s a : _root_.Real) ≤
                _root_.Real.rpow 2 (t * (g : _root_.Real) + (exponentError : _root_.Real))) ∧
            (∀ s, _root_.Finset.sum _root_.Finset.univ (groupLength s) ≤ positionFactor * n) ∧
            ∃ (connect : (s : Hop) → Position (_root_.Fin.castSucc s) →
                  _root_.Option (Position (_root_.Fin.succ s)))
              (externalIn : _root_.Function.Embedding Index (Position 0))
              (externalOut : _root_.Function.Embedding Index (Position (_root_.Fin.last hops)))
              (wordBits : _root_.Nat),
              (∀ (s : Hop) (a b : Position (_root_.Fin.castSucc s))
                  (c : Position (_root_.Fin.succ s)),
                connect s a = _root_.Option.some c → connect s b = _root_.Option.some c → a = b) ∧
              0 < wordBits ∧ wordBits ≤ bitFactor * g ∧
              let Word := _root_.BitVec wordBits
              let word := _root_.BitVec.ofNat wordBits
              let capacity : _root_.Nat := 2 ^ wordBits
              let Registers := Register → Word
              let Memory := Word → Word
              let State := _root_.Nat × Registers × Memory
              ∃ advice : _root_.Array Word,
                advice.size ≤ adviceFactor * n ∧
                let adviceBase := 3 + n
                let outputBase := adviceBase + advice.size
                outputBase + 4 * N * n ≤ capacity ∧
                g < capacity ∧ code.size < capacity ∧
                (∀ instruction ∈ code.toList,
                  instruction.2.2.2.2 < capacity ∧
                  (12 ≤ instruction.1.val → instruction.2.2.2.2 ≤ code.size)) ∧
                let step : State → State := fun (pc, reg, mem) =>
                  match _root_.GetElem?.getElem? code pc with
                  | _root_.Option.none => (pc, reg, mem)
                  | _root_.Option.some (op, dst, src₁, src₂, arg) =>
                    let x := reg src₁
                    let y := reg src₂
                    let put := fun (v : Word) => (pc + 1, _root_.Function.update reg dst v, mem)
                    let jump := fun (target : _root_.Nat) => (target, reg, mem)
                    match op.val with
                    | 0 => jump code.size
                    | 1 => put (word arg)
                    | 2 => put (mem x)
                    | 3 => (pc + 1, reg, _root_.Function.update mem x y)
                    | 4 => put (x + y)
                    | 5 => put (x - y)
                    | 6 => put (_root_.BitVec.and x y)
                    | 7 => put (_root_.BitVec.or x y)
                    | 8 => put (_root_.BitVec.xor x y)
                    | 9 => put (_root_.BitVec.not x)
                    | 10 => put (_root_.BitVec.shiftLeft x (_root_.BitVec.toNat y))
                    | 11 => put (_root_.BitVec.ushiftRight x (_root_.BitVec.toNat y))
                    | 12 => jump (if x = y then arg else pc + 1)
                    | 13 => jump (if _root_.BitVec.toNat x < _root_.BitVec.toNat y then arg else pc + 1)
                    | _ => jump arg
                ∀ π : _root_.Equiv Index Index,
                  let initialMemory : Memory := fun address =>
                    match _root_.BitVec.toNat address with
                    | 0 => word g
                    | 1 => word n
                    | 2 => word advice.size
                    | a + 3 =>
                      if ha : a < n then word (π ⟨a, ha⟩).val
                      else _root_.Option.getD (_root_.GetElem?.getElem? advice (a - n)) 0
                  let initial : State := (0, fun _ => 0, initialMemory)
                  ∃ (steps : _root_.Nat)
                    (tileIn tileOut : (s : Stage) → _root_.Function.Embedding Index (Position s)),
                    steps ≤ timeFactor * n ∧
                    let final : State := _root_.Nat.rec initial (fun _ state => step state) steps
                    final.1 = code.size ∧
                    (∀ s i, (tileIn s i).1 = (tileOut s i).1) ∧
                    (∀ i, tileIn 0 i = externalIn (π i) ∧
                      tileOut (_root_.Fin.last hops) i = externalOut i) ∧
                    (∀ s i, connect s (tileOut (_root_.Fin.castSucc s) i) =
                      _root_.Option.some (tileIn (_root_.Fin.succ s) i)) ∧
                    ∀ s i,
                      let address := outputBase + 4 * (s.val * n + i.val)
                      let read := fun a => _root_.BitVec.toNat (final.2.2 (word a))
                      read address = (tileIn s i).1.val ∧
                      read (address + 1) = (tileIn s i).2.val ∧
                      read (address + 2) = (tileOut s i).1.val ∧
                      read (address + 3) = (tileOut s i).2.val := by
  intro κ hk0 hk1 p₀ hp0 hp1
  refine ⟨1,32,by decide,?_⟩
  intro W hW hq
  let d : Nat := 2^W
  have hd : 0<d := by dsimp [d]; positivity
  have hr : 0<rounds d := by
    have h2 : 2≤(2:Nat)^W := by
      have h := Nat.pow_le_pow_right (show 0<2 by decide) hW
      simpa using h
    unfold rounds d
    omega
  have he : 2*rounds d=12*(d-1) := by unfold rounds; omega
  have hc : Core d (12*(d-1)) := he ▸ endpointCore hdriver d hd hr
  unfold Core at hc
  obtain ⟨G,E,P,T,A,R,hP,hT,hA,code,hcode⟩ := hc
  refine ⟨G,E,P,T,A,R,hP,hT,hA,code,?_⟩
  intro g hg
  obtain ⟨gc,gl,hgl,hsize,con,ei,eo,w,hcon,hw,hwg,advice,hadv,hcap,hgcap,hccap,hlegal,hπ⟩ := hcode g hg
  refine ⟨gc,gl,hgl,hsize,con,ei,eo,w,hcon,hw,hwg,advice,hadv,hcap,hgcap,hccap,hlegal,?_⟩
  dsimp only
  intro π
  obtain ⟨k,ti,tout,hk,hhalt,hgroup,hext,hconn,hout⟩ := hπ π
  refine ⟨k,ti,tout,hk,?_,hgroup,hext,hconn,?_⟩
  · rw [← rawRun_eq] at hhalt
    convert hhalt using 1
    unfold rawRun rawStep rawInit
    congr 3
    funext _ st
    rcases st with ⟨pc,regs,mem⟩
    cases hh : code[pc]? with
    | none => simp [hh]
    | some ins =>
      rcases ins with ⟨op,dst,x,y,arg⟩
      simp only [hh] <;> fin_cases op <;> rfl
  · intro s i
    have h := hout s i
    rw [← rawRun_eq] at h
    dsimp only at h ⊢
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      conv_lhs =>
        pattern (@Nat.rec (fun _ => LCRNative.WordState R w) _ _ k)
        equals rawRun code g π advice k => 
          unfold rawRun rawStep rawInit
          congr 1
          funext _ st
          rcases st with ⟨pc,regs,mem⟩
          cases hh : code[pc]? with
          | none => simp [hh]
          | some ins =>
            rcases ins with ⟨op,dst,x,y,arg⟩
            simp only [hh] <;> fin_cases op <;> rfl
      first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

end LCRFinish

/- The proof instantiates all conditional helper contracts with actual native fixed code. Original source § A.7 p.105, lines 7973–8022, https://hexagonmath.org/pdf/2612.02867v1#page=105. No original-paper error found. The auxiliary frame is bounded to valid word addresses, because natural addresses outside capacity alias in the word VM; this is an internal invariant correction, not a change to the reviewed article statement. External source design inspiration only (no imported OpenAI proof): https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Hierarchy/GridWiringNetwork.lean (blob c67720db8961fde7986b245c540224f329bb5cbe) railPin/source_read/network_eval; https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Computability/VPVNP/RAMTranscript.lean (blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e) localRecords/Validator/validators_iff; Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Actual pinned files were read and independently blob-verified. The copied project-local exact word VM semantics from SparseCompaction are independently checked inline; SignedTraceVerification is not needed because the complete native Eval correctness is proved directly. -/


theorem LinearControlRoutingLayout : (
∀ (κ : _root_.Real), 0 < κ → κ < 1 →
  ∀ (p₀ : _root_.Rat), 1 < p₀ → (p₀ : _root_.Real) < 1 + κ / 2 →
    ∃ (minW bitFactor : _root_.Nat), 0 < bitFactor ∧
    ∀ W : _root_.Nat, minW ≤ W →
      (∃ q : _root_.Int, (W : _root_.Rat) * p₀ = (q : _root_.Rat)) →
      let d : _root_.Nat := 2 ^ W
      let t : _root_.Real := 1 / (d : _root_.Real)
      let hops := 12 * (d - 1)
      let N := hops + 1
      let Stage := _root_.Fin N
      let Hop := _root_.Fin hops
      ∃ (minG exponentError positionFactor timeFactor adviceFactor registers : _root_.Nat),
        0 < positionFactor ∧ 0 < timeFactor ∧ 0 < adviceFactor ∧
        let Register := _root_.Fin registers
        let Instruction := _root_.Fin 15 × Register × Register × Register × _root_.Nat
        ∃ code : _root_.Array Instruction,
        ∀ g : _root_.Nat, minG ≤ g →
          let n : _root_.Nat := 2 ^ g
          let Index := _root_.Fin n
          ∃ (groupCount : Stage → _root_.Nat)
            (groupLength : (s : Stage) → _root_.Fin (groupCount s) → _root_.Nat),
            let Position (s : Stage) := _root_.Sigma (fun a => _root_.Fin (groupLength s a))
            (∀ s a,
              _root_.Real.rpow 2 (t * (g : _root_.Real) - (exponentError : _root_.Real)) ≤
                (groupLength s a : _root_.Real) ∧
              (groupLength s a : _root_.Real) ≤
                _root_.Real.rpow 2 (t * (g : _root_.Real) + (exponentError : _root_.Real))) ∧
            (∀ s, _root_.Finset.sum _root_.Finset.univ (groupLength s) ≤ positionFactor * n) ∧
            ∃ (connect : (s : Hop) → Position (_root_.Fin.castSucc s) →
                  _root_.Option (Position (_root_.Fin.succ s)))
              (externalIn : _root_.Function.Embedding Index (Position 0))
              (externalOut : _root_.Function.Embedding Index (Position (_root_.Fin.last hops)))
              (wordBits : _root_.Nat),
              (∀ (s : Hop) (a b : Position (_root_.Fin.castSucc s))
                  (c : Position (_root_.Fin.succ s)),
                connect s a = _root_.Option.some c → connect s b = _root_.Option.some c → a = b) ∧
              0 < wordBits ∧ wordBits ≤ bitFactor * g ∧
              let Word := _root_.BitVec wordBits
              let word := _root_.BitVec.ofNat wordBits
              let capacity : _root_.Nat := 2 ^ wordBits
              let Registers := Register → Word
              let Memory := Word → Word
              let State := _root_.Nat × Registers × Memory
              ∃ advice : _root_.Array Word,
                advice.size ≤ adviceFactor * n ∧
                let adviceBase := 3 + n
                let outputBase := adviceBase + advice.size
                outputBase + 4 * N * n ≤ capacity ∧
                g < capacity ∧ code.size < capacity ∧
                (∀ instruction ∈ code.toList,
                  instruction.2.2.2.2 < capacity ∧
                  (12 ≤ instruction.1.val → instruction.2.2.2.2 ≤ code.size)) ∧
                let step : State → State := fun (pc, reg, mem) =>
                  match _root_.GetElem?.getElem? code pc with
                  | _root_.Option.none => (pc, reg, mem)
                  | _root_.Option.some (op, dst, src₁, src₂, arg) =>
                    let x := reg src₁
                    let y := reg src₂
                    let put := fun (v : Word) => (pc + 1, _root_.Function.update reg dst v, mem)
                    let jump := fun (target : _root_.Nat) => (target, reg, mem)
                    match op.val with
                    | 0 => jump code.size
                    | 1 => put (word arg)
                    | 2 => put (mem x)
                    | 3 => (pc + 1, reg, _root_.Function.update mem x y)
                    | 4 => put (x + y)
                    | 5 => put (x - y)
                    | 6 => put (_root_.BitVec.and x y)
                    | 7 => put (_root_.BitVec.or x y)
                    | 8 => put (_root_.BitVec.xor x y)
                    | 9 => put (_root_.BitVec.not x)
                    | 10 => put (_root_.BitVec.shiftLeft x (_root_.BitVec.toNat y))
                    | 11 => put (_root_.BitVec.ushiftRight x (_root_.BitVec.toNat y))
                    | 12 => jump (if x = y then arg else pc + 1)
                    | 13 => jump (if _root_.BitVec.toNat x < _root_.BitVec.toNat y then arg else pc + 1)
                    | _ => jump arg
                ∀ π : _root_.Equiv Index Index,
                  let initialMemory : Memory := fun address =>
                    match _root_.BitVec.toNat address with
                    | 0 => word g
                    | 1 => word n
                    | 2 => word advice.size
                    | a + 3 =>
                      if ha : a < n then word (π ⟨a, ha⟩).val
                      else _root_.Option.getD (_root_.GetElem?.getElem? advice (a - n)) 0
                  let initial : State := (0, fun _ => 0, initialMemory)
                  ∃ (steps : _root_.Nat)
                    (tileIn tileOut : (s : Stage) → _root_.Function.Embedding Index (Position s)),
                    steps ≤ timeFactor * n ∧
                    let final : State := _root_.Nat.rec initial (fun _ state => step state) steps
                    final.1 = code.size ∧
                    (∀ s i, (tileIn s i).1 = (tileOut s i).1) ∧
                    (∀ i, tileIn 0 i = externalIn (π i) ∧
                      tileOut (_root_.Fin.last hops) i = externalOut i) ∧
                    (∀ s i, connect s (tileOut (_root_.Fin.castSucc s) i) =
                      _root_.Option.some (tileIn (_root_.Fin.succ s) i)) ∧
                    ∀ s i,
                      let address := outputBase + 4 * (s.val * n + i.val)
                      let read := fun a => _root_.BitVec.toNat (final.2.2 (word a))
                      read address = (tileIn s i).1.val ∧
                      read (address + 1) = (tileIn s i).2.val ∧
                      read (address + 2) = (tileOut s i).1.val ∧
                      read (address + 3) = (tileOut s i).2.val
) :=
(by
  exact LCRFinish.endpoint (LCRFinish.driverSupplier (LCRFinish.roundSupplier LCRFinish.stepSupplier)))
