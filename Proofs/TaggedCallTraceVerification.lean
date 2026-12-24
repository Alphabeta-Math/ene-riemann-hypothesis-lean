import Mathlib
import Proofs.SortingLongerLists

set_option maxHeartbeats 2000000

/- Source: Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis, § A.6, Eq. (A.7), pp.102–103, paper.tex lines 7759–7791 (CC BY 4.0): https://hexagonmath.org/pdf/2612.02867v1#page=102.
The exact reviewed endpoint is preserved. The actual short sorting network is supplied by the checked local SortingLongerLists theorem implementation. The required circuit combinator closure is locally copied from independently verified Proofs/SignedTraceVerification.lean (SHA256 d391719f9fe7b4afce18e479fede1acb42140fb45340cdcf1b97f5e93699e69b); no theorem from that module is assumed or imported. All definitions, circuitry, typed wiring, chronology, sorted-memory, signs and unique extensions are proved locally; the final semantic congruence reconciles identical literal nested matcher syntax with the factored model. No change to paper or endpoint.
Author-cited OpenAI inspiration only, checked actual source at revision 25d68c071b4859f800ddbe07a3d51f37830104d2:
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Computability/VPVNP/RAMTranscript.lean (Git blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e), localRecords/Validator/validators_iff motivate distinct chronology and memory validators;
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Hierarchy/GridWiringNetwork.lean (blob c67720db8961fde7986b245c540224f329bb5cbe), railPin/source_read/network_eval motivate typed terminal maps.
Apache-2.0: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE (blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64). No outside proof code imported or assumed. Pinned Mathlib https://github.com/leanprover-community/mathlib4, revision 6174942a3eb82a0cae809731eeda21bf09eece8c.
-/
namespace SignedTraceCircuit
abbrev Gate := Fin 16 × Nat × Nat

def eval (inputs : List Bool) (gates : List Gate) : Array Bool :=
  gates.foldl (fun wires gate =>
    let a := wires.getD gate.2.1 false
    let b := wires.getD gate.2.2 false
    wires.push (Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
    (List.toArray (false :: true :: inputs))

def wellFormed (n : Nat) (gates : List Gate) : Prop :=
  ∀ pair ∈ List.zipIdx gates,
    pair.1.2.1 < 2 + n + pair.2 ∧ pair.1.2.2 < 2 + n + pair.2

def bits {n : Nat} (x : BitVec n) : List Bool :=
  List.ofFn (fun i : Fin n => BitVec.getLsbD x i.val)

def wordAt {n : Nat} (wires : Array Bool) (outputs : Fin n → Nat) : BitVec n :=
  BitVec.ofNat n (List.foldl (fun value bit =>
      value + if wires.getD (outputs bit) false then 2 ^ bit.val else 0)
      0 (List.ofFn (fun bit : Fin n => bit)))

structure Circuit (n m : Nat) where
  gates : List Gate
  outputs : Fin m → Nat

def Circuit.valid {n m : Nat} (c : Circuit n m) : Prop :=
  wellFormed n c.gates ∧ ∀ i, c.outputs i < 2 + n + c.gates.length

def Circuit.run {n m : Nat} (c : Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => (eval (List.ofFn x) c.gates).getD (c.outputs i) false

def realizes {n m : Nat} (f : (Fin n → Bool) → Fin m → Bool) (B : Nat) : Prop :=
  ∃ c : Circuit n m, c.valid ∧ c.gates.length ≤ B ∧ ∀ x, c.run x = f x
end SignedTraceCircuit

namespace SignedTraceCircuit
def step (ws : Array Bool) (g : Gate) : Array Bool :=
  ws.push (Nat.testBit g.1.val ((if ws.getD g.2.1 false then 2 else 0)
                           + (if ws.getD g.2.2 false then 1 else 0)))

def wfFrom (base : Nat) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < base + i ∧ gs[i].2.2 < base + i

theorem wf_iff (n : Nat) (gs : List Gate) :
    wellFormed n gs ↔ wfFrom (2+n) gs := by
  constructor
  · intro h i hi
    exact h (gs[i],i) (by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa, ?_⟩
      simp [List.getElem_zipIdx])
  · intro h p hp
    obtain ⟨_, hi, eq⟩ := List.mem_zipIdx hp
    simp at hi eq
    rw [eq]
    exact h p.2 hi

theorem wf_cons (base : Nat) (g : Gate) (gs : List Gate) :
    wfFrom base (g::gs) ↔ g.2.1 < base ∧ g.2.2 < base ∧ wfFrom (base+1) gs := by
  constructor
  · intro h
    have hz := h 0 (by simp)
    refine ⟨by simpa using hz.1, by simpa using hz.2, ?_⟩
    intro i hi
    have hz := h (i+1) (by simp; omega)
    simp only [List.getElem_cons_succ] at hz
    convert hz using 1 <;> omega
  · rintro ⟨ha,hb,h⟩ i hi
    cases i with
    | zero => simpa using And.intro ha hb
    | succ i =>
      have hz := h i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      convert hz using 1 <;> omega

theorem getD_def (a : Array Bool) (i : Nat) :
    a.getD i false = a[i]?.getD false := by simp [Array.getD, Array.getD_getElem?]

theorem step_size (a : Array Bool) (g : Gate) : (step a g).size = a.size+1 := by simp [step]

theorem step_old (a : Array Bool) (g : Gate) {i : Nat} (hi : i<a.size) :
    (step a g).getD i false = a.getD i false := by
  simp [step,getD_def,Array.getD_getElem?,hi,show i<a.size+1 by omega,Array.getElem_push_lt]

theorem fold_size (a : Array Bool) (gs : List Gate) : (gs.foldl step a).size = a.size+gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons,ih,step_size]; omega

theorem fold_old (a : Array Bool) (gs : List Gate) {i : Nat} (hi : i<a.size) :
    (gs.foldl step a).getD i false = a.getD i false := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step a g) (by rw [step_size]; omega), step_old _ _ hi]

def relabel (base dst : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < base then f i else dst + (i-base)

def mapGate (r : Nat → Nat) (g : Gate) : Gate := (g.1,r g.2.1,r g.2.2)

theorem relabel_bound {base dst : Nat} {f : Nat → Nat}
    (hf : ∀ i < base, f i < dst) {i j : Nat} (hi : i < base+j) :
    relabel base dst f i < dst+j := by
  unfold relabel
  split
  · exact lt_of_lt_of_le (hf i ‹_›) (Nat.le_add_right _ _)
  · omega

theorem wf_map {base dst : Nat} (f : Nat → Nat) (gs : List Gate)
    (hf : ∀ i < base, f i < dst) (hg : wfFrom base gs) :
    wfFrom dst (gs.map (mapGate (relabel base dst f))) := by
  intro i hi
  simp only [List.length_map] at hi
  have h := hg i hi
  simp only [List.getElem_map,mapGate]
  exact ⟨relabel_bound hf h.1,relabel_bound hf h.2⟩

theorem wf_append {base : Nat} {gs hs : List Gate}
    (hg : wfFrom base gs) (hh : wfFrom (base+gs.length) hs) :
    wfFrom base (gs++hs) := by
  intro i hi
  by_cases h : i<gs.length
  · rw [List.getElem_append_left h]
    exact hg i h
  · rw [List.getElem_append_right (by omega)]
    have hh := hh (i-gs.length) (by simp at hi; omega)
    convert hh using 1 <;> omega

theorem fold_map (a b : Array Bool) (gs : List Gate) (r : Nat→Nat)
    (hvals : ∀ i<a.size, b.getD (r i) false = a.getD i false)
    (hindex : ∀ i<a.size, r i<b.size)
    (hnew : ∀ j, r (a.size+j)=b.size+j)
    (hg : wfFrom a.size gs) :
    ∀ i < a.size+gs.length,
      ((gs.map (mapGate r)).foldl step b).getD (r i) false =
        (gs.foldl step a).getD i false := by
  induction gs generalizing a b with
  | nil =>
    intro i hi
    exact hvals i (by simpa using hi)
  | cons g gs ih =>
    obtain ⟨hga,hgb,hgs⟩ := (wf_cons a.size g gs).1 hg
    simp only [List.map_cons,List.foldl_cons]
    have hrga := hindex _ hga
    have hrgb := hindex _ hgb
    have hvalue :
        (step b (mapGate r g)).getD b.size false = (step a g).getD a.size false := by
      simp [step,mapGate,getD_def,Array.getD_getElem?,hvals _ hga,hvals _ hgb]
    have hv : ∀ i < (step a g).size,
        (step b (mapGate r g)).getD (r i) false = (step a g).getD i false := by
      intro i hi
      rw [step_size] at hi
      by_cases hlt : i < a.size
      · rw [step_old _ _ (hindex _ hlt), step_old _ _ hlt]
        exact hvals i hlt
      · have he : i=a.size := by omega
        subst i
        rw [show r a.size=b.size by simpa using hnew 0]
        exact hvalue
    have hind : ∀ i<(step a g).size, r i<(step b (mapGate r g)).size := by
      intro i hi
      rw [step_size] at hi ⊢
      by_cases hlt : i<a.size
      · exact lt_trans (hindex i hlt) (by omega)
      · have he : i=a.size := by omega
        subst i
        rw [show r a.size=b.size by simpa using hnew 0]
        omega
    have hn : ∀ j, r ((step a g).size+j)=(step b (mapGate r g)).size+j := by
      intro j
      simp only [step_size]
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hnew (1+j)
    intro i hi
    exact ih (step a g) (step b (mapGate r g)) hv hind hn (by simpa [step_size] using hgs) i (by simp only [step_size,List.length_cons] at hi ⊢; omega)
end SignedTraceCircuit

namespace SignedTraceCircuit

theorem eval_eq_fold (inputs : List Bool) (gates : List Gate) :
    eval inputs gates = gates.foldl step (false :: true :: inputs).toArray := rfl

@[simp] theorem eval_size (inputs : List Bool) (gates : List Gate) :
    (eval inputs gates).size = 2+inputs.length+gates.length := by
  rw [eval_eq_fold,fold_size]
  simp; omega

theorem eval_append (inputs : List Bool) (a b : List Gate) :
    eval inputs (a++b) = b.foldl step (eval inputs a) := by simp [eval_eq_fold,List.foldl_append]

theorem eval_old (inputs : List Bool) (gates : List Gate) {i : Nat} (hi : i<2+inputs.length) :
    (eval inputs gates).getD i false = ((false :: true :: inputs).toArray).getD i false := by
  rw [eval_eq_fold]
  apply fold_old
  simp; omega

theorem const0 (inputs : List Bool) (gates : List Gate) :
    (eval inputs gates).getD 0 false = false := by
  rw [eval_old _ _ (by omega)]
  rfl

theorem const1 (inputs : List Bool) (gates : List Gate) :
    (eval inputs gates).getD 1 false = true := by
  rw [eval_old _ _ (by omega)]
  rfl

theorem input_wire {n : Nat} (x : Fin n → Bool) (gates : List Gate) (i : Fin n) :
    (eval (List.ofFn x) gates).getD (2+i.val) false = x i := by
  rw [eval_old _ _ (by simp)]
  simp only [getD_def,Array.getD_getElem?]
  rw [dif_pos (by simp; have := i.isLt; omega)]
  simp [Nat.add_comm 2 i.val]

def initialMap {k : Nat} (pins : Fin k → Nat) (i : Nat) : Nat :=
  if i < 2 then i else if h : i-2<k then pins ⟨i-2,h⟩ else 0

def splice {n k m p : Nat} (c : Circuit n k) (pins : Fin m → Nat) (d : Circuit m p) :
    Circuit n p :=
  let r := relabel (2+m) (2+n+c.gates.length) (initialMap pins)
  ⟨c.gates++d.gates.map (mapGate r), fun i => r (d.outputs i)⟩

theorem splice_size {n k m p : Nat} (c : Circuit n k) (pins : Fin m → Nat) (d : Circuit m p) :
    (splice c pins d).gates.length = c.gates.length+d.gates.length := by simp [splice]

theorem initMap_bound {m dst : Nat} (pins : Fin m → Nat)
    (hd : 2≤dst) (hp : ∀ i, pins i<dst) :
    ∀ i<2+m, initialMap pins i<dst := by
  intro i hi
  unfold initialMap
  split
  · omega
  · split
    · exact hp _
    · omega

theorem splice_valid {n k m p : Nat} (c : Circuit n k) (pins : Fin m → Nat) (d : Circuit m p)
    (hc : c.valid) (hd : d.valid) (hp : ∀ i, pins i<2+n+c.gates.length) :
    (splice c pins d).valid := by
  constructor
  · apply (wf_iff _ _).2
    exact wf_append ((wf_iff _ _).1 hc.1)
      (wf_map _ _ (initMap_bound pins (by omega) hp) ((wf_iff _ _).1 hd.1))
  · intro i
    rw [splice_size]
    simpa [splice,Nat.add_assoc] using relabel_bound (initMap_bound pins (by omega) hp) (hd.2 i)

theorem splice_eval {n k m p : Nat} (c : Circuit n k) (pins : Fin m → Nat) (d : Circuit m p)
    (hd : d.valid) (hp : ∀ i, pins i<2+n+c.gates.length) (x : Fin n → Bool) :
    (splice c pins d).run x =
      d.run (fun i => (eval (List.ofFn x) c.gates).getD (pins i) false) := by
  let b := eval (List.ofFn x) c.gates
  let y : Fin m → Bool := fun i => b.getD (pins i) false
  let a := (false :: true :: List.ofFn y).toArray
  let r := relabel (2+m) (2+n+c.gates.length) (initialMap pins)
  have ah : a.size=2+m := by simp [a]; omega
  have bh : b.size=2+n+c.gates.length := by simp [b]
  have hvals : ∀ i<a.size, b.getD (r i) false = a.getD i false := by
    intro i hi
    rw [ah] at hi
    have hr : r i = initialMap pins i := if_pos hi
    rw [hr]
    by_cases h : i<2
    · have he : i=0 ∨ i=1 := by omega
      rcases he with rfl|rfl
      · simpa [initialMap,a,b] using const0 (List.ofFn x) c.gates
      · simpa [initialMap,a,b] using const1 (List.ofFn x) c.gates
    · have hz : i-2 < m := by omega
      dsimp [initialMap]
      rw [if_neg h,dif_pos hz]
      change y ⟨i-2,hz⟩ = a.getD i false
      have hh : 2+(i-2)=i := by omega
      have ht := input_wire y [] ⟨i-2,hz⟩
      change a.getD (2+(i-2)) false = y ⟨i-2,hz⟩ at ht
      rw [hh] at ht
      exact ht.symm
  have hind : ∀ i<a.size, r i<b.size := by
    rw [ah,bh]
    intro i hi
    change (if i<2+m then _ else _) < _
    rw [if_pos hi]
    exact initMap_bound pins (by omega) hp i hi
  have hn : ∀ j, r (a.size+j)=b.size+j := by
    rw [ah,bh]
    intro j
    simp only [r,relabel,if_neg (by omega : ¬ 2+m+j<2+m)]
    congr 1
    omega
  funext i
  have h := fold_map a b d.gates r hvals hind hn (by rw [ah]; exact (wf_iff _ _).1 hd.1) (d.outputs i) (by rw [ah]; exact hd.2 i)
  simpa [Circuit.run,splice,eval_append,eval_eq_fold,a,b,y,r] using h

def compose {n m p : Nat} (c : Circuit n m) (d : Circuit m p) : Circuit n p := splice c c.outputs d

theorem compose_valid {n m p : Nat} {c : Circuit n m} {d : Circuit m p}
    (hc : c.valid) (hd : d.valid) : (compose c d).valid :=
  splice_valid _ _ _ hc hd hc.2

theorem compose_run {n m p : Nat} {c : Circuit n m} {d : Circuit m p}
    (hc : c.valid) (hd : d.valid) (x : Fin n → Bool) :
    (compose c d).run x = d.run (c.run x) := splice_eval _ _ _ hd hc.2 x

theorem realizes_comp {n m p : Nat} {f : (Fin n→Bool)→Fin m→Bool}
    {g : (Fin m→Bool)→Fin p→Bool} {B D : Nat}
    (hf : realizes f B) (hg : realizes g D) : realizes (fun x => g (f x)) (B+D) := by
  obtain ⟨c,hc,hB,hf⟩ := hf
  obtain ⟨d,hd,hD,hg⟩ := hg
  refine ⟨compose c d,compose_valid hc hd,?_,?_⟩
  · change (splice c c.outputs d).gates.length ≤ _
    rw [splice_size]; omega
  · intro x
    rw [compose_run hc hd,hf,hg]

def select {n m : Nat} (f : Fin m → Nat) : Circuit n m := ⟨[],f⟩

theorem select_valid {n m : Nat} (f : Fin m → Nat) (hf : ∀ i, f i<2+n) :
    (select (n:=n) f).valid := by
  constructor
  · simp [select,wellFormed]
  · simpa [select] using hf

theorem realizes_input {n m : Nat} (f : Fin m → Fin n) :
    realizes (fun x i => x (f i)) 0 := by
  refine ⟨select (fun i => 2+(f i).val),select_valid _ (fun i => by have := (f i).isLt; omega),by simp [select],?_⟩
  intro x; funext i
  exact input_wire x [] (f i)

theorem realizes_const {n m : Nat} (v : Fin m→Bool) :
    realizes (fun _ : Fin n→Bool => v) 0 := by
  refine ⟨select (fun i => if v i then 1 else 0),select_valid _ (fun i => by split <;> omega),by simp [select],?_⟩
  intro x; funext i; simp only [Circuit.run,select]
  cases hv : v i
  · change (eval (List.ofFn x) []).getD 0 false = false; exact const0 _ _
  · change (eval (List.ofFn x) []).getD 1 false = true; exact const1 _ _

end SignedTraceCircuit

namespace SignedTraceCircuit
def parallel {n m p : Nat} (c : Circuit n m) (d : Circuit n p) : Circuit n (m+p) :=
  let e := splice c (fun i => 2+i.val) d
  ⟨e.gates,Fin.append c.outputs e.outputs⟩

theorem parallel_valid {n m p : Nat} {c : Circuit n m} {d : Circuit n p}
    (hc : c.valid) (hd : d.valid) : (parallel c d).valid := by
  have hh : ∀ i : Fin n, 2+i.val < 2+n+c.gates.length := fun i => by have := i.isLt; omega
  have he := splice_valid c _ d hc hd hh
  constructor
  · exact he.1
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hj := hc.2 j
      simp only [parallel,Fin.append_left,splice_size]
      omega
    · intro j
      simpa only [parallel,Fin.append_right] using he.2 j

theorem parallel_run {n m p : Nat} {c : Circuit n m} {d : Circuit n p}
    (hc : c.valid) (hd : d.valid) (x : Fin n→Bool) :
    (parallel c d).run x = Fin.append (c.run x) (d.run x) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [parallel,Circuit.run,Fin.append_left,splice,eval_append]
    apply fold_old
    simp
    exact hc.2 j
  · intro j
    simp only [parallel,Circuit.run,Fin.append_right]
    have hh : ∀ i : Fin n, 2+i.val < 2+n+c.gates.length := fun i => by have := i.isLt; omega
    have h := congrFun (splice_eval c (fun i => 2+i.val) d hd hh x) j
    simp only [Circuit.run] at h
    rw [h]
    have he : (fun i => (eval (List.ofFn x) c.gates).getD (2+i.val) false) = x := funext (input_wire x c.gates)
    rw [he]

theorem realizes_parallel {n m p : Nat} {f : (Fin n→Bool)→Fin m→Bool}
    {g : (Fin n→Bool)→Fin p→Bool} {B D : Nat} (hf : realizes f B) (hg : realizes g D) :
    realizes (fun x => Fin.append (f x) (g x)) (B+D) := by
  obtain ⟨c,hc,hB,hf⟩ := hf
  obtain ⟨d,hd,hD,hg⟩ := hg
  refine ⟨parallel c d,parallel_valid hc hd,?_,?_⟩
  · change (splice c _ d).gates.length ≤ _
    rw [splice_size]; omega
  · intro x; rw [parallel_run hc hd,hf,hg]

def gateVector {n m : Nat} (t : Fin m → Fin 16) (a b : Fin m→Fin n) : Circuit n m :=
  ⟨List.ofFn (fun i => (t i,2+(a i).val,2+(b i).val)), fun i => 2+n+i.val⟩

theorem gateVector_valid {n m : Nat} (t : Fin m→Fin 16) (a b : Fin m→Fin n) :
    (gateVector t a b).valid := by
  constructor
  · apply (wf_iff _ _).2
    intro i hi
    simp only [gateVector,List.getElem_ofFn]
    have h1 := (a ⟨i,by simpa [gateVector] using hi⟩).isLt
    have h2 := (b ⟨i,by simpa [gateVector] using hi⟩).isLt
    constructor <;> omega
  · intro i
    simp [gateVector]

theorem step_last (a : Array Bool) (g : Gate) :
    (step a g).getD a.size false =
      Nat.testBit g.1.val ((if a.getD g.2.1 false then 2 else 0) + if a.getD g.2.2 false then 1 else 0) := by
  simp [step,Array.getD_getElem?]

theorem fold_gateAt (as : Array Bool) (gs : List Gate) (i : Nat) (hi : i<gs.length) :
    let g := gs[i]
    let pre := (gs.take i).foldl step as
    (gs.foldl step as).getD (as.size+i) false =
      Nat.testBit g.1.val ((if pre.getD g.2.1 false then 2 else 0) + if pre.getD g.2.2 false then 1 else 0) := by
  induction gs generalizing as i with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero =>
      simp only [List.take_zero,List.foldl_nil,List.getElem_cons_zero,List.foldl_cons,Nat.add_zero]
      rw [fold_old _ _ (by rw [step_size]; omega),step_last]
      rfl
    | succ i =>
      simp only [List.take_succ_cons,List.foldl_cons,List.getElem_cons_succ]
      rw [show as.size+(i+1)=(step as g).size+i by rw [step_size]; omega]
      exact ih _ _ (by simpa using hi)

theorem gateVector_run {n m : Nat} (t : Fin m→Fin 16) (a b : Fin m→Fin n)
    (x : Fin n→Bool) :
    (gateVector t a b).run x =
    fun i => Nat.testBit (t i).val ((if x (a i) then 2 else 0) + if x (b i) then 1 else 0) := by
  funext i
  have h := fold_gateAt (false :: true :: List.ofFn x).toArray (gateVector t a b).gates i.val (by simp [gateVector])
  have hs : (false :: true :: List.ofFn x).toArray.size = 2+n := by simp; omega
  simp only [hs,gateVector,List.getElem_ofFn] at h
  change (eval (List.ofFn x) (gateVector t a b).gates).getD (2+n+i.val) false = _
  rw [eval_eq_fold]
  change (List.foldl step (false :: true :: List.ofFn x).toArray (List.ofFn fun i => (t i,2+(a i).val,2+(b i).val))).getD (2+n+i.val) false = _
  rw [h]
  change Nat.testBit (t i).val
    ((if (eval (List.ofFn x) ((gateVector t a b).gates.take i.val)).getD (2+(a i).val) false then 2 else 0) +
    if (eval (List.ofFn x) ((gateVector t a b).gates.take i.val)).getD (2+(b i).val) false then 1 else 0) = _
  rw [input_wire,input_wire]

theorem realizes_gateVector {n m : Nat} (t : Fin m→Fin 16) (a b : Fin m→Fin n) :
    realizes (fun x i => Nat.testBit (t i).val ((if x (a i) then 2 else 0) + if x (b i) then 1 else 0)) m :=
  ⟨gateVector t a b,gateVector_valid t a b,by simp [gateVector],gateVector_run t a b⟩

end SignedTraceCircuit

namespace SignedTraceCircuit
theorem realizes_mono {n m : Nat} {f : (Fin n→Bool)→Fin m→Bool} {B D : Nat}
    (h : realizes f B) (hle : B≤D) : realizes f D := by
  obtain ⟨c,hc,hB,hh⟩ := h
  exact ⟨c,hc,hB.trans hle,hh⟩

theorem realizes_select {n m p : Nat} {f : (Fin n→Bool)→Fin m→Bool} {B : Nat}
    (h : realizes f B) (sel : Fin p→Fin m) :
    realizes (fun x i => f x (sel i)) B := by
  simpa using realizes_comp h (realizes_input sel)

theorem realizes_fan {n m : Nat} (f : (Fin n→Bool)→Fin m→Bool) (B : Nat)
    (h : ∀ i, realizes (fun x (_ : Fin 1) => f x i) B) :
    realizes f (m*B) := by
  induction m with
  | zero =>
    have hz : f = fun _ i => Fin.elim0 i := by funext x i; exact Fin.elim0 i
    rw [hz]
    exact ⟨select (fun i => Fin.elim0 i),select_valid _ (fun i=>Fin.elim0 i),by simp [select],fun x => funext (fun i=>Fin.elim0 i)⟩
  | succ m ih =>
    have h1 := ih (fun x i => f x i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    have h3 := realizes_parallel h1 h2
    have he : (fun x => Fin.append (fun i => f x i.castSucc) (fun _ => f x (Fin.last m))) = f := by
      funext x i
      refine Fin.lastCases ?_ ?_ i
      · exact Fin.append_right (fun i : Fin m => f x i.castSucc) (fun _ : Fin 1 => f x (Fin.last m)) 0
      · intro j
        exact Fin.append_left _ _ j
    rw [he] at h3
    simpa [Nat.succ_mul] using h3

def boolFun2 (t : Fin 16) (a b : Bool) : Bool :=
  Nat.testBit t.val ((if a then 2 else 0) + if b then 1 else 0)

theorem realizes_apply2 {n : Nat} (t : Fin 16) {a b : (Fin n→Bool)→Bool}
    {A B : Nat} (ha : realizes (fun x (_ : Fin 1) => a x) A)
    (hb : realizes (fun x (_ : Fin 1) => b x) B) :
    realizes (fun x (_ : Fin 1) => boolFun2 t (a x) (b x)) (A+B+1) := by
  have hp := realizes_parallel ha hb
  have hg := realizes_gateVector (fun _ : Fin 1=>t) (fun _=> (0 : Fin (1+1))) (fun _=> (1 : Fin (1+1)))
  have hc := realizes_comp hp hg
  have he : (fun x (_ : Fin 1) => t.val.testBit
      ((if Fin.append (fun _ : Fin 1 => a x) (fun _ : Fin 1 => b x) 0 then 2 else 0) +
      if Fin.append (fun _ : Fin 1=>a x) (fun _ : Fin 1 => b x) 1 then 1 else 0)) =
      fun x (_ : Fin 1) => boolFun2 t (a x) (b x) := by
    funext x i; rfl
  exact he ▸ hc

theorem realizes_not {n : Nat} {a : (Fin n→Bool)→Bool} {A : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A) :
    realizes (fun x (_ : Fin 1)=> !a x) (A+1) := by
  have hc := realizes_apply2 (t:=3) ha (realizes_const (n:=n) (m:=1) (fun _=>false))
  have he : (fun x (_ : Fin 1)=>boolFun2 3 (a x) false) = (fun x (_ : Fin 1)=> !a x) := by
    funext x i; cases a x <;> decide
  rw [he] at hc; simpa using hc

theorem realizes_and {n : Nat} {a b : (Fin n→Bool)→Bool} {A B : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B) :
    realizes (fun x (_ : Fin 1)=>a x && b x) (A+B+1) := by
  have hc:=realizes_apply2 (t:=8) ha hb
  have he : (fun x (_ : Fin 1)=>boolFun2 8 (a x) (b x)) = (fun x (_ : Fin 1)=>a x && b x) := by
    funext x i; cases a x <;> cases b x <;> decide
  exact he ▸ hc

theorem realizes_or {n : Nat} {a b : (Fin n→Bool)→Bool} {A B : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B) :
    realizes (fun x (_ : Fin 1)=>a x || b x) (A+B+1) := by
  have hc:=realizes_apply2 (t:=14) ha hb
  have he : (fun x (_ : Fin 1)=>boolFun2 14 (a x) (b x)) = (fun x (_ : Fin 1)=>a x || b x) := by
    funext x i; cases a x <;> cases b x <;> decide
  exact he ▸ hc

theorem realizes_xor {n : Nat} {a b : (Fin n→Bool)→Bool} {A B : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B) :
    realizes (fun x (_ : Fin 1)=>a x ^^ b x) (A+B+1) := by
  have hc:=realizes_apply2 (t:=6) ha hb
  have he : (fun x (_ : Fin 1)=>boolFun2 6 (a x) (b x)) = (fun x (_ : Fin 1)=>a x ^^ b x) := by
    funext x i; cases a x <;> cases b x <;> decide
  exact he ▸ hc

def muxCircuit : Circuit 3 1 := ⟨[(8,2,3),(2,2,4),(14,5,6)],fun _ => 7⟩

theorem muxCircuit_valid : muxCircuit.valid := by
  constructor
  · apply (wf_iff _ _).2
    intro i hi
    have hb : i<3 := hi
    interval_cases i <;> norm_num [muxCircuit]
  · intro i
    change 7<8
    decide

theorem muxCircuit_run (x : Fin 3→Bool) :
    muxCircuit.run x = fun _ => if x 0 then x 1 else x 2 := by
  funext i
  have hx : x = ![x 0,x 1,x 2] := by funext j; fin_cases j <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases i; cases a <;> cases b <;> cases c <;> decide

theorem realizes_mux : realizes (fun (x : Fin 3→Bool) (_ : Fin 1) => if x 0 then x 1 else x 2) 3 :=
  ⟨muxCircuit,muxCircuit_valid,by decide,muxCircuit_run⟩

theorem realizes_applyMux {n : Nat} {a b c : (Fin n→Bool)→Bool} {A B C : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B)
    (hc : realizes (fun x (_ : Fin 1)=>c x) C) :
    realizes (fun x (_ : Fin 1)=> if a x then b x else c x) (A+B+C+3) := by
  have hd := realizes_comp (realizes_parallel (realizes_parallel ha hb) hc) realizes_mux
  have he : (fun x (_ : Fin 1) => if (Fin.append (Fin.append (fun _ : Fin 1=>a x) (fun _ : Fin 1=>b x)) (fun _ : Fin 1=>c x)) 0
      then (Fin.append (Fin.append (fun _ : Fin 1=>a x) (fun _ : Fin 1=>b x)) (fun _ : Fin 1=>c x)) 1
      else (Fin.append (Fin.append (fun _ : Fin 1=>a x) (fun _ : Fin 1=>b x)) (fun _ : Fin 1=>c x)) 2) =
      fun x (_ : Fin 1)=> if a x then b x else c x := by
    funext x i; rfl
  exact he ▸ hd

end SignedTraceCircuit

namespace SignedTraceCircuit
def packNat {n : Nat} (f : Fin n→Bool) : Nat := ∑ i, if f i then 2^i.val else 0

theorem packNat_succ {n : Nat} (f : Fin (n+1)→Bool) :
    packNat f = (f 0).toNat + 2*packNat (fun i => f i.succ) := by
  unfold packNat
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  · cases f 0 <;> rfl
  · apply Finset.sum_congr rfl
    intro i _
    have he : 2^(i.succ).val = 2*2^i.val := by simp [pow_succ,Nat.mul_comm]
    rw [he]
    cases heq : f i.succ <;> simp [heq]

theorem packNat_lt {n : Nat} (f : Fin n→Bool) : packNat f < 2^n := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
    rw [packNat_succ,pow_succ]
    have h := ih (fun i => f i.succ)
    cases f 0 <;> simp at * <;> omega

theorem packNat_bit {n : Nat} (f : Fin n→Bool) (i : Fin n) :
    (packNat f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · rw [packNat_succ]
      cases hf : f 0 <;> simp [hf,Nat.testBit_zero] <;> omega
    · intro j
      rw [packNat_succ]
      change ((f 0).toNat+2*packNat (fun i=>f i.succ)).testBit (j.val+1) = _
      rw [Nat.testBit_add_one]
      have he : ((f 0).toNat+2*packNat (fun i=>f i.succ))/2 = packNat (fun i=>f i.succ) := by
        cases f 0 <;> simp <;> omega
      rw [he]
      exact ih _ j

def pack {n : Nat} (f : Fin n→Bool) : BitVec n := BitVec.ofNat n (packNat f)

@[simp] theorem pack_bit {n : Nat} (f : Fin n→Bool) (i : Fin n) :
    (pack f).getLsbD i.val = f i := by
  rw [pack,BitVec.getLsbD_ofNat,packNat_bit]
  simp [i.isLt]

theorem pack_inverse {n : Nat} (v : BitVec n) : pack (fun i => v.getLsbD i.val) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact pack_bit _ ⟨i,hi⟩

theorem fold_add_sum (f : α→Nat) (l : List α) (a : Nat) :
    l.foldl (fun a i => a + f i) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih,Nat.add_assoc]

theorem wordAt_pack {n : Nat} (wires : Array Bool) (outputs : Fin n→Nat) :
    wordAt wires outputs = pack (fun i => wires.getD (outputs i) false) := by
  unfold wordAt pack packNat
  congr 1
  rw [fold_add_sum,Nat.zero_add,List.map_ofFn,List.sum_ofFn]
  rfl

theorem wordAt_bit {n : Nat} (wires : Array Bool) (outputs : Fin n→Nat) (i : Fin n) :
    (wordAt wires outputs).getLsbD i.val = wires.getD (outputs i) false := by rw [wordAt_pack,pack_bit]

def majorityCircuit : Circuit 3 1 := ⟨[(8,2,3),(8,2,4),(8,3,4),(14,5,6),(14,7,8)],fun _=>9⟩

theorem majorityCircuit_valid : majorityCircuit.valid := by
  constructor
  · apply (wf_iff _ _).2
    intro i hi
    have hb : i<5 := hi
    interval_cases i <;> norm_num [majorityCircuit]
  · intro i; change 9<10; decide

theorem majorityCircuit_run (x : Fin 3→Bool) :
    majorityCircuit.run x = fun _ => Bool.atLeastTwo (x 0) (x 1) (x 2) := by
  funext i
  have hx : x = ![x 0,x 1,x 2] := by funext j; fin_cases j <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases i; cases a <;> cases b <;> cases c <;> decide

theorem realizes_majority : realizes (fun (x : Fin 3→Bool) (_ : Fin 1) =>
    Bool.atLeastTwo (x 0) (x 1) (x 2)) 5 :=
  ⟨majorityCircuit,majorityCircuit_valid,by decide,majorityCircuit_run⟩

theorem realizes_applyMajority {n : Nat} {a b c : (Fin n→Bool)→Bool} {A B C : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B)
    (hc : realizes (fun x (_ : Fin 1)=>c x) C) :
    realizes (fun x (_ : Fin 1)=> Bool.atLeastTwo (a x) (b x) (c x)) (A+B+C+5) := by
  have hd := realizes_comp (realizes_parallel (realizes_parallel ha hb) hc) realizes_majority
  exact hd

def wordInput {w : Nat} (x : Fin (w+w)→Bool) : BitVec w × BitVec w :=
  (pack (fun i=>x (i.castAdd w)), pack (fun i=>x (Fin.natAdd w i)))

theorem realizes_leftBit {w i : Nat} :
    realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.getLsbD i) 0 := by
  by_cases hi : i<w
  · have h := realizes_input (fun _ : Fin 1 => (⟨i,hi⟩ : Fin w).castAdd w)
    have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.getLsbD i) =
        fun x _ => x ((⟨i,hi⟩ : Fin w).castAdd w) := by funext x j; exact pack_bit _ ⟨i,hi⟩
    rw [he]; exact h
  · have h := realizes_const (n:=w+w) (m:=1) (fun _=>false)
    simpa [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi)] using h

theorem realizes_rightBit {w i : Nat} :
    realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).2.getLsbD i) 0 := by
  by_cases hi : i<w
  · have h := realizes_input (fun _ : Fin 1 => Fin.natAdd w (⟨i,hi⟩ : Fin w))
    have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).2.getLsbD i) =
        fun x _ => x (Fin.natAdd w (⟨i,hi⟩ : Fin w)) := by funext x j; exact pack_bit _ ⟨i,hi⟩
    rw [he]; exact h
  · have h := realizes_const (n:=w+w) (m:=1) (fun _=>false)
    simpa [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi)] using h

theorem realizes_carry {w : Nat} (i : Nat) (b : Bool) :
    realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => BitVec.carry i (wordInput x).1 (wordInput x).2 b) (5*i) := by
  induction i with
  | zero =>
    simpa [BitVec.carry_zero] using realizes_const (n:=w+w) (m:=1) (fun _=>b)
  | succ i ih =>
    have h := realizes_applyMajority (realizes_leftBit (w:=w) (i:=i)) (realizes_rightBit (w:=w) (i:=i)) ih
    simpa [BitVec.carry_succ,Nat.mul_succ] using h

theorem realizes_wordAdd (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => fun i : Fin w => ((wordInput x).1+(wordInput x).2).getLsbD i.val)
      (w*(5*w+2)) := by
  apply realizes_fan
  intro i
  have h := realizes_xor (realizes_leftBit (w:=w) (i:=i.val))
    (realizes_xor (realizes_rightBit (w:=w) (i:=i.val)) (realizes_carry (w:=w) i.val false))
  have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1+(wordInput x).2).getLsbD i.val) =
      fun x _ => (wordInput x).1.getLsbD i.val ^^ ((wordInput x).2.getLsbD i.val ^^ BitVec.carry i.val (wordInput x).1 (wordInput x).2 false) := by
    funext x j; exact BitVec.getLsbD_add i.isLt _ _
  rw [he]
  apply realizes_mono h
  have hi := i.isLt
  omega

end SignedTraceCircuit

namespace SignedTraceCircuit
def wordBits {w : Nat} (v : BitVec w) : Fin w→Bool := fun i => v.getLsbD i.val

@[simp] theorem wordInput_append {w : Nat} (a b : BitVec w) :
    wordInput (Fin.append (wordBits a) (wordBits b)) = (a,b) := by
  simp only [wordInput,Fin.append_left,Fin.append_right,wordBits,pack_inverse]

theorem realizes_wordAnd (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => fun i : Fin w =>
      ((wordInput x).1 &&& (wordInput x).2).getLsbD i.val) w := by
  have h := realizes_gateVector (fun _ : Fin w=>8) (fun i=>i.castAdd w) (fun i=>Fin.natAdd w i)
  have he : (fun x i => (8 : Nat).testBit ((if x (i.castAdd w) then 2 else 0)+if x (Fin.natAdd w i) then 1 else 0)) =
      (fun x i => ((wordInput x).1 &&& (wordInput x).2).getLsbD i.val) := by
    funext x i
    rw [BitVec.getLsbD_and,show (wordInput x).1.getLsbD i.val = x (i.castAdd w) by exact pack_bit _ i,
      show (wordInput x).2.getLsbD i.val = x (Fin.natAdd w i) by exact pack_bit _ i]
    cases x (i.castAdd w) <;> cases x (Fin.natAdd w i) <;> decide
  exact he ▸ h

theorem realizes_wordOr (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => fun i : Fin w =>
      ((wordInput x).1 ||| (wordInput x).2).getLsbD i.val) w := by
  have h := realizes_gateVector (fun _ : Fin w=>14) (fun i=>i.castAdd w) (fun i=>Fin.natAdd w i)
  have he : (fun x i => (14 : Nat).testBit ((if x (i.castAdd w) then 2 else 0)+if x (Fin.natAdd w i) then 1 else 0)) =
      (fun x i => ((wordInput x).1 ||| (wordInput x).2).getLsbD i.val) := by
    funext x i
    rw [BitVec.getLsbD_or,show (wordInput x).1.getLsbD i.val = x (i.castAdd w) by exact pack_bit _ i,
      show (wordInput x).2.getLsbD i.val = x (Fin.natAdd w i) by exact pack_bit _ i]
    cases x (i.castAdd w) <;> cases x (Fin.natAdd w i) <;> decide
  exact he ▸ h

theorem realizes_wordXor (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => fun i : Fin w =>
      ((wordInput x).1 ^^^ (wordInput x).2).getLsbD i.val) w := by
  have h := realizes_gateVector (fun _ : Fin w=>6) (fun i=>i.castAdd w) (fun i=>Fin.natAdd w i)
  have he : (fun x i => (6 : Nat).testBit ((if x (i.castAdd w) then 2 else 0)+if x (Fin.natAdd w i) then 1 else 0)) =
      (fun x i => ((wordInput x).1 ^^^ (wordInput x).2).getLsbD i.val) := by
    funext x i
    rw [BitVec.getLsbD_xor,show (wordInput x).1.getLsbD i.val = x (i.castAdd w) by exact pack_bit _ i,
      show (wordInput x).2.getLsbD i.val = x (Fin.natAdd w i) by exact pack_bit _ i]
    cases x (i.castAdd w) <;> cases x (Fin.natAdd w i) <;> decide
  exact he ▸ h

theorem realizes_wordNot (w : Nat) :
    realizes (fun x : Fin w→Bool => wordBits (~~~pack x)) w := by
  have h := realizes_gateVector (fun _ : Fin w=>3) (fun i=>i) (fun i=>i)
  have he : (fun (x : Fin w→Bool) (i : Fin w) => (3 : Nat).testBit ((if x i then 2 else 0)+if x i then 1 else 0)) =
      (fun x => wordBits (~~~pack x)) := by
    funext x i
    rw [wordBits,BitVec.getLsbD_not,pack_bit]
    have hi := i.isLt
    simp [hi]; cases x i <;> decide
  exact he ▸ h

theorem realizes_word_comp {n w B A D : Nat} {a b : (Fin n→Bool) → BitVec w}
    {op : BitVec w→BitVec w→BitVec w}
    (ha : realizes (fun x => wordBits (a x)) A)
    (hb : realizes (fun x => wordBits (b x)) B)
    (hop : realizes (fun x : Fin (w+w)→Bool => wordBits (op (wordInput x).1 (wordInput x).2)) D) :
    realizes (fun x => wordBits (op (a x) (b x))) (A+B+D) := by
  have h := realizes_comp (realizes_parallel ha hb) hop
  simpa only [wordInput_append] using h

theorem realizes_word_not_comp {n w A : Nat} {a : (Fin n→Bool)→BitVec w}
    (ha : realizes (fun x => wordBits (a x)) A) :
    realizes (fun x => wordBits (~~~a x)) (A+w) := by
  have h := realizes_comp ha (realizes_wordNot w)
  change realizes (fun x => wordBits (~~~pack (fun i=> (a x).getLsbD i.val))) (A+w) at h
  simpa only [pack_inverse] using h

theorem realizes_wordLeft (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits (wordInput x).1) 0 := by
  have h := realizes_input (fun i : Fin w=>i.castAdd w)
  have he : (fun x : Fin (w+w)→Bool => wordBits (wordInput x).1) = fun x i => x (i.castAdd w) := by
    funext x i; exact pack_bit _ i
  rw [he]; exact h

theorem realizes_wordRight (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits (wordInput x).2) 0 := by
  have h := realizes_input (fun i : Fin w=>Fin.natAdd w i)
  have he : (fun x : Fin (w+w)→Bool => wordBits (wordInput x).2) = fun x i => x (Fin.natAdd w i) := by
    funext x i; exact pack_bit _ i
  rw [he]; exact h

theorem realizes_wordSub (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1-(wordInput x).2))
      (w+2*(w*(5*w+2))) := by
  have hnot := realizes_word_not_comp (realizes_wordRight w)
  have hneg := realizes_word_comp hnot (realizes_const (n:=w+w) (wordBits (1 : BitVec w))) (realizes_wordAdd w)
  have h := realizes_word_comp (realizes_wordLeft w) hneg (realizes_wordAdd w)
  simpa [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add, two_mul,Nat.add_assoc] using h

theorem realizes_wordUlt (w : Nat) : realizes
    (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.ult (wordInput x).2) (6*w+1) := by
  have hnot := realizes_word_not_comp (realizes_wordRight w)
  have hcarry := realizes_comp (realizes_parallel (realizes_wordLeft w) hnot) (realizes_carry (w:=w) w true)
  have h := realizes_not hcarry
  have he : (fun x : Fin (w+w)→Bool => fun j : Fin 1 =>
     !BitVec.carry w (wordInput (Fin.append (wordBits (wordInput x).1) (wordBits (~~~(wordInput x).2)))).1
       (wordInput (Fin.append (wordBits (wordInput x).1) (wordBits (~~~(wordInput x).2)))).2 true) =
    (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.ult (wordInput x).2) := by
    funext x j
    rw [wordInput_append]
    let a := (wordInput x).1
    let b := (wordInput x).2
    change (!BitVec.carry w a (~~~b) true) = a.ult b
    rw [BitVec.ult_eq_decide]
    unfold BitVec.carry
    rw [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt (~~~b).isLt,BitVec.toNat_not]
    have ha := a.isLt
    have hb := b.isLt
    simp only [Bool.toNat_true]
    by_cases ht : a.toNat<b.toNat
    · have hn : ¬ a.toNat+(2^w-1-b.toNat)+1 ≥ 2^w := by omega
      simp [ht,hn]
    · have hp : a.toNat+(2^w-1-b.toNat)+1 ≥ 2^w := by omega
      simp [ht,hp]
  rw [he] at h
  apply realizes_mono h
  omega

theorem realizes_wordSlt (w : Nat) : realizes
    (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.slt (wordInput x).2) (6*w+3) := by
  have h1 := realizes_leftBit (w:=w) (i:=w-1)
  have h2 := realizes_rightBit (w:=w) (i:=w-1)
  have h := realizes_xor (realizes_xor h1 h2) (realizes_wordUlt w)
  simpa [BitVec.slt_eq_ult,BitVec.msb_eq_getLsbD_last, Nat.add_assoc,Nat.add_comm 1] using h

end SignedTraceCircuit

namespace SignedTraceCircuit
theorem realizes_all {n m : Nat} (f : (Fin n→Bool)→Fin m→Bool) (B : Nat)
    (h : ∀ i, realizes (fun x (_ : Fin 1)=>f x i) B) :
    realizes (fun x (_ : Fin 1)=>decide (∀ i, f x i=true)) (m*(B+1)) := by
  induction m with
  | zero =>
    simpa using realizes_const (n:=n) (m:=1) (fun _=>true)
  | succ m ih =>
    have h1 := ih (fun x i=>f x i.succ) (fun i=>h i.succ)
    have h2 := realizes_and (h 0) h1
    have he : (fun x (_ : Fin 1) => f x 0 && decide (∀ i : Fin m, f x i.succ=true)) =
      fun x (_ : Fin 1)=>decide (∀ i : Fin (m+1), f x i=true) := by
      funext x j
      apply Bool.eq_iff_iff.2
      simp [Fin.forall_fin_succ]
    rw [he] at h2
    exact realizes_mono h2 (by rw [Nat.succ_mul]; omega)

theorem realizes_any {n m : Nat} (f : (Fin n→Bool)→Fin m→Bool) (B : Nat)
    (h : ∀ i, realizes (fun x (_ : Fin 1)=>f x i) B) :
    realizes (fun x (_ : Fin 1)=>decide (∃ i, f x i=true)) (m*(B+1)) := by
  induction m with
  | zero =>
    simpa using realizes_const (n:=n) (m:=1) (fun _=>false)
  | succ m ih =>
    have h1 := ih (fun x i=>f x i.succ) (fun i=>h i.succ)
    have h2 := realizes_or (h 0) h1
    have he : (fun x (_ : Fin 1) => f x 0 || decide (∃ i : Fin m, f x i.succ=true)) =
      fun x (_ : Fin 1)=>decide (∃ i : Fin (m+1), f x i=true) := by
      funext x j
      apply Bool.eq_iff_iff.2
      simp [Fin.exists_fin_succ]
    rw [he] at h2
    exact realizes_mono h2 (by rw [Nat.succ_mul]; omega)

theorem realizes_wordEq (w : Nat) : realizes
    (fun x : Fin (w+w)→Bool=> fun _ : Fin 1 => (wordInput x).1 == (wordInput x).2) (2*w) := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool=> fun _ : Fin 1 =>
      (wordInput x).1.getLsbD i.val == (wordInput x).2.getLsbD i.val) 1 := by
    intro i
    have hd:=realizes_apply2 (t:=9) (realizes_leftBit (w:=w) (i:=i.val)) (realizes_rightBit (w:=w) (i:=i.val))
    have he : (fun x : Fin (w+w)→Bool=> fun _ : Fin 1=>boolFun2 9 ((wordInput x).1.getLsbD i.val) ((wordInput x).2.getLsbD i.val)) =
        fun x _=> (wordInput x).1.getLsbD i.val == (wordInput x).2.getLsbD i.val := by
      funext x j
      cases (wordInput x).1.getLsbD i.val <;> cases (wordInput x).2.getLsbD i.val <;> decide
    rw [he] at hd
    simpa using hd
  have hh := realizes_all _ 1 h
  have he : (fun x : Fin (w+w)→Bool=> fun _ : Fin 1=>decide (∀ i : Fin w, ((wordInput x).1.getLsbD i.val == (wordInput x).2.getLsbD i.val)=true)) =
      fun x _=> (wordInput x).1 == (wordInput x).2 := by
    funext x j
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq,beq_iff_eq]
    constructor
    · intro h
      exact BitVec.eq_of_getLsbD_eq (fun i hi=>h ⟨i,hi⟩)
    · intro h i; rw [h]
  rw [he] at hh
  simpa [Nat.mul_comm] using hh

theorem realizes_eqConst {n w : Nat} {a : (Fin n→Bool)→BitVec w} {A : Nat}
    (ha : realizes (fun x=>wordBits (a x)) A) (c : BitVec w) :
    realizes (fun x (_ : Fin 1)=>a x == c) (A+2*w) := by
  simpa only [wordInput_append,Nat.add_zero] using
    realizes_comp (realizes_parallel ha (realizes_const (n:=n) (wordBits c))) (realizes_wordEq w)

theorem width_le_twoPow (w : Nat) : w≤2^w := by
  induction w with
  | zero => simp
  | succ n ih =>
    have h : 0<2^n := by positivity
    rw [pow_succ]
    omega

theorem realizes_decodeShift {w : Nat} (i : Nat) :
    realizes (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>
      (wordInput x).1.getLsbD ((wordInput x).2.toNat + i)) (w*(2*w+2)) := by
  have h : ∀ k : Fin w, realizes (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>
      ((wordInput x).2 == BitVec.ofNat w k.val) && (wordInput x).1.getLsbD (k.val+i)) (2*w+1) := by
    intro k
    simpa using realizes_and (realizes_eqConst (realizes_wordRight w) (BitVec.ofNat w k.val))
      (realizes_leftBit (w:=w) (i:=k.val+i))
  have hh := realizes_any _ (2*w+1) h
  have he : (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>decide (∃ k : Fin w,
        (((wordInput x).2 == BitVec.ofNat w k.val) && (wordInput x).1.getLsbD (k.val+i))=true)) =
      fun x _=> (wordInput x).1.getLsbD ((wordInput x).2.toNat+i) := by
    funext x j
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨k,hk,hb⟩
      rw [hk,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (width_le_twoPow w))]
      exact hb
    · intro h
      have hk : (wordInput x).2.toNat < w := by
        by_contra! hh
        rw [BitVec.getLsbD_of_ge _ _ (by omega)] at h; cases h
      refine ⟨⟨_,hk⟩,?_,h⟩
      symm
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (wordInput x).2.isLt]
  rw [he] at hh
  simpa [Nat.add_assoc] using hh

end SignedTraceCircuit

namespace SignedTraceCircuit
theorem realizes_wordUshr (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool=>wordBits ((wordInput x).1.ushiftRight (wordInput x).2.toNat)) (w*(w*(2*w+2))) := by
  apply realizes_fan
  intro i
  have he : (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>wordBits ((wordInput x).1.ushiftRight (wordInput x).2.toNat) i) =
      fun x _ => (wordInput x).1.getLsbD ((wordInput x).2.toNat+i.val) := by
    funext x j
    exact BitVec.getLsbD_ushiftRight _ _ _
  rw [he]; exact realizes_decodeShift i.val

theorem realizes_dynamicBit (w : Nat) : realizes
    (fun x : Fin (w+w)→Bool=>fun _ : Fin 1 => (wordInput x).1.getLsbD (wordInput x).2.toNat) (w*(2*w+2)) := by
  simpa using realizes_decodeShift (w:=w) 0

theorem realizes_shiftLeftBit (w : Nat) (i : Fin w) :
    realizes (fun x : Fin (w+w)→Bool=>fun _ : Fin 1 =>
      ((wordInput x).1.shiftLeft (wordInput x).2.toNat).getLsbD i.val) (w*(2*w+2)) := by
  have h : ∀ k : Fin w, realizes (fun x : Fin (w+w)→Bool=>fun _ : Fin 1 =>
      ((wordInput x).2 == BitVec.ofNat w k.val) && (if k.val ≤ i.val then (wordInput x).1.getLsbD (i.val-k.val) else false)) (2*w+1) := by
    intro k
    by_cases hk : k.val ≤ i.val
    · simpa [hk] using realizes_and (realizes_eqConst (realizes_wordRight w) (BitVec.ofNat w k.val))
        (realizes_leftBit (w:=w) (i:=i.val-k.val))
    · have h0 := realizes_const (n:=w+w) (m:=1) (fun _=>false)
      simpa [hk] using realizes_and (realizes_eqConst (realizes_wordRight w) (BitVec.ofNat w k.val)) h0
  have hh := realizes_any _ (2*w+1) h
  have he : (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>decide (∃ k : Fin w,
        (((wordInput x).2 == BitVec.ofNat w k.val) && (if k.val ≤ i.val then (wordInput x).1.getLsbD (i.val-k.val) else false))=true)) =
      fun x _=> ((wordInput x).1.shiftLeft (wordInput x).2.toNat).getLsbD i.val := by
    funext x j
    change _ = (((wordInput x).1) <<< ((wordInput x).2.toNat)).getLsbD i.val
    rw [BitVec.getLsbD_shiftLeft]
    apply Bool.eq_iff_iff.2
    simp [i.isLt, Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨k,hk,hb⟩
      rw [hk,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (width_le_twoPow w))]
      have hki : k.val ≤ i.val := hb.1
      exact ⟨by omega,hb.2⟩
    · rintro ⟨hk,hb⟩
      have hki : (wordInput x).2.toNat ≤ i.val := by omega
      have hkw : (wordInput x).2.toNat<w := lt_of_le_of_lt hki i.isLt
      refine ⟨⟨_,hkw⟩,?_,⟨hki,hb⟩⟩
      symm
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (wordInput x).2.isLt]
  rw [he] at hh
  simpa [Nat.add_assoc] using hh

theorem realizes_wordShl (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.shiftLeft (wordInput x).2.toNat))
      (w*(w*(2*w+2))) := realizes_fan _ _ (realizes_shiftLeftBit w)

end SignedTraceCircuit

namespace SignedTraceCircuit
theorem realizes_smallIndex (w i : Nat) : realizes
    (fun x : Fin (w+w)→Bool => fun _ : Fin 1=>decide ((wordInput x).2.toNat+i<w)) (w*(2*w+1)) := by
  have h : ∀ k : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1=>
      if k.val+i<w then (wordInput x).2 == BitVec.ofNat w k.val else false) (2*w) := by
    intro k
    by_cases hk : k.val+i<w
    · simpa [hk] using realizes_eqConst (realizes_wordRight w) (BitVec.ofNat w k.val)
    · simpa [hk] using realizes_mono (realizes_const (n:=w+w) (m:=1) (fun _=>false)) (by omega : 0≤2*w)
  have hh := realizes_any _ (2*w) h
  have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1=>
      decide (∃ k : Fin w, (if k.val+i<w then (wordInput x).2 == BitVec.ofNat w k.val else false)=true)) =
      fun x _ => decide ((wordInput x).2.toNat+i<w) := by
    funext x j
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk⟩
      split at hk
      · rename_i hki
        have hb : (wordInput x).2 = BitVec.ofNat w k.val := by simpa using hk
        rw [hb,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (width_le_twoPow w))]
        exact hki
      · contradiction
    · intro h
      have hk : (wordInput x).2.toNat<w := by omega
      refine ⟨⟨_,hk⟩,?_⟩
      rw [if_pos h,beq_iff_eq]
      symm
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (wordInput x).2.isLt]
  rwa [he] at hh

theorem realizes_wordSshr (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.sshiftRight (wordInput x).2.toNat))
      (w*(w*(2*w+1)+w*(2*w+2)+3)) := by
  apply realizes_fan
  intro i
  have h := realizes_applyMux (realizes_smallIndex w i.val) (realizes_decodeShift (w:=w) i.val) (realizes_leftBit (w:=w) (i:=w-1))
  have he : (fun x : Fin (w+w)→Bool=>fun _ : Fin 1 =>
      if decide ((wordInput x).2.toNat+i.val<w) then (wordInput x).1.getLsbD ((wordInput x).2.toNat+i.val)
      else (wordInput x).1.getLsbD (w-1)) =
      fun x _=>wordBits ((wordInput x).1.sshiftRight (wordInput x).2.toNat) i := by
    funext x j
    rw [wordBits,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    simp [i.isLt,show ¬w ≤ i.val by omega]
  rw [he] at h
  simpa using h

end SignedTraceCircuit

namespace SignedTraceCircuit

def origInput {w : Nat} (z : Fin ((w+w)+w)→Bool) : Fin (w+w)→Bool :=
  fun i => z (i.castAdd w)

def accumInput {w : Nat} (z : Fin ((w+w)+w)→Bool) : BitVec w :=
  pack (fun i => z (Fin.natAdd (w+w) i))

@[simp] theorem orig_append {w : Nat} (x : Fin (w+w)→Bool) (r : BitVec w) :
    origInput (Fin.append x (wordBits r)) = x := by
  funext i; exact Fin.append_left _ _ i

@[simp] theorem accum_append {w : Nat} (x : Fin (w+w)→Bool) (r : BitVec w) :
    accumInput (Fin.append x (wordBits r)) = r := by
  simp only [accumInput,Fin.append_right,wordBits]
  exact pack_inverse r

def mulTerm {w : Nat} (k : Nat) (x : Fin (w+w)→Bool) : BitVec w :=
  if (wordInput x).2.getLsbD k then (wordInput x).1 <<< k else 0

theorem realizes_mulTerm (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool=>wordBits (mulTerm k x)) w := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool=>fun _ : Fin 1=>
      (wordInput x).2.getLsbD k && (if k ≤ i.val then (wordInput x).1.getLsbD (i.val-k) else false)) 1 := by
    intro i
    by_cases hki : k ≤ i.val
    · simpa [hki] using realizes_and (realizes_rightBit (w:=w) (i:=k)) (realizes_leftBit (w:=w) (i:=i.val-k))
    · simpa [hki] using realizes_and (realizes_rightBit (w:=w) (i:=k)) (realizes_const (n:=w+w) (m:=1) (fun _=>false))
  have he : (fun x : Fin (w+w)→Bool=>fun i : Fin w=>
      (wordInput x).2.getLsbD k && (if k ≤ i.val then (wordInput x).1.getLsbD (i.val-k) else false)) =
      fun x=>wordBits (mulTerm k x) := by
    funext x i
    unfold mulTerm wordBits
    by_cases hg : (wordInput x).2.getLsbD k=true
    · rw [if_pos hg,BitVec.getLsbD_shiftLeft]
      by_cases hh : k ≤ i.val <;> simp [hg,i.isLt,hh,show ¬i.val<k ↔ k ≤ i.val by omega]
    · simp [show (wordInput x).2.getLsbD k=false by simpa using hg]
  have hh := realizes_fan _ 1 h
  rw [he] at hh
  simpa using hh

theorem realizes_mulStep (w k : Nat) :
    realizes (fun z : Fin ((w+w)+w)→Bool=>wordBits (accumInput z+mulTerm k (origInput z)))
      (w+w*(5*w+2)) := by
  have ha : realizes (fun z : Fin ((w+w)+w)→Bool=>wordBits (accumInput z)) 0 := by
    have h := realizes_input (fun i : Fin w=>Fin.natAdd (w+w) i)
    have he : (fun z : Fin ((w+w)+w)→Bool=>wordBits (accumInput z)) =
        fun z i => z (Fin.natAdd (w+w) i) := by funext z i; exact pack_bit _ i
    rw [he]; exact h
  have hb : realizes (fun z : Fin ((w+w)+w)→Bool=>wordBits (mulTerm k (origInput z))) w := by
    have h := realizes_comp (realizes_input (fun i : Fin (w+w)=>i.castAdd w)) (realizes_mulTerm w k)
    have he : (fun z : Fin ((w+w)+w)→Bool=>wordBits (mulTerm k (origInput z))) =
        fun z=>wordBits (mulTerm k (fun i : Fin (w+w)=>z (i.castAdd w))) := rfl
    rw [he]
    simpa only [Nat.zero_add] using h
  simpa using realizes_word_comp ha hb (realizes_wordAdd w)

def mulAcc {w : Nat} (x : Fin (w+w)→Bool) : Nat→BitVec w
  | 0 => 0
  | k+1 => mulAcc x k + mulTerm k x

theorem realizes_mulAcc (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool=>wordBits (mulAcc x k)) (k*(w+w*(5*w+2))) := by
  induction k with
  | zero => simpa [mulAcc] using realizes_const (n:=w+w) (wordBits (0 : BitVec w))
  | succ k ih =>
    have h := realizes_comp (realizes_parallel (realizes_input (n:=w+w) id) ih) (realizes_mulStep w k)
    simpa [orig_append,accum_append,mulAcc,Nat.succ_mul,Nat.add_comm] using h

theorem shiftLeft_as_mul {w : Nat} (a : BitVec w) (k : Nat) :
    (a <<< k) = a * BitVec.ofNat w (2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul,BitVec.toNat_ofNat]
  exact (Nat.mul_mod _ _ _).trans (by rw [Nat.mod_eq_of_lt a.isLt])

theorem mulAcc_formula {w : Nat} (x : Fin (w+w)→Bool) (k : Nat) :
    mulAcc x k = (wordInput x).1 * BitVec.ofNat w
      (∑ j ∈ Finset.range k, if (wordInput x).2.getLsbD j then 2^j else 0) := by
  induction k with
  | zero => simp [mulAcc]
  | succ k ih =>
    rw [mulAcc,ih,Finset.sum_range_succ,BitVec.ofNat_add,BitVec.mul_add]
    congr 1
    unfold mulTerm
    by_cases h : (wordInput x).2.getLsbD k=true
    · simp [h,shiftLeft_as_mul]
    · have hh : (wordInput x).2.getLsbD k=false := by simpa using h
      simp [hh]

theorem mulAcc_full {w : Nat} (x : Fin (w+w)→Bool) :
    mulAcc x w = (wordInput x).1*(wordInput x).2 := by
  rw [mulAcc_formula,← Fin.sum_univ_eq_sum_range]
  change _ * pack (wordBits (wordInput x).2) = _
  have h := pack_inverse (wordInput x).2
  exact congrArg ((wordInput x).1 * ·) h

theorem realizes_wordMul (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool=>wordBits ((wordInput x).1*(wordInput x).2))
        (w*(w+w*(5*w+2))) := by
  simpa only [mulAcc_full] using realizes_mulAcc w w

end SignedTraceCircuit

namespace SignedTraceCircuit
theorem realizes_boolEq {n : Nat} {a b : (Fin n→Bool)→Bool} {A B : Nat}
    (ha : realizes (fun x (_ : Fin 1)=>a x) A)
    (hb : realizes (fun x (_ : Fin 1)=>b x) B) :
    realizes (fun x (_ : Fin 1)=>a x == b x) (A+B+1) := by
  have hc:=realizes_apply2 (t:=9) ha hb
  have he : (fun x (_ : Fin 1)=>boolFun2 9 (a x) (b x)) = (fun x (_ : Fin 1)=>a x == b x) := by
    funext x i; cases a x <;> cases b x <;> decide
  exact he ▸ hc

theorem realizes_wordMux {n w A B C : Nat}
    {s : (Fin n→Bool)→Bool} {a b : (Fin n→Bool)→BitVec w}
    (hs : realizes (fun x (_ : Fin 1)=>s x) A)
    (ha : realizes (fun x=>wordBits (a x)) B)
    (hb : realizes (fun x=>wordBits (b x)) C) :
    realizes (fun x=>wordBits (if s x then a x else b x)) (w*(A+B+C+3)) := by
  apply realizes_fan
  intro i
  have hf := realizes_select ha (fun _ : Fin 1=>i)
  have hg := realizes_select hb (fun _ : Fin 1=>i)
  have h := realizes_applyMux hs hf hg
  have he : (fun x (_ : Fin 1)=>wordBits (if s x then a x else b x) i) =
      fun x _=>if s x then wordBits (a x) i else wordBits (b x) i := by
    funext x j; cases s x <;> rfl
  rw [he]; exact h

end SignedTraceCircuit
namespace SignedTraceAssembly
open SignedTraceCircuit
abbrev Bits (n : Nat) := Fin n → Bool

theorem realizes_stages {n m : Nat} {initial : Bits n → Bits m}
    {B : Nat} (hinit : realizes initial B)
    (fs : List ((Bits m → Bits m) × Nat))
    (hfs : ∀ f ∈ fs, realizes f.1 f.2) :
    realizes (fun x => fs.foldl (fun y f => f.1 y) (initial x))
      (B + (fs.map Prod.snd).sum) := by
  induction fs generalizing initial B with
  | nil => simpa using hinit
  | cons f fs ih =>
    have hf := hfs f (by simp)
    have h' := realizes_comp hinit hf
    have hh : ∀ g ∈ fs, realizes g.1 g.2 := fun g hg => hfs g (by simp [hg])
    simpa [Nat.add_assoc] using ih h' hh

theorem split_core_boundary {n k p B D : Nat}
    {f : Bits n → Bits k} {g : Bits (n+k) → Bits p}
    (hf : realizes f B) (hg : realizes g D) :
    ∃ (core boundary : List Gate) (coreOut : Fin k → Nat) (boundaryOut : Fin p → Nat),
      wellFormed n (core++boundary) ∧
      core.length ≤ B ∧ boundary.length ≤ D ∧
      (∀ i, coreOut i < 2+n+core.length) ∧
      (∀ i, boundaryOut i < 2+n+(core++boundary).length) ∧
      ∀ (x : Bits n),
        (fun i => (eval (List.ofFn x) core).getD (coreOut i) false) = f x ∧
        (fun i => (eval (List.ofFn x) (core++boundary)).getD (boundaryOut i) false) =
          g (Fin.append x (f x)) := by
  obtain ⟨c,hc,hB,hf'⟩ := hf
  obtain ⟨d,hd,hD,hg'⟩ := hg
  let pins : Fin (n+k) → Nat := Fin.addCases (fun i => 2+i.val) c.outputs
  let whole := splice c pins d
  let r := relabel (2+(n+k)) (2+n+c.gates.length) (initialMap pins)
  let boundary := d.gates.map (mapGate r)
  have hpins : ∀ i, pins i < 2+n+c.gates.length := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hj := j.isLt
      simp only [pins, Fin.addCases_left]
      omega
    · intro j
      simp only [pins, Fin.addCases_right]
      exact hc.2 j
  have hw := splice_valid c pins d hc hd hpins
  have hwhole : whole.gates = c.gates ++ boundary := rfl
  refine ⟨c.gates,boundary,c.outputs,whole.outputs,?_,hB,?_,hc.2,?_,?_⟩
  · exact hw.1
  · simpa [boundary] using hD
  · intro i
    exact hw.2 i
  · intro x
    refine ⟨hf' x,?_⟩
    change whole.run x = _
    rw [show whole = splice c pins d from rfl, splice_eval c pins d hd hpins,
      hg']
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [pins, Fin.addCases_left, Fin.append_left]
      exact input_wire x c.gates j
    · intro j
      simp only [pins, Fin.addCases_right, Fin.append_right]
      exact congrFun (hf' x) j

end SignedTraceAssembly
namespace SignedTraceAssembly
open SignedTraceCircuit

def flatten {k m : Nat} (v : Fin k → Bits m) : Bits (k*m) := fun j =>
  let ij := finProdFinEquiv.symm j
  v ij.1 ij.2

@[simp] theorem flatten_pair {k m : Nat} (v : Fin k → Bits m) (i : Fin k) (j : Fin m) :
    flatten v (finProdFinEquiv (i,j)) = v i j := by
  simp only [flatten, Equiv.symm_apply_apply]

/-- A finite family of vector-realizers with exactly additive cost. -/
theorem realizes_fin_family {n m k : Nat} (fs : Fin k → Bits n → Bits m)
    (B : Fin k → Nat)
    (h : ∀ i, realizes (fs i) (B i)) :
    realizes (fun x => flatten (fun i => fs i x)) (∑ i, B i) := by
  induction k with
  | zero =>
    have he : (fun x : Bits n => flatten (fun i : Fin 0 => fs i x)) =
        (fun _ : Bits n => (fun i : Fin (0*m) => Fin.elim0 (Fin.cast (Nat.zero_mul m) i))) := by
      funext x i
      exact Fin.elim0 (Fin.cast (Nat.zero_mul m) i)
    rw [he]
    simpa using realizes_const (n:=n) (fun i : Fin (0*m) => Fin.elim0 (Fin.cast (Nat.zero_mul m) i))
  | succ k ih =>
    have hA := ih (fun i => fs i.castSucc) (fun i => B i.castSucc) (fun i => h i.castSucc)
    have hB := h (Fin.last k)
    have hpair := realizes_parallel hA hB
    let castIndex : Fin ((k+1)*m) → Fin (k*m+m) := Fin.cast (Nat.succ_mul k m)
    have hv := realizes_comp hpair (realizes_input castIndex)
    have he : (fun x i => Fin.append (flatten (fun j : Fin k => fs j.castSucc x)) (fs (Fin.last k) x)
         (castIndex i)) = (fun x : Bits n => flatten (fun j => fs j x)) := by
      funext x i
      obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
      rw [flatten_pair]
      refine Fin.lastCases ?_ ?_ j
      · have hj : castIndex (finProdFinEquiv (Fin.last k,l)) =
            Fin.natAdd (k*m) l := by
          apply Fin.ext
          simp [castIndex, Fin.val_natAdd, Nat.mul_comm, Nat.add_comm]
        rw [hj,Fin.append_right]
      · intro j
        have hj : castIndex (finProdFinEquiv (j.castSucc,l)) =
            Fin.castAdd m (finProdFinEquiv (j,l)) := by
          apply Fin.ext
          simp [castIndex]
        rw [hj, Fin.append_left, flatten_pair]
    rw [he] at hv
    simpa [Fin.sum_univ_castSucc] using hv

/-- Same for an arbitrary fixed finite child index type. -/
theorem realizes_family {I : Type} [Fintype I] {n m : Nat}
    (fs : I → Bits n → Bits m) (B : I → Nat)
    (h : ∀ i, realizes (fs i) (B i)) :
    realizes (fun x => Fin.append x
      (flatten (fun j : Fin (Fintype.card I) => fs ((Fintype.equivFin I).symm j) x)))
      (∑ i, B i) := by
  have hfamily := realizes_fin_family
    (fun j => fs ((Fintype.equivFin I).symm j))
    (fun j => B ((Fintype.equivFin I).symm j))
    (fun j => h _)
  have hpar := realizes_parallel (realizes_input (n:=n) (m:=n) id) hfamily
  simpa [Fintype.sum_equiv (Fintype.equivFin I).symm] using hpar

end SignedTraceAssembly
namespace SignedTraceExpr
open SignedTraceCircuit SignedTraceAssembly
abbrev Cell (w : Nat) := BitVec w × Bool

def encode {w : Nat} (c : Cell w) : Bits (w+1) :=
  fun i => Fin.lastCases c.2 (fun j => c.1.getLsbD j.val) i

def decode {w : Nat} (b : Bits (w+1)) : Cell w :=
  (SignedTraceCircuit.pack (fun i : Fin w => b i.castSucc), b (Fin.last w))

@[simp] theorem decode_encode {w : Nat} (c : Cell w) : decode (encode c) = c := by
  rcases c with ⟨c,b⟩
  simp [decode, encode]
  exact pack_inverse c

@[simp] theorem encode_decode {w : Nat} (b : Bits (w+1)) : encode (decode b) = b := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [encode,decode,Fin.append_right]
  · intro j
    simp [encode,decode]
    exact pack_bit (fun i : Fin w => b i.castSucc) j
def inputCell {w n : Nat} (x : Bits (n*(w+1))) (i : Fin n) : Cell w :=
  decode (fun j => x (finProdFinEquiv (i,j)))

end SignedTraceExpr
namespace SignedTraceExtra
open SignedTraceCircuit SignedTraceAssembly
def pickWord {k w : Nat} (x : Bits (k*w)) (i : Fin k) : BitVec w :=
  pack (fun j => x (finProdFinEquiv (i,j)))
@[simp] theorem pick_flat {k w : Nat} (f : Fin k → BitVec w) (i : Fin k) :
    pickWord (flatten (fun j => wordBits (f j))) i = f i := by
  simp only [pickWord, flatten_pair,wordBits,pack_inverse]
theorem pick_real {k w : Nat} (i : Fin k) :
    realizes (fun x : Bits (k*w) => wordBits (pickWord x i)) 0 := by
  have he : (fun x : Bits (k*w) => wordBits (pickWord x i)) =
      (fun x j => x (finProdFinEquiv (i,j))) := by
    funext x j; exact pack_bit _ _
  rw [he]; exact realizes_input _
theorem wordPred {n w A B D : Nat} {a b : Bits n → BitVec w} {f : BitVec w → BitVec w → Bool}
    (ha : realizes (fun x => wordBits (a x)) A)
    (hb : realizes (fun x => wordBits (b x)) B)
    (hf : realizes (fun x : Bits (w+w) => fun _ : Fin 1 => f (wordInput x).1 (wordInput x).2) D) :
    realizes (fun x => fun _ : Fin 1 => f (a x) (b x)) (A+B+D) := by
  simpa only [wordInput_append] using realizes_comp (realizes_parallel ha hb) hf
theorem wordBit {n w A : Nat} {a : Bits n → BitVec w} (ha : realizes (fun x => wordBits (a x)) A) (i : Nat) :
    realizes (fun x => fun _ : Fin 1 => (a x).getLsbD i) A := by
  by_cases h : i<w
  · exact realizes_select ha (fun _ => ⟨i,h⟩)
  · have he : (fun x : Bits n => fun _ : Fin 1 => (a x).getLsbD i) = fun _ _ => false := by
      funext x j; exact BitVec.getLsbD_of_ge (a x) i (by omega)
    rw [he]; exact realizes_mono (realizes_const _) (Nat.zero_le _)
theorem shiftConcatReal {n w A B : Nat} {a : Bits n → BitVec w} {b : Bits n → Bool}
    (ha : realizes (fun x => wordBits (a x)) A)
    (hb : realizes (fun x => fun _ : Fin 1 => b x) B) :
    realizes (fun x => wordBits ((a x).shiftConcat (b x))) (w*(A+B)) := by
  apply realizes_fan
  intro i
  by_cases hi : i.val=0
  · have he : (fun x : Bits n => fun _ : Fin 1 => wordBits ((a x).shiftConcat (b x)) i) = fun x _ => b x := by
      funext x j; rw [wordBits, BitVec.getLsbD_shiftConcat]; simp only [i.isLt, decide_true, Bool.true_and, hi, if_true, if_false]
      all_goals try simp [show 0 < w by have := i.isLt; omega]
    rw [he]; exact realizes_mono hb (by omega)
  · have he : (fun x : Bits n => fun _ : Fin 1 => wordBits ((a x).shiftConcat (b x)) i) = fun x _ => (a x).getLsbD (i.val-1) := by
      funext x j; rw [wordBits, BitVec.getLsbD_shiftConcat]; simp only [i.isLt, decide_true, Bool.true_and, hi, if_true, if_false]
    rw [he]; exact realizes_mono (wordBit ha _) (by omega)
end SignedTraceExtra
namespace SignedTraceExtra
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
theorem cellWord (w : Nat) (i : Fin 3) :
    realizes (fun x : Bits (3*(w+1)) => wordBits (inputCell x i).1) 0 := by
  have he : (fun x : Bits (3*(w+1)) => wordBits (inputCell x i).1) = fun x j => x (finProdFinEquiv (i,j.castSucc)) := by
    funext x j; exact pack_bit _ _
  rw [he]; exact realizes_input _
theorem cellFlag (w : Nat) (i : Fin 3) :
    realizes (fun x : Bits (3*(w+1)) => fun _ : Fin 1 => (inputCell x i).2) 0 :=
  realizes_input (fun _ => finProdFinEquiv (i,Fin.last w))
theorem cellReal {n w A B : Nat} {a : Bits n → BitVec w} {b : Bits n → Bool}
    (ha : realizes (fun x => wordBits (a x)) A) (hb : realizes (fun x => fun _ : Fin 1 => b x) B) :
    realizes (fun x => encode (a x,b x)) (A+B) := by
  have h := realizes_parallel ha hb
  have he : (fun x => Fin.append (wordBits (a x)) (fun _ : Fin 1 => b x)) = fun x => encode (a x,b x) := by
    funext x i
    refine Fin.lastCases ?_ ?_ i
    · rw [encode, Fin.lastCases_last, show Fin.last w = Fin.natAdd w (0 : Fin 1) by rfl, Fin.append_right]
    · intro j; rw [encode, Fin.lastCases_castSucc, show j.castSucc = j.castAdd 1 by rfl, Fin.append_left]; rfl
  rw [he] at h; exact h

theorem flagMux {n A B C : Nat} {s b c : Bits n → Bool}
    (hs : realizes (fun x => fun _ : Fin 1 => s x) A)
    (hb : realizes (fun x => fun _ : Fin 1 => b x) B)
    (hc : realizes (fun x => fun _ : Fin 1 => c x) C) :
    realizes (fun x => fun _ : Fin 1 => if s x then b x else c x) (A+B+C+3) :=
  realizes_applyMux hs hb hc

end SignedTraceExtra
namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
theorem bit_pin {n : Nat} (i : Fin n) :
    realizes (fun x (_ : Fin 1) => x i) 0 := realizes_input (fun _ => i)
theorem word_pins {n m : Nat} (f : Fin m → Fin n) :
    realizes (fun x => wordBits (pack (fun j => x (f j)))) 0 := by
  have he : (fun x : Bits n => wordBits (pack (fun j => x (f j)))) = fun x i => x (f i) := by
    funext x i; exact pack_bit _ i
  rw [he]; exact realizes_input f

theorem extract_pins {n m a b : Nat} (f : Fin m → Fin n) (h : a+b ≤ m) :
    realizes (fun x => wordBits ((pack (fun j => x (f j))).extractLsb' a b)) 0 := by
  let g : Fin b → Fin n := fun i => f ⟨a+i.val,by have := i.isLt; omega⟩
  have he : (fun x : Bits n => wordBits ((pack (fun j => x (f j))).extractLsb' a b)) =
      fun x i => x (g i) := by
    funext x i
    simp only [wordBits,BitVec.getLsbD_extractLsb', i.isLt, Bool.true_and]
    have hi : a+i.val < m := by have := i.isLt; omega
    exact pack_bit _ ⟨a+i.val,hi⟩
  rw [he]
  exact realizes_input g

theorem word_eq {n w A B : Nat} {a b : Bits n → BitVec w}
    (ha : realizes (fun x => wordBits (a x)) A) (hb : realizes (fun x => wordBits (b x)) B) :
    realizes (fun x (_ : Fin 1) => a x == b x) (A+B+2*w) := by
  simpa only [wordInput_append] using realizes_comp (realizes_parallel ha hb) (realizes_wordEq w)

theorem word_ult {n w A B : Nat} {a b : Bits n → BitVec w}
    (ha : realizes (fun x => wordBits (a x)) A) (hb : realizes (fun x => wordBits (b x)) B) :
    realizes (fun x (_ : Fin 1) => (a x).ult (b x)) (A+B+(6*w+1)) := by
  simpa only [wordInput_append] using realizes_comp (realizes_parallel ha hb) (realizes_wordUlt w)

end TraceGlobal
namespace TaggedChrono
noncomputable section
variable (registers extraAccesses w : Nat)
abbrev slots := extraAccesses + 1

abbrev Register := _root_.Fin (registers + 1)

abbrev inputCount := registers + 4 + (slots extraAccesses)

abbrev ExprLabel := _root_.Sum (_root_.Fin (inputCount registers extraAccesses)) (_root_.Fin 18)

abbrev ExprArity (label : (ExprLabel registers extraAccesses)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    ExprArity) label

abbrev Expr := _root_.WType (ExprArity registers extraAccesses)

abbrev Update := ((Register registers) → (Expr registers extraAccesses)) × (Expr registers extraAccesses)

abbrev StepLabel := _root_.Sum (Update registers extraAccesses) (_root_.Sum (Expr registers extraAccesses) (_root_.Sum (Expr registers extraAccesses) (_root_.Option ((Expr registers extraAccesses) × (Expr registers extraAccesses)))))

abbrev StepArity (label : (StepLabel registers extraAccesses)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Update := (Register → Expr) × Expr
    let StepLabel := _root_.Sum Update (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
    let StepArity (label : StepLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
      | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
    StepArity) label

variable (processor : WType (StepArity registers extraAccesses))
variable (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
abbrev Word := _root_.BitVec w

abbrev stateWidth := (registers + 1) * w

abbrev State := _root_.BitVec (stateWidth registers w)

abbrev Configuration := (State registers w) × _root_.Bool

abbrev Event := (Word w) × (Word w) × _root_.Option (Word w)

abbrev registerAt (state : (State registers w)) (r : (Register registers)) : (Word w) :=
  _root_.BitVec.extractLsb' (r.val * w) w state

abbrev registerState (f : (Register registers) → (Word w)) : (State registers w) :=
  _root_.BitVec.ofNat (stateWidth registers w)
    (_root_.List.foldl (fun packed r =>
      packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
      0 (_root_.List.ofFn (fun r : (Register registers) => r)))

abbrev Cell := (Word w) × _root_.Bool

abbrev evaluate (inputs : _root_.List (Cell w)) : (Expr registers extraAccesses) → (Cell w) :=
  _root_.WType.elim (Cell w) (fun node =>
    match node with
    | ⟨_root_.Sum.inl index, _⟩ =>
      _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
    | ⟨_root_.Sum.inr opcode, args⟩ =>
      let a := args 0
      let b := args 1
      let c := args 2
      match opcode.val with
      | 0 => (0, false)
      | 1 => (_root_.BitVec.not a.1, !a.2)
      | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
      | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
      | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
      | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
      | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
      | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
      | 8 => (a.1 + b.1, false)
      | 9 => (a.1 - b.1, false)
      | 10 => (0, a.1 == b.1)
      | 11 => (0, _root_.BitVec.ult a.1 b.1)
      | 12 => (0, _root_.BitVec.slt a.1 b.1)
      | 13 => if a.2 then b else c
      | 14 => (if a.2 then 1 else 0, a.2)
      | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
      | 16 => (a.1, a.2 == b.2)
      | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))

abbrev evalAt (entry : (Configuration registers w)) (clock instruction : (Word w))
    (replies : _root_.List (Word w)) : (Expr registers extraAccesses) → (Cell w) :=
  let registersAndSign :=
    _root_.List.ofFn (fun r : (Register registers) => ((registerAt registers w) entry.1 r, false)) ++ [(0, entry.2)]
  let replyCells := _root_.List.ofFn (fun i : _root_.Fin (slots extraAccesses) =>
    match _root_.GetElem?.getElem? replies i.val with
    | _root_.Option.none => ((0 : (Word w)), false)
    | _root_.Option.some response => (response, true))
  (evaluate registers extraAccesses w) (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)

abbrev halted (config : (Configuration registers w)) := ((evalAt registers extraAccesses w) config 0 0 [] haltExpr).2

abbrev accepted (config : (Configuration registers w)) : _root_.Bool :=
  (halted registers extraAccesses w haltExpr) config && ((evalAt registers extraAccesses w) config 0 0 [] acceptExpr).2

abbrev pc (config : (Configuration registers w)) : (Word w) := _root_.BitVec.extractLsb' 0 w config.1

abbrev runInstruction (entry : (Configuration registers w)) (clock : (Word w)) (choice : _root_.Option (Word w))
    (readOld : _root_.List (Event w) → (Word w) → (Word w)) : _root_.Option ((Configuration registers w) × _root_.List (Event w)) :=
  let instruction := readOld [] ((pc registers w) entry)
  let Result := _root_.Option ((Configuration registers w) × _root_.List (Event w))
  let run := _root_.WType.elim (_root_.List (Word w) → _root_.List (Event w) → _root_.Bool → Result)
    (fun node replies events usedGuess =>
      let readExpr := (evalAt registers extraAccesses w) entry clock instruction replies
      let access (next : _root_.List (Word w) → _root_.List (Event w) → _root_.Bool → Result)
          (address : (Word w)) (written : _root_.Option (Word w)) : Result :=
        if _root_.List.length events < (slots extraAccesses) then
          let old := readOld events address
          let response := if _root_.Option.isSome written then (0 : (Word w)) else old
          next (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
        else _root_.Option.none
      match node with
      | ⟨_root_.Sum.inl (nextRegisters, nextSign), _⟩ =>
        if usedGuess = _root_.Option.isSome choice then
          let exit := ((registerState registers w) (fun r => (readExpr (nextRegisters r)).1), (readExpr nextSign).2)
          _root_.Option.some (exit, events)
        else _root_.Option.none
      | ⟨_root_.Sum.inr (_root_.Sum.inl guard), next⟩ =>
        next (readExpr guard).2 replies events usedGuess
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inl address)), next⟩ =>
        access (next ()) (readExpr address).1 _root_.Option.none
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr (_root_.Option.some (address, word)))), next⟩ =>
        access (next ()) (readExpr address).1 (_root_.Option.some (readExpr word).1)
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr _root_.Option.none)), next⟩ =>
        match usedGuess, choice with
        | false, _root_.Option.some word => next () (replies ++ [word]) events true
        | _, _ => _root_.Option.none) processor
  if (halted registers extraAccesses w haltExpr) entry then _root_.Option.none
  else run [] [((pc registers w) entry, instruction, _root_.Option.none)] false

abbrev writeEvent (memory : (Word w) → (Word w)) (event : (Event w)) (address : (Word w)) : (Word w) :=
  if address = event.1 then _root_.Option.getD event.2.2 (memory address)
  else memory address

abbrev Step := (Configuration registers w) × _root_.Option (Word w) × (Configuration registers w) × _root_.List (Event w)

abbrev Execution := (Configuration registers w) × ((Word w) → (Word w)) × _root_.List (Step registers w)

abbrev bits {n : _root_.Nat} (x : _root_.BitVec n) :=
  _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)

abbrev pack {n : _root_.Nat} (bit : _root_.Fin n → _root_.Bool) : _root_.BitVec n :=
  _root_.BitVec.ofNat n
    (_root_.List.foldl (fun x i => x + (if bit i then 2 ^ i.val else 0)) 0
      (_root_.List.ofFn (fun i : _root_.Fin n => i)))

variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
abbrev MemoryWrite := (Word w) × _root_.Sum (Word w) (_root_.Fin inputWords)

abbrev fixedWrites (image : _root_.List (_root_.Option (Word w) × (Word w))) :
    _root_.List (MemoryWrite w inputWords) :=
  _root_.List.filterMap (fun (address, word) =>
    address.map (fun a => (a, _root_.Sum.inl word))) image

abbrev inputWrites : _root_.List (MemoryWrite w inputWords) :=
  _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
    (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))

abbrev writes := (fixedWrites w inputWords) program ++ (inputWrites w inputWords inputAddress) ++ (fixedWrites w inputWords) advice

abbrev initCount := (writes w program advice inputWords inputAddress).length

abbrev loadedLength := program.length + inputWords + advice.length

variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
abbrev timeWidth := 1 + _root_.Nat.clog 2 ((initCount w program advice inputWords inputAddress) + cap * (slots extraAccesses))

abbrev accessWidth := 2 + 3 * w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev rowWidth := 4 + w + 2 * (stateWidth registers w) + (slots extraAccesses) * (accessWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev Access := _root_.BitVec (accessWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev Row := _root_.BitVec (rowWidth registers extraAccesses w program advice inputWords inputAddress cap)

abbrev Trace := (_root_.Fin (initCount w program advice inputWords inputAddress) → (Access extraAccesses w program advice inputWords inputAddress cap)) × (_root_.Fin cap → (Row registers extraAccesses w program advice inputWords inputAddress cap))

abbrev TraceBit := _root_.Sum (_root_.Fin (initCount w program advice inputWords inputAddress) × _root_.Fin (accessWidth extraAccesses w program advice inputWords inputAddress cap))
  (_root_.Fin cap × _root_.Fin (rowWidth registers extraAccesses w program advice inputWords inputAddress cap))

abbrev Input := _root_.Fin inputWords → (Word w)

abbrev sourceWord (input : (Input w inputWords)) (bank : _root_.Fin 3)
    (index : _root_.Nat) : _root_.Option (Word w) :=
  match bank.val with
  | 0 => (_root_.GetElem?.getElem? program index).map _root_.Prod.snd
  | 1 => (_root_.GetElem?.getElem? (_root_.List.ofFn input) index)
  | _ => (_root_.GetElem?.getElem? advice index).map _root_.Prod.snd

abbrev initialState (input : (Input w inputWords)) : (State registers w) :=
  (registerState registers w) (fun r =>
    let supplied := (resetSource r).bind (fun (bank, index) => (sourceWord w program advice inputWords) input bank index)
    supplied.getD ((evaluate registers extraAccesses w) [] (resetExpr r)).1)

abbrev initWrites (input : (Input w inputWords)) : _root_.List ((Word w) × (Word w)) :=
  _root_.List.ofFn (fun i : _root_.Fin (initCount w program advice inputWords inputAddress) =>
    let (address, source) := (writes w program advice inputWords inputAddress).get (initOrder i)
    (address, _root_.Sum.elim (fun word => word) input source))

abbrev initialMemoryAndEvents (input : (Input w inputWords)) : ((Word w) → (Word w)) × _root_.List (Event w) :=
  _root_.List.foldl (fun (memory, events) (address, word) =>
    let event : (Event w) := (address, memory address, _root_.Option.some word)
    ((writeEvent w) memory event, events ++ [event]))
    ((fun _ => 0), []) ((initWrites w program advice inputWords inputAddress initOrder) input)

abbrev execute (input : (Input w inputWords))
    (choices : _root_.List (_root_.Option (Word w))) : _root_.Option (Execution registers w) :=
  if choices.length ≤ cap then
    _root_.List.foldl (fun result choice =>
      _root_.Option.bind result (fun (entry, memory, steps) =>
        _root_.Option.bind
          ((runInstruction registers extraAccesses w processor haltExpr) entry (_root_.BitVec.ofNat w steps.length) choice
            (fun earlier address => (_root_.List.foldl (writeEvent w) memory earlier) address))
          (fun (exit, events) =>
            _root_.Option.some (exit, _root_.List.foldl (writeEvent w) memory events,
              steps ++ [(entry, choice, exit, events)]))))
      (_root_.Option.some (((initialState registers extraAccesses w resetExpr program advice inputWords resetSource) input, false), ((initialMemoryAndEvents w program advice inputWords inputAddress initOrder) input).1, []))
      choices
  else _root_.Option.none

abbrev recordMatches (a : (Access extraAccesses w program advice inputWords inputAddress cap)) (serial : _root_.Nat) (event : (Event w)) : Prop :=
  _root_.BitVec.getLsbD a 0 = true ∧
  _root_.BitVec.getLsbD a 1 = _root_.Option.isSome event.2.2 ∧
  _root_.BitVec.extractLsb' 2 w a = event.1 ∧
  _root_.BitVec.toNat (_root_.BitVec.extractLsb' (2 + w) (timeWidth extraAccesses w program advice inputWords inputAddress cap) a) = serial ∧
  _root_.BitVec.extractLsb' (2 + w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)) w a = event.2.1 ∧
  _root_.BitVec.extractLsb' (2 + 2 * w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)) w a =
    _root_.Option.getD event.2.2 event.2.1

abbrev represents (input : (Input w inputWords)) (t : (Trace registers extraAccesses w program advice inputWords inputAddress cap)) (run : (Execution registers w)) : Prop :=
  (∀ i : _root_.Fin (initCount w program advice inputWords inputAddress),
    match _root_.GetElem?.getElem? ((initialMemoryAndEvents w program advice inputWords inputAddress initOrder) input).2 i.val with
    | _root_.Option.none => False
    | _root_.Option.some event => (recordMatches extraAccesses w program advice inputWords inputAddress cap) (t.1 i) i.val event) ∧
  ∀ i : _root_.Fin cap,
    let r := t.2 i
    match _root_.GetElem?.getElem? run.2.2 i.val with
    | _root_.Option.none => r = 0
    | _root_.Option.some (entry, choice, exit, events) =>
      _root_.BitVec.getLsbD r 0 = true ∧
      _root_.BitVec.getLsbD r 1 = _root_.Option.isSome choice ∧
      _root_.BitVec.extractLsb' 2 w r = _root_.Option.getD choice 0 ∧
      _root_.BitVec.getLsbD r (2 + w) = entry.2 ∧
      _root_.BitVec.getLsbD r (3 + w) = exit.2 ∧
      _root_.BitVec.extractLsb' (4 + w) (stateWidth registers w) r = entry.1 ∧
      _root_.BitVec.extractLsb' (4 + w + (stateWidth registers w)) (stateWidth registers w) r = exit.1 ∧
      ∀ j : _root_.Fin (slots extraAccesses),
        let a := _root_.BitVec.extractLsb'
          (4 + w + 2 * (stateWidth registers w) + j.val * (accessWidth extraAccesses w program advice inputWords inputAddress cap)) (accessWidth extraAccesses w program advice inputWords inputAddress cap) r
        match _root_.GetElem?.getElem? events j.val with
        | _root_.Option.none => a = 0
        | _root_.Option.some event =>
          (recordMatches extraAccesses w program advice inputWords inputAddress cap) a ((initCount w program advice inputWords inputAddress) + i.val * (slots extraAccesses) + j.val) event

abbrev traceChoices (t : (Trace registers extraAccesses w program advice inputWords inputAddress cap)) : _root_.List (_root_.Option (Word w)) :=
  _root_.List.map (fun r : (Row registers extraAccesses w program advice inputWords inputAddress cap) =>
    if _root_.BitVec.getLsbD r 1 then
      _root_.Option.some (_root_.BitVec.extractLsb' 2 w r)
    else _root_.Option.none)
    (_root_.List.filter (fun r : (Row registers extraAccesses w program advice inputWords inputAddress cap) => _root_.BitVec.getLsbD r 0)
      (_root_.List.ofFn t.2))

end
end TaggedChrono
namespace TaggedChrono
variable {w : Nat}
def memoryConsistent (m : Word w → Word w) : List (Event w) → Prop
  | [] => True
  | e::es => e.2.1 = m e.1 ∧ memoryConsistent (writeEvent w m e) es

def valueChain (v : Word w) : List (Event w) → Prop
  | [] => True
  | e::es => e.2.1 = v ∧ valueChain (e.2.2.getD v) es

def addressEvents (a : Word w) (es : List (Event w)) := es.filter (fun e => e.1 == a)

theorem consistency_iff_chains (m : Word w → Word w) (es : List (Event w)) :
    memoryConsistent m es ↔ ∀ a, valueChain (m a) (addressEvents a es) := by
  classical
  induction es generalizing m with
  | nil => simp [memoryConsistent,addressEvents,valueChain]
  | cons e es ih =>
    constructor
    · rintro ⟨he,ht⟩ a
      have H := (ih (writeEvent w m e)).mp ht a
      by_cases ha : e.1 = a
      · subst a
        simpa [addressEvents, valueChain,writeEvent,he] using H
      · simpa [addressEvents, valueChain,writeEvent,ha,Ne.symm ha] using H
    · intro h
      have he : e.2.1 = m e.1 := by
        have H := h e.1
        have H' : e.2.1 = m e.1 ∧ valueChain (e.2.2.getD (m e.1)) (addressEvents e.1 es) := by simpa [addressEvents,valueChain] using H
        exact H'.1
      refine ⟨he,(ih (writeEvent w m e)).mpr ?_⟩
      intro a
      have H := h a
      by_cases ha : e.1 = a
      · subst a
        have H' : e.2.1 = m e.1 ∧ valueChain (e.2.2.getD (m e.1)) (addressEvents e.1 es) := by
          simpa [addressEvents,valueChain] using H
        simpa [writeEvent] using H'.2
      · simpa [addressEvents,writeEvent,ha,Ne.symm ha] using H

theorem memoryConsistent_append (m : Word w → Word w) (l r : List (Event w)) :
    memoryConsistent m (l++r) ↔ memoryConsistent m l ∧ memoryConsistent (l.foldl (writeEvent w) m) r := by
  induction l generalizing m with
  | nil => simp [memoryConsistent]
  | cons e es ih =>
    simp only [List.cons_append,memoryConsistent,List.foldl_cons,ih,and_assoc]

theorem consistent_single (m : Word w → Word w) (e : Event w) :
    memoryConsistent m [e] ↔ e.2.1 = m e.1 := by simp [memoryConsistent]

theorem read_after (m : Word w → Word w) (e : Event w) (he : e.2.1 = m e.1) :
    writeEvent w m e e.1 = e.2.2.getD e.2.1 := by simp [writeEvent,he]

end TaggedChrono

namespace TaggedChrono
theorem serial_fits (n : Nat) {i : Nat} (hi : i < n) :
    i < 2^(1+Nat.clog 2 n) := by
  have H := Nat.le_pow_clog (b := 2) (by decide) n
  calc i < n := hi
       _ ≤ 2 ^ Nat.clog 2 n := H
       _ ≤ 2 ^ (1+Nat.clog 2 n) := Nat.pow_le_pow_right (by decide) (by omega)

def encodeRecord (w tw : Nat) (serial : Nat) (e : Event w) : BitVec (2+3*w+tw) :=
  BitVec.cast (by omega) (((((e.2.2.getD e.2.1 ++ e.2.1) ++ BitVec.ofNat tw serial) ++ e.1) ++
      BitVec.ofBool e.2.2.isSome) ++ BitVec.ofBool true)

theorem encodeRecord_spec (w tw : Nat) (serial : Nat) (e : Event w) (hs : serial < 2^tw) :
    let a := encodeRecord w tw serial e
    a.getLsbD 0 = true ∧ a.getLsbD 1 = e.2.2.isSome ∧
    a.extractLsb' 2 w = e.1 ∧
    (a.extractLsb' (2+w) tw).toNat = serial ∧
    a.extractLsb' (2+w+tw) w = e.2.1 ∧
    a.extractLsb' (2+2*w+tw) w = e.2.2.getD e.2.1 := by
  dsimp only [encodeRecord]
  simp only [BitVec.getLsbD_cast,BitVec.extractLsb'_cast]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool]; simp
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool]; simp
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    simp [BitVec.extractLsb'_append_eq_right]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    simp [BitVec.extractLsb'_append_eq_right,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hs]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    have hd : 2+w+tw-1-1-w-tw = 0 := by omega
    rw [hd]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    have hd : 2+2*w+tw-1-1-w-tw = w := by omega
    rw [hd]
    exact BitVec.extractLsb'_append_eq_left

end TaggedChrono
namespace TaggedChrono
theorem field_bit_eq {N start len i : Nat} {a b : BitVec N}
    (h : a.extractLsb' start len = b.extractLsb' start len)
    (hi : start ≤ i) (hj : i < start+len) : a.getLsbD i = b.getLsbD i := by
  have he := congrArg (fun x : BitVec len => x.getLsbD (i-start)) h
  simp only [BitVec.getLsbD_extractLsb',show i-start < len by omega, decide_true, Bool.true_and,
    show start+(i-start)=i by omega] at he
  exact he

theorem record_fields_unique {w tw : Nat} {a b : BitVec (2+3*w+tw)}
    (h0 : a.getLsbD 0 = b.getLsbD 0) (h1 : a.getLsbD 1 = b.getLsbD 1)
    (h2 : a.extractLsb' 2 w = b.extractLsb' 2 w)
    (h3 : a.extractLsb' (2+w) tw = b.extractLsb' (2+w) tw)
    (h4 : a.extractLsb' (2+w+tw) w = b.extractLsb' (2+w+tw) w)
    (h5 : a.extractLsb' (2+2*w+tw) w = b.extractLsb' (2+2*w+tw) w) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hz : i=0
  · simpa [hz] using h0
  by_cases ho : i=1
  · simpa [ho] using h1
  by_cases h2i : i<2+w
  · exact field_bit_eq h2 (by omega) (by omega)
  by_cases h3i : i<2+w+tw
  · exact field_bit_eq h3 (by omega) (by omega)
  by_cases h4i : i<2+2*w+tw
  · exact field_bit_eq h4 (by omega) (by omega)
  · exact field_bit_eq h5 (by omega) (by omega)

end TaggedChrono
namespace TaggedChrono
variable {w : Nat}
def recordOracle (records : List (Event w)) (past : List (Event w)) (address : Word w) : Word w :=
  match records[past.length]? with
  | none => 0
  | some e => if address=e.1 then e.2.1 else 0

theorem oracle_next_eq (m : Word w → Word w) (past rest : List (Event w)) (e : Event w)
    (hc : memoryConsistent m (past++e::rest)) :
    recordOracle (past++e::rest) past e.1 = (past.foldl (writeEvent w) m) e.1 := by
  have hm := (memoryConsistent_append m past (e::rest)).mp hc
  have he : e.2.1 = (past.foldl (writeEvent w) m) e.1 := hm.2.1
  simp [recordOracle,List.getElem?_append_right,he]

def chronologicalStep (registers extraAccesses w : Nat)
    (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
    (clock : Nat) (s : Step registers w) : Prop :=
  runInstruction registers extraAccesses w processor haltExpr s.1 (BitVec.ofNat w clock) s.2.1
     (recordOracle s.2.2.2) = some (s.2.2.1,s.2.2.2)

def adjacentSteps (registers w : Nat) (s t : Step registers w) : Prop := s.2.2.1 = t.1

theorem init_fold_consistent (writes : List (Word w × Word w)) (m : Word w → Word w) :
    let p := writes.foldl (fun (memory, events) (address, word) =>
      let event : Event w := (address, memory address, some word)
      (writeEvent w memory event, events ++ [event])) (m,[])
    memoryConsistent m p.2 ∧ p.1 = p.2.foldl (writeEvent w) m ∧ p.2.length = writes.length := by
  let step := fun (p : (Word w → Word w) × List (Event w)) (aw : Word w × Word w) =>
    let e : Event w := (aw.1,p.1 aw.1,some aw.2)
    (writeEvent w p.1 e,p.2++[e])
  have inv : ∀ (p : (Word w → Word w) × List (Event w)) (l : List (Word w × Word w)),
      memoryConsistent m p.2 → p.1 = p.2.foldl (writeEvent w) m →
      ∃ q, q = l.foldl step p ∧ memoryConsistent m q.2 ∧ q.1=q.2.foldl (writeEvent w) m ∧
        q.2.length=p.2.length+l.length := by
    intro p l
    induction l generalizing p with
    | nil =>
      intro hc he
      exact ⟨p,rfl,hc,he,by simp⟩
    | cons a l ih =>
      intro hc he
      have hc' : memoryConsistent m (step p a).2 := by
        apply (memoryConsistent_append m _ _).mpr
        refine ⟨hc,?_⟩
        simp [step,memoryConsistent,← he]
      have he' : (step p a).1=(step p a).2.foldl (writeEvent w) m := by simp [step,List.foldl_append,← he]
      obtain ⟨q,hq,hc'',he'',hlen⟩ := ih (step p a) hc' he'
      exact ⟨q,hq,hc'',he'',by simp [step] at hlen ⊢; omega⟩
  obtain ⟨q,hq,hc,he,hl⟩ := inv (m,[]) writes trivial rfl
  subst q
  exact ⟨hc,he,by simpa using hl⟩

end TaggedChrono
namespace TaggedChrono
variable (extraAccesses w : Nat) (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w)) (cap : Nat)
theorem record_encode_matches (serial : Nat) (e : Event w)
    (hs : serial < initCount w program advice inputWords inputAddress + cap * slots extraAccesses) :
    recordMatches extraAccesses w program advice inputWords inputAddress cap
      (encodeRecord w (timeWidth extraAccesses w program advice inputWords inputAddress cap) serial e) serial e :=
  encodeRecord_spec w _ serial e (serial_fits _ hs)

theorem record_matches_unique
    (a b : Access extraAccesses w program advice inputWords inputAddress cap) (serial : Nat) (e : Event w)
    (ha : recordMatches extraAccesses w program advice inputWords inputAddress cap a serial e)
    (hb : recordMatches extraAccesses w program advice inputWords inputAddress cap b serial e) : a=b := by
  rcases ha with ⟨a0,a1,a2,a3,a4,a5⟩
  rcases hb with ⟨b0,b1,b2,b3,b4,b5⟩
  exact record_fields_unique (a0.trans b0.symm) (a1.trans b1.symm) (a2.trans b2.symm)
    (BitVec.eq_of_toNat_eq (a3.trans b3.symm)) (a4.trans b4.symm) (a5.trans b5.symm)

end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
def oneExecStep (result : Option (Execution registers w)) (choice : Option (Word w)) : Option (Execution registers w) :=
  result.bind (fun (entry, memory, steps) =>
    (runInstruction registers extraAccesses w processor haltExpr entry (BitVec.ofNat w steps.length) choice
      (fun earlier address => (earlier.foldl (writeEvent w) memory) address)).bind
      (fun (exit, events) => some (exit, events.foldl (writeEvent w) memory,
        steps ++ [(entry, choice, exit, events)])))

theorem fold_none (choices : List (Option (Word w))) :
    choices.foldl (oneExecStep registers extraAccesses w processor haltExpr) none = none := by
  induction choices with
  | nil => rfl
  | cons c cs ih => simpa [List.foldl_cons,oneExecStep] using ih

theorem fold_choices (choices : List (Option (Word w))) (start finish : Execution registers w)
    (he : choices.foldl (oneExecStep registers extraAccesses w processor haltExpr) (some start) = some finish) :
    finish.2.2.map (fun s => s.2.1) = start.2.2.map (fun s => s.2.1) ++ choices := by
  induction choices generalizing start with
  | nil =>
    have hs : start=finish := Option.some.inj he
    simp [hs]
  | cons c cs ih =>
    rcases start with ⟨entry,mem,steps⟩
    change cs.foldl _ (oneExecStep registers extraAccesses w processor haltExpr (some (entry,mem,steps)) c) = some finish at he
    cases hr : runInstruction registers extraAccesses w processor haltExpr entry (BitVec.ofNat w steps.length) c
      (fun earlier address => (earlier.foldl (writeEvent w) mem) address) with
    | none =>
      simp only [oneExecStep,Option.bind_some,hr,Option.bind_none] at he
      rw [fold_none] at he
      contradiction
    | some p =>
      rcases p with ⟨exit,events⟩
      simp only [oneExecStep,Option.bind_some,hr] at he
      have H := ih (exit,events.foldl (writeEvent w) mem,steps++[(entry,c,exit,events)]) he
      simpa [List.map_append,List.append_assoc] using H

end TaggedChrono
namespace TaggedChrono
theorem row_fields_unique {w sw slots aw : Nat} (haw : 0 < aw)
    {a b : BitVec (4+w+2*sw+slots*aw)}
    (h0 : a.getLsbD 0 = b.getLsbD 0) (h1 : a.getLsbD 1 = b.getLsbD 1)
    (h2 : a.extractLsb' 2 w=b.extractLsb' 2 w)
    (h3 : a.getLsbD (2+w)=b.getLsbD (2+w))
    (h4 : a.getLsbD (3+w)=b.getLsbD (3+w))
    (h5 : a.extractLsb' (4+w) sw=b.extractLsb' (4+w) sw)
    (h6 : a.extractLsb' (4+w+sw) sw=b.extractLsb' (4+w+sw) sw)
    (h7 : ∀ j : Fin slots, a.extractLsb' (4+w+2*sw+j.val*aw) aw =
                            b.extractLsb' (4+w+2*sw+j.val*aw) aw) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hz : i=0
  · simpa [hz] using h0
  by_cases ho : i=1
  · simpa [ho] using h1
  by_cases h2i : i<2+w
  · exact field_bit_eq h2 (by omega) (by omega)
  by_cases h3i : i=2+w
  · simpa [h3i] using h3
  by_cases h4i : i=3+w
  · simpa [h4i] using h4
  by_cases h5i : i<4+w+sw
  · exact field_bit_eq h5 (by omega) (by omega)
  by_cases h6i : i<4+w+2*sw
  · exact field_bit_eq h6 (by omega) (by omega)
  · let k := (i-(4+w+2*sw))/aw
    have hk : k < slots := by
      dsimp [k]; apply (Nat.div_lt_iff_lt_mul haw).2; omega
    let j : Fin slots := ⟨k,hk⟩
    have he : k*aw+(i-(4+w+2*sw))%aw=i-(4+w+2*sw) := by
      dsimp [k]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hmod := Nat.mod_lt (i-(4+w+2*sw)) haw
    exact field_bit_eq (h7 j) (by change 4+w+2*sw+k*aw ≤ i; omega)
      (by change i < 4+w+2*sw+k*aw+aw; omega)
end TaggedChrono
namespace TaggedChrono
theorem filterMap_ofFn_getElem {α β : Type*} (f : α → Option β) (n : Nat)
    (r : Fin n → α) (l : List β) (hl : l.length ≤ n)
    (h : ∀ i, f (r i) = l[i.val]?) : (List.ofFn r).filterMap f = l := by
  induction n generalizing l with
  | zero =>
    have hz : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp
  | succ n ih =>
    rw [List.ofFn_succ,List.filterMap_cons]
    cases l with
    | nil =>
      have h0 : f (r 0) = none := h 0
      rw [h0]
      exact ih (fun i => r i.succ) [] (by simp) (fun i => h i.succ)
    | cons a l =>
      have h0 : f (r 0) = some a := h 0
      rw [h0]
      change a :: (List.ofFn (fun i => r i.succ)).filterMap f = a :: l
      congr 1
      exact ih (fun i => r i.succ) l (by simp at hl; omega) (fun i => h i.succ)

theorem map_filter_as_filterMap {α β : Type*} (p : α → Bool) (f : α → β) (l : List α) :
    (l.filter p).map f = l.filterMap (fun x => if p x then some (f x) else none) := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h,ih]
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat) (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem traceChoices_of_represents (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (run : Execution registers w)
    (hr : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run)
    (hlen : run.2.2.length ≤ cap) :
    traceChoices registers extraAccesses w program advice inputWords inputAddress cap t =
      run.2.2.map (fun s => s.2.1) := by
  unfold traceChoices
  rw [map_filter_as_filterMap]
  apply filterMap_ofFn_getElem
  · simpa using hlen
  · intro i
    have H := hr.2 i
    rw [List.getElem?_map]
    cases he : run.2.2[i.val]? with
    | none =>
      simp only [he] at H
      simp [H]
    | some st =>
      rcases st with ⟨entry,choice,exit,events⟩
      simp only [he] at H
      rcases H with ⟨ha,hb,hc,_,_,_,_,_⟩
      cases choice <;> simp_all

end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat) (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem represents_unique (input : Input w inputWords)
    (a b : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (run : Execution registers w)
    (ha : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input a run)
    (hb : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input b run) : a=b := by
  apply Prod.ext
  · funext i
    have H := ha.1 i
    have H' := hb.1 i
    cases h : (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? with
    | none => simp [h] at H
    | some e =>
      simp only [h] at H H'
      exact record_matches_unique extraAccesses w program advice inputWords inputAddress cap _ _ _ _ H H'
  · funext i
    have H := ha.2 i
    have H' := hb.2 i
    cases he : run.2.2[i.val]? with
    | none =>
      simp only [he] at H H'
      exact H.trans H'.symm
    | some st =>
      rcases st with ⟨entry,choice,exit,events⟩
      simp only [he] at H H'
      rcases H with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
      rcases H' with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
      apply row_fields_unique (by unfold accessWidth; omega) (a0.trans b0.symm) (a1.trans b1.symm)
        (a2.trans b2.symm) (a3.trans b3.symm) (a4.trans b4.symm) (a5.trans b5.symm) (a6.trans b6.symm)
      intro j
      have H := a7 j
      have H' := b7 j
      cases hj : events[j.val]? with
      | none =>
        simp only [hj] at H H'
        exact H.trans H'.symm
      | some e =>
        simp only [hj] at H H'
        exact record_matches_unique extraAccesses w program advice inputWords inputAddress cap _ _ _ _ H H'
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem execute_choices (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices = some run) :
    choices.length ≤ cap ∧ run.2.2.map (fun s => s.2.1) = choices := by
  unfold execute at he
  split_ifs at he with hc
  · refine ⟨hc,?_⟩
    let start : Execution registers w :=
      ((initialState registers extraAccesses w resetExpr program advice inputWords resetSource input,false),
        (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).1,[])
    have H := fold_choices registers extraAccesses w processor haltExpr choices start run he
    simpa [start] using H

theorem traceChoices_execute (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices = some run)
    (hr : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run) :
    traceChoices registers extraAccesses w program advice inputWords inputAddress cap t = choices := by
  obtain ⟨hc,hm⟩ := execute_choices registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices run he
  have hn := congrArg List.length hm
  simp at hn
  rw [traceChoices_of_represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run hr (by omega), hm]
end TaggedChrono
namespace TaggedChrono
def packWords (w : Nat) : (n : Nat) → (Fin n → BitVec w) → BitVec (n*w)
  | 0, _ => 0
  | n+1, f => BitVec.cast (by simp [Nat.succ_mul]) (packWords w n (fun i => f i.succ) ++ f 0)

theorem packWords_extract (w n : Nat) (f : Fin n → BitVec w) (i : Fin n) :
    (packWords w n f).extractLsb' (i.val*w) w = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [packWords,BitVec.extractLsb'_cast,BitVec.extractLsb'_append_eq_right]
    · simp only [packWords,BitVec.extractLsb'_cast,Fin.val_succ]
      rw [BitVec.extractLsb'_append_eq_of_le (by rw [Nat.add_mul]; omega)]
      rw [show (j.val+1)*w-w=j.val*w by rw [Nat.add_mul]; simp]
      exact ih _ j
end TaggedChrono
namespace TaggedChrono
def encodeRow (w sw slots aw : Nat) (entry exit : BitVec sw × Bool)
    (choice : Option (BitVec w)) (access : Fin slots → BitVec aw) : BitVec (4+w+2*sw+slots*aw) :=
  BitVec.cast (by omega) (((((((packWords aw slots access ++ exit.1) ++ entry.1) ++ BitVec.ofBool exit.2) ++
     BitVec.ofBool entry.2) ++ choice.getD 0) ++ BitVec.ofBool choice.isSome) ++ BitVec.ofBool true)

theorem encodeRow_spec (w sw slots aw : Nat) (entry exit : BitVec sw × Bool)
    (choice : Option (BitVec w)) (access : Fin slots → BitVec aw) :
    let r := encodeRow w sw slots aw entry exit choice access
    r.getLsbD 0 = true ∧ r.getLsbD 1 = choice.isSome ∧ r.extractLsb' 2 w = choice.getD 0 ∧
    r.getLsbD (2+w) = entry.2 ∧ r.getLsbD (3+w) = exit.2 ∧
    r.extractLsb' (4+w) sw = entry.1 ∧ r.extractLsb' (4+w+sw) sw = exit.1 ∧
    ∀ j : Fin slots, r.extractLsb' (4+w+2*sw+j.val*aw) aw = access j := by
  dsimp only [encodeRow]
  simp only [BitVec.getLsbD_cast,BitVec.extractLsb'_cast]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [BitVec.getLsbD_append,BitVec.getLsbD_ofBool]; simp
  · simp only [BitVec.getLsbD_append,BitVec.getLsbD_ofBool]; simp
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega)]
    simp [BitVec.extractLsb'_append_eq_right]
  · simp only [BitVec.getLsbD_append,BitVec.getLsbD_ofBool]
    simp [show 2+w-1-1=w by omega]
  · simp only [BitVec.getLsbD_append,BitVec.getLsbD_ofBool]
    simp [show 3+w-1-1=1+w by omega]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
       BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
       BitVec.extractLsb'_append_eq_of_le (by omega)]
    have he : 4+w-1-1-w-1-1=0 := by omega
    rw [he]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
       BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
       BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega)]
    have he : 4+w+sw-1-1-w-1-1-sw=0 := by omega
    rw [he]
    exact BitVec.extractLsb'_append_eq_right
  · intro j
    rw [BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega),BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega)]
    have he : 4+w+2*sw+j.val*aw-1-1-w-1-1-sw-sw = j.val*aw := by omega
    rw [he]
    exact packWords_extract aw slots access j
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat) (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
def canonicalTrace (input : Input w inputWords) (run : Execution registers w) :
    Trace registers extraAccesses w program advice inputWords inputAddress cap :=
  (fun i => match (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? with
    | none => 0
    | some e => encodeRecord w (timeWidth extraAccesses w program advice inputWords inputAddress cap) i.val e,
   fun i => match run.2.2[i.val]? with
    | none => 0
    | some (entry,choice,exit,events) =>
      encodeRow w (stateWidth registers w) (slots extraAccesses)
       (accessWidth extraAccesses w program advice inputWords inputAddress cap) entry exit choice
       (fun j => match events[j.val]? with
        | none => 0
        | some e => encodeRecord w (timeWidth extraAccesses w program advice inputWords inputAddress cap)
           (initCount w program advice inputWords inputAddress+i.val*slots extraAccesses+j.val) e))

theorem canonical_represents (input : Input w inputWords) (run : Execution registers w) :
    represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input
      (canonicalTrace registers extraAccesses w program advice inputWords inputAddress initOrder cap input run) run := by
  classical
  constructor
  · intro i
    have H := (init_fold_consistent (initWrites w program advice inputWords inputAddress initOrder input) (fun _ => (0 : Word w))).2.2
    have hlen : (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2.length =
      initCount w program advice inputWords inputAddress := by simpa [initialMemoryAndEvents,initWrites] using H
    have hi : i.val < (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2.length := by rw [hlen]; exact i.isLt
    cases he : (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp he
      omega
    | some e =>
      simp only [canonicalTrace,he]
      exact record_encode_matches extraAccesses w program advice inputWords inputAddress cap _ e (by have := i.isLt; omega)
  · intro i
    cases he : run.2.2[i.val]? with
    | none => simp [canonicalTrace,he]
    | some st =>
      rcases st with ⟨entry,choice,exit,events⟩
      simp only [canonicalTrace,he]
      let access := fun j : Fin (slots extraAccesses) => match events[j.val]? with
        | none => (0 : Access extraAccesses w program advice inputWords inputAddress cap)
        | some e => encodeRecord w (timeWidth extraAccesses w program advice inputWords inputAddress cap)
             (initCount w program advice inputWords inputAddress+i.val*slots extraAccesses+j.val) e
      have H := encodeRow_spec w (stateWidth registers w) (slots extraAccesses)
        (accessWidth extraAccesses w program advice inputWords inputAddress cap) entry exit choice access
      rcases H with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
      refine ⟨h0,h1,h2,h3,h4,h5,h6,?_⟩
      intro j
      rw [h7 j]
      cases hj : events[j.val]? with
      | none => simp [access,hj]
      | some e =>
        simp only [access,hj]
        apply record_encode_matches
        have hi := i.isLt
        have hj := j.isLt
        have hm := Nat.mul_le_mul_right (slots extraAccesses) (show i.val+1≤cap by omega)
        rw [Nat.add_mul] at hm
        omega

end TaggedChrono
namespace TaggedChrono
open scoped BigOperators
theorem packWords_toNat (w n : Nat) (f : Fin n → BitVec w) :
    (packWords w n f).toNat = ∑ i : Fin n, (f i).toNat * 2^(i.val*w) := by
  induction n with
  | zero => simp [packWords]
  | succ n ih =>
    rw [packWords,BitVec.toNat_cast,BitVec.toNat_append_eq_mul_add,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_mul,pow_zero,mul_one,Fin.val_succ,Nat.add_mul,Nat.one_mul,pow_add]
    rw [Finset.sum_mul]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem registerState_eq_packWords (registers w : Nat) (f : Register registers → Word w) :
    registerState registers w f = packWords w (registers+1) f := by
  apply BitVec.eq_of_toNat_eq
  rw [registerState,BitVec.toNat_ofNat]
  have H : (List.ofFn (fun r : Register registers => r)).foldl
       (fun packed r => packed+(f r).toNat*2^(r.val*w)) 0 =
      ∑ i : Register registers, (f i).toNat*2^(i.val*w) := by
    rw [← List.foldl_map (f:=fun r : Register registers => (f r).toNat*2^(r.val*w)),← List.sum_eq_foldl_nat]
    simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
    rw [Fin.sum_univ_succ]; simp
  rw [H,← packWords_toNat]
  exact Nat.mod_eq_of_lt (packWords w (registers+1) f).isLt

theorem registerAt_registerState (registers w : Nat) (f : Register registers → Word w) (r : Register registers) :
    registerAt registers w (registerState registers w f) r = f r := by
  rw [registerState_eq_packWords]
  exact packWords_extract w _ f r

end TaggedChrono

namespace TaggedChrono
variable (registers extraAccesses w : Nat)
abbrev runCore (entry : Configuration registers w) (clock instruction : Word w)
    (choice : Option (Word w)) (readOld : List (Event w) → Word w → Word w)
    (processor : WType (StepArity registers extraAccesses)) :
    List (Word w) → List (Event w) → Bool → Option (Configuration registers w × List (Event w)) :=
  let Result := Option (Configuration registers w × List (Event w))
  _root_.WType.elim (_root_.List (Word w) → _root_.List (Event w) → _root_.Bool → Result)
    (fun node replies events usedGuess =>
      let readExpr := (evalAt registers extraAccesses w) entry clock instruction replies
      let access (next : _root_.List (Word w) → _root_.List (Event w) → _root_.Bool → Result)
          (address : (Word w)) (written : _root_.Option (Word w)) : Result :=
        if _root_.List.length events < (slots extraAccesses) then
          let old := readOld events address
          let response := if _root_.Option.isSome written then (0 : (Word w)) else old
          next (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
        else _root_.Option.none
      match node with
      | ⟨_root_.Sum.inl (nextRegisters, nextSign), _⟩ =>
        if usedGuess = _root_.Option.isSome choice then
          let exit := ((registerState registers w) (fun r => (readExpr (nextRegisters r)).1), (readExpr nextSign).2)
          _root_.Option.some (exit, events)
        else _root_.Option.none
      | ⟨_root_.Sum.inr (_root_.Sum.inl guard), next⟩ =>
        next (readExpr guard).2 replies events usedGuess
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inl address)), next⟩ =>
        access (next ()) (readExpr address).1 _root_.Option.none
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr (_root_.Option.some (address, word)))), next⟩ =>
        access (next ()) (readExpr address).1 (_root_.Option.some (readExpr word).1)
      | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr _root_.Option.none)), next⟩ =>
        match usedGuess, choice with
        | false, _root_.Option.some word => next () (replies ++ [word]) events true
        | _, _ => _root_.Option.none) processor

theorem runInstruction_eq_core (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
    (entry : Configuration registers w) (clock : Word w) (choice : Option (Word w))
    (readOld : List (Event w) → Word w → Word w) :
    runInstruction registers extraAccesses w processor haltExpr entry clock choice readOld =
      if halted registers extraAccesses w haltExpr entry then none else
      runCore registers extraAccesses w entry clock (readOld [] (pc registers w entry)) choice readOld processor
        [] [(pc registers w entry,readOld [] (pc registers w entry),none)] false := rfl

end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
theorem runCore_prefix (entry : Configuration registers w) (clock instruction : Word w)
    (choice : Option (Word w)) (oracle : List (Event w) → Word w → Word w)
    (processor : WType (StepArity registers extraAccesses))
    (replies : List (Word w)) (past : List (Event w)) (used : Bool)
    (exit : Configuration registers w) (events : List (Event w))
    (hb : past.length ≤ slots extraAccesses)
    (he : runCore registers extraAccesses w entry clock instruction choice oracle processor replies past used = some (exit,events)) :
    (∃ rest, events=past++rest) ∧ events.length ≤ slots extraAccesses := by
  induction processor generalizing replies past used with
  | mk a ch ih =>
    rcases a with (update|guard|address|wr)
    · rcases update with ⟨regs,sign⟩
      simp only [runCore,WType.elim] at he
      split_ifs at he
      have hp := congrArg Prod.snd (Option.some.inj he)
      change past = events at hp
      subst events
      exact ⟨⟨[],by simp⟩,hb⟩
    · exact ih _ _ _ _ hb he
    · simp only [runCore,WType.elim] at he
      by_cases hs : past.length < slots extraAccesses
      · rw [if_pos hs] at he
        let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
        let e : Event w := (addr,oracle past addr,none)
        have he' : runCore registers extraAccesses w entry clock instruction choice oracle (ch ()) (replies++[oracle past addr]) (past++[e]) used = some (exit,events) := he
        obtain ⟨⟨rest,hr⟩,hl⟩ := ih () (replies++[oracle past addr]) (past++[e]) used (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] using (Nat.succ_le_of_lt hs)) he'
        exact ⟨⟨e::rest,by simpa [List.append_assoc] using hr⟩,hl⟩
      · rw [if_neg hs] at he; contradiction
    · cases wr with
      | none =>
        cases used <;> cases choice <;> simp only [runCore,WType.elim] at he <;> try contradiction
        exact ih () _ _ _ hb he
      | some aw =>
        rcases aw with ⟨address,word⟩
        simp only [runCore,WType.elim] at he
        by_cases hs : past.length < slots extraAccesses
        · rw [if_pos hs] at he
          let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
          let value := (evalAt registers extraAccesses w entry clock instruction replies word).1
          let e : Event w := (addr,oracle past addr,some value)
          have he' : runCore registers extraAccesses w entry clock instruction choice oracle (ch ()) (replies++[0]) (past++[e]) used = some (exit,events) := he
          obtain ⟨⟨rest,hr⟩,hl⟩ := ih () (replies++[0]) (past++[e]) used (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] using (Nat.succ_le_of_lt hs)) he'
          exact ⟨⟨e::rest,by simpa [List.append_assoc] using hr⟩,hl⟩
        · rw [if_neg hs] at he; contradiction
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
theorem runCore_replay (entry : Configuration registers w) (clock instruction : Word w)
    (choice : Option (Word w)) (oracle replay : List (Event w) → Word w → Word w)
    (processor : WType (StepArity registers extraAccesses))
    (replies : List (Word w)) (past : List (Event w)) (used : Bool)
    (exit : Configuration registers w) (events : List (Event w))
    (hb : past.length ≤ slots extraAccesses)
    (he : runCore registers extraAccesses w entry clock instruction choice oracle processor replies past used = some (exit,events))
    (hr : ∀ pre e post, events = pre++e::post → replay pre e.1 = e.2.1) :
    runCore registers extraAccesses w entry clock instruction choice replay processor replies past used = some (exit,events) := by
  induction processor generalizing replies past used with
  | mk a ch ih =>
    rcases a with (update|guard|address|wr)
    · exact he
    · exact ih _ _ _ _ hb he
    · simp only [runCore,WType.elim] at he ⊢
      by_cases hs : past.length < slots extraAccesses
      · rw [if_pos hs] at he
        rw [if_pos hs]
        let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
        let e : Event w := (addr,oracle past addr,none)
        have he' : runCore registers extraAccesses w entry clock instruction choice oracle (ch ()) (replies++[oracle past addr]) (past++[e]) used = some (exit,events) := he
        have hb' : (past++[e]).length ≤ slots extraAccesses := by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] using (Nat.succ_le_of_lt hs)
        obtain ⟨⟨rest,hrest⟩,_⟩ := runCore_prefix registers extraAccesses w entry clock instruction choice oracle (ch ()) _ _ _ exit events hb' he'
        have ho := hr past e rest (by simpa [List.append_assoc] using hrest)
        change replay past addr = oracle past addr at ho
        rw [ho]
        exact ih () _ _ _ hb' he'
      · rw [if_neg hs] at he; contradiction
    · cases wr with
      | none =>
        cases used <;> cases choice <;> simp only [runCore,WType.elim] at he ⊢ <;> try contradiction
        exact ih () _ _ _ hb he
      | some aw =>
        rcases aw with ⟨address,word⟩
        simp only [runCore,WType.elim] at he ⊢
        by_cases hs : past.length < slots extraAccesses
        · rw [if_pos hs] at he
          rw [if_pos hs]
          let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
          let value := (evalAt registers extraAccesses w entry clock instruction replies word).1
          let e : Event w := (addr,oracle past addr,some value)
          have he' : runCore registers extraAccesses w entry clock instruction choice oracle (ch ()) (replies++[0]) (past++[e]) used = some (exit,events) := he
          have hb' : (past++[e]).length ≤ slots extraAccesses := by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] using (Nat.succ_le_of_lt hs)
          obtain ⟨⟨rest,hrest⟩,_⟩ := runCore_prefix registers extraAccesses w entry clock instruction choice oracle (ch ()) _ _ _ exit events hb' he'
          have ho := hr past e rest (by simpa [List.append_assoc] using hrest)
          change replay past addr = oracle past addr at ho
          rw [ho]
          exact ih () _ _ _ hb' he'
        · rw [if_neg hs] at he; contradiction
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
theorem runInstruction_replay (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
    (entry : Configuration registers w) (clock : Word w) (choice : Option (Word w))
    (oracle replay : List (Event w) → Word w → Word w)
    (exit : Configuration registers w) (events : List (Event w))
    (he : runInstruction registers extraAccesses w processor haltExpr entry clock choice oracle = some (exit,events))
    (hr : ∀ pre e post, events = pre++e::post → replay pre e.1 = e.2.1) :
    runInstruction registers extraAccesses w processor haltExpr entry clock choice replay = some (exit,events) := by
  rw [runInstruction_eq_core] at he ⊢
  by_cases hh : halted registers extraAccesses w haltExpr entry = true
  · rw [if_pos hh] at he; contradiction
  · rw [if_neg hh] at he ⊢
    let inst := oracle [] (pc registers w entry)
    let e : Event w := (pc registers w entry,inst,none)
    have he' : runCore registers extraAccesses w entry clock inst choice oracle processor [] [e] false = some (exit,events) := he
    have hb : [e].length ≤ slots extraAccesses := by simp [slots]
    obtain ⟨⟨rest,hrst⟩,_⟩ := runCore_prefix registers extraAccesses w entry clock inst choice oracle processor [] [e] false exit events hb he'
    have hread := hr [] e rest (by simpa using hrst)
    change replay [] (pc registers w entry) = inst at hread
    rw [hread]
    exact runCore_replay registers extraAccesses w entry clock inst choice oracle replay processor [] [e] false exit events hb he' hr

theorem chrono_to_actual (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
    (clock : Nat) (s : Step registers w) (m : Word w → Word w)
    (hs : chronologicalStep registers extraAccesses w processor haltExpr clock s)
    (hm : memoryConsistent m s.2.2.2) :
    runInstruction registers extraAccesses w processor haltExpr s.1 (BitVec.ofNat w clock) s.2.1
      (fun earlier address => (earlier.foldl (writeEvent w) m) address) =
        some (s.2.2.1,s.2.2.2) := by
  apply runInstruction_replay registers extraAccesses w processor haltExpr s.1 _ _ (recordOracle s.2.2.2) _ _ _ hs
  intro pre e post h
  have hc := (memoryConsistent_append m pre (e::post)).mp (h ▸ hm)
  exact hc.2.1.symm
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
theorem runCore_consistent (entry : Configuration registers w) (clock instruction : Word w)
    (choice : Option (Word w)) (m : Word w → Word w)
    (processor : WType (StepArity registers extraAccesses))
    (replies : List (Word w)) (past : List (Event w)) (used : Bool)
    (exit : Configuration registers w) (events : List (Event w))
    (hb : memoryConsistent m past)
    (he : runCore registers extraAccesses w entry clock instruction choice (fun p a => (p.foldl (writeEvent w) m) a)
     processor replies past used = some (exit,events)) :
    memoryConsistent m events := by
  induction processor generalizing replies past used with
  | mk a ch ih =>
    rcases a with (update|guard|address|wr)
    · rcases update with ⟨regs,sign⟩
      simp only [runCore,WType.elim] at he
      split_ifs at he
      have hp := congrArg Prod.snd (Option.some.inj he)
      change past = events at hp
      subst events
      exact hb
    · exact ih _ _ _ _ hb he
    · simp only [runCore,WType.elim] at he
      by_cases hs : past.length < slots extraAccesses
      · rw [if_pos hs] at he
        let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
        let e : Event w := (addr,(past.foldl (writeEvent w) m) addr,none)
        have he' : runCore registers extraAccesses w entry clock instruction choice (fun p a => (p.foldl (writeEvent w) m) a) (ch ()) (replies++[e.2.1]) (past++[e]) used = some (exit,events) := he
        have hc : memoryConsistent m (past++[e]) := (memoryConsistent_append m _ _).mpr ⟨hb,by simp [memoryConsistent,e]⟩
        exact ih () _ _ _ hc he'
      · rw [if_neg hs] at he; contradiction
    · cases wr with
      | none =>
        cases used <;> cases choice <;> simp only [runCore,WType.elim] at he <;> try contradiction
        exact ih () _ _ _ hb he
      | some aw =>
        rcases aw with ⟨address,word⟩
        simp only [runCore,WType.elim] at he
        by_cases hs : past.length < slots extraAccesses
        · rw [if_pos hs] at he
          let addr := (evalAt registers extraAccesses w entry clock instruction replies address).1
          let value := (evalAt registers extraAccesses w entry clock instruction replies word).1
          let e : Event w := (addr,(past.foldl (writeEvent w) m) addr,some value)
          have he' : runCore registers extraAccesses w entry clock instruction choice (fun p a => (p.foldl (writeEvent w) m) a) (ch ()) (replies++[0]) (past++[e]) used = some (exit,events) := he
          have hc : memoryConsistent m (past++[e]) := (memoryConsistent_append m _ _).mpr ⟨hb,by simp [memoryConsistent,e]⟩
          exact ih () _ _ _ hc he'
        · rw [if_neg hs] at he; contradiction

theorem actual_to_chrono (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
    (clock : Nat) (s : Step registers w) (m : Word w → Word w)
    (hs : runInstruction registers extraAccesses w processor haltExpr s.1 (BitVec.ofNat w clock) s.2.1
      (fun earlier address => (earlier.foldl (writeEvent w) m) address) =
        some (s.2.2.1,s.2.2.2)) :
    chronologicalStep registers extraAccesses w processor haltExpr clock s ∧
       memoryConsistent m s.2.2.2 := by
  constructor
  · apply runInstruction_replay registers extraAccesses w processor haltExpr _ _ _ _ (recordOracle s.2.2.2) _ _ hs
    intro pre e post h
    rw [h]
    simp [recordOracle,List.getElem?_append_right]
  · rw [runInstruction_eq_core] at hs
    split_ifs at hs
    apply runCore_consistent registers extraAccesses w _ _ _ _ m _ _ _ _ _ _
      (by simp [memoryConsistent]) hs
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
def localChronology (clock : Nat) (entry finish : Configuration registers w) : List (Step registers w) → Prop
  | [] => entry=finish
  | s::ss => s.1=entry ∧ chronologicalStep registers extraAccesses w processor haltExpr clock s ∧
      localChronology (clock+1) s.2.2.1 finish ss
abbrev allEvents (ss : List (Step registers w)) : List (Event w) := ss.flatMap (fun s=>s.2.2.2)

theorem local_to_fold (ss : List (Step registers w)) (start : Execution registers w)
    (finish : Configuration registers w)
    (hc : localChronology registers extraAccesses w processor haltExpr start.2.2.length start.1 finish ss)
    (hm : memoryConsistent start.2.1 (allEvents registers w ss)) :
    (ss.map (fun s=>s.2.1)).foldl (oneExecStep registers extraAccesses w processor haltExpr) (some start) =
      some (finish, (allEvents registers w ss).foldl (writeEvent w) start.2.1,start.2.2++ss) := by
  induction ss generalizing start with
  | nil =>
    change start.1=finish at hc
    simp [hc.symm]
  | cons s ss ih =>
    rcases hc with ⟨hentry,hstep,hrest⟩
    have hm' := (memoryConsistent_append start.2.1 s.2.2.2 (allEvents registers w ss)).mp hm
    have hrun := chrono_to_actual registers extraAccesses w processor haltExpr start.2.2.length s start.2.1 hstep hm'.1
    let nxt : Execution registers w := (s.2.2.1,s.2.2.2.foldl (writeEvent w) start.2.1,start.2.2++[s])
    have hn : oneExecStep registers extraAccesses w processor haltExpr (some start) s.2.1 = some nxt := by
      rcases start with ⟨entry,m,steps⟩
      simp only [oneExecStep,Option.bind_some]
      change s.1 = entry at hentry
      rw [← hentry,hrun]
      rfl
    rw [List.map_cons,List.foldl_cons,hn]
    have hl : localChronology registers extraAccesses w processor haltExpr nxt.2.2.length nxt.1 finish ss := by
      simpa [nxt] using hrest
    have H := ih nxt hl hm'.2
    simpa [nxt,allEvents,List.foldl_append,List.append_assoc] using H

theorem fold_to_local (choices : List (Option (Word w))) (start target : Execution registers w)
    (he : choices.foldl (oneExecStep registers extraAccesses w processor haltExpr) (some start) = some target) :
    ∃ ss : List (Step registers w),
       ss.map (fun s=>s.2.1)=choices ∧ target.2.2=start.2.2++ss ∧
       target.2.1=(allEvents registers w ss).foldl (writeEvent w) start.2.1 ∧
       localChronology registers extraAccesses w processor haltExpr start.2.2.length start.1 target.1 ss ∧
       memoryConsistent start.2.1 (allEvents registers w ss) := by
  induction choices generalizing start with
  | nil =>
    have hst : start=target := Option.some.inj he
    subst target
    exact ⟨[],rfl,by simp,by simp,rfl,trivial⟩
  | cons c cs ih =>
    rcases start with ⟨entry,m,steps⟩
    change cs.foldl _ (oneExecStep registers extraAccesses w processor haltExpr (some (entry,m,steps)) c) = some target at he
    cases hr : runInstruction registers extraAccesses w processor haltExpr entry (BitVec.ofNat w steps.length) c
      (fun earlier address => (earlier.foldl (writeEvent w) m) address) with
    | none =>
      simp only [oneExecStep,Option.bind_some,hr,Option.bind_none] at he
      rw [fold_none] at he; contradiction
    | some p =>
      rcases p with ⟨exit,events⟩
      let s : Step registers w := (entry,c,exit,events)
      let nxt : Execution registers w := (exit,events.foldl (writeEvent w) m,steps++[s])
      simp only [oneExecStep,Option.bind_some,hr] at he
      obtain ⟨ss,hchoices,hsteps,hmem,hchron,hm⟩ := ih nxt he
      have hs := actual_to_chrono registers extraAccesses w processor haltExpr steps.length s m hr
      refine ⟨s::ss,?_,?_,?_,?_,?_⟩
      · simp [s,hchoices]
      · simpa [nxt,List.append_assoc] using hsteps
      · simpa [nxt,s,allEvents,List.foldl_append] using hmem
      · exact ⟨rfl,hs.1,by simpa [nxt] using hchron⟩
      · exact (memoryConsistent_append m events (allEvents registers w ss)).mpr ⟨hs.2,hm⟩
end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem execute_iff_local (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w) :
    execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices = some run ↔
      let init := initialMemoryAndEvents w program advice inputWords inputAddress initOrder input
      let start := (initialState registers extraAccesses w resetExpr program advice inputWords resetSource input,false)
      let evs := init.2++allEvents registers w run.2.2
      choices.length ≤ cap ∧ run.2.2.map (fun s => s.2.1) = choices ∧
      localChronology registers extraAccesses w processor haltExpr 0 start run.1 run.2.2 ∧
      (∀ a, valueChain 0 (addressEvents a evs)) ∧ run.2.1=evs.foldl (writeEvent w) (fun _ => 0) := by
  classical
  dsimp only
  let init := initialMemoryAndEvents w program advice inputWords inputAddress initOrder input
  let start : Configuration registers w := (initialState registers extraAccesses w resetExpr program advice inputWords resetSource input,false)
  let startRun : Execution registers w := (start,init.1,[])
  have hi : memoryConsistent (fun _ : Word w => 0) init.2 ∧ init.1=init.2.foldl (writeEvent w) (fun _=>0) := by
    have H := init_fold_consistent (initWrites w program advice inputWords inputAddress initOrder input) (fun _ => (0 : Word w))
    exact ⟨H.1,H.2.1⟩
  constructor
  · intro he
    have hc := (execute_choices registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices run he).1
    have hf : choices.foldl (oneExecStep registers extraAccesses w processor haltExpr) (some startRun) = some run := by
      unfold execute at he
      rw [if_pos hc] at he
      exact he
    obtain ⟨ss,hchoices,hsteps,hmem,hchron,hm⟩ := fold_to_local registers extraAccesses w processor haltExpr choices startRun run hf
    have hs : run.2.2=ss := by simpa [startRun] using hsteps
    subst ss
    refine ⟨hc,hchoices,hchron,?_,?_⟩
    · apply (consistency_iff_chains (fun _ : Word w => 0) _).mp
      apply (memoryConsistent_append _ _ _).mpr
      exact ⟨hi.1, hi.2 ▸ hm⟩
    · rw [List.foldl_append,← hi.2]
      exact hmem
  · rintro ⟨hc,hchoices,hchron,hchains,hmem⟩
    have hm := ((memoryConsistent_append (fun _ : Word w => 0) init.2 (allEvents registers w run.2.2)).mp
      ((consistency_iff_chains (fun _ : Word w => 0) _).mpr hchains)).2
    have hf := local_to_fold registers extraAccesses w processor haltExpr run.2.2 startRun run.1 hchron (hi.2.symm ▸ hm)
    unfold execute
    rw [if_pos hc]
    change choices.foldl (oneExecStep registers extraAccesses w processor haltExpr) (some startRun) = some run
    rw [← hchoices,hf]
    congr 1
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change (allEvents registers w run.2.2).foldl (writeEvent w) init.1 = run.2.1
        rw [hi.2]
        simpa only [List.foldl_append] using hmem.symm
      · simp [startRun]
end TaggedChrono
namespace TaggedChrono
open scoped BigOperators
theorem pack_eq_packWords {n : Nat} (bit : Fin n → Bool) :
    pack bit = BitVec.cast (by simp) (packWords 1 n (fun i => BitVec.ofBool (bit i))) := by
  apply BitVec.eq_of_toNat_eq
  rw [pack,BitVec.toNat_ofNat,BitVec.toNat_cast]
  have H : (List.ofFn (fun i : Fin n => i)).foldl
    (fun x i => x + (if bit i then 2^i.val else 0)) 0 =
      ∑ i : Fin n, (BitVec.ofBool (bit i)).toNat * 2^(i.val*1) := by
    rw [← List.foldl_map (f:=fun i : Fin n => if bit i then 2^i.val else 0),← List.sum_eq_foldl_nat]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
    apply Finset.sum_congr rfl
    intro i _
    cases bit i <;> simp [BitVec.ofBool]
  rw [H,← packWords_toNat]
  exact Nat.mod_eq_of_lt (by simpa using (packWords 1 n (fun i=>BitVec.ofBool (bit i))).isLt)

theorem pack_getLsbD {n : Nat} (bit : Fin n → Bool) (i : Fin n) :
    (pack bit).getLsbD i.val = bit i := by
  rw [pack_eq_packWords,BitVec.getLsbD_cast]
  have H := congrArg (fun b : BitVec 1 => b.getLsbD 0) (packWords_extract 1 n (fun i=>BitVec.ofBool (bit i)) i)
  simpa [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ofBool] using H

end TaggedChrono
namespace TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem execute_unique_trace (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices = some run) :
    ∃! t : Trace registers extraAccesses w program advice inputWords inputAddress cap,
      represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run ∧
      traceChoices registers extraAccesses w program advice inputWords inputAddress cap t = choices := by
  let t := canonicalTrace registers extraAccesses w program advice inputWords inputAddress initOrder cap input run
  have hr := canonical_represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input run
  exact ⟨t, ⟨hr,traceChoices_execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices run t he hr⟩,
    fun t' h => represents_unique registers extraAccesses w program advice inputWords inputAddress initOrder cap input t' t run h.1 hr⟩
end TaggedChrono


/- Typed-terminal composition strategy inspired by OpenAI/math
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
OAI/Hierarchy/GridWiringNetwork.lean (railPin/source_read/network_eval).
No OpenAI declarations imported or assumed. Independently audited local
SignedTraceCircuit DAG combinators are reused, not the polynomial-cost shift/add.
-/
namespace TaggedBits
open SignedTraceCircuit

theorem setReal {n : Nat} (i : Fin n) {f : (Fin n → Bool) → Bool} {B : Nat}
    (hf : realizes (fun x (_ : Fin 1) => f x) B) :
    realizes (fun x j => if j = i then f x else x j) B := by
  let idx (j : Fin n) : Fin (n+1) := if j = i then Fin.last n else j.castSucc
  have hp := realizes_parallel (realizes_input (fun i : Fin n => i)) hf
  have hs := realizes_select hp idx
  have he : (fun x j => Fin.append x (fun _ : Fin 1 => f x) (idx j)) =
      (fun x j => if j = i then f x else x j) := by
    funext x j
    by_cases h : j = i
    · simp [idx,h,Fin.last,show (⟨n,by omega⟩ : Fin (n+1)) = Fin.natAdd n (0 : Fin 1) by rfl]
    · simp [idx,h,Fin.castSucc,show (⟨j.val,by omega⟩ : Fin (n+1)) = j.castAdd 1 by rfl]
  rw [he] at hs
  simpa using hs

theorem bitPin {n : Nat} (i : Fin n) :
    realizes (fun x (_ : Fin 1) => x i) 0 := realizes_input (fun _ => i)

-- Pure wire reindexing, including fixed bits outside the width.
theorem shiftLFixed (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.shiftLeft k)) 0 := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
    ((wordInput x).1.shiftLeft k).getLsbD i.val) 0 := by
    intro i
    by_cases hi : k ≤ i.val
    · have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1.shiftLeft k).getLsbD i.val) =
          (fun x _ => (wordInput x).1.getLsbD (i.val-k)) := by
        funext x j
        change ((wordInput x).1 <<< k).getLsbD i.val = _
        rw [BitVec.getLsbD_shiftLeft]
        simp only [i.isLt,decide_true,Bool.true_and,show ¬ i.val < k by omega,decide_false,Bool.not_false]
      rw [he]; exact realizes_leftBit
    · have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1.shiftLeft k).getLsbD i.val) =
          (fun _ _ => false) := by
        funext x j
        change ((wordInput x).1 <<< k).getLsbD i.val = _
        rw [BitVec.getLsbD_shiftLeft]
        simp only [i.isLt,decide_true,Bool.true_and,show i.val < k by omega,decide_true,Bool.not_true,Bool.false_and]
      rw [he]; exact realizes_const _

  unfold wordBits; simpa only [Nat.mul_zero] using realizes_fan _ 0 h

theorem shiftRFixed (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.ushiftRight k)) 0 := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
    ((wordInput x).1.ushiftRight k).getLsbD i.val) 0 := by
    intro i
    simpa [BitVec.getLsbD_ushiftRight,Nat.add_comm] using realizes_leftBit (w:=w) (i:=i.val+k)
  unfold wordBits; simpa only [Nat.mul_zero] using realizes_fan _ 0 h

theorem shiftSFixed (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.sshiftRight k)) 0 := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
    ((wordInput x).1.sshiftRight k).getLsbD i.val) 0 := by
    intro i
    by_cases hi : k+i.val < w
    · have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1.sshiftRight k).getLsbD i.val) =
          (fun x _ => (wordInput x).1.getLsbD (k+i.val)) := by
        funext x j
        rw [BitVec.getLsbD_sshiftRight]
        simp only [show ¬ w ≤ i.val by omega,decide_false,Bool.not_false,Bool.true_and,hi,if_true]
      rw [he]; exact realizes_leftBit
    · have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1.sshiftRight k).getLsbD i.val) =
          (fun x _ => (wordInput x).1.getLsbD (w-1)) := by
        funext x j
        rw [BitVec.getLsbD_sshiftRight]
        simp only [show ¬ w ≤ i.val by omega,decide_false,Bool.not_false,Bool.true_and,hi,if_false,BitVec.msb_eq_getLsbD_last]
      rw [he]; exact realizes_leftBit

  unfold wordBits; simpa only [Nat.mul_zero] using realizes_fan _ 0 h

-- Fan-out-free stage cost: exactly one 3-gate mux per output bit; right input preserved.
def controlled {w : Nat} (shift : BitVec w → Nat → BitVec w) (k b : Nat)
    (x : Fin (w+w) → Bool) : Fin (w+w) → Bool :=
  Fin.append (wordBits (if (wordInput x).2.getLsbD b then shift (wordInput x).1 k else (wordInput x).1))
    (wordBits (wordInput x).2)

theorem controlledReal {w k b : Nat} {shift : BitVec w→Nat→BitVec w}
    (h : realizes (fun x : Fin (w+w)→Bool => wordBits (shift (wordInput x).1 k)) 0) :
    realizes (controlled shift k b) (3*w) := by
  have hs : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
    wordBits (if (wordInput x).2.getLsbD b then shift (wordInput x).1 k else (wordInput x).1) i) 3 := by
    intro i
    have h1 := realizes_select h (fun _ : Fin 1 => i)
    have hh := realizes_applyMux (realizes_rightBit (w:=w) (i:=b)) h1
      (realizes_leftBit (w:=w) (i:=i.val))
    have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
      wordBits (if (wordInput x).2.getLsbD b then shift (wordInput x).1 k else (wordInput x).1) i) =
      (fun x _ => if (wordInput x).2.getLsbD b then wordBits (shift (wordInput x).1 k) i else (wordInput x).1.getLsbD i.val) := by
      funext x j; cases (wordInput x).2.getLsbD b <;> rfl
    rw [he]; simpa using hh
  have hp := realizes_parallel (realizes_fan _ 3 hs) (realizes_wordRight w)
  unfold controlled; simpa only [Nat.add_zero,Nat.mul_comm] using hp

def stages {w : Nat} (shift : BitVec w → Nat → BitVec w) :
    Nat → (Fin (w+w) → Bool) → Fin (w+w) → Bool
  | 0, x => x
  | k+1, x => controlled shift (2^k) k (stages shift k x)

theorem stagesReal {w : Nat} {shift : BitVec w→Nat→BitVec w}
    (h : ∀ k, realizes (fun x : Fin (w+w)→Bool => wordBits (shift (wordInput x).1 k)) 0)
    (k : Nat) : realizes (stages shift k) (3*w*k) := by
  induction k with
  | zero =>
      simpa [stages] using realizes_input (fun i : Fin (w+w) => i)
  | succ k ih =>
      simpa [stages,Nat.mul_succ] using realizes_comp ih (controlledReal (b:=k) (h (2^k)))

end TaggedBits

namespace TaggedBits
open SignedTraceCircuit
theorem stages_sem {w : Nat} {shift : BitVec w→Nat→BitVec w}
    (hzero : ∀ x, shift x 0 = x)
    (hadd : ∀ x a b, shift x (a+b) = shift (shift x a) b)
    (k : Nat) (x : Fin (w+w)→Bool) :
    wordInput (stages shift k x) =
      (shift (wordInput x).1 ((wordInput x).2.toNat % 2^k), (wordInput x).2) := by
  induction k with
  | zero => simp only [stages,pow_zero,Nat.mod_one,hzero]
  | succ k ih =>
      change wordInput (controlled shift (2^k) k (stages shift k x)) = _
      unfold controlled
      rw [wordInput_append,ih]
      have hm : (wordInput x).2.toNat % 2^(k+1) =
          2^k*((wordInput x).2.toNat.testBit k).toNat + (wordInput x).2.toNat % 2^k := by
        rw [Nat.mod_pow_succ,Nat.add_comm,Nat.toNat_testBit]
      rw [hm]
      change (if (wordInput x).2.toNat.testBit k then _ else _, _) = _
      cases ht : (wordInput x).2.toNat.testBit k
      · simp [ht]
      · simp [ht,Nat.add_comm (2^k),hadd]

theorem highReal (w k : Nat) :
    realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
      decide (∃ i : Fin w, k ≤ i.val ∧ (wordInput x).2.getLsbD i.val = true)) w := by
  have h : ∀ i : Fin w, realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 =>
      if k ≤ i.val then (wordInput x).2.getLsbD i.val else false) 0 := by
    intro i
    by_cases hi : k ≤ i.val
    · simpa only [hi,ite_true] using realizes_rightBit (w:=w) (i:=i.val)
    · simpa only [hi,ite_false] using realizes_const (n:=w+w) (m:=1) (fun _=>false)
  have hh := realizes_any _ 0 h
  have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => decide (∃ i : Fin w,
      (if k ≤ i.val then (wordInput x).2.getLsbD i.val else false) = true)) =
      (fun x _ => decide (∃ i : Fin w, k ≤ i.val ∧ (wordInput x).2.getLsbD i.val = true)) := by
    funext x j
    congr 1
    apply propext
    constructor
    · rintro ⟨i,hi⟩
      by_cases hk : k ≤ i.val
      · exact ⟨i,hk,by simpa only [hk,ite_true] using hi⟩
      · simp [hk] at hi
    · rintro ⟨i,hk,hi⟩; exact ⟨i,by simp only [hk,ite_true,hi]⟩
  rw [he] at hh
  simpa using hh

theorem high_iff {w k : Nat} (b : BitVec w) :
    (∃ i : Fin w, k ≤ i.val ∧ b.getLsbD i.val = true) ↔ 2^k ≤ b.toNat := by
  constructor
  · rintro ⟨i,hi,h⟩
    by_contra! hn
    have hh : b.toNat < 2^i.val := hn.trans_le (Nat.pow_le_pow_right (by decide) hi)
    exact Bool.noConfusion (h.symm.trans (Nat.testBit_eq_false_of_lt hh))
  · intro h
    by_contra! hn
    have he : b.toNat % 2^k = b.toNat := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < k
      · simp [hj]
      · have hz : b.toNat.testBit j = false := by
          by_cases hw : j < w
          · cases hbit : b.toNat.testBit j
            · rfl
            · exact False.elim (hn ⟨j,hw⟩ (by change k ≤ j; omega) hbit)
          · exact Nat.testBit_eq_false_of_lt (b.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hj,hz]
    have hm := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
    omega

-- The saturating stage computes the high-flag only once, then shares it across all output muxes.
theorem finishReal {w k : Nat} {shift : BitVec w→Nat→BitVec w}
    (hfixed : realizes (fun x : Fin (w+w)→Bool => wordBits (shift (wordInput x).1 (2^k))) 0) :
    realizes (fun x : Fin (w+w)→Bool => wordBits (if 2^k ≤ (wordInput x).2.toNat then
      shift (wordInput x).1 (2^k) else (wordInput x).1)) (4*w) := by
  have hf := highReal w k
  have hh : realizes (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => decide (2^k ≤ (wordInput x).2.toNat)) w := by
    have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => decide (∃ i : Fin w, k ≤ i.val ∧ (wordInput x).2.getLsbD i.val = true)) =
        (fun x _ => decide (2^k ≤ (wordInput x).2.toNat)) := by
      funext x j
      simp only [high_iff]
    rwa [he] at hf
  have hp := realizes_parallel (realizes_parallel hfixed (realizes_wordLeft w)) hh
  have hg : realizes (fun x : Fin ((w+w)+1)→Bool => fun i : Fin w =>
        if x (Fin.last (w+w)) then x ((i.castAdd w).castSucc) else x ((Fin.natAdd w i).castSucc)) (3*w) := by
    apply realizes_mono (realizes_fan _ 3 ?_) (by omega)
    intro i
    exact realizes_applyMux (bitPin _) (bitPin _) (bitPin _)
  have hq := realizes_comp hp hg
  have he : (fun x : Fin (w+w)→Bool => fun i : Fin w =>
      if Fin.append (Fin.append (wordBits (shift (wordInput x).1 (2^k))) (wordBits (wordInput x).1))
        (fun _ : Fin 1 => decide (2^k ≤ (wordInput x).2.toNat)) (Fin.last (w+w))
      then Fin.append (Fin.append (wordBits (shift (wordInput x).1 (2^k))) (wordBits (wordInput x).1))
        (fun _ : Fin 1 => decide (2^k ≤ (wordInput x).2.toNat)) ((i.castAdd w).castSucc)
      else Fin.append (Fin.append (wordBits (shift (wordInput x).1 (2^k))) (wordBits (wordInput x).1))
        (fun _ : Fin 1 => decide (2^k ≤ (wordInput x).2.toNat)) ((Fin.natAdd w i).castSucc)) =
      (fun x => wordBits (if 2^k ≤ (wordInput x).2.toNat then shift (wordInput x).1 (2^k) else (wordInput x).1)) := by
    funext x i
    have hlast : Fin.last (w+w) = Fin.natAdd (w+w) (0 : Fin 1) := rfl
    have hcast (j : Fin (w+w)) : j.castSucc = j.castAdd 1 := rfl
    rw [hlast,hcast,hcast,Fin.append_right,Fin.append_left,Fin.append_left,Fin.append_left,Fin.append_right]
    by_cases hh : 2^k ≤ (wordInput x).2.toNat <;> simp only [hh,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] <;> rfl
  rw [he] at hq
  apply realizes_mono hq
  omega

theorem barrel {w : Nat} {shift : BitVec w → Nat → BitVec w}
    (hfixed : ∀ k, realizes (fun x : Fin (w+w)→Bool => wordBits (shift (wordInput x).1 k)) 0)
    (hzero : ∀ x, shift x 0 = x)
    (hadd : ∀ x a b, shift x (a+b) = shift (shift x a) b)
    (hsat : ∀ x n m, w ≤ n → w ≤ m → shift x n = shift x m) :
    realizes (fun x : Fin (w+w)→Bool => wordBits (shift (wordInput x).1 (wordInput x).2.toNat))
      (3*w*Nat.clog 2 w+4*w) := by
  let k := Nat.clog 2 w
  have hk : w ≤ 2^k := Nat.le_pow_clog (by decide) w
  have hs := realizes_comp (stagesReal hfixed k) (finishReal (k:=k) (hfixed (2^k)))
  have he : (fun x : Fin (w+w)→Bool => wordBits
        (if 2^k ≤ (wordInput (stages shift k x)).2.toNat then shift (wordInput (stages shift k x)).1 (2^k)
         else (wordInput (stages shift k x)).1)) =
      (fun x => wordBits (shift (wordInput x).1 (wordInput x).2.toNat)) := by
    funext x
    rw [stages_sem hzero hadd]
    simp only [Prod.fst,Prod.snd]
    congr 1
    split
    · rename_i h
      rw [← hadd]
      exact hsat _ _ _ (by omega) (by omega)
    · rename_i h
      rw [Nat.mod_eq_of_lt (by omega)]
  rw [he] at hs
  exact hs

theorem barrelL (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.shiftLeft (wordInput x).2.toNat))
      (3*w*Nat.clog 2 w+4*w) := by
  apply barrel (shiftLFixed w) (by intro x; exact BitVec.shiftLeft_zero x) (by intro x a b; exact BitVec.shiftLeft_add x a b)
  intro x n m hn hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (x <<< n).getLsbD i = (x <<< m).getLsbD i
  simp only [BitVec.getLsbD_shiftLeft,show i < n by omega,show i < m by omega,decide_true,Bool.not_true,Bool.and_false,Bool.false_and]

theorem barrelR (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.ushiftRight (wordInput x).2.toNat))
      (3*w*Nat.clog 2 w+4*w) := by
  apply barrel (shiftRFixed w) (by intro x; change x >>> 0 = x; simp) (by intro x a b; exact BitVec.shiftRight_add x a b)
  intro x n m hn hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (x >>> n).getLsbD i = (x >>> m).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight]
  rw [BitVec.getLsbD_of_ge _ _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]

theorem barrelS (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1.sshiftRight (wordInput x).2.toNat))
      (3*w*Nat.clog 2 w+4*w) := by
  apply barrel (shiftSFixed w) (by intro x; simp) (by intro x a b; exact BitVec.sshiftRight_add)
  intro x n m hn hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight,show ¬ n+i<w by omega,show ¬ m+i<w by omega,ite_false]
end TaggedBits

namespace TaggedBits
open SignedTraceCircuit
abbrev AddN (w : Nat) := ((w+w)+w)+1
def ai {w} (i : Fin w) : Fin (AddN w) := ((i.castAdd w).castAdd w).castSucc
def bi {w} (i : Fin w) : Fin (AddN w) := ((Fin.natAdd w i).castAdd w).castSucc
def si {w} (i : Fin w) : Fin (AddN w) := (Fin.natAdd (w+w) i).castSucc
def ci (w : Nat) : Fin (AddN w) := Fin.last _
def addInit {w} (b : Bool) (x : Fin (w+w)→Bool) : Fin (AddN w)→Bool :=
  Fin.append (Fin.append x (fun _ : Fin w => false)) (fun _ : Fin 1 => b)

theorem addInitReal (w : Nat) (b : Bool) : realizes (addInit (w:=w) b) 0 := by
  unfold addInit
  exact realizes_parallel (realizes_parallel (realizes_input id) (realizes_const (fun _ : Fin w => false))) (realizes_const (fun _ : Fin 1 => b))

@[simp] theorem addInit_ai {w} (b : Bool) (x : Fin (w+w)→Bool) (i : Fin w) :
  addInit b x (ai i) = x (i.castAdd w) := by
  simp [addInit,ai,show (((i.castAdd w).castAdd w).castSucc : Fin (AddN w)) = ((i.castAdd w).castAdd w).castAdd 1 by rfl]
@[simp] theorem addInit_bi {w} (b : Bool) (x : Fin (w+w)→Bool) (i : Fin w) :
  addInit b x (bi i) = x (Fin.natAdd w i) := by
  unfold addInit bi
  rw [show (((Fin.natAdd w i).castAdd w).castSucc : Fin (AddN w)) = ((Fin.natAdd w i).castAdd w).castAdd 1 by rfl,Fin.append_left,Fin.append_left]
@[simp] theorem addInit_ci {w} (b : Bool) (x : Fin (w+w)→Bool) :
  addInit b x (ci w) = b := by
  simp [ci,addInit,show (Fin.last ((w+w)+w)) = Fin.natAdd ((w+w)+w) (0 : Fin 1) by rfl]

def addStep {w} (i : Fin w) (x : Fin (AddN w)→Bool) : Fin (AddN w)→Bool :=
  fun j => if j = si i then x (ai i) ^^ (x (bi i) ^^ x (ci w))
    else if j = ci w then Bool.atLeastTwo (x (ai i)) (x (bi i)) (x (ci w)) else x j

theorem addStepReal {w} (i : Fin w) : realizes (addStep i) 7 := by
  have ha := bitPin (ai i)
  have hb := bitPin (bi i)
  have hc := bitPin (ci w)
  have hs := realizes_xor ha (realizes_xor hb hc)
  have hcarry := realizes_applyMajority ha hb hc
  have hp := realizes_parallel (realizes_parallel (realizes_input (fun j : Fin (AddN w) => j)) hs) hcarry
  let idx (j : Fin (AddN w)) : Fin ((AddN w+1)+1) :=
    if j = si i then (Fin.natAdd (AddN w) (0 : Fin 1)).castAdd 1
    else if j = ci w then Fin.natAdd (AddN w+1) (0 : Fin 1) else (j.castAdd 1).castAdd 1
  have hh := realizes_select hp idx
  have he : (fun x j => (Fin.append (Fin.append x (fun _ : Fin 1 => x (ai i) ^^ (x (bi i) ^^ x (ci w))))
      (fun _ : Fin 1 => Bool.atLeastTwo (x (ai i)) (x (bi i)) (x (ci w)))) (idx j)) = addStep i := by
    funext x j
    by_cases h : j = si i
    · simp only [idx,addStep,h,ite_true,Fin.append_left,Fin.append_right]
    · by_cases hc : j = ci w
      · subst j
        simp only [idx,addStep,h,ite_true,ite_false,Fin.append_right]
      · simp only [idx,addStep,h,hc,ite_false,Fin.append_left]
  rw [he] at hh
  exact hh

def addStages {w} (b : Bool) (x : Fin (w+w)→Bool) : Nat → Fin (AddN w)→Bool
  | 0 => addInit b x
  | k+1 => if h : k<w then addStep ⟨k,h⟩ (addStages b x k) else addStages b x k

theorem addStagesReal (w : Nat) (b : Bool) (k : Nat) :
    realizes (fun x => addStages (w:=w) b x k) (7*k) := by
  induction k with
  | zero => exact addInitReal w b
  | succ k ih =>
      by_cases hk : k<w
      · simpa only [addStages,hk,dite_true,Nat.mul_succ] using realizes_comp ih (addStepReal ⟨k,hk⟩)
      · apply realizes_mono (B:=7*k) _ (by omega)
        simpa only [addStages,hk,dite_false] using ih

theorem pin_ne_ai_si {w} (i j : Fin w) : ai i ≠ si j := by
  intro h; have he := congrArg Fin.val h
  simp [ai,si] at he
  omega
theorem pin_ne_bi_si {w} (i j : Fin w) : bi i ≠ si j := by
  intro h; have he := congrArg Fin.val h
  simp [bi,si] at he
  omega
theorem pin_ne_ai_ci {w} (i : Fin w) : ai i ≠ ci w := by
  intro h; have he := congrArg Fin.val h
  simp [ai,ci] at he
  omega
theorem pin_ne_bi_ci {w} (i : Fin w) : bi i ≠ ci w := by
  intro h; have he := congrArg Fin.val h
  simp [bi,ci] at he
  omega
theorem pin_ne_si_ci {w} (i : Fin w) : si i ≠ ci w := by
  intro h; have he := congrArg Fin.val h
  simp [si,ci] at he
  omega
theorem si_inj {w} (i j : Fin w) (h : si i = si j) : i=j := by
  have he := congrArg Fin.val h
  simp [si] at he
  exact Fin.ext he

theorem addStages_inputs {w} (b : Bool) (x : Fin (w+w)→Bool) (k : Nat) (i : Fin w) :
  addStages b x k (ai i) = x (i.castAdd w) ∧ addStages b x k (bi i) = x (Fin.natAdd w i) := by
  induction k with
  | zero => simp [addStages]
  | succ k ih =>
      by_cases h : k<w
      · simpa only [addStages,h,dite_true,addStep,pin_ne_ai_si,pin_ne_ai_ci,pin_ne_bi_si,pin_ne_bi_ci,ite_false] using ih
      · simpa only [addStages,h,dite_false] using ih

theorem addStages_carry {w} (b : Bool) (x : Fin (w+w)→Bool) (k : Nat) (hk : k≤w) :
  addStages b x k (ci w) = BitVec.carry k (wordInput x).1 (wordInput x).2 b := by
  induction k with
  | zero => simp [addStages,BitVec.carry_zero]
  | succ k ih =>
      have h : k<w := by omega
      have hne := (pin_ne_si_ci (⟨k,h⟩ : Fin w)).symm
      simp only [addStages,h,dite_true,addStep,hne,ite_false,ite_true,
        (addStages_inputs b x k ⟨k,h⟩).1,(addStages_inputs b x k ⟨k,h⟩).2,ih (by omega)]
      rw [BitVec.carry_succ]
      change Bool.atLeastTwo _ _ _ = _
      rw [show (wordInput x).1.getLsbD k = x ((⟨k,h⟩ : Fin w).castAdd w) from pack_bit _ ⟨k,h⟩,
        show (wordInput x).2.getLsbD k = x (Fin.natAdd w (⟨k,h⟩ : Fin w)) from pack_bit _ ⟨k,h⟩]

theorem addStages_sum {w} (b : Bool) (x : Fin (w+w)→Bool) (k : Nat) (i : Fin w)
    (hk : i.val < k) (hkw : k≤w) :
    addStages b x k (si i) =
      ((wordInput x).1.getLsbD i.val ^^ ((wordInput x).2.getLsbD i.val ^^
        BitVec.carry i.val (wordInput x).1 (wordInput x).2 b)) := by
  induction k with
  | zero => omega
  | succ k ih =>
      have h : k<w := by omega
      by_cases he : i.val=k
      · have hei : i = ⟨k,h⟩ := Fin.ext he
        subst i
        simp only [addStages,h,dite_true,addStep,ite_true,
          (addStages_inputs b x k ⟨k,h⟩).1,(addStages_inputs b x k ⟨k,h⟩).2,addStages_carry b x k (by omega)]
        rw [show (wordInput x).1.getLsbD k = x ((⟨k,h⟩ : Fin w).castAdd w) from pack_bit _ ⟨k,h⟩,
          show (wordInput x).2.getLsbD k = x (Fin.natAdd w (⟨k,h⟩ : Fin w)) from pack_bit _ ⟨k,h⟩]
      · have hne : si i ≠ si (⟨k,h⟩ : Fin w) := fun hh => he (congrArg Fin.val (si_inj _ _ hh))
        simpa only [addStages,h,dite_true,addStep,hne,pin_ne_si_ci,ite_false] using ih (by omega) (by omega)

theorem addWord (w : Nat) :
    realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1 + (wordInput x).2)) (7*w) := by
  have hs := realizes_select (addStagesReal w false w) (fun i : Fin w => si i)
  have he : (fun x : Fin (w+w)→Bool => fun i : Fin w => addStages false x w (si i)) =
      (fun x => wordBits ((wordInput x).1 + (wordInput x).2)) := by
    funext x i
    rw [addStages_sum false x w i i.isLt (by omega)]
    exact (BitVec.getLsbD_add i.isLt _ _).symm
  rwa [he] at hs

end TaggedBits

namespace TaggedBits
open SignedTraceCircuit SignedTraceAssembly SignedTraceExtra
open SignedTraceExpr (Cell encode decode inputCell decode_encode encode_decode)
theorem subWord (w : Nat) : realizes (fun x : Fin (w+w)→Bool => wordBits ((wordInput x).1-(wordInput x).2)) (15*w) := by
  have hnot := realizes_word_not_comp (realizes_wordRight w)
  have hneg := realizes_word_comp hnot (realizes_const (n:=w+w) (wordBits (1 : BitVec w))) (addWord w)
  have h := realizes_word_comp (realizes_wordLeft w) hneg (addWord w)
  apply realizes_mono _ (show w + 7*w + 7*w ≤ 15*w by omega)
  simpa [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,Nat.add_assoc] using h

theorem dynamicBit (w : Nat) : realizes
    (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => (wordInput x).1.getLsbD (wordInput x).2.toNat)
    (3*w*Nat.clog 2 w+4*w) := by
  have h := wordBit (barrelR w) 0
  change realizes _ _ at h
  have he : (fun x : Fin (w+w)→Bool => fun _ : Fin 1 => ((wordInput x).1.ushiftRight (wordInput x).2.toNat).getLsbD 0) =
      (fun x _ => (wordInput x).1.getLsbD (wordInput x).2.toNat) := by
    funext x i
    exact (BitVec.getLsbD_ushiftRight _ _ 0).trans (by simp)
  rwa [he] at h

def op {w : Nat} (opcode : Fin 18) (args : Fin 3 → Cell w) : Cell w :=
  let a := args 0
  let b := args 1
  let c := args 2
  match opcode.val with
  | 0 => (0, false)
  | 1 => (BitVec.not a.1, !a.2)
  | 2 => (BitVec.and a.1 b.1, a.2 && b.2)
  | 3 => (BitVec.or a.1 b.1, a.2 || b.2)
  | 4 => (BitVec.xor a.1 b.1, a.2 != b.2)
  | 5 => (BitVec.shiftLeft a.1 b.1.toNat, false)
  | 6 => (BitVec.ushiftRight a.1 b.1.toNat, false)
  | 7 => (BitVec.sshiftRight a.1 b.1.toNat, false)
  | 8 => (a.1+b.1,false)
  | 9 => (a.1-b.1,false)
  | 10 => (0,a.1 == b.1)
  | 11 => (0,BitVec.ult a.1 b.1)
  | 12 => (0,BitVec.slt a.1 b.1)
  | 13 => if a.2 then b else c
  | 14 => (if a.2 then 1 else 0,a.2)
  | 15 => (a.1,a.1.getLsbD 0)
  | 16 => (a.1,a.2 == b.2)
  | _ => (a.1,a.1.getLsbD b.1.toNat)

abbrev Label (n : Nat) := Sum (Fin n) (Fin 18)
abbrev Arity {n : Nat} (a : Label n) : Type :=
  match a with | .inl _ => Fin 0 | .inr _ => Fin 3
abbrev Expr (n : Nat) := WType (@Arity n)

def evaluate {w n : Nat} (inputs : List (Cell w)) : Expr n → Cell w :=
  WType.elim (Cell w) (fun node =>
    match node with
    | ⟨.inl i, _⟩ => inputs[i.val]?.getD (0,false)
    | ⟨.inr opcode,args⟩ => op opcode args)

def exprBits {w n : Nat} (e : Expr n) (x : Bits (n*(w+1))) : Bits (w+1) :=
  encode (evaluate (List.ofFn (inputCell x)) e)

theorem leaf_bits {w n : Nat} (i : Fin n) (children : Arity (Sum.inl i : Label n) → Expr n) :
    exprBits (w:=w) (WType.mk (.inl i) children) =
      fun x j => x (finProdFinEquiv (i,j)) := by
  funext x j
  simp [exprBits, evaluate, WType.elim, inputCell, i.isLt]

def opBits {w : Nat} (opcode : Fin 18) (x : Bits (3*(w+1))) : Bits (w+1) :=
  encode (op opcode (fun i => inputCell x i))

theorem op_bits {w n : Nat} (opcode : Fin 18)
    (children : Arity (.inr opcode : Label n) → Expr n) :
    exprBits (w:=w) (WType.mk (.inr opcode) children) =
      fun x => opBits opcode (flatten (fun i : Fin 3 => exprBits (children i) x)) := by
  funext x
  have he : (fun i : Fin 3 => inputCell (flatten (fun j : Fin 3 => exprBits (children j) x)) i) =
      fun i => evaluate (List.ofFn (inputCell x)) (children i) := by
    funext i
    simp only [inputCell, flatten_pair, exprBits, decode_encode]
  change encode (op opcode (fun i => evaluate (List.ofFn (inputCell x)) (children i))) =
    encode (op opcode (fun i => inputCell (flatten (fun j : Fin 3 => exprBits (children j) x)) i))
  rw [he]

def exprBudget {n : Nat} (c : Fin 18 → Nat) : Expr n → Nat :=
  WType.elim Nat (fun node => match node with
    | ⟨.inl _, _⟩ => 0
    | ⟨.inr o, bs⟩ => (∑ i : Fin 3, bs i) + c o)

theorem exprBudget_scale {n : Nat} (c : Fin 18 → Nat) (K : Nat) (e : Expr n) :
    exprBudget (fun o => c o*K) e = exprBudget c e*K := by
  induction e with
  | mk a f ih =>
    rcases a with (i|o)
    · simp [exprBudget, WType.elim]
    · change (∑ i : Fin 3, exprBudget (fun o => c o*K) (f i)) + c o*K =
        ((∑ i : Fin 3, exprBudget c (f i)) + c o)*K
      simp_rw [ih, ← Finset.sum_mul, Nat.add_mul]

theorem expression_realizes {n w : Nat} (c : Fin 18 → Nat)
    (hop : ∀ o, realizes (opBits (w:=w) o) (c o))
    (e : Expr n) : realizes (exprBits (w:=w) e) (exprBudget c e) := by
  induction e with
  | mk a f ih =>
    rcases a with (i|o)
    · rw [leaf_bits]
      exact realizes_input (fun j => finProdFinEquiv (i,j))
    · rw [op_bits]
      change realizes _ ((∑ i : Fin 3, exprBudget c (f i)) + c o)
      exact realizes_comp
        (realizes_fin_family (fun i : Fin 3 => exprBits (w:=w) (f i))
          (fun i => exprBudget c (f i)) (fun i => ih i))
        (hop o)

theorem op_0 (w : Nat) : realizes (opBits (w:=w) 0) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal z f); nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_1 (w : Nat) : realizes (opBits (w:=w) 1) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_not_comp a) (realizes_not af))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_2 (w : Nat) : realizes (opBits (w:=w) 2) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordAnd w)) (realizes_and af bf))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_3 (w : Nat) : realizes (opBits (w:=w) 3) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordOr w)) (realizes_or af bf))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_4 (w : Nat) : realizes (opBits (w:=w) 4) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordXor w)) (realizes_xor af bf))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_5 (w : Nat) : realizes (opBits (w:=w) 5) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.shiftLeft q.toNat) a b (barrelL w)) f)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_6 (w : Nat) : realizes (opBits (w:=w) 6) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.ushiftRight q.toNat) a b (barrelR w)) f)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_7 (w : Nat) : realizes (opBits (w:=w) 7) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.sshiftRight q.toNat) a b (barrelS w)) f)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_8 (w : Nat) : realizes (opBits (w:=w) 8) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp a b (addWord w)) f)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_9 (w : Nat) : realizes (opBits (w:=w) 9) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_word_comp a b (subWord w)) f)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_10 (w : Nat) : realizes (opBits (w:=w) 10) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal z (wordPred a b (realizes_wordEq w)))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_11 (w : Nat) : realizes (opBits (w:=w) 11) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal z (wordPred a b (realizes_wordUlt w)))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_12 (w : Nat) : realizes (opBits (w:=w) 12) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal z (wordPred a b (realizes_wordSlt w)))
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_13 (w : Nat) : realizes (opBits (w:=w) 13) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  have hm := cellReal (realizes_wordMux af b c) (flagMux af bf cf)
  have he : (fun x : Bits (3*(w+1)) => encode ((if (inputCell x 0).2 then (inputCell x 1).1 else (inputCell x 2).1), (if (inputCell x 0).2 then (inputCell x 1).2 else (inputCell x 2).2))) =
      fun x => encode (if (inputCell x 0).2 then inputCell x 1 else inputCell x 2) := by
    funext x; cases (inputCell x 0).2 <;> rfl
  rw [he] at hm
  apply realizes_mono hm; nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_14 (w : Nat) : realizes (opBits (w:=w) 14) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal (realizes_wordMux af one z) af)
  nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_15 (w : Nat) : realizes (opBits (w:=w) 15) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal a (wordBit a 0)); nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_16 (w : Nat) : realizes (opBits (w:=w) 16) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal a (realizes_boolEq af bf)); nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem op_17 (w : Nat) : realizes (opBits (w:=w) 17) (30*(w+1)*(Nat.clog 2 w+1)) := by
  have a := cellWord w 0
  have b := cellWord w 1
  have c := cellWord w 2
  have af := cellFlag w 0
  have bf := cellFlag w 1
  have cf := cellFlag w 2
  have z := realizes_const (n:=3*(w+1)) (wordBits (0 : BitVec w))
  have one := realizes_const (n:=3*(w+1)) (wordBits (1 : BitVec w))
  have f := realizes_const (n:=3*(w+1)) (fun _ : Fin 1 => false)
  unfold opBits op
  apply realizes_mono (cellReal a (wordPred (f:=fun p q => p.getLsbD q.toNat) a b (dynamicBit w))); nlinarith [Nat.zero_le (w * Nat.clog 2 w),Nat.zero_le (Nat.clog 2 w)]

theorem allOps (w : Nat) (o : Fin 18) : realizes (opBits (w:=w) o) (30*(w+1)*(Nat.clog 2 w+1)) := by
  fin_cases o
  · exact op_0 w
  · exact op_1 w
  · exact op_2 w
  · exact op_3 w
  · exact op_4 w
  · exact op_5 w
  · exact op_6 w
  · exact op_7 w
  · exact op_8 w
  · exact op_9 w
  · exact op_10 w
  · exact op_11 w
  · exact op_12 w
  · exact op_13 w
  · exact op_14 w
  · exact op_15 w
  · exact op_16 w
  · exact op_17 w

theorem expressionQuasi {n : Nat} (e : Expr n) (w : Nat) :
    realizes (exprBits (w:=w) e) (exprBudget (fun _ => 30) e * ((w+1)*(Nat.clog 2 w+1))) := by
  rw [← exprBudget_scale]
  apply expression_realizes
  intro o
  simpa only [Nat.mul_assoc] using allOps w o

end TaggedBits

namespace TaggedBits
open SignedTraceCircuit SignedTraceAssembly
open SignedTraceExpr (Cell encode decode inputCell decode_encode encode_decode)
theorem evaluate_pad {w n : Nat} (l : List (Cell w)) (e : Expr n) :
    evaluate l e = evaluate (List.ofFn (fun i : Fin n => l[i.val]?.getD (0,false))) e := by
  induction e with
  | mk a f ih =>
    rcases a with i|o
    · simp [evaluate,WType.elim,i.isLt]
    · change op o (fun i => evaluate l (f i)) = op o (fun i => evaluate _ (f i))
      rw [show (fun i => evaluate l (f i)) = (fun i => evaluate _ (f i)) from funext ih]

theorem evalComposed {w n p : Nat} (e : Expr n) (cells : Bits p→Fin n→Cell w)
    (B : Fin n→Nat) (hc : ∀ i, realizes (fun x => encode (cells x i)) (B i)) :
    realizes (fun x => encode (evaluate (List.ofFn (cells x)) e))
      ((∑ i, B i) + exprBudget (fun _ => 30) e*((w+1)*(Nat.clog 2 w+1))) := by
  have hp := realizes_comp (realizes_fin_family (fun i x=> encode (cells x i)) B hc) (expressionQuasi e w)
  have he : (fun x => exprBits e (flatten (fun i => encode (cells x i)))) =
      (fun x => encode (evaluate (List.ofFn (cells x)) e)) := by
    funext x
    unfold exprBits
    have hc' : (fun i => inputCell (flatten (fun i => encode (cells x i))) i) = cells x := by
      funext i
      simp only [inputCell,flatten_pair,decode_encode]
    change encode (evaluate (List.ofFn (fun i => inputCell (flatten (fun i => encode (cells x i))) i)) e) = _
    rw [hc']
  rwa [he] at hp
end TaggedBits


namespace TaggedBits
theorem widthCost (c m w : Nat) (hw : w ≤ c*2^m) (hm : 1 ≤ m) :
    (w+1)*(Nat.clog 2 w+1) ≤ ((c+1)*(Nat.clog 2 c+2))*2^m*m := by
  have hlog : Nat.clog 2 w ≤ m + Nat.clog 2 c := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact hw.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2^m) (Nat.le_pow_clog (b:=2) (by decide) c))
  have hb : w+1 ≤ (c+1)*2^m := by
    rw [Nat.add_mul,Nat.one_mul]
    have h : 1 ≤ 2^m := Nat.two_pow_pos m
    omega
  have hc : Nat.clog 2 w+1 ≤ (Nat.clog 2 c+2)*m := by
    have hm' : Nat.clog 2 c * 1 ≤ Nat.clog 2 c * m := Nat.mul_le_mul_left _ hm
    nlinarith
  calc
    _ ≤ ((c+1)*2^m)*((Nat.clog 2 c+2)*m) := Nat.mul_le_mul hb hc
    _ = _ := by ring
end TaggedBits

namespace TaggedSort
open scoped BigOperators
noncomputable section

abbrev Record (f g : Nat) := Fin f → BitVec g

def Tag {N g : Nat} (input output addr : Fin N → BitVec g) : Prop :=
  ∃ π : Equiv.Perm (Fin N), ∀ j, (addr j).toNat=(π j).val ∧ output j=input (π j)

theorem sameAddress_permutation {N g : Nat} (addr : Fin N → BitVec g)
    (π σ : Equiv.Perm (Fin N))
    (hπ : ∀ j, (addr j).toNat=(π j).val)
    (hσ : ∀ j, (addr j).toNat=(σ j).val) : π=σ := by
  ext j
  exact (hπ j).symm.trans (hσ j)

def address {g : Nat} (π : Equiv.Perm (Fin (2^g))) (j : Fin (2^g)) : BitVec g :=
  BitVec.ofNat g (π j).val

@[simp] theorem address_toNat {g : Nat} (π : Equiv.Perm (Fin (2^g))) (j : Fin (2^g)) :
    (address π j).toNat=(π j).val := by
  simp [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (π j).isLt]

theorem tag_realize {g : Nat} (input : Fin (2^g) → BitVec g) (π : Equiv.Perm (Fin (2^g))) :
    Tag input (input ∘ π) (address π) :=
  ⟨π,fun j => ⟨address_toNat π j,rfl⟩⟩

structure ShortAssignment (N f g : Nat) where
  out : Fin N → Record f g
  addr : Fin N → BitVec g

def shortAccept {N f g : Nat} {α : Type*} [LinearOrder α]
    (key : Record f g → α) (input : Fin N → Record f g) (a : ShortAssignment N f g) : Prop :=
  (∀ k : Fin f, Tag (fun j => input j k) (fun j => a.out j k) a.addr) ∧
  Monotone (fun j => toLex (key (a.out j),(a.addr j).toNat))

def canonical {g f : Nat} {α : Type*} [LinearOrder α]
    (key : Record f g → α) (input : Fin (2^g) → Record f g) : ShortAssignment (2^g) f g :=
  let π := Tuple.sort (key ∘ input)
  ⟨input ∘ π,address π⟩

theorem canonical_accept {g f : Nat} {α : Type*} [LinearOrder α]
    (key : Record f g → α) (input : Fin (2^g) → Record f g) :
    shortAccept key input (canonical key input) := by
  constructor
  · intro k
    exact tag_realize (fun j => input j k) (Tuple.sort (key ∘ input))
  · intro i j hij
    let π := Tuple.sort (key ∘ input)
    change toLex (key (input (π i)),(address π i).toNat) ≤
      toLex (key (input (π j)),(address π j).toNat)
    rw [address_toNat,address_toNat]
    apply Prod.Lex.toLex_le_toLex'.mpr
    constructor
    · exact Tuple.monotone_sort (key ∘ input) hij
    · intro h
      exact Tuple.isStable_sort (key ∘ input) hij h

theorem shortAccept_unique {g f : Nat} {α : Type*} [LinearOrder α]
    (hf : 0<f) (key : Record f g → α) (input : Fin (2^g) → Record f g)
    (a : ShortAssignment (2^g) f g) (ha : shortAccept key input a) : a=canonical key input := by
  obtain ⟨π,hπ⟩ := ha.1 ⟨0,hf⟩
  have hout (j : Fin (2^g)) : a.out j = input (π j) := by
    funext k
    obtain ⟨σ,hσ⟩ := ha.1 k
    have he := sameAddress_permutation a.addr π σ (fun j => (hπ j).1) (fun j => (hσ j).1)
    rw [he]
    exact (hσ j).2
  have horder (i j : Fin (2^g)) (hij : i≤j) :
      key (input (π i)) ≤ key (input (π j)) ∧
        (key (input (π i))=key (input (π j)) → π i ≤ π j) := by
    have ht := ha.2 hij
    change toLex (key (a.out i),(a.addr i).toNat) ≤ toLex (key (a.out j),(a.addr j).toNat) at ht
    rw [hout i,hout j,(hπ i).1,(hπ j).1] at ht
    exact Prod.Lex.toLex_le_toLex'.mp ht
  have hp : π = Tuple.sort (key ∘ input) := Tuple.eq_sort_iff.mpr
    ⟨fun i j hij => (horder i j hij).1,fun i j hij => (horder i j hij).2⟩
  cases a with
  | mk out addr =>
    have h₁ : out = input ∘ Tuple.sort (key ∘ input) := by
      funext j
      exact (hout j).trans (by rw [hp]; rfl)
    have h₂ : addr = address (Tuple.sort (key ∘ input)) := by
      funext j
      apply BitVec.eq_of_toNat_eq
      rw [address_toNat,← hp]
      exact (hπ j).1
    simp only [canonical,ShortAssignment.mk.injEq]
    exact ⟨h₁,h₂⟩

theorem shortAccept_existsUnique {g f : Nat} {α : Type*} [LinearOrder α]
    (hf : 0<f) (key : Record f g → α) (input : Fin (2^g) → Record f g) :
    ∃! a, shortAccept key input a :=
  ⟨canonical key input,canonical_accept key input,fun a ha => shortAccept_unique hf key input a ha⟩

/- Chunk every payload into actual g-bit fields (including padding).
   Since extractLsb' zero extends, no information is lost if B≤f*g. -/
def chunk {B g f : Nat} (x : BitVec B) : Record f g :=
  fun i => BitVec.extractLsb' (i.val*g) g x

theorem chunk_injective {B g f : Nat} (hg : 0<g) (hB : B≤f*g) :
    Function.Injective (chunk (B:=B) (g:=g) (f:=f)) := by
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Fin f := ⟨i/g, (Nat.div_lt_iff_lt_mul hg).mpr (hi.trans_le hB)⟩
  have h := congrArg (fun a : Record f g => (a k).getLsbD (i%g)) he
  simp only [chunk,BitVec.getLsbD_extractLsb',decide_eq_true_eq] at h
  have hmod : i%g<g := Nat.mod_lt _ hg
  have heq : k.val*g + i%g = i := by
    change i/g*g+i%g=i
    exact Nat.div_add_mod' i g
  simpa [hmod,heq] using h

end
end TaggedSort
namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section
universe u
variable {g f M : Nat} {α : Type u} [LinearOrder α]

structure Assignment (net : Network (2^g) M) (f g' : Nat) where
  stage : Fin (rounds net+1) → Fin M → Record f g'
  short : (r : Fin (rounds net)) → Fin (calls net r) → ShortAssignment (2^g) f g'

def localInput (net : Network (2^g) M) (a : Assignment net f g)
    (r : Fin (rounds net)) (b : Fin (calls net r)) : Fin (2^g) → Record f g :=
  fun j => a.stage (Fin.castSucc r) (wiring net r (blocks net r (b,j)))

def accepts (net : Network (2^g) M) (key : Record f g → α)
    (input : Fin M → Record f g) (a : Assignment net f g) : Prop :=
  a.stage 0 = input ∧ ∀ r : Fin (rounds net),
    (∀ b, shortAccept key (localInput net a r b) (a.short r b)) ∧
    (∀ b j, a.stage (Fin.succ r) (blocks net r (b,j)) = (a.short r b).out j) ∧
    (∀ i : Fin M, (∀ p : Fin (calls net r) × Fin (2^g), blocks net r p ≠ i) →
      a.stage (Fin.succ r) i = a.stage (Fin.castSucc r) (wiring net r i))

def canonicalNetwork (net : Network (2^g) M) (key : Record f g → α)
    (input : Fin M → Record f g) : Assignment net f g :=
  let tr := net.trace Tuple.sort (key ∘ input)
  let stage := fun r i => input (tr r i)
  ⟨stage,fun r b => canonical key (fun j => stage (Fin.castSucc r) (wiring net r (blocks net r (b,j))))⟩

theorem canonicalNetwork_accept (net : Network (2^g) M) (key : Record f g → α)
    (input : Fin M → Record f g) : accepts net key input (canonicalNetwork net key input) := by
  constructor
  · funext i
    simp [canonicalNetwork,trace_zero]
  · intro r
    have htr := trace_transition net Tuple.sort (key ∘ input) r
    refine ⟨fun b => canonical_accept _ _,?_,?_⟩
    · intro b j
      change input (net.trace Tuple.sort (key ∘ input) (Fin.succ r) (blocks net r (b,j))) =
        input (net.trace Tuple.sort (key ∘ input) (Fin.castSucc r)
          (wiring net r (blocks net r (b,Tuple.sort
            (fun t => key (input (net.trace Tuple.sort (key ∘ input) (Fin.castSucc r)
              (wiring net r (blocks net r (b,t)))))) j))))
      exact congrArg input (htr.1 b j)
    · intro i hi
      exact congrArg input (htr.2 i hi)

theorem network_unique (hf : 0<f) (net : Network (2^g) M) (key : Record f g → α)
    (input : Fin M → Record f g) (a b : Assignment net f g)
    (ha : accepts net key input a) (hb : accepts net key input b) : a=b := by
  classical
  have hstep (r : Fin (rounds net)) (he : a.stage (Fin.castSucc r) = b.stage (Fin.castSucc r)) :
      a.short r = b.short r := by
    funext j
    have hh : localInput net a r j = localInput net b r j := by
      funext k
      exact congrFun he _
    have h₁ := shortAccept_unique hf key (localInput net a r j) (a.short r j) ((ha.2 r).1 j)
    have h₂ := shortAccept_unique hf key (localInput net b r j) (b.short r j) ((hb.2 r).1 j)
    rw [hh] at h₁
    exact h₁.trans h₂.symm
  have hall : ∀ r : Fin (rounds net+1), a.stage r = b.stage r := by
    intro r
    induction r using Fin.induction with
    | zero => exact ha.1.trans hb.1.symm
    | succ r ih =>
      funext i
      by_cases h : ∃ p : Fin (calls net r) × Fin (2^g), blocks net r p = i
      · obtain ⟨⟨j,k⟩,rfl⟩ := h
        rw [(ha.2 r).2.1,(hb.2 r).2.1,hstep r ih]
      · have hh : ∀ p : Fin (calls net r) × Fin (2^g), blocks net r p ≠ i := fun p hp => h ⟨p,hp⟩
        rw [(ha.2 r).2.2 i hh,(hb.2 r).2.2 i hh,ih]
  cases a with
  | mk ast ash =>
    cases b with
    | mk bst bsh =>
      have h₁ : ast = bst := funext hall
      have h₂ : ash = bsh := funext fun r => hstep r (hall _)
      exact congrArg₂ (Assignment.mk) h₁ h₂

theorem network_existsUnique (hf : 0<f) (net : Network (2^g) M) (key : Record f g → α)
    (input : Fin M → Record f g) : ∃! a, accepts net key input a :=
  ⟨canonicalNetwork net key input,canonicalNetwork_accept net key input,
    fun a ha => network_unique hf net key input a _ ha (canonicalNetwork_accept net key input)⟩

theorem network_sorted (hf : 0<f) (net : Network (2^g) M) (hc : net.Correct.{u})
    (key : Record f g → α) (input : Fin M → Record f g) (a : Assignment net f g)
    (ha : accepts net key input a) :
    Monotone (key ∘ a.stage (Fin.last (rounds net))) := by
  rw [network_unique hf net key input a _ ha (canonicalNetwork_accept net key input)]
  have hsort := hc α Tuple.sort (fun key => Tuple.monotone_sort key) (key ∘ input)
  rw [trace_final] at hsort
  exact hsort

end
end TaggedSort
namespace TaggedSort
open scoped BigOperators
noncomputable section
def packBits {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem packBits_get {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i<n) :
    (packBits f).getLsbD i = f ⟨i,hi⟩ := by
  rw [packBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [hi]

def unchunk {B g f : Nat} (hg : 0<g) (hB : B≤f*g) (x : Record f g) : BitVec B :=
  packBits (fun i => (x ⟨i.val/g,(Nat.div_lt_iff_lt_mul hg).mpr (i.isLt.trans_le hB)⟩).getLsbD (i.val%g))

theorem unchunk_chunk {B g f : Nat} (hg : 0<g) (hB : B≤f*g) (x : BitVec B) :
    unchunk hg hB (chunk x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold unchunk
  rw [packBits_get _ i hi]
  simp only [chunk,BitVec.getLsbD_extractLsb']
  have hh : i/g*g+i%g=i := Nat.div_add_mod' i g
  simp [Nat.mod_lt _ hg,hh]

/- Low B bits actual row; next n bits globally unique source position;
   top bit distinguishes external padding, including when a row is inactive. -/
def payload {B n : Nat} (row : BitVec B) (position : Fin (2^n)) (pad : Bool) : BitVec (B+n+1) :=
  packBits (fun i => if i.val<B then row.getLsbD i.val
    else if i.val<B+n then (BitVec.ofNat n position.val).getLsbD (i.val-B)
    else pad)

theorem payload_row {B n : Nat} (row : BitVec B) (position : Fin (2^n)) (pad : Bool) :
    (payload row position pad).extractLsb' 0 B = row := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi,decide_true,Bool.true_and,zero_add]
  rw [payload,packBits_get _ i (by omega)]
  simp [hi]

theorem payload_position {B n : Nat} (row : BitVec B) (position : Fin (2^n)) (pad : Bool) :
    (payload row position pad).extractLsb' B n = BitVec.ofNat n position.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi,decide_true,Bool.true_and]
  rw [payload,packBits_get _ (B+i) (by omega)]
  simp [show ¬ B+i<B by omega,show B+i<B+n by omega]

theorem payload_pad {B n : Nat} (row : BitVec B) (position : Fin (2^n)) (pad : Bool) :
    (payload row position pad).getLsbD (B+n) = pad := by
  rw [payload,packBits_get _ (B+n) (by omega)]
  simp [show ¬ B+n<B by omega]

def accessKey {w t : Nat} (a : BitVec (2+3*w+t)) : Lex (Bool × Lex (Nat × Nat)) :=
  toLex (!(a.getLsbD 0),toLex ((a.extractLsb' 2 w).toNat,(a.extractLsb' (2+w) t).toNat))

def payloadKey {w t n : Nat} (p : BitVec ((2+3*w+t)+n+1)) :
    Lex (Bool × Lex (Lex (Bool × Lex (Nat × Nat)) × Nat)) :=
  toLex (p.getLsbD ((2+3*w+t)+n),toLex (accessKey (p.extractLsb' 0 (2+3*w+t)),(p.extractLsb' (2+3*w+t) n).toNat))

theorem payloadKey_spec {w t n : Nat} (a : BitVec (2+3*w+t)) (i : Fin (2^n)) (pad : Bool) :
    payloadKey (payload a i pad) = toLex (pad,toLex (accessKey a,i.val)) := by
  unfold payloadKey
  rw [payload_pad,payload_row,payload_position]
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt i.isLt]

end
end TaggedSort
namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section

abbrev AccessKey := Lex (Bool × Lex (Nat × Nat))
abbrev SortKey (M : Nat) := Lex (WithBot (WithTop AccessKey) × Fin M)

def paddedPayload {w t n X padding : Nat} (hm : X+padding=2^n)
    (rows : Fin X → BitVec (2+3*w+t)) : Fin (X+padding) → BitVec ((2+3*w+t)+n+1) :=
  Fin.addCases
    (fun i => payload (rows i) (Fin.cast hm (i.castAdd padding)) false)
    (fun i => payload (0 : BitVec (2+3*w+t)) (Fin.cast hm (i.natAdd X)) true)

def sortKey {w t n X padding : Nat} (hm : X+padding=2^n)
    (p : BitVec ((2+3*w+t)+n+1)) : SortKey (X+padding) :=
  toLex (if p.getLsbD ((2+3*w+t)+n) then ((⊤:WithTop AccessKey):WithBot (WithTop AccessKey))
    else ((accessKey (p.extractLsb' 0 (2+3*w+t)):WithTop AccessKey):WithBot (WithTop AccessKey)),
    Fin.cast hm.symm ⟨(p.extractLsb' (2+3*w+t) n).toNat,(p.extractLsb' (2+3*w+t) n).isLt⟩)

theorem paddedKey_eq {w t n X padding : Nat} (hm : X+padding=2^n)
    (rows : Fin X → BitVec (2+3*w+t)) :
    sortKey hm ∘ paddedPayload hm rows = SortingStable.tagged (padding:=padding) (accessKey ∘ rows) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Function.comp_apply,paddedPayload,Fin.addCases_left,sortKey,payload_pad,Bool.false_eq_true,if_false,
      payload_row,payload_position,SortingStable.tagged,SortingStable.base]
    congr 1
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
  · intro j
    simp only [Function.comp_apply,paddedPayload,Fin.addCases_right,sortKey,payload_pad,if_true,payload_position,
      SortingStable.tagged,SortingStable.base]
    congr 1
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)

def paddedRecords {w t n X padding g f : Nat} (hm : X+padding=2^n)
    (rows : Fin X → BitVec (2+3*w+t)) : Fin (X+padding) → Record f g :=
  fun j => chunk (paddedPayload hm rows j)

def recordKey {w t n X padding g f : Nat} (hm : X+padding=2^n) (hg : 0<g)
    (hb : (2+3*w+t)+n+1≤f*g) (r : Record f g) : SortKey (X+padding) :=
  sortKey hm (unchunk hg hb r)

theorem paddedRecords_key {w t n X padding g f : Nat} (hm : X+padding=2^n) (hg : 0<g)
    (hb : (2+3*w+t)+n+1≤f*g) (rows : Fin X → BitVec (2+3*w+t)) :
    recordKey hm hg hb ∘ paddedRecords (g:=g) (f:=f) hm rows =
      SortingStable.tagged (padding:=padding) (accessKey ∘ rows) := by
  rw [← paddedKey_eq hm rows]
  funext i
  simp [Function.comp_def,recordKey,paddedRecords,unchunk_chunk]

theorem stable_output {w t n X padding g f : Nat} (hm : X+padding=2^n) (hg : 0<g)
    (hb : (2+3*w+t)+n+1≤f*g) (hf : 0<f)
    (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (rows : Fin X → BitVec (2+3*w+t))
    (a : Assignment net f g) (ha : accepts net (recordKey hm hg hb) (paddedRecords hm rows) a) :
    ∀ j : Fin X,
      ((unchunk hg hb (a.stage (Fin.last (rounds net)) (j.castAdd padding))).extractLsb' 0 (2+3*w+t)) =
        rows (Tuple.sort (accessKey ∘ rows) j) := by
  intro j
  rw [network_unique hf net (recordKey hm hg hb) (paddedRecords hm rows) a _ ha
    (canonicalNetwork_accept net _ _)]
  let tr := net.trace Tuple.sort (SortingStable.tagged (padding:=padding) (accessKey ∘ rows))
  have hsorted := hc (SortKey (X+padding)) Tuple.sort (fun key => Tuple.monotone_sort key)
    (SortingStable.tagged (padding:=padding) (accessKey ∘ rows))
  rw [trace_final] at hsorted
  have hp := SortingStable.stable_output (padding:=padding) (accessKey ∘ rows)
    (tr (Fin.last (rounds net))) hsorted j
  change (unchunk hg hb (paddedRecords hm rows
    (net.trace Tuple.sort (recordKey hm hg hb ∘ paddedRecords hm rows) (Fin.last (rounds net)) (j.castAdd padding)))).extractLsb' 0 _ = _
  rw [paddedRecords_key hm hg hb rows]
  change (unchunk hg hb (paddedRecords hm rows (tr (Fin.last (rounds net)) (j.castAdd padding)))).extractLsb' 0 _ = _
  rw [hp]
  simp only [paddedRecords,unchunk_chunk,paddedPayload,Fin.addCases_left,payload_row]

/- Fixed integer work bound in terms of exponent ratio and exact network
   width. One shared g-bit address for all payload chunks and duplicate
   fields for each tag. This counts all stage bits as well, including
   inactive/nonmoving wires, rather than relying on volume alone. -/
def bitBudget {g M : Nat} (net : Network (2^g) M) (fields : Nat) : Nat :=
  64*(fields+1)*g*(2^g*totalCalls net + M*(rounds net+1) + volume net)

theorem resource_uniform (g n c : Nat) (hg : 4≤g) (hgn : g≤n) (hn : n≤c*g) :
    SortingResource.resource g n ≤ 6*(1+c)^32 := by
  have hh := SortingResource.resource_bound g n hg hgn
  have hp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have he : (n:ℝ)/(g:ℝ) ≤ c := (div_le_iff₀ hp).mpr (by exact_mod_cast hn)
  have hr : (SortingResource.resource g n:ℝ) ≤ 6*(1+(c:ℝ))^32 := by
    exact hh.trans (by gcongr)
  exact_mod_cast hr

theorem actual_network_budget (g n c fields : Nat) (hg : 4≤g) (hgn : g≤n) (hn : n≤c*g) :
    ∃ net : Network (2^g) (2^n), net.Correct.{0} ∧
      bitBudget net fields ≤ 64*(fields+1)*g*(2^n*(2*(6*(1+c)^32)+1)) ∧
      2^g*totalCalls net ≤ 2^n*(6*(1+c)^32) := by
  obtain ⟨net,hc,hr,hw⟩ := LongSort.network_resource.{0} g n hg hgn
  have hres := resource_uniform g n c hg hgn hn
  refine ⟨net,hc,?_,?_⟩
  · unfold bitBudget
    apply Nat.mul_le_mul_left
    have hr' := Nat.mul_le_mul_left (2^n) (Nat.add_le_add_right (hr.trans hres) 1)
    have hw' := hw.trans (Nat.mul_le_mul_left (2^n) hres)
    calc
      _ = (2^g*totalCalls net+volume net)+2^n*(rounds net+1) := by ring
      _ ≤ 2^n*(6*(1+c)^32)+2^n*(6*(1+c)^32+1) := Nat.add_le_add hw' hr'
      _ = _ := by ring
  · exact (Nat.le_add_right _ _).trans (hw.trans (Nat.mul_le_mul_left _ hres))

end
end TaggedSort
namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section

def longLength (g X : Nat) : Nat := max (2^g) X
def longExp (g X : Nat) : Nat := Nat.clog 2 (longLength g X)
def fieldCount (widthConstant slots : Nat) := 6*widthConstant+2*(6+slots)+4

theorem le_two_pow_aux (s : Nat) : s ≤ 2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have hp : 0<2^s := by positivity
    omega

theorem longExp_bounds (g h L X slots : Nat) (hg : 4≤g) (hh : h≤2*g)
    (hL : L≤(2^h)^3) (hX : X ≤ slots*L) :
    g≤longExp g X ∧ longExp g X≤(6+slots)*g ∧
      X≤2^(longExp g X) ∧ 2^(longExp g X)≤2*(2^g+slots*L) := by
  have hgpos : 0<g := by omega
  have hN : 1<2^g := by
    have hh := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤g by omega)
    omega
  have hle : 2^g ≤ longLength g X := le_max_left _ _
  have hLp := hN.trans_le hle
  have hclog := SortingResource.clog_width hLp
  refine ⟨?_,?_,(le_max_right _ _).trans hclog.1,?_⟩
  · calc
      g = Nat.clog 2 (2^g) := (Nat.clog_pow 2 g (by decide)).symm
      _ ≤ _ := Nat.clog_mono_right _ hle
  · have hslots := le_two_pow_aux slots
    have hL' : L≤2^(6*g) := hL.trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega))
    have hx : X≤2^((6+slots)*g) := calc
      _ ≤ slots*L := hX
      _ ≤ 2^slots*2^(6*g) := Nat.mul_le_mul hslots hL'
      _ = 2^(slots+6*g) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by nlinarith)
    have hwhole : longLength g X≤2^((6+slots)*g) :=
      max_le (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by nlinarith)) hx
    calc
      _ ≤ Nat.clog 2 (2^((6+slots)*g)) := Nat.clog_mono_right _ hwhole
      _ = _ := Nat.clog_pow 2 _ (by decide)
  · exact hclog.2.trans (Nat.mul_le_mul_left 2 (max_le (Nat.le_add_right _ _) (hX.trans (Nat.le_add_left _ _))))

theorem fieldCount_suffices (widthConstant slots g h L X w : Nat)
    (hg : 4≤g) (hh : h≤2*g) (hL : L≤(2^h)^3) (hX : X ≤ slots*L)
    (hw : w≤widthConstant*h) :
    (2+3*w+(1+Nat.clog 2 X))+longExp g X+1≤fieldCount widthConstant slots*g := by
  have hn := (longExp_bounds g h L X slots hg hh hL hX).2.1
  have hx : Nat.clog 2 X≤longExp g X := Nat.clog_mono_right _ (le_max_right _ _)
  have hw' : w≤(2*widthConstant)*g := hw.trans (by
    calc
      _ ≤ widthConstant*(2*g) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring)
  unfold fieldCount
  nlinarith

theorem budget_linear (widthConstant slots g h L X : Nat) (hg : 4≤g) (hh : h≤2*g)
    (hgH : g≤h) (hL : L≤(2^h)^3) (hX : X ≤ slots*L) :
    ∃ net : Network (2^g) (2^(longExp g X)), net.Correct.{0} ∧
      bitBudget net (fieldCount widthConstant slots) ≤
        (128*(fieldCount widthConstant slots+1)*(slots+1)*(2*(6*(1+(6+slots))^32)+1))*(L+2^g)*h := by
  obtain ⟨hgn,hn,hpad,hw⟩ := longExp_bounds g h L X slots hg hh hL hX
  obtain ⟨net,hc,hb,hcall⟩ := actual_network_budget g (longExp g X) (6+slots)
    (fieldCount widthConstant slots) hg hgn hn
  refine ⟨net,hc,hb.trans ?_⟩
  let C := 2*(6*(1+(6+slots))^32)+1
  have hsize : 2^(longExp g X) ≤ 2*(slots+1)*(L+2^g) := by
    calc
      _ ≤ 2*(2^g+slots*L) := hw
      _ ≤ 2*((slots+1)*2^g+(slots+1)*L) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right (2^g) (show 1≤slots+1 by omega)) (Nat.mul_le_mul_right L (by omega))
      _ = _ := by ring
  have hmul := Nat.mul_le_mul hgH (Nat.mul_le_mul_right C hsize)
  change 64*(fieldCount widthConstant slots+1)*g*(2^(longExp g X)*C) ≤ 128*(fieldCount widthConstant slots+1)*(slots+1)*C*(L+2^g)*h
  calc
    _ = 64*(fieldCount widthConstant slots+1)*(g*(2^(longExp g X)*C)) := by ring
    _ ≤ 64*(fieldCount widthConstant slots+1)*(h*(2*(slots+1)*(L+2^g)*C)) :=
      Nat.mul_le_mul_left _ hmul
    _ = _ := by ring

end
end TaggedSort
namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section

abbrev CallPorts (N f g : Nat) := Fin f × Fin 3 × Fin N × Fin g
theorem callPorts_card (N f g : Nat) : Fintype.card (CallPorts N f g) = 3*f*N*g := by
  simp [CallPorts,Fintype.card_prod]
  ring

def tagWord {N f g : Nat} (input : Fin N → Record f g) (a : ShortAssignment N f g)
    (k : Fin f) (side : Fin 3) (j : Fin N) : BitVec g :=
  if side.val=0 then input j k else if side.val=1 then a.out j k else a.addr j

theorem tagWord_input {N f g : Nat} (input : Fin N → Record f g) (a : ShortAssignment N f g)
    (k : Fin f) (j : Fin N) : tagWord input a k 0 j = input j k := rfl
theorem tagWord_output {N f g : Nat} (input : Fin N → Record f g) (a : ShortAssignment N f g)
    (k : Fin f) (j : Fin N) : tagWord input a k 1 j = a.out j k := rfl
theorem tagWord_address {N f g : Nat} (input : Fin N → Record f g) (a : ShortAssignment N f g)
    (k : Fin f) (j : Fin N) : tagWord input a k 2 j = a.addr j := rfl

def tagPortBits {N f g : Nat} (input : Fin N → Record f g) (a : ShortAssignment N f g) :
    CallPorts N f g → Bool := fun ⟨k,side,j,b⟩ => (tagWord input a k side j).getLsbD b.val

theorem all_tagPorts_valid {N f g : Nat} {α : Type*} [LinearOrder α]
    (key : Record f g → α) (input : Fin N → Record f g) (a : ShortAssignment N f g)
    (ha : shortAccept key input a) :
    ∀ k : Fin f, Tag (tagWord input a k 0) (tagWord input a k 1) (tagWord input a k 2) := by
  intro k
  exact ha.1 k

/- Each per-field address port may be a distinct wire. A chain of equal
   bit checks uniquely fixes them from the first address port. -/
def copyAddressCheck {N g : Nat} (f : Nat) (addr : Fin N → BitVec g)
    (copies : Fin (f+1) → Fin N → BitVec g) : Prop :=
  copies 0 = addr ∧ ∀ i : Fin f, ∀ j : Fin N, ∀ k : Fin g,
    (copies i.castSucc j).getLsbD k.val = (copies i.succ j).getLsbD k.val

theorem copyAddress_unique {N g : Nat} (f : Nat) (addr : Fin N → BitVec g)
    (copies : Fin (f+1) → Fin N → BitVec g) (h : copyAddressCheck f addr copies) :
    copies = fun _ => addr := by
  funext i
  induction i using Fin.induction with
  | zero => exact h.1
  | succ i ih =>
    funext j
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have he := h.2 i j ⟨k,hk⟩
    rw [ih] at he
    exact he.symm

theorem copyAddress_existsUnique {N g : Nat} (f : Nat) (addr : Fin N → BitVec g) :
    ∃! copies, copyAddressCheck f addr copies :=
  ⟨fun _ => addr,⟨rfl,fun _ _ _ => rfl⟩,fun c h => copyAddress_unique f addr c h⟩

theorem copyAddress_testCount (N f g : Nat) :
    Fintype.card (Fin f × Fin N × Fin g) = f*N*g := by simp; ring

theorem adjacent_check {N : Nat} {α : Type*} [LinearOrder α] (key : Fin (N+1) → α) :
    Monotone key ↔ ∀ j : Fin N,key j.castSucc ≤ key j.succ :=
  Fin.monotone_iff_le_succ

end
end TaggedSort
namespace TaggedSort
open LongSort
noncomputable section

theorem exact_short_sort_layout (widthConstant slots g h L X w : Nat)
    (hg : 4≤g) (hh : h≤2*g) (hgH : g≤h)
    (hL : L≤(2^h)^3) (hX : X ≤ slots*L) (hw : w≤widthConstant*h) :
    let n := longExp g X
    let t := 1+Nat.clog 2 X
    let f := fieldCount widthConstant slots
    ∃ (padding : Nat) (hm : X+padding=2^n) (net : Network (2^g) (X+padding)),
      bitBudget net f ≤ (128*(f+1)*(slots+1)*(2*(6*(1+(6+slots))^32)+1))*(L+2^g)*h ∧
      ∀ rows : Fin X → BitVec (2+3*w+t),
        ∃! a : Assignment net f g,
          accepts net (recordKey hm (show 0<g by omega)
            (fieldCount_suffices widthConstant slots g h L X w hg hh hL hX hw))
            (paddedRecords hm rows) a ∧
          (∀ j : Fin X,
            ((unchunk (show 0<g by omega)
              (fieldCount_suffices widthConstant slots g h L X w hg hh hL hX hw)
              (a.stage (Fin.last (rounds net)) (j.castAdd padding))).extractLsb' 0 (2+3*w+t)) =
              rows (Tuple.sort (accessKey ∘ rows) j)) := by
  classical
  let n := longExp g X
  let t := 1+Nat.clog 2 X
  let f := fieldCount widthConstant slots
  have hb : (2+3*w+t)+n+1≤f*g :=
    fieldCount_suffices widthConstant slots g h L X w hg hh hL hX hw
  have hf : 0<f := by unfold f fieldCount; omega
  have hp := (longExp_bounds g h L X slots hg hh hL hX).2.2.1
  let padding := 2^n-X
  have hm : X+padding=2^n := by dsimp [padding,n]; omega
  obtain ⟨net,hc,hbudget⟩ := budget_linear widthConstant slots g h L X hg hh hgH hL hX
  let net' := castNetwork hm.symm net
  have hc' := castNetwork_correct hm.symm net hc
  refine ⟨padding,hm,net',?_,?_⟩
  · have he : bitBudget net' f = bitBudget net f := by
      unfold bitBudget
      simp only [net',castNetwork_rounds,castNetwork_calls,castNetwork_volume,hm]
      rfl
    rw [he]
    exact hbudget
  · intro rows
    let key := recordKey hm (show 0<g by omega) hb
    let input := paddedRecords (g:=g) (f:=f) hm rows
    let a := canonicalNetwork net' key input
    have ha : accepts net' key input a := canonicalNetwork_accept net' key input
    refine ⟨a,⟨ha,stable_output hm (show 0<g by omega) hb hf net' hc' rows a ha⟩,?_⟩
    intro b hb
    exact network_unique hf net' key input b a hb.1 ha

end
end TaggedSort

namespace TaggedTensor
open scoped BigOperators
theorem nested_count {W : Type} [DecidableEq W] {a b c d : Nat}
    (f : Fin a → Fin b → Fin c → Fin d → W) (w : W) :
    ((List.ofFn (fun i : Fin a=>i)).flatMap (fun i=>
      (List.ofFn (fun j : Fin b=>j)).flatMap (fun j=>
        (List.ofFn (fun k : Fin c=>k)).flatMap (fun k=>List.ofFn (f i j k))))).count w =
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ∑ l : Fin d, if f i j k l=w then (1:Nat) else 0 := by
  simp only [List.count_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def,List.count_ofFn,Finset.sum_boole]
  norm_cast
theorem nested_length {W : Type} {a b c d : Nat}
    (f : Fin a → Fin b → Fin c → Fin d → W) :
    ((List.ofFn (fun i : Fin a=>i)).flatMap (fun i=>
      (List.ofFn (fun j : Fin b=>j)).flatMap (fun j=>
        (List.ofFn (fun k : Fin c=>k)).flatMap (fun k=>List.ofFn (f i j k))))).length =
      a*b*c*d := by
  simp [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Nat.mul_assoc]
end TaggedTensor

open Classical
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F : Type} [Fintype P] [Fintype F]
abbrev V := P⊕F
variable (n : V (P:=P) (F:=F) → Nat)
abbrev Slot := Σ v : P⊕F, Fin (n v)
abbrev Chain := Σ v : P⊕F, Fin (n v+1)
abbrev Wire := Chain n ⊕ Slot n
def root (v : P⊕F) : Wire n := .inl ⟨v,0⟩
def before (s : Slot n) : Wire n := .inl ⟨s.1,s.2.castSucc⟩
def after (s : Slot n) : Wire n := .inl ⟨s.1,s.2.succ⟩
def leaf (s : Slot n) : Wire n := .inr s
def last (v : P⊕F) : Wire n := .inl ⟨v,Fin.last (n v)⟩
def copyIndex (s : Slot n) (i : Fin 3) : Wire n :=
  if i=0 then before n s else if i=1 then after n s else leaf n s
def copyTable (a : Fin 3 → Bool) : Int :=
  if a 0=a 1 ∧ a 0=a 2 then 1 else 0
def terminalTable (_ : Fin 1 → Bool) : Int := 1

def correct (w : Wire n → Bool) : Prop :=
  ∀ s, copyTable (fun i=>w (copyIndex n s i)) ≠ 0

theorem correct_iff (w : Wire n → Bool) : correct n w ↔
    ∀ s, w (before n s)=w (after n s) ∧ w (before n s)=w (leaf n s) := by
  simp [correct,copyTable,copyIndex]

def extend (a : P⊕F → Bool) : Wire n → Bool :=
  Sum.elim (fun s => a s.1) (fun s => a s.1)

theorem extend_correct (a : P⊕F → Bool) : correct n (extend n a) := by
  rw [correct_iff]
  intro s
  exact ⟨rfl,rfl⟩

theorem chain_constant (w : Wire n → Bool) (hw : correct n w) (v : P⊕F)
    (i : Fin (n v+1)) : w (.inl ⟨v,i⟩)=w (root n v) := by
  have hh := (correct_iff n w).1 hw
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    calc
      _ = w (before n ⟨v,i⟩) := (hh ⟨v,i⟩).1.symm
      _ = _ := ih

theorem leaf_constant (w : Wire n → Bool) (hw : correct n w) (s : Slot n) :
    w (leaf n s)=w (root n s.1) :=
  ((correct_iff n w).1 hw s).2.symm.trans (chain_constant n w hw s.1 s.2.castSucc)

theorem extend_unique (w : Wire n → Bool) (hw : correct n w) :
    w = extend n (fun v => w (root n v)) := by
  funext i
  cases i with
  | inl c => exact chain_constant n w hw c.1 c.2
  | inr s => exact leaf_constant n w hw s

theorem exact_fanout (a : P⊕F → Bool) :
    ∃! w : Wire n → Bool, correct n w ∧ ∀ v, w (root n v)=a v := by
  refine ⟨extend n a,⟨extend_correct n a,fun _=>rfl⟩,?_⟩
  intro w hw
  rw [extend_unique n w hw.1]
  congr
  funext v
  exact hw.2 v

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F : Type} [Fintype P] [Fintype F]
variable (n : P⊕F → Nat)
def occCount {A B : Type} [Fintype A] (f : A→B) (b : B) : Nat :=
  ∑ a, @ite Nat (f a=b) (Classical.propDecidable _) 1 0

theorem count_inj {A B : Type} [Fintype A] (f : A→B) (hf : Function.Injective f) (b : B) :
    occCount f b = if b ∈ Set.range f then 1 else 0 := by
  classical
  by_cases hb : b∈Set.range f
  · obtain ⟨a,rfl⟩ := hb
    rw [if_pos (Set.mem_range_self a)]
    unfold occCount
    rw [Finset.sum_eq_single a]
    · simp
    · intro x hx hn
      simp [show f x ≠ f a from fun h=>hn (hf h)]
    · simp
  · rw [if_neg hb]
    unfold occCount
    exact Finset.sum_eq_zero (fun a _ => if_neg (fun h => hb ⟨a,h⟩))

theorem before_inj : Function.Injective (before n) := by
  intro a b h
  obtain ⟨v,i⟩ := a
  obtain ⟨u,j⟩ := b
  have he : v=u := congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) h
  subst u
  congr 1
  exact Fin.ext (congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) h)

theorem after_inj : Function.Injective (after n) := by
  intro a b h
  obtain ⟨v,i⟩ := a
  obtain ⟨u,j⟩ := b
  have he : v=u := congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) h
  subst u
  congr 1
  apply Fin.ext
  have hh := congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) h
  change i.val+1=j.val+1 at hh
  omega

theorem root_inj : Function.Injective (root n) := by
  intro a b h
  exact congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) h

theorem last_inj : Function.Injective (last n) := by
  intro a b h
  exact congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) h

theorem before_or_last (w : Chain n) :
    (Sum.inl w : Wire n) ∈ Set.range (before n) ↔ w.2.val < n w.1 := by
  constructor
  · rintro ⟨⟨v,i⟩,hi⟩
    obtain ⟨u,j⟩ := w
    have he : v=u := congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) hi
    subst u
    have hh : i.val=j.val := congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) hi
    exact hh ▸ i.isLt
  · intro h
    exact ⟨⟨w.1,⟨w.2.val,h⟩⟩,by congr 2 <;> rfl⟩

theorem last_mem (w : Chain n) :
    (Sum.inl w : Wire n) ∈ Set.range (last n) ↔ w.2.val = n w.1 := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,j⟩ := w
    have he : v=u := congrArg (fun w : Wire n => match w with | .inl c=>c.1 | .inr s=>s.1) hv
    subst u
    exact (congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) hv).symm
  · obtain ⟨v,i⟩ := w
    intro h
    have hh : Fin.last (n v)=i := Fin.ext h.symm
    exact ⟨v,by change (Sum.inl (⟨v,Fin.last (n v)⟩ : Chain n) : Wire n) = Sum.inl ⟨v,i⟩; rw [hh]⟩

theorem after_mem (w : Chain n) :
    (Sum.inl w : Wire n) ∈ Set.range (after n) ↔ 0<w.2.val := by
  constructor
  · rintro ⟨⟨v,i⟩,hi⟩
    have hh : i.val+1=w.2.val := congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) hi
    omega
  · obtain ⟨v,i⟩ := w
    intro h
    change 0 < i.val at h
    have hh : i.val-1<n v := by have := i.isLt; omega
    let j : Fin (n v) := ⟨i.val-1,hh⟩
    have he : j.succ=i := Fin.ext (by dsimp [j]; omega)
    exact ⟨⟨v,j⟩,by change (Sum.inl (⟨v,j.succ⟩ : Chain n) : Wire n) = Sum.inl ⟨v,i⟩; rw [he]⟩

def freeRoot (f : F) : Wire n := root n (.inr f)
def pinRoot (p : P) : Wire n := root n (.inl p)
theorem freeRoot_inj : Function.Injective (freeRoot n) :=
  fun _ _ h => Sum.inr.inj ((root_inj n) h)
theorem pinRoot_inj : Function.Injective (pinRoot n) :=
  fun _ _ h => Sum.inl.inj ((root_inj n) h)

theorem root_partition (w : Chain n) :
    (Sum.inl w : Wire n) ∈ Set.range (freeRoot n) ∨
      (Sum.inl w : Wire n) ∈ Set.range (pinRoot n) ↔ w.2.val=0 := by
  constructor
  · rintro (⟨f,hf⟩|⟨p,hp⟩)
    · exact (congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) hf).symm
    · exact (congrArg (fun w : Wire n => match w with | .inl c=>c.2.val | .inr s=>s.2.val) hp).symm
  · obtain ⟨v,i⟩ := w
    intro h
    have hi : i=0 := Fin.ext h
    subst i
    cases v with
    | inl p => exact Or.inr ⟨p,rfl⟩
    | inr f => exact Or.inl ⟨f,rfl⟩

theorem roots_disjoint (w : Wire n) : ¬(w∈Set.range (freeRoot n) ∧ w∈Set.range (pinRoot n)) := by
  rintro ⟨⟨f,hf⟩,⟨p,hp⟩⟩
  have he := (root_inj n) (hf.trans hp.symm)
  cases he

def totalCount (w : Wire n) : Nat :=
  occCount (before n) w + occCount (after n) w + 2*occCount (leaf n) w +
    occCount (last n) w + occCount (freeRoot n) w

theorem totalCount_exact (w : Wire n) :
    totalCount n w = if w∈Set.range (pinRoot n) then 1 else 2 := by
  classical
  unfold totalCount
  rw [count_inj _ (before_inj n),count_inj _ (after_inj n),
    count_inj (leaf n) (show Function.Injective (leaf n) from Sum.inr_injective),count_inj _ (last_inj n),count_inj _ (freeRoot_inj n)]
  cases w with
  | inl c =>
    have hb := before_or_last n c
    have hl := last_mem n c
    have ha := after_mem n c
    have hn : ¬(Sum.inl c : Wire n) ∈ Set.range (leaf n) := by rintro ⟨s,h⟩; cases h
    rw [if_neg hn]
    have hc := c.2.isLt
    have hr := root_partition n c
    have hd := roots_disjoint n (.inl c)
    split_ifs at * <;> simp_all <;> omega
  | inr s =>
    have hb : ¬(Sum.inr s : Wire n) ∈ Set.range (before n) := by rintro ⟨a,h⟩; cases h
    have ha : ¬(Sum.inr s : Wire n) ∈ Set.range (after n) := by rintro ⟨a,h⟩; cases h
    have hl : ¬(Sum.inr s : Wire n) ∈ Set.range (last n) := by rintro ⟨a,h⟩; cases h
    have hf : ¬(Sum.inr s : Wire n) ∈ Set.range (freeRoot n) := by rintro ⟨a,h⟩; cases h
    have hp : ¬(Sum.inr s : Wire n) ∈ Set.range (pinRoot n) := by rintro ⟨a,h⟩; cases h
    simp [hb,ha,hl,hf,hp,leaf]

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F O : Type} [Fintype P] [Fintype F] [Fintype O]
def fanCount (var : O → P⊕F) (v : P⊕F) : Nat := Fintype.card {o : O // var o=v}
def slotEquiv (var : O → P⊕F) : O ≃ Slot (fanCount var) :=
  (Equiv.sigmaFiberEquiv var).symm.trans (Equiv.sigmaCongrRight (fun v => Fintype.equivFin {o : O // var o=v}))
theorem slotEquiv_var (var : O → P⊕F) (o : O) :
    (slotEquiv var o).1=var o := rfl

variable (n : P⊕F → Nat)
abbrev Internal := {w : Wire n // w ∉ Set.range (pinRoot n)}
def internalRoot (f : F) : Internal n :=
  ⟨freeRoot n f,fun h => roots_disjoint n _ ⟨Set.mem_range_self f,h⟩⟩
theorem internalRoot_inj : Function.Injective (internalRoot n) :=
  fun _ _ h => freeRoot_inj n (congrArg Subtype.val h)

def pinWireEquiv : P⊕Internal n ≃ Wire n :=
  (Equiv.sumCongr (Equiv.ofInjective (pinRoot n) (pinRoot_inj n)) (Equiv.refl _)).trans
   (Equiv.Set.sumCompl (Set.range (pinRoot n)))
theorem pinWireEquiv_pin (p : P) : pinWireEquiv n (.inl p)=pinRoot n p := rfl
theorem pinWireEquiv_internal (w : Internal n) : pinWireEquiv n (.inr w)=w.val := rfl

def intCount := Fintype.card (Internal n)
def codeEquiv : Wire n ≃ Fin (Fintype.card P + intCount n) :=
  (pinWireEquiv n).symm.trans ((Equiv.sumCongr (Fintype.equivFin P) (Fintype.equivFin (Internal n))).trans finSumFinEquiv)
theorem code_pin (p : P) :
    (codeEquiv n (pinRoot n p)).val=(Fintype.equivFin P p).val := by
  unfold codeEquiv
  have he : (pinWireEquiv n).symm (pinRoot n p)=.inl p := (pinWireEquiv n).symm_apply_eq.mpr rfl
  rw [Equiv.trans_apply,he]
  change (finSumFinEquiv (n:=intCount n) (Sum.inl (Fintype.equivFin P p))).val = _
  rfl
theorem code_internal (w : Internal n) :
    (codeEquiv n w.val).val=Fintype.card P+(Fintype.equivFin (Internal n) w).val := by
  unfold codeEquiv
  have he : (pinWireEquiv n).symm w.val=.inr w := (pinWireEquiv n).symm_apply_eq.mpr rfl
  rw [Equiv.trans_apply,he]
  change (finSumFinEquiv (m:=Fintype.card P) (Sum.inr (Fintype.equivFin (Internal n) w))).val = _
  rfl

def traceIndex {T : Type} (e : T ↪ F) : T ↪ Fin (intCount n) :=
  ⟨fun t => Fintype.equivFin (Internal n) (internalRoot n (e t)),
    fun _ _ h => e.injective (internalRoot_inj n ((Fintype.equivFin (Internal n)).injective h))⟩

theorem code_trace {T : Type} (e : T ↪ F) (t : T) :
    (codeEquiv n (freeRoot n (e t))).val=Fintype.card P+(traceIndex n e t).val := code_internal n (internalRoot n (e t))

theorem count_slots (var : O → P⊕F) : Fintype.card (Slot (fanCount var))=Fintype.card O :=
  Fintype.card_congr (slotEquiv var).symm

theorem count_chain : Fintype.card (Chain n)=Fintype.card (Slot n)+Fintype.card (P⊕F) := by
  simp [Fintype.card_sigma,Finset.sum_add_distrib]

theorem count_wires : Fintype.card (Wire n)=2*Fintype.card (Slot n)+Fintype.card (P⊕F) := by
  simp only [Fintype.card_sum,count_chain]
  omega

theorem count_internal : intCount n=2*Fintype.card (Slot n)+Fintype.card F := by
  have hh := Fintype.card_congr (pinWireEquiv n)
  rw [count_wires,Fintype.card_sum,Fintype.card_sum] at hh
  unfold intCount
  omega

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4)
abbrev Occ := (Σ g : G, Fin (ar g).val) ⊕ (C × B)
variable (var : Occ (C:=C) (B:=B) ar → P⊕F)
abbrev Node := G ⊕ (Slot (fanCount var) ⊕ ((P⊕F) ⊕ F))
def nodeArity : Node ar var → Fin 4
  | .inl g => ar g
  | .inr (.inl _) => 3
  | .inr (.inr _) => 1

def nodeIndex : (j : Node ar var) → Fin (nodeArity ar var j).val → Wire (fanCount var)
  | .inl g, i => leaf (fanCount var) (slotEquiv var (.inl ⟨g,i⟩))
  | .inr (.inl s), i => copyIndex (fanCount var) s i
  | .inr (.inr (.inl v)), _ => last (fanCount var) v
  | .inr (.inr (.inr f)), _ => freeRoot (fanCount var) f

def tagIndex (c : C) (b : B) : Wire (fanCount var) :=
  leaf (fanCount var) (slotEquiv var (.inr (c,b)))

variable (orig : (g : G) → (Fin (ar g).val → Bool) → Int)
def nodeTable : (j : Node ar var) → (Fin (nodeArity ar var j).val → Bool) → Int
  | .inl g, a => orig g a
  | .inr (.inl s), a => copyTable a
  | .inr (.inr _), a => terminalTable a

theorem nodeTable_values (h : ∀ j a, orig j a=0 ∨ orig j a=1 ∨ orig j a= -1) :
    ∀ j a, nodeTable ar var orig j a=0 ∨ nodeTable ar var orig j a=1 ∨ nodeTable ar var orig j a= -1 := by
  intro j a
  rcases j with g|(s|(v|f))
  · exact h g a
  · simp only [nodeTable,copyTable]; split <;> simp
  · simp [nodeTable,terminalTable]
  · simp [nodeTable,terminalTable]

variable (tagOK : C → (B → Bool) → Prop)
def origVerified (a : P⊕F → Bool) : Prop :=
  (∀ g, orig g (fun i => a (var (.inl ⟨g,i⟩))) ≠ 0) ∧
    ∀ c, tagOK c (fun b => a (var (.inr (c,b))))
def verified (w : Wire (fanCount var) → Bool) : Prop :=
  (∀ j, nodeTable ar var orig j (fun i => w (nodeIndex ar var j i)) ≠ 0) ∧
    ∀ c, tagOK c (fun b => w (tagIndex ar var c b))

theorem extend_verified (a : P⊕F → Bool) :
    verified ar var orig tagOK (extend (fanCount var) a) ↔ origVerified ar var orig tagOK a := by
  constructor
  · intro h
    constructor
    · intro g
      exact h.1 (.inl g)
    · exact h.2
  · intro h
    constructor
    · intro j
      rcases j with g|(s|(v|f))
      · exact h.1 g
      · exact extend_correct (fanCount var) a s
      · simp [nodeTable,terminalTable]
      · simp [nodeTable,terminalTable]
    · exact h.2

theorem verified_correct (w : Wire (fanCount var) → Bool) (h : verified ar var orig tagOK w) :
    correct (fanCount var) w := fun s=>h.1 (.inr (.inl s))

theorem verified_equiv (w : Wire (fanCount var) → Bool) :
    verified ar var orig tagOK w ↔ correct (fanCount var) w ∧
      origVerified ar var orig tagOK (fun v=>w (root (fanCount var) v)) := by
  constructor
  · intro h
    have hc := verified_correct ar var orig tagOK w h
    exact ⟨hc,(extend_verified ar var orig tagOK _).mp ((extend_unique _ w hc) ▸ h)⟩
  · intro h
    rw [extend_unique _ w h.1]
    exact (extend_verified ar var orig tagOK _).mpr h.2

theorem actual_weight (a : P⊕F → Bool) :
    (∏ j : Node ar var, nodeTable ar var orig j (fun i => extend (fanCount var) a (nodeIndex ar var j i))) =
      ∏ g : G, orig g (fun i => a (var (.inl ⟨g,i⟩))) := by
  classical
  simp only [Fintype.prod_sum_type]
  have hcopy (s : Slot (fanCount var)) :
      nodeTable ar var orig (.inr (.inl s)) (fun i => extend (fanCount var) a (nodeIndex ar var (.inr (.inl s)) i))=1 := by
    change copyTable (fun i=>extend (fanCount var) a (copyIndex (fanCount var) s i))=1
    simp [copyTable,copyIndex,extend,before,after,leaf]
  rw [Finset.prod_congr rfl (fun s hs => hcopy s)]
  have hterm (v : P⊕F) :
      nodeTable ar var orig (.inr (.inr (.inl v))) (fun i => extend (fanCount var) a (nodeIndex ar var (.inr (.inr (.inl v))) i))=1 := rfl
  have hfree (f : F) :
      nodeTable ar var orig (.inr (.inr (.inr f))) (fun i => extend (fanCount var) a (nodeIndex ar var (.inr (.inr (.inr f))) i))=1 := rfl
  have htermP (p : P) := hterm (.inl p)
  have htermF (f : F) := hterm (.inr f)
  simp only [htermP,htermF,hfree,Finset.prod_const_one,one_mul,mul_one]
  apply Finset.prod_congr rfl
  intro g hg
  rfl

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B) ar → P⊕F)
def tensorPortCount (w : Wire (fanCount var)) : Nat :=
  ∑ j : Node ar var, ∑ i : Fin (nodeArity ar var j).val, @ite Nat (nodeIndex ar var j i=w) (Classical.propDecidable _) 1 0

def tagPortCount (w : Wire (fanCount var)) : Nat :=
  ∑ c : C, ∑ b : B, @ite Nat (tagIndex ar var c b=w) (Classical.propDecidable _) 1 0

theorem allPortCount_eq (w : Wire (fanCount var)) :
    tensorPortCount ar var w + tagPortCount ar var w = totalCount (fanCount var) w := by
  classical
  let val : Wire (fanCount var) → Nat := fun z => @ite Nat (z=w) (Classical.propDecidable _) 1 0
  have h : (∑ g : G, ∑ i : Fin (ar g).val, val (leaf (fanCount var) (slotEquiv var (.inl ⟨g,i⟩)))) +
      (∑ c : C, ∑ b : B, val (leaf (fanCount var) (slotEquiv var (.inr (c,b))))) =
      ∑ s : Slot (fanCount var),val (leaf (fanCount var) s) := by
    have hh := (slotEquiv var).sum_comp (fun s => val (leaf (fanCount var) s))
    rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type] at hh
    exact hh
  unfold tensorPortCount tagPortCount totalCount occCount
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ g : G, ∑ i : Fin (ar g).val,val (leaf (fanCount var) (slotEquiv var (.inl ⟨g,i⟩)))) +
    ((∑ s : Slot (fanCount var), ∑ i : Fin 3,val (copyIndex (fanCount var) s i)) +
     ((∑ v : P⊕F, ∑ i : Fin 1,val (last (fanCount var) v))+
     (∑ f : F, ∑ i : Fin 1,val (freeRoot (fanCount var) f)))) +
     (∑ c : C, ∑ b : B,val (leaf (fanCount var) (slotEquiv var (.inr (c,b))))) =
    (∑ s : Slot (fanCount var),val (before (fanCount var) s))+
    (∑ s : Slot (fanCount var),val (after (fanCount var) s))+
    2*(∑ s : Slot (fanCount var),val (leaf (fanCount var) s))+
    (∑ v : P⊕F,val (last (fanCount var) v))+
    (∑ f : F,val (freeRoot (fanCount var) f))
  have hh (s : Slot (fanCount var)) :
      (∑ i : Fin 3,val (copyIndex (fanCount var) s i)) =
        val (before (fanCount var) s)+val (after (fanCount var) s)+val (leaf (fanCount var) s) := by
    rw [Fin.sum_univ_three]
    rfl
  simp only [hh,Fin.sum_univ_one,Finset.sum_add_distrib]
  omega

theorem actual_port_count (w : Wire (fanCount var)) :
    tensorPortCount ar var w + tagPortCount ar var w =
      if w∈Set.range (pinRoot (fanCount var)) then 1 else 2 := by
  rw [allPortCount_eq,totalCount_exact]

def tables := Fintype.card (Node ar var)
def tablePorts : Nat := ∑ j : Node ar var,(nodeArity ar var j).val

theorem tables_count :
    tables ar var = Fintype.card G + Fintype.card (Occ (C:=C) (B:=B) ar) + Fintype.card P+2*Fintype.card F := by
  unfold tables
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,count_slots]
  omega

theorem tablePorts_count :
    tablePorts ar var = (∑ g : G,(ar g).val) + 3*Fintype.card (Occ (C:=C) (B:=B) ar) +
      Fintype.card P + 2*Fintype.card F := by
  unfold tablePorts
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ g : G,(ar g).val) + ((∑ _ : Slot (fanCount var),3)+(((∑ _ : P,1)+(∑ _ : F,1))+(∑ _ : F,1))) = _
  have hs : (∑ _ : Slot (fanCount var), (3:Nat)) = 3*Fintype.card (Occ (C:=C) (B:=B) ar) := by
    rw [Finset.sum_const,Finset.card_univ,count_slots]
    simp [nsmul_eq_mul,Nat.mul_comm]
  have hp : (∑ _ : P,(1:Nat))=Fintype.card P := by simp
  have hf : (∑ _ : F,(1:Nat))=Fintype.card F := by simp
  rw [hs,hp,hf]
  omega

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B) ar → P⊕F)
variable (orig : (g : G) → (Fin (ar g).val → Bool) → Int)
variable (tagOK : C → (B → Bool) → Prop)
def tableEquiv : Fin (tables ar var) ≃ Node ar var := (Fintype.equivFin _).symm
def finArity (j : Fin (tables ar var)) : Fin 4 := nodeArity ar var (tableEquiv ar var j)
def finTable (j : Fin (tables ar var)) : (Fin (finArity ar var j).val → Bool) → Int :=
  nodeTable ar var orig (tableEquiv ar var j)
def finIndex (j : Fin (tables ar var)) :
    Fin (finArity ar var j).val → Fin (Fintype.card P+intCount (fanCount var)) :=
  fun i => codeEquiv (fanCount var) (nodeIndex ar var (tableEquiv ar var j) i)
def finTagIndex (c : Fin (Fintype.card C)) (b : B) : Fin (Fintype.card P+intCount (fanCount var)) :=
  codeEquiv (fanCount var) (tagIndex ar var ((Fintype.equivFin C).symm c) b)

def coded (w : Wire (fanCount var) → Bool) : Fin (Fintype.card P+intCount (fanCount var)) → Bool :=
  w ∘ (codeEquiv (fanCount var)).symm

theorem finTable_values (h : ∀ j a, orig j a=0 ∨ orig j a=1 ∨ orig j a= -1) :
    ∀ j a, finTable ar var orig j a=0 ∨ finTable ar var orig j a=1 ∨ finTable ar var orig j a= -1 :=
  fun j a => nodeTable_values ar var orig h (tableEquiv ar var j) a

theorem coded_index (w : Wire (fanCount var) → Bool) (j : Fin (tables ar var)) (i : Fin (finArity ar var j).val) :
    coded ar var w (finIndex ar var j i)=w (nodeIndex ar var (tableEquiv ar var j) i) := by
  simp [coded,finIndex,Function.comp_def]
theorem coded_tag (w : Wire (fanCount var) → Bool) (c : Fin (Fintype.card C)) (b : B) :
    coded ar var w (finTagIndex ar var c b)=w (tagIndex ar var ((Fintype.equivFin C).symm c) b) := by
  simp [coded,finTagIndex,Function.comp_def]

theorem coded_verified (w : Wire (fanCount var) → Bool) :
    ((∀ j, finTable ar var orig j (fun i=>coded ar var w (finIndex ar var j i))≠0) ∧
      ∀ c : Fin (Fintype.card C), tagOK ((Fintype.equivFin C).symm c) (fun b=>coded ar var w (finTagIndex ar var c b))) ↔
      verified ar var orig tagOK w := by
  simp only [finTable,coded_index,coded_tag]
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨i,rfl⟩ := (tableEquiv ar var).surjective j
      exact h.1 i
    · intro c
      obtain ⟨i,rfl⟩ := (Fintype.equivFin C).symm.surjective c
      exact h.2 i
  · intro h
    exact ⟨fun j=>h.1 _,fun c=>h.2 _⟩

theorem coded_weight (a : P⊕F → Bool) :
    (∏ j, finTable ar var orig j (fun i=>coded ar var (extend (fanCount var) a) (finIndex ar var j i))) =
      ∏ g : G, orig g (fun i => a (var (.inl ⟨g,i⟩))) := by
  simp only [finTable,coded_index]
  calc
    _ = ∏ j : Node ar var, nodeTable ar var orig j (fun i => extend (fanCount var) a (nodeIndex ar var j i)) :=
      (tableEquiv ar var).prod_comp _
    _ = _ := actual_weight ar var orig a

end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B) ar → P⊕F)

theorem network_budget :
    tables ar var + Fintype.card C + tablePorts ar var + Fintype.card C*Fintype.card B + Fintype.card P ≤
      5*(Fintype.card G + Fintype.card C + Fintype.card (Occ (C:=C) (B:=B) ar) + Fintype.card P + Fintype.card F) := by
  rw [tables_count,tablePorts_count]
  have he : Fintype.card (Occ (C:=C) (B:=B) ar) =
      (∑ g : G,(ar g).val)+Fintype.card C*Fintype.card B := by simp [Occ]
  omega
end
end TaggedTensor
namespace TaggedTensor
open scoped BigOperators
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B) ar → P⊕F)
def tensorList : List (Fin (Fintype.card P+intCount (fanCount var))) :=
  (List.ofFn (fun j : Fin (tables ar var)=>j)).flatMap (fun j=>List.ofFn (finIndex ar var j))

def tagList : List (Fin (Fintype.card P+intCount (fanCount var))) :=
  (List.ofFn (fun c : Fin (Fintype.card C)=>c)).flatMap
    (fun c=>List.ofFn (fun b : Fin (Fintype.card B)=>finTagIndex ar var c ((Fintype.equivFin B).symm b)))

theorem ofFn_count_sum {W : Type} [DecidableEq W] {m : Nat} (f : Fin m → W) (w : W) :
    (List.ofFn f).count w = ∑ i : Fin m, if f i=w then (1:Nat) else 0 := by
  rw [List.count_ofFn,Finset.sum_boole]
  norm_cast

theorem tensorList_count (w : Wire (fanCount var)) :
    (tensorList ar var).count (codeEquiv (fanCount var) w) = tensorPortCount ar var w := by
  classical
  unfold tensorList tensorPortCount
  rw [List.count_flatMap,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,ofFn_count_sum,finIndex]
  rw [← (tableEquiv ar var).sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : nodeIndex ar var (tableEquiv ar var j) i=w
  · simp [he]
  · have hn : codeEquiv (fanCount var) (nodeIndex ar var (tableEquiv ar var j) i) ≠ codeEquiv (fanCount var) w :=
      fun h => he ((codeEquiv (fanCount var)).injective h)
    simp [hn,he]

theorem tagList_count (w : Wire (fanCount var)) :
    (tagList ar var).count (codeEquiv (fanCount var) w) = tagPortCount ar var w := by
  classical
  unfold tagList tagPortCount
  rw [List.count_flatMap,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,ofFn_count_sum,finTagIndex]
  rw [← (Fintype.equivFin C).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← (Fintype.equivFin B).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases he : tagIndex ar var ((Fintype.equivFin C).symm c) ((Fintype.equivFin B).symm b)=w
  · simp [he]
  · have hn : codeEquiv (fanCount var) (tagIndex ar var ((Fintype.equivFin C).symm c) ((Fintype.equivFin B).symm b))≠codeEquiv (fanCount var) w :=
      fun h => he ((codeEquiv (fanCount var)).injective h)
    simp [hn,he]

theorem coded_pin_iff (w : Wire (fanCount var)) :
    (codeEquiv (fanCount var) w).val<Fintype.card P ↔ w∈Set.range (pinRoot (fanCount var)) := by
  constructor
  · intro h
    let p := (Fintype.equivFin P).symm ⟨_,h⟩
    refine ⟨p,(codeEquiv (fanCount var)).injective (Fin.ext ?_)⟩
    rw [code_pin]
    simp [p]
  · rintro ⟨p,rfl⟩
    rw [code_pin]
    exact (Fintype.equivFin P p).isLt

theorem actual_list_count (j : Fin (Fintype.card P+intCount (fanCount var))) :
    (tensorList ar var ++ tagList ar var).count j =
      if j.val<Fintype.card P then 1 else 2 := by
  obtain ⟨w,rfl⟩ := (codeEquiv (fanCount var)).surjective j
  rw [List.count_append,tensorList_count,tagList_count,actual_port_count]
  by_cases h : w∈Set.range (pinRoot (fanCount var))
  · simp [h,(coded_pin_iff ar var w).2 h]
  · simp [h,show ¬(codeEquiv (fanCount var) w).val<Fintype.card P from fun hh=>h ((coded_pin_iff ar var w).1 hh)]

end
end TaggedTensor
namespace TaggedTensor
noncomputable section
variable {P F G C B : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C] [Fintype B]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B) ar → P⊕F)
variable (orig : (g : G) → (Fin (ar g).val → Bool) → Int)
variable (tagOK : C → (B → Bool) → Prop)
def wireOf (p : P→Bool) (s : Internal (fanCount var) → Bool) : Wire (fanCount var) → Bool :=
  Sum.elim p s ∘ (pinWireEquiv (fanCount var)).symm

def assignmentOf (p : P→Bool) (b : F→Bool) : Internal (fanCount var)→Bool :=
  fun w => extend (fanCount var) (Sum.elim p b) w.val

theorem wireOf_pin (p : P→Bool) (s : Internal (fanCount var)→Bool) (i : P) :
    wireOf ar var p s (pinRoot (fanCount var) i) = p i := by
  change Sum.elim p s ((pinWireEquiv (fanCount var)).symm (pinRoot (fanCount var) i))=_
  rw [← pinWireEquiv_pin (fanCount var) i,(pinWireEquiv (fanCount var)).symm_apply_apply]
  rfl
theorem wireOf_internal (p : P→Bool) (s : Internal (fanCount var)→Bool) (w : Internal (fanCount var)) :
    wireOf ar var p s w.val=s w := by
  change Sum.elim p s ((pinWireEquiv (fanCount var)).symm w.val)=_
  rw [← pinWireEquiv_internal (fanCount var) w,(pinWireEquiv (fanCount var)).symm_apply_apply]
  rfl

theorem wireOf_assignment (p : P→Bool) (b : F→Bool) :
    wireOf ar var p (assignmentOf ar var p b)=extend (fanCount var) (Sum.elim p b) := by
  funext w
  obtain ⟨i,rfl⟩ := (pinWireEquiv (fanCount var)).surjective w
  cases i with
  | inl q => exact wireOf_pin ar var p _ q
  | inr u => exact wireOf_internal ar var p _ u

theorem assignment_recover (p : P→Bool) (s : Internal (fanCount var)→Bool)
    (h : verified ar var orig tagOK (wireOf ar var p s)) :
    s=assignmentOf ar var p (fun f=>s (internalRoot (fanCount var) f)) := by
  have hw := extend_unique _ _ (verified_correct ar var orig tagOK _ h)
  have he : (fun v : P⊕F=>wireOf ar var p s (root (fanCount var) v)) =
      Sum.elim p (fun f=>s (internalRoot (fanCount var) f)) := by
    funext v
    cases v with
    | inl q => exact wireOf_pin ar var p s q
    | inr f => exact wireOf_internal ar var p s (internalRoot (fanCount var) f)
  rw [he] at hw
  funext w
  have hh := congrFun hw w.val
  rw [wireOf_internal] at hh
  exact hh

theorem assignment_verified (p : P→Bool) (b : F→Bool) :
    verified ar var orig tagOK (wireOf ar var p (assignmentOf ar var p b)) ↔
      origVerified ar var orig tagOK (Sum.elim p b) := by
  rw [wireOf_assignment,extend_verified]

theorem preserve_unique (p : P→Bool) (R : (F→Bool)→Prop)
    (h : ∃! b : F→Bool, origVerified ar var orig tagOK (Sum.elim p b) ∧ R b) :
    ∃! s : Internal (fanCount var)→Bool, verified ar var orig tagOK (wireOf ar var p s) ∧
      R (fun f=>s (internalRoot (fanCount var) f)) := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨assignmentOf ar var p b,⟨(assignment_verified ar var orig tagOK p b).mpr hb.1,hb.2⟩,?_⟩
  intro s hs
  have he := assignment_recover ar var orig tagOK p s hs.1
  rw [he]
  congr 1
  apply hu
  refine ⟨?_,hs.2⟩
  apply (assignment_verified ar var orig tagOK p _).mp
  rw [← he]
  exact hs.1
end
end TaggedTensor
namespace TaggedTensor
noncomputable section
variable {P F : Type} [Fintype P] [Fintype F] {p : Nat}
variable (n : P⊕F → Nat) (e : P ≃ Fin p)
def orderedCode : Wire n ≃ Fin (p+intCount n) :=
  (pinWireEquiv n).symm.trans ((Equiv.sumCongr e (Fintype.equivFin (Internal n))).trans finSumFinEquiv)
theorem orderedCode_pin (i : P) : (orderedCode n e (pinRoot n i)).val=(e i).val := by
  unfold orderedCode
  have he : (pinWireEquiv n).symm (pinRoot n i)=.inl i := (pinWireEquiv n).symm_apply_eq.mpr rfl
  rw [Equiv.trans_apply,he]
  rfl
theorem orderedCode_internal (w : Internal n) :
    (orderedCode n e w.val).val=p+(Fintype.equivFin (Internal n) w).val := by
  unfold orderedCode
  have he : (pinWireEquiv n).symm w.val=.inr w := (pinWireEquiv n).symm_apply_eq.mpr rfl
  rw [Equiv.trans_apply,he]
  rfl
theorem orderedCode_pin_iff (w : Wire n) :
    (orderedCode n e w).val<p ↔ w∈Set.range (pinRoot n) := by
  constructor
  · intro h
    let q := e.symm ⟨_,h⟩
    refine ⟨q,(orderedCode n e).injective (Fin.ext ?_)⟩
    rw [orderedCode_pin]
    simp [q]
  · rintro ⟨q,rfl⟩
    rw [orderedCode_pin]
    exact (e q).isLt
theorem orderedCode_trace {T : Type} (t : T ↪ F) (i : T) :
    (orderedCode n e (freeRoot n (t i))).val=p+(traceIndex n t i).val :=
  orderedCode_internal n e (internalRoot n (t i))
end
end TaggedTensor

namespace TaggedTensor
theorem widths (h L slots initCount cap w wc regs inputWords : Nat)
    (hh : 0<h) (hs : 0<slots) (hL : L≤(2^h)^3) (hc : initCount+cap≤L)
    (hw : w≤wc*h) (hi : inputWords≤L) :
    let timeWidth := 1+Nat.clog 2 (initCount+cap*slots)
    let accessWidth := 2+3*w+timeWidth
    let rowWidth := 4+w+2*((regs+1)*w)+slots*accessWidth
    let a := 6+3*wc+slots
    let b := 4+wc+2*(regs+1)*wc+slots*a
    timeWidth≤(4+slots)*h ∧ accessWidth≤a*h ∧ rowWidth≤b*h ∧
      inputWords*w≤wc*(L*h) ∧ initCount*accessWidth+cap*rowWidth≤(a+b)*(L*h) := by
  dsimp
  have hslots : slots ≤ 2^slots := (Nat.lt_pow_self (by decide : 1<2)).le
  have hI : initCount+cap*slots ≤ 2^(slots+3*h) := by
    calc
      _ ≤ slots*(initCount+cap) := by nlinarith
      _ ≤ slots*L := Nat.mul_le_mul_left _ hc
      _ ≤ 2^slots*(2^h)^3 := Nat.mul_le_mul hslots hL
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  have ht : 1+Nat.clog 2 (initCount+cap*slots)≤(4+slots)*h := by
    have hcl := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 hI
    nlinarith
  have ha : 2+3*w+(1+Nat.clog 2 (initCount+cap*slots)) ≤ (6+3*wc+slots)*h := by nlinarith
  have hB : 4+w+2*((regs+1)*w)+slots*(2+3*w+(1+Nat.clog 2 (initCount+cap*slots))) ≤
      (4+wc+2*(regs+1)*wc+slots*(6+3*wc+slots))*h := by
    have h1 := Nat.mul_le_mul_left (2*(regs+1)) hw
    have h2 := Nat.mul_le_mul_left slots ha
    nlinarith
  refine ⟨ht,ha,hB,?_,?_⟩
  · calc
      _ ≤ L*(wc*h) := Nat.mul_le_mul hi hw
      _ = _ := by ring
  · calc
      _ ≤ initCount*((6+3*wc+slots)*h)+cap*((4+wc+2*(regs+1)*wc+slots*(6+3*wc+slots))*h) := Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hB)
      _ ≤ L*((6+3*wc+slots)*h)+L*((4+wc+2*(regs+1)*wc+slots*(6+3*wc+slots))*h) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
end TaggedTensor

namespace TaggedSort
open SignedTraceCircuit

/-- Checked ordinary comparison on statically selected packed key lanes.
    The caller fixes the order of key fields on the pin rows. -/
theorem realizes_adjacent_packed {n k : Nat} (a b : Fin k → Fin n) :
    realizes (fun x (_ : Fin 1) => decide ((pack (fun j => x (a j))).toNat ≤ (pack (fun j => x (b j))).toNat))
      (6*k+2) := by
  have hh := realizes_not (TraceGlobal.word_ult (TraceGlobal.word_pins b) (TraceGlobal.word_pins a))
  have he : (fun x : Fin n → Bool => fun _ : Fin 1 =>
      !((pack (fun j => x (b j))).ult (pack (fun j => x (a j))))) =
      (fun x : Fin n → Bool => fun _ : Fin 1 =>
        decide ((pack (fun j => x (a j))).toNat ≤ (pack (fun j => x (b j))).toNat)) := by
    funext x _
    by_cases h : (pack (fun j => x (a j))).toNat ≤ (pack (fun j => x (b j))).toNat
    · simp [BitVec.ult_eq_decide,h,not_lt_of_ge h]
    · simp [BitVec.ult_eq_decide,h,lt_of_not_ge h]
  simpa only [he,Nat.zero_add,Nat.add_assoc] using hh
end TaggedSort

namespace TaggedRaw
open TaggedChrono
noncomputable section
def decodeEvent {w tw : Nat} (a : BitVec (2+3*w+tw)) : Option (Event w) :=
  if a.getLsbD 0 then some
    (a.extractLsb' 2 w, a.extractLsb' (2+w+tw) w,
      if a.getLsbD 1 then some (a.extractLsb' (2+2*w+tw) w) else none)
  else none

def rawRecordOK {w tw : Nat} (serial : Nat) (a : BitVec (2+3*w+tw)) : Prop :=
  if a.getLsbD 0 then
    (a.extractLsb' (2+w) tw).toNat=serial ∧
    (a.getLsbD 1=false → a.extractLsb' (2+2*w+tw) w = a.extractLsb' (2+w+tw) w)
  else a=0

def eventMatches {w tw : Nat} (serial : Nat) (a : BitVec (2+3*w+tw)) (e : Event w) : Prop :=
  a.getLsbD 0=true ∧ a.getLsbD 1=e.2.2.isSome ∧ a.extractLsb' 2 w=e.1 ∧
  (a.extractLsb' (2+w) tw).toNat=serial ∧ a.extractLsb' (2+w+tw) w=e.2.1 ∧
  a.extractLsb' (2+2*w+tw) w=e.2.2.getD e.2.1

theorem eventMatches_decode {w tw : Nat} (serial : Nat) (a : BitVec (2+3*w+tw)) (e : Event w)
    (h : eventMatches serial a e) : decodeEvent a = some e ∧ rawRecordOK serial a := by
  rcases e with ⟨addr,old,wr⟩
  rcases h with ⟨h0,h1,h2,h3,h4,h5⟩
  cases wr <;> simp_all [decodeEvent,rawRecordOK]

theorem rawRecordOK_decode {w tw : Nat} (serial : Nat) (a : BitVec (2+3*w+tw))
    (h : rawRecordOK serial a) :
    match decodeEvent a with
    | none => a=0
    | some e => eventMatches serial a e := by
  cases h0 : a.getLsbD 0 <;> cases h1 : a.getLsbD 1 <;>
    simp_all [rawRecordOK,decodeEvent,eventMatches]

def optionPrefix {α : Type*} : List (Option α) → Prop
  | [] => True
  | [_] => True
  | a::b::l => (a.isSome=false → b.isSome=false) ∧ optionPrefix (b::l)

theorem optionPrefix_tail {α : Type*} {a : Option α} {l : List (Option α)}
    (h : optionPrefix (a::l)) : optionPrefix l := by
  cases l <;> simp_all [optionPrefix]

theorem optionPrefix_none_filter {α : Type*} (l : List (Option α)) (h : optionPrefix (none::l)) :
    (none::l).filterMap id = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh := h.1
    have hn : a = none := by cases a <;> simp_all
    subst a
    have H := ih h.2
    simpa using H

theorem prefix_alignment {α : Type*} (l : List (Option α)) (h : optionPrefix l) :
    ∀ i : Fin l.length, l[i.val] = (l.filterMap id)[i.val]? := by
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a l ih =>
    intro i
    cases a with
    | none =>
      rw [optionPrefix_none_filter l h]
      have hall : ∀ j : Fin (none::l).length, (none::l)[j.val] = none := by
        intro j
        by_contra hh
        cases he : (none::l)[j.val] with
        | none => exact hh he
        | some x =>
          have hx : x ∈ (none::l).filterMap id := List.mem_filterMap.mpr ⟨some x,he ▸ List.getElem_mem _,rfl⟩
          rw [optionPrefix_none_filter l h] at hx
          exact List.not_mem_nil hx
      simpa using hall i
    | some x =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.val_succ,List.getElem_cons_succ,List.filterMap_cons,id_eq,List.getElem?_cons_succ]
        exact ih (optionPrefix_tail h) j

end
end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable {w : Nat}
def eventCommand (e : Event w) : Word w × Option (Word w) := (e.1,e.2.2)

theorem consistent_determined (m : Word w → Word w) (l r : List (Event w))
    (hl : memoryConsistent m l) (hr : memoryConsistent m r)
    (he : l.map eventCommand = r.map eventCommand) : l=r := by
  induction l generalizing r m with
  | nil => simpa using he
  | cons e es ih =>
    cases r with
    | nil => simp at he
    | cons e' es' =>
      simp only [List.map_cons,List.cons.injEq] at he
      rcases e with ⟨a,o,v⟩
      rcases e' with ⟨a',o',v'⟩
      have hh := he.1
      change (a,v)=(a',v') at hh
      cases hh
      have ho : o=o' := hl.1.trans hr.1.symm
      subst o'
      exact congrArg (List.cons (a,o,v)) (ih _ _ hl.2 hr.2 he.2)

def loadStep (p : (Word w → Word w) × List (Event w)) (a : Word w × Word w) :
    (Word w → Word w) × List (Event w) :=
  let e : Event w := (a.1,p.1 a.1,some a.2)
  (writeEvent w p.1 e,p.2++[e])

theorem loadStep_commands (p : (Word w → Word w) × List (Event w)) (writes : List (Word w × Word w)) :
    (writes.foldl loadStep p).2.map eventCommand =
      p.2.map eventCommand ++ writes.map (fun a => (a.1,some a.2)) := by
  induction writes generalizing p with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    simp [loadStep,eventCommand,List.map_append,List.append_assoc]

theorem loaded_events_eq (m : Word w → Word w) (writes : List (Word w × Word w)) (events : List (Event w))
    (hmem : memoryConsistent m events)
    (hw : events.map eventCommand = writes.map (fun a => (a.1,some a.2))) :
    events = (writes.foldl loadStep (m,[])).2 := by
  have hi := init_fold_consistent writes m
  apply consistent_determined m _ _ hmem hi.1
  change events.map eventCommand = (writes.foldl loadStep (m,[])).2.map eventCommand
  rw [hw,loadStep_commands]
  simp

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
theorem prefix_of_getElem {α : Type*} (l : List (Option α)) (events : List α)
    (h : ∀ i : Fin l.length, l[i.val] = events[i.val]?) : optionPrefix l := by
  induction l generalizing events with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      have h0 := h ⟨0,by simp⟩
      have h1 := h ⟨1,by simp⟩
      refine ⟨?_,?_⟩
      · intro ha
        cases events with
        | nil => simpa using h1
        | cons e es => simp_all
      · apply ih (events.drop 1)
        intro j
        have H := h j.succ
        simpa [List.getElem?_drop, Nat.add_comm] using H

variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w)) (cap : Nat)
abbrev slotAt (r : Row registers extraAccesses w program advice inputWords inputAddress cap)
    (j : Fin (slots extraAccesses)) : Access extraAccesses w program advice inputWords inputAddress cap :=
  r.extractLsb' (4+w+2*stateWidth registers w+j.val*accessWidth extraAccesses w program advice inputWords inputAddress cap)
    (accessWidth extraAccesses w program advice inputWords inputAddress cap)

def decodeSlots (r : Row registers extraAccesses w program advice inputWords inputAddress cap) : List (Option (Event w)) :=
  List.ofFn fun j => decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)
    (slotAt registers extraAccesses w program advice inputWords inputAddress cap r j)

def decodeRow (r : Row registers extraAccesses w program advice inputWords inputAddress cap) : Option (Step registers w) :=
  if r.getLsbD 0 then some
    ((r.extractLsb' (4+w) (stateWidth registers w),r.getLsbD (2+w)),
     (if r.getLsbD 1 then some (r.extractLsb' 2 w) else none),
     (r.extractLsb' (4+w+stateWidth registers w) (stateWidth registers w),r.getLsbD (3+w)),
      (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r).filterMap id)
  else none

def rawRowOK (i : Fin cap) (r : Row registers extraAccesses w program advice inputWords inputAddress cap) : Prop :=
  if r.getLsbD 0 then
    (r.getLsbD 1=false → r.extractLsb' 2 w=0) ∧
    optionPrefix (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r) ∧
    ∀ j : Fin (slots extraAccesses), rawRecordOK
       (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)
       (initCount w program advice inputWords inputAddress+i.val*slots extraAccesses+j.val)
       (slotAt registers extraAccesses w program advice inputWords inputAddress cap r j)
  else r=0

def rowMatches (i : Fin cap) (r : Row registers extraAccesses w program advice inputWords inputAddress cap)
    (s : Step registers w) : Prop :=
  r.getLsbD 0=true ∧ r.getLsbD 1=s.2.1.isSome ∧ r.extractLsb' 2 w=s.2.1.getD 0 ∧
  r.getLsbD (2+w)=s.1.2 ∧ r.getLsbD (3+w)=s.2.2.1.2 ∧
  r.extractLsb' (4+w) (stateWidth registers w)=s.1.1 ∧
  r.extractLsb' (4+w+stateWidth registers w) (stateWidth registers w)=s.2.2.1.1 ∧
  ∀ j : Fin (slots extraAccesses),
    let a := slotAt registers extraAccesses w program advice inputWords inputAddress cap r j
    match s.2.2.2[j.val]? with
    | none => a=0
    | some e => recordMatches extraAccesses w program advice inputWords inputAddress cap a
        (initCount w program advice inputWords inputAddress+i.val*slots extraAccesses+j.val) e

theorem rawRowOK_decode (i : Fin cap) (r : Row registers extraAccesses w program advice inputWords inputAddress cap)
    (h : rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i r) :
    match decodeRow registers extraAccesses w program advice inputWords inputAddress cap r with
    | none => r=0
    | some s => rowMatches registers extraAccesses w program advice inputWords inputAddress cap i r s := by
  classical
  cases ha : r.getLsbD 0
  · simp only [rawRowOK,decodeRow,ha,Bool.false_eq_true,if_false] at h ⊢
    exact h
  · simp only [rawRowOK,ha,if_true] at h
    rcases h with ⟨hchoice,hprefix,hslots⟩
    simp only [decodeRow,ha,if_true]
    refine ⟨ha,?_,?_,rfl,rfl,rfl,rfl,?_⟩
    · cases hc : r.getLsbD 1 <;> simp [hc]
    · cases hc : r.getLsbD 1 <;> simp_all
    · intro j
      have H := prefix_alignment (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r) hprefix
        ⟨j.val,by simpa [decodeSlots] using j.isLt⟩
      have H' : decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)
          (slotAt registers extraAccesses w program advice inputWords inputAddress cap r j) =
          ((decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r).filterMap id)[j.val]? := by
        calc _ = (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r)[j.val]'(by simpa [decodeSlots] using j.isLt) := by simp only [decodeSlots,List.getElem_ofFn]
             _ = _ := H
      rw [← H']
      exact rawRecordOK_decode _ _ (hslots j)

theorem rowMatches_decode (i : Fin cap) (r : Row registers extraAccesses w program advice inputWords inputAddress cap)
    (s : Step registers w) (hlen : s.2.2.2.length ≤ slots extraAccesses)
    (h : rowMatches registers extraAccesses w program advice inputWords inputAddress cap i r s) :
    decodeRow registers extraAccesses w program advice inputWords inputAddress cap r=some s ∧
      rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i r := by
  rcases s with ⟨entry,choice,exit,events⟩
  rcases entry with ⟨es,eb⟩
  rcases exit with ⟨xs,xb⟩
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  have hslots : ∀ j : Fin (slots extraAccesses),
      decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)
        (slotAt registers extraAccesses w program advice inputWords inputAddress cap r j) = events[j.val]? ∧
      rawRecordOK (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)
        (initCount w program advice inputWords inputAddress+i.val*slots extraAccesses+j.val)
        (slotAt registers extraAccesses w program advice inputWords inputAddress cap r j) := by
    intro j
    have H := h7 j
    cases he : events[j.val]? with
    | none =>
      simp only [he] at H
      simp [H,decodeEvent,rawRecordOK]
    | some e =>
      simp only [he] at H
      exact eventMatches_decode _ _ _ H
  have hdecode : (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r).filterMap id = events := by
    unfold decodeSlots
    exact filterMap_ofFn_getElem _ _ _ _ hlen (fun j => (hslots j).1)
  have hp : optionPrefix (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r) := by
    apply prefix_of_getElem _ events
    intro j
    simp only [decodeSlots,List.getElem_ofFn]
    exact (hslots ⟨j.val,by simpa [decodeSlots] using j.isLt⟩).1
  constructor
  · cases choice <;> simp_all [decodeRow]
  · simp only [rawRowOK,h0,if_true]
    refine ⟨?_,hp,fun j => (hslots j).2⟩
    cases choice <;> simp_all
end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)

def decodeInit (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    List (Event w) :=
  List.ofFn fun i => (decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) (t.1 i)).getD (0,0,none)

def rawInitOK (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) : Prop :=
  ∀ i : Fin (initCount w program advice inputWords inputAddress),
    rawRecordOK (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) i.val (t.1 i) ∧
      ∃ e, decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) (t.1 i)=some e ∧
      eventCommand e = ((initWrites w program advice inputWords inputAddress initOrder input).get
        ⟨i.val,by simpa [initWrites] using i.isLt⟩ |>.1,
        some ((initWrites w program advice inputWords inputAddress initOrder input).get
        ⟨i.val,by simpa [initWrites] using i.isLt⟩ |>.2))

def decodeRows (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    List (Option (Step registers w)) :=
  List.ofFn fun i => decodeRow registers extraAccesses w program advice inputWords inputAddress cap (t.2 i)

def decodeSteps (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    List (Step registers w) := (decodeRows registers extraAccesses w program advice inputWords inputAddress cap t).filterMap id

def flatAccess (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    Fin (initCount w program advice inputWords inputAddress + cap*slots extraAccesses) →
      Access extraAccesses w program advice inputWords inputAddress cap :=
  Fin.addCases t.1 (fun i => slotAt registers extraAccesses w program advice inputWords inputAddress cap
    (t.2 ⟨i.val/slots extraAccesses,(Nat.div_lt_iff_lt_mul (by simp [slots])).2 i.isLt⟩)
    ⟨i.val%slots extraAccesses,Nat.mod_lt _ (by simp [slots])⟩)

theorem rawInit_commands (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (h : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t) :
    (decodeInit registers extraAccesses w program advice inputWords inputAddress cap t).map eventCommand =
      (initWrites w program advice inputWords inputAddress initOrder input).map (fun a => (a.1,some a.2)) := by
  unfold decodeInit
  rw [List.map_ofFn]
  unfold initWrites
  rw [List.map_ofFn]
  congr 1
  funext i
  obtain ⟨_,e,he,hc⟩ := h i
  simpa [Function.comp_def, he, initWrites] using hc

theorem rawInit_replay (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (h : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t)
    (hm : memoryConsistent (fun _ : Word w => 0) (decodeInit registers extraAccesses w program advice inputWords inputAddress cap t)) :
    decodeInit registers extraAccesses w program advice inputWords inputAddress cap t =
      (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2 :=
  loaded_events_eq _ _ _ hm (rawInit_commands registers extraAccesses w program advice inputWords inputAddress initOrder cap input t h)

theorem decodeRows_alignment (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (h : optionPrefix (decodeRows registers extraAccesses w program advice inputWords inputAddress cap t)) (i : Fin cap) :
    decodeRow registers extraAccesses w program advice inputWords inputAddress cap (t.2 i) =
      (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t)[i.val]? := by
  have H := prefix_alignment _ h ⟨i.val,by simpa [decodeRows] using i.isLt⟩
  simpa [decodeRows,decodeSteps] using H

theorem decodeInit_length (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    (decodeInit registers extraAccesses w program advice inputWords inputAddress cap t).length =
      initCount w program advice inputWords inputAddress := by simp [decodeInit]

theorem decodeSteps_length_le (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t).length ≤ cap := by
  unfold decodeSteps
  exact (List.length_filterMap_le _ _).trans (by simp [decodeRows])

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)

abbrev rawStart (input : Input w inputWords) : Configuration registers w :=
  (initialState registers extraAccesses w resetExpr program advice inputWords resetSource input,false)

def finalConfig (start : Configuration registers w) (ss : List (Step registers w)) : Configuration registers w :=
  match ss.getLast? with
  | none => start
  | some s => s.2.2.1

theorem localChronology_final (clock : Nat) (start finish : Configuration registers w)
    (ss : List (Step registers w))
    (h : localChronology registers extraAccesses w processor haltExpr clock start finish ss) :
    finalConfig registers w start ss = finish := by
  induction ss generalizing clock start with
  | nil => exact h
  | cons s ss ih =>
    rcases h with ⟨_,_,hh⟩
    cases ss with
    | nil => exact hh
    | cons a l => exact ih _ _ hh

def rawLocal (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) : Prop :=
  rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t ∧
  (∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i)) ∧
  optionPrefix (decodeRows registers extraAccesses w program advice inputWords inputAddress cap t) ∧
  localChronology registers extraAccesses w processor haltExpr 0
    (rawStart registers extraAccesses w resetExpr program advice inputWords resetSource input)
    (finalConfig registers w (rawStart registers extraAccesses w resetExpr program advice inputWords resetSource input)
      (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t))
    (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t) ∧
  accepted registers extraAccesses w haltExpr acceptExpr
    (finalConfig registers w (rawStart registers extraAccesses w resetExpr program advice inputWords resetSource input)
      (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t)) = true

def rawEvents (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) : List (Event w) :=
  decodeInit registers extraAccesses w program advice inputWords inputAddress cap t ++
    allEvents registers w (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t)

def rawMemory (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) : Prop :=
  ∀ a, valueChain 0 (addressEvents a (rawEvents registers extraAccesses w program advice inputWords inputAddress cap t))

def decodedRun (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) : Execution registers w :=
  (finalConfig registers w (rawStart registers extraAccesses w resetExpr program advice inputWords resetSource input)
      (decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t),
   (rawEvents registers extraAccesses w program advice inputWords inputAddress cap t).foldl (writeEvent w) (fun _=>0),
   decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t)

set_option backward.isDefEq.respectTransparency false in
theorem rawSound (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (hl : rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t)
    (hm : rawMemory registers extraAccesses w program advice inputWords inputAddress cap t) :
    let run := decodedRun registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap input t
    execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input
      (traceChoices registers extraAccesses w program advice inputWords inputAddress cap t) = some run ∧
    accepted registers extraAccesses w haltExpr acceptExpr run.1=true ∧
    represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run := by
  classical
  let run := decodedRun registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap input t
  rcases hl with ⟨hi,hr,hp,hchron,haccept⟩
  have hmem := (consistency_iff_chains (fun _ : Word w => 0) (rawEvents registers extraAccesses w program advice inputWords inputAddress cap t)).mpr hm
  have hinit := rawInit_replay registers extraAccesses w program advice inputWords inputAddress initOrder cap input t hi
    ((memoryConsistent_append _ _ _).mp hmem).1
  have hrep : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run := by
    constructor
    · intro i
      obtain ⟨hr,e,he,_⟩ := hi i
      have H : (decodeInit registers extraAccesses w program advice inputWords inputAddress cap t)[i.val]? = some e := by
        unfold decodeInit
        rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
        simp only [decodeInit,List.getElem_ofFn,he,Option.getD_some]
      rw [hinit] at H
      rw [H]
      have H' := rawRecordOK_decode _ _ hr
      rw [he] at H'
      exact H'
    · intro i
      have H := rawRowOK_decode registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i) (hr i)
      have Ha := decodeRows_alignment registers extraAccesses w program advice inputWords inputAddress cap t hp i
      change decodeRow registers extraAccesses w program advice inputWords inputAddress cap (t.2 i) = run.2.2[i.val]? at Ha
      rw [Ha] at H
      cases hh : run.2.2[i.val]? with
      | none => simpa only [hh] using H
      | some st =>
        rcases st with ⟨entry,choice,exit,events⟩
        simp only [hh] at H ⊢
        change rowMatches registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i) (entry,choice,exit,events)
        exact H

  have hlen : run.2.2.length ≤ cap := decodeSteps_length_le registers extraAccesses w program advice inputWords inputAddress cap t
  have hchoices := traceChoices_of_represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run hrep hlen
  refine ⟨?_,haccept,hrep⟩
  apply (execute_iff_local registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input _ run).mpr
  refine ⟨by rw [hchoices]; simpa using hlen,hchoices.symm,hchron,?_,?_⟩
  · change ∀ a, valueChain 0 (addressEvents a ((initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2++
      allEvents registers w run.2.2))
    rw [← hinit]
    exact hm
  · change (rawEvents registers extraAccesses w program advice inputWords inputAddress cap t).foldl (writeEvent w) (fun _=>0) =
      ((initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2++allEvents registers w run.2.2).foldl (writeEvent w) (fun _=>0)
    rw [← hinit]
    rfl

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
theorem chronoStep_bound (clock : Nat) (s : Step registers w)
    (h : chronologicalStep registers extraAccesses w processor haltExpr clock s) : s.2.2.2.length ≤ slots extraAccesses := by
  unfold chronologicalStep at h
  rw [runInstruction_eq_core] at h
  split_ifs at h with hh
  have H := runCore_prefix registers extraAccesses w s.1 (BitVec.ofNat w clock)
    (recordOracle s.2.2.2 [] (pc registers w s.1)) s.2.1 (recordOracle s.2.2.2) processor []
    [(pc registers w s.1,recordOracle s.2.2.2 [] (pc registers w s.1),none)] false s.2.2.1 s.2.2.2
    (by simp [slots]) h
  exact H.2

theorem chrono_bounds (clock : Nat) (start finish : Configuration registers w) (steps : List (Step registers w))
    (h : localChronology registers extraAccesses w processor haltExpr clock start finish steps) :
    ∀ s∈steps, s.2.2.2.length ≤ slots extraAccesses := by
  induction steps generalizing clock start with
  | nil => simp
  | cons a l ih =>
    rcases h with ⟨_,hstep,hr⟩
    intro s hs
    rcases List.mem_cons.mp hs with hsa|hs
    · subst s
      exact chronoStep_bound registers extraAccesses w processor haltExpr clock a hstep
    · exact ih _ _ hr s hs

variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem representedInit (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) (run : Execution registers w)
    (h : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run) :
    rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t ∧
      decodeInit registers extraAccesses w program advice inputWords inputAddress cap t =
        (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2 := by
  classical
  let init := (initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2
  let writes := initWrites w program advice inputWords inputAddress initOrder input
  have hlen : init.length = initCount w program advice inputWords inputAddress := by
    have H := (init_fold_consistent writes (fun _=> (0 : Word w))).2.2
    simpa [init,writes,initialMemoryAndEvents,initWrites] using H
  have hw : init.map eventCommand = writes.map (fun a => (a.1,some a.2)) := by
    change (writes.foldl loadStep (fun _=>0,[])).2.map eventCommand = _
    rw [loadStep_commands]; simp
  have hh : ∀ i : Fin (initCount w program advice inputWords inputAddress),
      ∃ e, init[i.val]?=some e ∧
        decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) (t.1 i)=some e ∧
        rawRecordOK (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) i.val (t.1 i) := by
    intro i
    have H := h.1 i
    change (match init[i.val]? with | none => False | some e => recordMatches extraAccesses w program advice inputWords inputAddress cap (t.1 i) i.val e) at H
    cases he : init[i.val]? with
    | none => simp [he] at H
    | some e =>
      simp only [he] at H
      obtain ⟨hd,hr⟩ := eventMatches_decode _ _ _ H
      exact ⟨e,rfl,hd,hr⟩
  constructor
  · intro i
    obtain ⟨e,he,hd,hr⟩ := hh i
    refine ⟨hr,e,hd,?_⟩
    have H := congrArg (fun l : List (Word w × Option (Word w)) => l[i.val]?) hw
    rw [List.getElem?_map,he,List.getElem?_map] at H
    have hi : i.val < writes.length := by simpa [writes,initWrites] using i.isLt
    rw [List.getElem?_eq_getElem hi] at H
    exact Option.some.inj H
  · apply List.ext_getElem
    · rw [decodeInit_length]; exact hlen.symm
    · intro j hj hj'
      let i : Fin (initCount w program advice inputWords inputAddress) := ⟨j,by simpa [decodeInit] using hj⟩
      obtain ⟨e,he,hd,hr⟩ := hh i
      have h' := List.getElem?_eq_getElem hj'
      change init[j]? = some init[j] at h'
      rw [he] at h'
      simp only [decodeInit,List.getElem_ofFn]
      change (decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) (t.1 i)).getD (0,0,none) = init[j]
      rw [hd]
      exact Option.some.inj h'

theorem representedRows (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) (run : Execution registers w)
    (input : Input w inputWords)
    (h : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run)
    (hlen : run.2.2.length ≤ cap) (hb : ∀ s∈run.2.2,s.2.2.2.length ≤ slots extraAccesses) :
    (∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i)) ∧
      optionPrefix (decodeRows registers extraAccesses w program advice inputWords inputAddress cap t) ∧
      decodeSteps registers extraAccesses w program advice inputWords inputAddress cap t = run.2.2 := by
  have H : ∀ i : Fin cap, decodeRow registers extraAccesses w program advice inputWords inputAddress cap (t.2 i)=run.2.2[i.val]? ∧
      rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i) := by
    intro i
    have hi := h.2 i
    cases he : run.2.2[i.val]? with
    | none => simp only [he] at hi; simp [hi,decodeRow,rawRowOK]
    | some s =>
      simp only [he] at hi
      exact rowMatches_decode registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i) s
        (hb s (List.mem_of_getElem? he)) hi
  refine ⟨fun i => (H i).2,?_,?_⟩
  · apply prefix_of_getElem _ run.2.2
    intro i
    simp only [decodeRows,List.getElem_ofFn]
    exact (H ⟨i.val,by simpa [decodeRows] using i.isLt⟩).1
  · unfold decodeSteps decodeRows
    exact filterMap_ofFn_getElem _ _ _ _ hlen (fun i => (H i).1)

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)

theorem rawComplete (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (run : Execution registers w)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input
      (traceChoices registers extraAccesses w program advice inputWords inputAddress cap t) = some run)
    (ha : accepted registers extraAccesses w haltExpr acceptExpr run.1=true)
    (hr : represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run) :
    rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t ∧
    rawMemory registers extraAccesses w program advice inputWords inputAddress cap t := by
  classical
  obtain ⟨hc,hchoices,hchron,hmem,hfinalmem⟩ :=
    (execute_iff_local registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input _ run).mp he
  have hn : run.2.2.length ≤ cap := calc
    _ = (run.2.2.map (fun s=>s.2.1)).length := (List.length_map _).symm
    _ = (traceChoices registers extraAccesses w program advice inputWords inputAddress cap t).length := congrArg List.length hchoices
    _ ≤ _ := hc
  have hb := chrono_bounds registers extraAccesses w processor haltExpr _ _ _ _ hchron
  obtain ⟨hi,hireplay⟩ := representedInit registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run hr
  obtain ⟨hrow,hprefix,hsteps⟩ := representedRows registers extraAccesses w program advice inputWords inputAddress initOrder cap t run input hr hn hb
  have hf := localChronology_final registers extraAccesses w processor haltExpr _ _ _ _ hchron
  constructor
  · refine ⟨hi,hrow,hprefix,?_,?_⟩
    · rw [hsteps, hf]
      exact hchron
    · rw [hsteps,hf]
      exact ha
  · unfold rawMemory rawEvents
    rw [hireplay,hsteps]
    exact hmem

theorem raw_iff_run (input : Input w inputWords) (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t ∧
      rawMemory registers extraAccesses w program advice inputWords inputAddress cap t ↔
    ∃ run : Execution registers w,
      execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input
        (traceChoices registers extraAccesses w program advice inputWords inputAddress cap t) = some run ∧
      accepted registers extraAccesses w haltExpr acceptExpr run.1=true ∧
      represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input t run := by
  constructor
  · rintro ⟨hl,hm⟩
    exact ⟨_,rawSound registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t hl hm⟩
  · rintro ⟨run,he,ha,hr⟩
    exact rawComplete registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t run he ha hr

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
theorem flatMap_decode {A B C : Type*} (l : List A) (f : A → List C)
    (g : A → Option B) (h : B → List C)
    (H : ∀ x∈l, f x = ((g x).map h).getD []) :
    l.flatMap f = (l.filterMap g).flatMap h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := H a (by simp)
    have ht := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.filterMap_cons,ha]
    cases hg : g a <;> simp [hg,ht]

variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w)) (cap : Nat)
theorem flatAccess_list (t : Trace registers extraAccesses w program advice inputWords inputAddress cap) :
    List.ofFn (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t) =
      List.ofFn t.1 ++ (List.ofFn t.2).flatMap (fun r=>List.ofFn (slotAt registers extraAccesses w program advice inputWords inputAddress cap r)) := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    exact Fin.addCases_left i
  · rw [List.ofFn_mul]
    simp only [List.flatMap, List.map_ofFn]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    simp only [flatAccess,Fin.addCases_right]
    have hd : (i.val*slots extraAccesses+j.val)/slots extraAccesses=i.val := by
      rw [Nat.mul_comm,Nat.mul_add_div (by simp [slots]),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
    have hm : (i.val*slots extraAccesses+j.val)%slots extraAccesses=j.val := Nat.mul_add_mod_of_lt j.isLt
    have hdi : (⟨(↑i * slots extraAccesses + ↑j) / slots extraAccesses,by simpa [hd] using i.isLt⟩ : Fin cap) = i := Fin.ext hd
    have hmj : (⟨(↑i * slots extraAccesses + ↑j) % slots extraAccesses,by simpa [hm] using j.isLt⟩ : Fin (slots extraAccesses)) = j := Fin.ext hm
    rw [hdi,hmj]

theorem row_slots_decode (i : Fin cap) (r : Row registers extraAccesses w program advice inputWords inputAddress cap)
    (hr : rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i r) :
    (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap r).filterMap id =
      ((decodeRow registers extraAccesses w program advice inputWords inputAddress cap r).map (fun s=>s.2.2.2)).getD [] := by
  unfold rawRowOK at hr
  cases h : r.getLsbD 0
  · simp only [h,Bool.false_eq_true,if_false] at hr
    subst r
    have hz : (0 : Row registers extraAccesses w program advice inputWords inputAddress cap).getLsbD 0 = false := by simp
    simp only [decodeRow,hz, Bool.false_eq_true,if_false,Option.map_none,Option.getD_none]
    change (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap 0).filterMap id = []
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    simp [decodeSlots,slotAt,decodeEvent]
  · simp [decodeRow,h]

theorem flatAccess_decode (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (hi : ∀ i, ∃ e, decodeEvent (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) (t.1 i)=some e)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i)) :
    (List.ofFn (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t)).filterMap
       (decodeEvent (w:=w) (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap)) =
      rawEvents registers extraAccesses w program advice inputWords inputAddress cap t := by
  rw [flatAccess_list,List.filterMap_append,List.filterMap_flatMap]
  unfold rawEvents
  congr 1
  · unfold decodeInit
    apply filterMap_ofFn_getElem
    · simp
    · intro i
      obtain ⟨e,he⟩ := hi i
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn,he]
      rfl
  · unfold allEvents decodeSteps decodeRows
    have H : (List.ofFn fun i => decodeRow registers extraAccesses w program advice inputWords inputAddress cap (t.2 i)).filterMap id =
        (List.ofFn t.2).filterMap (decodeRow registers extraAccesses w program advice inputWords inputAddress cap) := by
      change (List.ofFn ((decodeRow registers extraAccesses w program advice inputWords inputAddress cap) ∘ t.2)).filterMap id = _
      rw [← List.map_ofFn,List.filterMap_map]; rfl
    rw [H]
    apply flatMap_decode
    intro r hmem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
    have HH : (decodeSlots registers extraAccesses w program advice inputWords inputAddress cap (t.2 i)).filterMap id =
       (List.ofFn (slotAt registers extraAccesses w program advice inputWords inputAddress cap (t.2 i))).filterMap decodeEvent := by
      unfold decodeSlots
      change (List.ofFn (decodeEvent ∘ slotAt registers extraAccesses w program advice inputWords inputAddress cap (t.2 i))).filterMap id = _
      rw [← List.map_ofFn,List.filterMap_map]; rfl
    rw [← HH]
    exact row_slots_decode registers extraAccesses w program advice inputWords inputAddress cap i _ (hr i)

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr : Expr registers extraAccesses)
def localChecks (clock : Nat) (start finish : Configuration registers w) (ss : List (Step registers w)) : Prop :=
  finalConfig registers w start ss=finish ∧
  ∀ i : Fin ss.length, let s:=ss[i.val]
    chronologicalStep registers extraAccesses w processor haltExpr (clock+i.val) s ∧
      s.1 = (if h : i.val=0 then start else (ss[i.val-1]'(by omega)).2.2.1)

theorem localChronology_iff_checks (clock : Nat) (start finish : Configuration registers w) (ss : List (Step registers w)) :
    localChronology registers extraAccesses w processor haltExpr clock start finish ss ↔
      localChecks registers extraAccesses w processor haltExpr clock start finish ss := by
  induction ss generalizing clock start with
  | nil => simp [localChronology,localChecks,finalConfig]
  | cons s ss ih =>
    constructor
    · rintro ⟨hentry,hstep,hrest⟩
      refine ⟨localChronology_final registers extraAccesses w processor haltExpr _ _ _ _ ⟨hentry,hstep,hrest⟩,?_⟩
      intro i
      refine Fin.cases ?_ (fun j=> ?_) i
      · simpa using And.intro hstep hentry
      · have H := (ih (clock+1) s.2.2.1).mp hrest
        have hj := H.2 j
        have hclock : clock+(j.val+1)=clock+1+j.val := by omega
        constructor
        · simpa [hclock] using hj.1
        · by_cases hz : j.val=0
          · simpa [hz] using hj.2
          · have hprev : (s::ss)[j.val] = ss[j.val-1] := by
              obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
              simp [hk]
            simpa [hz,hprev] using hj.2
    · rintro ⟨hf,hchecks⟩
      have h0 := hchecks ⟨0,by simp⟩
      refine ⟨by simpa using h0.2, by simpa using h0.1,?_⟩
      apply (ih (clock+1) s.2.2.1).mpr
      constructor
      · cases ss <;> exact hf
      · intro j
        have H := hchecks j.succ
        have hclock : clock+(j.val+1)=clock+1+j.val := by omega
        constructor
        · simpa [hclock] using H.1
        · by_cases hz : j.val=0
          · simpa [hz] using H.2
          · have hprev : (s::ss)[j.val] = ss[j.val-1] := by
              obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
              simp [hk]
            simpa [hz,hprev] using H.2

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
def recordSerial {w tw : Nat} (a : BitVec (2+3*w+tw)) : Nat := (a.extractLsb' (2+w) tw).toNat
def recordGroup {w tw : Nat} (addr : Word w) (l : List (BitVec (2+3*w+tw))) :
    List (BitVec (2+3*w+tw)) :=
  l.filter (fun a => a.getLsbD 0 && a.extractLsb' 2 w == addr)

theorem addressEvents_decode {w tw : Nat} (addr : Word w) (l : List (BitVec (2+3*w+tw))) :
    addressEvents addr (l.filterMap (decodeEvent (w:=w) (tw:=tw))) =
      (recordGroup addr l).filterMap (decodeEvent (w:=w) (tw:=tw)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : a.getLsbD 0
    · simp only [addressEvents,recordGroup,List.filterMap_cons,List.filter_cons,decodeEvent,ha,Bool.false_eq_true,if_false,Bool.false_and] at ih ⊢
      exact ih
    · cases hb : a.extractLsb' 2 w == addr <;> simp [addressEvents,recordGroup,decodeEvent,ha,hb] at ih ⊢ <;> exact ih

theorem sorted_group_eq {w tw : Nat} (l r : List (BitVec (2+3*w+tw)))
    (hp : l.Perm r)
    (hl : l.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 → recordSerial (w:=w) (tw:=tw) a < recordSerial b))
    (hr : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
       a.extractLsb' 2 w=b.extractLsb' 2 w → recordSerial (w:=w) (tw:=tw) a < recordSerial b))
    (addr : Word w) : recordGroup (tw:=tw) addr l = recordGroup (tw:=tw) addr r := by
  unfold recordGroup
  apply List.Perm.eq_of_pairwise (le := fun a b => recordSerial (w:=w) (tw:=tw) a < recordSerial b)
  · intro a b _ _ hab hba; omega
  · rw [List.pairwise_filter]
    exact hl.imp (fun h ha hb => h (Bool.and_eq_true_iff.mp ha).1 (Bool.and_eq_true_iff.mp hb).1)
  · rw [List.pairwise_filter]
    exact hr.imp (fun h ha hb => h (Bool.and_eq_true_iff.mp ha).1 (Bool.and_eq_true_iff.mp hb).1
      ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp ha).2).trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hb).2).symm))
  · exact hp.filter _

theorem sorted_memory_iff {w tw : Nat} (l r : List (BitVec (2+3*w+tw)))
    (hp : l.Perm r)
    (hl : l.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 → recordSerial (w:=w) (tw:=tw) a < recordSerial b))
    (hr : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
       a.extractLsb' 2 w=b.extractLsb' 2 w → recordSerial (w:=w) (tw:=tw) a < recordSerial b)) :
    memoryConsistent (fun _ : Word w => 0) (l.filterMap (decodeEvent (w:=w) (tw:=tw))) ↔
    memoryConsistent (fun _ : Word w => 0) (r.filterMap (decodeEvent (w:=w) (tw:=tw))) := by
  rw [consistency_iff_chains,consistency_iff_chains]
  simp only [addressEvents_decode]
  simp_rw [sorted_group_eq l r hp hl hr]

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable {w : Nat}
def lastMemory (p : Option (Event w)) (a : Word w) : Word w :=
  match p with
  | none => 0
  | some e => if a=e.1 then e.2.2.getD e.2.1 else 0
def adjacentMemory (p : Option (Event w)) : List (Event w) → Prop
  | [] => True
  | e::es => e.2.1=lastMemory p e.1 ∧ adjacentMemory (some e) es

theorem memConsistent_congr (m n : Word w → Word w) (l : List (Event w))
    (h : ∀ e∈l, m e.1=n e.1) : memoryConsistent m l ↔ memoryConsistent n l := by
  induction l generalizing m n with
  | nil => rfl
  | cons e es ih =>
    have H := h e (by simp)
    simp only [memoryConsistent,H]
    apply and_congr_right
    intro _
    apply ih
    intro x hx
    by_cases he : x.1=e.1
    · simp [writeEvent,he,H]
    · simp [writeEvent,he,h x (List.mem_cons_of_mem _ hx)]

theorem adjacentMemory_iff (l : List (Event w)) (p : Option (Event w))
    (hl : l.Pairwise (fun a b => a.1.toNat ≤ b.1.toNat))
    (hp : ∀ a∈l, ∀ prev, p=some prev → prev.1.toNat ≤ a.1.toNat) :
    adjacentMemory p l ↔ memoryConsistent (lastMemory p) l := by
  induction l generalizing p with
  | nil => rfl
  | cons e es ih =>
    have hl' := List.pairwise_cons.mp hl
    have H := ih (some e) hl'.2 (fun a ha prev hprev => by cases hprev; exact hl'.1 _ ha)
    simp only [adjacentMemory,memoryConsistent,H]
    constructor
    · rintro ⟨he,ht⟩
      refine ⟨he,(memConsistent_congr _ _ _ ?_).mpr ht⟩
      intro a ha
      by_cases hea : a.1=e.1
      · simp [writeEvent,lastMemory,hea,he]
      · cases p with
        | none => simp [writeEvent,lastMemory,hea]
        | some prev =>
          have hpe := hp e (by simp) prev rfl
          have hea' := hl'.1 _ ha
          have hva : a.1≠prev.1 := by
            intro hv
            rw [hv] at hea'
            have hEq := BitVec.eq_of_toNat_eq (le_antisymm hea' hpe)
            exact hea (hv.trans hEq.symm)
          simp [writeEvent,lastMemory,hea,hva]
    · rintro ⟨he,ht⟩
      refine ⟨he,(memConsistent_congr _ _ _ ?_).mp ht⟩
      intro a ha
      by_cases hea : a.1=e.1
      · simp [writeEvent,lastMemory,hea,he]
      · cases p with
        | none => simp [writeEvent,lastMemory,hea]
        | some prev =>
          have hpe := hp e (by simp) prev rfl
          have hea' := hl'.1 _ ha
          have hva : a.1≠prev.1 := by
            intro hv
            rw [hv] at hea'
            have hEq := BitVec.eq_of_toNat_eq (le_antisymm hea' hpe)
            exact hea (hv.trans hEq.symm)
          simp [writeEvent,lastMemory,hea,hva]
end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem flatRecordOK (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (hi : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i))
    (i : Fin (initCount w program advice inputWords inputAddress+cap*slots extraAccesses)) :
    rawRecordOK (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) i.val
      (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [flatAccess,Fin.addCases_left,Fin.val_castAdd] using (hi j).1
  · intro j
    let row : Fin cap := ⟨j.val/slots extraAccesses,(Nat.div_lt_iff_lt_mul (by simp [slots])).2 j.isLt⟩
    let k : Fin (slots extraAccesses) := ⟨j.val%slots extraAccesses,Nat.mod_lt _ (by simp [slots])⟩
    have hs : row.val*slots extraAccesses+k.val=j.val := by
      change j.val/slots extraAccesses*slots extraAccesses+j.val%slots extraAccesses=j.val
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    simp only [flatAccess,Fin.addCases_right,Fin.val_natAdd]
    change rawRecordOK (initCount w program advice inputWords inputAddress+j.val)
      (slotAt registers extraAccesses w program advice inputWords inputAddress cap (t.2 row) k)
    rw [← hs]
    have H := hr row
    unfold rawRowOK at H
    split_ifs at H
    · rcases H with ⟨_,_,hslots⟩
      simpa [Nat.add_assoc] using hslots k
    · rw [H]
      simp [slotAt,rawRecordOK,BitVec.extractLsb'_zero]

theorem flatSerial_pairwise (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (hi : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i)) :
    (List.ofFn (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t)).Pairwise
      (fun a b => a.getLsbD 0 → b.getLsbD 0 → recordSerial (w:=w) (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) a < recordSerial b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi' hj' hij ha hb
  simp only [List.getElem_ofFn] at ha hb ⊢
  let i' : Fin (initCount w program advice inputWords inputAddress+cap*slots extraAccesses) :=
    ⟨i,by simpa only [List.length_ofFn] using hi'⟩
  let j' : Fin (initCount w program advice inputWords inputAddress+cap*slots extraAccesses) :=
    ⟨j,by simpa only [List.length_ofFn] using hj'⟩
  have H := flatRecordOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t hi hr i'
  have H' := flatRecordOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t hi hr j'
  change (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t i').getLsbD 0=true at ha
  change (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t j').getLsbD 0=true at hb
  unfold rawRecordOK at H H'
  rw [if_pos ha] at H
  rw [if_pos hb] at H'
  unfold recordSerial
  rw [H.1,H'.1]
  exact hij
end TaggedRaw
namespace TaggedRaw
theorem sorted_serial_strict {w tw : Nat} (l r : List (BitVec (2+3*w+tw)))
    (hp : l.Perm r)
    (hl : l.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 → recordSerial (w:=w) (tw:=tw) a < recordSerial b))
    (hr : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
       a.extractLsb' 2 w=b.extractLsb' 2 w → recordSerial (w:=w) (tw:=tw) a ≤ recordSerial b)) :
    r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
       a.extractLsb' 2 w=b.extractLsb' 2 w → recordSerial (w:=w) (tw:=tw) a < recordSerial b) := by
  have h1 : ((l.filter (fun a=>a.getLsbD 0)).map (recordSerial (w:=w) (tw:=tw))).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map,List.pairwise_filter]
    exact hl.imp (fun h a b => ne_of_lt (h a b))
  have h2 := ((hp.filter (fun a=>a.getLsbD 0)).map (recordSerial (w:=w) (tw:=tw))).nodup_iff.mp h1
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_filter] at h2
  exact (hr.and h2).imp (fun h a b e => lt_of_le_of_ne (h.1 a b e) (h.2 a b))

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
theorem decodeEvent_some_spec {w tw : Nat} (a : BitVec (2+3*w+tw)) (e : Event w)
    (h : decodeEvent a=some e) : a.getLsbD 0=true ∧ e.1=a.extractLsb' 2 w := by
  unfold decodeEvent at h
  split_ifs at h with ha hw <;> cases h <;> simp_all

theorem decoded_sorted_addresses {w tw : Nat} (r : List (BitVec (2+3*w+tw)))
    (hr : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
      (a.extractLsb' 2 w).toNat ≤ (b.extractLsb' 2 w).toNat)) :
    (r.filterMap (decodeEvent (w:=w) (tw:=tw))).Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) := by
  apply List.Pairwise.filterMap _ _ hr
  intro a b h a' ha b' hb
  obtain ⟨h0,ha'⟩ := decodeEvent_some_spec a a' ha
  obtain ⟨h1,hb'⟩ := decodeEvent_some_spec b b' hb
  rw [ha',hb']
  exact h h0 h1

variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem flatMemory_iff_sorted (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (r : List (Access extraAccesses w program advice inputWords inputAddress cap))
    (hi : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i))
    (hp : (List.ofFn (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t)).Perm r)
    (haddr : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
      (a.extractLsb' 2 w).toNat ≤ (b.extractLsb' 2 w).toNat))
    (hserial : r.Pairwise (fun a b => a.getLsbD 0 → b.getLsbD 0 →
       a.extractLsb' 2 w=b.extractLsb' 2 w →
       recordSerial (w:=w) (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap) a ≤ recordSerial b)) :
    rawMemory registers extraAccesses w program advice inputWords inputAddress cap t ↔
    adjacentMemory none (r.filterMap (decodeEvent (w:=w) (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap))) := by
  have hf := flatAccess_decode registers extraAccesses w program advice inputWords inputAddress cap t
      (fun i => ⟨(hi i).2.choose,(hi i).2.choose_spec.1⟩) hr
  have hs := flatSerial_pairwise registers extraAccesses w program advice inputWords inputAddress initOrder cap input t hi hr
  have hstrict := sorted_serial_strict _ _ hp hs hserial
  have hsorted := decoded_sorted_addresses r haddr
  unfold rawMemory
  rw [← consistency_iff_chains,← hf,sorted_memory_iff _ _ hp hs hstrict]
  exact (adjacentMemory_iff _ none hsorted (by simp)).symm

end TaggedRaw
namespace TaggedRaw
open TaggedChrono
theorem accessKey_active_order {w tw : Nat} {a b : BitVec (2+3*w+tw)}
    (h : TaggedSort.accessKey (w:=w) (t:=tw) a ≤ TaggedSort.accessKey (w:=w) (t:=tw) b)
    (ha : a.getLsbD 0=true) (hb : b.getLsbD 0=true) :
    (a.extractLsb' 2 w).toNat ≤ (b.extractLsb' 2 w).toNat ∧
      (a.extractLsb' 2 w=b.extractLsb' 2 w → recordSerial (w:=w) (tw:=tw) a ≤ recordSerial b) := by
  simp only [TaggedSort.accessKey, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, toLex_inj, Prod.mk.injEq,ha,hb] at h
  simp only [Bool.not_true,lt_self_iff_false,false_or,true_and] at h
  constructor
  · omega
  · intro haddr
    have H := congrArg BitVec.toNat haddr
    unfold recordSerial
    omega
end TaggedRaw
namespace TaggedRaw
open TaggedChrono
variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
theorem flatMemory_iff_accessKey (input : Input w inputWords)
    (t : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (r : List (Access extraAccesses w program advice inputWords inputAddress cap))
    (hi : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input t)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (t.2 i))
    (hp : (List.ofFn (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t)).Perm r)
    (hs : r.Pairwise (fun a b =>
      TaggedSort.accessKey (w:=w) (t:=timeWidth extraAccesses w program advice inputWords inputAddress cap) a ≤
      TaggedSort.accessKey (w:=w) (t:=timeWidth extraAccesses w program advice inputWords inputAddress cap) b)) :
    rawMemory registers extraAccesses w program advice inputWords inputAddress cap t ↔
    adjacentMemory none (r.filterMap (decodeEvent (w:=w) (tw:=timeWidth extraAccesses w program advice inputWords inputAddress cap))) := by
  apply flatMemory_iff_sorted registers extraAccesses w program advice inputWords inputAddress initOrder cap input t r hi hr hp
  · exact hs.imp (fun h ha hb => (accessKey_active_order h ha hb).1)
  · exact hs.imp (fun h ha hb => (accessKey_active_order h ha hb).2)
end TaggedRaw

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace TaggedRow
open TaggedChrono
open SignedTraceCircuit SignedTraceAssembly

-- Direct fixed-tree validator. It computes only chronological access data
-- from the supplied records (memory continuity is a separate validator).
-- Strategy: § A.6, and author-cited OpenAI RAMTranscript.lean localRecords,
-- Validator, validators_iff (25d68c071b4859f800ddbe07a3d51f37830104d2,
-- Apache-2.0). No OpenAI code or proofs imported.
variable {r a w : Nat}
abbrev Proc (r a : Nat) := WType (StepArity r a)
abbrev CellEval (r a w : Nat) := List (Word w)        →        Expr r a        →        Cell w

def oldAt (records : List (Event w)) (j : Nat) : Word w :=
  (records[j]?.map (fun e=>e.2.1)).getD 0

def accessOK (records : List (Event w)) (j : Nat) (addr : Word w)
    (written : Option (Word w)) : Bool :=
  records[j]? == some (addr,oldAt records j,written)

def finishOK (ev : CellEval r a w) (out : Configuration r w) (asg : Update r a)
    (replies : List (Word w)) : Bool :=
  (decide (∀ i : Register r, registerAt r w out.1 i = (ev replies (asg.1 i)).1)) &&
  ((ev replies asg.2).2 == out.2)

theorem finishOK_spec (ev : CellEval r a w) (out : Configuration r w) (asg : Update r a)
    (replies : List (Word w)) :
    finishOK ev out asg replies = true ↔
      (registerState r w (fun i => (ev replies (asg.1 i)).1),(ev replies asg.2).2) = out := by
  simp only [finishOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨h,hs⟩
    apply Prod.ext _ hs
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hw : 0 < w := by
      by_contra! hh
      have hw0 : w = 0 := by omega
      simp [stateWidth,hw0] at hi
    let j : Register r := ⟨i/w, (Nat.div_lt_iff_lt_mul hw).mpr hi⟩
    have hi' : i % w < w := Nat.mod_lt _ hw
    have he := congrArg (fun x : Word w => x.getLsbD (i%w)) ((registerAt_registerState r w (fun i => (ev replies (asg.1 i)).1) j).trans (h j).symm)
    simpa only [registerAt,BitVec.getLsbD_extractLsb',hi',decide_true,Bool.true_and,j,show i/w*w+i%w=i by rw [Nat.mul_comm (i/w),Nat.add_comm,Nat.mod_add_div]] using he
  · intro he
    have hs := congrArg Prod.snd he
    have he := congrArg Prod.fst he
    refine ⟨fun i=>?_,hs⟩
    rw [← he,registerAt_registerState]

def checkCore (ev : CellEval r a w) (choice : Option (Word w)) (records : List (Event w))
    (out : Configuration r w) (processor : Proc r a) :
    List (Word w)        →        Nat        →        Bool        →        Bool :=
  WType.elim (List (Word w)        →        Nat        →        Bool        →        Bool) (fun (node : Σ x : StepLabel r a, StepArity r a x        →        (List (Word w)        →        Nat        →        Bool        →        Bool)) replies j used =>
    match node with
    | ⟨.inl asg,_⟩ => (used == choice.isSome) && (j == records.length) && finishOK ev out asg replies
    | ⟨.inr (.inl guard),next⟩ => if (ev replies guard).2 then next true replies j used else next false replies j used
    | ⟨.inr (.inr (.inl address)),next⟩ =>
      decide (j < slots a) && accessOK records j (ev replies address).1 none &&
        next () (replies ++ [oldAt records j]) (j+1) used
    | ⟨.inr (.inr (.inr (some (address,word)))),next⟩ =>
      decide (j < slots a) && accessOK records j (ev replies address).1 (some (ev replies word).1) &&
        next () (replies ++ [0]) (j+1) used
    | ⟨.inr (.inr (.inr none)),next⟩ =>
      (!used && choice.isSome) && next () (replies ++ [choice.getD 0]) j true) processor

theorem accessOK_spec (records : List (Event w)) (j : Nat) (addr : Word w) (written : Option (Word w)) :
    accessOK records j addr written = true ↔
      records[j]? = some (addr,oldAt records j,written) := by simp [accessOK]

theorem next_past {records : List (Event w)} {past : List (Event w)} {e : Event w}
    (hp : past <+: records) (hn : records[past.length]? = some e) :
    past++[e] <+: records := by
  obtain ⟨rest,hr⟩ := hp
  rw [← hr] at hn
  rw [List.getElem?_append_right (by omega),Nat.sub_self] at hn
  cases rest with
  | nil => simp at hn
  | cons h t =>
    simp at hn
    exact ⟨t,by simpa [hn,List.append_assoc] using hr⟩

theorem coreCheck_spec (entry out : Configuration r w) (clock instruction : Word w)
    (choice : Option (Word w)) (records : List (Event w)) (processor : Proc r a)
    (replies : List (Word w)) (past : List (Event w)) (used : Bool)
    (hp : past <+: records) (hb : past.length ≤ slots a) :
    checkCore (fun rs => evalAt r a w entry clock instruction rs) choice records out processor replies past.length used = true ↔
      runCore r a w entry clock instruction choice (recordOracle records) processor replies past used = some (out,records) := by
  induction processor generalizing replies past used with
  | mk x ch ih =>
    rcases x with (asg|guard|address|wr)
    · simp only [checkCore,WType.elim,runCore]
      rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,finishOK_spec]
      have hlen : past.length = records.length ↔ past = records := by
        constructor
        · intro h; obtain ⟨rest,hr⟩ := hp; have hh := congrArg List.length hr; simp at hh; have : rest=[] := List.length_eq_zero_iff.mp (by omega); simpa [this] using hr
        · intro h; simp [h]
      rw [hlen]
      by_cases hu : used = choice.isSome <;> simp [hu,and_comm]
    · simp only [checkCore,WType.elim,runCore]
      cases h : (evalAt r a w entry clock instruction replies guard).2 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] <;> exact ih _ _ _ _ hp hb
    · simp only [checkCore,WType.elim,runCore]
      by_cases hj : past.length < slots a
      · rw [if_pos hj]
        simp only [hj,decide_true,Bool.true_and,Bool.and_eq_true,accessOK_spec]
        let addr := (evalAt r a w entry clock instruction replies address).1
        let e : Event w := (addr,oldAt records past.length,none)
        constructor
        · rintro ⟨he,hc⟩
          have hor : recordOracle records past addr = oldAt records past.length := by
            change records[past.length]? = some e at he
            simp [recordOracle,he,e]
          rw [hor]
          simp only [Option.isSome,Bool.false_eq_true,ite_false,ite_true]
          exact (ih () _ _ _ (next_past hp he) (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj)).mp (by simpa only [checkCore,e,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using hc)
        · intro h
          let e' : Event w := (addr,recordOracle records past addr,none)
          have hh : runCore r a w entry clock instruction choice (recordOracle records) (ch ()) (replies++[e'.2.1]) (past++[e']) used = some (out,records) := h
          obtain ⟨⟨rest,hr⟩,_⟩ := runCore_prefix r a w entry clock instruction choice (recordOracle records) (ch ()) _ _ _ out records (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj) hh
          have he' : records[past.length]? = some e' := by rw [hr,List.append_assoc,List.getElem?_append_right (by omega)]; simp
          have ho : oldAt records past.length = e'.2.1 := by simp [oldAt,he']
          have he : e'=e := by simp [e,e',ho]
          rw [he] at he' hh
          refine ⟨he',?_⟩
          have hk := (ih () _ _ _ (next_past hp he') (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj)).mpr hh
          simpa only [checkCore,e,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using hk
      · simp [hj,checkCore,WType.elim]
    · cases wr with
      | none =>
        cases used with
        | false =>
          cases choice with
          | none => simp [checkCore,WType.elim,runCore]
          | some val => exact ih () (replies++[val]) past true hp hb
        | true => cases choice <;> simp [checkCore,WType.elim,runCore]
      | some aw =>
        obtain ⟨address,word⟩ := aw
        simp only [checkCore,WType.elim,runCore]
        by_cases hj : past.length < slots a
        · rw [if_pos hj]
          simp only [hj,decide_true,Bool.true_and,Bool.and_eq_true,accessOK_spec]
          let addr := (evalAt r a w entry clock instruction replies address).1
          let value := (evalAt r a w entry clock instruction replies word).1
          let e : Event w := (addr,oldAt records past.length,some value)
          constructor
          · rintro ⟨he,hc⟩
            have hor : recordOracle records past addr = oldAt records past.length := by
              change records[past.length]? = some e at he
              simp [recordOracle,he,e]
            rw [hor]
            simp only [Option.isSome,Bool.false_eq_true,ite_false,ite_true]
            exact (ih () _ _ _ (next_past hp he) (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj)).mp (by simpa only [checkCore,e,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using hc)
          · intro h
            let e' : Event w := (addr,recordOracle records past addr,some value)
            have hh : runCore r a w entry clock instruction choice (recordOracle records) (ch ()) (replies++[0]) (past++[e']) used = some (out,records) := h
            obtain ⟨⟨rest,hr⟩,_⟩ := runCore_prefix r a w entry clock instruction choice (recordOracle records) (ch ()) _ _ _ out records (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj) hh
            have he' : records[past.length]? = some e' := by rw [hr,List.append_assoc,List.getElem?_append_right (by omega)]; simp
            have ho : oldAt records past.length = e'.2.1 := by simp [oldAt,he']
            have he : e'=e := by simp [e,e',ho]
            rw [he] at he' hh
            refine ⟨he',?_⟩
            have hk := (ih () _ _ _ (next_past hp he') (by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using Nat.succ_le_of_lt hj)).mpr hh
            simpa only [checkCore,e,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add] using hk
        · simp [hj,checkCore,WType.elim]

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly SignedTraceExtra
open SignedTraceExpr (encode)
def budget (w : Nat) := (w+1)*(Nat.clog 2 w+1)
theorem budget_ge (w : Nat) : w+1 ≤ budget w := by unfold budget; exact Nat.le_mul_of_pos_right _ (by omega)
abbrev BF (n : Nat       →       Nat) := ∀ w, Bits (n w)        →        Bool
abbrev VF (n m : Nat       →       Nat) := ∀ w, Bits (n w)       →       BitVec (m w)
abbrev WF (n : Nat       →       Nat) := VF n id
abbrev CF (n : Nat       →       Nat) := ∀ w, Bits (n w)        →        Cell w
def Cheap {n m : Nat       →       Nat} (f : ∀ w, Bits (n w)       →       Bits (m w)) : Prop :=
  ∃ K : Nat, ∀ w, realizes (f w) (K*budget w)
abbrev CB {n : Nat       →       Nat} (f : BF n) := Cheap (m:=fun _=>1) (fun w x _=>f w x)
abbrev CV {n m : Nat       →       Nat} (f : VF n m) := Cheap (fun w x=>wordBits (f w x))
abbrev CW {n : Nat       →       Nat} (f : WF n) := CV f
abbrev CC {n : Nat       →       Nat} (f : CF n) := Cheap (fun w x=>encode (f w x))

theorem cheap_comp {n m k : Nat       →       Nat} {f : ∀ w, Bits (n w)       →       Bits (m w)}
    {g : ∀ w, Bits (m w)       →       Bits (k w)} (hf : Cheap f) (hg : Cheap g) :
    Cheap (fun w x=>g w (f w x)) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A+B,fun w=>by rw [Nat.add_mul]; exact realizes_comp (hA w) (hB w)⟩
theorem cheap_select {n m k : Nat       →       Nat} {f : ∀ w, Bits (n w)       →       Bits (m w)}
    (hf : Cheap f) (s : ∀ w, Fin (k w)       →       Fin (m w)) :
    Cheap (fun w x i => f w x (s w i)) := ⟨_,fun w => realizes_select (hf.choose_spec w) (s w)⟩
theorem cb_const {n} (v : ∀ w, Bool) : CB (n:=n) (fun w _=>v w) :=
  ⟨0,fun w=>by simpa using realizes_const (fun _ : Fin 1=>v w)⟩
theorem cv_const {n m : Nat       →       Nat} (v : ∀ w, BitVec (m w)) : CV (n:=n) (fun w _=>v w) :=
  ⟨0,fun w=>by simpa using realizes_const (wordBits (v w))⟩
theorem cb_not {n} {f : BF n} (hf : CB f) : CB (fun w x=> !f w x) := by
  obtain ⟨A,h⟩ := hf
  refine ⟨A+1,fun w=>realizes_mono (realizes_not (h w)) ?_⟩
  rw [Nat.add_mul]; have := budget_ge w; omega
theorem cb_and {n} {f g : BF n} (hf : CB f) (hg : CB g) : CB (fun w x=>f w x && g w x) := by
  obtain ⟨A,hA⟩ := hf; obtain ⟨B,hB⟩ := hg
  refine ⟨A+B+1,fun w=>realizes_mono (realizes_and (hA w) (hB w)) ?_⟩
  rw [Nat.add_mul,Nat.add_mul]; have := budget_ge w; omega
theorem cb_eq {n} {f g : BF n} (hf : CB f) (hg : CB g) : CB (fun w x=>f w x == g w x) := by
  obtain ⟨A,hA⟩ := hf; obtain ⟨B,hB⟩ := hg
  refine ⟨A+B+1,fun w=>realizes_mono (realizes_boolEq (hA w) (hB w)) ?_⟩
  rw [Nat.add_mul,Nat.add_mul]; have := budget_ge w; omega
theorem cb_mux {n} {s f g : BF n} (hs : CB s) (hf : CB f) (hg : CB g) :
    CB (fun w x=> if s w x then f w x else g w x) := by
  obtain ⟨A,hA⟩ := hs; obtain ⟨B,hB⟩ := hf; obtain ⟨C,hC⟩ := hg
  refine ⟨A+B+C+3,fun w=>realizes_mono (realizes_applyMux (hA w) (hB w) (hC w)) ?_⟩
  simp only [Nat.add_mul]; have := budget_ge w; omega
theorem cw_eq {n} {f g : WF n} (hf : CW f) (hg : CW g) :
    CB (fun w x=>f w x == g w x) := by
  obtain ⟨A,hA⟩ := hf; obtain ⟨B,hB⟩ := hg
  refine ⟨A+B+2,fun w=>realizes_mono (wordPred (hA w) (hB w) (realizes_wordEq w)) ?_⟩
  simp only [Nat.add_mul]; have := budget_ge w; omega
theorem cc_pair {n} {f : WF n} {g : BF n} (hf : CW f) (hg : CB g) :
    CC (fun w x=>(f w x,g w x)) := by
  obtain ⟨A,hA⟩ := hf; obtain ⟨B,hB⟩ := hg
  exact ⟨A+B,fun w=>by rw [Nat.add_mul]; exact cellReal (hA w) (hB w)⟩
theorem cc_word {n} {f : CF n} (hf : CC f) : CW (fun w x=>(f w x).1) := by
  have h := cheap_select hf (fun w (i : Fin w)=>i.castSucc)
  have he : (fun w (x : Bits (n w)) (i : Fin w) => encode (f w x) i.castSucc) = (fun w x => wordBits (f w x).1) := by funext w x i; simp [encode,wordBits]
  rwa [he] at h
theorem cc_flag {n} {f : CF n} (hf : CC f) : CB (fun w x=>(f w x).2) := by
  have h := cheap_select hf (fun w (_ : Fin 1)=>Fin.last w)
  have he : (fun w (x : Bits (n w)) (_ : Fin 1) => encode (f w x) (Fin.last w)) = (fun w x _ => (f w x).2) := by funext w x i; simp [encode]
  rwa [he] at h
theorem cb_list_all {n} (fs : List (BF n)) (h : ∀ f ∈ fs, CB f) :
    CB (fun w x => (fs.map (fun f => f w x)).all id) := by
  induction fs with
  | nil => exact cb_const (fun _=>true)
  | cons f fs ih =>
    exact cb_and (h f (by simp)) (ih (fun f hf=>h f (by simp [hf])))
theorem cb_fin_all {n k} (fs : Fin k       →       BF n) (h : ∀ i, CB (fs i)) :
    CB (fun w x => decide (∀ i, fs i w x = true)) := by
  have hh := cb_list_all (List.ofFn fs) (fun f hf=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf; exact h i)
  have he : (fun w (x : Bits (n w)) => ((List.ofFn fs).map (fun f=>f w x)).all id) =
      (fun w x=>decide (∀ i,fs i w x = true)) := by
    funext w x
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,List.mem_ofFn,List.map_ofFn,Function.comp_def]
  rwa [he] at hh

def inputFamilies {n : Nat       →       Nat} (r a : Nat) (reg : Register r       →       WF n) (sign : BF n)
    (clock inst : WF n) (replies : List (WF n)) : List (CF n) :=
  List.ofFn (fun i w x => (reg i w x,false)) ++ [(fun w x => (0,sign w x))] ++
    [(fun w x => (clock w x,false)),(fun w x => (inst w x,false))] ++
    List.ofFn (fun j : Fin (slots a) => match replies[j.val]? with
      | none => (fun _ _ => (0,false))
      | some response => (fun w x => (response w x,true)))

theorem inputFamilies_cheap {n} (r a : Nat) (reg : Register r       →       WF n) (sign : BF n)
    (clock inst : WF n) (replies : List (WF n))
    (hr : ∀ i,CW (reg i)) (hs : CB sign) (hc : CW clock) (hi : CW inst)
    (hp : ∀ f∈replies,CW f) : ∀ f∈inputFamilies r a reg sign clock inst replies,CC f := by
  intro f hf
  simp only [inputFamilies,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with (((⟨i,rfl⟩|rfl)|(rfl|rfl))|⟨i,rfl⟩)
  · exact cc_pair (hr i) (cb_const (fun _=>false))
  · exact cc_pair (cv_const (fun _=>0)) hs
  · exact cc_pair hc (cb_const (fun _=>false))
  · exact cc_pair hi (cb_const (fun _=>false))
  · cases he : replies[i.val]? with
    | none => exact cc_pair (cv_const (fun _=>0)) (cb_const (fun _=>false))
    | some v => exact cc_pair (hp v (List.mem_of_getElem? he)) (cb_const (fun _=>true))

def bitsExpr {r a : Nat} (e : TaggedChrono.Expr r a) : TaggedBits.Expr (inputCount r a) :=
  WType.elim (TaggedBits.Expr (inputCount r a)) (fun (node : Σ x : ExprLabel r a, ExprArity r a x      →      TaggedBits.Expr (inputCount r a)) =>
    match node with
    | ⟨Sum.inl i,_⟩ => WType.mk (Sum.inl i) (fun j => Fin.elim0 j)
    | ⟨Sum.inr o,children⟩ => WType.mk (Sum.inr o) children) e

theorem bitsExpr_eval {r a w : Nat} (fs : List (Cell w)) (e : TaggedChrono.Expr r a) :
    TaggedBits.evaluate fs (bitsExpr e) = TaggedChrono.evaluate r a w fs e := by
  induction e with
  | mk label ch ih =>
    rcases label with (i|o)
    · rfl
    · change TaggedBits.op o (fun j => TaggedBits.evaluate fs (bitsExpr (ch j))) = _
      rw [show (fun j => TaggedBits.evaluate fs (bitsExpr (ch j))) = (fun j => TaggedChrono.evaluate r a w fs (ch j)) from funext ih]
      rfl

theorem evalList_cheap {n} (r a : Nat) (fs : List (CF n)) (e : Expr r a)
    (hf : ∀ f∈fs,CC f) :
    CC (fun w x=>evaluate r a w (fs.map (fun f=>f w x)) e) := by
  classical
  let cs := fun i : Fin (inputCount r a) => fs[i.val]?.getD (fun _ _=> (0,false))
  have hcs : ∀ i, CC (cs i) := by
    intro i
    unfold cs
    cases h : fs[i.val]? with
    | none => exact cc_pair (cv_const (fun _=>0)) (cb_const (fun _=>false))
    | some f => exact hf f (List.mem_of_getElem? h)
  choose B hB using hcs
  refine ⟨(∑ i, B i) + TaggedBits.exprBudget (n:=inputCount r a) (fun _=>30) (bitsExpr e),fun w=>?_⟩
  have h := TaggedBits.evalComposed (n:=inputCount r a) (bitsExpr e) (fun x i=>cs i w x) (fun i=>B i*budget w) (fun i=>hB i w)
  have he : (fun x : Bits (n w) => encode (TaggedBits.evaluate (n:=inputCount r a) (List.ofFn (fun i=>cs i w x)) (bitsExpr e))) =
      (fun x=>encode (evaluate r a w (fs.map (fun f=>f w x)) e)) := by
    funext x
    rw [← bitsExpr_eval (fs.map (fun f=>f w x)) e, TaggedBits.evaluate_pad (n:=inputCount r a) (fs.map (fun f=>f w x)) (bitsExpr e)]
    congr 2
    congr 1
    funext i
    simp only [List.getElem?_map,cs]
    cases fs[i.val]? <;> rfl
  rw [he] at h
  simpa only [budget,Finset.sum_mul,Nat.add_mul] using h

theorem inputFamilies_eval {n} (r a : Nat) (reg : Register r       →       WF n) (sign : BF n)
    (clock inst : WF n) (replies : List (WF n)) (w : Nat) (x : Bits (n w)) :
    (inputFamilies r a reg sign clock inst replies).map (fun f=>f w x) =
      List.ofFn (fun i : Register r => (reg i w x,false)) ++ [(0,sign w x)] ++
        [(clock w x,false),(inst w x,false)] ++
        List.ofFn (fun j : Fin (slots a)=>match (replies.map (fun f=>f w x))[j.val]? with
          | none => (0,false) | some v => (v,true)) := by
  simp only [inputFamilies,List.map_append,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def,List.getElem?_map]
  congr 1
  congr 1
  funext j
  cases replies[j.val]? <;> rfl

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
abbrev RF (n : Nat       →       Nat) := ∀ w, Bits (n w)       →       List (Event w)
abbrev OF (n : Nat       →       Nat) := ∀ w, Bits (n w)       →       Option (Word w)
abbrev CFG (n : Nat       →       Nat) (r : Nat) := ∀ w, Bits (n w)       →       Configuration r w
def activeAt {w : Nat} (rec : List (Event w)) (j : Nat) : Bool := rec[j]?.isSome
def addressAt {w : Nat} (rec : List (Event w)) (j : Nat) : Word w := (rec[j]?.map Prod.fst).getD 0
def writeAt {w : Nat} (rec : List (Event w)) (j : Nat) : Bool := ((rec[j]?.bind (fun e=>e.2.2))).isSome
def valueAt {w : Nat} (rec : List (Event w)) (j : Nat) : Word w := (rec[j]?.bind (fun e=>e.2.2)).getD 0

theorem accessOK_none {w} (rec : List (Event w)) (j : Nat) (addr : Word w) :
    accessOK rec j addr none =
      (activeAt rec j && (addressAt rec j == addr) && !writeAt rec j) := by
  cases h : rec[j]? with
  | none => simp [accessOK,activeAt,addressAt,writeAt,h]
  | some e =>
    obtain ⟨ea,eo,ew⟩:=e
    cases ew <;> apply Bool.eq_iff_iff.mpr <;> simp [accessOK,activeAt,addressAt,writeAt,oldAt,h,beq_iff_eq] <;> aesop

theorem accessOK_some {w} (rec : List (Event w)) (j : Nat) (addr value : Word w) :
    accessOK rec j addr (some value) =
      (activeAt rec j && (addressAt rec j == addr) && writeAt rec j && (valueAt rec j == value)) := by
  cases h : rec[j]? with
  | none => simp [accessOK,activeAt,addressAt,writeAt,valueAt,h]
  | some e =>
    obtain ⟨ea,eo,ew⟩:=e
    cases ew <;> apply Bool.eq_iff_iff.mpr <;> simp [accessOK,activeAt,addressAt,writeAt,valueAt,oldAt,h,beq_iff_eq] <;> aesop

structure RecordCheap {n} (rec : RF n) : Prop where
  active : ∀ j, CB (fun w x=>activeAt (rec w x) j)
  address : ∀ j, CW (fun w x=>addressAt (rec w x) j)
  old : ∀ j, CW (fun w x=>oldAt (rec w x) j)
  write : ∀ j, CB (fun w x=>writeAt (rec w x) j)
  value : ∀ j, CW (fun w x=>valueAt (rec w x) j)
  lengthEq : ∀ j, CB (fun w x=>j == (rec w x).length)

theorem access_none_cheap {n} {rec : RF n} (h : RecordCheap rec) (j : Nat)
    {addr : WF n} (ha : CW addr) :
    CB (fun w x=>accessOK (rec w x) j (addr w x) none) := by
  have hh := cb_and (cb_and (h.active j) (cw_eq (h.address j) ha)) (cb_not (h.write j))
  simpa only [accessOK_none] using hh

theorem access_some_cheap {n} {rec : RF n} (h : RecordCheap rec) (j : Nat)
    {addr value : WF n} (ha : CW addr) (hv : CW value) :
    CB (fun w x=>accessOK (rec w x) j (addr w x) (some (value w x))) := by
  have hh := cb_and (cb_and (cb_and (h.active j) (cw_eq (h.address j) ha)) (h.write j)) (cw_eq (h.value j) hv)
  simpa only [accessOK_some] using hh

theorem coreCheap {n r a} (processor : Proc r a)
    (ev : List (WF n)        →        Expr r a        →        CF n)
    (choice : OF n) (records : RF n) (out : CFG n r)
    (he : ∀ rs, (∀ f∈rs,CW f)       →       ∀ e,CC (ev rs e))
    (hcf : CB (fun w x=>(choice w x).isSome))
    (hcv : CW (fun w (x : Bits (n w))=>(choice w x).getD 0))
    (hr : RecordCheap records)
    (ho : ∀ i : Register r, CW (fun w x=>registerAt r w (out w x).1 i))
    (hs : CB (fun w x=>(out w x).2))
    (evRaw : ∀ w, Bits (n w)        →        CellEval r a w)
    (hev : ∀ rs e w x, ev rs e w x = evRaw w x (rs.map (fun f=>f w x)) e)
    (rs : List (WF n)) (j : Nat) (used : Bool) (hRS : ∀ f∈rs,CW f) :
    CB (fun w x=>checkCore (evRaw w x) (choice w x) (records w x) (out w x) processor
       (rs.map (fun f=>f w x)) j used) := by
  induction processor generalizing rs j used with
  | mk p ch ih =>
    rcases p with (asg|guard|address|wr)
    · have hregs := cb_fin_all (fun i : Register r => fun w (x : Bits (n w)) =>
          registerAt r w (out w x).1 i == (ev rs (asg.1 i) w x).1)
          (fun i=>cw_eq (ho i) (cc_word (he rs hRS _)))
      have hsign := cb_eq (cc_flag (he rs hRS asg.2)) hs
      have hh := cb_and (cb_and (cb_eq (cb_const (fun _=>used)) hcf) (hr.lengthEq j)) (cb_and hregs hsign)
      convert hh using 1
      funext w x
      simp [checkCore,WType.elim,finishOK,hev,beq_iff_eq]
    · have hguard := cc_flag (he rs hRS guard)
      have hh := cb_mux hguard (ih true rs j used hRS) (ih false rs j used hRS)
      simpa only [checkCore,WType.elim,hev] using hh
    · have hnext : ∀ f∈rs++[((fun w (x : Bits (n w))=>oldAt (records w x) j) : WF n)],CW f := by
        intro f hf; simp only [List.mem_append,List.mem_singleton] at hf
        rcases hf with hf|rfl
        · exact hRS _ hf
        · exact hr.old j
      have hh := cb_and (cb_and (cb_const (fun _=>decide (j<slots a))) (access_none_cheap hr j (cc_word (he rs hRS address))))
        (ih () _ (j+1) used hnext)
      convert hh using 1
      funext w x
      simp only [checkCore,WType.elim,hev,List.map_append,List.map_cons,List.map_nil]
    · cases wr with
      | none =>
        let gv : WF n := fun w x=>(choice w x).getD 0
        have hnext : ∀ f∈List.append rs [gv],CW f := by
          intro f hf
          change f ∈ rs++[gv] at hf
          simp only [List.mem_append,List.mem_singleton] at hf
          rcases hf with hf|rfl
          · exact hRS _ hf
          · exact hcv
        have hh := cb_and (cb_and (cb_const (fun _=> !used)) hcf) (ih () _ j true hnext)
        convert hh using 1
        funext w x
        simp only [checkCore,WType.elim]
        have hmap : List.map (fun f : WF n=>f w x) (List.append rs [gv]) = List.append (rs.map (fun f=>f w x)) [gv w x] := by
          change List.map (fun f : WF n=>f w x) (rs++[gv]) = _
          simp only [List.map_append,List.map_cons,List.map_nil,gv]
          rfl
        rw [hmap]
        rfl
      | some aw =>
        rcases aw with ⟨address,word⟩
        have hnext : ∀ f∈rs++[fun _ _=>0],CW f := by
          intro f hf; simp only [List.mem_append,List.mem_singleton] at hf
          rcases hf with hf|rfl
          · exact hRS _ hf
          · exact cv_const (fun _=>0)
        have hh := cb_and (cb_and (cb_const (fun _=>decide (j<slots a)))
          (access_some_cheap hr j (cc_word (he rs hRS address)) (cc_word (he rs hRS word))))
          (ih () _ (j+1) used hnext)
        convert hh using 1
        funext w x
        simp only [checkCore,WType.elim,hev,List.map_append,List.map_cons,List.map_nil]

theorem evalAtCheap {n r a} (entry : CFG n r) (clock inst : WF n)
    (hreg : ∀ i : Register r,CW (fun w x=>registerAt r w (entry w x).1 i))
    (hs : CB (fun w x=>(entry w x).2)) (hc : CW clock) (hi : CW inst)
    (rs : List (WF n)) (hr : ∀ f∈rs,CW f) (e : Expr r a) :
    CC (fun w x=>evalAt r a w (entry w x) (clock w x) (inst w x) (rs.map (fun f=>f w x)) e) := by
  have h := evalList_cheap r a (inputFamilies r a (fun i w (x : Bits (n w))=>registerAt r w (entry w x).1 i)
      (fun w x=>(entry w x).2) clock inst rs) e (inputFamilies_cheap r a _ _ _ _ _ hreg hs hc hi hr)
  convert h using 1
  funext w x
  rw [inputFamilies_eval]
  rfl

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
variable {r a w : Nat}
def checkStepWord (processor : Proc r a) (haltExpr : Expr r a) (clock : Word w)
    (entry out : Configuration r w) (choice : Option (Word w)) (records : List (Event w)) : Bool :=
  !halted r a w haltExpr entry && accessOK records 0 (pc r w entry) none &&
    checkCore (fun rs=>evalAt r a w entry clock (oldAt records 0) rs)
      choice records out processor [] 1 false

def checkStep (processor : Proc r a) (haltExpr : Expr r a) (clock : Nat)
    (entry out : Configuration r w) (choice : Option (Word w)) (records : List (Event w)) : Bool :=
  !halted r a w haltExpr entry && accessOK records 0 (pc r w entry) none &&
    checkCore (fun rs=>evalAt r a w entry (BitVec.ofNat w clock) (oldAt records 0) rs)
      choice records out processor [] 1 false

theorem checkStep_spec (processor : Proc r a) (haltExpr : Expr r a) (clock : Nat)
    (entry out : Configuration r w) (choice : Option (Word w)) (records : List (Event w)) :
    checkStep processor haltExpr clock entry out choice records = true ↔
      chronologicalStep r a w processor haltExpr clock (entry,choice,out,records) := by
  unfold checkStep chronologicalStep
  rw [runInstruction_eq_core]
  by_cases h : halted r a w haltExpr entry = true
  · simp [h]
  · have hh : halted r a w haltExpr entry = false := Bool.eq_false_iff.mpr h
    simp only [hh,Bool.not_false,Bool.true_and,Bool.and_eq_true,Bool.false_eq_true,ite_false,accessOK_spec]
    let e : Event w := (pc r w entry,oldAt records 0,none)
    constructor
    · rintro ⟨he,hc⟩
      have ho : recordOracle records [] (pc r w entry) = oldAt records 0 := by
        change records[0]? = some e at he
        simp [recordOracle,he,e]
      rw [ho]
      have hp : [e] <+: records := by simpa using next_past (past:=[]) (List.nil_prefix) he
      exact (coreCheck_spec entry out _ _ choice records processor [] [e] false hp (by simp [slots])).mp hc
    · intro hrun
      let e' : Event w := (pc r w entry,recordOracle records [] (pc r w entry),none)
      have he' : runCore r a w entry (BitVec.ofNat w clock) e'.2.1 choice (recordOracle records) processor [] [e'] false = some (out,records) := hrun
      obtain ⟨⟨rest,hr⟩,_⟩ := runCore_prefix r a w entry _ _ choice _ processor [] [e'] false out records (by simp [slots]) he'
      have hget : records[0]? = some e' := by rw [hr]; rfl
      have ho : oldAt records 0 = e'.2.1 := by simp [oldAt,hget]
      have he : e'=e := by simp [e,e',ho]
      rw [he] at hget
      have hrun' : runCore r a w entry (BitVec.ofNat w clock) (oldAt records 0) choice (recordOracle records) processor [] [e] false = some (out,records) := by
        change runCore r a w entry (BitVec.ofNat w clock) e.2.1 choice (recordOracle records) processor [] [e] false = _
        simpa only [he] using he'
      have hp : [e] <+: records := by simpa using next_past (past:=[]) (List.nil_prefix) hget
      exact ⟨hget,(coreCheck_spec entry out _ _ choice records processor [] [e] false hp (by simp [slots])).mpr hrun'⟩

theorem stepCheap {n r a} (processor : Proc r a) (haltExpr : Expr r a) (clock : Nat)
    (entry out : CFG n r) (choice : OF n) (records : RF n)
    (hi : ∀ i : Register r,CW (fun w x=>registerAt r w (entry w x).1 i))
    (his : CB (fun w x=>(entry w x).2))
    (ho : ∀ i : Register r,CW (fun w x=>registerAt r w (out w x).1 i))
    (hos : CB (fun w x=>(out w x).2))
    (hchoice : CB (fun w x=>(choice w x).isSome))
    (hvalue : CW (fun w (x : Bits (n w))=>(choice w x).getD 0))
    (hr : RecordCheap records) :
    CB (fun w x=>checkStep processor haltExpr clock (entry w x) (out w x) (choice w x) (records w x)) := by
  let ev : List (WF n)       →       Expr r a       →       CF n := fun rs e w x=>
    evalAt r a w (entry w x) (BitVec.ofNat w clock) (oldAt (records w x) 0) (rs.map (fun f=>f w x)) e
  have hev : ∀ rs,(∀ f∈rs,CW f)       →       ∀ e,CC (ev rs e) :=
    fun rs hs e=>evalAtCheap entry _ _ hi his (cv_const _) (hr.old 0) rs hs e
  have hhalt := cc_flag (evalAtCheap entry (fun _ _=>0) (fun _ _=>0) hi his (cv_const _) (cv_const _) []
    (by simp) haltExpr)
  have hpc : CW (fun w x=>pc r w (entry w x)) := by
    simpa only [pc,registerAt,Fin.val_zero,Nat.zero_mul] using hi 0
  have hcore := coreCheap processor ev choice records out hev hchoice hvalue hr ho hos
      (fun w x=>evalAt r a w (entry w x) (BitVec.ofNat w clock) (oldAt (records w x) 0))
      (fun _ _ _ _=>rfl) [] 1 false (by simp)
  exact cb_and (cb_and (cb_not hhalt) (access_none_cheap hr 0 hpc)) hcore

theorem stepCheapWord {n r a} (processor : Proc r a) (haltExpr : Expr r a) (clock : WF n) (hclock : CW clock)
    (entry out : CFG n r) (choice : OF n) (records : RF n)
    (hi : ∀ i : Register r,CW (fun w x=>registerAt r w (entry w x).1 i))
    (his : CB (fun w x=>(entry w x).2))
    (ho : ∀ i : Register r,CW (fun w x=>registerAt r w (out w x).1 i))
    (hos : CB (fun w x=>(out w x).2))
    (hchoice : CB (fun w x=>(choice w x).isSome))
    (hvalue : CW (fun w (x : Bits (n w))=>(choice w x).getD 0))
    (hr : RecordCheap records) :
    CB (fun w x=>checkStepWord processor haltExpr (clock w x) (entry w x) (out w x) (choice w x) (records w x)) := by
  let ev : List (WF n)       →       Expr r a       →       CF n := fun rs e w x=>
    evalAt r a w (entry w x) (clock w x) (oldAt (records w x) 0) (rs.map (fun f=>f w x)) e
  have hev : ∀ rs,(∀ f∈rs,CW f)       →       ∀ e,CC (ev rs e) :=
    fun rs hs e=>evalAtCheap entry _ _ hi his hclock (hr.old 0) rs hs e
  have hhalt := cc_flag (evalAtCheap entry (fun _ _=>0) (fun _ _=>0) hi his (cv_const _) (cv_const _) []
    (by simp) haltExpr)
  have hpc : CW (fun w x=>pc r w (entry w x)) := by
    simpa only [pc,registerAt,Fin.val_zero,Nat.zero_mul] using hi 0
  have hcore := coreCheap processor ev choice records out hev hchoice hvalue hr ho hos
      (fun w x=>evalAt r a w (entry w x) (clock w x) (oldAt (records w x) 0))
      (fun _ _ _ _=>rfl) [] 1 false (by simp)
  exact cb_and (cb_and (cb_not hhalt) (access_none_cheap hr 0 hpc)) hcore

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem cb_or {n} {f g : BF n} (hf : CB f) (hg : CB g) : CB (fun w x=>f w x || g w x) := by
  obtain ⟨A,hA⟩:=hf; obtain ⟨B,hB⟩:=hg
  refine ⟨A+B+1,fun w=>realizes_mono (realizes_or (hA w) (hB w)) ?_⟩
  simp only [Nat.add_mul]; have := budget_ge w; omega

theorem cw_mux {n} {s : BF n} {f g : WF n} (hs : CB s) (hf : CW f) (hg : CW g) :
    CW (fun w x=> if s w x then f w x else g w x) := by
  obtain ⟨A,hA⟩:=hs; obtain ⟨B,hB⟩:=hf; obtain ⟨C,hC⟩:=hg
  refine ⟨A+B+C+3,fun w=>?_⟩
  let si : Fin ((1+w)+w) := (((0 : Fin 1).castAdd w).castAdd w)
  let fi (i : Fin w) : Fin ((1+w)+w) := (Fin.natAdd 1 i).castAdd w
  let gi (i : Fin w) : Fin ((1+w)+w) := Fin.natAdd (1+w) i
  have hp := realizes_parallel (realizes_parallel (hA w) (hB w)) (hC w)
  have hm : realizes (fun (x : Bits ((1+w)+w))=> fun i : Fin w=> if x si then x (fi i) else x (gi i)) (3*w) := by
    apply realizes_mono (realizes_fan _ 3 (fun i=>realizes_applyMux (realizes_input (fun _=>si)) (realizes_input (fun _=>fi i)) (realizes_input (fun _=>gi i)))) (by omega)
  have hh := realizes_comp hp hm
  have he : (fun x : Bits (n w) => fun i : Fin w =>
      if (Fin.append (Fin.append (fun _ : Fin 1=>s w x) (wordBits (f w x))) (wordBits (g w x))) si
      then (Fin.append (Fin.append (fun _ : Fin 1=>s w x) (wordBits (f w x))) (wordBits (g w x))) (fi i)
      else (Fin.append (Fin.append (fun _ : Fin 1=>s w x) (wordBits (f w x))) (wordBits (g w x))) (gi i)) =
      (fun x=>wordBits (if s w x then f w x else g w x)) := by
    funext x i
    let b : Fin 1  →  Bool := fun _=>s w x
    let u : Fin w  →  Bool := wordBits (f w x)
    let v : Fin w  →  Bool := wordBits (g w x)
    change (if (Fin.append (Fin.append b u) v) si then (Fin.append (Fin.append b u) v) (fi i) else
       (Fin.append (Fin.append b u) v) (gi i)) = _
    have hb : (Fin.append (Fin.append b u) v) si = s w x :=
      (Fin.append_left (Fin.append b u) v (Fin.castAdd w 0)).trans (Fin.append_left b u 0)
    have hu : (Fin.append (Fin.append b u) v) (fi i) = u i :=
      (Fin.append_left (Fin.append b u) v (Fin.natAdd 1 i)).trans (Fin.append_right b u i)
    have hv : (Fin.append (Fin.append b u) v) (gi i) = v i :=
      Fin.append_right (Fin.append b u) v i
    rw [hb,hu,hv]
    dsimp [u,v]
    cases s w x <;> rfl
  rw [he] at hh
  apply realizes_mono hh
  simp only [Nat.add_mul]; have := budget_ge w; omega

abbrev EF (n : Nat       →       Nat) := ∀ w, Bits (n w)      →      Event w
structure EventCheap {n} (e : EF n) : Prop where
  addr : CW (fun w x=>(e w x).1)
  old : CW (fun w x=>(e w x).2.1)
  write : CB (fun w x=>(e w x).2.2.isSome)
  value : CW (fun w x=>(e w x).2.2.getD 0)

theorem recordCheap_nil {n} : RecordCheap (n:=n) (fun _ _=>[]) := by
  constructor <;> intro j
  · exact cb_const (fun _=>false)
  · exact cv_const (fun _=>0)
  · exact cv_const (fun _=>0)
  · exact cb_const (fun _=>false)
  · exact cv_const (fun _=>0)
  · exact cb_const (fun _=>j==0)

theorem recordCheap_prepend {n} {flag : BF n} {event : EF n} {rest : RF n}
    (hf : CB flag) (he : EventCheap event) (hr : RecordCheap rest) :
    RecordCheap (fun w x => if flag w x then event w x :: rest w x else []) := by
  constructor
  · intro j
    cases j with
    | zero =>
      convert hf using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cb_and hf (hr.active j) using 1
      funext w x; cases flag w x <;> rfl
  · intro j
    cases j with
    | zero =>
      convert cw_mux hf he.addr (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cw_mux hf (hr.address j) (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
  · intro j
    cases j with
    | zero =>
      convert cw_mux hf he.old (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cw_mux hf (hr.old j) (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
  · intro j
    cases j with
    | zero =>
      convert cb_and hf he.write using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cb_and hf (hr.write j) using 1
      funext w x; cases flag w x <;> rfl
  · intro j
    cases j with
    | zero =>
      convert cw_mux hf he.value (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cw_mux hf (hr.value j) (cv_const (fun _=>0)) using 1
      funext w x; cases flag w x <;> rfl
  · intro j
    cases j with
    | zero =>
      convert cb_not hf using 1
      funext w x; cases flag w x <;> rfl
    | succ j =>
      convert cb_and hf (hr.lengthEq j) using 1
      funext w x; cases flag w x <;> simp [Nat.beq_eq]

def decodePrefix {n} : List (BF n × EF n)       →       RF n
  | [] => fun _ _=>[]
  | (f,e)::rest => fun w x=> if f w x then e w x :: decodePrefix rest w x else []

theorem decodePrefix_cheap {n} (fs : List (BF n × EF n))
    (h : ∀ f∈fs,CB f.1 ∧ EventCheap f.2) : RecordCheap (decodePrefix fs) := by
  induction fs with
  | nil => exact recordCheap_nil
  | cons f fs ih =>
    exact recordCheap_prepend (h f (by simp)).1 (h f (by simp)).2 (ih (fun f hf=>h f (by simp [hf])))

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem cv_pack {n : Nat      →      Nat} :
    CV (m:=n) (fun w (x : Bits (n w))=>SignedTraceCircuit.pack x) := by
  refine ⟨0,fun w=>?_⟩
  have h := realizes_input (fun i : Fin (n w)=>i)
  have he : (fun x : Bits (n w)=>wordBits (SignedTraceCircuit.pack x)) = (fun x=>x) := by funext x i; exact pack_bit _ _
  change realizes (fun x => wordBits (SignedTraceCircuit.pack x)) _
  rw [he]
  simpa only [Nat.zero_mul] using h

theorem cv_slice {n m k : Nat      →      Nat} {f : VF n m} (hf : CV f) (start : Nat      →      Nat) :
    CV (m:=k) (fun w x=>(f w x).extractLsb' (start w) (k w)) := by
  obtain ⟨A,hA⟩:=hf
  refine ⟨A,fun w=>?_⟩
  have h : realizes (fun (x : Bits (m w)) (i : Fin (k w)) =>
      (SignedTraceCircuit.pack x).getLsbD (start w+i.val)) 0 := by
    simpa only [Nat.mul_zero] using (realizes_fan _ 0 (fun i=>by
      by_cases hi : start w+i.val < m w
      · have hh := realizes_input (fun _ : Fin 1=> (⟨start w+i.val,hi⟩ : Fin (m w)))
        have he : (fun (x : Bits (m w)) (_ : Fin 1)=>(SignedTraceCircuit.pack x).getLsbD (start w+i.val)) =
            fun x _=>x ⟨start w+i.val,hi⟩ := by funext x j; exact pack_bit x (⟨start w+i.val,hi⟩ : Fin (m w))
        rwa [he]
      · have he : (fun (x : Bits (m w)) (_ : Fin 1)=>(SignedTraceCircuit.pack x).getLsbD (start w+i.val)) = fun _ _=>false := by
          funext x j; exact BitVec.getLsbD_of_ge _ _ (by omega)
        rw [he]; exact realizes_const _))
  have hh := realizes_comp (hA w) h
  have he : (fun x : Bits (n w) => fun i : Fin (k w) => (SignedTraceCircuit.pack (wordBits (f w x))).getLsbD (start w+i.val)) =
    (fun x=>wordBits ((f w x).extractLsb' (start w) (k w))) := by
    funext x i
    unfold wordBits
    rw [pack_inverse]
    simp only [wordBits,BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,Nat.add_comm]
  rw [he] at hh
  simpa only [Nat.add_zero] using hh

theorem cv_bit {n m : Nat      →      Nat} {f : VF n m} (hf : CV f) (idx : Nat      →      Nat) :
    CB (fun w x => (f w x).getLsbD (idx w)) := by
  obtain ⟨A,hA⟩:=hf
  exact ⟨A,fun w=>SignedTraceExtra.wordBit (hA w) (idx w)⟩

def decodeEvent {w tw : Nat} (a : BitVec (2+3*w+tw)) : Event w :=
  (a.extractLsb' 2 w, a.extractLsb' (2+w+tw) w,
    if a.getLsbD 1 then some (a.extractLsb' (2+2*w+tw) w) else none)

theorem decodeEvent_cheap {n : Nat      →      Nat} (tw : Nat      →      Nat)
    (rec : VF n (fun w=>2+3*w+tw w)) (hr : CV rec) :
    EventCheap (fun w x=>decodeEvent (tw:=tw w) (rec w x)) := by
  have hflag := cv_bit hr (fun _=>1)
  have hv := cv_slice (k:=id) hr (fun w=>2+2*w+tw w)
  constructor
  · exact cv_slice hr (fun _=>2)
  · exact cv_slice hr (fun w=>2+w+tw w)
  · convert hflag using 1
    funext w x
    unfold decodeEvent
    cases (rec w x).getLsbD 1 <;> rfl
  · convert cw_mux hflag hv (cv_const (fun _=>0)) using 1
    funext w x
    unfold decodeEvent
    cases (rec w x).getLsbD 1 <;> rfl

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
abbrev rawWidth (r a w tw : Nat) := 4+w+2*stateWidth r w+slots a*(2+3*w+tw)
def rowEntry (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) : Configuration r w :=
  (row.extractLsb' (4+w) (stateWidth r w),row.getLsbD (2+w))
def rowExit (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) : Configuration r w :=
  (row.extractLsb' (4+w+stateWidth r w) (stateWidth r w),row.getLsbD (3+w))
def rowChoice (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) : Option (Word w) :=
  if row.getLsbD 1 then some (row.extractLsb' 2 w) else none
def rowAccess (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (i : Fin (slots a)) : BitVec (2+3*w+tw) :=
  row.extractLsb' (4+w+2*stateWidth r w+i.val*(2+3*w+tw)) (2+3*w+tw)

def rowRecords (r a : Nat) (tw : Nat     →     Nat) (w : Nat) (row : BitVec (rawWidth r a w (tw w))) : List (Event w) :=
  decodePrefix (List.ofFn (fun i : Fin (slots a) =>
    ((fun w (x : Bits (rawWidth r a w (tw w))) => (rowAccess r a w (tw w) (SignedTraceCircuit.pack x) i).getLsbD 0),
    (fun w (x : Bits (rawWidth r a w (tw w))) => decodeEvent (rowAccess r a w (tw w) (SignedTraceCircuit.pack x) i)))))
    w (wordBits row)

theorem rawRowRecords_cheap (r a : Nat) (tw : Nat     →     Nat) :
    RecordCheap (fun w (x : Bits (rawWidth r a w (tw w)))=>rowRecords r a tw w (SignedTraceCircuit.pack x)) := by
  have hp := cv_pack (n:=fun w=>rawWidth r a w (tw w))
  have hac (i : Fin (slots a)) : CV (m:=fun w=>2+3*w+tw w)
      (fun w (x : Bits (rawWidth r a w (tw w)))=>rowAccess r a w (tw w) (SignedTraceCircuit.pack x) i) :=
    cv_slice hp (fun w=>4+w+2*stateWidth r w+i.val*(2+3*w+tw w))
  have hd := decodePrefix_cheap (List.ofFn (fun i : Fin (slots a) =>
    ((fun w (x : Bits (rawWidth r a w (tw w))) => (rowAccess r a w (tw w) (SignedTraceCircuit.pack x) i).getLsbD 0),
    (fun w (x : Bits (rawWidth r a w (tw w))) => decodeEvent (rowAccess r a w (tw w) (SignedTraceCircuit.pack x) i)))))
    (by intro f hf; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf
        exact ⟨cv_bit (hac i) (fun _=>0),decodeEvent_cheap tw _ (hac i)⟩)
  have he : (fun w (x : Bits (rawWidth r a w (tw w)))=>wordBits (SignedTraceCircuit.pack x)) = fun _ x=>x := by
    funext w x i; exact pack_bit _ _
  have hpack (w : Nat) (x : Bits (rawWidth r a w (tw w))) : wordBits (SignedTraceCircuit.pack x) = x := congrFun (congrFun he w) x
  simpa only [rowRecords,hpack] using hd

theorem rawRowStep_cheap (r a : Nat) (tw : Nat     →     Nat) (processor : Proc r a)
    (haltExpr : Expr r a) (clock : Nat) :
    CB (fun w (x : Bits (rawWidth r a w (tw w)))=>
      checkStep processor haltExpr clock
        (rowEntry r a w (tw w) (SignedTraceCircuit.pack x))
        (rowExit r a w (tw w) (SignedTraceCircuit.pack x))
        (rowChoice r a w (tw w) (SignedTraceCircuit.pack x))
        (rowRecords r a tw w (SignedTraceCircuit.pack x))) := by
  have hp := cv_pack (n:=fun w=>rawWidth r a w (tw w))
  have hein : CV (m:=fun w=>stateWidth r w) (fun w (x : Bits (rawWidth r a w (tw w)))=>
    (rowEntry r a w (tw w) (SignedTraceCircuit.pack x)).1) :=
      cv_slice hp (fun w=>4+w)
  have hex : CV (m:=fun w=>stateWidth r w) (fun w (x : Bits (rawWidth r a w (tw w)))=>
    (rowExit r a w (tw w) (SignedTraceCircuit.pack x)).1) :=
      cv_slice hp (fun w=>4+w+stateWidth r w)
  have hchoice := cv_bit hp (fun _=>1)
  have hcv := cv_slice (k:=id) hp (fun _=>2)
  apply stepCheap processor haltExpr clock _ _ _ _
  · intro i; exact cv_slice hein (fun w=>i.val*w)
  · exact cv_bit hp (fun w=>2+w)
  · intro i; exact cv_slice hex (fun w=>i.val*w)
  · exact cv_bit hp (fun w=>3+w)
  · convert hchoice using 1
    funext w x
    unfold rowChoice
    cases (SignedTraceCircuit.pack x).getLsbD 1 <;> rfl
  · convert cw_mux hchoice hcv (cv_const (fun _=>0)) using 1
    funext w x
    unfold rowChoice
    cases (SignedTraceCircuit.pack x).getLsbD 1 <;> rfl
  · exact rawRowRecords_cheap r a tw

end TaggedRow
namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem decodePrefix_eq_filterMap {n} (fs : List (BF n × EF n)) (w : Nat) (x : Bits (n w))
    (hp : ∀ (pre post : List (BF n × EF n)) (f : BF n × EF n),
      fs = pre++f::post    →    f.1 w x = false    →    ∀ g∈post,g.1 w x=false) :
    decodePrefix fs w x = fs.filterMap (fun f=>if f.1 w x then some (f.2 w x) else none) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases hf : f.1 w x = true
    · simp only [decodePrefix,hf,ite_true,List.filterMap_cons]
      congr 1
      apply ih
      intro pre post g he hg
      exact hp (f::pre) post g (by simp [he]) hg
    · have hf' := Bool.eq_false_iff.mpr hf
      simp only [decodePrefix,hf',Bool.false_eq_true,ite_false,List.filterMap_cons]
      have hall : ∀ g∈fs,g.1 w x=false := hp [] fs f rfl hf'
      symm
      apply List.filterMap_eq_nil_iff.mpr
      intro y hy
      simp [hall y hy]
end TaggedRow
namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem haltedCheap {n r a} (entry : CFG n r) (haltExpr : Expr r a)
    (hreg : ∀ i : Register r,CW (fun w x=>registerAt r w (entry w x).1 i))
    (hs : CB (fun w x=>(entry w x).2)) :
    CB (fun w x=>halted r a w haltExpr (entry w x)) :=
  cc_flag (evalAtCheap entry (fun _ _=>0) (fun _ _=>0) hreg hs (cv_const _) (cv_const _) [] (by simp) haltExpr)

theorem acceptedCheap {n r a} (entry : CFG n r) (haltExpr acceptExpr : Expr r a)
    (hreg : ∀ i : Register r,CW (fun w x=>registerAt r w (entry w x).1 i))
    (hs : CB (fun w x=>(entry w x).2)) :
    CB (fun w x=>accepted r a w haltExpr acceptExpr (entry w x)) :=
  cb_and (haltedCheap entry haltExpr hreg hs) (haltedCheap entry acceptExpr hreg hs)

theorem resetDefaultCheap {n r a} (resetExpr : Expr r a) :
    CW (n:=n) (fun w (_ : Bits (n w))=> (evaluate r a w [] resetExpr).1) := cv_const _

theorem register_ext {r w} {s t : State r w}
    (h : ∀ i : Register r,registerAt r w s i = registerAt r w t i) : s=t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := by
    by_contra! hh
    have hw0 : w = 0 := by omega
    simp [stateWidth,hw0] at hi
  let j : Register r := ⟨i/w,(Nat.div_lt_iff_lt_mul hw).mpr hi⟩
  have hi' : i%w < w := Nat.mod_lt _ hw
  have he := congrArg (fun x : Word w=> x.getLsbD (i%w)) (h j)
  simpa only [registerAt,BitVec.getLsbD_extractLsb',hi',decide_true,Bool.true_and,j,show i/w*w+i%w=i by rw [Nat.mul_comm (i/w),Nat.add_comm,Nat.mod_add_div]] using he

theorem configEqCheap {n r} (s t : CFG n r)
    (h1 : ∀ i : Register r,CW (fun w x=>registerAt r w (s w x).1 i))
    (h2 : ∀ i : Register r,CW (fun w x=>registerAt r w (t w x).1 i))
    (hs : CB (fun w x=>(s w x).2)) (ht : CB (fun w x=>(t w x).2)) :
    CB (fun w x=> (s w x)==(t w x)) := by
  have hh := cb_and (cb_fin_all (fun i : Register r=>fun w (x : Bits (n w))=>registerAt r w (s w x).1 i == registerAt r w (t w x).1 i)
    (fun i=>cw_eq (h1 i) (h2 i))) (cb_eq hs ht)
  convert hh using 1
  funext w x
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    rw [h]
    exact ⟨fun _=>rfl,rfl⟩
  · rintro ⟨h1,h2⟩
    exact Prod.ext (register_ext h1) h2

end TaggedRow

namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
-- A fixed row predicate independent of physical serial widths; the clock is an
-- ordinary input pin bundle. This one exact circuit family can be reused at
-- every row by connecting the actual word clock to constants, and deleting
-- the time fields by wire selection before entering the checker.
abbrev localInputWidth (r a w : Nat) := rawWidth r a w 0 + w
def canonicalLocalRow (r a w : Nat) (x : Bits (localInputWidth r a w)) :
    BitVec (rawWidth r a w 0) := (SignedTraceCircuit.pack x).extractLsb' 0 (rawWidth r a w 0)
def canonicalClock (r a w : Nat) (x : Bits (localInputWidth r a w)) : Word w :=
    (SignedTraceCircuit.pack x).extractLsb' (rawWidth r a w 0) w

theorem rawRowRecordsCheapOf {n : Nat  →  Nat} (r a : Nat) (tw : Nat  →  Nat)
    (row : VF n (fun w=>rawWidth r a w (tw w))) (hr : CV row) :
    RecordCheap (fun w x=>rowRecords r a tw w (row w x)) := by
  let f (i : Fin (slots a)) := fun w (x : Bits (n w))=>rowAccess r a w (tw w) (row w x) i
  have hac (i : Fin (slots a)) : CV (m:=fun w=>2+3*w+tw w) (f i) :=
    cv_slice hr (fun w=>4+w+2*stateWidth r w+i.val*(2+3*w+tw w))
  let fs : List (BF n × EF n) := List.ofFn (fun i : Fin (slots a) =>
    ((fun w x=>(f i w x).getLsbD 0),(fun w x=>decodeEvent (f i w x))))
  have h := decodePrefix_cheap fs (by
    intro g hg
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
    exact ⟨cv_bit (hac i) (fun _=>0),decodeEvent_cheap tw _ (hac i)⟩)
  have hsem : (fun w (x : Bits (n w))=>rowRecords r a tw w (row w x)) = decodePrefix fs := by
    funext w x
    unfold rowRecords fs
    have hpack : SignedTraceCircuit.pack (wordBits (row w x)) = row w x := pack_inverse _
    -- Map the two fixed lists at the chosen input. Prefix decode only depends
    -- on their evaluated flag/event pairs.
    have eq_eval {n1 n2 : Nat → Nat} (g1 : List (BF n1 × EF n1)) (g2 : List (BF n2 × EF n2))
        (x1 : Bits (n1 w)) (x2 : Bits (n2 w))
        (he : g1.map (fun t=>(t.1 w x1,t.2 w x1)) = g2.map (fun t=>(t.1 w x2,t.2 w x2))) :
        decodePrefix g1 w x1 = decodePrefix g2 w x2 := by
      induction g1 generalizing g2 with
      | nil => cases g2 <;> simp_all [decodePrefix]
      | cons g g1 ih =>
        cases g2 with
        | nil => simp at he
        | cons t g2 =>
          simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
          simp only [decodePrefix,he.1.1,he.1.2,ih _ he.2]
    apply eq_eval
    rw [List.map_ofFn,List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_def,hpack,f]
  rwa [hsem]

theorem canonicalRowStep_cheap (r a : Nat) (processor : Proc r a) (haltExpr : Expr r a) :
    CB (fun w (x : Bits (localInputWidth r a w))=>
      checkStepWord processor haltExpr (canonicalClock r a w x)
        (rowEntry r a w 0 (canonicalLocalRow r a w x))
        (rowExit r a w 0 (canonicalLocalRow r a w x))
        (rowChoice r a w 0 (canonicalLocalRow r a w x))
        (rowRecords r a (fun _=>0) w (canonicalLocalRow r a w x))) := by
  have hp := cv_pack (n:=localInputWidth r a)
  have hrow : CV (m:=fun w=>rawWidth r a w 0) (canonicalLocalRow r a) := cv_slice hp (fun _=>0)
  have hclock : CW (canonicalClock r a) := cv_slice hp (fun w=>rawWidth r a w 0)
  have hein : CV (m:=fun w=>stateWidth r w) (fun w (x : Bits (localInputWidth r a w))=>
    (rowEntry r a w 0 (canonicalLocalRow r a w x)).1) := cv_slice hrow (fun w=>4+w)
  have hex : CV (m:=fun w=>stateWidth r w) (fun w (x : Bits (localInputWidth r a w))=>
    (rowExit r a w 0 (canonicalLocalRow r a w x)).1) := cv_slice hrow (fun w=>4+w+stateWidth r w)
  have hchoice := cv_bit hrow (fun _=>1)
  have hcv := cv_slice (k:=id) hrow (fun _=>2)
  apply stepCheapWord processor haltExpr _ hclock _ _ _ _
  · intro i; exact cv_slice hein (fun w=>i.val*w)
  · exact cv_bit hrow (fun w=>2+w)
  · intro i; exact cv_slice hex (fun w=>i.val*w)
  · exact cv_bit hrow (fun w=>3+w)
  · convert hchoice using 1
    funext w x
    unfold rowChoice
    cases (canonicalLocalRow r a w x).getLsbD 1 <;> rfl
  · convert cw_mux hchoice hcv (cv_const (fun _=>0)) using 1
    funext w x
    unfold rowChoice
    cases (canonicalLocalRow r a w x).getLsbD 1 <;> rfl
  · exact rawRowRecordsCheapOf r a (fun _=>0) _ hrow

end TaggedRow
namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
abbrev headWidth (r w : Nat) := 4+w+2*stateWidth r w
def erasedIndex (r w tw : Nat) (i : Nat) : Nat :=
  if i < headWidth r w then i else
    headWidth r w + ((i-headWidth r w)/(2+3*w))*(2+3*w+tw) +
      (if (i-headWidth r w)%(2+3*w) < 2+w then (i-headWidth r w)%(2+3*w)
        else (i-headWidth r w)%(2+3*w)+tw)

def eraseTime (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) : BitVec (rawWidth r a w 0) :=
  SignedTraceCircuit.pack (fun i => row.getLsbD (erasedIndex r w tw i.val))

theorem eraseTime_header (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (i : Nat)
    (hi : i < headWidth r w) :
    (eraseTime r a w tw row).getLsbD i = row.getLsbD i := by
  have hlt : i < rawWidth r a w 0 := by unfold rawWidth headWidth at *; omega
  exact (pack_bit _ (⟨i,hlt⟩ : Fin (rawWidth r a w 0))).trans (by simp [erasedIndex,hi])

theorem eraseTime_slot (r a w tw : Nat) (row : BitVec (rawWidth r a w tw))
    (j : Fin (slots a)) (k : Nat) (hk : k < 2+3*w) :
    (eraseTime r a w tw row).getLsbD (headWidth r w+j.val*(2+3*w)+k) =
      row.getLsbD (headWidth r w+j.val*(2+3*w+tw)+(if k < 2+w then k else k+tw)) := by
  have hi : headWidth r w+j.val*(2+3*w)+k < rawWidth r a w 0 := by
    have h := Nat.mul_le_mul_right (2+3*w) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at h
    simp only [rawWidth,headWidth,Nat.add_zero] at *
    omega
  rw [show (eraseTime r a w tw row).getLsbD (headWidth r w+j.val*(2+3*w)+k) =
    row.getLsbD (erasedIndex r w tw (headWidth r w+j.val*(2+3*w)+k)) from pack_bit _ ⟨_,hi⟩]
  unfold erasedIndex
  simp only [show ¬ headWidth r w+j.val*(2+3*w)+k < headWidth r w by omega,ite_false,
    show headWidth r w+j.val*(2+3*w)+k-headWidth r w=j.val*(2+3*w)+k by omega]
  have hd : (j.val*(2+3*w)+k)/(2+3*w)=j.val := by
    rw [Nat.mul_comm j.val (2+3*w),Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk,Nat.zero_add]
  have hm : (j.val*(2+3*w)+k)%(2+3*w)=k := by rw [Nat.mul_comm j.val (2+3*w),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  rw [hd,hm]

end TaggedRow
namespace TaggedRow
theorem erasedIndex_lt (r a w tw : Nat) (i : Fin (rawWidth r a w 0)) :
    erasedIndex r w tw i.val < rawWidth r a w tw := by
  unfold erasedIndex
  split
  · rename_i h
    unfold rawWidth headWidth at *
    omega
  · rename_i h
    let q := (i.val-headWidth r w)/(2+3*w)
    let k := (i.val-headWidth r w)%(2+3*w)
    have hi := i.isLt
    have hj : q < TaggedChrono.slots a := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2+3*w)).mpr
      unfold rawWidth headWidth at *
      simp only [Nat.add_zero] at hi
      omega
    have hk : k < 2+3*w := Nat.mod_lt _ (by omega)
    have hb := Nat.mul_le_mul_right (2+3*w+tw) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hb
    change headWidth r w+ q*(2+3*w+tw)+(if k < 2+w then k else k+tw) < rawWidth r a w tw
    unfold rawWidth headWidth at *
    split <;> omega
end TaggedRow
namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem eraseTime_head_slice (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (start len : Nat)
    (h : start+len ≤ headWidth r w) :
    (eraseTime r a w tw row).extractLsb' start len = row.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  apply eraseTime_header
  omega

theorem eraseTime_entry (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) :
    rowEntry r a w 0 (eraseTime r a w tw row) = rowEntry r a w tw row := by
  apply Prod.ext
  · exact eraseTime_head_slice r a w tw row _ _ (by unfold headWidth; omega)
  · exact eraseTime_header r a w tw row _ (by unfold headWidth; omega)

theorem eraseTime_exit (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) :
    rowExit r a w 0 (eraseTime r a w tw row) = rowExit r a w tw row := by
  apply Prod.ext
  · exact eraseTime_head_slice r a w tw row _ _ (by unfold headWidth; omega)
  · exact eraseTime_header r a w tw row _ (by unfold headWidth; omega)

theorem eraseTime_choice (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) :
    rowChoice r a w 0 (eraseTime r a w tw row) = rowChoice r a w tw row := by
  unfold rowChoice
  rw [eraseTime_header r a w tw row 1 (by unfold headWidth; omega)]
  rw [eraseTime_head_slice r a w tw row 2 w (by unfold headWidth; omega)]

theorem eraseTime_access_active (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (j : Fin (slots a)) :
    (rowAccess r a w 0 (eraseTime r a w tw row) j).getLsbD 0 = (rowAccess r a w tw row j).getLsbD 0 := by
  unfold rowAccess
  simp only [Nat.add_zero,BitVec.getLsbD_extractLsb',show 0 < 2+3*w by omega,show 0 < 2+3*w+tw by omega,
    decide_true,Bool.true_and]
  simpa only [headWidth,Nat.add_zero,show 0 < 2+w by omega,ite_true] using eraseTime_slot r a w tw row j 0 (by omega)

theorem eraseTime_access_write (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (j : Fin (slots a)) :
    (rowAccess r a w 0 (eraseTime r a w tw row) j).getLsbD 1 = (rowAccess r a w tw row j).getLsbD 1 := by
  unfold rowAccess
  simp only [Nat.add_zero,BitVec.getLsbD_extractLsb',show 1 < 2+3*w by omega,show 1 < 2+3*w+tw by omega,decide_true,Bool.true_and]
  simpa only [headWidth,show 1 < 2+w by omega,ite_true,Nat.add_comm 1] using eraseTime_slot r a w tw row j 1 (by omega)

theorem eraseTime_slot_slice (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (j : Fin (slots a))
    (start len : Nat) (h : start+len ≤ 2+3*w) (hside : start+len ≤ 2+w ∨ 2+w ≤ start) :
    (rowAccess r a w 0 (eraseTime r a w tw row) j).extractLsb' start len =
    (rowAccess r a w tw row j).extractLsb' (if start < 2+w then start else start+tw) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : start+i < 2+3*w := by omega
  have hkt : (if start < 2+w then start else start+tw)+i < 2+3*w+tw := by split <;> omega
  simp only [rowAccess,Nat.add_zero,BitVec.getLsbD_extractLsb',hi,hk,hkt,decide_true,Bool.true_and]
  have hh := eraseTime_slot r a w tw row j (start+i) hk
  unfold headWidth at hh
  have hShift : (if start+i < 2+w then start+i else start+i+tw) =
      (if start < 2+w then start else start+tw)+i := by
    rcases hside with h|h
    · rw [if_pos (by omega),if_pos (by omega)]
    · rw [if_neg (by omega),if_neg (by omega)]; omega
  rw [hShift] at hh
  convert hh using 2 <;> omega

theorem eraseTime_decodeEvent (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) (j : Fin (slots a)) :
    decodeEvent (tw:=0) (rowAccess r a w 0 (eraseTime r a w tw row) j) =
    decodeEvent (tw:=tw) (rowAccess r a w tw row j) := by
  have ha := eraseTime_slot_slice r a w tw row j 2 w (by omega) (Or.inl (by omega))
  have ho := eraseTime_slot_slice r a w tw row j (2+w) w (by omega) (Or.inr (by omega))
  have hn := eraseTime_slot_slice r a w tw row j (2+2*w) w (by omega) (Or.inr (by omega))
  unfold decodeEvent
  rw [eraseTime_access_write,show (2+w+0)=2+w by omega,show (2+2*w+0)=2+2*w by omega]
  rw [ho,hn]
  simp only [show ¬ 2+w < 2+w by omega,show ¬ 2+2*w < 2+w by omega,ite_false]
  by_cases hw : 0 < w
  · simpa only [show 2 < 2+w by omega,ite_true] using congrArg (fun addr=> (addr, (rowAccess r a w tw row j).extractLsb' (2+w+tw) w,
      if (rowAccess r a w tw row j).getLsbD 1 then some ((rowAccess r a w tw row j).extractLsb' (2+2*w+tw) w) else none)) ha
  · have hz : w=0 := by omega
    subst w
    congr 1
    exact Subsingleton.elim _ _

end TaggedRow
namespace TaggedRow
open TaggedChrono SignedTraceCircuit SignedTraceAssembly
theorem prefix_eval_congr {n1 n2 : Nat → Nat} (g1 : List (BF n1 × EF n1)) (g2 : List (BF n2 × EF n2))
    (w : Nat) (x1 : Bits (n1 w)) (x2 : Bits (n2 w))
    (he : g1.map (fun t=>(t.1 w x1,t.2 w x1)) = g2.map (fun t=>(t.1 w x2,t.2 w x2))) :
    decodePrefix g1 w x1 = decodePrefix g2 w x2 := by
  induction g1 generalizing g2 with
  | nil => cases g2 <;> simp_all [decodePrefix]
  | cons g g1 ih =>
    cases g2 with
    | nil => simp at he
    | cons t g2 =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      simp only [decodePrefix,he.1.1,he.1.2,ih _ he.2]

theorem eraseTime_records (r a w tw : Nat) (row : BitVec (rawWidth r a w tw)) :
    rowRecords r a (fun _=>0) w (eraseTime r a w tw row) = rowRecords r a (fun _=>tw) w row := by
  unfold rowRecords
  apply prefix_eval_congr
  rw [List.map_ofFn,List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def]
  have h1 : SignedTraceCircuit.pack (wordBits (eraseTime r a w tw row))=eraseTime r a w tw row := pack_inverse _
  have h2 : SignedTraceCircuit.pack (wordBits row)=row := pack_inverse _
  rw [h1,h2,eraseTime_access_active,eraseTime_decodeEvent]

theorem eraseTime_checkStep (r a w tw : Nat) (processor : Proc r a) (haltExpr : Expr r a) (clock : Nat)
    (row : BitVec (rawWidth r a w tw)) :
    checkStep processor haltExpr clock
      (rowEntry r a w 0 (eraseTime r a w tw row))
      (rowExit r a w 0 (eraseTime r a w tw row))
      (rowChoice r a w 0 (eraseTime r a w tw row))
      (rowRecords r a (fun _=>0) w (eraseTime r a w tw row)) =
    checkStep processor haltExpr clock
      (rowEntry r a w tw row) (rowExit r a w tw row) (rowChoice r a w tw row)
      (rowRecords r a (fun _=>tw) w row) := by
  rw [eraseTime_entry,eraseTime_exit,eraseTime_choice,eraseTime_records]

theorem eraseTime_circuit (r a w tw : Nat) :
    realizes (fun x : Bits (rawWidth r a w tw) => wordBits (eraseTime r a w tw (SignedTraceCircuit.pack x))) 0 := by
  let pin (i : Fin (rawWidth r a w 0)) : Fin (rawWidth r a w tw) := ⟨erasedIndex r w tw i.val,erasedIndex_lt r a w tw i⟩
  have h := realizes_input pin
  have he : (fun x : Bits (rawWidth r a w tw)=>wordBits (eraseTime r a w tw (SignedTraceCircuit.pack x))) =
      fun x i=>x (pin i) := by
    funext x i
    change (SignedTraceCircuit.pack (fun j : Fin (rawWidth r a w 0)=>(SignedTraceCircuit.pack x).getLsbD (erasedIndex r w tw j.val))).getLsbD i.val = _
    rw [pack_bit]
    exact pack_bit x (pin i)
  rwa [he]
end TaggedRow

namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section
variable {g f M : Nat}

abbrev BlockId (net : Network (2^g) M) := Σ r : Fin (rounds net), Fin (calls net r)
abbrev CallId (net : Network (2^g) M) (f : Nat) := BlockId net × Fin f
abbrev Port (g : Nat) := Fin 3 × Fin (2^g) × Fin g
abbrev StageVar (net : Network (2^g) M) (f : Nat) :=
  Fin (rounds net+1) × Fin M × Fin f × Fin g
abbrev AddrVar (net : Network (2^g) M) := BlockId net × Fin (2^g) × Fin g
abbrev SortVar (net : Network (2^g) M) (f : Nat) := StageVar net f ⊕ AddrVar net

def stageBit (net : Network (2^g) M) (r : Fin (rounds net+1)) (i : Fin M)
    (k : Fin f) (b : Fin g) : SortVar net f := .inl (r,i,k,b)
def addrBit (net : Network (2^g) M) (c : BlockId net) (j : Fin (2^g)) (b : Fin g) :
    SortVar net f := .inr (c,j,b)

/- Logical tag input ports directly use the previous stage after its
   fixed wiring. Shared address variables are identical across fields;
   TaggedTensor expands these occurrences into distinct fanout leaves. -/
def portVar (net : Network (2^g) M) (c : CallId net f) (p : Port g) : SortVar net f :=
  let r := c.1.1
  let block := c.1.2
  let k := c.2
  let side := p.1
  let j := p.2.1
  let b := p.2.2
  if side.val=0 then stageBit net (Fin.castSucc r) (wiring net r (blocks net r (block,j))) k b
  else if side.val=1 then stageBit net (Fin.succ r) (blocks net r (block,j)) k b
  else addrBit net c.1 j b

def decode (net : Network (2^g) M) (x : SortVar net f → Bool) : Assignment net f g :=
  let stage := fun r i k => packBits (fun b => x (stageBit net r i k b))
  ⟨stage,fun r b =>
    ⟨fun j k => stage (Fin.succ r) (blocks net r (b,j)) k,
      fun j => packBits (fun k => x (addrBit net ⟨r,b⟩ j k))⟩⟩

def encode (net : Network (2^g) M) (a : Assignment net f g) : SortVar net f → Bool
  | .inl (r,i,k,b) => (a.stage r i k).getLsbD b.val
  | .inr (c,j,b) => (a.short c.1 c.2).addr j |>.getLsbD b.val

theorem encode_decode (net : Network (2^g) M) (x : SortVar net f → Bool) :
    encode net (decode net x) = x := by
  funext p
  rcases p with ⟨r,i,k,b⟩|⟨c,j,b⟩
  · exact packBits_get _ _ b.isLt
  · exact packBits_get _ _ b.isLt

theorem decode_encode {α : Type*} [LinearOrder α] (net : Network (2^g) M)
    (key : Record f g → α) (input : Fin M → Record f g)
    (a : Assignment net f g) (h : accepts net key input a) : decode net (encode net a) = a := by
  have hstage : (decode net (encode net a)).stage = a.stage := by
    funext r i k
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    exact packBits_get _ _ hb
  have hshort : (decode net (encode net a)).short = a.short := by
    funext r b
    have ho : ((decode net (encode net a)).short r b).out = (a.short r b).out := by
      funext j k
      change (decode net (encode net a)).stage (Fin.succ r) (blocks net r (b,j)) k = _
      rw [hstage,(h.2 r).2.1]
    have ha : ((decode net (encode net a)).short r b).addr = (a.short r b).addr := by
      funext j
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact packBits_get _ _ hi
    exact congrArg₂ ShortAssignment.mk ho ha
  exact congrArg₂ Assignment.mk hstage hshort

def wordAtPort (net : Network (2^g) M) (x : SortVar net f → Bool)
    (c : CallId net f) (side : Fin 3) (j : Fin (2^g)) : BitVec g :=
  packBits (fun b => x (portVar net c (side,j,b)))

theorem wordAtPort_eq (net : Network (2^g) M) (x : SortVar net f → Bool)
    (c : CallId net f) (side : Fin 3) (j : Fin (2^g)) :
    wordAtPort net x c side j =
      tagWord (localInput net (decode net x) c.1.1 c.1.2)
        ((decode net x).short c.1.1 c.1.2) c.2 side j := by
  fin_cases side <;> rfl

def graphTagOK (net : Network (2^g) M) (x : SortVar net f → Bool) (c : CallId net f) : Prop :=
  Tag (wordAtPort net x c 0) (wordAtPort net x c 1) (wordAtPort net x c 2)

def initialOK (net : Network (2^g) M) (input : Fin M → Record f g) (x : SortVar net f → Bool) : Prop :=
  ∀ i k b, x (stageBit net 0 i k b) = (input i k).getLsbD b.val

def passOK (net : Network (2^g) M) (x : SortVar net f → Bool) : Prop :=
  ∀ (r : Fin (rounds net)) (i : Fin M), (∀ p : Fin (calls net r) × Fin (2^g), blocks net r p ≠ i) →
    ∀ k b, x (stageBit net (Fin.succ r) i k b) =
      x (stageBit net (Fin.castSucc r) (wiring net r i) k b)

def orderOK {α : Type*} [LinearOrder α] (net : Network (2^g) M)
    (key : Record f g → α) (x : SortVar net f → Bool) : Prop :=
  ∀ r b, Monotone (fun j => toLex (key ((decode net x).short r b |>.out j),
    (((decode net x).short r b).addr j).toNat))

def graphOK {α : Type*} [LinearOrder α] (net : Network (2^g) M)
    (key : Record f g → α) (input : Fin M → Record f g) (x : SortVar net f → Bool) : Prop :=
  initialOK net input x ∧ passOK net x ∧ (∀ c, graphTagOK net x c) ∧ orderOK net key x

theorem initial_iff (net : Network (2^g) M) (input : Fin M → Record f g) (x : SortVar net f → Bool) :
    initialOK net input x ↔ (decode net x).stage 0 = input := by
  constructor
  · intro h
    funext i k
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    exact (packBits_get _ _ hb).trans (h i k ⟨b,hb⟩)
  · intro h i k b
    have he := congrArg (fun p => (p i k).getLsbD b.val) h
    exact (packBits_get _ _ b.isLt).symm.trans he

theorem pass_iff (net : Network (2^g) M) (x : SortVar net f → Bool) :
    passOK net x ↔ ∀ (r : Fin (rounds net)) (i : Fin M),
      (∀ p : Fin (calls net r) × Fin (2^g), blocks net r p ≠ i) →
      (decode net x).stage (Fin.succ r) i = (decode net x).stage (Fin.castSucc r) (wiring net r i) := by
  constructor
  · intro h r i hi
    funext k
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    change (packBits (fun z => x (stageBit net (Fin.succ r) i k z))).getLsbD b =
      (packBits (fun z => x (stageBit net (Fin.castSucc r) (wiring net r i) k z))).getLsbD b
    rw [packBits_get _ b hb,packBits_get _ b hb]
    exact h r i hi k ⟨b,hb⟩
  · intro h r i hi k b
    have he := congrArg (fun p => (p k).getLsbD b.val) (h r i hi)
    exact (packBits_get _ _ b.isLt).symm.trans (he.trans (packBits_get _ _ b.isLt))

theorem graphOK_iff {α : Type*} [LinearOrder α] (net : Network (2^g) M)
    (key : Record f g → α) (input : Fin M → Record f g) (x : SortVar net f → Bool) :
    graphOK net key input x ↔ accepts net key input (decode net x) := by
  constructor
  · rintro ⟨hi,hp,ht,ho⟩
    refine ⟨(initial_iff net input x).mp hi,fun r => ⟨?_,fun _ _ => rfl,(pass_iff net x).mp hp r⟩⟩
    intro b
    refine ⟨?_,ho r b⟩
    intro k
    have hh := ht (⟨r,b⟩,k)
    unfold graphTagOK at hh
    have he (s : Fin 3) : wordAtPort net x (⟨r,b⟩,k) s =
        tagWord (localInput net (decode net x) r b) ((decode net x).short r b) k s :=
      funext fun j => wordAtPort_eq net x _ _ _
    rwa [he 0,he 1,he 2] at hh
  · intro h
    refine ⟨(initial_iff _ _ _).mpr h.1,(pass_iff _ _).mpr fun r => (h.2 r).2.2,?_,
      fun r b => ((h.2 r).1 b).2⟩
    rintro ⟨⟨r,b⟩,k⟩
    unfold graphTagOK
    have he (s : Fin 3) : wordAtPort net x (⟨r,b⟩,k) s =
        tagWord (localInput net (decode net x) r b) ((decode net x).short r b) k s :=
      funext fun j => wordAtPort_eq net x _ _ _
    rw [he 0,he 1,he 2]
    exact ((h.2 r).1 b).1 k

theorem graphOK_existsUnique {α : Type*} [LinearOrder α] (hf : 0<f) (net : Network (2^g) M)
    (key : Record f g → α) (input : Fin M → Record f g) :
    ∃! x, graphOK net key input x := by
  obtain ⟨a,ha,huniq⟩ := network_existsUnique hf net key input
  refine ⟨encode net a,?_,?_⟩
  · apply (graphOK_iff net key input _).mpr
    rw [decode_encode net key input a ha]
    exact ha
  · intro x hx
    have he := huniq (decode net x) ((graphOK_iff net key input x).mp hx)
    rw [← encode_decode net x,he]

end
end TaggedSort

namespace TaggedSort
open SignedTraceCircuit
noncomputable section
def wordLex {w : Nat} (a b : BitVec w) (tail : Bool) : Bool :=
  a.ult b || (a == b && tail)

theorem wordLex_true {w : Nat} (a b : BitVec w) (tail : Bool) :
    wordLex a b tail = true ↔ a.toNat<b.toNat ∨ (a.toNat=b.toNat ∧ tail=true) := by
  simp [wordLex,BitVec.ult_eq_decide,← BitVec.toNat_inj]

def boolLex (a b tail : Bool) : Bool := (!a && b) || ((a==b) && tail)
theorem boolLex_true (a b tail : Bool) :
    boolLex a b tail = true ↔ a<b ∨ (a=b ∧ tail=true) := by
  cases a <;> cases b <;> cases tail <;> decide

def comparePayload {w t n g : Nat} (p q : BitVec ((2+3*w+t)+n+1)) (a b : BitVec g) : Bool :=
  let tail := !b.ult a
  let pos := wordLex (p.extractLsb' (2+3*w+t) n) (q.extractLsb' (2+3*w+t) n) tail
  let tm := wordLex (p.extractLsb' (2+w) t) (q.extractLsb' (2+w) t) pos
  let adr := wordLex (p.extractLsb' 2 w) (q.extractLsb' 2 w) tm
  let active := boolLex (!(p.getLsbD 0)) (!(q.getLsbD 0)) adr
  let padP := p.getLsbD ((2+3*w+t)+n)
  let padQ := q.getLsbD ((2+3*w+t)+n)
  boolLex padP padQ (if padP then pos else active)

theorem comparePayload_correct {w t n X padding g : Nat} (hm : X+padding=2^n)
    (p q : BitVec ((2+3*w+t)+n+1)) (a b : BitVec g) :
    comparePayload p q a b = true ↔ toLex (sortKey hm p,a.toNat) ≤ toLex (sortKey hm q,b.toNat) := by
  have e0 (p : BitVec ((2+3*w+t)+n+1)) : (p.extractLsb' 0 (2+3*w+t)).getLsbD 0 = p.getLsbD 0 := by
    simp
  have e1 (p : BitVec ((2+3*w+t)+n+1)) : (p.extractLsb' 0 (2+3*w+t)).extractLsb' 2 w = p.extractLsb' 2 w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,zero_add]
    rw [show decide (2+i<2+3*w+t)=true from decide_eq_true (by omega),Bool.true_and]
  have e2 (p : BitVec ((2+3*w+t)+n+1)) : (p.extractLsb' 0 (2+3*w+t)).extractLsb' (2+w) t = p.extractLsb' (2+w) t := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,zero_add]
    rw [show decide (2+w+i<2+3*w+t)=true from decide_eq_true (by omega),Bool.true_and]
  have ht : (!decide (b.toNat<a.toNat))=true ↔ a.toNat≤b.toNat := by
    by_cases h : a.toNat≤b.toNat
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  unfold comparePayload sortKey
  dsimp only
  cases hp : p.getLsbD ((2+3*w+t)+n) <;> cases hq : q.getLsbD ((2+3*w+t)+n) <;>
    simp only [boolLex_true,hp,hq,Bool.false_eq_true,ite_false,ite_true,
      wordLex_true,BitVec.ult_eq_decide,Bool.not_eq_true,decide_eq_false_iff_not,not_lt,
      Prod.Lex.toLex_le_toLex,Prod.Lex.toLex_lt_toLex,
      WithBot.coe_lt_coe,WithTop.coe_lt_coe,WithBot.coe_eq_coe,WithTop.coe_eq_coe,
      toLex_inj,Prod.mk.injEq,Fin.lt_def,Fin.le_def,← Fin.val_inj,Fin.val_cast,
      accessKey,e0,e1,e2] <;> simp only [Bool.false_lt_true,lt_self_iff_false,false_or,true_and,
        false_and,or_true,true_or,WithBot.coe_lt_coe,WithTop.coe_lt_top,WithTop.not_top_lt,
        WithBot.coe_eq_coe,WithTop.coe_ne_top,WithTop.top_ne_coe,ht] <;> tauto

theorem realizes_wordLex {v w A B T : Nat}
    {a b : (Fin v→Bool)→BitVec w} {tail : (Fin v→Bool)→Bool}
    (ha : realizes (fun x => wordBits (a x)) A)
    (hb : realizes (fun x => wordBits (b x)) B)
    (ht : realizes (fun x (_ : Fin 1) => tail x) T) :
    realizes (fun x (_ : Fin 1) => wordLex (a x) (b x) (tail x))
      (2*(A+B)+8*w+T+3) := by
  have hh := realizes_or (TraceGlobal.word_ult ha hb) (realizes_and (TraceGlobal.word_eq ha hb) ht)
  exact realizes_mono (by simpa only [wordLex] using hh) (by omega)

theorem realizes_boolLex {v A B T : Nat}
    {a b tail : (Fin v→Bool)→Bool}
    (ha : realizes (fun x (_ : Fin 1) => a x) A)
    (hb : realizes (fun x (_ : Fin 1) => b x) B)
    (ht : realizes (fun x (_ : Fin 1) => tail x) T) :
    realizes (fun x (_ : Fin 1) => boolLex (a x) (b x) (tail x))
      (2*(A+B)+T+6) := by
  have hh := realizes_or (realizes_and (realizes_not ha) hb)
    (realizes_and (realizes_boolEq ha hb) ht)
  exact realizes_mono (by simpa only [boolLex] using hh) (by omega)

end
end TaggedSort

namespace TaggedSort
open SignedTraceCircuit
theorem realizes_comparePayload {v w t n g : Nat}
    (p q : Fin ((2+3*w+t)+n+1) → Fin v) (a b : Fin g → Fin v) :
    realizes (fun x (_ : Fin 1) => comparePayload (pack (fun j => x (p j))) (pack (fun j => x (q j)))
      (pack (fun j => x (a j))) (pack (fun j => x (b j))))
      (12*g+16*n+8*t+8*w+40) := by
  let P (x : Fin v→Bool) := pack (fun j => x (p j))
  let Q (x : Fin v→Bool) := pack (fun j => x (q j))
  have htail := realizes_not (TraceGlobal.word_ult (TraceGlobal.word_pins b) (TraceGlobal.word_pins a))
  have hpos := realizes_wordLex (TraceGlobal.extract_pins (a:=2+3*w+t) (b:=n) p (by omega))
    (TraceGlobal.extract_pins (a:=2+3*w+t) (b:=n) q (by omega)) htail
  have htm := realizes_wordLex (TraceGlobal.extract_pins (a:=2+w) (b:=t) p (by omega))
    (TraceGlobal.extract_pins (a:=2+w) (b:=t) q (by omega)) hpos
  have hadr := realizes_wordLex (TraceGlobal.extract_pins (a:=2) (b:=w) p (by omega))
    (TraceGlobal.extract_pins (a:=2) (b:=w) q (by omega)) htm
  have hp0 : realizes (fun x (_ : Fin 1) => (P x).getLsbD 0) 0 := by
    convert TraceGlobal.bit_pin (p ⟨0,by omega⟩) using 1
    funext x i
    exact pack_bit _ ⟨0,by omega⟩
  have hq0 : realizes (fun x (_ : Fin 1) => (Q x).getLsbD 0) 0 := by
    convert TraceGlobal.bit_pin (q ⟨0,by omega⟩) using 1
    funext x i
    exact pack_bit _ ⟨0,by omega⟩
  have ha := realizes_boolLex (realizes_not hp0) (realizes_not hq0) hadr
  have hpPad : realizes (fun x (_ : Fin 1) => (P x).getLsbD ((2+3*w+t)+n)) 0 := by
    convert TraceGlobal.bit_pin (p ⟨2+3*w+t+n,by omega⟩) using 1
    funext x i
    exact pack_bit _ ⟨_,by omega⟩
  have hqPad : realizes (fun x (_ : Fin 1) => (Q x).getLsbD ((2+3*w+t)+n)) 0 := by
    convert TraceGlobal.bit_pin (q ⟨2+3*w+t+n,by omega⟩) using 1
    funext x i
    exact pack_bit _ ⟨_,by omega⟩
  have hm := realizes_applyMux hpPad hpos ha
  have hfin := realizes_boolLex hpPad hqPad hm
  exact realizes_mono (by simpa only [comparePayload,P,Q] using hfin) (by omega)
end TaggedSort

namespace TaggedSort
open LongSort SignedTraceCircuit
noncomputable section
variable {g f M : Nat}
abbrev CompareId (net : Network (2^g) M) :=
  BlockId net × Fin (2^g-1)

def leftSlot (j : Fin (2^g-1)) : Fin (2^g) := ⟨j.val,by omega⟩
def rightSlot (j : Fin (2^g-1)) : Fin (2^g) := ⟨j.val+1,by omega⟩

def compareRowVar {B : Nat} (hg : 0<g) (hB : B≤f*g)
    (net : Network (2^g) M) (c : BlockId net) (j : Fin (2^g))
    (i : Fin B) : SortVar net f :=
  stageBit net (Fin.succ c.1) (blocks net c.1 (c.2,j))
    ⟨i.val/g,(Nat.div_lt_iff_lt_mul hg).mpr (i.isLt.trans_le hB)⟩ ⟨i.val%g,Nat.mod_lt _ hg⟩

theorem compareRowVar_decode {B : Nat} (hg : 0<g) (hB : B≤f*g)
    (net : Network (2^g) M) (x : SortVar net f → Bool) (c : BlockId net) (j : Fin (2^g)) :
    packBits (fun i => x (compareRowVar hg hB net c j i)) =
      unchunk hg hB ((decode net x).short c.1 c.2 |>.out j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold unchunk
  rw [packBits_get _ i hi,packBits_get _ i hi]
  change x (compareRowVar hg hB net c j ⟨i,hi⟩) =
    (packBits (fun b => x (stageBit net (Fin.succ c.1) (blocks net c.1 (c.2,j))
      ⟨i/g,(Nat.div_lt_iff_lt_mul hg).mpr (hi.trans_le hB)⟩ b))).getLsbD (i%g)
  rw [packBits_get _ _ (Nat.mod_lt _ hg)]
  rfl

def compareAddrVar (net : Network (2^g) M) (c : BlockId net) (j : Fin (2^g))
    (b : Fin g) : SortVar net f := addrBit net c j b

theorem compareAddr_decode (net : Network (2^g) M) (x : SortVar net f → Bool)
    (c : BlockId net) (j : Fin (2^g)) :
    packBits (fun i => x (compareAddrVar net c j i)) = ((decode net x).short c.1 c.2).addr j := rfl

theorem packBits_eq_pack {n : Nat} (p : Fin n → Bool) : packBits p = pack p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (packBits_get _ i hi).trans (pack_bit _ ⟨i,hi⟩).symm

def compareGraph {w t n X padding : Nat} (hm : X+padding=2^n)
    (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) (x : SortVar net f → Bool) (c : CompareId net) : Bool :=
  comparePayload (packBits (fun i => x (compareRowVar hg hB net c.1 (leftSlot c.2) i)))
    (packBits (fun i => x (compareRowVar hg hB net c.1 (rightSlot c.2) i)))
    (packBits (fun i => x (compareAddrVar net c.1 (leftSlot c.2) i)))
    (packBits (fun i => x (compareAddrVar net c.1 (rightSlot c.2) i)))

theorem compareGraph_iff {w t n X padding : Nat} (hm : X+padding=2^n)
    (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) (x : SortVar net f → Bool) :
    (∀ c : CompareId net, compareGraph hm hg hB net x c=true) ↔ orderOK net (recordKey hm hg hB) x := by
  classical
  have he (c : CompareId net) :
    compareGraph hm hg hB net x c=true ↔
      toLex (recordKey hm hg hB (((decode net x).short c.1.1 c.1.2).out (leftSlot c.2)),
        ((decode net x).short c.1.1 c.1.2).addr (leftSlot c.2) |>.toNat) ≤
      toLex (recordKey hm hg hB (((decode net x).short c.1.1 c.1.2).out (rightSlot c.2)),
        ((decode net x).short c.1.1 c.1.2).addr (rightSlot c.2) |>.toNat) := by
    unfold compareGraph recordKey
    rw [compareRowVar_decode,compareRowVar_decode,compareAddr_decode,compareAddr_decode,comparePayload_correct hm]
  constructor
  · intro h r b
    have hN : 0<2^g := by positivity
    have hEq : (2^g-1)+1=2^g := by omega
    let z := fun j : Fin (2^g) => toLex (recordKey hm hg hB (((decode net x).short r b).out j),
      ((decode net x).short r b).addr j |>.toNat)
    change Monotone z
    have hm' : Monotone (z ∘ Fin.cast hEq) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro j
      exact (he (⟨r,b⟩,j)).mp (h (⟨r,b⟩,j))
    intro i j hij
    have hh := hm' (show Fin.cast hEq.symm i ≤ Fin.cast hEq.symm j from hij)
    change z (Fin.cast hEq (Fin.cast hEq.symm i)) ≤ z (Fin.cast hEq (Fin.cast hEq.symm j)) at hh
    simpa only [Fin.cast_cast,Fin.cast_eq_self] using hh
  · intro h c
    exact (he c).mpr (h c.1.1 c.1.2 (show leftSlot c.2 ≤ rightSlot c.2 by exact Nat.le_succ _))

theorem compareGraph_realizes {w t n X padding : Nat} (hm : X+padding=2^n)
    (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) (c : CompareId net)
    [Fintype (SortVar net f)] :
    realizes (fun x (_ : Fin 1) => compareGraph hm hg hB net (fun u => x (Fintype.equivFin _ u)) c)
      (12*g+16*n+8*t+8*w+40) := by
  classical
  unfold compareGraph
  simp only [packBits_eq_pack]
  exact realizes_comparePayload
    (fun i => Fintype.equivFin _ (compareRowVar hg hB net c.1 (leftSlot c.2) i))
    (fun i => Fintype.equivFin _ (compareRowVar hg hB net c.1 (rightSlot c.2) i))
    (fun i => Fintype.equivFin _ (compareAddrVar net c.1 (leftSlot c.2) i))
    (fun i => Fintype.equivFin _ (compareAddrVar net c.1 (rightSlot c.2) i))

end
end TaggedSort

namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section
variable {g f M : Nat}

abbrev RawBit (X B : Nat) := Fin X × Fin B

def initialSource {B n X padding g : Nat} (hm : X+padding=2^n)
    (i : Fin (X+padding)) (k : Nat) (b : Fin g) : RawBit X B ⊕ Bool :=
  let j := k*g+b.val
  if hj : j<B then
    if hi : i.val<X then .inl (⟨i.val,hi⟩,⟨j,hj⟩) else .inr false
  else if j<B+n then .inr ((BitVec.ofNat n i.val).getLsbD (j-B))
  else if j=B+n then .inr (decide (X ≤ i.val)) else .inr false

theorem paddedRecords_source {w t n X padding g f : Nat} (hm : X+padding=2^n)
    (rows : Fin X → BitVec (2+3*w+t)) (i : Fin (X+padding)) (k : Fin f) (b : Fin g) :
    (paddedRecords (g:=g) hm rows i k).getLsbD b.val =
      Sum.elim (fun p : RawBit X (2+3*w+t) => (rows p.1).getLsbD p.2.val) id
        (initialSource hm i k.val b) := by
  classical
  let B := 2+3*w+t
  let j := k.val*g+b.val
  have hbit : (chunk (g:=g) (f:=f) (paddedPayload hm rows i) k).getLsbD b.val =
      (paddedPayload hm rows i).getLsbD j := by
    simp [chunk,j,BitVec.getLsbD_extractLsb',b.isLt]
  rw [show paddedRecords (g:=g) hm rows i k = chunk (paddedPayload hm rows i) k from rfl,hbit]
  refine Fin.addCases ?_ ?_ i
  · intro a
    have ha : a.val<X := a.isLt
    simp only [paddedPayload,Fin.addCases_left,initialSource,Fin.val_castAdd]
    change (payload (rows a) (Fin.cast hm (a.castAdd padding)) false).getLsbD j = _
    by_cases hj : j<B+n+1
    · rw [payload,packBits_get _ j hj]
      by_cases hB : j<B
      · simp [hB,ha,j,B]
      · by_cases hn : j<B+n
        · simp [hB,hn,j,B]
        · have he : j=B+n := by omega
          simp [hB,hn,he,ha,j,B]
    · have hB : ¬ j<B := by omega
      have hn : ¬ j<B+n := by omega
      have he : j≠B+n := by omega
      rw [BitVec.getLsbD_of_ge _ _ (by omega : B+n+1≤j)]
      simp [initialSource,hB,hn,he,j,B]
  · intro a
    have ha : ¬ X+a.val<X := by omega
    simp only [paddedPayload,Fin.addCases_right,initialSource,Fin.val_natAdd]
    change (payload (0 : BitVec B) (Fin.cast hm (a.natAdd X)) true).getLsbD j = _
    by_cases hj : j<B+n+1
    · rw [payload,packBits_get _ j hj]
      by_cases hB : j<B
      · simp [hB,ha,j,B]
      · by_cases hn : j<B+n
        · simp [hB,hn,j,B]
        · have he : j=B+n := by omega
          simp [hB,hn,he,j,B]
    · have hB : ¬ j<B := by omega
      have hn : ¬ j<B+n := by omega
      have he : j≠B+n := by omega
      rw [BitVec.getLsbD_of_ge _ _ (by omega : B+n+1≤j)]
      simp [initialSource,hB,hn,he,j,B]

abbrev InitNode (M f g : Nat) := Fin M × Fin f × Fin g
abbrev PassSite (net : Network (2^g) M) :=
  Σ r : Fin (rounds net), {i : Fin M // ∀ p : Fin (calls net r) × Fin (2^g), blocks net r p ≠ i}
abbrev PassNode (net : Network (2^g) M) (f : Nat) := PassSite net × Fin f × Fin g

def eqTable (v : Fin 2 → Bool) : Int := if v 0=v 1 then 1 else 0
def constTable (c : Bool) (v : Fin 1 → Bool) : Int := if v 0=c then 1 else 0

theorem eqTable_ok (v : Fin 2 → Bool) : eqTable v ≠ 0 ↔ v 0=v 1 := by simp [eqTable]
theorem constTable_ok (c : Bool) (v : Fin 1 → Bool) : constTable c v ≠ 0 ↔ v 0=c := by simp [constTable]

abbrev initArity {B n X padding g f : Nat} (_hm : X+padding=2^n) (_p : InitNode (X+padding) f g) : Fin 4 := 2

def initIndex {B n X padding g f : Nat} (hm : X+padding=2^n)
    (net : Network (2^g) (X+padding)) (p : InitNode (X+padding) f g)
    (b : Fin 2) : RawBit X B ⊕ SortVar net f :=
  if b.val=0 then .inr (stageBit net 0 p.1 p.2.1 p.2.2)
  else match initialSource (B:=B) hm p.1 p.2.1.val p.2.2 with
    | .inl src => .inl src
    | .inr _ => .inr (stageBit net 0 p.1 p.2.1 p.2.2)

def initTable {B n X padding g f : Nat} (hm : X+padding=2^n)
    (p : InitNode (X+padding) f g) (v : Fin 2 → Bool) : Int :=
  match initialSource (B:=B) hm p.1 p.2.1.val p.2.2 with
  | .inl _ => eqTable v
  | .inr c => if v 0=c then 1 else 0

def passIndex (net : Network (2^g) M) (p : PassNode net f) (b : Fin 2) : SortVar net f :=
  if b.val=0 then stageBit net (Fin.succ p.1.1) p.1.2.val p.2.1 p.2.2 else
    stageBit net (Fin.castSucc p.1.1) (wiring net p.1.1 p.1.2.val) p.2.1 p.2.2

theorem passTables_iff (net : Network (2^g) M) (x : SortVar net f → Bool) :
    (∀ p : PassNode net f, eqTable (fun b => x (passIndex net p b)) ≠ 0) ↔ passOK net x := by
  simp only [eqTable_ok]
  constructor
  · intro h r i hi k b
    exact h (⟨r,⟨i,hi⟩⟩,k,b)
  · rintro h ⟨⟨r,i⟩,k,b⟩
    exact h r i.val i.property k b

end
end TaggedSort

namespace TaggedSort
open LongSort
noncomputable section
variable {g f : Nat}

theorem initTable_ok {B n X padding : Nat} (hm : X+padding=2^n)
    (net : Network (2^g) (X+padding)) (p : InitNode (X+padding) f g)
    (raw : RawBit X B → Bool) (x : SortVar net f → Bool) :
    initTable (B:=B) hm p (fun b => Sum.elim raw x (initIndex hm net p b)) ≠ 0 ↔
      x (stageBit net 0 p.1 p.2.1 p.2.2) =
      Sum.elim raw id (initialSource hm p.1 p.2.1.val p.2.2) := by
  classical
  cases hs : initialSource (B:=B) hm p.1 p.2.1.val p.2.2 with
  | inl src =>
    simp [initTable,hs,initIndex,eqTable]
  | inr c =>
    simp [initTable,hs,initIndex]

theorem initTables_iff {w t n X padding : Nat} (hm : X+padding=2^n)
    (net : Network (2^g) (X+padding)) (rows : Fin X → BitVec (2+3*w+t))
    (x : SortVar net f → Bool) :
    (∀ p : InitNode (X+padding) f g, initTable (B:=2+3*w+t) hm p
      (fun b => Sum.elim (fun p : RawBit X (2+3*w+t) => (rows p.1).getLsbD p.2.val) x (initIndex hm net p b)) ≠ 0)
      ↔ initialOK net (paddedRecords hm rows) x := by
  classical
  constructor
  · intro h i k b
    have hh := (initTable_ok hm net (i,k,b) (fun p : RawBit X (2+3*w+t) => (rows p.1).getLsbD p.2.val) x).mp (h (i,k,b))
    exact hh.trans (paddedRecords_source hm rows i k b).symm
  · rintro h ⟨i,k,b⟩
    apply (initTable_ok hm net _ _ x).mpr
    exact (h i k b).trans (paddedRecords_source hm rows i k b)

end
end TaggedSort

namespace TaggedSort
open LongSort
open scoped BigOperators
noncomputable section
variable {g f M : Nat}

instance (net : Network (2^g) M) : Fintype (BlockId net) := by unfold BlockId; infer_instance

instance (net : Network (2^g) M) : Fintype (SortVar net f) := by
  unfold SortVar AddrVar StageVar
  infer_instance

instance (net : Network (2^g) M) : Fintype (PassSite net) := Fintype.ofFinite _

theorem blockId_card (net : Network (2^g) M) :
    Fintype.card (BlockId net) = totalCalls net := by
  unfold BlockId
  rw [Fintype.card_sigma,← totalCalls_fin]
  simp

theorem callId_card (net : Network (2^g) M) :
    Fintype.card (CallId net f) = f*totalCalls net := by
  simp [CallId,Fintype.card_prod,blockId_card,totalCalls_fin,Nat.mul_comm]

theorem compareId_card (net : Network (2^g) M) :
    Fintype.card (CompareId net) = totalCalls net*(2^g-1) := by
  simp [CompareId,Fintype.card_prod,blockId_card,totalCalls_fin]

theorem passSite_card (net : Network (2^g) M) :
    Fintype.card (PassSite net) ≤ rounds net*M := by
  classical
  let e : PassSite net ↪ Fin (rounds net) × Fin M :=
    ⟨fun p => (p.1,p.2.val),by
      intro a b h
      have h1 := congrArg Prod.fst h
      cases a with
      | mk r i =>
        cases b with
        | mk r' i' =>
          change r=r' at h1
          subst r'
          have h2 : i.val=i'.val := congrArg Prod.snd h
          cases Subtype.ext h2
          rfl⟩
  have he := Fintype.card_le_of_injective e e.injective
  simpa using he

theorem passNode_card (net : Network (2^g) M) :
    Fintype.card (PassNode net f) ≤ rounds net*M*f*g := by
  simp only [PassNode,Fintype.card_prod,Fintype.card_fin]
  have h := passSite_card net
  have hh := Nat.mul_le_mul_right (f*g) h
  simpa [Nat.mul_assoc] using hh

theorem initNode_card : Fintype.card (InitNode M f g) = M*f*g := by
  simp [InitNode,Fintype.card_prod,Nat.mul_assoc]

theorem sortVar_card (net : Network (2^g) M) :
    Fintype.card (SortVar net f) = (rounds net+1)*M*f*g + totalCalls net*2^g*g := by
  simp [SortVar,StageVar,AddrVar,Fintype.card_sum,Fintype.card_prod,blockId_card,totalCalls_fin,Nat.mul_assoc]

/- Original logical occurrences. A Boolean gate contributes three
   occurrences, its unary output assertion one. The init/pass tables
   have at most two occurrences, and every short tag exactly 3Ng. -/
def compareGateCost (g w t n : Nat) := 12*g+16*n+8*t+8*w+40

def logicalTableCost (net : Network (2^g) M) (f w t n : Nat) : Nat :=
  3*(M*f*g+rounds net*M*f*g)+
  4*(totalCalls net*(2^g-1))*(compareGateCost g w t n+1)+
  4*f*totalCalls net*2^g*g+Fintype.card (SortVar net f)

theorem logicalTableCost_le (net : Network (2^g) M) (f w t n : Nat)
    (hc : compareGateCost g w t n+1 ≤ 24*(f+1)*g) :
    logicalTableCost net f w t n ≤ 128*(f+1)*g*(2^g*totalCalls net+M*(rounds net+1)+volume net) := by
  unfold logicalTableCost
  rw [sortVar_card]
  have h1 : totalCalls net*(2^g-1) ≤ totalCalls net*2^g :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 := Nat.mul_le_mul h1 hc
  let a := 2^g*totalCalls net
  let b := M*(rounds net+1)
  have h3 : 4*(totalCalls net*(2^g-1))*(compareGateCost g w t n+1) ≤ 96*a*(f+1)*g := by
    calc
      _ ≤ 4*((totalCalls net*2^g)*(24*(f+1)*g)) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 h2
      _ = _ := by dsimp [a]; ring
  change 3*(M*f*g+rounds net*M*f*g)+_+_+_ ≤ 128*(f+1)*g*(a+b+volume net)
  have hh : 3*(M*f*g+rounds net*M*f*g)+4*f*totalCalls net*2^g*g+
      ((rounds net+1)*M*f*g+totalCalls net*2^g*g)+96*a*(f+1)*g ≤
      128*(f+1)*g*(a+b+volume net) := by
    calc
      _ = 4*b*f*g+4*a*f*g+a*g+96*a*(f+1)*g := by dsimp [a,b]; ring
      _ ≤ 128*(f+1)*g*(a+b+volume net) := by
        nlinarith [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*g),Nat.zero_le (b*g),
          Nat.zero_le (a*f*g),Nat.zero_le (b*f*g),Nat.zero_le ((f+1)*g*volume net)]
  omega

end
end TaggedSort

namespace TaggedSort
open LongSort
noncomputable section
theorem compareCost_bound (f g w t n : Nat) (hg : 4≤g) (hb : (2+3*w+t)+n+1≤f*g) :
    compareGateCost g w t n+1 ≤ 24*(f+1)*g := by
  unfold compareGateCost
  rw [show 24*(f+1)*g = 24*(f*g)+24*g by ring]
  omega

theorem logicalWork_bound {g f M : Nat} (net : Network (2^g) M) (w t n : Nat)
    (hg : 4≤g) (hb : (2+3*w+t)+n+1≤f*g) :
    logicalTableCost net f w t n ≤ 2*bitBudget net f := by
  have hc := logicalTableCost_le net f w t n (compareCost_bound f g w t n hg hb)
  exact hc.trans (by unfold bitBudget; rw [show (2:Nat)*(64*(f+1)*g*(2^g*totalCalls net+M*(rounds net+1)+volume net)) = 128*(f+1)*g*(2^g*totalCalls net+M*(rounds net+1)+volume net) by ring])

end
end TaggedSort

namespace TaggedSort
open SignedTraceCircuit
noncomputable section

def readWire {n : Nat} (c : Circuit n 1) (x : Fin n→Bool)
    (a : Fin c.gates.length→Bool) (i : Fin (2+n+c.gates.length)) : Bool :=
  if h0 : i.val=0 then false else if h1 : i.val=1 then true else
  if h : i.val<2+n then x ⟨i.val-2,by omega⟩
  else a ⟨i.val-(2+n),by omega⟩

def gateVal (g : Gate) (a b : Bool) : Bool :=
  Nat.testBit g.1.val ((if a then 2 else 0)+(if b then 1 else 0))

def gateTable (g : Gate) (v : Fin 3→Bool) : Int :=
  if v 2=gateVal g (v 0) (v 1) then 1 else 0

theorem gateTable_ok (g : Gate) (v : Fin 3→Bool) :
    gateTable g v ≠ 0 ↔ v 2=gateVal g (v 0) (v 1) := by simp [gateTable]

def gatePins {n : Nat} (c : Circuit n 1) (hc : c.valid) (j : Fin c.gates.length) (i : Fin 3) :
    Fin (2+n+c.gates.length) :=
  let gr := c.gates[j]
  have hw : gr.2.1 < 2+n+j.val ∧ gr.2.2 < 2+n+j.val := (wf_iff _ _).mp hc.1 j.val j.isLt
  if i.val=0 then ⟨gr.2.1,by have := hw.1; omega⟩
  else if i.val=1 then ⟨gr.2.2,by have := hw.2; omega⟩
  else ⟨2+n+j.val,by omega⟩

def gateSystem {n : Nat} (c : Circuit n 1) (hc : c.valid)
    (x : Fin n→Bool) (a : Fin c.gates.length→Bool) : Prop :=
  ∀ j, gateTable (c.gates[j]) (fun i => readWire c x a (gatePins c hc j i)) ≠ 0

def gateAux {n : Nat} (c : Circuit n 1) (x : Fin n→Bool) : Fin c.gates.length→Bool :=
  fun j => (eval (List.ofFn x) c.gates).getD (2+n+j.val) false

theorem readWire_aux {n : Nat} (c : Circuit n 1) (x : Fin n→Bool)
    (i : Fin (2+n+c.gates.length)) :
    readWire c x (gateAux c x) i = (eval (List.ofFn x) c.gates).getD i.val false := by
  unfold readWire
  split
  · rename_i hi
    rw [hi,const0]
  · split
    · rename_i hi
      rw [hi,const1]
    · split
      · rename_i hi
        have hidx : 2+(i.val-2)=i.val := by omega
        have he := input_wire x c.gates ⟨i.val-2,by omega⟩
        simpa [hidx] using he.symm
      · unfold gateAux
        congr 1
        change 2+n+(i.val-(2+n))=i.val
        omega

theorem eval_gate_value {n : Nat} (c : Circuit n 1) (hc : c.valid) (x : Fin n→Bool)
    (j : Fin c.gates.length) :
    (eval (List.ofFn x) c.gates).getD (2+n+j.val) false =
      gateVal (c.gates[j])
        ((eval (List.ofFn x) c.gates).getD (c.gates[j]).2.1 false)
        ((eval (List.ofFn x) c.gates).getD (c.gates[j]).2.2 false) := by
  let pref := c.gates.take j.val
  let suf := c.gates.drop (j.val+1)
  let gr := c.gates[j]
  have he : c.gates = pref ++ (gr :: suf) := by
    dsimp [pref,gr,suf]
    calc
      _ = c.gates.take (j.val+1) ++ c.gates.drop (j.val+1) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem j.isLt]; simp
  have hw := (wf_iff _ _).mp hc.1 j.val j.isLt
  have hl : pref.length = j.val := by simp [pref,Nat.min_eq_left (Nat.le_of_lt j.isLt)]
  let v := eval (List.ofFn x) pref
  have hsize : v.size=2+n+j.val := by simp [v,hl]
  have hga : gr.2.1 < v.size := hsize.symm ▸ hw.1
  have hgb : gr.2.2 < v.size := hsize.symm ▸ hw.2
  have hfold : eval (List.ofFn x) c.gates = suf.foldl step (step v gr) := by
    conv_lhs => rw [he,eval_append,List.foldl_cons]
  rw [hfold]
  have hb : 2+n+j.val < (step v gr).size := by rw [step_size,hsize]; omega
  rw [fold_old _ _ hb, fold_old _ _ (hga.trans (by rw [step_size]; omega)),
    fold_old _ _ (hgb.trans (by rw [step_size]; omega)),step_old _ _ hga,step_old _ _ hgb]
  rw [← hsize]
  simp [step,gateVal,getD_def,Array.getD_getElem?,gr]

theorem gateAux_ok {n : Nat} (c : Circuit n 1) (hc : c.valid) (x : Fin n→Bool) :
    gateSystem c hc x (gateAux c x) := by
  intro j
  rw [gateTable_ok]
  simp only [readWire_aux,gatePins]
  exact eval_gate_value c hc x j

theorem gateAux_unique {n : Nat} (c : Circuit n 1) (hc : c.valid) (x : Fin n→Bool)
    (a : Fin c.gates.length→Bool) (ha : gateSystem c hc x a) : a=gateAux c x := by
  have hall : ∀ j : Nat, ∀ hj : j<c.gates.length, a ⟨j,hj⟩=gateAux c x ⟨j,hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      let i : Fin c.gates.length := ⟨j,hj⟩
      have hw := (wf_iff _ _).mp hc.1 j hj
      have readEq (k : Fin (2+n+c.gates.length)) (hk : k.val<2+n+j) :
          readWire c x a k = readWire c x (gateAux c x) k := by
        unfold readWire
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        exact ih _ (by omega) _
      have h₁ := (gateTable_ok _ _).mp (ha i)
      have h₂ := (gateTable_ok _ _).mp (gateAux_ok c hc x i)
      have h0 : (gatePins c hc i 0).val<2+n+j := hw.1
      have h1 : (gatePins c hc i 1).val<2+n+j := hw.2
      have h2 (b : Fin c.gates.length→Bool) : readWire c x b (gatePins c hc i 2)=b i := by
        have hv : (gatePins c hc i 2).val = 2+n+i.val := rfl
        unfold readWire
        simp only [hv]
        split <;> try omega
        split <;> try omega
        split <;> try omega
        congr 1
        apply Fin.ext
        simp
      rw [h2,readEq _ h0,readEq _ h1] at h₁
      rw [h2] at h₂
      exact h₁.trans h₂.symm
  funext i
  exact hall i.val i.isLt

end
end TaggedSort

namespace TaggedDAG
open SignedTraceCircuit
noncomputable section
open Classical
def gateValue (v : Nat→Bool) (g : Gate) : Bool :=
  Nat.testBit g.1.val ((if v g.2.1 then 2 else 0)+(if v g.2.2 then 1 else 0))

def Holds (a : Array Bool) (gs : List Gate) (v : Nat→Bool) : Prop :=
  (∀ i<a.size, v i=a.getD i false) ∧ ∀ i (hi : i<gs.length), v (a.size+i)=gateValue v gs[i]

theorem step_new (a : Array Bool) (g : Gate) :
    (step a g).getD a.size false = gateValue (fun i=>a.getD i false) g := by
  simp [step,gateValue,getD_def,Array.getD_getElem?]

theorem fold_gate (a : Array Bool) (gs : List Gate) (hw : wfFrom a.size gs) (v : Nat→Bool) :
    Holds a gs v ↔ ∀ i<a.size+gs.length, v i=(gs.foldl step a).getD i false := by
  induction gs generalizing a with
  | nil => simp [Holds]
  | cons g gs ih =>
    obtain ⟨hga,hgb,hgs⟩ := (wf_cons a.size g gs).mp hw
    have he : Holds a (g::gs) v ↔ Holds (step a g) gs v := by
      constructor
      · rintro ⟨hbase,hgate⟩
        constructor
        · intro i hi
          rw [step_size] at hi
          by_cases ht : i<a.size
          · rw [step_old _ _ ht]
            exact hbase i ht
          · have hia : i=a.size := by omega
            subst i
            rw [step_new]
            have hv : gateValue (fun j=>a.getD j false) g = gateValue v g := by
              unfold gateValue
              exact congrArg₂ (fun x y : Bool => Nat.testBit g.1.val ((if x then 2 else 0)+(if y then 1 else 0))) (hbase _ hga).symm (hbase _ hgb).symm
            rw [hv]
            have hh := hgate 0 (by simp)
            change v a.size = gateValue v g at hh
            exact hh
        · intro i hi
          rw [step_size]
          have he := hgate (i+1) (by simp; omega)
          simpa [Nat.add_assoc,Nat.add_comm 1 i] using he
      · rintro ⟨hb,hg⟩
        constructor
        · intro i hi
          rw [← step_old _ g hi]
          exact hb i (by rw [step_size]; omega)
        · intro i hi
          cases i with
          | zero =>
            have h0 := hb a.size (by rw [step_size]; omega)
            rw [step_new] at h0
            have h1 := hb g.2.1 (by rw [step_size]; omega)
            have h2 := hb g.2.2 (by rw [step_size]; omega)
            rw [step_old _ _ hga] at h1
            rw [step_old _ _ hgb] at h2
            simp only [Nat.add_zero,List.getElem_cons_zero]
            unfold gateValue at h0 ⊢
            rw [h1,h2]
            exact h0
          | succ i =>
            have hh := hg i (by simpa using hi)
            rw [step_size] at hh
            simpa [Nat.add_assoc,Nat.add_comm 1 i] using hh
    rw [he,ih (step a g) (by simpa [step_size] using hgs)]
    simp only [List.foldl_cons,step_size,List.length_cons]
    have hn : a.size+1+gs.length=a.size+(gs.length+1) := by omega
    rw [hn]

theorem eval_eq_fold (xs : List Bool) (gs : List Gate) : eval xs gs = gs.foldl step (false::true::xs).toArray := rfl

def value {n m : Nat} (c : Circuit n m) (x : Fin n→Bool) :
    Fin (2+n+c.gates.length)→Bool :=
  fun i => (eval (List.ofFn x) c.gates).getD i.val false

def circuitHolds {n m : Nat} (c : Circuit n m) (x : Fin n→Bool)
    (v : Fin (2+n+c.gates.length)→Bool) : Prop :=
  Holds ((false::true::List.ofFn x).toArray) c.gates (fun j => if h:j<2+n+c.gates.length then v ⟨j,h⟩ else false)

theorem circuitHolds_iff {n m : Nat} (c : Circuit n m) (hc : c.valid) (x : Fin n→Bool)
    (v : Fin (2+n+c.gates.length)→Bool) :
    circuitHolds c x v ↔ v=value c x := by
  have hs : ((false::true::List.ofFn x).toArray : Array Bool).size=2+n := by simp; omega
  unfold circuitHolds
  rw [fold_gate _ _ (hs ▸ (wf_iff n c.gates).mp hc.1)]
  rw [hs]
  constructor
  · intro h
    funext i
    simpa [value,eval_eq_fold,i.isLt] using h i.val i.isLt
  · intro h i hi
    subst v
    simp [hi,value,eval_eq_fold]

end
end TaggedDAG
namespace TaggedDAG
open SignedTraceCircuit
noncomputable section
open Classical
variable {n m q : Nat} (c : Circuit n m) (hc : c.valid)
abbrev Size := 2+n+c.gates.length
def inputWire (i : Fin n) : Fin (Size c) := ⟨2+i.val,by unfold Size; omega⟩
def inputsOf (v : Fin (Size c)→Bool) : Fin n→Bool := fun i => v (inputWire c i)
def gateArity : Fin 4 := 3
def constWire (i : Fin 2) : Fin (Size c) := ⟨i.val,by unfold Size; omega⟩
def outWire (i : Fin m) : Fin (Size c) := ⟨c.outputs i,hc.2 i⟩
def gateWire (i : Fin c.gates.length) (p : Fin 3) : Fin (Size c) :=
  let g := c.gates[i.val]
  have hf := (wf_iff n c.gates).mp hc.1 i.val i.isLt
  have ha := hf.1
  have hb := hf.2
  have hi := i.isLt
  if p=0 then ⟨g.2.1,by unfold Size; dsimp [g]; omega⟩ else if p=1 then ⟨g.2.2,by unfold Size; dsimp [g]; omega⟩ else ⟨2+n+i.val,by unfold Size; omega⟩

def gateTable (g : Gate) (a : Fin 3→Bool) : Int :=
  if a 2=Nat.testBit g.1.val ((if a 0 then 2 else 0)+(if a 1 then 1 else 0)) then 1 else 0
def constTable (i : Fin 2) (a : Fin 1→Bool) : Int :=
  if a 0=decide (i=1) then 1 else 0
def forceTable (b : Bool) (a : Fin 1→Bool) : Int :=
  if a 0=b then 1 else 0
def signTable (a : Fin 1→Bool) : Int := if a 0 then -1 else 1

def coreOK (v : Fin (Size c)→Bool) : Prop :=
  (∀ i : Fin 2, constTable i (fun _=>v (constWire c i)) ≠ 0) ∧
  ∀ i : Fin c.gates.length, gateTable c.gates[i.val] (fun p=>v (gateWire c hc i p)) ≠ 0

theorem coreOK_iff (v : Fin (Size c)→Bool) :
    coreOK c hc v ↔ v = value c (inputsOf c v) := by
  rw [← circuitHolds_iff c hc (inputsOf c v) v]
  have hs : ((false::true::List.ofFn (inputsOf c v)).toArray : Array Bool).size=2+n := by simp; omega
  unfold circuitHolds Holds coreOK
  rw [hs]
  constructor
  · rintro ⟨hconst,hgate⟩
    constructor
    · intro i hi
      have ht : i<Size c := by unfold Size; omega
      simp only [dif_pos (show i<2+n+c.gates.length from ht)]
      by_cases h2 : i<2
      · have hh := hconst ⟨i,h2⟩
        have h2' : v (constWire c ⟨i,h2⟩)=(decide (i=1)) := by simpa [constTable] using hh
        have hi2 : i=0 ∨ i=1 := by omega
        rcases hi2 with rfl|rfl <;> simpa [constWire,Array.getD_getElem?] using h2'
      · have hn : i-2<n := by omega
        have he : i=2+(i-2) := by omega
        have he' : (⟨i,ht⟩ : Fin (Size c))=inputWire c ⟨i-2,hn⟩ := Fin.ext (by simp [inputWire]; omega)
        rw [he']
        have hv : ((false::true::List.ofFn (inputsOf c v)).toArray : Array Bool).getD (2+(i-2)) false =
          inputsOf c v ⟨i-2,hn⟩ := by
          rw [show 2+(i-2)=(i-2)+1+1 by omega]
          simp [hn]
        rw [← he] at hv
        exact hv.symm
    · intro i hi
      have hf := (wf_iff n c.gates).mp hc.1 i hi
      have ht : 2+n+i<Size c := by unfold Size; omega
      have h1 : c.gates[i].2.1<Size c := by unfold Size; omega
      have h2 : c.gates[i].2.2<Size c := by unfold Size; omega
      have hh := hgate ⟨i,hi⟩
      simp [gateTable,gateWire] at hh
      simp [gateValue,ht,h1,h2]
      exact hh
  · rintro ⟨hb,hg⟩
    constructor
    · intro i
      have hh := hb i.val (by omega)
      have ht : i.val<Size c := by unfold Size; omega
      fin_cases i <;> simpa [constTable,constWire,Array.getD_getElem?,ht] using hh
    · intro i
      have hf := (wf_iff n c.gates).mp hc.1 i.val i.isLt
      have ht : 2+n+i.val<Size c := by unfold Size; omega
      have h1 : c.gates[i.val].2.1<Size c := by unfold Size; omega
      have h2 : c.gates[i.val].2.2<Size c := by unfold Size; omega
      have hh := hg i.val i.isLt
      simpa [gateTable,gateWire,gateValue,ht,h1,h2] using hh

theorem run_from_core (v : Fin (Size c)→Bool) (h : coreOK c hc v) (i : Fin m) :
    v (outWire c hc i)=c.run (inputsOf c v) i := by
  have hv := (coreOK_iff c hc v).mp h
  change v (outWire c hc i) = value c (inputsOf c v) (outWire c hc i)
  exact congrFun hv _

end
end TaggedDAG
namespace TaggedDAG
open SignedTraceCircuit
open Classical
open scoped BigOperators
noncomputable section
variable {n m q : Nat} (c : Circuit n m) (hc : c.valid)
variable (request : Fin q→Fin m) (want : Fin q→Bool) (sign : Fin m)
abbrev TableKind := Fin 2 ⊕ (Fin c.gates.length ⊕ (Fin q ⊕ Unit))
def arity : TableKind (q:=q) c → Fin 4
  | .inr (.inl _) => 3
  | _ => 1
def tableIndex : (j : TableKind (q:=q) c) → Fin (arity c j).val → Fin (Size c)
  | .inl k, _ => constWire c k
  | .inr (.inl k), i => gateWire c hc k i
  | .inr (.inr (.inl k)), _ => outWire c hc (request k)
  | .inr (.inr (.inr _)), _ => outWire c hc sign
def table : (j : TableKind (q:=q) c) → (Fin (arity c j).val→Bool)→Int
  | .inl k,a => constTable k a
  | .inr (.inl k),a => gateTable c.gates[k.val] a
  | .inr (.inr (.inl k)),a => forceTable (want k) a
  | .inr (.inr (.inr _)),a => signTable a

theorem table_values : ∀ j a, table c want j a=0 ∨ table c want j a=1 ∨ table c want j a= -1 := by
  intro j a
  rcases j with i|(k|(r|s))
  · change constTable i a=0 ∨ constTable i a=1 ∨ constTable i a= -1
    unfold constTable; split <;> decide
  · change gateTable c.gates[k.val] a=0 ∨ gateTable c.gates[k.val] a=1 ∨ gateTable c.gates[k.val] a= -1
    let g := c.gates[k.val]
    change gateTable g a=0 ∨ gateTable g a=1 ∨ gateTable g a= -1
    unfold gateTable
    change Fin 3 → Bool at a
    by_cases h : a 2=Nat.testBit g.1.val ((if a 0 then 2 else 0)+(if a 1 then 1 else 0))
    · rw [if_pos h]; exact Or.inr (Or.inl rfl)
    · rw [if_neg h]; exact Or.inl rfl
  · change forceTable (want r) a=0 ∨ forceTable (want r) a=1 ∨ forceTable (want r) a= -1
    unfold forceTable; split <;> decide
  · change signTable a=0 ∨ signTable a=1 ∨ signTable a= -1
    unfold signTable; split <;> decide

theorem table_ok (v : Fin (Size c)→Bool) :
    (∀ j, table c want j (fun i=>v (tableIndex c hc request sign j i))≠0) ↔
      coreOK c hc v ∧ ∀ k, c.run (inputsOf c v) (request k)=want k := by
  constructor
  · intro h
    have hcore : coreOK c hc v := ⟨fun i=>h (.inl i),fun i=>h (.inr (.inl i))⟩
    refine ⟨hcore,fun k=>?_⟩
    rw [← run_from_core c hc v hcore]
    have hh := h (.inr (.inr (.inl k)))
    change (if v (outWire c hc (request k))=want k then (1:Int) else 0) ≠ 0 at hh
    split at hh <;> simp_all
  · rintro ⟨hcore,hout⟩ j
    rcases j with i|(k|(r|s))
    · exact hcore.1 i
    · exact hcore.2 k
    · change (if v (outWire c hc (request r))=want r then (1:Int) else 0)≠0
      rw [run_from_core c hc v hcore,hout,if_pos rfl]
      decide
    · change (if v (outWire c hc sign) then (-1:Int) else 1) ≠ 0
      split <;> decide

theorem table_weight (v : Fin (Size c)→Bool) (h : ∀ j, table c want j (fun i=>v (tableIndex c hc request sign j i))≠0) :
    (∏ j : TableKind (q:=q) c,table c want j (fun i=>v (tableIndex c hc request sign j i))) =
      if c.run (inputsOf c v) sign then -1 else 1 := by
  have hcore := ((table_ok c hc request want sign v).mp h).1
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hconst (i : Fin 2) : table c want (.inl i) (fun j=>v (tableIndex c hc request sign (.inl i) j))=1 := by
    have hh := h (.inl i)
    simp only [table] at hh ⊢
    unfold constTable at hh ⊢
    split <;> simp_all
  have hgate (k : Fin c.gates.length) : table c want (.inr (.inl k)) (fun j=>v (tableIndex c hc request sign (.inr (.inl k)) j))=1 := by
    have hh := h (.inr (.inl k))
    simp only [table] at hh ⊢
    unfold gateTable at hh ⊢
    split <;> simp_all
  have hforce (r : Fin q) : table c want (.inr (.inr (.inl r))) (fun j=>v (tableIndex c hc request sign (.inr (.inr (.inl r))) j))=1 := by
    have hh := h (.inr (.inr (.inl r)))
    simp only [table] at hh ⊢
    unfold forceTable at hh ⊢
    split <;> simp_all
  simp only [hconst,hgate,hforce,Finset.prod_const_one,one_mul,Fintype.prod_unique]
  change (if v (outWire c hc sign) then (-1:Int) else 1) = _
  rw [run_from_core c hc v hcore]

theorem table_count :
    Fintype.card (TableKind (q:=q) c)=2+c.gates.length+q+1 := by simp [TableKind]; omega
theorem incidence_count :
    (∑ j : TableKind (q:=q) c,(arity c j).val)=2+3*c.gates.length+q+1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _ : Fin 2,(1:Nat))+((∑ _ : Fin c.gates.length,(3:Nat))+((∑ _ : Fin q,(1:Nat))+(∑ _ : Unit,(1:Nat))))=_
  simp [nsmul_eq_mul]
  omega
end
end TaggedDAG
namespace TaggedDAG
open SignedTraceCircuit TaggedTensor
open scoped BigOperators
noncomputable section
open Classical
variable {n m q : Nat} (c : Circuit n m) (hc : c.valid)
variable (request : Fin q→Fin m) (want : Fin q→Bool) (sign : Fin m)
variable {P F C B : Type} [Fintype P] [Fintype F] [Fintype C] [Fintype B]
variable (names : Fin (Size c)→P⊕F) (tagNames : C×B→P⊕F)
def graphVar : TaggedTensor.Occ (C:=C) (B:=B) (arity (q:=q) c) → P⊕F
  | .inl ⟨j,i⟩ => names (tableIndex c hc request sign j i)
  | .inr a => tagNames a
theorem graph_semantics (tagOK : C→(B→Bool)→Prop) (v : P⊕F→Bool) :
    TaggedTensor.origVerified (arity (q:=q) c) (graphVar c hc request sign names tagNames)
      (table c want) tagOK v ↔
      coreOK c hc (v ∘ names) ∧
        (∀ k, c.run (inputsOf c (v ∘ names)) (request k)=want k) ∧
        ∀ j, tagOK j (fun b=>v (tagNames (j,b))) := by
  unfold TaggedTensor.origVerified
  change ((∀ j, table c want j (fun i => (v ∘ names) (tableIndex c hc request sign j i))≠0) ∧ _) ↔ _
  rw [table_ok c hc request want sign]
  tauto

theorem graph_weight (tagOK : C→(B→Bool)→Prop) (v : P⊕F→Bool)
    (h : TaggedTensor.origVerified (arity (q:=q) c) (graphVar c hc request sign names tagNames)
      (table c want) tagOK v) :
    (∏ j : TableKind (q:=q) c,table c want j (fun i=>v (graphVar c hc request sign names tagNames (.inl ⟨j,i⟩)))) =
      if c.run (inputsOf c (v ∘ names)) sign then -1 else 1 := by
  exact table_weight c hc request want sign (v ∘ names) h.1

end
end TaggedDAG

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace TaggedFinal
open TaggedTensor
open scoped BigOperators
open Classical
noncomputable section
variable {p n0 g0 : Nat} {P F G C : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C]
abbrev B := Fin 3 × Fin n0 × Fin g0
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B (n0:=n0) (g0:=g0)) ar → P⊕F)
variable (ePin : P ≃ Fin p)
variable (orig : (g : G) → (Fin (ar g).val → Bool) → Int)
variable (tagOK : C → (B (n0:=n0) (g0:=g0)→Bool) → Prop)
abbrev count := intCount (fanCount var)
def code : Wire (fanCount var) ≃ Fin (p+count ar var) :=
  orderedCode (fanCount var) ePin
def index (j : Fin (tables ar var)) (i : Fin (finArity ar var j).val) :
    Fin (p+count ar var) := code ar var ePin (nodeIndex ar var (tableEquiv ar var j) i)
def tag (c : Fin (Fintype.card C)) (b : B (n0:=n0) (g0:=g0)) : Fin (p+count ar var) :=
  code ar var ePin (tagIndex ar var ((Fintype.equivFin C).symm c) b)
def wire (x : Fin p→Bool) (s : Fin (count ar var)→Bool) : Fin (p+count ar var)→Bool := Fin.addCases x s
def internalAssignment (s : Fin (count ar var)→Bool) : Internal (fanCount var)→Bool :=
  s ∘ Fintype.equivFin _
def indexed (x : Fin p→Bool) (s : Fin (count ar var)→Bool) : Prop :=
  (∀ j, finTable ar var orig j (fun i => wire ar var x s (index ar var ePin j i)) ≠ 0) ∧
  ∀ c, tagOK ((Fintype.equivFin C).symm c) (fun b=>wire ar var x s (tag ar var ePin c b))

theorem code_pin (i : P) : code ar var ePin (pinRoot (fanCount var) i) = (ePin i).castAdd (count ar var) := by
  apply Fin.ext
  exact orderedCode_pin _ _ _
theorem code_internal (w : Internal (fanCount var)) :
    code ar var ePin w.val = Fin.natAdd p (Fintype.equivFin _ w) := by
  apply Fin.ext
  exact orderedCode_internal _ _ _
theorem wire_transport (x : Fin p→Bool) (s : Fin (count ar var)→Bool) (w : Wire (fanCount var)) :
    wire ar var x s (code ar var ePin w)=wireOf ar var (x ∘ ePin) (internalAssignment ar var s) w := by
  obtain ⟨u,rfl⟩ := (pinWireEquiv (fanCount var)).surjective w
  cases u with
  | inl i => rw [pinWireEquiv_pin,code_pin ar var ePin,wireOf_pin]; simp [wire]
  | inr i =>
    rw [pinWireEquiv_internal,code_internal ar var ePin,wireOf_internal]
    let ei : Internal (fanCount var) ≃ Fin (count ar var) := Fintype.equivFin _
    change Fin.addCases x s (Fin.natAdd p (ei i)) = s (ei i)
    exact Fin.addCases_right (ei i)
theorem indexed_iff (x : Fin p→Bool) (s : Fin (count ar var)→Bool) :
    indexed ar var ePin orig tagOK x s ↔ verified ar var orig tagOK (wireOf ar var (x ∘ ePin) (internalAssignment ar var s)) := by
  unfold indexed
  simp only [finTable,index,tag,wire_transport]
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨i,rfl⟩ := (tableEquiv ar var).surjective j
      exact h.1 i
    · intro c
      obtain ⟨i,rfl⟩ := (Fintype.equivFin C).symm.surjective c
      exact h.2 i
  · intro h
    exact ⟨fun i=>h.1 _,fun c=>h.2 _⟩

theorem fixedTrace_unique {T : Type} (e : T ↪ F) (x : Fin p→Bool)
    (R : (T→Bool)→Prop)
    (h : ∃! b : F→Bool, origVerified ar var orig tagOK (Sum.elim (x ∘ ePin) b) ∧ R (b ∘ e)) :
    ∃! s : Fin (count ar var)→Bool, indexed ar var ePin orig tagOK x s ∧ R (s ∘ traceIndex (fanCount var) e) := by
  obtain ⟨a,ha,hu⟩ := preserve_unique ar var orig tagOK (x ∘ ePin) (fun b => R (b∘e)) h
  let s : Fin (count ar var)→Bool := a ∘ (Fintype.equivFin _).symm
  have he : internalAssignment ar var s=a := by
    funext i
    change a ((Fintype.equivFin (Internal (fanCount var))).symm (Fintype.equivFin _ i)) = a i
    rw [Equiv.symm_apply_apply]
  refine ⟨s,⟨(indexed_iff ar var ePin orig tagOK x s).mpr (he.symm ▸ ha.1),?_⟩,?_⟩
  · have htr : s∘traceIndex (fanCount var) e=(fun f=>a (internalRoot (fanCount var) f))∘e := by
      funext i
      change a ((Fintype.equivFin (Internal (fanCount var))).symm (Fintype.equivFin _ (internalRoot _ (e i)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    exact htr.symm ▸ ha.2
  · intro t ht
    have ht' : verified ar var orig tagOK (wireOf ar var (x ∘ ePin) (internalAssignment ar var t)) :=
      (indexed_iff ar var ePin orig tagOK x t).mp ht.1
    have he' : internalAssignment ar var t=a := hu _ ⟨ht',ht.2⟩
    funext i
    have hi := congrFun he' ((Fintype.equivFin (Internal (fanCount var))).symm i)
    change t ((Fintype.equivFin (Internal (fanCount var))) ((Fintype.equivFin _).symm i)) = _ at hi
    let ei : Internal (fanCount var) ≃ Fin (count ar var) := Fintype.equivFin _
    change t (ei (ei.symm i))=a (ei.symm i) at hi
    exact (congrArg t (ei.apply_symm_apply i)).symm.trans hi

end
end TaggedFinal
namespace TaggedFinal
open TaggedTensor
open scoped BigOperators
open Classical
noncomputable section
variable {p n0 g0 : Nat} {P F G C : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B (n0:=n0) (g0:=g0)) ar → P⊕F)
variable (ePin : P ≃ Fin p)

def tensorPorts : List (Fin (p+count ar var)) :=
  (List.ofFn (fun j : Fin (tables ar var)=>j)).flatMap (fun j=>List.ofFn (index ar var ePin j))
def tagPorts : List (Fin (p+count ar var)) :=
  (List.ofFn (fun c : Fin (Fintype.card C)=>c)).flatMap (fun c=>
    (List.ofFn (fun side : Fin 3=>side)).flatMap (fun side=>
      (List.ofFn (fun j : Fin n0=>j)).flatMap (fun j=>
        List.ofFn (fun k : Fin g0=>tag ar var ePin c (side,j,k)))))

theorem tensorPorts_count (w : Wire (fanCount var)) :
    (tensorPorts ar var ePin).count (code ar var ePin w)=tensorPortCount ar var w := by
  classical
  unfold tensorPorts tensorPortCount
  rw [List.count_flatMap,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,ofFn_count_sum,index]
  rw [← (tableEquiv ar var).sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : nodeIndex ar var (tableEquiv ar var j) i=w
  · simp [he]
  · have hn : code ar var ePin (nodeIndex ar var (tableEquiv ar var j) i) ≠ code ar var ePin w :=
      fun h => he ((code ar var ePin).injective h)
    simp [hn,he]

theorem tagPorts_count (w : Wire (fanCount var)) :
    (tagPorts ar var ePin).count (code ar var ePin w)=tagPortCount ar var w := by
  classical
  unfold tagPorts tagPortCount
  rw [nested_count]
  rw [← (Fintype.equivFin C).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro side hs
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  change (if code ar var ePin (tagIndex ar var ((Fintype.equivFin C).symm c) (side,j,k))=code ar var ePin w then 1 else 0)=_
  by_cases he : tagIndex ar var ((Fintype.equivFin C).symm c) (side,j,k)=w
  · simp [he]
  · have hn : code ar var ePin (tagIndex ar var ((Fintype.equivFin C).symm c) (side,j,k))≠code ar var ePin w :=
      fun h => he ((code ar var ePin).injective h)
    simp [hn,he]

theorem port_occurrence (i : Fin (p+count ar var)) :
    (tensorPorts ar var ePin ++ tagPorts ar var ePin).count i = if i.val<p then 1 else 2 := by
  obtain ⟨w,rfl⟩ := (code ar var ePin).surjective i
  rw [List.count_append,tensorPorts_count,tagPorts_count,actual_port_count]
  by_cases h : w∈Set.range (pinRoot (fanCount var))
  · simp [h,(orderedCode_pin_iff (fanCount var) ePin w).mpr h,code]
  · have hn : ¬(code ar var ePin w).val<p := fun h' => h ((orderedCode_pin_iff (fanCount var) ePin w).mp h')
    simp [h,hn]

theorem tensorPorts_length : (tensorPorts ar var ePin).length=tablePorts ar var := by
  unfold tensorPorts tablePorts
  rw [List.length_flatMap,List.map_ofFn,List.sum_ofFn]
  have he : (fun j : Fin (tables ar var) => (List.ofFn (index ar var ePin j)).length) =
      (fun j => (finArity ar var j).val) := funext fun j => List.length_ofFn
  simp only [Function.comp_def,he]
  exact (tableEquiv ar var).sum_comp (fun j => (nodeArity ar var j).val)

theorem tagPorts_length : (tagPorts ar var ePin).length=3*Fintype.card C*n0*g0 := by
  unfold tagPorts
  rw [nested_length]
  ring

theorem budget :
    tables ar var + Fintype.card C + (tensorPorts ar var ePin).length + 3*Fintype.card C*n0*g0 + p ≤
      5*(Fintype.card G+Fintype.card C+Fintype.card (Occ (C:=C) (B:=B (n0:=n0) (g0:=g0)) ar)+p+Fintype.card F) := by
  rw [tensorPorts_length ar var ePin]
  have h := network_budget ar var
  have he : Fintype.card P=p := by simpa using Fintype.card_congr ePin
  simp only [he,Fintype.card_fin,Fintype.card_prod] at h
  simpa [B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end
end TaggedFinal
namespace TaggedFinal
open TaggedTensor
open scoped BigOperators
open Classical
noncomputable section
variable {p n0 g0 : Nat} {P F G C : Type} [Fintype P] [Fintype F] [Fintype G] [Fintype C]
variable (ar : G → Fin 4) (var : Occ (C:=C) (B:=B (n0:=n0) (g0:=g0)) ar → P⊕F)
variable (ePin : P ≃ Fin p)
variable (orig : (g : G) → (Fin (ar g).val → Bool) → Int)
variable (tagOK : C → (B (n0:=n0) (g0:=g0)→Bool) → Prop)
def origWeight (x : Fin p→Bool) (b : F→Bool) :=
  ∏ g : G, orig g (fun i=>Sum.elim (x ∘ ePin) b (var (.inl ⟨g,i⟩)))
def physicalWeight (x : Fin p→Bool) (s : Fin (count ar var)→Bool) :=
  ∏ j, finTable ar var orig j (fun i=>wire ar var x s (index ar var ePin j i))

theorem weight_transport (x : Fin p→Bool) (s : Fin (count ar var)→Bool)
    (h : indexed ar var ePin orig tagOK x s) :
    physicalWeight ar var ePin orig x s =
      origWeight ar var ePin orig x (fun f => s (traceIndex (fanCount var) (Function.Embedding.refl F) f)) := by
  have hV := (indexed_iff ar var ePin orig tagOK x s).mp h
  let a := internalAssignment ar var s
  have ha : a=assignmentOf ar var (x ∘ ePin) (fun f=>a (internalRoot (fanCount var) f)) :=
    assignment_recover ar var orig tagOK _ _ hV
  have hw : wireOf ar var (x ∘ ePin) a =
      extend (fanCount var) (Sum.elim (x ∘ ePin) (fun f=>a (internalRoot (fanCount var) f))) := by
    conv_lhs => rw [ha]
    rw [wireOf_assignment]
  unfold physicalWeight origWeight
  simp only [index,wire_transport]
  change (∏ j, finTable ar var orig j (fun i=>wireOf ar var (x ∘ ePin) a (nodeIndex ar var (tableEquiv ar var j) i))) = _
  rw [hw]
  unfold finTable
  calc
    _ = ∏ j : Node ar var, nodeTable ar var orig j (fun i => extend (fanCount var)
      (Sum.elim (x ∘ ePin) (fun f=>a (internalRoot (fanCount var) f))) (nodeIndex ar var j i)) :=
      (tableEquiv ar var).prod_comp (fun j=>nodeTable ar var orig j (fun i=>extend (fanCount var)
        (Sum.elim (x ∘ ePin) (fun f=>a (internalRoot (fanCount var) f))) (nodeIndex ar var j i)))
    _ = _ := actual_weight ar var orig _

theorem exact_endpoints {T Input Trace Choice Execution : Type}
    (e : T ↪ F) (pinVal : Input → Fin p → Bool)
    (traceFrom : (T→Bool)→Trace) (choices : Trace→Choice)
    (execute : Input→Choice→Option Execution) (accepted : Execution→Bool)
    (represents : Input→Trace→Execution→Prop) (sign : Execution→Bool)
    (sound : ∀ input b, origVerified ar var orig tagOK (Sum.elim (pinVal input ∘ ePin) b) →
      ∃ run, execute input (choices (traceFrom (b ∘ e)))=some run ∧ accepted run=true ∧
        represents input (traceFrom (b ∘ e)) run ∧
        origWeight ar var ePin orig (pinVal input) b=(if sign run then -1 else 1))
    (complete : ∀ input ch run, execute input ch=some run → accepted run=true →
      ∃! b, origVerified ar var orig tagOK (Sum.elim (pinVal input ∘ ePin) b) ∧ choices (traceFrom (b ∘ e))=ch) :
    ∀ input,
      (∀ s : Fin (count ar var)→Bool, indexed ar var ePin orig tagOK (pinVal input) s →
        ∃ run, execute input (choices (traceFrom (s ∘ traceIndex (fanCount var) e)))=some run ∧
          accepted run=true ∧ represents input (traceFrom (s ∘ traceIndex (fanCount var) e)) run ∧
          (if indexed ar var ePin orig tagOK (pinVal input) s then physicalWeight ar var ePin orig (pinVal input) s else 0)=
            (if sign run then -1 else 1)) ∧
      ∀ ch run, execute input ch=some run → accepted run=true →
        ∃! s : Fin (count ar var)→Bool, indexed ar var ePin orig tagOK (pinVal input) s ∧
          choices (traceFrom (s ∘ traceIndex (fanCount var) e))=ch := by
  intro input
  constructor
  · intro s hs
    have hV := (indexed_iff ar var ePin orig tagOK (pinVal input) s).mp hs
    let a := internalAssignment ar var s
    let b := fun f=>a (internalRoot (fanCount var) f)
    have ha : a=assignmentOf ar var (pinVal input ∘ ePin) b := assignment_recover ar var orig tagOK _ _ hV
    have h' : origVerified ar var orig tagOK (Sum.elim (pinVal input ∘ ePin) b) := by
      apply (assignment_verified ar var orig tagOK _ _).mp
      rw [← ha]
      exact hV
    obtain ⟨run,he,hacc,hrep,hw⟩ := sound input b h'
    refine ⟨run,he,hacc,hrep,?_⟩
    rw [if_pos hs,weight_transport ar var ePin orig tagOK _ _ hs]
    exact hw
  · intro ch run hrun hacc
    exact fixedTrace_unique ar var ePin orig tagOK e (pinVal input) (fun bits=>choices (traceFrom bits)=ch)
      (complete input ch run hrun hacc)
end
end TaggedFinal

namespace TaggedFinal
open SignedTraceCircuit
theorem pin_lookup_list {w : Nat} (ls : List (BitVec w)) (i : Fin ls.length) (k : Fin w) :
    ((ls.flatMap bits)[i.val*w+k.val]?).getD false =
       BitVec.getLsbD ls[i] k.val := by
  induction ls with
  | nil => exact Fin.elim0 i
  | cons word ls ih =>
    cases i using Fin.cases with
    | zero =>
      simp [List.flatMap_cons,bits,k.isLt,List.getElem?_append_left]
    | succ i =>
      have hlen : (bits word).length=w := by simp [bits]
      have he : (i.val+1)*w+k.val=w+(i.val*w+k.val) := by ring
      have hh : (bits word).length ≤ (i.val+1)*w+k.val := by rw [hlen,he]; omega
      change (((bits word)++ls.flatMap bits)[(i.val+1)*w+k.val]?).getD false =
        BitVec.getLsbD ls[i] k.val
      rw [List.getElem?_append_right hh,hlen,he,Nat.add_sub_cancel_left]
      exact ih i
theorem pin_lookup {w n : Nat} (input : Fin n→BitVec w) (i : Fin n) (k : Fin w) :
    (((List.ofFn input).flatMap bits)[i.val*w+k.val]?).getD false = BitVec.getLsbD (input i) k.val := by
  have h := pin_lookup_list (List.ofFn input) (Fin.cast (List.length_ofFn).symm i) k
  simpa using h
end TaggedFinal
namespace TaggedFinal
abbrev TraceBit (initCount cap accessWidth rowWidth : Nat) :=
  (Fin initCount×Fin accessWidth)⊕(Fin cap×Fin rowWidth)
def tracePack {initCount cap accessWidth rowWidth : Nat}
    (b : TraceBit initCount cap accessWidth rowWidth→Bool) :
    (Fin initCount→BitVec accessWidth)×(Fin cap→BitVec rowWidth) :=
  (fun i=>TaggedChrono.pack (fun k=>b (.inl (i,k))),
   fun i=>TaggedChrono.pack (fun k=>b (.inr (i,k))))
theorem tracePack_injective {initCount cap accessWidth rowWidth : Nat} :
    Function.Injective (@tracePack initCount cap accessWidth rowWidth) := by
  intro b b' h
  funext t
  cases t with
  | inl u =>
    have hh := congrArg (fun x=> (x.1 u.1).getLsbD u.2.val) h
    exact (TaggedChrono.pack_getLsbD (fun k=>b (.inl (u.1,k))) u.2).symm.trans
      (hh.trans (TaggedChrono.pack_getLsbD (fun k=>b' (.inl (u.1,k))) u.2))
  | inr u =>
    have hh := congrArg (fun x=> (x.2 u.1).getLsbD u.2.val) h
    exact (TaggedChrono.pack_getLsbD (fun k=>b (.inr (u.1,k))) u.2).symm.trans
      (hh.trans (TaggedChrono.pack_getLsbD (fun k=>b' (.inr (u.1,k))) u.2))
end TaggedFinal

namespace TaggedFinal
theorem initCount_le {α β γ : Type} (program : List α) (input : List β) (advice : List γ)
    {W : Type} (fp : α→Option W) (fi : β→Option W) (fa : γ→Option W) :
    ((program.filterMap fp)++input.filterMap fi++advice.filterMap fa).length ≤
      program.length+input.length+advice.length := by
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)) (List.length_filterMap_le _ _)

end TaggedFinal

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
open Classical
noncomputable section

abbrev BR {n : Nat} (f : Bits n → Bool) (B : Nat) := realizes (fun x (_ : Fin 1)=>f x) B
abbrev VR {n m : Nat} (f : Bits n → BitVec m) (B : Nat) := realizes (fun x=>wordBits (f x)) B

def lanes {n m : Nat} (pin : Fin m → Bool ⊕ Fin n) (x : Bits n) : Bits m :=
  fun i=>Sum.elim id x (pin i)

theorem lanes_real {n m : Nat} (pin : Fin m → Bool ⊕ Fin n) :
    realizes (lanes pin) 0 := by
  let pick (i : Fin m) : Fin (n+2) := match pin i with
    | .inl b => Fin.natAdd n (if b then 1 else 0 : Fin 2)
    | .inr j => j.castAdd 2
  have hp := realizes_parallel (realizes_input (n:=n) (m:=n) id)
    (realizes_const (n:=n) (fun i : Fin 2 => i.val==1))
  have h := realizes_select hp pick
  convert h using 1
  · funext x i
    simp only [lanes,pick]
    cases hi : pin i with
    | inl b => cases b <;> simp [hi,Fin.append_right]
    | inr j => simp [hi,Fin.append_left]

theorem pin_real {n : Nat} (p : Fin n) : BR (fun x=>x p) 0 :=
  realizes_input (fun _ : Fin 1=>p)

theorem const_real {n : Nat} (b : Bool) : BR (n:=n) (fun _=>b) 0 := realizes_const (fun _ : Fin 1=>b)

theorem static_word {n m : Nat} (pin : Fin m → Bool ⊕ Fin n) :
    VR (fun x=>SignedTraceCircuit.pack (lanes pin x)) 0 := by
  convert lanes_real pin using 1
  funext x i
  exact pack_bit _ _

theorem slice {n m k : Nat} {f : Bits n → BitVec m} {B : Nat} (h : VR f B) (start : Nat) :
    VR (fun x=>(f x).extractLsb' start k) B := by
  let pin (i : Fin k) : Bool ⊕ Fin m := if H : start+i.val < m then .inr ⟨_,H⟩ else .inl false
  have hh := realizes_comp h (lanes_real pin)
  convert hh using 1
  · funext x i
    simp only [wordBits,BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and,lanes,pin]
    split
    · rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem bit {n m : Nat} {f : Bits n → BitVec m} {B : Nat} (h : VR f B) (j : Nat) :
    BR (fun x=>(f x).getLsbD j) B := by
  let pin (_ : Fin 1) : Bool ⊕ Fin m := if H : j < m then .inr ⟨_,H⟩ else .inl false
  have hh := realizes_comp h (lanes_real pin)
  convert hh using 1
  · funext x i
    simp only [lanes,pin]
    split
    · rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem eqWord {n m A B : Nat} {f g : Bits n → BitVec m}
    (hf : VR f A) (hg : VR g B) : BR (fun x=>f x == g x) (A+B+2*m) :=
  SignedTraceExtra.wordPred hf hg (realizes_wordEq m)

theorem constWord {n m : Nat} (v : BitVec m) : VR (n:=n) (fun _=>v) 0 :=
  realizes_const (wordBits v)

theorem checkRecord {n w tw : Nat} (serial : Nat) (hs : serial < 2^tw)
    (rec : Bits n → BitVec (2+3*w+tw)) (hr : VR rec 0) :
    BR (fun x=>decide (rawRecordOK serial (rec x))) (20*(w+tw+1)) := by
  have ha := bit hr 0
  have hw := bit hr 1
  have ht : VR (fun x=>(rec x).extractLsb' (2+w) tw) 0 := slice hr _
  have hs' := realizes_eqConst ht (BitVec.ofNat tw serial)
  have hnew : VR (fun x=>(rec x).extractLsb' (2+2*w+tw) w) 0 := slice hr _
  have hold : VR (fun x=>(rec x).extractLsb' (2+w+tw) w) 0 := slice hr _
  have hread := realizes_or hw (eqWord hnew hold)
  have hboth := realizes_and hs' hread
  have hzero := realizes_eqConst hr 0
  have hfinal := realizes_applyMux ha hboth hzero
  have he : (fun x (_ : Fin 1)=>if (rec x).getLsbD 0 then
      ((rec x).extractLsb' (2+w) tw == BitVec.ofNat tw serial) &&
      ((rec x).getLsbD 1 || ((rec x).extractLsb' (2+2*w+tw) w == (rec x).extractLsb' (2+w+tw) w))
      else rec x == 0) = fun x _=>decide (rawRecordOK serial (rec x)) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    cases h : (rec x).getLsbD 0
    · simp only [rawRecordOK,h,Bool.false_eq_true,ite_false,beq_iff_eq,decide_eq_true_eq]
    · simp only [h,if_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,rawRecordOK,decide_eq_true_eq]
      have ht : (rec x).extractLsb' (2+w) tw = BitVec.ofNat tw serial ↔
          ((rec x).extractLsb' (2+w) tw).toNat=serial := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hs]
      rw [ht]
      cases (rec x).getLsbD 1 <;> simp
  rw [he] at hfinal
  exact realizes_mono hfinal (by omega)

theorem prefix_adj {α : Type*} (l : List (Option α)) :
    optionPrefix l ↔ ∀ (j : Nat) (h : j+1 < l.length),
      (l[j]'(by omega)).isSome = false → (l[j+1]'h).isSome = false := by
  induction l with
  | nil => simp [optionPrefix]
  | cons a l ih =>
    cases l with
    | nil => simp [optionPrefix]
    | cons b l =>
      rw [optionPrefix]
      constructor
      · rintro ⟨h0,hrest⟩ j hj h
        cases j with
        | zero => exact h0 h
        | succ j =>
          have H := ih.mp hrest j (by simpa using hj)
          exact H h
      · intro h
        refine ⟨h 0 (by simp), ih.mpr ?_⟩
        intro j hj hh
        exact h (j+1) (by simpa using hj) hh

theorem prefix_ofFn {α : Type*} {k : Nat} (f : Fin k → Option α) :
    optionPrefix (List.ofFn f) ↔ ∀ j : Fin k, ∀ h : j.val+1 < k,
      (f j).isSome=false → (f ⟨j.val+1,h⟩).isSome=false := by
  rw [prefix_adj]
  constructor
  · intro h j hj
    have H := h j.val (by simpa using hj)
    rw [List.getElem_ofFn,List.getElem_ofFn] at H
    exact H
  · intro h j hj
    have h' : j+1 < k := by simpa using hj
    simpa only [List.getElem_ofFn] using h ⟨j,by omega⟩ h'

theorem event_active {w tw : Nat} (r : BitVec (2+3*w+tw)) :
    (TaggedRaw.decodeEvent r).isSome = r.getLsbD 0 := by
  cases h : r.getLsbD 0 <;> simp only [TaggedRaw.decodeEvent,h,ite_false,ite_true,Bool.false_eq_true,Option.isSome_none,Option.isSome_some]

theorem prefixBool {n k : Nat} (f : Fin k → Bits n → Bool) (h : ∀ i, BR (f i) 0) :
    BR (fun x=>decide (∀ i : Fin k, ∀ hj : i.val+1 < k,
      f i x=false → f ⟨i.val+1,hj⟩ x=false)) (3*k) := by
  let F (x : Bits n) (i : Fin k) : Bool :=
    if hj : i.val+1 < k then f i x || !f ⟨i.val+1,hj⟩ x else true
  have hf (i : Fin k) : BR (fun x=>F x i) 2 := by
    by_cases hj : i.val+1 < k
    · simpa only [F,hj,dite_true] using realizes_or (h i) (realizes_not (h ⟨i.val+1,hj⟩))
    · simp only [F,hj,dite_false]
      exact realizes_mono (const_real true) (by omega)
  have hh := realizes_all F 2 hf
  have he : (fun x (_ : Fin 1)=>decide (∀ i : Fin k, ∀ hj : i.val+1 < k, f i x=false → f ⟨i.val+1,hj⟩ x=false)) = (fun x (_ : Fin 1)=>decide (∀ i, F x i=true)) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply forall_congr'
    intro j
    by_cases hj : j.val+1 < k
    · simp only [F,hj,dite_true,Bool.or_eq_true,Bool.not_eq_true',forall_true_left]
      cases f j x <;> simp
    · simp [F,hj]
  change realizes _ _
  rw [he]
  simpa only [Nat.mul_comm 3 k] using hh

theorem row_active {r a w : Nat} {program advice : List (Option (Word w) × Word w)}
    {iw : Nat} {addr : Fin iw → Option (Word w)} {cap : Nat}
    (row : Row r a w program advice iw addr cap) :
    (decodeRow r a w program advice iw addr cap row).isSome = row.getLsbD 0 := by
  cases h : row.getLsbD 0 <;> simp only [decodeRow,h,ite_false,ite_true,Option.isSome_none,Option.isSome_some,Bool.false_eq_true]

theorem rowMask {n r a w : Nat} {program advice : List (Option (Word w) × Word w)}
    {iw : Nat} {addr : Fin iw → Option (Word w)} {cap : Nat}
    (i : Fin cap) (row : Bits n → Row r a w program advice iw addr cap)
    (hr : VR row 0) :
    BR (fun x=>decide (rawRowOK r a w program advice iw addr cap i (row x)))
      ((100+100*r+100*a)*(w+timeWidth a w program advice iw addr cap+1)) := by
  let tw := timeWidth a w program advice iw addr cap
  let rr (j : Fin (slots a)) := fun x=>slotAt r a w program advice iw addr cap (row x) j
  have hrr (j : Fin (slots a)) : VR (rr j) 0 := slice hr _
  have hrs (j : Fin (slots a)) : BR (fun x=>decide (rawRecordOK (initCount w program advice iw addr+i.val*slots a+j.val) (rr j x))) (20*(w+tw+1)) := by
    apply checkRecord
    · apply serial_fits
      have h := Nat.mul_le_mul_right (slots a) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      omega
    · exact hrr j
  have hchecks := realizes_all (fun x j=>decide (rawRecordOK (initCount w program advice iw addr+i.val*slots a+j.val) (rr j x))) _ hrs
  have hp := prefixBool (fun j x=>(rr j x).getLsbD 0) (fun j=>bit (hrr j) 0)
  have hc : VR (fun x=>(row x).extractLsb' 2 w) 0 := slice hr _
  have hchoice := realizes_or (bit hr 1) (realizes_eqConst hc 0)
  have hboth := realizes_and hchoice (realizes_and hp hchecks)
  have hz := realizes_eqConst hr 0
  have hf := realizes_applyMux (bit hr 0) hboth hz
  have he : (fun x (_ : Fin 1)=>if (row x).getLsbD 0 then
      ((row x).getLsbD 1 || ((row x).extractLsb' 2 w == 0)) &&
      (decide (∀ j : Fin (slots a), ∀ hj : j.val+1 < slots a,
        (rr j x).getLsbD 0=false → (rr ⟨j.val+1,hj⟩ x).getLsbD 0=false) &&
       decide (∀ j, decide (rawRecordOK (initCount w program advice iw addr+i.val*slots a+j.val) (rr j x))=true))
      else row x == 0)=fun x _=>decide (rawRowOK r a w program advice iw addr cap i (row x)) := by
    funext x j
    apply Bool.eq_iff_iff.mpr
    cases h : (row x).getLsbD 0
    · simp only [rawRowOK,h,ite_false,Bool.false_eq_true,beq_iff_eq,decide_eq_true_eq]
    · simp only [h,if_true,rawRowOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
      rw [show optionPrefix (decodeSlots r a w program advice iw addr cap (row x)) ↔
        ∀ j : Fin (slots a), ∀ hj : j.val+1 < slots a, (rr j x).getLsbD 0=false → (rr ⟨j.val+1,hj⟩ x).getLsbD 0=false by
          unfold decodeSlots
          rw [prefix_ofFn]
          simp only [event_active,rr]]
      cases (row x).getLsbD 1 <;> simp [rr]
  rw [he] at hf
  apply realizes_mono hf
  simp only [rowWidth,accessWidth,stateWidth,slots,tw]
  nlinarith

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
open Classical
noncomputable section

theorem packedSliceLeft {m k : Nat} (a : Bits m) (b : Bits k) :
    (SignedTraceCircuit.pack (Fin.append a b)).extractLsb' 0 m = SignedTraceCircuit.pack a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add]
  rw [show (SignedTraceCircuit.pack (Fin.append a b)).getLsbD i =
    Fin.append a b ((⟨i,hi⟩ : Fin m).castAdd k) from pack_bit (Fin.append a b) ((⟨i,hi⟩ : Fin m).castAdd k),Fin.append_left]
  exact (pack_bit a ⟨i,hi⟩).symm

theorem packedSliceRight {m k : Nat} (a : Bits m) (b : Bits k) :
    (SignedTraceCircuit.pack (Fin.append a b)).extractLsb' m k = SignedTraceCircuit.pack b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [show (SignedTraceCircuit.pack (Fin.append a b)).getLsbD (m+i) =
    Fin.append a b (Fin.natAdd m (⟨i,hi⟩ : Fin k)) from pack_bit (Fin.append a b) (Fin.natAdd m (⟨i,hi⟩ : Fin k)),Fin.append_right]
  exact (pack_bit b ⟨i,hi⟩).symm

theorem rowStepReal (r a : Nat) (processor : Proc r a) (haltExpr : Expr r a) :
    ∃ K : Nat, ∀ (n w tw clock : Nat) (row : Bits n → BitVec (rawWidth r a w tw)), VR row 0 →
      BR (fun x=>checkStep processor haltExpr clock (rowEntry r a w tw (row x))
        (rowExit r a w tw (row x)) (rowChoice r a w tw (row x)) (rowRecords r a (fun _=>tw) w (row x)))
        (K*TaggedRow.budget w) := by
  obtain ⟨K,hK⟩ := canonicalRowStep_cheap r a processor haltExpr
  refine ⟨K,?_⟩
  intro n w tw clock row hr
  have he := eraseTime_circuit r a w tw
  have hE : VR (fun x=>eraseTime r a w tw (row x)) 0 := by
    have H := realizes_comp hr he
    have hpack (x : Bits n) : SignedTraceCircuit.pack (wordBits (row x))=row x := pack_inverse _
    simpa only [hpack,Nat.add_zero] using H
  have hp := realizes_parallel hE (realizes_const (n:=n) (wordBits (BitVec.ofNat w clock)))
  have h := realizes_comp hp (hK w)
  have H : (fun x (_ : Fin 1)=>checkStepWord processor haltExpr
      (canonicalClock r a w (Fin.append (wordBits (eraseTime r a w tw (row x))) (wordBits (BitVec.ofNat w clock))))
      (rowEntry r a w 0 (canonicalLocalRow r a w (Fin.append (wordBits (eraseTime r a w tw (row x))) (wordBits (BitVec.ofNat w clock)))))
      (rowExit r a w 0 (canonicalLocalRow r a w (Fin.append (wordBits (eraseTime r a w tw (row x))) (wordBits (BitVec.ofNat w clock)))))
      (rowChoice r a w 0 (canonicalLocalRow r a w (Fin.append (wordBits (eraseTime r a w tw (row x))) (wordBits (BitVec.ofNat w clock)))))
      (rowRecords r a (fun _=>0) w (canonicalLocalRow r a w (Fin.append (wordBits (eraseTime r a w tw (row x))) (wordBits (BitVec.ofNat w clock)))))) =
    (fun x (_ : Fin 1)=>checkStep processor haltExpr clock (rowEntry r a w tw (row x))
        (rowExit r a w tw (row x)) (rowChoice r a w tw (row x)) (rowRecords r a (fun _=>tw) w (row x))) := by
    funext x i
    unfold canonicalClock canonicalLocalRow
    simp only [packedSliceLeft,packedSliceRight]
    have h1 : SignedTraceCircuit.pack (wordBits (eraseTime r a w tw (row x)))=eraseTime r a w tw (row x) := pack_inverse _
    have h2 : SignedTraceCircuit.pack (wordBits (BitVec.ofNat w clock))=BitVec.ofNat w clock := pack_inverse _
    rw [h1,h2]
    exact eraseTime_checkStep r a w tw processor haltExpr clock (row x)
  change realizes _ _
  rw [← H]
  simpa only [Nat.add_zero,Nat.zero_add,wordBits,pack_inverse] using h

theorem prefix_append_right {α : Type*} (l t : List (Option α)) (h : optionPrefix (l++t)) : optionPrefix t := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih (optionPrefix_tail h)

theorem rowRecords_exact {r a w : Nat} {program advice : List (Option (Word w) × Word w)}
    {iw : Nat} {addr : Fin iw → Option (Word w)} {cap : Nat}
    (row : Row r a w program advice iw addr cap)
    (hp : optionPrefix (decodeSlots r a w program advice iw addr cap row)) :
    rowRecords r a (fun _=>timeWidth a w program advice iw addr cap) w row =
      (decodeSlots r a w program advice iw addr cap row).filterMap id := by
  let tw := timeWidth a w program advice iw addr cap
  let fs : List (BF (fun w=>rawWidth r a w tw) × EF (fun w=>rawWidth r a w tw)) :=
    List.ofFn fun i : Fin (slots a) =>
      ((fun w x=>(rowAccess r a w tw (SignedTraceCircuit.pack x) i).getLsbD 0),
       (fun w x=>TaggedRow.decodeEvent (rowAccess r a w tw (SignedTraceCircuit.pack x) i)))
  let x := wordBits row
  have he : fs.map (fun f=>if f.1 w x then some (f.2 w x) else none) =
      decodeSlots r a w program advice iw addr cap row := by
    unfold fs decodeSlots
    rw [List.map_ofFn]
    congr 1
    funext i
    have hpack : SignedTraceCircuit.pack (wordBits row)=row := pack_inverse _
    simp only [Function.comp_def,x,hpack,rowAccess,slotAt,tw,accessWidth]
    unfold TaggedRaw.decodeEvent TaggedRow.decodeEvent
    rfl
  have hp' : optionPrefix (fs.map (fun f=>if f.1 w x then some (f.2 w x) else none)) := he.symm ▸ hp
  have hd : ∀ pre post f, fs=pre++f::post → f.1 w x=false → ∀ g∈post,g.1 w x=false := by
    intro pre post f hs hf g hg
    rw [hs,List.map_append,List.map_cons,hf,if_neg (by decide : ¬ false=true)] at hp'
    have ht : optionPrefix (none::post.map (fun f=>if f.1 w x then some (f.2 w x) else none)) := by
      exact prefix_append_right _ _ hp'
    have he := optionPrefix_none_filter _ ht
    have hm : (if g.1 w x then some (g.2 w x) else none) ∈
        none::post.map (fun f=>if f.1 w x then some (f.2 w x) else none) :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
    by_contra hn
    have hg' : g.1 w x=true := by cases h : g.1 w x <;> simp_all
    rw [hg',if_pos rfl] at hm
    have hv : g.2 w x ∈ (none::post.map (fun f=>if f.1 w x then some (f.2 w x) else none)).filterMap id := List.mem_filterMap.mpr ⟨some (g.2 w x),hm,rfl⟩
    rw [he] at hv
    exact List.not_mem_nil hv
  have H := decodePrefix_eq_filterMap fs w x hd
  have H' : fs.filterMap (fun f=>if f.1 w x then some (f.2 w x) else none) =
      (fs.map (fun f=>if f.1 w x then some (f.2 w x) else none)).filterMap id := by simp [List.filterMap_map,Function.comp_def]
  rw [H',he] at H
  exact H

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
open Classical
noncomputable section
theorem initRecordReal {n w tw : Nat} (serial : Nat) (hs : serial < 2^tw)
    (rec : Bits n → BitVec (2+3*w+tw)) (hr : VR rec 0)
    (addr : Word w) (value : Bits n → Word w) (hv : VR value 0) :
    BR (fun x=>decide (rawRecordOK serial (rec x) ∧ ∃ e,
      TaggedRaw.decodeEvent (rec x)=some e ∧ eventCommand e=(addr,some (value x))))
      (40*(w+tw+1)) := by
  have hmask := checkRecord serial hs rec hr
  have hactive := bit hr 0
  have hwrite := bit hr 1
  have ha : VR (fun x=>(rec x).extractLsb' 2 w) 0 := slice hr _
  have hnew : VR (fun x=>(rec x).extractLsb' (2+2*w+tw) w) 0 := slice hr _
  have hh := realizes_and hmask (realizes_and hactive (realizes_and hwrite (realizes_and
    (realizes_eqConst ha addr) (eqWord hnew hv))))
  have he : (fun x (_ : Fin 1)=> decide (rawRecordOK serial (rec x)) &&
      ((rec x).getLsbD 0 && ((rec x).getLsbD 1 &&
      (((rec x).extractLsb' 2 w == addr) && ((rec x).extractLsb' (2+2*w+tw) w == value x))))) =
    fun x _=>decide (rawRecordOK serial (rec x) ∧ ∃ e,
      TaggedRaw.decodeEvent (rec x)=some e ∧ eventCommand e=(addr,some (value x))) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    apply and_congr_right
    intro _
    unfold TaggedRaw.decodeEvent
    cases ha : (rec x).getLsbD 0 <;> cases hw : (rec x).getLsbD 1 <;>
      simp only [ha,hw,ite_false,ite_true,Bool.false_eq_true,false_and,true_and,
        Option.some.injEq,exists_eq_left',eventCommand,Prod.mk.injEq,Option.some_ne_none,and_false] <;> simp
  rw [he] at hh
  exact realizes_mono hh (by omega)

theorem resetRegReal {n r a w iw : Nat} (resetExpr : Register r → Expr r a)
    (program advice : List (Option (Word w) × Word w)) (resetSource : Register r → Option (Fin 3 × Nat))
    (u : Bits n → Input w iw) (hu : ∀ i, VR (fun x=>u x i) 0) (j : Register r) :
    VR (fun x=>registerAt r w (initialState r a w resetExpr program advice iw resetSource (u x)) j) 0 := by
  simp only [initialState,registerAt_registerState]
  cases h : resetSource j with
  | none => simp only [h,Option.bind_none,Option.getD_none]; exact constWord _
  | some p =>
    rcases p with ⟨b,i⟩
    simp only [h,Option.bind_some,sourceWord]
    have hb : b.val = 0 ∨ b.val=1 ∨ b.val=2 := by have := b.isLt; omega
    rcases hb with hi|hi|hi
    · simp only [hi]
      exact constWord _
    · simp only [hi]
      by_cases H : i < iw
      · have he (x : Bits n) : (List.ofFn (u x))[i]?=some (u x ⟨i,H⟩) := by
          rw [List.getElem?_eq_getElem (by simpa using H),List.getElem_ofFn]
        simp only [he,Option.getD_some]
        exact hu _
      · have he (x : Bits n) : (List.ofFn (u x))[i]?=none :=
          List.getElem?_eq_none (by simpa using Nat.le_of_not_gt H)
        simp only [he,Option.getD_none]
        exact constWord _
    · simp only [hi]
      exact constWord _

theorem initAllReal {n r a w iw : Nat} (program advice : List (Option (Word w) × Word w))
    (addr : Fin iw → Option (Word w))
    (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) (cap : Nat)
    (u : Bits n → Input w iw) (hu : ∀ i, VR (fun x=>u x i) 0)
    (t : Bits n → Trace r a w program advice iw addr cap)
    (ht : ∀ i, VR (fun x=>(t x).1 i) 0) :
    BR (fun x=>decide (rawInitOK r a w program advice iw addr initOrder cap (u x) (t x)))
      (initCount w program advice iw addr*(40*(w+timeWidth a w program advice iw addr cap+1)+1)) := by
  let tw := timeWidth a w program advice iw addr cap
  let M := initCount w program advice iw addr
  let F (x : Bits n) (i : Fin M) : Bool :=
    let src := (writes w program advice iw addr).get (initOrder i)
    decide (rawRecordOK i.val ((t x).1 i) ∧ ∃ e,
      TaggedRaw.decodeEvent ((t x).1 i)=some e ∧ eventCommand e=(src.1,some (Sum.elim id (u x) src.2)))
  have hF (i : Fin M) : BR (fun x=>F x i) (40*(w+tw+1)) := by
    unfold F
    apply initRecordReal
    · apply serial_fits
      have := i.isLt
      omega
    · exact ht i
    · cases h : ((writes w program advice iw addr).get (initOrder i)).2
      · simp only [h,Sum.elim_inl]
        exact constWord _
      · simp only [h,Sum.elim_inr]
        exact hu _
  have h := realizes_all F _ hF
  have he : (fun x (_ : Fin 1)=>decide (∀ i, F x i=true)) =
      fun x _=>decide (rawInitOK r a w program advice iw addr initOrder cap (u x) (t x)) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,F,rawInitOK,initWrites,List.get_ofFn]
    rfl
  rw [he] at h
  exact h

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
open Classical
noncomputable section

def cfgDecode (r w : Nat) (x : Bits ((r+1)*w+1)) : Configuration r w :=
  (registerState r w (fun j=>SignedTraceExtra.pickWord (fun i : Fin ((r+1)*w)=>x (i.castAdd 1)) j),
    x (Fin.natAdd ((r+1)*w) 0))

theorem cfgDecodeReg (r w : Nat) (x : Bits ((r+1)*w+1)) (j : Register r) :
    registerAt r w (cfgDecode r w x).1 j =
      SignedTraceExtra.pickWord (fun i : Fin ((r+1)*w)=>x (i.castAdd 1)) j :=
  registerAt_registerState _ _ _ _

theorem cfgAcceptReal (r a : Nat) (haltExpr acceptExpr : Expr r a) :
    ∃ K : Nat, ∀ n w (f : Bits n → Configuration r w)
      (hr : ∀ j, VR (fun x=>registerAt r w (f x).1 j) 0)
      (hs : BR (fun x=>(f x).2) 0),
      BR (fun x=>accepted r a w haltExpr acceptExpr (f x)) (K*TaggedRow.budget w) := by
  have H := acceptedCheap (n:=fun w=>(r+1)*w+1) (r:=r) (a:=a) (cfgDecode r) haltExpr acceptExpr
    (fun j=>⟨0,fun w=>by
       have h := realizes_comp (realizes_input (fun i : Fin ((r+1)*w)=>i.castAdd 1)) (SignedTraceExtra.pick_real (w:=w) j)
       have he : (fun x : Bits ((r+1)*w+1)=>wordBits (registerAt r w (cfgDecode r w x).1 j)) =
           (fun x=>wordBits (SignedTraceExtra.pickWord (fun i : Fin ((r+1)*w)=>x (i.castAdd 1)) j)) := by
         funext x; rw [cfgDecodeReg]
       change realizes (fun x=>wordBits (registerAt r w (cfgDecode r w x).1 j)) _
       rw [he]
       simpa using h⟩)
    ⟨0,fun w=>by change BR (fun x=>x (Fin.natAdd ((r+1)*w) 0)) _; simpa using pin_real (Fin.natAdd ((r+1)*w) 0)⟩
  obtain ⟨K,hK⟩ := H
  refine ⟨K,?_⟩
  intro n w f hr hs
  have hF := realizes_fin_family (fun j : Register r=>fun x=>wordBits (registerAt r w (f x).1 j)) (fun _=>0) hr
  have hP := realizes_parallel hF hs
  have h := realizes_comp hP (hK w)
  have he (x : Bits n) : cfgDecode r w (Fin.append (flatten (fun j : Register r=>wordBits (registerAt r w (f x).1 j)))
      (fun _ : Fin 1=>(f x).2))=f x := by
    apply Prod.ext
    · apply register_ext
      intro j
      rw [cfgDecodeReg]
      have h' : (fun i : Fin ((r+1)*w)=>
          Fin.append (flatten (fun j : Register r=>wordBits (registerAt r w (f x).1 j))) (fun _ : Fin 1=>(f x).2) (i.castAdd 1)) =
          flatten (fun j : Register r=>wordBits (registerAt r w (f x).1 j)) := by
        funext i; exact Fin.append_left _ _ _
      rw [h',SignedTraceExtra.pick_flat]
    · simp only [cfgDecode,Fin.append_right]
  simpa only [Finset.sum_const_zero,Nat.zero_add,Nat.add_zero,he] using h

theorem cfgEqReal {n r w : Nat} (f g : Bits n → Configuration r w)
    (hf : ∀ j, VR (fun x=>registerAt r w (f x).1 j) 0)
    (hg : ∀ j, VR (fun x=>registerAt r w (g x).1 j) 0)
    (hfs : BR (fun x=>(f x).2) 0) (hgs : BR (fun x=>(g x).2) 0) :
    BR (fun x=>decide (f x=g x)) ((r+1)*(2*w+1)+2) := by
  have hreg := realizes_all (fun x j=>registerAt r w (f x).1 j == registerAt r w (g x).1 j) (2*w)
    (fun j=>by simpa using eqWord (hf j) (hg j))
  have h := realizes_and hreg (realizes_boolEq hfs hgs)
  have he : (fun x (_ : Fin 1)=>decide (∀ j, (registerAt r w (f x).1 j == registerAt r w (g x).1 j)=true) &&
      ((f x).2 == (g x).2)) = fun x _=>decide (f x=g x) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨h,hs⟩
      exact Prod.ext (register_ext h) hs
    · intro H
      rw [H]
      exact ⟨fun _=>rfl,rfl⟩
  rw [he] at h
  simpa [Nat.add_assoc] using h

def scanBit {n : Nat} (l : List ((Bits n → Bool) × (Bits n → Bool))) (x : Bits n) (b : Bool) : Bool :=
  l.foldl (fun prev p=>if p.1 x then p.2 x else prev) b

theorem scanBitReal {n : Nat} {f : Bits n → Bool} {A B : Nat}
    (hf : BR f A) (l : List ((Bits n → Bool) × (Bits n → Bool)))
    (hl : ∀ p ∈ l, BR p.1 0 ∧ BR p.2 B) :
    BR (fun x=>scanBit l x (f x)) (A+l.length*(B+3)) := by
  let inp (x : Bits (n+1)) : Bits n := fun i=>x (i.castAdd 1)
  let old (x : Bits (n+1)) : Bool := x (Fin.natAdd n 0)
  let stage (p : (Bits n → Bool) × (Bits n → Bool)) : Bits (n+1) → Bits (n+1) := fun x=>
    Fin.append (inp x) (fun _ : Fin 1=>if p.1 (inp x) then p.2 (inp x) else old x)
  let fs := l.map (fun p=>(stage p,B+3))
  have hinit := realizes_parallel (realizes_input (n:=n) (m:=n) id) hf
  have hfs : ∀ t∈fs, realizes t.1 t.2 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have h1 := realizes_comp (realizes_input (fun i : Fin n=>i.castAdd 1)) (hl p hp).1
    have h2 := realizes_comp (realizes_input (fun i : Fin n=>i.castAdd 1)) (hl p hp).2
    have h3 := realizes_applyMux h1 h2 (pin_real (Fin.natAdd n 0))
    simpa only [stage,inp,old,Nat.zero_add,Nat.add_zero] using
      realizes_parallel (realizes_input (fun i : Fin n=>i.castAdd 1)) h3
  have h := realizes_stages hinit fs hfs
  have hfold (x : Bits n) (b : Bool) :
      fs.foldl (fun y p=>p.1 y) (Fin.append x (fun _ : Fin 1=>b)) =
        Fin.append x (fun _ : Fin 1=>scanBit l x b) := by
    unfold fs scanBit
    clear h hfs hinit hl hf
    induction l generalizing b with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons,List.foldl_cons]
      have he : stage p (Fin.append x (fun _ : Fin 1=>b)) =
          Fin.append x (fun _ : Fin 1=>if p.1 x then p.2 x else b) := by
        simp only [stage,inp,old,Fin.append_left,Fin.append_right]
      rw [he]
      exact ih _
  have h' := realizes_select h (fun _ : Fin 1=>Fin.natAdd n 0)
  have he : (fun x (_ : Fin 1)=> (fs.foldl (fun y p=>p.1 y) (Fin.append x (fun _ : Fin 1=>f x))) (Fin.natAdd n 0)) =
      fun x _=>scanBit l x (f x) := by
    funext x j
    rw [hfold,Fin.append_right]
  simp only [id_eq] at h'
  rw [he] at h'
  simpa [fs,List.map_map,Function.comp_def,Nat.mul_comm] using h'

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section

theorem lastFold {α β : Type*} (f : α→β) (l : List α) (b : β) :
    l.foldl (fun _ a=>f a) b = (l.getLast?.map f).getD b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons,ih]
    cases l with
    | nil => rfl
    | cons c l =>
      rw [List.getLast?_cons_cons]
      cases H : (c::l).getLast? with
      | none => simp at H
      | some v => rfl

theorem filterFold {α β : Type*} (f : α→β) (l : List (Option α)) (b : β) :
    l.foldl (fun acc a=>(a.map f).getD acc) b =
      (l.filterMap id).foldl (fun _ a=>f a) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

variable {r a w : Nat}
variable {program advice : List (Option (Word w) × Word w)} {iw : Nat}
variable {addr : Fin iw → Option (Word w)} {cap : Nat}
local notation "TW" => timeWidth a w program advice iw addr cap
local notation "RW" => Row r a w program advice iw addr cap
local notation "TR" => Trace r a w program advice iw addr cap

theorem rawFinal_fold (start : Configuration r w) (t : TR) :
    finalConfig r w start (decodeSteps r a w program advice iw addr cap t) =
      (List.ofFn (fun i : Fin cap=>t.2 i)).foldl (fun acc row=>
        if row.getLsbD 0 then rowExit r a w TW row else acc) start := by
  have H := filterFold (fun s : Step r w=>s.2.2.1) (decodeRows r a w program advice iw addr cap t) start
  rw [lastFold] at H
  have hF : (Option.map (fun s : Step r w=>s.2.2.1) (decodeSteps r a w program advice iw addr cap t).getLast?).getD start = finalConfig r w start (decodeSteps r a w program advice iw addr cap t) := by
    unfold finalConfig; cases (decodeSteps r a w program advice iw addr cap t).getLast? <;> rfl
  change _ = (Option.map (fun s : Step r w=>s.2.2.1) (decodeSteps r a w program advice iw addr cap t).getLast?).getD start at H
  rw [hF] at H
  rw [← H]
  unfold decodeRows
  have he : (List.ofFn fun i : Fin cap=>decodeRow r a w program advice iw addr cap (t.2 i)) = (List.ofFn t.2).map (decodeRow r a w program advice iw addr cap) := by
    simp only [List.map_ofFn,Function.comp_def]
  rw [he,List.foldl_map]
  congr 1
  funext acc row
  unfold decodeRow rowExit
  cases h : row.getLsbD 0 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some]

theorem scan_rawFinal {n : Nat} (start : Bits n → Configuration r w) (t : Bits n → TR)
    (f : Configuration r w → Bool) (x : Bits n) :
    scanBit (List.ofFn (fun i : Fin cap=>((fun x : Bits n=>(t x).2 i |>.getLsbD 0),fun x=>f (rowExit r a w TW ((t x).2 i))))) x (f (start x)) =
      f (finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))) := by
  rw [rawFinal_fold]
  unfold scanBit
  have he : (List.ofFn (fun i : Fin cap=>((fun x : Bits n=>(t x).2 i |>.getLsbD 0),fun x=>f (rowExit r a w TW ((t x).2 i))))).map
      (fun p=>(p.1 x,p.2 x)) =
      (List.ofFn (fun i : Fin cap=>(t x).2 i)).map (fun row=>(row.getLsbD 0,f (rowExit r a w TW row))) := by
    simp only [List.map_ofFn,Function.comp_def]
  have H (l : List RW) (start : Configuration r w) :
      (l.map (fun row=>(row.getLsbD 0,f (rowExit r a w TW row)))).foldl
        (fun prev p=>if p.1 then p.2 else prev) (f start) =
      f (l.foldl (fun acc row=>if row.getLsbD 0 then rowExit r a w TW row else acc) start) := by
    induction l generalizing start with
    | nil => rfl
    | cons row l ih =>
      simp only [List.map_cons,List.foldl_cons]
      cases h : row.getLsbD 0 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] <;> apply ih
  rw [← List.foldl_map (f:=fun p : (Bits n → Bool) × (Bits n → Bool)=>(p.1 x,p.2 x))
    (g:=fun prev p=>if p.1 then p.2 else prev),he]
  exact H _ _

theorem rowConfigPins {n : Nat} (row : Bits n → RW) (hr : VR row 0) :
    (∀ j : Register r, VR (fun x=>registerAt r w (rowEntry r a w TW (row x)).1 j) 0) ∧
    BR (fun x=>(rowEntry r a w TW (row x)).2) 0 ∧
    (∀ j : Register r, VR (fun x=>registerAt r w (rowExit r a w TW (row x)).1 j) 0) ∧
    BR (fun x=>(rowExit r a w TW (row x)).2) 0 := by
  have he : VR (fun x=>(rowEntry r a w TW (row x)).1) 0 := slice hr _
  have hx : VR (fun x=>(rowExit r a w TW (row x)).1) 0 := slice hr _
  exact ⟨fun j=>slice he _,bit hr _,fun j=>slice hx _,bit hr _⟩

def localRowChecks (processor : Proc r a) (haltExpr : Expr r a) (start : Configuration r w) (t : TR) : Prop :=
    ∀ i : Fin cap, (t.2 i).getLsbD 0=true →
      checkStep processor haltExpr i.val (rowEntry r a w TW (t.2 i))
        (rowExit r a w TW (t.2 i)) (rowChoice r a w TW (t.2 i))
        (rowRecords r a (fun _=>TW) w (t.2 i)) = true ∧
      rowEntry r a w TW (t.2 i) =
        (if h : i.val=0 then start else rowExit r a w TW (t.2 ⟨i.val-1,by omega⟩))

theorem decodedRow_exact (i : Fin cap) (row : RW)
    (hmask : rawRowOK r a w program advice iw addr cap i row) (hactive : row.getLsbD 0=true) :
    decodeRow r a w program advice iw addr cap row = some
      (rowEntry r a w TW row,rowChoice r a w TW row,rowExit r a w TW row,
       rowRecords r a (fun _=>TW) w row) := by
  have hp : optionPrefix (decodeSlots r a w program advice iw addr cap row) := by
    simp only [rawRowOK,hactive,ite_true] at hmask
    exact hmask.2.1
  rw [rowRecords_exact row hp]
  simp only [decodeRow,hactive,ite_true,rowEntry,rowExit,rowChoice]

theorem rowChecks_iff (processor : Proc r a) (haltExpr : Expr r a)
    (start : Configuration r w) (t : TR)
    (hm : ∀ i,rawRowOK r a w program advice iw addr cap i (t.2 i))
    (hp : optionPrefix (decodeRows r a w program advice iw addr cap t)) :
    localRowChecks processor haltExpr start t ↔
      localChronology r a w processor haltExpr 0 start
        (finalConfig r w start (decodeSteps r a w program advice iw addr cap t))
        (decodeSteps r a w program advice iw addr cap t) := by
  let ss := decodeSteps r a w program advice iw addr cap t
  have hb : ss.length≤cap := decodeSteps_length_le r a w program advice iw addr cap t
  have H (i : Fin cap) : decodeRow r a w program advice iw addr cap (t.2 i)=ss[i.val]? :=
    decodeRows_alignment r a w program advice iw addr cap t hp i
  have hd (i : Fin cap) (h : (t.2 i).getLsbD 0=true) :
      ss[i.val]? = some (rowEntry r a w TW (t.2 i),rowChoice r a w TW (t.2 i),
        rowExit r a w TW (t.2 i),rowRecords r a (fun _=>TW) w (t.2 i)) :=
    (H i).symm.trans (decodedRow_exact i _ (hm i) h)
  have hlen (i : Fin cap) : (t.2 i).getLsbD 0=true ↔ i.val < ss.length := by
    rw [← row_active (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap),H]
    by_cases hi : i.val<ss.length
    · rw [List.getElem?_eq_getElem hi]; simp [hi]
    · rw [List.getElem?_eq_none (by omega)]; simp [hi]
  have hget (i : Fin cap) (hi : i.val<ss.length) :
      ss[i.val] = (rowEntry r a w TW (t.2 i),rowChoice r a w TW (t.2 i),
        rowExit r a w TW (t.2 i),rowRecords r a (fun _=>TW) w (t.2 i)) := by
    have h := hd i ((hlen i).mpr hi)
    rw [List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  change localRowChecks processor haltExpr start t ↔ localChronology r a w processor haltExpr 0 start (finalConfig r w start ss) ss
  rw [localChronology_iff_checks]
  constructor
  · intro h
    refine ⟨rfl,?_⟩
    intro i
    let j : Fin cap := ⟨i.val,by have := i.isLt; omega⟩
    have H0 := h j ((hlen j).mpr i.isLt)
    have he := (checkStep_spec processor haltExpr j.val _ _ _ _).mp H0.1
    have he' := hget j i.isLt
    rw [← he'] at he
    refine ⟨by simpa using he,?_⟩
    rw [he']
    by_cases hz : i.val=0
    · simpa [j,hz] using H0.2
    · have hpr := hget (⟨i.val-1,by omega⟩ : Fin cap) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
      simpa [j,hz,hpr] using H0.2
  · rintro ⟨_,hl⟩ i ha
    have hj := (hlen i).mp ha
    let j : Fin ss.length := ⟨i.val,hj⟩
    have H := hl j
    have he := hget i j.isLt
    rw [he] at H
    refine ⟨(checkStep_spec processor haltExpr i.val _ _ _ _).mpr (by simpa [j] using H.1),?_⟩
    by_cases hz : i.val=0
    · simpa [j,hz] using H.2
    · have hpr := hget (⟨i.val-1,by omega⟩ : Fin cap) (by exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj)
      simpa [j,hz,hpr] using H.2

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section

variable {r a w : Nat}
variable {program advice : List (Option (Word w) × Word w)} {iw : Nat}
variable {addr : Fin iw → Option (Word w)} {cap : Nat}
local notation "TW" => timeWidth a w program advice iw addr cap
local notation "TR" => Trace r a w program advice iw addr cap

def wideBudget (w tw : Nat) := (w+tw+1)*(Nat.clog 2 (w+1)+1)
theorem wb_ge (w tw : Nat) : w+tw+1 ≤ wideBudget w tw := by
  unfold wideBudget
  nlinarith
theorem budget_wb (w tw : Nat) : TaggedRow.budget w ≤ wideBudget w tw := by
  unfold TaggedRow.budget wideBudget
  apply Nat.mul_le_mul
  · omega
  · exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

theorem localChecksReal (r a : Nat) (processor : Proc r a) (haltExpr : Expr r a) :
    ∃ K : Nat, ∀ n w (program advice : List (Option (Word w) × Word w)) iw
      (addr : Fin iw → Option (Word w)) cap (start : Bits n → Configuration r w)
      (hsr : ∀ j, VR (fun x=>registerAt r w (start x).1 j) 0) (hss : BR (fun x=>(start x).2) 0)
      (t : Bits n → Trace r a w program advice iw addr cap)
      (ht : ∀ i, VR (fun x=>(t x).2 i) 0),
      BR (fun x=>decide (localRowChecks processor haltExpr (start x) (t x)))
      (cap*(K*wideBudget w (timeWidth a w program advice iw addr cap)+1)) := by
  obtain ⟨K,hK⟩ := rowStepReal r a processor haltExpr
  refine ⟨K+10*(r+1)+10,?_⟩
  intro n w program advice iw addr cap start hsr hss t ht
  let tw := timeWidth a w program advice iw addr cap
  let F (x : Bits n) (i : Fin cap) : Bool :=
    !((t x).2 i).getLsbD 0 || (checkStep processor haltExpr i.val
      (rowEntry r a w tw ((t x).2 i)) (rowExit r a w tw ((t x).2 i))
      (rowChoice r a w tw ((t x).2 i)) (rowRecords r a (fun _=>tw) w ((t x).2 i)) &&
      decide (rowEntry r a w tw ((t x).2 i) =
       (if h : i.val=0 then start x else rowExit r a w tw ((t x).2 ⟨i.val-1,by omega⟩))))
  have hF (i : Fin cap) : BR (fun x=>F x i) ((K+10*(r+1)+10)*wideBudget w tw) := by
    let row (x : Bits n) := (t x).2 i
    let prev (x : Bits n) : Configuration r w :=
      if h : i.val=0 then start x else rowExit r a w tw ((t x).2 ⟨i.val-1,by omega⟩)
    have H := rowConfigPins (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap) row (ht i)
    have hpr : ∀ j, VR (fun x=>registerAt r w (prev x).1 j) 0 := by
      intro j
      by_cases hi : i.val=0
      · simpa only [prev,hi,dite_true] using hsr j
      · simp only [prev,hi,dite_false]
        exact (rowConfigPins (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap) _ (ht ⟨i.val-1,by omega⟩)).2.2.1 j
    have hps : BR (fun x=>(prev x).2) 0 := by
      by_cases hi : i.val=0
      · simpa only [prev,hi,dite_true] using hss
      · simp only [prev,hi,dite_false]
        exact (rowConfigPins (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap) _ (ht ⟨i.val-1,by omega⟩)).2.2.2
    have he := cfgEqReal (fun x=>rowEntry r a w tw (row x)) prev H.1 hpr H.2.1 hps
    have hstep := hK n w tw i.val row (ht i)
    have h := realizes_or (realizes_not (bit (ht i) 0)) (realizes_and hstep he)
    apply realizes_mono h
    have hbudget := budget_wb w tw
    have hwb := wb_ge w tw
    nlinarith [Nat.mul_le_mul_left K hbudget,Nat.mul_le_mul_left (r+1) hwb]
  have H := realizes_all F _ hF
  have he : (fun x (_ : Fin 1)=>decide (∀ i, F x i=true)) = fun x _=>decide (localRowChecks processor haltExpr (start x) (t x)) := by
    funext x j
    apply Bool.eq_iff_iff.mpr
    unfold localRowChecks
    simp only [decide_eq_true_eq,F,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
    apply forall_congr'
    intro i
    cases h : ((t x).2 i).getLsbD 0 <;> simp [h,tw]
  rw [he] at H
  exact H

theorem prefixRowsReal {n : Nat} (t : Bits n → TR)
    (ht : ∀ i, VR (fun x=>(t x).2 i) 0) :
    BR (fun x=>decide (optionPrefix (decodeRows r a w program advice iw addr cap (t x)))) (3*cap) := by
  have H := prefixBool (fun i x=>((t x).2 i).getLsbD 0) (fun i=>bit (ht i) 0)
  have he : (fun x (_ : Fin 1)=>decide (∀ i : Fin cap, ∀ h : i.val+1<cap, ((t x).2 i).getLsbD 0=false →
      ((t x).2 ⟨i.val+1,h⟩).getLsbD 0=false)) = fun x _=>decide (optionPrefix (decodeRows r a w program advice iw addr cap (t x))) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,decodeRows,prefix_ofFn,row_active]
  change realizes _ _ at H
  rwa [he] at H

theorem maskRowsReal {n : Nat} (t : Bits n → TR)
    (ht : ∀ i, VR (fun x=>(t x).2 i) 0) :
    BR (fun x=>decide (∀ i,rawRowOK r a w program advice iw addr cap i ((t x).2 i)))
      (cap*((100+100*r+100*a)*(w+TW+1)+1)) := by
  have h := realizes_all (fun x i=>decide (rawRowOK r a w program advice iw addr cap i ((t x).2 i))) _ (fun i=>rowMask i _ (ht i))
  have he : (fun x (_ : Fin 1)=>decide (∀ i, decide (rawRowOK r a w program advice iw addr cap i ((t x).2 i))=true)) =
      fun x _=>decide (∀ i,rawRowOK r a w program advice iw addr cap i ((t x).2 i)) := by
    funext x i
    simp only [decide_eq_true_eq]
  rwa [he] at h

theorem finalAcceptAndSignReal (r a : Nat) (haltExpr acceptExpr : Expr r a) :
    ∃ K : Nat, ∀ n w (program advice : List (Option (Word w) × Word w)) iw
      (addr : Fin iw → Option (Word w)) cap (start : Bits n → Configuration r w)
      (hsr : ∀ j, VR (fun x=>registerAt r w (start x).1 j) 0) (hss : BR (fun x=>(start x).2) 0)
      (t : Bits n → Trace r a w program advice iw addr cap)
      (ht : ∀ i, VR (fun x=>(t x).2 i) 0),
      BR (fun x=>accepted r a w haltExpr acceptExpr
        (finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))))
        ((cap+1)*(K*TaggedRow.budget w+3)) ∧
      BR (fun x=>(finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))).2) (3*cap) := by
  obtain ⟨K,hK⟩ := cfgAcceptReal r a haltExpr acceptExpr
  refine ⟨K,?_⟩
  intro n w program advice iw addr cap start hsr hss t ht
  let tw := timeWidth a w program advice iw addr cap
  let f := accepted r a w haltExpr acceptExpr
  let l := List.ofFn (fun i : Fin cap=>((fun x : Bits n=>((t x).2 i).getLsbD 0),fun x=>f (rowExit r a w tw ((t x).2 i))))
  have h₁ := hK n w start hsr hss
  have hl : ∀ p∈l, BR p.1 0 ∧ BR p.2 (K*TaggedRow.budget w) := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have H := rowConfigPins (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap) _ (ht i)
    exact ⟨bit (ht i) 0,hK n w _ H.2.2.1 H.2.2.2⟩
  have h := scanBitReal h₁ l hl
  have he : (fun x (_ : Fin 1)=>scanBit l x (f (start x))) = fun x _=>f (finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))) := by
    funext x i
    exact scan_rawFinal start t f x
  change realizes _ _ at h
  rw [he] at h
  refine ⟨realizes_mono h (by simp only [l,List.length_ofFn]; nlinarith),?_⟩
  let l' := List.ofFn (fun i : Fin cap=>((fun x : Bits n=>((t x).2 i).getLsbD 0),fun x=>(rowExit r a w tw ((t x).2 i)).2))
  have hl' : ∀ p∈l', BR p.1 0 ∧ BR p.2 0 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨bit (ht i) 0,(rowConfigPins (r:=r) (a:=a) (w:=w) (program:=program) (advice:=advice) (iw:=iw) (addr:=addr) (cap:=cap) _ (ht i)).2.2.2⟩
  have h' := scanBitReal hss l' hl'
  have he' : (fun x (_ : Fin 1)=>scanBit l' x ((start x).2)) = fun x _=>(finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))).2 := by
    funext x i
    exact scan_rawFinal start t Prod.snd x
  change realizes _ _ at h'
  rw [he'] at h'
  simpa [l',Nat.mul_comm] using h'

end
end TaggedChronCircuit

namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section

theorem chronologicalSupplier (r a : Nat) (processor : Proc r a)
    (haltExpr acceptExpr : Expr r a) (resetExpr : Register r → Expr r a) :
    ∃ K : Nat, ∀ (n w : Nat) (program advice : List (Option (Word w) × Word w)) iw
      (addr : Fin iw → Option (Word w)) (resetSource : Register r → Option (Fin 3 × Nat))
      (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) cap
      (u : Bits n → Input w iw) (hu : ∀ i, VR (fun x=>u x i) 0)
      (t : Bits n → Trace r a w program advice iw addr cap)
      (hti : ∀ i, VR (fun x=>(t x).1 i) 0) (htr : ∀ i, VR (fun x=>(t x).2 i) 0),
      realizes (fun x=>Fin.append
        (fun _ : Fin 1=>decide (rawLocal r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap (u x) (t x)))
        (fun _ : Fin 1=>(decodedRun r a w resetExpr program advice iw addr resetSource cap (u x) (t x)).1.2))
       (K*(loadedLength w program advice iw+cap+1)*wideBudget w (timeWidth a w program advice iw addr cap)) := by
  obtain ⟨Kc,hKc⟩ := localChecksReal r a processor haltExpr
  obtain ⟨Ka,hKa⟩ := finalAcceptAndSignReal r a haltExpr acceptExpr
  let Km := 100+100*r+100*a
  refine ⟨Km+Kc+Ka+60,?_⟩
  intro n w program advice iw addr resetSource initOrder cap u hu t hti htr
  let tw := timeWidth a w program advice iw addr cap
  let Q := wideBudget w tw
  let start (x : Bits n) := rawStart r a w resetExpr program advice iw resetSource (u x)
  have hsr (j : Register r) : VR (fun x=>registerAt r w (start x).1 j) 0 :=
    resetRegReal resetExpr program advice resetSource u hu j
  have hss : BR (fun x=>(start x).2) 0 := const_real false
  have hi := initAllReal program advice addr initOrder cap u hu t hti
  have hm := maskRowsReal t htr
  have hp := prefixRowsReal t htr
  have hc := hKc n w program advice iw addr cap start hsr hss t htr
  obtain ⟨ha,hs⟩ := hKa n w program advice iw addr cap start hsr hss t htr
  have h := realizes_and hi (realizes_and hm (realizes_and hp (realizes_and hc ha)))
  have he : (fun x (_ : Fin 1)=>
      decide (rawInitOK r a w program advice iw addr initOrder cap (u x) (t x)) &&
      (decide (∀ i,rawRowOK r a w program advice iw addr cap i ((t x).2 i)) &&
      (decide (optionPrefix (decodeRows r a w program advice iw addr cap (t x))) &&
      (decide (localRowChecks processor haltExpr (start x) (t x)) &&
       accepted r a w haltExpr acceptExpr (finalConfig r w (start x) (decodeSteps r a w program advice iw addr cap (t x))))))) =
    fun x _=>decide (rawLocal r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap (u x) (t x)) := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,rawLocal]
    apply and_congr_right
    intro hi
    apply and_congr_right
    intro hm
    apply and_congr_right
    intro hp
    exact and_congr_left (fun _=>rowChecks_iff processor haltExpr (start x) (t x) hm hp)
  change realizes _ _ at h
  rw [he] at h
  have H := realizes_parallel h hs
  apply realizes_mono H
  have hM : initCount w program advice iw addr ≤ loadedLength w program advice iw := by
    unfold initCount writes fixedWrites inputWrites loadedLength
    simpa only [List.length_ofFn] using TaggedFinal.initCount_le program (List.ofFn (fun i : Fin iw=>i)) advice
      (fun p : Option (Word w) × Word w=>p.1.map (fun a=>(a,(Sum.inl p.2 : Word w ⊕ Fin iw))))
      (fun i=>(addr i).map (fun a=>(a,Sum.inr i))) (fun p=>p.1.map (fun a=>(a,Sum.inl p.2)))
  have hQ := wb_ge w tw
  have hB := budget_wb w tw
  have hq : 1≤Q := by unfold Q; omega
  have hI : initCount w program advice iw addr*(40*(w+tw+1)+1) ≤ loadedLength w program advice iw*(41*Q) := by
    apply Nat.mul_le_mul hM
    omega
  have hMask : cap*(Km*(w+tw+1)+1) ≤ cap*((Km+1)*Q) := by
    apply Nat.mul_le_mul_left
    calc Km*(w+tw+1)+1 ≤ Km*Q+Q := Nat.add_le_add (Nat.mul_le_mul_left Km hQ) hq
         _ = (Km+1)*Q := by ring
  have hPref : 3*cap ≤ cap*(3*Q) := by
    rw [Nat.mul_comm 3 cap]
    exact Nat.mul_le_mul_left _ (by omega)
  have hC : cap*(Kc*Q+1) ≤ cap*((Kc+1)*Q) := by
    apply Nat.mul_le_mul_left
    calc Kc*Q+1 ≤ Kc*Q+Q := Nat.add_le_add_left hq _
         _ = (Kc+1)*Q := by ring
  have hA : (cap+1)*(Ka*TaggedRow.budget w+3) ≤ (cap+1)*((Ka+3)*Q) := by
    apply Nat.mul_le_mul_left
    calc Ka*TaggedRow.budget w+3 ≤ Ka*Q+3*Q := Nat.add_le_add (Nat.mul_le_mul_left Ka hB) (by omega)
         _ = (Ka+3)*Q := by ring
  change initCount w program advice iw addr*(40*(w+tw+1)+1) +
    (cap*(Km*(w+tw+1)+1) + (3*cap + (cap*(Kc*Q+1)+(cap+1)*(Ka*TaggedRow.budget w+3)+1)+1)+1)+1+3*cap ≤
      (Km+Kc+Ka+60)*(loadedLength w program advice iw+cap+1)*Q
  have Hbound : initCount w program advice iw addr*(40*(w+tw+1)+1) +
    (cap*(Km*(w+tw+1)+1) + (3*cap + (cap*(Kc*Q+1)+(cap+1)*(Ka*TaggedRow.budget w+3)+1)+1)+1)+1+3*cap ≤
      loadedLength w program advice iw*(41*Q)+cap*((Km+1)*Q)+cap*(3*Q)+cap*((Kc+1)*Q)+(cap+1)*((Ka+3)*Q)+4+cap*(3*Q) := by omega
  apply Hbound.trans
  nlinarith [Nat.zero_le (loadedLength w program advice iw * Km * Q),
    Nat.zero_le (loadedLength w program advice iw * Kc * Q),
    Nat.zero_le (loadedLength w program advice iw * Ka * Q),
    Nat.zero_le (Km*Q),Nat.zero_le (Kc*Q)]

end
end TaggedChronCircuit


namespace TaggedChronCircuit
open TaggedChrono TaggedRaw TaggedRow SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section

theorem pins_word_real {n m : Nat} (pin : Fin m → Fin n) :
    VR (fun x=>SignedTraceCircuit.pack (fun i=>x (pin i))) 0 := by
  have he : (fun x : Bits n=>wordBits (SignedTraceCircuit.pack (fun i=>x (pin i)))) =
      (fun x i=>x (pin i)) := by funext x i; exact pack_bit _ _
  change realizes _ 0
  rw [he]
  exact realizes_input pin

theorem chronologicalPinSupplier (r a : Nat) (processor : Proc r a)
    (haltExpr acceptExpr : Expr r a) (resetExpr : Register r → Expr r a) :
    ∃ K : Nat, ∀ (n w : Nat) (program advice : List (Option (Word w) × Word w)) iw
      (addr : Fin iw → Option (Word w)) (resetSource : Register r → Option (Fin 3 × Nat))
      (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) cap
      (ip : Fin iw → Fin w → Fin n)
      (tp : TraceBit r a w program advice iw addr cap → Fin n),
      let u (x : Bits n) : Input w iw := fun i=>SignedTraceCircuit.pack (fun j=>x (ip i j))
      let t (x : Bits n) : Trace r a w program advice iw addr cap :=
        (fun i=>SignedTraceCircuit.pack (fun j=>x (tp (.inl (i,j)))),
         fun i=>SignedTraceCircuit.pack (fun j=>x (tp (.inr (i,j)))))
      realizes (fun x=>Fin.append
        (fun _ : Fin 1=>decide (rawLocal r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap (u x) (t x)))
        (fun _ : Fin 1=>(decodedRun r a w resetExpr program advice iw addr resetSource cap (u x) (t x)).1.2))
       (K*(loadedLength w program advice iw+cap+1)*wideBudget w (timeWidth a w program advice iw addr cap)) := by
  obtain ⟨K,hK⟩ := chronologicalSupplier r a processor haltExpr acceptExpr resetExpr
  refine ⟨K,?_⟩
  intro n w program advice iw addr resetSource initOrder cap ip tp u t
  exact hK n w program advice iw addr resetSource initOrder cap u (fun i=>pins_word_real (ip i)) t
    (fun i=>pins_word_real (fun j=>tp (.inl (i,j)))) (fun i=>pins_word_real (fun j=>tp (.inr (i,j))))

end
end TaggedChronCircuit


namespace TaggedSortOrdinary
open TaggedSort LongSort SignedTraceCircuit
noncomputable section
open scoped BigOperators
/- Source § A.6, eq. (A.7). Typed terminal maps and the separation of
   local validators and globally consistent sorted records are inspired by
   author-cited OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
   Apache-2.0, GridWiringNetwork.lean and RAMTranscript.lean. No external
   proof source is imported or assumed. -/

theorem realizes_allFinite {v : Nat} {A : Type*} [Fintype A]
    (f : (Fin v → Bool) → A → Bool) (B : Nat)
    (h : ∀ i, realizes (fun x (_ : Fin 1) => f x i) B) :
    realizes (fun x (_ : Fin 1) => decide (∀ i, f x i = true)) (Fintype.card A*(B+1)) := by
  classical
  let e := Fintype.equivFin A
  have hh := realizes_all (fun x i => f x (e.symm i)) B (fun i => h (e.symm i))
  have he : (fun x : Fin v → Bool => fun _ : Fin 1 => decide (∀ i, f x (e.symm i) = true)) =
      (fun x _ => decide (∀ i, f x i = true)) := by
    funext x j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro H i; simpa only [Equiv.symm_apply_apply] using H (e i)
    · intro H i; exact H _
  rwa [he] at hh

theorem pinReal {v : Nat} (p : Fin v) :
    realizes (fun x (_ : Fin 1) => x p) 0 := realizes_input (fun _ => p)

variable {g f v w t n X padding : Nat}
variable (hm : X+padding=2^n) (net : Network (2^g) (X+padding))
variable (rawPin : RawBit X (2+3*w+t) → Fin v) (sortPin : SortVar net f → Fin v)

def rawRows (rawPin : RawBit X (2+3*w+t) → Fin v) (x : Fin v → Bool) : Fin X → BitVec (2+3*w+t) :=
  fun i => packBits (fun j => x (rawPin (i,j)))

theorem rawRows_bit (rawPin : RawBit X (2+3*w+t) → Fin v) (x : Fin v → Bool)
    (p : RawBit X (2+3*w+t)) :
    (rawRows rawPin x p.1).getLsbD p.2.val = x (rawPin p) := packBits_get _ _ p.2.isLt

def initCheck (hm : X+padding=2^n) (net : Network (2^g) (X+padding))
    (rawPin : RawBit X (2+3*w+t) → Fin v) (sortPin : SortVar net f → Fin v)
    (x : Fin v → Bool) (p : InitNode (X+padding) f g) : Bool :=
  x (sortPin (stageBit net 0 p.1 p.2.1 p.2.2)) ==
    Sum.elim (fun b => x (rawPin b)) id (initialSource hm p.1 p.2.1.val p.2.2)

theorem initCheck_realizes (p : InitNode (X+padding) f g) :
    realizes (fun x (_ : Fin 1) => initCheck hm net rawPin sortPin x p) 1 := by
  unfold initCheck
  cases h : initialSource (B:=2+3*w+t) hm p.1 p.2.1.val p.2.2 with
  | inl b =>
    simpa only [h,Sum.elim_inl] using realizes_boolEq (pinReal (sortPin (stageBit net 0 p.1 p.2.1 p.2.2))) (pinReal (rawPin b))
  | inr c =>
    simpa only [h,Sum.elim_inr,id_eq] using realizes_boolEq (pinReal (sortPin (stageBit net 0 p.1 p.2.1 p.2.2))) (realizes_const (n:=v) (m:=1) (fun _ => c))

theorem initCheck_iff (x : Fin v → Bool) :
    (∀ p,initCheck hm net rawPin sortPin x p = true) ↔
      initialOK net (paddedRecords hm (rawRows rawPin x)) (fun s=>x (sortPin s)) := by
  change (∀ p, initCheck hm net rawPin sortPin x p=true) ↔ _
  constructor
  · intro h i k b
    have hh := h (i,k,b)
    simp only [initCheck,beq_iff_eq] at hh
    simpa only [paddedRecords_source hm (rawRows rawPin x) i k b,rawRows_bit] using hh
  · rintro h ⟨i,k,b⟩
    have hh := h i k b
    simp only [paddedRecords_source hm (rawRows rawPin x) i k b,rawRows_bit] at hh
    exact beq_iff_eq.mpr hh

def passCheck (net : Network (2^g) (X+padding)) (sortPin : SortVar net f → Fin v)
    (x : Fin v → Bool) (p : PassNode net f) : Bool :=
  x (sortPin (passIndex net p 0)) == x (sortPin (passIndex net p 1))

theorem passCheck_realizes (p : PassNode net f) :
    realizes (fun x (_ : Fin 1) => passCheck net sortPin x p) 1 :=
  realizes_boolEq (pinReal (sortPin (passIndex net p 0))) (pinReal (sortPin (passIndex net p 1)))

theorem passCheck_iff (x : Fin v → Bool) :
    (∀ p,passCheck net sortPin x p=true) ↔ passOK net (fun s=>x (sortPin s)) := by
  rw [← passTables_iff net]
  simp only [passCheck,eqTable_ok,beq_iff_eq]

variable (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
theorem compareCheck_realizes (c : CompareId net) :
    realizes (fun x (_ : Fin 1) => compareGraph hm hg hB net (fun s=>x (sortPin s)) c)
      (compareGateCost g w t n) := by
  unfold compareGateCost compareGraph
  simp only [packBits_eq_pack]
  exact realizes_comparePayload
    (fun i=>sortPin (compareRowVar hg hB net c.1 (leftSlot c.2) i))
    (fun i=>sortPin (compareRowVar hg hB net c.1 (rightSlot c.2) i))
    (fun i=>sortPin (compareAddrVar net c.1 (leftSlot c.2) i))
    (fun i=>sortPin (compareAddrVar net c.1 (rightSlot c.2) i))

def ordinaryCheck (hm : X+padding=2^n) (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) (rawPin : RawBit X (2+3*w+t) → Fin v)
    (sortPin : SortVar net f → Fin v) (x : Fin v → Bool) : Bool :=
  decide (∀ p,initCheck hm net rawPin sortPin x p=true) &&
    decide (∀ p,passCheck net sortPin x p=true) &&
      decide (∀ c,compareGraph hm hg hB net (fun s=>x (sortPin s)) c=true)

theorem ordinaryCheck_iff (x : Fin v → Bool) :
    ordinaryCheck hm hg hB net rawPin sortPin x=true ↔
      initialOK net (paddedRecords hm (rawRows rawPin x)) (fun s=>x (sortPin s)) ∧
      passOK net (fun s=>x (sortPin s)) ∧ orderOK net (recordKey hm hg hB) (fun s=>x (sortPin s)) := by
  simp only [ordinaryCheck,Bool.and_eq_true,decide_eq_true_eq,initCheck_iff,passCheck_iff,compareGraph_iff, and_assoc]

def ordinaryGateCount (net : Network (2^g) (X+padding)) (f w t n : Nat) : Nat :=
  2*Fintype.card (InitNode (X+padding) f g) + 2*Fintype.card (PassNode net f) +
    Fintype.card (CompareId net)*(compareGateCost g w t n+1)+2

theorem ordinaryCheck_realizes :
    realizes (fun x (_ : Fin 1)=> ordinaryCheck hm hg hB net rawPin sortPin x)
       (ordinaryGateCount net f w t n) := by
  have hi := realizes_allFinite (fun x p=>initCheck hm net rawPin sortPin x p) 1
    (initCheck_realizes hm net rawPin sortPin)
  have hp := realizes_allFinite (fun x p=>passCheck net sortPin x p) 1
    (passCheck_realizes net sortPin)
  have hc := realizes_allFinite (fun x c=>compareGraph hm hg hB net (fun s=>x (sortPin s)) c)
    (compareGateCost g w t n) (compareCheck_realizes hm net sortPin hg hB)
  have h := realizes_and (realizes_and hi hp) hc
  apply realizes_mono h
  unfold ordinaryGateCount
  omega

theorem ordinaryGateCount_le (hg4 : 4≤g) (hb : (2+3*w+t)+n+1≤f*g) :
    ordinaryGateCount net f w t n ≤ 2*bitBudget net f + 2 := by
  unfold ordinaryGateCount
  rw [initNode_card,compareId_card]
  have hpass := passNode_card (f:=f) net
  have hwork := logicalWork_bound net w t n hg4 hb
  unfold logicalTableCost at hwork
  rw [show 4*(totalCalls net*(2^g-1))*(compareGateCost g w t n+1) = 4*((totalCalls net*(2^g-1))*(compareGateCost g w t n+1)) by ring] at hwork
  omega

/-- The literal endpoint packs the three ports with its list-fold definition.
    That packing is exactly the physical tag word; no duplicate address
    guesses or hidden wire variables are introduced. -/
theorem literalPack_eq_packBits {g : Nat} (x : Fin g → Bool) :
    TaggedChrono.pack x = packBits x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (TaggedChrono.pack_getLsbD x (⟨i,hi⟩ : Fin g)).trans (packBits_get x i hi).symm

def literalTag (net : Network (2^g) (X+padding)) (sortPin : SortVar net f → Fin v)
    (x : Fin v → Bool) (c : CallId net f) : Prop :=
  ∃ π : Equiv.Perm (Fin (2^g)), ∀ j : Fin (2^g),
    (TaggedChrono.pack (fun b => x (sortPin (portVar net c (2,j,b))))).toNat = (π j).val ∧
    TaggedChrono.pack (fun b=>x (sortPin (portVar net c (1,j,b)))) =
      TaggedChrono.pack (fun b=>x (sortPin (portVar net c (0,π j,b))))

theorem literalTag_iff (x : Fin v → Bool) (c : CallId net f) :
    literalTag net sortPin x c ↔ graphTagOK net (fun s=>x (sortPin s)) c := by
  simp only [literalTag, literalPack_eq_packBits,graphTagOK,wordAtPort,Tag]

theorem ordinaryTag_graphOK (x : Fin v → Bool) :
    (ordinaryCheck hm hg hB net rawPin sortPin x=true ∧ ∀ c,literalTag net sortPin x c) ↔
      graphOK net (recordKey hm hg hB) (paddedRecords hm (rawRows rawPin x)) (fun s=>x (sortPin s)) := by
  rw [ordinaryCheck_iff]
  simp only [literalTag_iff,graphOK]
  tauto

-- Sorted output is wire projection from final stage, including zero-width
-- raw words (the active/write flags remain). No sorting is recomputed.
def outputVar (hg : 0<g) (hB : (2+3*w+t)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) (i : Fin X) (b : Fin (2+3*w+t)) : SortVar net f :=
  stageBit net (Fin.last (rounds net)) (i.castAdd padding)
    ⟨b.val/g,(Nat.div_lt_iff_lt_mul hg).mpr (b.isLt.trans_le ((Nat.le_add_right (2+3*w+t) (n+1)).trans (by simpa [Nat.add_assoc] using hB)))⟩ ⟨b.val%g,Nat.mod_lt _ hg⟩

theorem outputVar_decode (x : SortVar net f → Bool) (i : Fin X) :
    packBits (fun b => x (outputVar hg hB net i b)) =
      ((unchunk hg hB ((decode net x).stage (Fin.last (rounds net)) (i.castAdd padding))).extractLsb' 0 (2+3*w+t)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold unchunk
  rw [packBits_get _ b hb]
  simp only [BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,Nat.zero_add,Nat.add_zero]
  rw [packBits_get _ b (by omega)]
  change x (outputVar hg hB net i ⟨b,hb⟩) =
    (packBits (fun j=>x (stageBit net (Fin.last (rounds net)) (i.castAdd padding)
      ⟨b/g,(Nat.div_lt_iff_lt_mul hg).mpr (by omega)⟩ j))).getLsbD (b%g)
  rw [packBits_get _ _ (Nat.mod_lt _ hg)]
  rfl

theorem outputVar_sorted (hf : 0<f) (hc : net.Correct.{0}) (x : Fin v → Bool)
    (h : ordinaryCheck hm hg hB net rawPin sortPin x=true ∧ ∀ c,literalTag net sortPin x c) (i : Fin X) :
    packBits (fun b => x (sortPin (outputVar hg hB net i b))) =
      rawRows rawPin x (Tuple.sort (accessKey ∘ rawRows rawPin x) i) := by
  have hgok := (ordinaryTag_graphOK hm net rawPin sortPin hg hB x).mp h
  have ha := (graphOK_iff net (recordKey hm hg hB) (paddedRecords hm (rawRows rawPin x)) _).mp hgok
  rw [outputVar_decode net hg hB (fun s=>x (sortPin s)) i]
  exact stable_output hm hg hB hf net hc (rawRows rawPin x) _ ha i

end
end TaggedSortOrdinary

namespace TaggedSortOrdinary
open TaggedSort LongSort SignedTraceCircuit
theorem ordinaryBudget {g f w t n X padding : Nat}
    (hm : X+padding=2^n) (net : Network (2^g) (X+padding))
    (hg4 : 4≤g) (hB : (2+3*w+t)+n+1≤f*g) :
    ordinaryGateCount net f w t n ≤ 3*bitBudget net f := by
  have h := ordinaryGateCount_le (w:=w) (t:=t) (n:=n) net hg4 hB
  have hb : 2 ≤ bitBudget net f := by
    unfold bitBudget
    have hg : 0 < g := by omega
    have hM : 0 < X+padding := by rw [hm]; positivity
    have hx : 0 < 2^g*totalCalls net + (X+padding)*(rounds net+1) + volume net := by positivity
    have h1 : 2 ≤ 64*(f+1)*g := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ hx)
  omega
end TaggedSortOrdinary


namespace TaggedMemory
open TaggedRaw TaggedChrono
abbrev Row (w tw : Nat) := BitVec (2+3*w+tw)
def active {w tw : Nat} (a : Row w tw) : Bool := a.getLsbD 0
def addr {w tw : Nat} (a : Row w tw) : Word w := a.extractLsb' 2 w
def old {w tw : Nat} (a : Row w tw) : Word w := a.extractLsb' (2+w+tw) w
def after {w tw : Nat} (a : Row w tw) : Word w := a.extractLsb' (2+2*w+tw) w
def Canonical {w tw : Nat} (a : Row w tw) : Prop := active a=true → a.getLsbD 1=false → after a=old a
def Prefix {w tw : Nat} (a b : Row w tw) : Prop := active a=false → active b=false

def guard {w tw : Nat} (p : Option (Row w tw)) (a : Row w tw) : Bool :=
  !active a || match p with
  | none => old a == 0
  | some b => active b && (((addr b == addr a) && (after b == old a)) ||
      (!(addr b == addr a) && (old a == 0)))

theorem key_prefix {w tw : Nat} {a b : Row w tw}
    (h : TaggedSort.accessKey (w:=w) (t:=tw) a ≤ TaggedSort.accessKey (w:=w) (t:=tw) b) : Prefix a b := by
  intro ha
  cases hb : active b
  · rfl
  · simp [active] at ha hb
    simp [TaggedSort.accessKey,ha,hb,Prod.Lex.toLex_le_toLex] at h
    exact False.elim ((by decide : ¬ true < false) h)

theorem raw_canonical {w tw serial : Nat} (a : Row w tw) (h : rawRecordOK serial a) : Canonical a := by
  intro ha hs
  have ha' : a.getLsbD 0=true := ha
  simp only [rawRecordOK,ha',if_pos rfl] at h
  exact h.2 hs

theorem guard_active {w tw : Nat} (p : Option (Row w tw)) (a : Row w tw) (ha : active a=true)
    (hc : ∀ b, p=some b → Canonical b) (hp : ∀ b, p=some b → Prefix b a) :
    guard p a=true ↔ ∀ e, decodeEvent a=some e → e.2.1=lastMemory (p.bind decodeEvent) e.1 := by
  cases p with
  | none =>
    simp [guard,ha,decodeEvent,active] at *
    simp [guard,ha,decodeEvent,lastMemory,active,old] 
  | some b =>
    have hb : active b=true := by
      cases h : active b
      · have := hp b rfl h; simp_all
      · rfl
    have hb' := hc b rfl hb
    have ha' : a.getLsbD 0=true := ha
    have hb0 : b.getLsbD 0=true := hb
    cases hwr : b.getLsbD 1
    · have he := hb' hwr
      simp [guard,ha,hb,decodeEvent,ha',hb0,hwr,lastMemory,addr,old,after] at he ⊢
      rw [he]
      by_cases had : b.extractLsb' 2 w = a.extractLsb' 2 w
      · simp [had,eq_comm]
      · simp [had,Ne.symm had,eq_comm]
    · simp [guard,ha,hb,decodeEvent,ha',hb0,hwr,lastMemory,addr,old,after]
      by_cases had : b.extractLsb' 2 w = a.extractLsb' 2 w
      · simp [had,eq_comm]
      · simp [had,Ne.symm had,eq_comm]

def guardList {w tw : Nat} (p : Option (Row w tw)) : List (Row w tw) → Prop
  | [] => True
  | a::l => guard p a=true ∧ guardList (some a) l

theorem all_inactive {w tw : Nat} (l : List (Row w tw)) (p : Option (Row w tw))
    (h : ∀ a∈l, active a=false) : guardList p l ∧ l.filterMap decodeEvent = [] := by
  induction l generalizing p with
  | nil => simp [guardList]
  | cons a l ih =>
    have ha := h a (by simp)
    have hh := ih (some a) (fun b hb => h b (by simp [hb]))
    have ha' : a.getLsbD 0=false := ha
    have hd : decodeEvent a=none := by simp only [decodeEvent,ha',Bool.false_eq_true,if_false]
    rw [List.filterMap_cons,hd,hh.2]
    simp [guardList,guard,ha,hh.1]

theorem guardList_iff {w tw : Nat} (l : List (Row w tw)) (p : Option (Row w tw))
    (hCan : ∀ a∈l, Canonical a) (hPair : l.Pairwise Prefix)
    (hPrev : ∀ a∈l, ∀ b, p=some b → Prefix b a)
    (hPC : ∀ b, p=some b → Canonical b) :
    guardList p l ↔ adjacentMemory (p.bind decodeEvent) (l.filterMap decodeEvent) := by
  induction l generalizing p with
  | nil => simp [guardList,adjacentMemory]
  | cons a l ih =>
    have hpair := List.pairwise_cons.mp hPair
    have hc := hCan a (by simp)
    have hc' : ∀ b∈l, Canonical b := fun b hb => hCan b (by simp [hb])
    cases ha : active a
    · have hall := all_inactive l (some a) (fun b hb => hpair.1 b hb ha)
      have h0 : a.getLsbD 0=false := ha
      have hd : decodeEvent a=none := by simp only [decodeEvent,h0,Bool.false_eq_true,if_false]
      rw [List.filterMap_cons,hd,hall.2]
      simp [guardList,guard,ha,hall.1,adjacentMemory]
    · have hzero : a.getLsbD 0=true := ha
      have he : ∃ e, decodeEvent a=some e := by simp [decodeEvent,hzero]
      obtain ⟨e,he⟩ := he
      have hp := guard_active p a ha hPC (fun b hb => hPrev a (by simp) b hb)
      have ht := ih (some a) hc' hpair.2 (fun d hd b hb => by cases hb; exact hpair.1 _ hd)
        (fun b hb => by cases hb; exact hc)
      simp [guardList,he,adjacentMemory,ht,hp]

end TaggedMemory

namespace TaggedMemory
set_option maxHeartbeats 2000000
open TaggedRaw TaggedChrono SignedTraceCircuit
def fixedRow {n w tw : Nat} (map : Fin (2+3*w+tw)→Fin n) (x : Fin n→Bool) : Row w tw :=
  SignedTraceCircuit.pack (fun i => x (map i))

theorem active_pin {n w tw : Nat} (map : Fin (2+3*w+tw)→Fin n) :
    realizes (fun x (_ : Fin 1) => active (fixedRow map x)) 0 := by
  have he : (fun (x : Fin n→Bool) (_ : Fin 1) => active (fixedRow map x)) =
    fun x _ => x (map 0) := by
    funext x i
    change (SignedTraceCircuit.pack (fun j => x (map j))).getLsbD 0 = x (map 0)
    exact SignedTraceCircuit.pack_bit (fun j => x (map j)) (0 : Fin (2+3*w+tw))
  rw [he]
  exact TraceGlobal.bit_pin _

theorem first_circuit {n w tw : Nat} (map : Fin (2+3*w+tw)→Fin n) :
    realizes (fun x (_ : Fin 1) => guard none (fixedRow map x)) (2*w+2) := by
  have ha := realizes_not (active_pin map)
  have ho : realizes (fun x => wordBits (old (fixedRow map x))) 0 :=
    TraceGlobal.extract_pins (a:=2+w+tw) (b:=w) map (by omega)
  have hz := TraceGlobal.word_eq ho (realizes_const (n:=n) (wordBits (0 : BitVec w)))
  have h := realizes_or ha hz
  exact realizes_mono (by simpa only [guard] using h) (by omega)

theorem pair_circuit {n w tw : Nat} (p q : Fin (2+3*w+tw)→Fin n) :
    realizes (fun x (_ : Fin 1) => guard (some (fixedRow p x)) (fixedRow q x)) (8*w+7) := by
  have hp : realizes (fun x => wordBits (addr (fixedRow p x))) 0 := TraceGlobal.extract_pins (a:=2) (b:=w) p (by omega)
  have hq : realizes (fun x => wordBits (addr (fixedRow q x))) 0 := TraceGlobal.extract_pins (a:=2) (b:=w) q (by omega)
  have hb : realizes (fun x => wordBits (after (fixedRow p x))) 0 := TraceGlobal.extract_pins (a:=2+2*w+tw) (b:=w) p (by omega)
  have hc : realizes (fun x => wordBits (old (fixedRow q x))) 0 := TraceGlobal.extract_pins (a:=2+w+tw) (b:=w) q (by omega)
  have haddr := TraceGlobal.word_eq hp hq
  have hval := TraceGlobal.word_eq hb hc
  have hz := TraceGlobal.word_eq hc (realizes_const (n:=n) (wordBits (0 : BitVec w)))
  have h := realizes_or (realizes_not (active_pin q))
    (realizes_and (active_pin p) (realizes_or (realizes_and haddr hval)
      (realizes_and (realizes_not haddr) hz)))
  exact realizes_mono (by simpa only [guard] using h) (by omega)

def guardAt {X w tw : Nat} (rows : Fin X→Row w tw) (p : Option (Row w tw)) (i : Fin X) : Bool :=
  if hi : i.val=0 then guard p (rows i)
  else guard (some (rows ⟨i.val-1,by omega⟩)) (rows i)

theorem guardAt_list {X w tw : Nat} (rows : Fin X→Row w tw) (p : Option (Row w tw)) :
    (∀ i, guardAt rows p i=true) ↔ guardList p (List.ofFn rows) := by
  induction X generalizing p with
  | zero => simp [guardList]
  | succ X ih =>
    rw [List.ofFn_succ,guardList,← ih (fun i => rows i.succ) (some (rows 0))]
    rw [Fin.forall_fin_succ]
    apply and_congr
    · simp [guardAt]
    · apply forall_congr'
      intro i
      unfold guardAt
      simp only [Fin.val_succ,Nat.succ_ne_zero,↓reduceDIte]
      split
      · rename_i hi
        have he : (⟨i.val,by omega⟩ : Fin (X+1))=0 := Fin.ext hi
        simp [he]
      · have he : (⟨i.val+1-1,by omega⟩ : Fin (X+1)) = (⟨i.val-1,by omega⟩ : Fin X).succ := by
          apply Fin.ext
          simp
          omega
        rw [he]

def guardAll {X w tw : Nat} (rows : Fin X→Row w tw) : Bool :=
  decide (∀ i, guardAt rows none i=true)

theorem realizes_guardAll {n X w tw : Nat} (pins : Fin X→Fin (2+3*w+tw)→Fin n) :
    realizes (fun x (_ : Fin 1) => guardAll (fun i => fixedRow (pins i) x)) (X*(8*w+8)) := by
  apply realizes_all _ _
  intro i
  by_cases h : i.val=0
  · apply realizes_mono (B:=2*w+2)
    · simpa only [guardAt,h,↓reduceDIte] using first_circuit (pins i)
    · omega
  · simpa only [guardAt,h,↓reduceDIte] using pair_circuit (pins ⟨i.val-1,by omega⟩) (pins i)

theorem guardAll_iff {X w tw : Nat} (rows : Fin X→Row w tw)
    (hc : ∀ i, Canonical (rows i))
    (hs : (List.ofFn rows).Pairwise (fun a b => TaggedSort.accessKey (w:=w) (t:=tw) a ≤ TaggedSort.accessKey (w:=w) (t:=tw) b)) :
    guardAll rows=true ↔ adjacentMemory none ((List.ofFn rows).filterMap decodeEvent) := by
  rw [guardAll,decide_eq_true_eq,guardAt_list]
  exact guardList_iff _ none (by simpa [List.mem_ofFn] using hc) (hs.imp fun h => key_prefix h)
    (by simp) (by simp)
end TaggedMemory

namespace TaggedMemory
open TaggedRaw TaggedChrono TaggedSort LongSort SignedTraceCircuit
noncomputable section
variable {w tw n X padding g f : Nat}
def finalVar (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g) (net : Network (2^g) (X+padding))
    (j : Fin X) (i : Fin (2+3*w+tw)) : SortVar net f :=
  stageBit net (Fin.last (rounds net)) (j.castAdd padding)
    ⟨i.val/g,(Nat.div_lt_iff_lt_mul hg).mpr (by omega)⟩ ⟨i.val%g,Nat.mod_lt _ hg⟩

def finalRows (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g) (net : Network (2^g) (X+padding))
    (x : SortVar net f→Bool) (j : Fin X) : Row w tw :=
  packBits (fun i => x (finalVar hg hB net j i))

theorem finalRows_extract (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g) (net : Network (2^g) (X+padding))
    (x : SortVar net f→Bool) (j : Fin X) :
    finalRows hg hB net x j =
      (unchunk hg hB ((TaggedSort.decode net x).stage (Fin.last (rounds net)) (j.castAdd padding))).extractLsb' 0 (2+3*w+tw) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi,decide_true,Bool.true_and,zero_add]
  unfold finalRows unchunk
  rw [packBits_get _ i hi,packBits_get _ i (by omega)]
  change x (finalVar hg hB net j ⟨i,hi⟩) =
    (packBits fun b => x (stageBit net (Fin.last (rounds net)) (j.castAdd padding)
      ⟨i/g,(Nat.div_lt_iff_lt_mul hg).mpr (by omega)⟩ b)).getLsbD (i%g)
  rw [packBits_get _ _ (Nat.mod_lt _ hg)]
  rfl

theorem finalRows_sorted (hm : X+padding=2^n) (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g)
    (hf : 0<f) (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (rows : Fin X→Row w tw) (x : SortVar net f→Bool)
    (hx : graphOK net (recordKey hm hg hB) (paddedRecords hm rows) x) :
    finalRows hg hB net x = rows ∘ Tuple.sort (accessKey ∘ rows) := by
  funext j
  rw [finalRows_extract]
  exact stable_output hm hg hB hf net hc rows _ ((graphOK_iff _ _ _ _).mp hx) j

theorem finalRows_perm (hm : X+padding=2^n) (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g)
    (hf : 0<f) (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (rows : Fin X→Row w tw) (x : SortVar net f→Bool)
    (hx : graphOK net (recordKey hm hg hB) (paddedRecords hm rows) x) :
    (List.ofFn rows).Perm (List.ofFn (finalRows hg hB net x)) := by
  rw [finalRows_sorted hm hg hB hf net hc rows x hx]
  exact ((Tuple.sort (accessKey ∘ rows)).ofFn_comp_perm rows).symm

theorem finalRows_pairwise (hm : X+padding=2^n) (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g)
    (hf : 0<f) (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (rows : Fin X→Row w tw) (x : SortVar net f→Bool)
    (hx : graphOK net (recordKey hm hg hB) (paddedRecords hm rows) x) :
    (List.ofFn (finalRows hg hB net x)).Pairwise (fun a b => accessKey (w:=w) (t:=tw) a≤accessKey b) := by
  rw [finalRows_sorted hm hg hB hf net hc rows x hx,List.pairwise_ofFn]
  exact fun i j h => Tuple.monotone_sort (accessKey ∘ rows) h.le

theorem realizes_finalGuard (hg : 0<g) (hB : (2+3*w+tw)+n+1≤f*g)
    (net : Network (2^g) (X+padding)) :
    realizes (fun x (_ : Fin 1) => guardAll (finalRows hg hB net (fun j => x (Fintype.equivFin _ j)))) (X*(8*w+8)) := by
  unfold finalRows
  simp only [packBits_eq_pack]
  exact realizes_guardAll (fun i j => Fintype.equivFin _ (finalVar hg hB net i j))

end
end TaggedMemory
namespace TaggedMemory
open TaggedRaw TaggedChrono TaggedSort LongSort
noncomputable section
variable (registers extraAccesses w : Nat)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords→Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
local notation "X" => initCount w program advice inputWords inputAddress + cap*slots extraAccesses
local notation "tw" => timeWidth extraAccesses w program advice inputWords inputAddress cap

theorem finalGuard_rawMemory {n padding f g : Nat} (hm : X+padding=2^n) (hg : 0<g)
    (hB : (2+3*w+tw)+n+1≤f*g) (hf : 0<f) (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (input : Input w inputWords)
    (tr : Trace registers extraAccesses w program advice inputWords inputAddress cap)
    (hi : rawInitOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input tr)
    (hr : ∀ i, rawRowOK registers extraAccesses w program advice inputWords inputAddress cap i (tr.2 i))
    (x : SortVar net f→Bool)
    (hx : graphOK net (recordKey hm hg hB) (paddedRecords hm
      (flatAccess registers extraAccesses w program advice inputWords inputAddress cap tr)) x) :
    guardAll (finalRows hg hB net x)=true ↔ rawMemory registers extraAccesses w program advice inputWords inputAddress cap tr := by
  let rows := flatAccess registers extraAccesses w program advice inputWords inputAddress cap tr
  have hp := finalRows_perm hm hg hB hf net hc rows x hx
  have hs := finalRows_pairwise hm hg hB hf net hc rows x hx
  have he := finalRows_sorted hm hg hB hf net hc rows x hx
  have hcan (i : Fin X) : Canonical (finalRows hg hB net x i) := by
    rw [he]
    exact raw_canonical _ (flatRecordOK registers extraAccesses w program advice inputWords inputAddress initOrder cap input tr hi hr _)
  rw [guardAll_iff _ hcan hs]
  exact (flatMemory_iff_accessKey registers extraAccesses w program advice inputWords inputAddress initOrder cap input tr
    (List.ofFn (finalRows hg hB net x)) hi hr hp hs).symm

end
end TaggedMemory

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG
open Classical
open scoped BigOperators
noncomputable section
variable {P T S : Type}
variable {n m : Nat} (c : Circuit n m)
abbrev Aux := Fin 2 ⊕ Fin c.gates.length
abbrev Free := (T⊕S)⊕Aux c
variable (e : (P⊕(T⊕S)) ≃ Fin n)
def parts : ((Fin 2⊕Fin n)⊕Fin c.gates.length) ≃ Fin (Size c) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
def nameParts : ((Fin 2⊕(P⊕(T⊕S)))⊕Fin c.gates.length) ≃ P⊕Free (T:=T) (S:=S) c :=
  ⟨fun x => match x with
     | .inl (.inl i) => .inr (.inr (.inl i))
     | .inl (.inr (.inl p)) => .inl p
     | .inl (.inr (.inr t)) => .inr (.inl t)
     | .inr i => .inr (.inr (.inr i)),
   fun x=>match x with
     | .inl p => .inl (.inr (.inl p))
     | .inr (.inl t) => .inl (.inr (.inr t))
     | .inr (.inr (.inl i)) => .inl (.inl i)
     | .inr (.inr (.inr i)) => .inr i,
   by rintro ((i|(p|t))|j) <;> rfl,
   by rintro (p|(t|(i|j))) <;> rfl⟩

def names : Fin (Size c) ≃ P⊕Free (T:=T) (S:=S) c :=
  (parts c).symm.trans ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) e.symm) (Equiv.refl _)).trans (nameParts c))
def primaryName : P⊕(T⊕S) → P⊕Free (T:=T) (S:=S) c :=
  Sum.elim Sum.inl (fun t=>Sum.inr (Sum.inl t))

theorem parts_input (i : Fin n) : parts c (.inl (.inr i))=inputWire c i := by
  apply Fin.ext
  rfl

theorem names_input (i : Fin n) :
    names c e (inputWire c i)=primaryName c (e.symm i) := by
  rw [← parts_input c i]
  unfold names
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases he : e.symm i with p|t <;> simp [primaryName,nameParts,Equiv.trans_apply,he]

def primary (v : P⊕(T⊕S)→Bool) : Fin n→Bool := v ∘ e.symm
def liftValue (v : Fin (Size c)→Bool) : P⊕Free (T:=T) (S:=S) c→Bool :=
  v ∘ (names c e).symm
def readValue (a : P⊕Free (T:=T) (S:=S) c→Bool) : Fin (Size c)→Bool :=
  a ∘ names c e

theorem read_lift (v : Fin (Size c)→Bool) : readValue c e (liftValue c e v)=v := by
  funext i
  change v ((names c e).symm (names c e i))=v i
  rw [Equiv.symm_apply_apply]
theorem lift_read (a : P⊕Free (T:=T) (S:=S) c→Bool) : liftValue c e (readValue c e a)=a := by
  funext i
  change a (names c e ((names c e).symm i))=a i
  rw [Equiv.apply_symm_apply]

def primaryOf (a : P⊕Free (T:=T) (S:=S) c→Bool) : P⊕(T⊕S)→Bool :=
  a ∘ primaryName c

theorem inputs_read (a : P⊕Free (T:=T) (S:=S) c→Bool) :
    inputsOf c (readValue c e a) = primary e (primaryOf c a) := by
  funext i
  change a (names c e (inputWire c i))=a (primaryName c (e.symm i))
  rw [names_input]

def extendPrimary (x : P⊕(T⊕S)→Bool) : P⊕Free (T:=T) (S:=S) c→Bool :=
  liftValue c e (value c (primary e x))

theorem input_value (x : Fin n→Bool) : inputsOf c (value c x)=x := by
  funext i
  exact input_wire x c.gates i

theorem extend_primary (x : P⊕(T⊕S)→Bool) : primaryOf c (extendPrimary c e x)=x := by
  funext i
  have h := congrFun (inputs_read c e (extendPrimary c e x)) (e i)
  rw [extendPrimary,read_lift,input_value] at h
  change x (e.symm (e i)) = primaryOf c (extendPrimary c e x) (e.symm (e i)) at h
  simpa using h.symm

theorem extend_core (hc : c.valid) (x : P⊕(T⊕S)→Bool) :
    coreOK c hc (readValue c e (extendPrimary c e x)) := by
  rw [extendPrimary,read_lift]
  apply (coreOK_iff c hc _).mpr
  rw [input_value]

theorem recover (hc : c.valid) (a : P⊕Free (T:=T) (S:=S) c→Bool)
    (h : coreOK c hc (readValue c e a)) : a=extendPrimary c e (primaryOf c a) := by
  have he := (coreOK_iff c hc _).mp h
  rw [inputs_read] at he
  unfold extendPrimary
  rw [← he,lift_read]

theorem unique_extension (hc : c.valid) (x : P⊕(T⊕S)→Bool) :
    ∃! a : P⊕Free (T:=T) (S:=S) c→Bool, primaryOf c a=x ∧ coreOK c hc (readValue c e a) := by
  refine ⟨extendPrimary c e x,⟨extend_primary c e x,extend_core c e hc x⟩,?_⟩
  intro a ha
  rw [recover c e hc a ha.2,ha.1]
end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor
open scoped BigOperators
open Classical
noncomputable section
variable {P T S C B : Type} [Fintype P] [Fintype T] [Fintype S] [Fintype C] [Fintype B]
variable {n q : Nat} (c : Circuit n (q+1)) (hc : c.valid)
variable (e : (P⊕(T⊕S)) ≃ Fin n)
variable (sortPort : C×B→S) (tagOK : C→(B→Bool)→Prop)
def request : Fin q→Fin (q+1) := Fin.castSucc
def want : Fin q→Bool := fun _=>true
def sign : Fin (q+1) := Fin.last q
def tagNames (a : C×B) : P⊕Free (T:=T) (S:=S) c := .inr (.inl (.inr (sortPort a)))
def varGraph : Occ (C:=C) (B:=B) (arity (q:=q) c) → P⊕Free (T:=T) (S:=S) c :=
  graphVar c hc request sign (names c e) (tagNames c sortPort)
def graphTable := table c (want (q:=q))
def graphCheck (a : P⊕(T⊕S)→Bool) : Prop :=
  (∀ k : Fin q, c.run (primary e a) (request k)=true) ∧
    ∀ j : C, tagOK j (fun b=>a (.inr (.inr (sortPort (j,b)))))
theorem graphCheck_iff (a : P⊕Free (T:=T) (S:=S) c→Bool) :
    origVerified (arity (q:=q) c) (varGraph c hc e sortPort) (graphTable c) tagOK a ↔
      coreOK c hc (readValue c e a) ∧ graphCheck c e sortPort tagOK (primaryOf c a) := by
  unfold varGraph graphTable
  rw [graph_semantics]
  change coreOK c hc (readValue c e a) ∧
    (∀ k, c.run (inputsOf c (readValue c e a)) (request k)=true) ∧
      (∀ j : C, tagOK j (fun b=>a (.inr (.inl (.inr (sortPort (j,b))))))) ↔ _
  rw [inputs_read]
  rfl

theorem graphCheck_extend (hc : c.valid) (x : P⊕(T⊕S)→Bool) :
    origVerified (arity (q:=q) c) (varGraph c hc e sortPort) (graphTable c) tagOK (extendPrimary c e x) ↔
      graphCheck c e sortPort tagOK x := by
  rw [graphCheck_iff,extend_primary]
  exact and_iff_right (extend_core c e hc x)

def freeExtend (x : P→Bool) (b : (T⊕S)→Bool) : Free (T:=T) (S:=S) c→Bool :=
  fun f => extendPrimary c e (Sum.elim x b) (.inr f)

theorem freeExtend_pin (x : P→Bool) (b : (T⊕S)→Bool) :
    Sum.elim x (freeExtend c e x b)=extendPrimary c e (Sum.elim x b) := by
  funext i
  cases i with
  | inr f => rfl
  | inl p =>
    have h := congrFun (extend_primary c e (Sum.elim x b)) (.inl p)
    exact h.symm

theorem freeExtend_recover (x : P→Bool) (b : (T⊕S)→Bool) :
    (fun z=>freeExtend c e x b (.inl z))=b := by
  funext z
  exact congrFun (extend_primary c e (Sum.elim x b)) (.inr z)

theorem primaryOf_sum (x : P→Bool) (f : Free (T:=T) (S:=S) c→Bool) :
    primaryOf c (Sum.elim x f)=Sum.elim x (fun z=>f (.inl z)) := by
  funext z; cases z <;> rfl

theorem graphCheck_fixed_unique (x : P→Bool) (R : (T→Bool)→Prop)
    (h : ∃! b : (T⊕S)→Bool, graphCheck c e sortPort tagOK (Sum.elim x b) ∧ R (b ∘ Sum.inl)) :
    ∃! f : Free (T:=T) (S:=S) c→Bool, origVerified (arity (q:=q) c)
      (varGraph c hc e sortPort) (graphTable c) tagOK (Sum.elim x f) ∧
       R (fun t=>f (.inl (.inl t))) := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨freeExtend c e x b,⟨?_,?_⟩,?_⟩
  · rw [freeExtend_pin,graphCheck_extend]
    exact hb.1
  · have he : (fun t=>freeExtend c e x b (.inl (.inl t)))=b ∘ Sum.inl :=
      funext fun t=>congrFun (freeExtend_recover c e x b) (.inl t)
    exact he.symm ▸ hb.2
  · intro f hf
    have h' := (graphCheck_iff c hc e sortPort tagOK _).mp hf.1
    have he : primaryOf c (Sum.elim x f)=Sum.elim x b := by
      rw [primaryOf_sum]
      have hi : (fun z=>f (.inl z))=b := hu _ ⟨(primaryOf_sum c x f) ▸ h'.2,hf.2⟩
      rw [hi]
    have hre := recover c e hc (Sum.elim x f) h'.1
    rw [he] at hre
    funext i
    exact congrFun hre (.inr i)

end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor
open scoped BigOperators
open Classical
noncomputable section
variable {n a b d : Nat}
def combine (A : (Fin n→Bool)→Fin a→Bool) (B : (Fin n→Bool)→Fin b→Bool)
    (C : (Fin n→Bool)→Fin d→Bool) (signFn : (Fin n→Bool)→Bool) :
    (Fin n→Bool)→Fin (a+b+d+1)→Bool :=
  fun x=>Fin.append (Fin.append (Fin.append (A x) (B x)) (C x)) (fun _ : Fin 1=>signFn x)
theorem combine_realizes
    {A : (Fin n→Bool)→Fin a→Bool} {B : (Fin n→Bool)→Fin b→Bool}
    {C : (Fin n→Bool)→Fin d→Bool} {s : (Fin n→Bool)→Bool} {BA BB BC BS : Nat}
    (hA : realizes A BA) (hB : realizes B BB) (hC : realizes C BC)
    (hS : realizes (fun x (_ : Fin 1)=>s x) BS) :
    realizes (combine A B C s) (BA+BB+BC+BS) :=
  realizes_parallel (realizes_parallel (realizes_parallel hA hB) hC) hS

theorem combined_checks (A : (Fin n→Bool)→Fin a→Bool) (B : (Fin n→Bool)→Fin b→Bool)
    (C : (Fin n→Bool)→Fin d→Bool) (s : (Fin n→Bool)→Bool) (x : Fin n→Bool) :
    (∀ i : Fin (a+b+d), combine A B C s x i.castSucc=true) ↔
      (∀ i, A x i=true) ∧ (∀ i, B x i=true) ∧ ∀ i,C x i=true := by
  have he : (fun i : Fin (a+b+d) => combine A B C s x i.castSucc) =
      Fin.append (Fin.append (A x) (B x)) (C x) := by
    funext i
    change Fin.append (Fin.append (Fin.append (A x) (B x)) (C x)) (fun _ : Fin 1=>s x) (i.castAdd 1)=_
    rw [Fin.append_left]
  rw [show (∀ i : Fin (a+b+d), combine A B C s x i.castSucc=true) ↔
      ∀ i : Fin (a+b+d), Fin.append (Fin.append (A x) (B x)) (C x) i=true by rw [← he]]
  constructor
  · intro h
    exact ⟨fun i=>by simpa using h ((i.castAdd b).castAdd d),
       fun i=>by simpa using h ((Fin.natAdd a i).castAdd d),
       fun i=>by simpa using h (Fin.natAdd (a+b) i)⟩
  · rintro ⟨hA,hB,hC⟩ i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      induction i using Fin.addCases with
      | left i => simpa using hA i
      | right i => simpa using hB i
    | right i => simpa using hC i

theorem combined_sign (A : (Fin n→Bool)→Fin a→Bool) (B : (Fin n→Bool)→Fin b→Bool)
    (C : (Fin n→Bool)→Fin d→Bool) (s : (Fin n→Bool)→Bool) (x : Fin n→Bool) :
    combine A B C s x (Fin.last (a+b+d))=s x := by
  change combine A B C s x (Fin.natAdd (a+b+d) (0:Fin 1))=_
  simp [combine]

end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor TaggedFinal
open scoped BigOperators
open Classical
noncomputable section
variable {P T S C : Type} [Fintype P] [Fintype T] [Fintype S] [Fintype C]
variable {p n q n0 g0 : Nat} (c : Circuit n (q+1)) (hc : c.valid)
variable (e : (P⊕(T⊕S)) ≃ Fin n) (ePin : P ≃ Fin p)
variable (sortPort : C×TaggedFinal.B (n0:=n0) (g0:=g0)→S)
variable (tagOK : C→(TaggedFinal.B (n0:=n0) (g0:=g0)→Bool)→Prop)

def traceFree : T ↪ Free (T:=T) (S:=S) c :=
  ⟨fun t=>.inl (.inl t),by intro a b hh; exact Sum.inl.inj (Sum.inl.inj hh)⟩

theorem graph_sound_of_primary {Input Trace Choice Execution : Type}
    (pinVal : Input→Fin p→Bool) (traceFrom : (T→Bool)→Trace) (choices : Trace→Choice)
    (execute : Input→Choice→Option Execution) (accepted : Execution→Bool)
    (represents : Input→Trace→Execution→Prop) (signFn : Execution→Bool)
    (sound : ∀ (input : Input) (b : (T⊕S)→Bool),
      graphCheck c e sortPort tagOK (Sum.elim (pinVal input ∘ ePin) b) →
      ∃ run, execute input (choices (traceFrom (b ∘ Sum.inl)))=some run ∧ accepted run=true ∧
        represents input (traceFrom (b ∘ Sum.inl)) run ∧
        c.run (primary e (Sum.elim (pinVal input ∘ ePin) b)) sign=signFn run)
    (input : Input) (b : Free (T:=T) (S:=S) c→Bool)
    (h : origVerified (arity (q:=q) c) (varGraph c hc e sortPort) (graphTable c) tagOK (Sum.elim (pinVal input ∘ ePin) b)) :
    ∃ run, execute input (choices (traceFrom (b ∘ traceFree c)))=some run ∧ accepted run=true ∧
      represents input (traceFrom (b ∘ traceFree c)) run ∧
      origWeight (arity (q:=q) c) (varGraph c hc e sortPort) ePin (graphTable c) (pinVal input) b=
        (if signFn run then -1 else 1) := by
  obtain ⟨hcore,hcheck⟩ := (graphCheck_iff c hc e sortPort tagOK _).mp h
  rw [primaryOf_sum] at hcheck
  obtain ⟨run,hr,ha,hrep,hsign⟩ := sound input (fun z=>b (.inl z)) hcheck
  refine ⟨run,hr,ha,hrep,?_⟩
  unfold origWeight varGraph graphTable
  rw [graph_weight c hc request want sign (names c e) (tagNames c sortPort) tagOK _ h]
  change (if c.run (inputsOf c (readValue c e (Sum.elim (pinVal input ∘ ePin) b))) sign then (-1:Int) else 1) = _
  rw [inputs_read,primaryOf_sum,hsign]

theorem graph_complete_of_primary {Input Trace Choice Execution : Type}
    (pinVal : Input→Fin p→Bool) (traceFrom : (T→Bool)→Trace) (choices : Trace→Choice)
    (execute : Input→Choice→Option Execution) (accepted : Execution→Bool)
    (complete : ∀ (input : Input) ch run, execute input ch=some run → accepted run=true →
      ∃! b : (T⊕S)→Bool, graphCheck c e sortPort tagOK (Sum.elim (pinVal input ∘ ePin) b) ∧
        choices (traceFrom (b ∘ Sum.inl))=ch)
    (input : Input) (ch : Choice) (run : Execution) (hr : execute input ch=some run) (ha : accepted run=true) :
    ∃! b : Free (T:=T) (S:=S) c→Bool,
      origVerified (arity (q:=q) c) (varGraph c hc e sortPort) (graphTable c) tagOK (Sum.elim (pinVal input ∘ ePin) b) ∧
        choices (traceFrom (b ∘ traceFree c))=ch :=
  graphCheck_fixed_unique c hc e sortPort tagOK (pinVal input ∘ ePin)
    (fun t=>choices (traceFrom t)=ch) (complete input ch run hr ha)

end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor TaggedFinal
open Classical
open scoped BigOperators
noncomputable section
variable {P T S C : Type} [Fintype P] [Fintype T] [Fintype S] [Fintype C]
variable {p n q n0 g0 : Nat} (c : Circuit n (q+1)) (hc : c.valid)
variable (e : (P⊕(T⊕S)) ≃ Fin n) (ePin : P ≃ Fin p)
variable (sortPort : C×TaggedFinal.B (n0:=n0) (g0:=g0)→S)
theorem graph_budget :
    let ar := arity (q:=q) c
    let v := varGraph c hc e sortPort
    tables ar v + Fintype.card C + (tensorPorts ar v ePin).length + 3*Fintype.card C*n0*g0 + p ≤
    5*(5*c.gates.length + 2*q + 8 + Fintype.card C + 3*Fintype.card C*n0*g0 + p + Fintype.card T + Fintype.card S) := by
  dsimp
  have h := budget (arity (q:=q) c) (varGraph c hc e sortPort) ePin
  have hG := table_count (q:=q) c
  have hInc := incidence_count (q:=q) c
  have hO : Fintype.card (Occ (C:=C) (B:=TaggedFinal.B (n0:=n0) (g0:=g0)) (arity (q:=q) c)) =
    2+3*c.gates.length+q+1+Fintype.card C*(3*n0*g0) := by
    simp only [Occ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod,TaggedFinal.B,hInc]
    ring
  have hF : Fintype.card (Free (T:=T) (S:=S) c)=Fintype.card T+Fintype.card S+2+c.gates.length := by
    simp [Free,Aux]; omega
  rw [hG,hO,hF] at h
  convert h using 1 <;> ring
end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor TaggedFinal
open Classical
open scoped BigOperators
noncomputable section
variable {P T S C : Type} [Fintype P] [Fintype T] [Fintype S] [Fintype C]
variable {p n q n0 g0 : Nat} (c : Circuit n (q+1)) (hc : c.valid)
variable (e : (P⊕(T⊕S)) ≃ Fin n) (ePin : P ≃ Fin p)
variable (sortPort : C×TaggedFinal.B (n0:=n0) (g0:=g0)→S)
variable (tagOK : C→(TaggedFinal.B (n0:=n0) (g0:=g0)→Bool)→Prop)

theorem physical_from_primary {Input Trace Choice Execution : Type}
    (pinVal : Input→Fin p→Bool) (traceFrom : (T→Bool)→Trace) (choices : Trace→Choice)
    (execute : Input→Choice→Option Execution) (accepted : Execution→Bool)
    (represents : Input→Trace→Execution→Prop) (signFn : Execution→Bool)
    (sound : ∀ (input : Input) (b : (T⊕S)→Bool),
      graphCheck c e sortPort tagOK (Sum.elim (pinVal input ∘ ePin) b) →
      ∃ run, execute input (choices (traceFrom (b ∘ Sum.inl)))=some run ∧ accepted run=true ∧
        represents input (traceFrom (b ∘ Sum.inl)) run ∧
        c.run (primary e (Sum.elim (pinVal input ∘ ePin) b)) sign=signFn run)
    (complete : ∀ (input : Input) ch run, execute input ch=some run → accepted run=true →
      ∃! b : (T⊕S)→Bool, graphCheck c e sortPort tagOK (Sum.elim (pinVal input ∘ ePin) b) ∧
        choices (traceFrom (b ∘ Sum.inl))=ch) :
    let ar := arity (q:=q) c
    let v := varGraph c hc e sortPort
    let orig := graphTable c
    let tr := traceIndex (fanCount v) (traceFree c)
    ∀ input,
      (∀ s : Fin (count ar v)→Bool, indexed ar v ePin orig tagOK (pinVal input) s →
        ∃ run, execute input (choices (traceFrom (s ∘ tr)))=some run ∧
          accepted run=true ∧ represents input (traceFrom (s ∘ tr)) run ∧
          (if indexed ar v ePin orig tagOK (pinVal input) s then physicalWeight ar v ePin orig (pinVal input) s else 0)=
            (if signFn run then -1 else 1)) ∧
      ∀ ch run, execute input ch=some run → accepted run=true →
        ∃! s : Fin (count ar v)→Bool, indexed ar v ePin orig tagOK (pinVal input) s ∧
          choices (traceFrom (s ∘ tr))=ch := by
  exact exact_endpoints (arity (q:=q) c) (varGraph c hc e sortPort) ePin (graphTable c) tagOK
    (traceFree c) pinVal traceFrom choices execute accepted represents signFn
    (graph_sound_of_primary c hc e ePin sortPort tagOK pinVal traceFrom choices execute accepted represents signFn sound)
    (graph_complete_of_primary c hc e ePin sortPort tagOK pinVal traceFrom choices execute accepted complete)

end
end TaggedSingle
namespace TaggedSingle
open SignedTraceCircuit TaggedDAG TaggedTensor TaggedFinal
open Classical
open scoped BigOperators
noncomputable section
variable {P T S C B : Type} [Fintype P] [Fintype T] [Fintype S] [Fintype C] [Fintype B]
variable {n a b d : Nat} (c : Circuit n (a+b+d+1))
variable (e : (P⊕(T⊕S)) ≃ Fin n)
variable (sortPort : C×B→S) (tagOK : C→(B→Bool)→Prop)
variable (A : (Fin n→Bool)→Fin a→Bool) (Bf : (Fin n→Bool)→Fin b→Bool)
variable (Ck : (Fin n→Bool)→Fin d→Bool) (sf : (Fin n→Bool)→Bool)

theorem good_primary_iff (hrun : ∀ x,c.run x=combine A Bf Ck sf x) (x : P⊕(T⊕S)→Bool) :
    graphCheck c e sortPort tagOK x ↔
      (∀ i,A (primary e x) i=true) ∧ (∀ i,Bf (primary e x) i=true) ∧
      (∀ i,Ck (primary e x) i=true) ∧
        ∀ j,tagOK j (fun b=>x (.inr (.inr (sortPort (j,b))))) := by
  unfold graphCheck request
  rw [hrun,combined_checks]
  tauto

theorem actual_sign (hrun : ∀ x,c.run x=combine A Bf Ck sf x) (x : P⊕(T⊕S)→Bool) :
    c.run (primary e x) sign=sf (primary e x) := by
  rw [hrun]
  exact combined_sign A Bf Ck sf _

end
end TaggedSingle
namespace TaggedSingle
theorem aggregate_budget {H gates q calls tagPorts pins traceBits sortVars kg kq kc kt kp kr ks : Nat}
    (hH : 1≤H)
    (hg : gates≤kg*H) (hq : q≤kq*H) (hc : calls≤kc*H)
    (ht : tagPorts≤kt*H) (hp : pins≤kp*H) (hr : traceBits≤kr*H) (hs : sortVars≤ks*H) :
    5*(5*gates+2*q+8+calls+tagPorts+pins+traceBits+sortVars) ≤
      (5*(5*kg+2*kq+8+kc+kt+kp+kr+ks))*H := by
  calc
    _ ≤ 5*(5*(kg*H)+2*(kq*H)+8*H+kc*H+kt*H+kp*H+kr*H+ks*H) := by
      gcongr
      omega
    _ = _ := by ring
end TaggedSingle

namespace TaggedFinal
theorem pow2_ge_square (m : Nat) (hm : 4 ≤ m) : m ^ 2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | @succ m hm ih =>
    rw [show (2:Nat)^(m+1)=2^m*2 by rw [pow_succ]]
    have hmul := Nat.mul_le_mul_right m hm
    nlinarith
theorem threshold (A m : Nat) (hm : 2*(A+10)+4 ≤ m) :
    let h := 2^m
    let g := h-(A+10)*m
    h/2 ≤ g ∧ 4 ≤ g ∧ 2^g=(2^h/h^A)/h^10 := by
  dsimp
  have hp := pow2_ge_square m (by omega)
  have h1 : 2*(A+10) ≤ m - 4 := by omega
  have h2 := Nat.mul_le_mul_right m h1
  have h3 : 2*((A+10)*m)+8 ≤ 2^m := by
    calc
      _ ≤ (m - 4)*m+8 := by nlinarith
      _ ≤ m ^ 2 := by
        have he : m - 4 + 4 = m := by omega
        nlinarith
      _ ≤ _ := hp
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.div_div_eq_div_mul,← pow_add,← pow_mul]
  have he : m*(A+10)≤2^m := by nlinarith
  rw [Nat.pow_div he (by decide)]
  congr 2
  ring
end TaggedFinal

namespace TaggedSingle
open TaggedSort LongSort
noncomputable section
variable {g f M : Nat} (net : Network (2^g) M)
def actualTag (a : Port g→Bool) : Prop :=
  Tag (fun j=>TaggedChrono.pack (fun b=>a (0,j,b)))
      (fun j=>TaggedChrono.pack (fun b=>a (1,j,b)))
      (fun j=>TaggedChrono.pack (fun b=>a (2,j,b)))
theorem pack_eq_packBits (a : Fin g→Bool) : TaggedChrono.pack a=packBits a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (TaggedChrono.pack_getLsbD a ⟨i,hi⟩).trans (packBits_get a i hi).symm
theorem actualTag_eq (x : SortVar net f→Bool) (c : CallId net f) :
    actualTag (fun a=>x (portVar net c a)) ↔ graphTagOK net x c := by
  unfold actualTag graphTagOK wordAtPort
  simp only [pack_eq_packBits]
theorem sort_ordinary_tag_iff {α : Type*} [LinearOrder α] (key : Record f g→α)
    (input : Fin M→Record f g) (x : SortVar net f→Bool) :
    (initialOK net input x ∧ passOK net x ∧ orderOK net key x) ∧
      (∀ c : CallId net f, actualTag (fun a=>x (portVar net c a))) ↔ graphOK net key input x := by
  unfold graphOK
  simp only [actualTag_eq]
  tauto
end
end TaggedSingle
namespace TaggedSingle
theorem primary_pair_unique {T S : Type} (raw mem : (T→Bool)→Prop)
    (sortOK adjacent : (T→Bool)→(S→Bool)→Prop) (R : (T→Bool)→Prop)
    (hsort : ∀ t, ∃! s, sortOK t s)
    (hm : ∀ t s, sortOK t s → (adjacent t s ↔ mem t))
    (ht : ∃! t, raw t ∧ mem t ∧ R t) :
    ∃! b : (T⊕S)→Bool, (raw (b ∘ Sum.inl) ∧ sortOK (b ∘ Sum.inl) (b ∘ Sum.inr) ∧
      adjacent (b ∘ Sum.inl) (b ∘ Sum.inr)) ∧ R (b ∘ Sum.inl) := by
  obtain ⟨t,ht,hu⟩ := ht
  obtain ⟨s,hs,huniq⟩ := hsort t
  refine ⟨Sum.elim t s,⟨⟨ht.1,hs,(hm t s hs).mpr ht.2.1⟩,ht.2.2⟩,?_⟩
  intro b hb
  have het : b ∘ Sum.inl=t := hu _ ⟨hb.1.1,(hm _ _ hb.1.2.1).mp hb.1.2.2,hb.2⟩
  have hes : b ∘ Sum.inr=s := huniq _ (het ▸ hb.1.2.1)
  funext i
  cases i with
  | inl i => exact congrFun het i
  | inr i => exact congrFun hes i
end TaggedSingle

namespace TaggedSingle
open TaggedChrono TaggedRaw TaggedFinal
noncomputable section
def traceUnpack {initCount cap accessWidth rowWidth : Nat}
    (t : (Fin initCount→BitVec accessWidth)×(Fin cap→BitVec rowWidth)) :
    TraceBit initCount cap accessWidth rowWidth→Bool
  | .inl (i,k) => (t.1 i).getLsbD k.val
  | .inr (i,k) => (t.2 i).getLsbD k.val

theorem pack_unpack {initCount cap accessWidth rowWidth : Nat}
    (t : (Fin initCount→BitVec accessWidth)×(Fin cap→BitVec rowWidth)) :
    tracePack (traceUnpack t)=t := by
  apply Prod.ext
  · funext i
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact pack_getLsbD _ ⟨k,hk⟩
  · funext i
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact pack_getLsbD _ ⟨k,hk⟩

variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)

theorem rawChoice_unique (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices=some run)
    (ha : accepted registers extraAccesses w haltExpr acceptExpr run.1=true) :
    ∃! t : Trace registers extraAccesses w program advice inputWords inputAddress cap,
      (rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t ∧
       rawMemory registers extraAccesses w program advice inputWords inputAddress cap t) ∧
       traceChoices registers extraAccesses w program advice inputWords inputAddress cap t=choices := by
  let t := canonicalTrace registers extraAccesses w program advice inputWords inputAddress initOrder cap input run
  have ht := canonical_represents registers extraAccesses w program advice inputWords inputAddress initOrder cap input run
  have hch := traceChoices_execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices run t he ht
  have hh : rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t ∧
      rawMemory registers extraAccesses w program advice inputWords inputAddress cap t :=
    (raw_iff_run registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t).mpr
      ⟨run,by rw [hch]; exact he,ha,ht⟩
  refine ⟨t,⟨hh,hch⟩,?_⟩
  intro t' h'
  obtain ⟨run',he',ha',hr'⟩ :=
    (raw_iff_run registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input t').mp h'.1
  rw [h'.2,he] at he'
  have hre := Option.some.inj he'
  subst run'
  exact represents_unique registers extraAccesses w program advice inputWords inputAddress initOrder cap input t' t run hr' ht

abbrev BitsTrace :=
  TraceBit (initCount w program advice inputWords inputAddress) cap
    (accessWidth extraAccesses w program advice inputWords inputAddress cap)
    (rowWidth registers extraAccesses w program advice inputWords inputAddress cap)

theorem rawBitsChoice_unique (input : Input w inputWords) (choices : List (Option (Word w))) (run : Execution registers w)
    (he : execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices=some run)
    (ha : accepted registers extraAccesses w haltExpr acceptExpr run.1=true) :
    ∃! b : BitsTrace registers extraAccesses w program advice inputWords inputAddress cap→Bool,
      (rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input (tracePack b) ∧
       rawMemory registers extraAccesses w program advice inputWords inputAddress cap (tracePack b)) ∧
       traceChoices registers extraAccesses w program advice inputWords inputAddress cap (tracePack b)=choices := by
  obtain ⟨t,ht,hu⟩ := rawChoice_unique registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input choices run he ha
  refine ⟨traceUnpack t,?_,?_⟩
  · simpa only [pack_unpack] using ht
  · intro b hb
    apply tracePack_injective
    rw [pack_unpack]
    exact hu _ hb
end
end TaggedSingle

namespace TaggedSingle
open TaggedSort LongSort
theorem stable_output_list {w t n X padding g f : Nat} (hm : X+padding=2^n) (hg : 0<g)
    (hb : (2+3*w+t)+n+1≤f*g) (hf : 0<f)
    (net : Network (2^g) (X+padding)) (hc : net.Correct.{0})
    (rows : Fin X → BitVec (2+3*w+t))
    (a : Assignment net f g) (ha : accepts net (recordKey hm hg hb) (paddedRecords hm rows) a) :
    let out := List.ofFn (fun j : Fin X =>
      ((unchunk hg hb (a.stage (Fin.last (rounds net)) (j.castAdd padding))).extractLsb' 0 (2+3*w+t)))
    (List.ofFn rows).Perm out ∧ out.Pairwise (fun a b => accessKey (w:=w) (t:=t) a ≤ accessKey (w:=w) (t:=t) b) := by
  dsimp only
  rw [show (fun j : Fin X => ((unchunk hg hb (a.stage (Fin.last (rounds net)) (j.castAdd padding))).extractLsb' 0 (2+3*w+t))) =
    rows ∘ Tuple.sort (accessKey ∘ rows) from funext (stable_output hm hg hb hf net hc rows a ha)]
  constructor
  · exact ((Tuple.sort (accessKey ∘ rows)).ofFn_comp_perm rows).symm
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact Tuple.monotone_sort (accessKey ∘ rows) hij.le
end TaggedSingle

namespace TaggedPrimary
open TaggedChrono TaggedRaw TaggedSort LongSort SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section

theorem packs_eq {m : Nat} (x : Fin m → Bool) : SignedTraceCircuit.pack x = TaggedChrono.pack x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (SignedTraceCircuit.pack_bit x ⟨i,hi⟩).trans (TaggedChrono.pack_getLsbD x ⟨i,hi⟩).symm

variable (r a w : Nat)
variable (program advice : List (Option (Word w) × Word w)) (iw : Nat)
variable (addr : Fin iw → Option (Word w)) (cap : Nat)
abbrev X := initCount w program advice iw addr+cap*slots a
abbrev tw := timeWidth a w program advice iw addr cap
abbrev P := Fin (iw*w)
abbrev T := TaggedChrono.TraceBit r a w program advice iw addr cap
variable {g f padding : Nat}
variable (net : Network (2^g) (X a w program advice iw addr cap+padding))
abbrev S := SortVar net f
abbrev Primary := P w iw ⊕ (T r a w program advice iw addr cap ⊕ SortVar net f)
abbrev nInput := Fintype.card (Primary r a w program advice iw addr cap (f:=f) net)
def e : Primary r a w program advice iw addr cap (f:=f) net ≃ Fin (nInput r a w program advice iw addr cap (f:=f) net) := Fintype.equivFin _

def input (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) : Input w iw :=
  fun i=>TaggedChrono.pack (fun j=>x (.inl (finProdFinEquiv (i,j))))
def trace (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) :
    Trace r a w program advice iw addr cap :=
  TaggedFinal.tracePack (fun b=>x (.inr (.inl b)))
def sortBits (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) :
    SortVar net f → Bool := fun b=>x (.inr (.inr b))

def inputPin (i : Fin iw) (j : Fin w) : Fin (nInput r a w program advice iw addr cap (f:=f) net) :=
  e r a w program advice iw addr cap net (.inl (finProdFinEquiv (i,j)))
def tracePin (b : T r a w program advice iw addr cap) : Fin (nInput r a w program advice iw addr cap (f:=f) net) :=
  e r a w program advice iw addr cap net (.inr (.inl b))
def sortPin (b : SortVar net f) : Fin (nInput r a w program advice iw addr cap (f:=f) net) :=
  e r a w program advice iw addr cap net (.inr (.inr b))
theorem input_recover (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) (i : Fin iw) :
    SignedTraceCircuit.pack (fun j=>TaggedSingle.primary (e r a w program advice iw addr cap net) x
      (inputPin r a w program advice iw addr cap net i j))=input r a w program advice iw addr cap net x i := by
  rw [packs_eq]
  congr 1
  funext j
  simp [TaggedSingle.primary,inputPin,input]
theorem trace_recover (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) :
    ( (fun i=>SignedTraceCircuit.pack (fun j=>TaggedSingle.primary (e r a w program advice iw addr cap net) x
      (tracePin r a w program advice iw addr cap net (.inl (i,j))))),
      (fun i=>SignedTraceCircuit.pack (fun j=>TaggedSingle.primary (e r a w program advice iw addr cap net) x
      (tracePin r a w program advice iw addr cap net (.inr (i,j)))))) =
      trace r a w program advice iw addr cap net x := by
  apply Prod.ext <;> funext i <;> simp only [Prod.fst,Prod.snd] <;> rw [packs_eq] <;> congr 1 <;> funext j <;> simp [tracePin,TaggedSingle.primary,trace,TaggedFinal.tracePack]
theorem sort_recover (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) :
    (fun b=>TaggedSingle.primary (e r a w program advice iw addr cap net) x (sortPin r a w program advice iw addr cap net b)) =
      sortBits r a w program advice iw addr cap net x := by
  funext b
  simp [sortPin,TaggedSingle.primary,sortBits]

theorem input_literal (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) (p : P w iw) :
    (((List.ofFn (input r a w program advice iw addr cap net x)).flatMap SignedTraceCircuit.bits)[p.val]?).getD false = x (.inl p) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective p
  have he : (finProdFinEquiv (i,j)).val = i.val*w+j.val := by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [he]
  rw [TaggedFinal.pin_lookup]
  exact TaggedChrono.pack_getLsbD _ _

def rawTraceBit (p : RawBit (X a w program advice iw addr cap) (2+3*w+tw a w program advice iw addr cap)) :
    T r a w program advice iw addr cap :=
  (Fin.addCases (m:=initCount w program advice iw addr) (n:=cap*slots a)
    (motive:=fun _=>Fin (accessWidth a w program advice iw addr cap) → T r a w program advice iw addr cap)
    (fun (i : Fin (initCount w program advice iw addr)) (j : Fin (accessWidth a w program advice iw addr cap))=> (Sum.inl (i,j) : T r a w program advice iw addr cap))
    (fun (i : Fin (cap*slots a)) (j : Fin (accessWidth a w program advice iw addr cap))=>Sum.inr
       (⟨i.val/slots a,(Nat.div_lt_iff_lt_mul (by simp [slots])).2 i.isLt⟩,
        ⟨4+w+2*stateWidth r w+(i.val%slots a)*accessWidth a w program advice iw addr cap+j.val,by
          have hi : i.val%slots a < slots a := Nat.mod_lt _ (by simp [slots])
          have H := Nat.mul_le_mul_right (accessWidth a w program advice iw addr cap) (Nat.succ_le_of_lt hi)
          rw [Nat.succ_mul] at H
          have hj := j.isLt
          change 4+w+2*stateWidth r w+i.val%slots a*accessWidth a w program advice iw addr cap+j.val < rowWidth r a w program advice iw addr cap
          unfold rowWidth
          omega⟩))
    p.1) p.2

def rawPin (p : RawBit (X a w program advice iw addr cap) (2+3*w+tw a w program advice iw addr cap)) :
    Fin (nInput r a w program advice iw addr cap (f:=f) net) :=
  tracePin r a w program advice iw addr cap net (rawTraceBit r a w program advice iw addr cap p)

theorem rawRows_recover (x : Primary r a w program advice iw addr cap (f:=f) net → Bool) :
    TaggedSortOrdinary.rawRows (rawPin r a w program advice iw addr cap net)
      (TaggedSingle.primary (e r a w program advice iw addr cap net) x) =
      flatAccess r a w program advice iw addr cap (trace r a w program advice iw addr cap net x) := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [TaggedSortOrdinary.rawRows_bit (p:=(i,⟨j,hj⟩))]
  simp only [rawPin,tracePin,TaggedSingle.primary,Function.comp_def,Equiv.symm_apply_apply]
  induction i using Fin.addCases with
  | left i =>
    simp only [rawTraceBit,Fin.addCases_left,flatAccess,trace,TaggedFinal.tracePack]
    exact (TaggedChrono.pack_getLsbD (fun k : Fin (accessWidth a w program advice iw addr cap)=>x (.inr (.inl (.inl (i,k))))) ⟨j,hj⟩).symm
  | right i =>
    simp only [rawTraceBit,Fin.addCases_right,flatAccess,slotAt,trace,TaggedFinal.tracePack]
    rw [BitVec.getLsbD_extractLsb']
    simp only [hj,decide_true,Bool.true_and]
    let ii : Fin cap := ⟨i.val/slots a,(Nat.div_lt_iff_lt_mul (by simp [slots])).2 i.isLt⟩
    let jj : Fin (rowWidth r a w program advice iw addr cap) :=
      ⟨4+w+2*stateWidth r w+(i.val%slots a)*accessWidth a w program advice iw addr cap+j,by
        have hi : i.val%slots a < slots a := Nat.mod_lt _ (by simp [slots])
        have H := Nat.mul_le_mul_right (accessWidth a w program advice iw addr cap) (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at H
        have hj' : j < accessWidth a w program advice iw addr cap := hj
        unfold rowWidth
        omega⟩
    exact (TaggedChrono.pack_getLsbD (fun k : Fin (rowWidth r a w program advice iw addr cap)=>x (.inr (.inl (.inr (ii,k))))) jj).symm

end
end TaggedPrimary

namespace TaggedPrimary
open TaggedChrono TaggedRaw TaggedSort LongSort SignedTraceCircuit SignedTraceAssembly
open Classical
noncomputable section
theorem aggregateSupplier (r a : Nat) (processor : WType (StepArity r a))
    (haltExpr acceptExpr : Expr r a) (resetExpr : Register r → Expr r a) :
    ∃ K : Nat, ∀ w (program advice : List (Option (Word w) × Word w)) iw
      (addr : Fin iw → Option (Word w)) (resetSource : Register r → Option (Fin 3 × Nat))
      (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) cap
      (g f padding n : Nat) (hm : X a w program advice iw addr cap+padding=2^n)
      (hg4 : 4 ≤ g) (hg : 0 < g)
      (hB : (2+3*w+tw a w program advice iw addr cap)+n+1 ≤ f*g)
      (net : Network (2^g) (X a w program advice iw addr cap+padding)),
      ∃ c : Circuit (nInput r a w program advice iw addr cap (f:=f) net) 4,
        c.valid ∧ c.gates.length ≤
          2*K*(loadedLength w program advice iw+cap+1)*TaggedChronCircuit.wideBudget w (tw a w program advice iw addr cap) +
            3*bitBudget net f + X a w program advice iw addr cap*(8*w+8) ∧
        ∀ x : Primary r a w program advice iw addr cap (f:=f) net → Bool,
          (TaggedSingle.graphCheck c (e r a w program advice iw addr cap net)
            (fun p=>portVar net p.1 p.2) (fun _=>TaggedSingle.actualTag) x ↔
             rawLocal r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap
               (input r a w program advice iw addr cap net x) (trace r a w program advice iw addr cap net x) ∧
             graphOK net (recordKey hm hg hB)
               (paddedRecords hm (flatAccess r a w program advice iw addr cap (trace r a w program advice iw addr cap net x)))
               (sortBits r a w program advice iw addr cap net x) ∧
             TaggedMemory.guardAll (TaggedMemory.finalRows hg hB net (sortBits r a w program advice iw addr cap net x))=true) ∧
          c.run (TaggedSingle.primary (e r a w program advice iw addr cap net) x) TaggedSingle.sign =
           (decodedRun r a w resetExpr program advice iw addr resetSource cap
             (input r a w program advice iw addr cap net x) (trace r a w program advice iw addr cap net x)).1.2 := by
  obtain ⟨K,hK⟩ := TaggedChronCircuit.chronologicalPinSupplier r a processor haltExpr acceptExpr resetExpr
  refine ⟨K,?_⟩
  intro w program advice iw addr resetSource initOrder cap g f padding n hm hg4 hg hB net
  let N := nInput r a w program advice iw addr cap (f:=f) net
  let E := e r a w program advice iw addr cap (f:=f) net
  let ip := inputPin r a w program advice iw addr cap (f:=f) net
  let tp := tracePin r a w program advice iw addr cap (f:=f) net
  let sp := sortPin r a w program advice iw addr cap (f:=f) net
  let rp := rawPin r a w program advice iw addr cap (f:=f) net
  let u (x : Bits N) : Input w iw := fun i=>SignedTraceCircuit.pack (fun j=>x (ip i j))
  let t (x : Bits N) : Trace r a w program advice iw addr cap :=
    (fun i=>SignedTraceCircuit.pack (fun j=>x (tp (.inl (i,j)))),fun i=>SignedTraceCircuit.pack (fun j=>x (tp (.inr (i,j)))))
  let A (x : Bits N) (_ : Fin 1) := decide (rawLocal r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap (u x) (t x))
  let signFn (x : Bits N) := (decodedRun r a w resetExpr program advice iw addr resetSource cap (u x) (t x)).1.2
  let B (x : Bits N) (_ : Fin 1) := TaggedSortOrdinary.ordinaryCheck hm hg hB net rp sp x
  let C (x : Bits N) (_ : Fin 1) := TaggedMemory.guardAll
    (TaggedMemory.finalRows hg hB net (fun b=>x (sp b)))
  let b := K*(loadedLength w program advice iw+cap+1)*TaggedChronCircuit.wideBudget w (tw a w program advice iw addr cap)
  have h : realizes (fun x=>Fin.append (A x) (fun _ : Fin 1=>signFn x)) b :=
    hK N w program advice iw addr resetSource initOrder cap ip tp
  have hA : realizes A b := by
    have h' := realizes_select h (fun i : Fin 1=>i.castAdd 1)
    simpa only [Fin.append_left] using h'
  have hS : realizes (fun x (_ : Fin 1)=>signFn x) b := by
    have h' := realizes_select h (fun i : Fin 1=>Fin.natAdd 1 i)
    simpa only [Fin.append_right] using h'
  have hB' : realizes B (3*bitBudget net f) := realizes_mono
    (TaggedSortOrdinary.ordinaryCheck_realizes hm net rp sp hg hB)
    (TaggedSortOrdinary.ordinaryBudget hm net hg4 hB)
  have hC : realizes C (X a w program advice iw addr cap*(8*w+8)) := by
    have hh := TaggedMemory.realizes_guardAll (fun i j=>sp (TaggedMemory.finalVar hg hB net i j))
    have he : (fun x (_ : Fin 1)=>TaggedMemory.guardAll
        (fun i=>TaggedMemory.fixedRow (fun j=>sp (TaggedMemory.finalVar hg hB net i j)) x))=C := by
      funext x i
      unfold C TaggedMemory.finalRows TaggedMemory.fixedRow
      congr 1
      funext j
      exact (TaggedSort.packBits_eq_pack _).symm
    rwa [he] at hh
  obtain ⟨c,hcv,hbudget,hsem⟩ := TaggedSingle.combine_realizes hA hB' hC hS
  refine ⟨c,hcv,by unfold b at hbudget; nlinarith,?_⟩
  intro x
  let y := TaggedSingle.primary E x
  have hu : u y = input r a w program advice iw addr cap net x := funext (input_recover r a w program advice iw addr cap net x)
  have ht : t y = trace r a w program advice iw addr cap net x := trace_recover r a w program advice iw addr cap net x
  have hs : (fun b=>y (sp b))=sortBits r a w program advice iw addr cap net x := sort_recover r a w program advice iw addr cap net x
  have hraw : TaggedSortOrdinary.rawRows rp y =
      flatAccess r a w program advice iw addr cap (trace r a w program advice iw addr cap net x) :=
    rawRows_recover r a w program advice iw addr cap net x
  have hchecks := TaggedSingle.combined_checks A B C signFn y
  have hsign := TaggedSingle.combined_sign A B C signFn y
  constructor
  · unfold TaggedSingle.graphCheck
    change ((∀ k : Fin 3, c.run y k.castSucc=true) ∧ _) ↔ _
    rw [hsem y,hchecks]
    simp only [Fin.forall_fin_one,A,B,C,decide_eq_true_eq,hu,ht,hs]
    have hsort := TaggedSortOrdinary.ordinaryTag_graphOK hm net rp sp hg hB y
    rw [hraw,hs] at hsort
    have htags : (∀ j : CallId net f, TaggedSingle.actualTag (fun b=>x (.inr (.inr (portVar net j b))))) ↔
        ∀ j : CallId net f,TaggedSortOrdinary.literalTag net sp y j := by
      apply forall_congr'
      intro j
      rw [TaggedSingle.actualTag_eq net (fun b=>x (.inr (.inr b))) j,
        TaggedSortOrdinary.literalTag_iff net sp y j,hs]
      rfl
    rw [htags,← hsort]
    tauto
  · change c.run y (Fin.last 3) = _
    rw [hsem y,hsign]
    simp only [signFn,hu,ht]

end
end TaggedPrimary


set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option quotPrecheck false

namespace TaggedPrimarySound
open TaggedChrono TaggedRaw TaggedSort LongSort SignedTraceCircuit TaggedSingle
open scoped BigOperators
noncomputable section

/- §A.6 exact signed verifier: use the already proved raw chronology and
memory checks, physical tag graph and unique finite circuit extension.
Author-cited OpenAI/math RAMTranscript.lean validators_iff and
GridWiringNetwork.lean typed port maps (25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0) inspired the decomposition; no OpenAI imported proof. -/

def pinVal {w n : Nat} (input : Fin n → BitVec w) : Fin (n*w) → Bool :=
  fun i => ((List.ofFn input |>.flatMap TaggedChrono.bits)[i.val]?).getD false

def packedInput {w n : Nat} (p : Fin (n*w) → Bool) : Fin n → BitVec w :=
  fun i => TaggedChrono.pack (fun k => p (finProdFinEquiv (i,k)))

theorem pinVal_lookup {w n : Nat} (input : Fin n → BitVec w) (i : Fin n) (k : Fin w) :
    pinVal input (finProdFinEquiv (i,k)) = (input i).getLsbD k.val := by
  unfold pinVal
  rw [finProdFinEquiv_apply_val]
  have hb : @TaggedChrono.bits w = @SignedTraceCircuit.bits w := rfl
  rw [hb]
  simpa only [Prod.fst,Prod.snd,Nat.mul_comm,Nat.add_comm] using TaggedFinal.pin_lookup input i k

theorem packedInput_pinVal {w n : Nat} (input : Fin n → BitVec w) :
    packedInput (pinVal input) = input := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [packedInput,TaggedChrono.pack_getLsbD (fun k=>pinVal input (finProdFinEquiv (i,k))) ⟨j,hj⟩]
  exact pinVal_lookup input i ⟨j,hj⟩

variable (registers extraAccesses w : Nat)
variable (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
variable {n padding f g : Nat} (hm : (initCount w program advice inputWords inputAddress + cap*slots extraAccesses)+padding=2^n) (hg : 0<g)
variable (hB : (2+3*w+(timeWidth extraAccesses w program advice inputWords inputAddress cap))+n+1≤f*g) (hf : 0<f)
variable (net : Network (2^g) ((initCount w program advice inputWords inputAddress + cap*slots extraAccesses)+padding)) (hcnet : net.Correct.{0})
variable (c : Circuit (Fintype.card (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f))))) 4)

/-- Actual circuit specification supplied by the checked ordinary circuit composition,
    not an assumed RAM or memory correctness statement. -/
def PrimaryEquivalent (registers extraAccesses w : Nat)
    (processor : WType (StepArity registers extraAccesses)) (haltExpr acceptExpr : Expr registers extraAccesses)
    (resetExpr : Register registers → Expr registers extraAccesses)
    (program advice : List (Option (Word w) × Word w))
    (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
    (resetSource : Register registers → Option (Fin 3 × Nat))
    (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
    {n padding f g : Nat}
    (hm : initCount w program advice inputWords inputAddress+cap*slots extraAccesses+padding=2^n) (hg : 0<g)
    (hB : (2+3*w+timeWidth extraAccesses w program advice inputWords inputAddress cap)+n+1≤f*g)
    (net : Network (2^g) (initCount w program advice inputWords inputAddress+cap*slots extraAccesses+padding))
    (c : Circuit (Fintype.card (Fin (inputWords*w)⊕(TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap⊕SortVar net f))) 4) : Prop :=
  ∀ x : Fin (inputWords*w)⊕(TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap⊕SortVar net f)→Bool,
    graphCheck (q:=3) c (Fintype.equivFin _) (fun a : CallId net f × Port g => portVar net a.1 a.2) (fun _ : CallId net f=>@actualTag g) x ↔
    rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap
      (packedInput (x ∘ Sum.inl)) (TaggedFinal.tracePack (fun z=>x (.inr (.inl z)))) ∧
    graphOK net (recordKey hm hg hB) (paddedRecords hm (flatAccess registers extraAccesses w program advice inputWords inputAddress cap
      (TaggedFinal.tracePack (fun z=>x (.inr (.inl z)))))) (fun z=>x (.inr (.inr z))) ∧
    TaggedMemory.guardAll (TaggedMemory.finalRows hg hB net (fun z=>x (.inr (.inr z))))=true

def PrimarySign (registers extraAccesses w : Nat)
    (resetExpr : Register registers → Expr registers extraAccesses)
    (program advice : List (Option (Word w) × Word w))
    (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
    (resetSource : Register registers → Option (Fin 3 × Nat)) (cap : Nat)
    {padding f g : Nat}
    (net : Network (2^g) (initCount w program advice inputWords inputAddress+cap*slots extraAccesses+padding))
    (c : Circuit (Fintype.card (Fin (inputWords*w)⊕(TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap⊕SortVar net f))) 4) : Prop :=
  ∀ x : Fin (inputWords*w)⊕(TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap⊕SortVar net f)→Bool,
    c.run (primary (Fintype.equivFin _) x) (TaggedSingle.sign (q:=3)) =
    (decodedRun registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap
      (packedInput (x ∘ Sum.inl)) (TaggedFinal.tracePack (fun z=>x (.inr (.inl z))))).1.2

include registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c
theorem graph_fixed (hcheck : PrimaryEquivalent registers extraAccesses w processor haltExpr acceptExpr resetExpr
    program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c)
    (input : (Input w inputWords)) (b : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f))→Bool) :
    (graphCheck (q:=3) c ((Fintype.equivFin (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f)))))) ((fun a : CallId net f × Port g => portVar net a.1 a.2)) ((fun _ : CallId net f => @actualTag g))) (Sum.elim (pinVal input) b) ↔
      (rawLocal registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap) input (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)) ∧ ((fun (t : (Trace registers extraAccesses w program advice inputWords inputAddress cap)) (s : (SortVar net f)→Bool) => graphOK net (recordKey hm hg hB)
  (paddedRecords hm (flatAccess registers extraAccesses w program advice inputWords inputAddress cap t)) s)) (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)) (b ∘ Sum.inr) ∧ ((fun (s : (SortVar net f)→Bool)=>TaggedMemory.guardAll (TaggedMemory.finalRows hg hB net s)=true)) (b ∘ Sum.inr) := by
  have h := hcheck (Sum.elim (pinVal input) b)
  simpa only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,packedInput_pinVal] using h

include hf hcnet
theorem primary_sound
    (hcheck : PrimaryEquivalent registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c)
    (hsign : PrimarySign registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap net c)
    (input : (Input w inputWords)) (b : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f))→Bool) (h : (graphCheck (q:=3) c ((Fintype.equivFin (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f)))))) ((fun a : CallId net f × Port g => portVar net a.1 a.2)) ((fun _ : CallId net f => @actualTag g))) (Sum.elim (pinVal input) b)) :
    ∃ run : (Execution registers w), (execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap) input ((traceChoices registers extraAccesses w program advice inputWords inputAddress cap) (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)))=some run ∧
      ((fun (run : (Execution registers w)) => accepted registers extraAccesses w haltExpr acceptExpr run.1)) run=true ∧ (represents registers extraAccesses w program advice inputWords inputAddress initOrder cap) input (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)) run ∧
      c.run (primary ((Fintype.equivFin (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f)))))) (Sum.elim (pinVal input) b)) (TaggedSingle.sign (q:=3))=run.1.2 := by
  obtain ⟨hl,hs,hg'⟩ := (graph_fixed registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c hcheck input b).mp h
  let tr : (Trace registers extraAccesses w program advice inputWords inputAddress cap) := ((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)
  let s : (SortVar net f)→Bool := b ∘ Sum.inr
  have hm' : (rawMemory registers extraAccesses w program advice inputWords inputAddress cap) tr :=
    (TaggedMemory.finalGuard_rawMemory registers extraAccesses w program advice inputWords inputAddress initOrder cap hm hg hB hf net hcnet input tr hl.1 hl.2.1 s hs).mp hg'
  obtain ⟨he,ha,hr⟩ := rawSound registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input tr hl hm'
  refine ⟨(decodedRun registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap) input tr,he,ha,hr,?_⟩
  have ht := hsign (Sum.elim (pinVal input) b)
  simpa only [tr,Function.comp_def,Sum.elim_inl,Sum.elim_inr,packedInput_pinVal] using ht

theorem primary_complete
    (hcheck : PrimaryEquivalent registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c)
    (input : (Input w inputWords)) (ch : (List (Option (Word w)))) (run : (Execution registers w))
    (he : (execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap) input ch=some run) (ha : ((fun (run : (Execution registers w)) => accepted registers extraAccesses w haltExpr acceptExpr run.1)) run=true) :
    ∃! b : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f))→Bool, (graphCheck (q:=3) c ((Fintype.equivFin (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f)))))) ((fun a : CallId net f × Port g => portVar net a.1 a.2)) ((fun _ : CallId net f => @actualTag g))) (Sum.elim (pinVal input) b) ∧ (traceChoices registers extraAccesses w program advice inputWords inputAddress cap) (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl))=ch := by
  obtain ⟨t,ht,htuniq⟩ := rawBitsChoice_unique registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap input ch run he ha
  obtain ⟨s,hs,hsuniq⟩ := graphOK_existsUnique hf net (recordKey hm hg hB)
    (paddedRecords hm (flatAccess registers extraAccesses w program advice inputWords inputAddress cap (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) t)))
  have hg' := (TaggedMemory.finalGuard_rawMemory registers extraAccesses w program advice inputWords inputAddress initOrder cap hm hg hB hf net hcnet input (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) t) ht.1.1.1 ht.1.1.2.1 s hs).mpr ht.1.2
  refine ⟨Sum.elim t s,⟨?_,ht.2⟩,?_⟩
  · exact (graph_fixed registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c hcheck input _).mpr ⟨ht.1.1,hs,hg'⟩
  · rintro b ⟨hb,hch⟩
    obtain ⟨hl,hbs,hbg⟩ := (graph_fixed registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c hcheck input b).mp hb
    have hm' := (TaggedMemory.finalGuard_rawMemory registers extraAccesses w program advice inputWords inputAddress initOrder cap hm hg hB hf net hcnet input (((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (b ∘ Sum.inl)) hl.1 hl.2.1 (b ∘ Sum.inr) hbs).mp hbg
    have hbt : b ∘ Sum.inl = t := htuniq _ ⟨⟨hl,hm'⟩,hch⟩
    have hbs' : b ∘ Sum.inr = s := hsuniq _ (hbt ▸ hbs)
    funext i
    cases i with
    | inl i => exact congrFun hbt i
    | inr i => exact congrFun hbs' i

/-- Native physical endpoint obtained using the literal pin/trace packing and
    actual sign/run semantics. The only remaining hypotheses are the circuit
    verification interface proved by the concrete A supplier. -/
def physical_endpoint
    (hvalid : c.valid)
    (hcheck : PrimaryEquivalent registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB net c)
    (hsign : PrimarySign registers extraAccesses w resetExpr program advice inputWords inputAddress resetSource cap net c)
    := physical_from_primary c hvalid ((Fintype.equivFin (((Fin (inputWords*w))⊕((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)⊕(SortVar net f)))))) (Equiv.refl (Fin (inputWords*w))) ((fun a : CallId net f × Port g => portVar net a.1 a.2)) ((fun _ : CallId net f => @actualTag g)) pinVal ((TaggedFinal.tracePack : ((TaggedChrono.TraceBit registers extraAccesses w program advice inputWords inputAddress cap)→Bool)→(Trace registers extraAccesses w program advice inputWords inputAddress cap))) (traceChoices registers extraAccesses w program advice inputWords inputAddress cap) (execute registers extraAccesses w processor haltExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap) ((fun (run : (Execution registers w)) => accepted registers extraAccesses w haltExpr acceptExpr run.1)) (represents registers extraAccesses w program advice inputWords inputAddress initOrder cap) (fun run=>run.1.2)
    (primary_sound registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB hf net hcnet c hcheck hsign)
    (primary_complete registers extraAccesses w processor haltExpr acceptExpr resetExpr program advice inputWords inputAddress resetSource initOrder cap hm hg hB hf net hcnet c hcheck)

end
end TaggedPrimarySound


namespace TaggedNumeric
open TaggedSort LongSort
noncomputable section

def KB (wc slots : Nat) := 128*(fieldCount wc slots+1)*(slots+1)*(2*(6*(1+(6+slots))^32)+1)
def KA (wc slots : Nat) := 6+3*wc+slots
def KR (wc regs slots : Nat) := 4+wc+2*(regs+1)*wc+slots*KA wc slots
def KW (wc slots : Nat) := (wc+slots+5)*(wc+2)
def KG (wc slots K : Nat) := 2*K*KW wc slots + 3*KB wc slots + slots*(8*wc+8)
def Ktotal (wc regs slots K : Nat) :=
  5*(5*KG wc slots K+2*3+8+KB wc slots+KB wc slots+wc+KA wc slots+KR wc regs slots+KB wc slots)

theorem h_even_bounds (A m : Nat) (hm : 2*(A+10)+4 ≤ m) :
    let h : Nat := 2^m
    let g := h-(A+10)*m
    h ≤ 2*g ∧ g ≤ h ∧ 4 ≤ g ∧ 2^g=(2^h/h^A)/h^10 := by
  dsimp
  have ht := TaggedFinal.threshold A m hm
  dsimp at ht
  have he : 2^m=2*2^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
    ring
  refine ⟨?_,Nat.sub_le _ _,ht.2.1,ht.2.2⟩
  have hhalf : 2^m/2=2^(m-1) := by rw [he]; omega
  rw [hhalf] at ht
  omega

theorem correct_network (wc slots g h L X w : Nat)
    (hg : 4 ≤ g) (hh : h ≤ 2*g) (hgH : g ≤ h) (hL : L ≤ (2^h)^3)
    (hX : X ≤ slots*L) (hw : w ≤ wc*h) :
    ∃ (padding : Nat) (hm : X+padding=2^(longExp g X))
      (net : Network (2^g) (X+padding)),
      net.Correct.{0} ∧ bitBudget net (fieldCount wc slots) ≤ KB wc slots*(L+2^g)*h ∧
      (2+3*w+(1+Nat.clog 2 X))+longExp g X+1 ≤ fieldCount wc slots*g := by
  have hpad := (longExp_bounds g h L X slots hg hh hL hX).2.2.1
  let padding := 2^(longExp g X)-X
  have hm : X+padding=2^(longExp g X) := by dsimp [padding]; omega
  obtain ⟨net,hc,hb⟩ := budget_linear wc slots g h L X hg hh hgH hL hX
  let net' := castNetwork hm.symm net
  refine ⟨padding,hm,net',castNetwork_correct hm.symm net hc,?_,fieldCount_suffices wc slots g h L X w hg hh hL hX hw⟩
  have he : bitBudget net' (fieldCount wc slots)=bitBudget net (fieldCount wc slots) := by
    unfold bitBudget
    simp only [net',castNetwork_rounds,castNetwork_calls,castNetwork_volume,hm]
  rw [he]
  exact hb

theorem wide_bound (wc slots m w tw : Nat) (hm : 1 ≤ m)
    (hw : w ≤ wc*2^m) (ht : tw ≤ (4+slots)*2^m) :
    TaggedChronCircuit.wideBudget w tw ≤ KW wc slots*2^m*m := by
  have hh : 0 < 2^m := by positivity
  have hc : wc+1 ≤ 2^wc := Nat.lt_pow_self (by decide : 1 < 2)
  have hw1 : w+1 ≤ 2^(wc+m) := by
    rw [pow_add]
    calc
      _ ≤ (wc+1)*2^m := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hw1
  have h1 : w+tw+1 ≤ (wc+slots+5)*2^m := by nlinarith
  have h2 : Nat.clog 2 (w+1)+1 ≤ (wc+2)*m := by nlinarith
  unfold TaggedChronCircuit.wideBudget KW
  calc
    _ ≤ ((wc+slots+5)*2^m)*((wc+2)*m) := Nat.mul_le_mul h1 h2
    _ = _ := by ring

theorem sort_card_bounds {g M f : Nat} (net : Network (2^g) M) (hg : 0 < g) :
    Fintype.card (CallId net f) ≤ bitBudget net f ∧
      3*Fintype.card (CallId net f)*2^g*g ≤ bitBudget net f ∧
      Fintype.card (SortVar net f) ≤ bitBudget net f := by
  rw [callId_card,sortVar_card]
  have hn : 0 < 2^g := by positivity
  unfold bitBudget
  let N := 2^g
  let c := totalCalls net
  let r := rounds net
  let v := volume net
  change f*c ≤ 64*(f+1)*g*(N*c+M*(r+1)+v) ∧ 3*(f*c)*N*g ≤ _ ∧ (r+1)*M*f*g+c*N*g ≤ _
  have hN : 1 ≤ N := hn
  have h0 : f*c ≤ f*c*N*g := by
    calc
      _ ≤ f*c*N := by simpa using Nat.mul_le_mul_left (f*c) hN
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (f*c*N) hg
  have h1 : 3*(f*c)*N*g ≤ 64*(f+1)*g*(N*c+M*(r+1)+v) := by
    nlinarith [Nat.zero_le (f*g*N*c),Nat.zero_le (g*N*c),Nat.zero_le (f*g*M*(r+1)),Nat.zero_le (g*M*(r+1)),Nat.zero_le (f*g*v),Nat.zero_le (g*v)]
  have h0' : f*c ≤ 3*(f*c)*N*g := by
    calc
      _ ≤ f*c*N*g := h0
      _ = (f*c*N*g) := rfl
      _ ≤ 3*(f*c)*N*g := by nlinarith
  refine ⟨h0'.trans h1,h1,?_⟩
  change (r+1)*M*f*g+c*N*g ≤ 64*(f+1)*g*(N*c+M*(r+1)+v)
  nlinarith [Nat.zero_le (f*g*N*c),Nat.zero_le (g*N*c),Nat.zero_le (f*g*M*(r+1)),Nat.zero_le (g*M*(r+1)),Nat.zero_le (f*g*v),Nat.zero_le (g*v)]
end
end TaggedNumeric
namespace TaggedNumeric
open TaggedSort LongSort
noncomputable section
theorem endpoint_budget (wc regs slots K m L loaded I cap iw w g padding gates : Nat)
    (hm : 1 ≤ m) (hg : 4 ≤ g) (hh : g ≤ 2^m) (hs : 0 < slots)
    (hL : L ≤ (2^(2^m))^3) (hl : loaded+cap ≤ L) (hI : I ≤ loaded) (hi : iw ≤ L)
    (hw : w ≤ wc*2^m)
    (net : Network (2^g) (I+cap*slots+padding))
    (hb : bitBudget net (fieldCount wc slots) ≤ KB wc slots*(L+2^g)*2^m)
    (hgate : gates ≤ 2*K*(loaded+cap+1)*TaggedChronCircuit.wideBudget w (1+Nat.clog 2 (I+cap*slots))+
      3*bitBudget net (fieldCount wc slots)+(I+cap*slots)*(8*w+8)) :
    let tw := 1+Nat.clog 2 (I+cap*slots)
    let aw := 2+3*w+tw
    let rw := 4+w+2*((regs+1)*w)+slots*aw
    5*(5*gates+2*3+8+Fintype.card (CallId net (fieldCount wc slots))+
      3*Fintype.card (CallId net (fieldCount wc slots))*2^g*g+iw*w+
      (I*aw+cap*rw)+Fintype.card (SortVar net (fieldCount wc slots))) ≤ Ktotal wc regs slots K*((L+2^g)*2^m*m) := by
  dsimp
  let H := (L+2^g)*2^m*m
  let X := I+cap*slots
  let tw := 1+Nat.clog 2 X
  let f := fieldCount wc slots
  have hH : 1 ≤ H := by
    have hm0 : 0 < m := by omega
    have hpos : 0 < H := by dsimp [H]; positivity
    omega
  have hpow : 0 < 2^g := by positivity
  have hhpos : 0 < 2^m := by positivity
  have hscale : L*2^m ≤ H := by
    dsimp [H]
    calc
      _ ≤ (L+2^g)*2^m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by simpa using Nat.mul_le_mul_left ((L+2^g)*2^m) hm
  have hscale' : (L+2^g)*2^m ≤ H := by
    dsimp [H]
    simpa using Nat.mul_le_mul_left ((L+2^g)*2^m) hm
  have hX : X ≤ slots*L := by
    dsimp [X]
    calc
      _ ≤ slots*(I+cap) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hwidth := TaggedTensor.widths (2^m) L slots I cap w wc regs iw hhpos hs hL (by omega) hw hi
  dsimp at hwidth
  have hwide := wide_bound wc slots m w tw hm hw hwidth.1
  have hchron : 2*K*(loaded+cap+1)*TaggedChronCircuit.wideBudget w tw ≤ 2*K*KW wc slots*H := by
    have hlen : loaded+cap+1 ≤ L+2^g := by omega
    calc
      _ ≤ 2*K*(L+2^g)*(KW wc slots*2^m*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlen) hwide
      _ = _ := by dsimp [H]; ring
  have hb' : bitBudget net f ≤ KB wc slots*H := by
    apply hb.trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hscale'
  have hmem : X*(8*w+8) ≤ slots*(8*wc+8)*H := by
    have hw' : 8*w+8 ≤ (8*wc+8)*2^m := by nlinarith
    calc
      _ ≤ (slots*L)*((8*wc+8)*2^m) := Nat.mul_le_mul hX hw'
      _ = slots*(8*wc+8)*(L*2^m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hscale
  have h3 := Nat.mul_le_mul_left 3 hb'
  have hgates : gates ≤ KG wc slots K*H := by
    have ht := hgate.trans (Nat.add_le_add (Nat.add_le_add hchron h3) hmem)
    exact ht.trans (by unfold KG; ring_nf; omega)
  have hc := sort_card_bounds (f:=f) net (by omega)
  have htrace : I*(2+3*w+(1+Nat.clog 2 X))+cap*(4+w+2*((regs+1)*w)+slots*(2+3*w+(1+Nat.clog 2 X))) ≤ (KA wc slots+KR wc regs slots)*H :=
    hwidth.2.2.2.2.trans (Nat.mul_le_mul_left _ hscale)
  have hp : iw*w ≤ wc*H := hwidth.2.2.2.1.trans (Nat.mul_le_mul_left _ hscale)
  have Hq : 3 ≤ 3*H := by simpa using Nat.mul_le_mul_left 3 hH
  have Hfinal := TaggedSingle.aggregate_budget hH hgates Hq (hc.1.trans hb') (hc.2.1.trans hb') hp htrace (hc.2.2.trans hb')
  change _ ≤ Ktotal wc regs slots K*H
  exact Hfinal.trans (le_of_eq (by unfold Ktotal; ring))
end
end TaggedNumeric
namespace TaggedNumeric
open TaggedChrono
theorem init_le (w : Nat) (program advice : List (Option (Word w)×Word w))
    (iw : Nat) (addr : Fin iw→Option (Word w)) :
    initCount w program advice iw addr ≤ loadedLength w program advice iw := by
  unfold initCount writes fixedWrites inputWrites loadedLength
  simpa only [List.length_ofFn] using TaggedFinal.initCount_le program (List.ofFn (fun i : Fin iw=>i)) advice
    (fun p : Option (Word w) × Word w=>p.1.map (fun a=>(a,(Sum.inl p.2 : Word w ⊕ Fin iw))))
    (fun i=>(addr i).map (fun a=>(a,Sum.inr i))) (fun p=>p.1.map (fun a=>(a,Sum.inl p.2)))

theorem trace_card (regs a w : Nat) (program advice : List (Option (Word w)×Word w))
    (iw : Nat) (addr : Fin iw→Option (Word w)) (cap : Nat) :
    Fintype.card (TaggedSingle.BitsTrace regs a w program advice iw addr cap) =
    initCount w program advice iw addr*accessWidth a w program advice iw addr cap+
      cap*rowWidth regs a w program advice iw addr cap := by
  simp [TaggedSingle.BitsTrace,TaggedFinal.TraceBit]

end TaggedNumeric

namespace TaggedLiteral
open TaggedFinal TaggedTensor TaggedSingle TaggedDAG SignedTraceCircuit
open scoped BigOperators
noncomputable section
variable {inputWords w initCount cap accessWidth rowWidth n n₀ g₀ : Nat}
abbrev TB := TaggedFinal.TraceBit initCount cap accessWidth rowWidth
abbrev TR := (Fin initCount → BitVec accessWidth) × (Fin cap → BitVec rowWidth)
abbrev IN := Fin inputWords → BitVec w
variable {S Call Ex : Type} [Fintype S] [Fintype Call]
variable (c : Circuit n 4) (hc : c.valid)
variable (e : (Fin (inputWords*w)⊕(TB (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth)⊕S)) ≃ Fin n)
variable (sortPort : Call × TaggedFinal.B (n0:=n₀) (g0:=g₀) → S)
def pinVal (input : IN (inputWords:=inputWords) (w:=w)) (i : Fin (inputWords*w)) : Bool :=
  (((List.ofFn input).flatMap SignedTraceCircuit.bits)[i.val]?).getD false
abbrev tagOK (a : TaggedFinal.B (n0:=n₀) (g0:=g₀)→Bool) : Prop :=
  TaggedSort.Tag (fun j=>TaggedChrono.pack (fun k=>a (0,j,k))) (fun j=>TaggedChrono.pack (fun k=>a (1,j,k))) (fun j=>TaggedChrono.pack (fun k=>a (2,j,k)))
variable (traceChoices : TR (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth)→List (Option (BitVec w)))
variable (execute : IN (inputWords:=inputWords) (w:=w) → List (Option (BitVec w))→Option Ex)
variable (accepted : Ex→Bool) (represents : IN (inputWords:=inputWords) (w:=w)→TR (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth)→Ex→Prop) (signFn : Ex→Bool)
theorem fixedGraph (hc : c.valid) (bound : Nat)
    (hb : 5*(5*c.gates.length+2*3+8+Fintype.card Call+3*Fintype.card Call*n₀*g₀+inputWords*w+Fintype.card (TB (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth))+Fintype.card S)≤bound)
    (sound : ∀ input b, graphCheck c e sortPort (fun _ => tagOK) (Sum.elim (pinVal input) b) →
      ∃ run, execute input (traceChoices (tracePack (b ∘ Sum.inl)))=some run ∧ accepted run=true ∧
        represents input (tracePack (b ∘ Sum.inl)) run ∧ c.run (primary e (Sum.elim (pinVal input) b)) TaggedSingle.sign=signFn run)
    (complete : ∀ input ch run, execute input ch=some run → accepted run=true →
      ∃! b, graphCheck c e sortPort (fun _=>tagOK) (Sum.elim (pinVal input) b) ∧ traceChoices (tracePack (b ∘ Sum.inl))=ch) :
    let Word := BitVec w
    let TraceBit := TB (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth)
    let Trace := TR (initCount:=initCount) (cap:=cap) (accessWidth:=accessWidth) (rowWidth:=rowWidth)
    let Input := IN (inputWords:=inputWords) (w:=w)
    let Execution := Ex
    let pack {n : Nat} (bit : Fin n→Bool) := TaggedChrono.pack bit
    let bits {n : Nat} (x : BitVec n) := SignedTraceCircuit.bits x
    let pinCount := inputWords * w
    let TagPort := _root_.Fin 3 × _root_.Fin n₀ × _root_.Fin g₀
    ∃ (internalCount tableCount callCount : _root_.Nat)
      (arity : _root_.Fin tableCount → _root_.Fin 4)
      (table : (j : _root_.Fin tableCount) →
        (_root_.Fin (arity j).val → _root_.Bool) → _root_.Int)
      (tableIndex : (j : _root_.Fin tableCount) →
        _root_.Fin (arity j).val → _root_.Fin (pinCount + internalCount))
      (tagIndex : _root_.Fin callCount → TagPort → _root_.Fin (pinCount + internalCount))
      (traceIndex : TraceBit ↪ _root_.Fin internalCount),
        let tensorPorts :=
          _root_.List.flatMap (fun j => _root_.List.ofFn (tableIndex j)) (_root_.List.ofFn (fun j => j))
        let tagPorts :=
          _root_.List.flatMap (fun c =>
            _root_.List.flatMap (fun side : _root_.Fin 3 =>
              _root_.List.flatMap (fun j : _root_.Fin n₀ =>
                _root_.List.ofFn (fun k => tagIndex c (side, j, k)))
                (_root_.List.ofFn (fun j => j)))
              (_root_.List.ofFn (fun side => side)))
            (_root_.List.ofFn (fun c => c))
        let ports := tensorPorts ++ tagPorts
        (∀ j args, table j args = 0 ∨ table j args = 1 ∨ table j args = -1) ∧
        (∀ i : _root_.Fin (pinCount + internalCount),
            _root_.List.count i ports = if i.val < pinCount then 1 else 2) ∧
        tableCount + callCount + tensorPorts.length + 3 * callCount * n₀ * g₀ + pinCount ≤
          bound ∧
        ∀ input : Input,
          let pinValues := _root_.List.flatMap bits (_root_.List.ofFn input)
          let Assignment := _root_.Fin internalCount → _root_.Bool
          let wire (s : Assignment) : _root_.Fin (pinCount + internalCount) → _root_.Bool :=
            _root_.Fin.addCases
              (fun i : _root_.Fin pinCount =>
                _root_.Option.getD (_root_.GetElem?.getElem? pinValues i.val) false) s
          let tagWord (s : Assignment) (c : _root_.Fin callCount)
              (side : _root_.Fin 3) (j : _root_.Fin n₀) : _root_.BitVec g₀ :=
            pack (fun k => wire s (tagIndex c (side, j, k)))
          let localWeight (s : Assignment) (j : _root_.Fin tableCount) :=
            table j (fun k => wire s (tableIndex j k))
          let verifies (s : Assignment) : Prop :=
            (∀ j, localWeight s j ≠ 0) ∧
            ∀ c : _root_.Fin callCount, ∃ π : _root_.Equiv.Perm (_root_.Fin n₀),
              ∀ j : _root_.Fin n₀,
                _root_.BitVec.toNat (tagWord s c 2 j) = (π j).val ∧
                tagWord s c 1 j = tagWord s c 0 (π j)
          let trace (s : Assignment) : Trace :=
            (fun i => pack (fun k => s (traceIndex (_root_.Sum.inl (i, k)))),
             fun i => pack (fun k => s (traceIndex (_root_.Sum.inr (i, k)))))
          let weight (s : Assignment) : _root_.Int :=
            @_root_.ite _root_.Int (verifies s) (_root_.Classical.propDecidable (verifies s))
              (_root_.Finset.prod (_root_.Finset.univ : _root_.Finset (_root_.Fin tableCount))
                (localWeight s)) 0
          (∀ s : Assignment, verifies s →
            ∃ run : Execution,
              execute input (traceChoices (trace s)) = _root_.Option.some run ∧
              accepted run = true ∧ represents input (trace s) run ∧
              weight s = (if signFn run then -1 else 1)) ∧
          ∀ (choices : _root_.List (_root_.Option Word)) (run : Execution),
            execute input choices = _root_.Option.some run →
            accepted run = true →
            _root_.ExistsUnique (fun s : Assignment =>
              verifies s ∧ traceChoices (trace s) = choices)
 := by
  dsimp only
  let ar := arity (q:=3) c
  let v := varGraph c hc e sortPort
  let ep : Fin (inputWords*w) ≃ Fin (inputWords*w) := Equiv.refl _
  let orig := graphTable c
  refine ⟨count ar v, tables ar v, Fintype.card Call, finArity ar v, finTable ar v orig,
    index ar v ep, tag ar v ep, traceIndex (fanCount v) (traceFree c), ?_, ?_, ?_, ?_⟩
  · exact finTable_values ar v orig (TaggedDAG.table_values c (TaggedSingle.want (q:=3)))
  · exact port_occurrence ar v ep
  · exact (graph_budget c hc e ep sortPort).trans hb
  · exact physical_from_primary c hc e ep sortPort (fun _=>tagOK) pinVal tracePack traceChoices execute accepted represents signFn sound complete
end
end TaggedLiteral

namespace TaggedLiteralModel
noncomputable section
variable (registers extraAccesses w : Nat)
abbrev slots := extraAccesses + 1

abbrev Register := _root_.Fin (registers + 1)

abbrev inputCount := registers + 4 + (slots extraAccesses)

abbrev ExprLabel := _root_.Sum (_root_.Fin (inputCount registers extraAccesses)) (_root_.Fin 18)

abbrev ExprArity (label : (ExprLabel registers extraAccesses)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    ExprArity) label

abbrev Expr := _root_.WType (ExprArity registers extraAccesses)

abbrev Update := ((Register registers) → (Expr registers extraAccesses)) × (Expr registers extraAccesses)

abbrev StepLabel := _root_.Sum (Update registers extraAccesses) (_root_.Sum (Expr registers extraAccesses) (_root_.Sum (Expr registers extraAccesses) (_root_.Option ((Expr registers extraAccesses) × (Expr registers extraAccesses)))))

abbrev StepArity (label : (StepLabel registers extraAccesses)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Update := (Register → Expr) × Expr
    let StepLabel := _root_.Sum Update (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
    let StepArity (label : StepLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
      | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
    StepArity) label

variable (processor : WType (StepArity registers extraAccesses))
variable (haltExpr acceptExpr : Expr registers extraAccesses)
variable (resetExpr : Register registers → Expr registers extraAccesses)
abbrev Word := _root_.BitVec w

abbrev stateWidth := (registers + 1) * w

abbrev State := _root_.BitVec (stateWidth registers w)

abbrev Configuration := (State registers w) × _root_.Bool

abbrev Event := (Word w) × (Word w) × _root_.Option (Word w)

abbrev registerAt (state : (State registers w)) (r : (Register registers)) : (Word w) :=
  _root_.BitVec.extractLsb' (r.val * w) w state

abbrev registerState (f : (Register registers) → (Word w)) : (State registers w) :=
  _root_.BitVec.ofNat (stateWidth registers w)
    (_root_.List.foldl (fun packed r =>
      packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
      0 (_root_.List.ofFn (fun r : (Register registers) => r)))

abbrev Cell := (Word w) × _root_.Bool

abbrev evaluate (inputs : _root_.List (Cell w)) : (Expr registers extraAccesses) → (Cell w) :=
  (
    let slots := extraAccesses + 1
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Word := _root_.BitVec w
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    evaluate) inputs

abbrev evalAt (entry : (Configuration registers w)) (clock instruction : (Word w))
    (replies : _root_.List (Word w)) : (Expr registers extraAccesses) → (Cell w) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let evalAt (entry : Configuration) (clock instruction : Word)
        (replies : _root_.List Word) : Expr → Cell :=
      let registersAndSign :=
        _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
      let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
        match _root_.GetElem?.getElem? replies i.val with
        | _root_.Option.none => ((0 : Word), false)
        | _root_.Option.some response => (response, true))
      evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
    evalAt) entry clock instruction replies

abbrev halted (config : (Configuration registers w)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let evalAt (entry : Configuration) (clock instruction : Word)
        (replies : _root_.List Word) : Expr → Cell :=
      let registersAndSign :=
        _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
      let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
        match _root_.GetElem?.getElem? replies i.val with
        | _root_.Option.none => ((0 : Word), false)
        | _root_.Option.some response => (response, true))
      evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
    let halted (config : Configuration) := (evalAt config 0 0 [] haltExpr).2
    halted) config

abbrev accepted (config : (Configuration registers w)) : _root_.Bool :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let evalAt (entry : Configuration) (clock instruction : Word)
        (replies : _root_.List Word) : Expr → Cell :=
      let registersAndSign :=
        _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
      let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
        match _root_.GetElem?.getElem? replies i.val with
        | _root_.Option.none => ((0 : Word), false)
        | _root_.Option.some response => (response, true))
      evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
    let halted (config : Configuration) := (evalAt config 0 0 [] haltExpr).2
    let accepted (config : Configuration) : _root_.Bool :=
      halted config && (evalAt config 0 0 [] acceptExpr).2
    accepted) config

abbrev pc (config : (Configuration registers w)) : (Word w) := _root_.BitVec.extractLsb' 0 w config.1

abbrev runInstruction (entry : (Configuration registers w)) (clock : (Word w)) (choice : _root_.Option (Word w))
    (readOld : _root_.List (Event w) → (Word w) → (Word w)) : _root_.Option ((Configuration registers w) × _root_.List (Event w)) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Update := (Register → Expr) × Expr
    let StepLabel := _root_.Sum Update (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
    let StepArity (label : StepLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
      | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
    let processor : _root_.WType StepArity := processor
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let evalAt (entry : Configuration) (clock instruction : Word)
        (replies : _root_.List Word) : Expr → Cell :=
      let registersAndSign :=
        _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
      let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
        match _root_.GetElem?.getElem? replies i.val with
        | _root_.Option.none => ((0 : Word), false)
        | _root_.Option.some response => (response, true))
      evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
    let halted (config : Configuration) := (evalAt config 0 0 [] haltExpr).2
    let pc (config : Configuration) : Word := _root_.BitVec.extractLsb' 0 w config.1
    let runInstruction (entry : Configuration) (clock : Word) (choice : _root_.Option Word)
        (readOld : _root_.List Event → Word → Word) : _root_.Option (Configuration × _root_.List Event) :=
      let instruction := readOld [] (pc entry)
      let Result := _root_.Option (Configuration × _root_.List Event)
      let run := _root_.WType.elim (_root_.List Word → _root_.List Event → _root_.Bool → Result)
        (fun node replies events usedGuess =>
          let readExpr := evalAt entry clock instruction replies
          let access (next : _root_.List Word → _root_.List Event → _root_.Bool → Result)
              (address : Word) (written : _root_.Option Word) : Result :=
            if _root_.List.length events < slots then
              let old := readOld events address
              let response := if _root_.Option.isSome written then (0 : Word) else old
              next (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
            else _root_.Option.none
          match node with
          | ⟨_root_.Sum.inl (nextRegisters, nextSign), _⟩ =>
            if usedGuess = _root_.Option.isSome choice then
              let exit := (registerState (fun r => (readExpr (nextRegisters r)).1), (readExpr nextSign).2)
              _root_.Option.some (exit, events)
            else _root_.Option.none
          | ⟨_root_.Sum.inr (_root_.Sum.inl guard), next⟩ =>
            next (readExpr guard).2 replies events usedGuess
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inl address)), next⟩ =>
            access (next ()) (readExpr address).1 _root_.Option.none
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr (_root_.Option.some (address, word)))), next⟩ =>
            access (next ()) (readExpr address).1 (_root_.Option.some (readExpr word).1)
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr _root_.Option.none)), next⟩ =>
            match usedGuess, choice with
            | false, _root_.Option.some word => next () (replies ++ [word]) events true
            | _, _ => _root_.Option.none) processor
      if halted entry then _root_.Option.none
      else run [] [(pc entry, instruction, _root_.Option.none)] false
    runInstruction) entry clock choice readOld

abbrev writeEvent (memory : (Word w) → (Word w)) (event : (Event w)) (address : (Word w)) : (Word w) :=
  if address = event.1 then _root_.Option.getD event.2.2 (memory address)
  else memory address

abbrev Step := (Configuration registers w) × _root_.Option (Word w) × (Configuration registers w) × _root_.List (Event w)

abbrev Execution := (Configuration registers w) × ((Word w) → (Word w)) × _root_.List (Step registers w)

abbrev bits {n : _root_.Nat} (x : _root_.BitVec n) :=
  _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)

abbrev pack {n : _root_.Nat} (bit : _root_.Fin n → _root_.Bool) : _root_.BitVec n :=
  _root_.BitVec.ofNat n
    (_root_.List.foldl (fun x i => x + (if bit i then 2 ^ i.val else 0)) 0
      (_root_.List.ofFn (fun i : _root_.Fin n => i)))

variable (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (resetSource : Register registers → Option (Fin 3 × Nat))
abbrev MemoryWrite := (Word w) × _root_.Sum (Word w) (_root_.Fin inputWords)

abbrev fixedWrites (image : _root_.List (_root_.Option (Word w) × (Word w))) :
    _root_.List (MemoryWrite w inputWords) :=
  _root_.List.filterMap (fun (address, word) =>
    address.map (fun a => (a, _root_.Sum.inl word))) image

abbrev inputWrites : _root_.List (MemoryWrite w inputWords) :=
  _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
    (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))

abbrev writes := (fixedWrites w inputWords) program ++ (inputWrites w inputWords inputAddress) ++ (fixedWrites w inputWords) advice

abbrev initCount := (writes w program advice inputWords inputAddress).length

abbrev loadedLength := program.length + inputWords + advice.length

variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)
abbrev timeWidth := 1 + _root_.Nat.clog 2 ((initCount w program advice inputWords inputAddress) + cap * (slots extraAccesses))

abbrev accessWidth := 2 + 3 * w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev rowWidth := 4 + w + 2 * (stateWidth registers w) + (slots extraAccesses) * (accessWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev Access := _root_.BitVec (accessWidth extraAccesses w program advice inputWords inputAddress cap)

abbrev Row := _root_.BitVec (rowWidth registers extraAccesses w program advice inputWords inputAddress cap)

abbrev Trace := (_root_.Fin (initCount w program advice inputWords inputAddress) → (Access extraAccesses w program advice inputWords inputAddress cap)) × (_root_.Fin cap → (Row registers extraAccesses w program advice inputWords inputAddress cap))

abbrev TraceBit := _root_.Sum (_root_.Fin (initCount w program advice inputWords inputAddress) × _root_.Fin (accessWidth extraAccesses w program advice inputWords inputAddress cap))
  (_root_.Fin cap × _root_.Fin (rowWidth registers extraAccesses w program advice inputWords inputAddress cap))

abbrev Input := _root_.Fin inputWords → (Word w)

abbrev sourceWord (input : (Input w inputWords)) (bank : _root_.Fin 3)
    (index : _root_.Nat) : _root_.Option (Word w) :=
  match bank.val with
  | 0 => (_root_.GetElem?.getElem? program index).map _root_.Prod.snd
  | 1 => (_root_.GetElem?.getElem? (_root_.List.ofFn input) index)
  | _ => (_root_.GetElem?.getElem? advice index).map _root_.Prod.snd

abbrev initialState (input : (Input w inputWords)) : (State registers w) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let Input := _root_.Fin inputWords → Word
    let sourceWord (input : Input) (bank : _root_.Fin 3)
        (index : _root_.Nat) : _root_.Option Word :=
      match bank.val with
      | 0 => (_root_.GetElem?.getElem? program index).map _root_.Prod.snd
      | 1 => (_root_.GetElem?.getElem? (_root_.List.ofFn input) index)
      | _ => (_root_.GetElem?.getElem? advice index).map _root_.Prod.snd
    let initialState (input : Input) : State :=
      registerState (fun r =>
        let supplied := (resetSource r).bind (fun (bank, index) => sourceWord input bank index)
        supplied.getD (evaluate [] (resetExpr r)).1)
    initialState) input

abbrev initWrites (input : (Input w inputWords)) : _root_.List ((Word w) × (Word w)) :=
  _root_.List.ofFn (fun i : _root_.Fin (initCount w program advice inputWords inputAddress) =>
    let (address, source) := (writes w program advice inputWords inputAddress).get (initOrder i)
    (address, _root_.Sum.elim (fun word => word) input source))

abbrev initialMemoryAndEvents (input : (Input w inputWords)) : ((Word w) → (Word w)) × _root_.List (Event w) :=
  (
    let Word := _root_.BitVec w
    let Event := Word × Word × _root_.Option Word
    let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
      if address = event.1 then _root_.Option.getD event.2.2 (memory address)
      else memory address
    let MemoryWrite := Word × _root_.Sum Word (_root_.Fin inputWords)
    let fixedWrites (image : _root_.List (_root_.Option Word × Word)) :
        _root_.List MemoryWrite :=
      _root_.List.filterMap (fun (address, word) =>
        address.map (fun a => (a, _root_.Sum.inl word))) image
    let inputWrites : _root_.List MemoryWrite :=
      _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
        (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))
    let writes := fixedWrites program ++ inputWrites ++ fixedWrites advice
    let initCount := writes.length
    let Input := _root_.Fin inputWords → Word
    let initWrites (input : Input) : _root_.List (Word × Word) :=
      _root_.List.ofFn (fun i : _root_.Fin initCount =>
        let (address, source) := writes.get (initOrder i)
        (address, _root_.Sum.elim (fun word => word) input source))
    let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
      _root_.List.foldl (fun (memory, events) (address, word) =>
        let event : Event := (address, memory address, _root_.Option.some word)
        (writeEvent memory event, events ++ [event]))
        ((fun _ => 0), []) (initWrites input)
    initialMemoryAndEvents) input

abbrev execute (input : (Input w inputWords))
    (choices : _root_.List (_root_.Option (Word w))) : _root_.Option (Execution registers w) :=
  (
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Update := (Register → Expr) × Expr
    let StepLabel := _root_.Sum Update (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
    let StepArity (label : StepLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
      | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
    let processor : _root_.WType StepArity := processor
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
      _root_.WType.elim Cell (fun node =>
        match node with
        | ⟨_root_.Sum.inl index, _⟩ =>
          _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
        | ⟨_root_.Sum.inr opcode, args⟩ =>
          let a := args 0
          let b := args 1
          let c := args 2
          match opcode.val with
          | 0 => (0, false)
          | 1 => (_root_.BitVec.not a.1, !a.2)
          | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
          | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
          | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
          | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
          | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
          | 8 => (a.1 + b.1, false)
          | 9 => (a.1 - b.1, false)
          | 10 => (0, a.1 == b.1)
          | 11 => (0, _root_.BitVec.ult a.1 b.1)
          | 12 => (0, _root_.BitVec.slt a.1 b.1)
          | 13 => if a.2 then b else c
          | 14 => (if a.2 then 1 else 0, a.2)
          | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
          | 16 => (a.1, a.2 == b.2)
          | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
    let evalAt (entry : Configuration) (clock instruction : Word)
        (replies : _root_.List Word) : Expr → Cell :=
      let registersAndSign :=
        _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
      let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
        match _root_.GetElem?.getElem? replies i.val with
        | _root_.Option.none => ((0 : Word), false)
        | _root_.Option.some response => (response, true))
      evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
    let halted (config : Configuration) := (evalAt config 0 0 [] haltExpr).2
    let pc (config : Configuration) : Word := _root_.BitVec.extractLsb' 0 w config.1
    let runInstruction (entry : Configuration) (clock : Word) (choice : _root_.Option Word)
        (readOld : _root_.List Event → Word → Word) : _root_.Option (Configuration × _root_.List Event) :=
      let instruction := readOld [] (pc entry)
      let Result := _root_.Option (Configuration × _root_.List Event)
      let run := _root_.WType.elim (_root_.List Word → _root_.List Event → _root_.Bool → Result)
        (fun node replies events usedGuess =>
          let readExpr := evalAt entry clock instruction replies
          let access (next : _root_.List Word → _root_.List Event → _root_.Bool → Result)
              (address : Word) (written : _root_.Option Word) : Result :=
            if _root_.List.length events < slots then
              let old := readOld events address
              let response := if _root_.Option.isSome written then (0 : Word) else old
              next (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
            else _root_.Option.none
          match node with
          | ⟨_root_.Sum.inl (nextRegisters, nextSign), _⟩ =>
            if usedGuess = _root_.Option.isSome choice then
              let exit := (registerState (fun r => (readExpr (nextRegisters r)).1), (readExpr nextSign).2)
              _root_.Option.some (exit, events)
            else _root_.Option.none
          | ⟨_root_.Sum.inr (_root_.Sum.inl guard), next⟩ =>
            next (readExpr guard).2 replies events usedGuess
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inl address)), next⟩ =>
            access (next ()) (readExpr address).1 _root_.Option.none
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr (_root_.Option.some (address, word)))), next⟩ =>
            access (next ()) (readExpr address).1 (_root_.Option.some (readExpr word).1)
          | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr _root_.Option.none)), next⟩ =>
            match usedGuess, choice with
            | false, _root_.Option.some word => next () (replies ++ [word]) events true
            | _, _ => _root_.Option.none) processor
      if halted entry then _root_.Option.none
      else run [] [(pc entry, instruction, _root_.Option.none)] false
    let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
      if address = event.1 then _root_.Option.getD event.2.2 (memory address)
      else memory address
    let Step := Configuration × _root_.Option Word × Configuration × _root_.List Event
    let Execution := Configuration × (Word → Word) × _root_.List Step
    let MemoryWrite := Word × _root_.Sum Word (_root_.Fin inputWords)
    let fixedWrites (image : _root_.List (_root_.Option Word × Word)) :
        _root_.List MemoryWrite :=
      _root_.List.filterMap (fun (address, word) =>
        address.map (fun a => (a, _root_.Sum.inl word))) image
    let inputWrites : _root_.List MemoryWrite :=
      _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
        (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))
    let writes := fixedWrites program ++ inputWrites ++ fixedWrites advice
    let initCount := writes.length
    let Input := _root_.Fin inputWords → Word
    let sourceWord (input : Input) (bank : _root_.Fin 3)
        (index : _root_.Nat) : _root_.Option Word :=
      match bank.val with
      | 0 => (_root_.GetElem?.getElem? program index).map _root_.Prod.snd
      | 1 => (_root_.GetElem?.getElem? (_root_.List.ofFn input) index)
      | _ => (_root_.GetElem?.getElem? advice index).map _root_.Prod.snd
    let initialState (input : Input) : State :=
      registerState (fun r =>
        let supplied := (resetSource r).bind (fun (bank, index) => sourceWord input bank index)
        supplied.getD (evaluate [] (resetExpr r)).1)
    let initWrites (input : Input) : _root_.List (Word × Word) :=
      _root_.List.ofFn (fun i : _root_.Fin initCount =>
        let (address, source) := writes.get (initOrder i)
        (address, _root_.Sum.elim (fun word => word) input source))
    let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
      _root_.List.foldl (fun (memory, events) (address, word) =>
        let event : Event := (address, memory address, _root_.Option.some word)
        (writeEvent memory event, events ++ [event]))
        ((fun _ => 0), []) (initWrites input)
    let execute (input : Input)
        (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
      if choices.length ≤ cap then
        _root_.List.foldl (fun result choice =>
          _root_.Option.bind result (fun (entry, memory, steps) =>
            _root_.Option.bind
              (runInstruction entry (_root_.BitVec.ofNat w steps.length) choice
                (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
              (fun (exit, events) =>
                _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                  steps ++ [(entry, choice, exit, events)]))))
          (_root_.Option.some ((initialState input, false), (initialMemoryAndEvents input).1, []))
          choices
      else _root_.Option.none
    execute) input choices

abbrev recordMatches (a : (Access extraAccesses w program advice inputWords inputAddress cap)) (serial : _root_.Nat) (event : (Event w)) : Prop :=
  _root_.BitVec.getLsbD a 0 = true ∧
  _root_.BitVec.getLsbD a 1 = _root_.Option.isSome event.2.2 ∧
  _root_.BitVec.extractLsb' 2 w a = event.1 ∧
  _root_.BitVec.toNat (_root_.BitVec.extractLsb' (2 + w) (timeWidth extraAccesses w program advice inputWords inputAddress cap) a) = serial ∧
  _root_.BitVec.extractLsb' (2 + w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)) w a = event.2.1 ∧
  _root_.BitVec.extractLsb' (2 + 2 * w + (timeWidth extraAccesses w program advice inputWords inputAddress cap)) w a =
    _root_.Option.getD event.2.2 event.2.1

abbrev represents (input : (Input w inputWords)) (t : (Trace registers extraAccesses w program advice inputWords inputAddress cap)) (run : (Execution registers w)) : Prop :=
  (
    let slots := extraAccesses + 1
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let Event := Word × Word × _root_.Option Word
    let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
      if address = event.1 then _root_.Option.getD event.2.2 (memory address)
      else memory address
    let Step := Configuration × _root_.Option Word × Configuration × _root_.List Event
    let Execution := Configuration × (Word → Word) × _root_.List Step
    let MemoryWrite := Word × _root_.Sum Word (_root_.Fin inputWords)
    let fixedWrites (image : _root_.List (_root_.Option Word × Word)) :
        _root_.List MemoryWrite :=
      _root_.List.filterMap (fun (address, word) =>
        address.map (fun a => (a, _root_.Sum.inl word))) image
    let inputWrites : _root_.List MemoryWrite :=
      _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
        (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))
    let writes := fixedWrites program ++ inputWrites ++ fixedWrites advice
    let initCount := writes.length
    let timeWidth := 1 + _root_.Nat.clog 2 (initCount + cap * slots)
    let accessWidth := 2 + 3 * w + timeWidth
    let rowWidth := 4 + w + 2 * stateWidth + slots * accessWidth
    let Access := _root_.BitVec accessWidth
    let Row := _root_.BitVec rowWidth
    let Trace := (_root_.Fin initCount → Access) × (_root_.Fin cap → Row)
    let Input := _root_.Fin inputWords → Word
    let initWrites (input : Input) : _root_.List (Word × Word) :=
      _root_.List.ofFn (fun i : _root_.Fin initCount =>
        let (address, source) := writes.get (initOrder i)
        (address, _root_.Sum.elim (fun word => word) input source))
    let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
      _root_.List.foldl (fun (memory, events) (address, word) =>
        let event : Event := (address, memory address, _root_.Option.some word)
        (writeEvent memory event, events ++ [event]))
        ((fun _ => 0), []) (initWrites input)
    let recordMatches (a : Access) (serial : _root_.Nat) (event : Event) : Prop :=
      _root_.BitVec.getLsbD a 0 = true ∧
      _root_.BitVec.getLsbD a 1 = _root_.Option.isSome event.2.2 ∧
      _root_.BitVec.extractLsb' 2 w a = event.1 ∧
      _root_.BitVec.toNat (_root_.BitVec.extractLsb' (2 + w) timeWidth a) = serial ∧
      _root_.BitVec.extractLsb' (2 + w + timeWidth) w a = event.2.1 ∧
      _root_.BitVec.extractLsb' (2 + 2 * w + timeWidth) w a =
        _root_.Option.getD event.2.2 event.2.1
    let represents (input : Input) (t : Trace) (run : Execution) : Prop :=
      (∀ i : _root_.Fin initCount,
        match _root_.GetElem?.getElem? (initialMemoryAndEvents input).2 i.val with
        | _root_.Option.none => False
        | _root_.Option.some event => recordMatches (t.1 i) i.val event) ∧
      ∀ i : _root_.Fin cap,
        let r := t.2 i
        match _root_.GetElem?.getElem? run.2.2 i.val with
        | _root_.Option.none => r = 0
        | _root_.Option.some (entry, choice, exit, events) =>
          _root_.BitVec.getLsbD r 0 = true ∧
          _root_.BitVec.getLsbD r 1 = _root_.Option.isSome choice ∧
          _root_.BitVec.extractLsb' 2 w r = _root_.Option.getD choice 0 ∧
          _root_.BitVec.getLsbD r (2 + w) = entry.2 ∧
          _root_.BitVec.getLsbD r (3 + w) = exit.2 ∧
          _root_.BitVec.extractLsb' (4 + w) stateWidth r = entry.1 ∧
          _root_.BitVec.extractLsb' (4 + w + stateWidth) stateWidth r = exit.1 ∧
          ∀ j : _root_.Fin slots,
            let a := _root_.BitVec.extractLsb'
              (4 + w + 2 * stateWidth + j.val * accessWidth) accessWidth r
            match _root_.GetElem?.getElem? events j.val with
            | _root_.Option.none => a = 0
            | _root_.Option.some event =>
              recordMatches a (initCount + i.val * slots + j.val) event
    represents) input t run

abbrev traceChoices (t : (Trace registers extraAccesses w program advice inputWords inputAddress cap)) : _root_.List (_root_.Option (Word w)) :=
  _root_.List.map (fun r : (Row registers extraAccesses w program advice inputWords inputAddress cap) =>
    if _root_.BitVec.getLsbD r 1 then
      _root_.Option.some (_root_.BitVec.extractLsb' 2 w r)
    else _root_.Option.none)
    (_root_.List.filter (fun r : (Row registers extraAccesses w program advice inputWords inputAddress cap) => _root_.BitVec.getLsbD r 0)
      (_root_.List.ofFn t.2))

end
end TaggedLiteralModel
set_option maxHeartbeats 3000000
namespace TaggedBridge
theorem evaluate_eq (r a w : Nat) : TaggedLiteralModel.evaluate r a w = TaggedChrono.evaluate r a w := by
  funext inputs
  unfold TaggedLiteralModel.evaluate TaggedChrono.evaluate
  dsimp only
  congr 1
  funext node
  rcases node with ⟨i|op, args⟩
  · rfl
  · fin_cases op <;> rfl
end TaggedBridge
namespace TaggedBridge
open TaggedChrono
theorem evalAt_eq (r a w : Nat) : TaggedLiteralModel.evalAt r a w = TaggedChrono.evalAt r a w := by
  funext entry clock instruction replies
  change TaggedLiteralModel.evaluate r a w _ = TaggedChrono.evaluate r a w _
  rw [evaluate_eq]
  congr 2
  congr 1
  funext i
  cases replies[i.val]? <;> rfl
theorem halted_eq (r a w : Nat) (e : Expr r a) : TaggedLiteralModel.halted r a w e = TaggedChrono.halted r a w e := by
  funext s
  change (TaggedLiteralModel.evalAt r a w s 0 0 [] e).2 = (TaggedChrono.evalAt r a w s 0 0 [] e).2
  rw [evalAt_eq]
theorem accepted_eq (r a w : Nat) (h e : Expr r a) : TaggedLiteralModel.accepted r a w h e = TaggedChrono.accepted r a w h e := by
  funext s
  change (TaggedLiteralModel.halted r a w h s && (TaggedLiteralModel.evalAt r a w s 0 0 [] e).2) = _
  rw [halted_eq,evalAt_eq]
end TaggedBridge

/- Exact outer composition draft in prior native scratch Proof.txt. All constraints and actual suppliers compile; only semantic congruence of literal model and factored model remains. -/

set_option maxHeartbeats 3000000
namespace TaggedBridge
open TaggedChrono
noncomputable section

theorem sourceWord_eq (w : Nat) (program advice : List (Option (Word w) × Word w)) (iw : Nat) :
    TaggedLiteralModel.sourceWord w program advice iw = sourceWord w program advice iw := by
  funext input bank index
  fin_cases bank <;> rfl

theorem registerState_eq (r w : Nat) :
    TaggedLiteralModel.registerState r w = registerState r w := rfl

theorem fixedWrites_eq (w iw : Nat) : TaggedLiteralModel.fixedWrites w iw = fixedWrites w iw := rfl

theorem inputWrites_eq (w iw : Nat) (addr : Fin iw → Option (Word w)) :
    TaggedLiteralModel.inputWrites w iw addr = inputWrites w iw addr := rfl

theorem initWrites_eq (w : Nat) (program advice : List (Option (Word w) × Word w))
    (iw : Nat) (addr : Fin iw → Option (Word w))
    (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) :
    TaggedLiteralModel.initWrites w program advice iw addr initOrder =
      initWrites w program advice iw addr initOrder := by
  rfl

theorem writeEvent_eq (w : Nat) : TaggedLiteralModel.writeEvent w = writeEvent w := rfl

theorem initialState_eq (r a w : Nat) (resetExpr : Register r → Expr r a)
    (program advice : List (Option (Word w) × Word w)) (iw : Nat)
    (resetSource : Register r → Option (Fin 3 × Nat)) :
    TaggedLiteralModel.initialState r a w resetExpr program advice iw resetSource =
      initialState r a w resetExpr program advice iw resetSource := by
  funext input
  change registerState r w (fun j=>
    ((resetSource j).bind (fun (bank,index)=>TaggedLiteralModel.sourceWord w program advice iw input bank index)).getD
      (TaggedLiteralModel.evaluate r a w [] (resetExpr j)).1) = _
  rw [evaluate_eq,sourceWord_eq]

theorem initialMemoryAndEvents_eq (w : Nat) (program advice : List (Option (Word w) × Word w))
    (iw : Nat) (addr : Fin iw → Option (Word w))
    (initOrder : Equiv.Perm (Fin (initCount w program advice iw addr))) :
    TaggedLiteralModel.initialMemoryAndEvents w program advice iw addr initOrder =
      initialMemoryAndEvents w program advice iw addr initOrder := by
  rfl

end
end TaggedBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace TaggedBridge
open TaggedChrono
theorem runInstruction_eq (r a w : Nat) (processor : WType (StepArity r a))
    (haltExpr : Expr r a) :
    TaggedLiteralModel.runInstruction r a w processor haltExpr =
      TaggedChrono.runInstruction r a w processor haltExpr := by
  funext entry clock choice readOld
  unfold TaggedLiteralModel.runInstruction TaggedChrono.runInstruction
  dsimp only
  congr 1
  · change (TaggedLiteralModel.halted r a w haltExpr entry = true) =
      (TaggedChrono.halted r a w haltExpr entry = true)
    rw [halted_eq]
  · rw [← evalAt_eq r a w]
    let Res := List (Word w) → List (Event w) → Bool → Option (Configuration r w × List (Event w))
    apply congrArg (fun (alg : (Σ l : StepLabel r a, StepArity r a l → Res) → Res) =>
      WType.elim Res alg processor [] [(TaggedChrono.pc r w entry,readOld [] (TaggedChrono.pc r w entry),none)] false)
    funext node replies events used
    rcases node with ⟨x,children⟩
    rcases x with (reg|guard|address|wr)
    · rcases reg with ⟨nextRegs,nextSign⟩
      rfl
    · rfl
    · rfl
    · cases wr with
      | none => cases used <;> cases choice <;> rfl
      | some aw => rcases aw with ⟨address,word⟩; rfl
end TaggedBridge
namespace TaggedBridge
open TaggedChrono
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

variable (r a w : Nat) (program advice : List (Option (Word w) × Word w))
variable (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
variable (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat)

theorem recordMatches_eq :
    TaggedLiteralModel.recordMatches a w program advice inputWords inputAddress cap =
    TaggedChrono.recordMatches a w program advice inputWords inputAddress cap := rfl

theorem traceChoices_eq :
    TaggedLiteralModel.traceChoices r a w program advice inputWords inputAddress cap =
    TaggedChrono.traceChoices r a w program advice inputWords inputAddress cap := rfl

theorem represents_eq_of_initial
    (hinit : TaggedLiteralModel.initialMemoryAndEvents w program advice inputWords inputAddress initOrder =
      TaggedChrono.initialMemoryAndEvents w program advice inputWords inputAddress initOrder) :
    TaggedLiteralModel.represents r a w program advice inputWords inputAddress initOrder cap =
    TaggedChrono.represents r a w program advice inputWords inputAddress initOrder cap := by
  funext input t run
  apply propext
  unfold TaggedLiteralModel.represents TaggedChrono.represents
  dsimp only
  apply and_congr
  · apply forall_congr'
    intro i
    have hi := congrFun hinit input
    have h : (TaggedLiteralModel.initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? =
      (TaggedChrono.initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? :=
      congrArg (fun p => p.2[i.val]?) hi
    generalize hL : (TaggedLiteralModel.initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? = l at h
    generalize hR : (TaggedChrono.initialMemoryAndEvents w program advice inputWords inputAddress initOrder input).2[i.val]? = q at h
    subst q
    cases l with
    | none => simp only [hL]
    | some e => simp only [hL]
  · apply forall_congr'
    intro i
    cases h : run.2.2[i.val]? with
    | none => simp only [h]
    | some s =>
      rcases s with ⟨entry,choice,exit,events⟩
      simp only [h]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      cases he : events[j.val]? <;> simp only [he]

end TaggedBridge
namespace TaggedBridge
open TaggedChrono
theorem represents_eq (r a w : Nat) (program advice : List (Option (Word w) × Word w))
    (inputWords : Nat) (inputAddress : Fin inputWords → Option (Word w))
    (initOrder : Equiv.Perm (Fin (initCount w program advice inputWords inputAddress))) (cap : Nat) :
    TaggedLiteralModel.represents r a w program advice inputWords inputAddress initOrder cap =
    TaggedChrono.represents r a w program advice inputWords inputAddress initOrder cap :=
  represents_eq_of_initial r a w program advice inputWords inputAddress initOrder cap
    (initialMemoryAndEvents_eq w program advice inputWords inputAddress initOrder)
end TaggedBridge
set_option maxHeartbeats 5000000
namespace TaggedBridge
open TaggedChrono
variable (r a w : Nat)
variable (proc : WType (StepArity r a)) (halt : Expr r a)
variable (reset : Register r → Expr r a)
variable (program advice : List (Option (Word w) × Word w))
variable (iw : Nat) (addr : Fin iw → Option (Word w))
variable (rs : Register r → Option (Fin 3 × Nat))
variable (ord : Equiv.Perm (Fin (initCount w program advice iw addr))) (cap : Nat)
theorem execute_eq
    (hInit : TaggedLiteralModel.initialState r a w reset program advice iw rs =
       TaggedChrono.initialState r a w reset program advice iw rs)
    (hMem : TaggedLiteralModel.initialMemoryAndEvents w program advice iw addr ord =
       TaggedChrono.initialMemoryAndEvents w program advice iw addr ord)
    (hRun : TaggedLiteralModel.runInstruction r a w proc halt =
       TaggedChrono.runInstruction r a w proc halt) :
    TaggedLiteralModel.execute r a w proc halt reset program advice iw addr rs ord cap =
      TaggedChrono.execute r a w proc halt reset program advice iw addr rs ord cap := by
  funext input choices
  change (if choices.length ≤ cap then
    choices.foldl (fun result choice =>
      result.bind (fun (entry,memory,steps) =>
        (TaggedLiteralModel.runInstruction r a w proc halt entry (BitVec.ofNat w steps.length) choice
          (fun earlier address => (earlier.foldl (TaggedChrono.writeEvent w) memory) address)).bind
          (fun (exit,events) =>
            some (exit, events.foldl (TaggedChrono.writeEvent w) memory, steps ++ [(entry,choice,exit,events)]))))
      (some ((TaggedLiteralModel.initialState r a w reset program advice iw rs input,false),
        (TaggedLiteralModel.initialMemoryAndEvents w program advice iw addr ord input).1,[])) else none) = _
  rw [hInit,hMem,hRun]
end TaggedBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false


theorem TaggedCallTraceVerification : (
∀ (A widthConstant registers extraAccesses : _root_.Nat),
  1 ≤ A → 0 < widthConstant →
    let slots := extraAccesses + 1
    let Register := _root_.Fin (registers + 1)
    let inputCount := registers + 4 + slots
    let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 18)
    let ExprArity (label : ExprLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr _ => _root_.Fin 3
    let Expr := _root_.WType ExprArity
    let Update := (Register → Expr) × Expr
    let StepLabel := _root_.Sum Update (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
    let StepArity (label : StepLabel) :=
      match label with
      | _root_.Sum.inl _ => _root_.Fin 0
      | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
      | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
    ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr)
      (resetExpr : Register → Expr),
    ∃ (threshold C d : _root_.Nat), 0 < C ∧
      ∀ m : _root_.Nat, threshold ≤ m →
        let h : _root_.Nat := 2 ^ m
        let V : _root_.Nat := 2 ^ h
        let P := V / h ^ A
        let g₀ := h - (A + 10) * m
        let n₀ : _root_.Nat := 2 ^ g₀
        4 ≤ g₀ ∧ n₀ = P / h ^ 10 ∧
        ∀ (w L : _root_.Nat), w ≤ widthConstant * h → L ≤ V ^ 3 →
          let Word := _root_.BitVec w
          let stateWidth := (registers + 1) * w
          let State := _root_.BitVec stateWidth
          let Configuration := State × _root_.Bool
          let Event := Word × Word × _root_.Option Word
          let registerAt (state : State) (r : Register) : Word :=
            _root_.BitVec.extractLsb' (r.val * w) w state
          let registerState (f : Register → Word) : State :=
            _root_.BitVec.ofNat stateWidth
              (_root_.List.foldl (fun packed r =>
                packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
                0 (_root_.List.ofFn (fun r : Register => r)))
          let Cell := Word × _root_.Bool
          let evaluate (inputs : _root_.List Cell) : Expr → Cell :=
            _root_.WType.elim Cell (fun node =>
              match node with
              | ⟨_root_.Sum.inl index, _⟩ =>
                _root_.Option.getD (_root_.GetElem?.getElem? inputs index.val) (0, false)
              | ⟨_root_.Sum.inr opcode, args⟩ =>
                let a := args 0
                let b := args 1
                let c := args 2
                match opcode.val with
                | 0 => (0, false)
                | 1 => (_root_.BitVec.not a.1, !a.2)
                | 2 => (_root_.BitVec.and a.1 b.1, a.2 && b.2)
                | 3 => (_root_.BitVec.or a.1 b.1, a.2 || b.2)
                | 4 => (_root_.BitVec.xor a.1 b.1, a.2 != b.2)
                | 5 => (_root_.BitVec.shiftLeft a.1 (_root_.BitVec.toNat b.1), false)
                | 6 => (_root_.BitVec.ushiftRight a.1 (_root_.BitVec.toNat b.1), false)
                | 7 => (_root_.BitVec.sshiftRight a.1 (_root_.BitVec.toNat b.1), false)
                | 8 => (a.1 + b.1, false)
                | 9 => (a.1 - b.1, false)
                | 10 => (0, a.1 == b.1)
                | 11 => (0, _root_.BitVec.ult a.1 b.1)
                | 12 => (0, _root_.BitVec.slt a.1 b.1)
                | 13 => if a.2 then b else c
                | 14 => (if a.2 then 1 else 0, a.2)
                | 15 => (a.1, _root_.BitVec.getLsbD a.1 0)
                | 16 => (a.1, a.2 == b.2)
                | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
          let evalAt (entry : Configuration) (clock instruction : Word)
              (replies : _root_.List Word) : Expr → Cell :=
            let registersAndSign :=
              _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
            let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
              match _root_.GetElem?.getElem? replies i.val with
              | _root_.Option.none => ((0 : Word), false)
              | _root_.Option.some response => (response, true))
            evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++ replyCells)
          let halted (config : Configuration) := (evalAt config 0 0 [] haltExpr).2
          let accepted (config : Configuration) : _root_.Bool :=
            halted config && (evalAt config 0 0 [] acceptExpr).2
          let pc (config : Configuration) : Word := _root_.BitVec.extractLsb' 0 w config.1
          let runInstruction (entry : Configuration) (clock : Word) (choice : _root_.Option Word)
              (readOld : _root_.List Event → Word → Word) : _root_.Option (Configuration × _root_.List Event) :=
            let instruction := readOld [] (pc entry)
            let Result := _root_.Option (Configuration × _root_.List Event)
            let run := _root_.WType.elim (_root_.List Word → _root_.List Event → _root_.Bool → Result)
              (fun node replies events usedGuess =>
                let readExpr := evalAt entry clock instruction replies
                let access (next : _root_.List Word → _root_.List Event → _root_.Bool → Result)
                    (address : Word) (written : _root_.Option Word) : Result :=
                  if _root_.List.length events < slots then
                    let old := readOld events address
                    let response := if _root_.Option.isSome written then (0 : Word) else old
                    next (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
                  else _root_.Option.none
                match node with
                | ⟨_root_.Sum.inl (nextRegisters, nextSign), _⟩ =>
                  if usedGuess = _root_.Option.isSome choice then
                    let exit := (registerState (fun r => (readExpr (nextRegisters r)).1), (readExpr nextSign).2)
                    _root_.Option.some (exit, events)
                  else _root_.Option.none
                | ⟨_root_.Sum.inr (_root_.Sum.inl guard), next⟩ =>
                  next (readExpr guard).2 replies events usedGuess
                | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inl address)), next⟩ =>
                  access (next ()) (readExpr address).1 _root_.Option.none
                | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr (_root_.Option.some (address, word)))), next⟩ =>
                  access (next ()) (readExpr address).1 (_root_.Option.some (readExpr word).1)
                | ⟨_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr _root_.Option.none)), next⟩ =>
                  match usedGuess, choice with
                  | false, _root_.Option.some word => next () (replies ++ [word]) events true
                  | _, _ => _root_.Option.none) processor
            if halted entry then _root_.Option.none
            else run [] [(pc entry, instruction, _root_.Option.none)] false
          let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
            if address = event.1 then _root_.Option.getD event.2.2 (memory address)
            else memory address
          let Step := Configuration × _root_.Option Word × Configuration × _root_.List Event
          let Execution := Configuration × (Word → Word) × _root_.List Step
          let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
            _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
          let pack {n : _root_.Nat} (bit : _root_.Fin n → _root_.Bool) : _root_.BitVec n :=
            _root_.BitVec.ofNat n
              (_root_.List.foldl (fun x i => x + (if bit i then 2 ^ i.val else 0)) 0
                (_root_.List.ofFn (fun i : _root_.Fin n => i)))
          ∀ (program advice : _root_.List (_root_.Option Word × Word))
            (inputWords : _root_.Nat)
            (inputAddress : _root_.Fin inputWords → _root_.Option Word)
            (resetSource : Register → _root_.Option (_root_.Fin 3 × _root_.Nat)),
            let MemoryWrite := Word × _root_.Sum Word (_root_.Fin inputWords)
            let fixedWrites (image : _root_.List (_root_.Option Word × Word)) :
                _root_.List MemoryWrite :=
              _root_.List.filterMap (fun (address, word) =>
                address.map (fun a => (a, _root_.Sum.inl word))) image
            let inputWrites : _root_.List MemoryWrite :=
              _root_.List.filterMap (fun i => (inputAddress i).map (fun a => (a, _root_.Sum.inr i)))
                (_root_.List.ofFn (fun i : _root_.Fin inputWords => i))
            let writes := fixedWrites program ++ inputWrites ++ fixedWrites advice
            let initCount := writes.length
            let loadedLength := program.length + inputWords + advice.length
            ∀ (initOrder : _root_.Equiv.Perm (_root_.Fin initCount)) (cap : _root_.Nat),
              loadedLength + cap ≤ L →
            let timeWidth := 1 + _root_.Nat.clog 2 (initCount + cap * slots)
            let accessWidth := 2 + 3 * w + timeWidth
            let rowWidth := 4 + w + 2 * stateWidth + slots * accessWidth
            let Access := _root_.BitVec accessWidth
            let Row := _root_.BitVec rowWidth
            let Trace := (_root_.Fin initCount → Access) × (_root_.Fin cap → Row)
            let TraceBit := _root_.Sum (_root_.Fin initCount × _root_.Fin accessWidth)
              (_root_.Fin cap × _root_.Fin rowWidth)
            let Input := _root_.Fin inputWords → Word
            let sourceWord (input : Input) (bank : _root_.Fin 3)
                (index : _root_.Nat) : _root_.Option Word :=
              match bank.val with
              | 0 => (_root_.GetElem?.getElem? program index).map _root_.Prod.snd
              | 1 => (_root_.GetElem?.getElem? (_root_.List.ofFn input) index)
              | _ => (_root_.GetElem?.getElem? advice index).map _root_.Prod.snd
            let initialState (input : Input) : State :=
              registerState (fun r =>
                let supplied := (resetSource r).bind (fun (bank, index) => sourceWord input bank index)
                supplied.getD (evaluate [] (resetExpr r)).1)
            let initWrites (input : Input) : _root_.List (Word × Word) :=
              _root_.List.ofFn (fun i : _root_.Fin initCount =>
                let (address, source) := writes.get (initOrder i)
                (address, _root_.Sum.elim (fun word => word) input source))
            let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
              _root_.List.foldl (fun (memory, events) (address, word) =>
                let event : Event := (address, memory address, _root_.Option.some word)
                (writeEvent memory event, events ++ [event]))
                ((fun _ => 0), []) (initWrites input)
            let execute (input : Input)
                (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
              if choices.length ≤ cap then
                _root_.List.foldl (fun result choice =>
                  _root_.Option.bind result (fun (entry, memory, steps) =>
                    _root_.Option.bind
                      (runInstruction entry (_root_.BitVec.ofNat w steps.length) choice
                        (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                      (fun (exit, events) =>
                        _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                          steps ++ [(entry, choice, exit, events)]))))
                  (_root_.Option.some ((initialState input, false), (initialMemoryAndEvents input).1, []))
                  choices
              else _root_.Option.none
            let recordMatches (a : Access) (serial : _root_.Nat) (event : Event) : Prop :=
              _root_.BitVec.getLsbD a 0 = true ∧
              _root_.BitVec.getLsbD a 1 = _root_.Option.isSome event.2.2 ∧
              _root_.BitVec.extractLsb' 2 w a = event.1 ∧
              _root_.BitVec.toNat (_root_.BitVec.extractLsb' (2 + w) timeWidth a) = serial ∧
              _root_.BitVec.extractLsb' (2 + w + timeWidth) w a = event.2.1 ∧
              _root_.BitVec.extractLsb' (2 + 2 * w + timeWidth) w a =
                _root_.Option.getD event.2.2 event.2.1
            let represents (input : Input) (t : Trace) (run : Execution) : Prop :=
              (∀ i : _root_.Fin initCount,
                match _root_.GetElem?.getElem? (initialMemoryAndEvents input).2 i.val with
                | _root_.Option.none => False
                | _root_.Option.some event => recordMatches (t.1 i) i.val event) ∧
              ∀ i : _root_.Fin cap,
                let r := t.2 i
                match _root_.GetElem?.getElem? run.2.2 i.val with
                | _root_.Option.none => r = 0
                | _root_.Option.some (entry, choice, exit, events) =>
                  _root_.BitVec.getLsbD r 0 = true ∧
                  _root_.BitVec.getLsbD r 1 = _root_.Option.isSome choice ∧
                  _root_.BitVec.extractLsb' 2 w r = _root_.Option.getD choice 0 ∧
                  _root_.BitVec.getLsbD r (2 + w) = entry.2 ∧
                  _root_.BitVec.getLsbD r (3 + w) = exit.2 ∧
                  _root_.BitVec.extractLsb' (4 + w) stateWidth r = entry.1 ∧
                  _root_.BitVec.extractLsb' (4 + w + stateWidth) stateWidth r = exit.1 ∧
                  ∀ j : _root_.Fin slots,
                    let a := _root_.BitVec.extractLsb'
                      (4 + w + 2 * stateWidth + j.val * accessWidth) accessWidth r
                    match _root_.GetElem?.getElem? events j.val with
                    | _root_.Option.none => a = 0
                    | _root_.Option.some event =>
                      recordMatches a (initCount + i.val * slots + j.val) event
            let traceChoices (t : Trace) : _root_.List (_root_.Option Word) :=
              _root_.List.map (fun r : Row =>
                if _root_.BitVec.getLsbD r 1 then
                  _root_.Option.some (_root_.BitVec.extractLsb' 2 w r)
                else _root_.Option.none)
                (_root_.List.filter (fun r : Row => _root_.BitVec.getLsbD r 0)
                  (_root_.List.ofFn t.2))
            let pinCount := inputWords * w
            let TagPort := _root_.Fin 3 × _root_.Fin n₀ × _root_.Fin g₀
            ∃ (internalCount tableCount callCount : _root_.Nat)
              (arity : _root_.Fin tableCount → _root_.Fin 4)
              (table : (j : _root_.Fin tableCount) →
                (_root_.Fin (arity j).val → _root_.Bool) → _root_.Int)
              (tableIndex : (j : _root_.Fin tableCount) →
                _root_.Fin (arity j).val → _root_.Fin (pinCount + internalCount))
              (tagIndex : _root_.Fin callCount → TagPort → _root_.Fin (pinCount + internalCount))
              (traceIndex : TraceBit ↪ _root_.Fin internalCount),
                let tensorPorts :=
                  _root_.List.flatMap (fun j => _root_.List.ofFn (tableIndex j)) (_root_.List.ofFn (fun j => j))
                let tagPorts :=
                  _root_.List.flatMap (fun c =>
                    _root_.List.flatMap (fun side : _root_.Fin 3 =>
                      _root_.List.flatMap (fun j : _root_.Fin n₀ =>
                        _root_.List.ofFn (fun k => tagIndex c (side, j, k)))
                        (_root_.List.ofFn (fun j => j)))
                      (_root_.List.ofFn (fun side => side)))
                    (_root_.List.ofFn (fun c => c))
                let ports := tensorPorts ++ tagPorts
                (∀ j args, table j args = 0 ∨ table j args = 1 ∨ table j args = -1) ∧
                (∀ i : _root_.Fin (pinCount + internalCount),
                    _root_.List.count i ports = if i.val < pinCount then 1 else 2) ∧
                tableCount + callCount + tensorPorts.length + 3 * callCount * n₀ * g₀ + pinCount ≤
                  C * (L + n₀) * h * m ^ d ∧
                ∀ input : Input,
                  let pinValues := _root_.List.flatMap bits (_root_.List.ofFn input)
                  let Assignment := _root_.Fin internalCount → _root_.Bool
                  let wire (s : Assignment) : _root_.Fin (pinCount + internalCount) → _root_.Bool :=
                    _root_.Fin.addCases
                      (fun i : _root_.Fin pinCount =>
                        _root_.Option.getD (_root_.GetElem?.getElem? pinValues i.val) false) s
                  let tagWord (s : Assignment) (c : _root_.Fin callCount)
                      (side : _root_.Fin 3) (j : _root_.Fin n₀) : _root_.BitVec g₀ :=
                    pack (fun k => wire s (tagIndex c (side, j, k)))
                  let localWeight (s : Assignment) (j : _root_.Fin tableCount) :=
                    table j (fun k => wire s (tableIndex j k))
                  let verifies (s : Assignment) : Prop :=
                    (∀ j, localWeight s j ≠ 0) ∧
                    ∀ c : _root_.Fin callCount, ∃ π : _root_.Equiv.Perm (_root_.Fin n₀),
                      ∀ j : _root_.Fin n₀,
                        _root_.BitVec.toNat (tagWord s c 2 j) = (π j).val ∧
                        tagWord s c 1 j = tagWord s c 0 (π j)
                  let trace (s : Assignment) : Trace :=
                    (fun i => pack (fun k => s (traceIndex (_root_.Sum.inl (i, k)))),
                     fun i => pack (fun k => s (traceIndex (_root_.Sum.inr (i, k)))))
                  let weight (s : Assignment) : _root_.Int :=
                    @_root_.ite _root_.Int (verifies s) (_root_.Classical.propDecidable (verifies s))
                      (_root_.Finset.prod (_root_.Finset.univ : _root_.Finset (_root_.Fin tableCount))
                        (localWeight s)) 0
                  (∀ s : Assignment, verifies s →
                    ∃ run : Execution,
                      execute input (traceChoices (trace s)) = _root_.Option.some run ∧
                      accepted run.1 = true ∧ represents input (trace s) run ∧
                      weight s = (if run.1.2 then -1 else 1)) ∧
                  ∀ (choices : _root_.List (_root_.Option Word)) (run : Execution),
                    execute input choices = _root_.Option.some run →
                    accepted run.1 = true →
                    _root_.ExistsUnique (fun s : Assignment =>
                      verifies s ∧ traceChoices (trace s) = choices)
) :=
(by
  classical
  intro A wc r a hA hwc slots Register inputCount ExprLabel ExprArity Expr Update StepLabel StepArity
  intro processor haltExpr acceptExpr resetExpr
  obtain ⟨K,hK⟩ := TaggedPrimary.aggregateSupplier r a processor haltExpr acceptExpr resetExpr
  let C := TaggedNumeric.Ktotal wc r (a+1) K
  refine ⟨2*(A+10)+4,C,1,?_ ,?_⟩
  · unfold C TaggedNumeric.Ktotal
    positivity
  intro m hm h V P g n0
  have hb := TaggedNumeric.h_even_bounds A m hm
  dsimp only at hb
  refine ⟨hb.2.2.1,hb.2.2.2,?_⟩
  intro w L hw hL Word stateWidth State Configuration Event registerAt registerState Cell evaluate evalAt halted accepted pc runInstruction writeEvent Step Execution bits pack
  intro program advice iw addr resetSource MemoryWrite fixedWrites inputWrites writes initCount loadedLength initOrder cap hload
  intro timeWidth accessWidth rowWidth Access Row Trace TraceBit Input sourceWord initialState initWrites initialMemoryAndEvents execute recordMatches represents traceChoices pinCount TagPort
  have hI := TaggedNumeric.init_le w program advice iw addr
  change initCount ≤ loadedLength at hI
  have hslots : 0 < slots := by dsimp [slots]; omega
  have hiw : iw ≤ L := by dsimp [loadedLength] at hload; omega
  let X := initCount+cap*slots
  have hX : X ≤ slots*L := by
    calc
      X ≤ slots*(loadedLength+cap) := by
        have hh := Nat.mul_le_mul_right loadedLength (show 1 ≤ slots by omega)
        dsimp [X]
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hload
  obtain ⟨padding,hn,net,hnet,hbudget,hB⟩ :=
    TaggedNumeric.correct_network wc slots g h L X w hb.2.2.1 hb.1 hb.2.1 hL hX hw
  let f := TaggedSort.fieldCount wc slots
  let n := TaggedSort.longExp g X
  have hg : 0<g := by have := hb.2.2.1; omega
  have hf : 0<f := by unfold f TaggedSort.fieldCount; omega
  obtain ⟨c,hvalid,hgate,hspec⟩ := hK w program advice iw addr resetSource initOrder cap g f padding n hn hb.2.2.1 hg hB net
  have hcheck : TaggedPrimarySound.PrimaryEquivalent r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap hn hg hB net c := by
    exact fun x => (hspec x).1
  have hsign : TaggedPrimarySound.PrimarySign r a w resetExpr program advice iw addr resetSource cap net c := by
    exact fun x => (hspec x).2
  have hmh : 1 ≤ m := by omega
  have hcost := TaggedNumeric.endpoint_budget wc r slots K m L loadedLength initCount cap iw w g padding c.gates.length hmh hb.2.2.1 hb.2.1 hslots hL hload hI hiw hw net hbudget hgate
  have hcard := TaggedNumeric.trace_card r a w program advice iw addr cap
  change Fintype.card TraceBit = initCount*accessWidth+cap*rowWidth at hcard
  have hcost' : 5*(5*c.gates.length+2*3+8+Fintype.card (TaggedSort.CallId net f)+3*Fintype.card (TaggedSort.CallId net f)*n0*g+iw*w+Fintype.card TraceBit+Fintype.card (TaggedSort.SortVar net f)) ≤ C*(L+n0)*h*m^1 := by
    rw [hcard]
    simpa only [pow_one, Nat.mul_assoc] using hcost
  have hev : evaluate = TaggedLiteralModel.evaluate r a w := by rfl
  have hea : evalAt = TaggedLiteralModel.evalAt r a w := by rfl
  have hac : accepted = TaggedLiteralModel.accepted r a w haltExpr acceptExpr := by rfl
  have hri : runInstruction = TaggedLiteralModel.runInstruction r a w processor haltExpr := by rfl
  have hex : execute = TaggedLiteralModel.execute r a w processor haltExpr resetExpr program advice iw addr resetSource initOrder cap := by rfl
  have hrp : represents = TaggedLiteralModel.represents r a w program advice iw addr initOrder cap := by rfl
  have hch : traceChoices = TaggedLiteralModel.traceChoices r a w program advice iw addr cap := by rfl
  have hex' : execute = TaggedChrono.execute r a w processor haltExpr resetExpr program advice iw addr resetSource initOrder cap := by
    rw [hex]
    exact TaggedBridge.execute_eq r a w processor haltExpr resetExpr program advice iw addr resetSource initOrder cap
      (TaggedBridge.initialState_eq r a w resetExpr program advice iw resetSource)
      (TaggedBridge.initialMemoryAndEvents_eq w program advice iw addr initOrder)
      (TaggedBridge.runInstruction_eq r a w processor haltExpr)
  have hac' : accepted = TaggedChrono.accepted r a w haltExpr acceptExpr := hac.trans (TaggedBridge.accepted_eq r a w haltExpr acceptExpr)
  have hrp' : represents = TaggedChrono.represents r a w program advice iw addr initOrder cap := by
    rw [hrp]
    exact TaggedBridge.represents_eq r a w program advice iw addr initOrder cap
  have hch' : traceChoices = TaggedChrono.traceChoices r a w program advice iw addr cap := by rfl
  rw [hex',hac',hrp',hch']
  exact TaggedLiteral.fixedGraph c (TaggedPrimary.e r a w program advice iw addr cap net)
    (fun p : TaggedSort.CallId net f × TaggedSort.Port g => TaggedSort.portVar net p.1 p.2)
    (traceChoices := TaggedChrono.traceChoices r a w program advice iw addr cap) (execute := TaggedChrono.execute r a w processor haltExpr resetExpr program advice iw addr resetSource initOrder cap) (accepted := fun run : Execution => TaggedChrono.accepted r a w haltExpr acceptExpr run.1)
    (represents := TaggedChrono.represents r a w program advice iw addr initOrder cap) (signFn := fun run : Execution => run.1.2)
    hvalid (C*(L+n0)*h*m^1) hcost'
    (TaggedPrimarySound.primary_sound r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap hn hg hB hf net hnet c hcheck hsign)
    (TaggedPrimarySound.primary_complete r a w processor haltExpr acceptExpr resetExpr program advice iw addr resetSource initOrder cap hn hg hB hf net hnet c hcheck))
