import Mathlib

set_option maxHeartbeats 2000000

set_option maxRecDepth 4000

/- Independent Mathlib-only proof of the exact manuscript bitonic sorting network.
Paper.tex lines 7813–7826 (printed p.103): threshold ones form a circular interval,
opposite comparisons leave both halves circular and one half constant. We use
exact Nat.xor compare layers, permutations, threshold lifting and block induction.
Consulted archived actual OpenAI RAMTranscript.lean and GridWiringNetwork.lean
at 25d68c071b4859f800ddbe07a3d51f37830104d2, Git blobs respectively
a1a07cdde3d589f9b45ac200b695fdfeaa2c416e and
c67720db8961fde7986b245c540224f329bb5cbe; lean/LICENSE
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64 Apache-2.0.
Their sorting-message/slot-layout approach is contextual inspiration only;
no code or theorems imported or copied. The circular-interval argument comes from
the actual paper, not an assumed OpenAI sorting theorem. -/
namespace TraceBitonic

variable {Access : Type*} (key : Access → Nat)

def layer (stage offset : Nat) (f : Nat → Access) (i : Nat) : Access :=
  let partner := Nat.xor i (2 ^ offset)
  let lo := f (Nat.min i partner)
  let hi := f (Nat.max i partner)
  let increasing := !Nat.testBit i (stage + 1)
  let takeSmaller := decide (i < partner) == increasing
  if takeSmaller == decide (key lo  ≤  key hi) then lo else hi

def network (levels : Nat) (initial : Nat → Access) : Nat → Access :=
  (List.range levels).foldl (fun previous stage =>
    (List.range (stage + 1)).reverse.foldl (fun f offset =>
      layer key stage offset f) previous) initial

def partner (levels offset : Nat) (h : offset < levels) (i : Fin (2 ^ levels)) :
    Fin (2 ^ levels) :=
  ⟨i.val ^^^ (2^offset), Nat.xor_lt_two_pow i.isLt (Nat.pow_lt_pow_right (by decide) h)⟩

theorem partner_partner (levels offset : Nat) (h : offset < levels) (i : Fin (2^levels)) :
    partner levels offset h (partner levels offset h i) = i := by
  apply Fin.ext
  simp [partner, Nat.xor_assoc]

theorem partner_ne (levels offset : Nat) (h : offset < levels) (i : Fin (2^levels)) :
    partner levels offset h i ≠ i := by
  intro he
  have hb := congrArg (fun j : Fin (2^levels) => j.val.testBit offset) he
  simp [partner, Nat.testBit_xor] at hb

theorem partner_dir (levels stage offset : Nat) (h : offset < levels)
    (ho : offset  ≤  stage) (i : Fin (2^levels)) :
    (partner levels offset h i).val.testBit (stage+1) = i.val.testBit (stage+1) := by
  simp [partner, Nat.testBit_xor, Nat.testBit_two_pow, show offset ≠ stage+1 by omega]

def pick (levels stage offset : Nat) (h : offset < levels)
    (f : Nat → Access) (i : Fin (2^levels)) : Fin (2^levels) :=
  let p := partner levels offset h i
  let takeSmaller := decide (i.val < p.val) == !i.val.testBit (stage+1)
  let ordered := decide (key (f (min i.val p.val))  ≤  key (f (max i.val p.val)))
  if takeSmaller == ordered then min i p else max i p

theorem layer_pick (levels stage offset : Nat) (h : offset < levels)
    (f : Nat → Access) (i : Fin (2^levels)) :
    layer key stage offset f i.val = f (pick key levels stage offset h f i).val := by
  let p := partner levels offset h i
  have hm : (min i p).val = Nat.min i.val p.val := by exact Fin.val_min i p
  have hM : (max i p).val = Nat.max i.val p.val := by exact Fin.val_max i p
  change (if (decide (i.val < p.val) == !i.val.testBit (stage+1)) ==
      decide (key (f (Nat.min i.val p.val))  ≤  key (f (Nat.max i.val p.val)))
      then f (Nat.min i.val p.val) else f (Nat.max i.val p.val)) =
    f ((if (decide (i.val < p.val) == !i.val.testBit (stage+1)) ==
      decide (key (f (Nat.min i.val p.val))  ≤  key (f (Nat.max i.val p.val)))
      then min i p else max i p).val)
  split <;> simp_all

theorem pick_involutive (levels stage offset : Nat) (h : offset < levels)
    (ho : offset  ≤  stage) (f : Nat → Access) :
    Function.Involutive (pick key levels stage offset h f) := by
  intro i
  let p := partner levels offset h i
  have hp : partner levels offset h p = i := partner_partner _ _ _ _
  have hne : p ≠ i := partner_ne _ _ _ _
  have hd : p.val.testBit (stage+1) = i.val.testBit (stage+1) :=
    partner_dir _ _ _ _ ho _
  have hpne : p.val ≠ i.val := fun e => hne (Fin.ext e)
  have hl : p.val < i.val ∨ i.val < p.val := lt_or_gt_of_ne hpne
  rcases hl with hl | hl
  · have hlf : p < i := hl
    have hpf : ¬ i < p := not_lt_of_ge hlf.le
    have hpn : ¬ i.val < p.val := by omega
    have hm : min i p = p := min_eq_right hlf.le
    have hM : max i p = i := max_eq_left hlf.le
    have hm' : min p i = p := min_eq_left hlf.le
    have hM' : max p i = i := max_eq_right hlf.le
    have H : pick key levels stage offset h f i =
        if (!(!i.val.testBit (stage+1))) == decide (key (f p.val)  ≤  key (f i.val)) then p else i := by
      simp [pick, ← show p = partner levels offset h i by rfl, hpn, hm, hM,
        min_eq_right hl.le, max_eq_left hl.le]
    have H' : pick key levels stage offset h f p =
        if (!i.val.testBit (stage+1)) == decide (key (f p.val)  ≤  key (f i.val)) then p else i := by
      simp [pick, hp, hd, hl, hm', hM', min_eq_left hl.le, max_eq_right hl.le]
    rw [H]
    cases hb : i.val.testBit (stage+1) <;>
      cases hc : decide (key (f p.val)  ≤  key (f i.val)) <;> simp [hb, hc, H, H']
  · have hlf : i < p := hl
    have hpn : ¬ p.val < i.val := by omega
    have hm : min i p = i := min_eq_left hlf.le
    have hM : max i p = p := max_eq_right hlf.le
    have hm' : min p i = i := min_eq_right hlf.le
    have hM' : max p i = p := max_eq_left hlf.le
    have H : pick key levels stage offset h f i =
        if (!i.val.testBit (stage+1)) == decide (key (f i.val)  ≤  key (f p.val)) then i else p := by
      simp [pick, ← show p = partner levels offset h i by rfl, hl, hm, hM,
        min_eq_left hl.le, max_eq_right hl.le]
    have H' : pick key levels stage offset h f p =
        if (!(!i.val.testBit (stage+1))) == decide (key (f i.val)  ≤  key (f p.val)) then i else p := by
      simp [pick, hp, hd, hpn, hm', hM', min_eq_right hl.le, max_eq_left hl.le]
    rw [H]
    cases hb : i.val.testBit (stage+1) <;>
      cases hc : decide (key (f i.val)  ≤  key (f p.val)) <;> simp [hb, hc, H, H']

theorem layer_perm (levels stage offset : Nat) (h : offset < levels)
    (ho : offset  ≤  stage) (f : Nat → Access) :
    (List.ofFn (fun i : Fin (2^levels) => layer key stage offset f i.val)).Perm
    (List.ofFn (fun i : Fin (2^levels) => f i.val)) := by
  let σ : Equiv.Perm (Fin (2^levels)) :=
    (pick_involutive key levels stage offset h ho f).toPerm _
  have H := Equiv.Perm.ofFn_comp_perm σ (fun i => f i.val)
  exact (by simpa [σ, Function.comp_def, layer_pick key levels stage offset h f] using H)

theorem layers_perm (levels stage : Nat) (hs : stage < levels)
    (offsets : List Nat) (hOffsets : ∀ o ∈ offsets, o  ≤  stage)
    (f : Nat → Access) :
    (List.ofFn (fun i : Fin (2^levels) =>
        offsets.foldl (fun g o => layer key stage o g) f i.val)).Perm
      (List.ofFn (fun i : Fin (2^levels) => f i.val)) := by
  induction offsets generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have H := ih (fun o ho => hOffsets o (List.mem_cons_of_mem _ ho)) (layer key stage a f)
    exact H.trans (layer_perm key levels stage a (lt_of_le_of_lt (hOffsets a (by simp)) hs)
      (hOffsets a (by simp)) f)

theorem stages_perm (levels : Nat) (stages : List Nat)
    (hs : ∀ s ∈ stages, s < levels) (f : Nat → Access) :
    (List.ofFn (fun i : Fin (2^levels) =>
        stages.foldl (fun previous stage =>
          (List.range (stage+1)).reverse.foldl (fun g o => layer key stage o g) previous) f i.val)).Perm
      (List.ofFn (fun i : Fin (2^levels) => f i.val)) := by
  induction stages generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply (ih (fun s h => hs s (List.mem_cons_of_mem _ h)) _).trans
    apply layers_perm key levels a (hs a (by simp))
    intro o ho
    simp only [List.mem_reverse, List.mem_range] at ho
    omega

theorem network_perm (levels : Nat) (f : Nat → Access) :
    (List.ofFn (fun i : Fin (2^levels) => network key levels f i.val)).Perm
    (List.ofFn (fun i : Fin (2^levels) => f i.val)) := by
  exact stages_perm key levels (List.range levels) (by simpa) f

theorem initial_pad (levels : Nat) (as : List Access) (zero : Access)
    (h : as.length  ≤  2^levels) :
    List.ofFn (fun i : Fin (2^levels) => as[i.val]?.getD zero) =
      as ++ List.replicate (2^levels-as.length) zero := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < 2^levels
  · rw [List.getElem?_ofFn, dif_pos hn]
    by_cases ha : n < as.length
    · simp [List.getElem?_append, ha, List.getElem?_eq_getElem ha]
    · have hl : n-as.length < 2^levels-as.length := by omega
      simp [List.getElem?_append, ha, List.getElem?_eq_none (by omega : as.length  ≤  n),
        List.getElem?_replicate, hl]
  · rw [List.getElem?_ofFn, dif_neg hn]
    symm
    apply List.getElem?_eq_none
    simp
    omega

theorem network_padded_perm (levels : Nat) (as : List Access) (zero : Access)
    (h : as.length  ≤  2^levels) :
    (List.ofFn (fun i : Fin (2^levels) =>
      network key levels (fun j => as[j]?.getD zero) i.val)).Perm
      (as ++ List.replicate (2^levels-as.length) zero) := by
  rw [← initial_pad levels as zero h]
  apply network_perm

def depth (levels : Nat) : Nat :=
  ((List.range levels).map (fun stage => (List.range (stage + 1)).reverse.length)).sum

theorem depth_twice (levels : Nat) : 2 * depth levels = levels * (levels+1) := by
  induction levels with
  | zero => simp [depth]
  | succ n ih =>
    have hd : depth (n+1) = depth n + (n+1) := by
      unfold depth
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    rw [hd, Nat.mul_add, ih]
    ring

theorem depth_exact (levels : Nat) : depth levels = levels*(levels+1)/2 := by
  have := depth_twice levels
  omega

theorem clog_slots (w N slots : Nat) (hN : N  ≤  2^w) (len : Nat)
    (hlen : len  ≤  (slots+1)*N) :
    Nat.clog 2 len  ≤  w + Nat.clog 2 (slots+1) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, mul_comm]
  exact hlen.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hN)

def boolLayer (dir : Nat → Bool) (offset : Nat) (f : Nat → Bool) (i : Nat) : Bool :=
  let p := i ^^^ 2^offset
  if decide (i < p) == dir i then f i && f p else f i || f p

theorem layer_threshold (stage offset : Nat) (f : Nat → Access) (t i : Nat) :
    decide (t  ≤  key (layer key stage offset f i)) =
      boolLayer (fun j => !j.testBit (stage+1)) offset (fun j => decide (t  ≤  key (f j))) i := by
  let p := i ^^^ 2^offset
  change decide (t  ≤  key (if (decide (i < p) == !i.testBit (stage+1)) ==
      decide (key (f (Nat.min i p))  ≤  key (f (Nat.max i p)))
      then f (Nat.min i p) else f (Nat.max i p))) =
    (if decide (i < p) == !i.testBit (stage+1)
     then decide (t  ≤  key (f i)) && decide (t  ≤  key (f p))
     else decide (t  ≤  key (f i)) || decide (t  ≤  key (f p)))
  by_cases hi : i < p
  · have hle : i  ≤  p := hi.le
    have hp : p ≠ i := by omega
    rw [show Nat.min i p = i by exact Nat.min_eq_left hle,
      show Nat.max i p = p by exact Nat.max_eq_right hle]
    by_cases ho : key (f i)  ≤  key (f p) <;>
      by_cases ht : t  ≤  key (f i) <;> by_cases hu : t  ≤  key (f p) <;>
      cases hd : i.testBit (stage+1) <;> simp [hi, ho, ht, hu, hd] <;> omega
  · have hle : p  ≤  i := by omega
    rw [show Nat.min i p = p by exact Nat.min_eq_right hle,
      show Nat.max i p = i by exact Nat.max_eq_left hle]
    by_cases ho : key (f p)  ≤  key (f i) <;>
      by_cases ht : t  ≤  key (f i) <;> by_cases hu : t  ≤  key (f p) <;>
      cases hd : i.testBit (stage+1) <;> simp [hi, ho, ht, hu, hd] <;> omega

theorem threshold_layers (stage : Nat) (offsets : List Nat) (f : Nat → Access) (t : Nat) :
    (fun i => decide (t  ≤  key (offsets.foldl (fun g o => layer key stage o g) f i))) =
    offsets.foldl (fun g o => boolLayer (fun j => !j.testBit (stage+1)) o g)
      (fun i => decide (t  ≤  key (f i))) := by
  induction offsets generalizing f with
  | nil => rfl
  | cons a l ih =>
    change (fun i => decide (t  ≤  key (l.foldl (fun g o => layer key stage o g) (layer key stage a f) i))) =
      l.foldl (fun g o => boolLayer (fun j => !j.testBit (stage+1)) o g)
        (boolLayer (fun j => !j.testBit (stage+1)) a (fun i => decide (t  ≤  key (f i))))
    exact (ih (layer key stage a f)).trans (congrArg
      (fun g => l.foldl (fun g o => boolLayer (fun j => !j.testBit (stage+1)) o g) g)
      (funext (layer_threshold key stage a f t)))

def boolNetwork (levels : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range levels).foldl (fun g s => (List.range (s+1)).reverse.foldl
      (fun u o => boolLayer (fun j => !j.testBit (s+1)) o u) g) f

theorem threshold_stages (stages : List Nat) (f : Nat → Access) (t : Nat) :
    (fun i => decide (t  ≤  key (stages.foldl (fun previous stage =>
      (List.range (stage+1)).reverse.foldl (fun g o => layer key stage o g) previous) f i))) =
    stages.foldl (fun g s => (List.range (s+1)).reverse.foldl
      (fun u o => boolLayer (fun j => !j.testBit (s+1)) o u) g) (fun i => decide (t  ≤  key (f i))) := by
  induction stages generalizing f with
  | nil => rfl
  | cons a l ih =>
    let g := (List.range (a+1)).reverse.foldl (fun g o => layer key a o g) f
    exact (ih g).trans (congrArg (fun g =>
      l.foldl (fun g s => (List.range (s+1)).reverse.foldl
        (fun u o => boolLayer (fun j => !j.testBit (s+1)) o u) g) g)
      (threshold_layers key a (List.range (a+1)).reverse f t))

theorem threshold_network (levels : Nat) (f : Nat → Access) (t : Nat) :
    (fun i => decide (t  ≤  key (network key levels f i))) =
    boolNetwork levels (fun i => decide (t  ≤  key (f i))) :=
  threshold_stages key (List.range levels) f t

theorem sorted_from_threshold (levels : Nat) (f : Nat → Access)
    (hs : ∀ t i j, i < j → j < 2^levels →
      boolNetwork levels (fun k => decide (t  ≤  key (f k))) i = true →
      boolNetwork levels (fun k => decide (t  ≤  key (f k))) j = true) :
    ∀ i j, i < j → j < 2^levels →
      key (network key levels f i)  ≤  key (network key levels f j) := by
  intro i j hij hj
  let t := key (network key levels f i)
  have ht := hs t i j hij hj (by rw [← threshold_network key]; simp [t])
  rw [← threshold_network key] at ht
  exact of_decide_eq_true ht


def circle (n : Nat) (f : Nat → Bool) : Prop :=
  ∃ s c : Nat, c  ≤  n ∧ ∀ i, i < n → f i = decide ((i+s)%n < c)

def orderedBlock (n : Nat) (asc : Bool) (f : Nat → Bool) : Prop :=
  ∀ i j, i < j → j < n →
    if asc then f i = true → f j = true else f j = true → f i = true

theorem mod_opposite (n s i : Nat) (hn : 0 < n) :
    let r := (i+s) % (2*n)
    let a := (i+s) % n
    (min r ((i+n+s)%(2*n)) = a) ∧ (max r ((i+n+s)%(2*n)) = a+n) := by
  dsimp
  let r := (i+s) % (2*n)
  have hr : r < 2*n := Nat.mod_lt _ (by omega)
  have hmod : r % n = (i+s)%n := Nat.mod_mod_of_dvd _ (by exact ⟨2, by omega⟩)
  have hsum : (i+n+s)%(2*n) = (r+n)%(2*n) := by
    rw [show i+n+s = i+s+n by omega, Nat.add_mod (i+s) n]
    rw [show n%(2*n)=n by exact Nat.mod_eq_of_lt (by omega)]
  rw [hsum, ← hmod]
  change min r ((r+n)%(2*n)) = r%n ∧ max r ((r+n)%(2*n)) = r%n+n
  by_cases h : r < n
  · rw [Nat.mod_eq_of_lt (a:=r+n) (by omega), Nat.mod_eq_of_lt h,
      min_eq_left (by omega), max_eq_right (by omega)]
    exact ⟨rfl,rfl⟩
  · have hn' : n  ≤  r := by omega
    rw [Nat.mod_eq_sub_mod (show 2*n  ≤  r+n by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hn', Nat.mod_eq_of_lt (by omega)]
    have : r+n-2*n = r-n := by omega
    rw [this, min_eq_right (by omega), max_eq_left (by omega)]
    omega

theorem circle_pair (n : Nat) (hn : 0<n) (f : Nat → Bool) (hf : circle (2*n) f) :
    ∃ s c : Nat, c  ≤  2*n ∧
    (∀ i, i<n → (f i && f (i+n)) = decide ((i+s)%n < c-n)) ∧
    (∀ i, i<n → (f i || f (i+n)) = decide ((i+s)%n < min c n)) := by
  obtain ⟨s,c,hc,hf⟩ := hf
  refine ⟨s,c,hc,?_,?_⟩
  · intro i hi
    rw [hf _ (by omega), hf _ (by omega)]
    have H := mod_opposite n s i hn
    dsimp at H
    have hr : (i+s)%n < n := Nat.mod_lt _ hn
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [← max_lt_iff, H.2]
    omega
  · intro i hi
    rw [hf _ (by omega), hf _ (by omega)]
    have H := mod_opposite n s i hn
    dsimp at H
    have hr : (i+s)%n < n := Nat.mod_lt _ hn
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [← min_lt_iff, H.1, lt_min_iff]
    omega

theorem xor_block (n q i o : Nat) (hi : i < 2^n) (ho : o<n) :
    (q*2^n+i) ^^^ 2^o = q*2^n+(i ^^^ 2^o) := by
  have hp : i ^^^ 2^o < 2^n := Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) ho)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.mul_comm q, Nat.testBit_two_pow_mul_add _ hi,
      Nat.testBit_two_pow_mul_add _ hp]
  by_cases hj : j<n
  · simp [hj, Nat.testBit_xor]
  · have hne : o ≠ j := by omega
    simp [hj, Nat.testBit_two_pow_of_ne hne]

theorem boolLayer_block (dir : Nat → Bool) (n q o : Nat) (ho : o<n)
    (f : Nat → Bool) (asc : Bool)
    (hd : ∀ i, i<2^n → dir (q*2^n+i) = asc)
    (i : Nat) (hi : i<2^n) :
    boolLayer dir o f (q*2^n+i) =
    boolLayer (fun _ => asc) o (fun j => f (q*2^n+j)) i := by
  unfold boolLayer
  rw [xor_block n q i o hi ho, hd i hi]
  simp

theorem boolLayer_congr_bound (dir dir' : Nat → Bool) (n o : Nat) (ho : o<n)
    (f g : Nat → Bool) (hd : ∀ i, i<2^n → dir i=dir' i)
    (hfg : ∀ i, i<2^n → f i=g i) (i : Nat) (hi : i<2^n) :
    boolLayer dir o f i = boolLayer dir' o g i := by
  have hp : i ^^^ 2^o < 2^n := Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) ho)
  simp [boolLayer, hd i hi, hfg i hi, hfg _ hp]

def boolLayers (dir : Nat → Bool) (offsets : List Nat) (f : Nat → Bool) : Nat → Bool :=
  offsets.foldl (fun g o => boolLayer dir o g) f

theorem boolLayers_congr_bound (dir dir' : Nat → Bool) (n : Nat) (offsets : List Nat)
    (ho : ∀ o ∈ offsets, o<n) (f g : Nat → Bool)
    (hd : ∀ i, i<2^n → dir i=dir' i) (hfg : ∀ i, i<2^n → f i=g i) :
    ∀ i, i<2^n → boolLayers dir offsets f i = boolLayers dir' offsets g i := by
  induction offsets generalizing f g with
  | nil => exact hfg
  | cons a l ih =>
    exact ih (fun o h => ho o (List.mem_cons_of_mem _ h)) _ _
      (boolLayer_congr_bound dir dir' n a (ho a (by simp)) f g hd hfg)

theorem boolLayers_block (dir : Nat → Bool) (n q : Nat) (offsets : List Nat)
    (ho : ∀ o ∈ offsets, o<n) (f : Nat → Bool) (asc : Bool)
    (hd : ∀ i, i<2^n → dir (q*2^n+i) = asc) :
    ∀ i, i<2^n → boolLayers dir offsets f (q*2^n+i) =
    boolLayers (fun _ => asc) offsets (fun j => f (q*2^n+j)) i := by
  induction offsets generalizing f with
  | nil => intro i hi; rfl
  | cons a l ih =>
    intro i hi
    change boolLayers dir l (boolLayer dir a f) (q*2^n+i) =
      boolLayers (fun _ => asc) l (boolLayer (fun _ => asc) a (fun j => f (q*2^n+j))) i
    rw [ih (fun o h => ho o (List.mem_cons_of_mem _ h)) _ i hi]
    exact boolLayers_congr_bound _ _ n l (fun o h => ho o (List.mem_cons_of_mem _ h)) _ _
      (fun _ _ => rfl) (fun j hj => boolLayer_block dir n q a (ho a (by simp)) f asc hd j hj) i hi


theorem xor_top (n i : Nat) (hi : i < 2^n) :
    i ^^^ 2^n = i+2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, show i+2^n = 2^n*1+i by simp [Nat.add_comm],
    Nat.testBit_two_pow_mul_add _ hi]
  by_cases hj : j<n
  · simp [hj, Nat.testBit_two_pow_of_ne (show n ≠ j by omega)]
  · have hji : n ≤ j := by omega
    have hf : i.testBit j = false :=
      Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by decide) hji))
    apply Bool.eq_iff_iff.mpr
    simp [hj, hf, Nat.testBit_two_pow, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega

def merge (n : Nat) (asc : Bool) (f : Nat → Bool) : Nat → Bool :=
  boolLayers (fun _ => asc) (List.range n).reverse f

theorem merge_top (n : Nat) (asc : Bool) (f : Nat → Bool) (i : Nat) (hi : i<2^n) :
    boolLayer (fun _ => asc) n f i =
      if asc then (f i && f (i+2^n)) else (f i || f (i+2^n)) := by
  unfold boolLayer
  rw [xor_top n i hi]
  cases asc <;> simp [show i < i+2^n by have := Nat.two_pow_pos n; omega]

theorem merge_bottom (n : Nat) (asc : Bool) (f : Nat → Bool) (i : Nat) (hi : i<2^n) :
    boolLayer (fun _ => asc) n f (i+2^n) =
      if asc then (f i || f (i+2^n)) else (f i && f (i+2^n)) := by
  unfold boolLayer
  have hp : (i+2^n) ^^^ 2^n = i := by rw [← xor_top n i hi]; simp
  rw [hp]
  cases asc <;> simp [show ¬ i+2^n < i by omega, Bool.and_comm, Bool.or_comm]

theorem merge_succ_lo (n : Nat) (asc : Bool) (f : Nat → Bool) (i : Nat) (hi : i<2^n) :
    merge (n+1) asc f i =
      merge n asc (fun j => if asc then f j && f (j+2^n) else f j || f (j+2^n)) i := by
  simp only [merge, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, boolLayers, List.foldl_cons]
  change boolLayers (fun _ => asc) (List.range n).reverse (boolLayer (fun _ => asc) n f) i =
    boolLayers (fun _ => asc) (List.range n).reverse
      (fun j => if asc then f j && f (j+2^n) else f j || f (j+2^n)) i
  exact boolLayers_congr_bound _ _ n _ (by simp) _ _ (fun _ _ => rfl)
    (fun j hj => merge_top n asc f j hj) i hi

theorem merge_succ_hi (n : Nat) (asc : Bool) (f : Nat → Bool) (i : Nat) (hi : i<2^n) :
    merge (n+1) asc f (i+2^n) =
      merge n asc (fun j => if asc then f j || f (j+2^n) else f j && f (j+2^n)) i := by
  simp only [merge, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, boolLayers, List.foldl_cons]
  change boolLayers (fun _ => asc) (List.range n).reverse (boolLayer (fun _ => asc) n f) (i+2^n) =
    boolLayers (fun _ => asc) (List.range n).reverse
      (fun j => if asc then f j || f (j+2^n) else f j && f (j+2^n)) i
  have H := boolLayers_block (fun _ => asc) n 1 (List.range n).reverse (by simp)
    (boolLayer (fun _ => asc) n f) asc (fun _ _ => rfl) i hi
  simp only [one_mul, Nat.add_comm (2^n)] at H
  rw [H]
  exact boolLayers_congr_bound _ _ n _ (by simp) _ _ (fun _ _ => rfl)
    (fun j hj => merge_bottom n asc f j hj) i hi

theorem merge_const (n : Nat) (asc b : Bool) (f : Nat → Bool)
    (hf : ∀ i, i<2^n → f i=b) :
    ∀ i, i<2^n → merge n asc f i=b := by
  have h := boolLayers_congr_bound (fun _ => asc) (fun _ => asc) n
    (List.range n).reverse (by simp) f (fun _ => b) (fun _ _ => rfl) hf
  intro i hi
  rw [show merge n asc f i = boolLayers (fun _ => asc) (List.range n).reverse f i by rfl, h i hi]
  have hconst (l : List Nat) : boolLayers (fun _ => asc) l (fun _ => b) = fun _ => b := by
    induction l with
    | nil => rfl
    | cons o l ih =>
      change boolLayers (fun _ => asc) l (boolLayer (fun _ => asc) o (fun _ => b)) = _
      rw [show boolLayer (fun _ => asc) o (fun _ => b) = (fun _ => b) by
        funext j; simp [boolLayer]]
      exact ih
  rw [hconst]

theorem merge_ordered (n : Nat) (asc : Bool) (f : Nat → Bool)
    (hf : circle (2^n) f) : orderedBlock (2^n) asc (merge n asc f) := by
  induction n generalizing f with
  | zero =>
    intro i j hij hj
    simp at hj
    omega
  | succ n ih =>
    have hp : 0 < 2^n := Nat.two_pow_pos n
    have hf' : circle (2*2^n) f := by simpa [pow_succ, Nat.mul_comm] using hf
    obtain ⟨s,c,hc,hl,hu⟩ := circle_pair (2^n) hp f hf'
    let fL := fun i => f i && f (i+2^n)
    let fU := fun i => f i || f (i+2^n)
    have hL : circle (2^n) fL := ⟨s,c-2^n, by omega, hl⟩
    have hU : circle (2^n) fU := ⟨s,min c (2^n), min_le_right _ _, hu⟩
    have hlo : ∀ i, i < 2^n → merge (n+1) asc f i =
        merge n asc (if asc then fL else fU) i := by
      intro i hi
      rw [merge_succ_lo n asc f i hi]
      cases asc <;> rfl
    have hhi : ∀ i, i < 2^n → merge (n+1) asc f (i+2^n) =
        merge n asc (if asc then fU else fL) i := by
      intro i hi
      rw [merge_succ_hi n asc f i hi]
      cases asc <;> rfl
    have hcL : orderedBlock (2^n) asc (merge n asc (if asc then fL else fU)) :=
      ih _ (by cases asc <;> simp_all)
    have hcU : orderedBlock (2^n) asc (merge n asc (if asc then fU else fL)) :=
      ih _ (by cases asc <;> simp_all)
    have hsep :
        (∀ i, i<2^n → fL i = false) ∨ (∀ i, i<2^n → fU i = true) := by
      by_cases hh : c ≤ 2^n
      · left; intro i hi; exact (hl i hi).trans (by simp [Nat.sub_eq_zero_of_le hh])
      · right; intro i hi; exact (hu i hi).trans (by rw [min_eq_right (by omega)]; simp [Nat.mod_lt _ hp])
    intro i j hij hj
    rw [pow_succ] at hj
    by_cases hjl : j<2^n
    · have hil : i<2^n := hij.trans hjl
      rw [hlo i hil, hlo j hjl]
      exact hcL i j hij hjl
    · by_cases hil : i<2^n
      · have hjr : j-2^n < 2^n := by omega
        rw [hlo i hil, ← show j-2^n+2^n=j by omega, hhi _ hjr]
        rcases hsep with hL0 | hU1
        · have hconst := merge_const n asc false fL hL0
          cases asc <;> simp_all
        · have hconst := merge_const n asc true fU hU1
          cases asc <;> simp_all
      · have hir : i-2^n < 2^n := by omega
        have hjr : j-2^n < 2^n := by omega
        rw [← show i-2^n+2^n=i by omega, ← show j-2^n+2^n=j by omega,
            hhi _ hir, hhi _ hjr]
        exact hcU _ _ (by omega) hjr

theorem ordered_asc_repr (n : Nat) (f : Nat → Bool) (h : orderedBlock n true f) :
    ∃ a  ≤  n, ∀ i, i<n → f i = decide (a ≤ i) := by
  classical
  by_cases ex : ∃ a, a<n ∧ f a=true
  · let a := Nat.find ex
    have ha : a<n ∧ f a=true := Nat.find_spec ex
    refine ⟨a, ha.1.le, ?_⟩
    intro i hi
    by_cases hai : a ≤ i
    · simp only [hai, decide_true]
      rcases eq_or_lt_of_le hai with e | hil
      · exact e ▸ ha.2
      · exact h a i hil hi ha.2
    · have hn : f i ≠ true := fun he => hai (Nat.find_min' ex ⟨hi, he⟩)
      cases hf : f i <;> simp_all
  · refine ⟨n, le_rfl, ?_⟩
    intro i hi
    have hle : ¬ n ≤ i := by omega
    have hn : f i ≠ true := fun he => ex ⟨i,hi,he⟩
    cases hf : f i <;> simp_all

theorem ordered_desc_repr (n : Nat) (f : Nat → Bool) (h : orderedBlock n false f) :
    ∃ b  ≤  n, ∀ i, i<n → f i = decide (i<b) := by
  have ho : orderedBlock n true (fun i => !f i) := by
    intro i j hij hj
    simp only [if_true, Bool.not_eq_true']
    intro hi
    cases hjf : f j
    · rfl
    · have hf := h i j hij hj hjf
      simp_all
  obtain ⟨b,hb,hr⟩ := ordered_asc_repr n _ ho
  refine ⟨b,hb,?_⟩
  intro i hi
  have hh := hr i hi
  by_cases hl : i < b
  · have hle : ¬ b ≤ i := by omega
    simp [hle] at hh
    simp [hl,hh]
  · have hle : b ≤ i := by omega
    simp [hle] at hh
    simp [hl,hh]

theorem join_circle (n : Nat) (hn : 0<n) (f : Nat → Bool)
    (hL : orderedBlock n true f) (hU : orderedBlock n false (fun j => f (j+n))) :
    circle (2*n) f := by
  obtain ⟨a,ha,hLa⟩ := ordered_asc_repr n f hL
  obtain ⟨b,hb,hUb⟩ := ordered_desc_repr n _ hU
  refine ⟨2*n-a,n+b-a,by omega,?_⟩
  intro i hi
  by_cases hia : i<a
  · rw [Nat.mod_eq_of_lt (by omega)]
    have hin : i<n := by omega
    rw [hLa i hin]
    simp [show ¬ a ≤ i by omega, show ¬ i+(2*n-a)<n+b-a by omega]
  · have hmod : (i+(2*n-a))%(2*n) = i-a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    by_cases hin : i<n
    · rw [hLa i hin]
      simp [show a ≤ i by omega, show i-a<n+b-a by omega]
    · have hir : i-n<n := by omega
      have he := hUb (i-n) hir
      rw [show i-n+n=i by omega] at he
      rw [he]
      apply Bool.eq_iff_iff.mpr
      simp
      omega


theorem direction_block (n q i : Nat) (hi : i<2^n) :
    (!(q*2^n+i).testBit n) = (!q.testBit 0) := by
  rw [Nat.mul_comm q, Nat.testBit_two_pow_mul_add _ hi]
  simp

theorem network_succ (n : Nat) (f : Nat → Bool) :
    boolNetwork (n+1) f =
      boolLayers (fun j => !j.testBit (n+1)) (List.range (n+1)).reverse (boolNetwork n f) := by
  unfold boolNetwork boolLayers
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.range_succ]

theorem stage_block (n q : Nat) (f : Nat → Bool) (i : Nat) (hi : i<2^(n+1)) :
    boolNetwork (n+1) f (q*2^(n+1)+i) =
      merge (n+1) (!q.testBit 0) (fun j => boolNetwork n f (q*2^(n+1)+j)) i := by
  rw [network_succ]
  exact boolLayers_block _ _ q _ (by simp) _ _ (fun j hj => direction_block (n+1) q j hj) i hi

theorem boolNetwork_blocks (n : Nat) (f : Nat → Bool) :
    ∀ q, orderedBlock (2^n) (!q.testBit 0)
      (fun i => boolNetwork n f (q*2^n+i)) := by
  induction n with
  | zero =>
    intro q i j hij hj
    simp at hj
    omega
  | succ n ih =>
    intro q
    let g := fun i => boolNetwork n f (q*2^(n+1)+i)
    have hL : orderedBlock (2^n) true g := by
      have H := ih (2*q)
      have hb : (!(2*q).testBit 0) = true := by
        simp [Nat.testBit_eq_decide_div_mod_eq]
      rw [hb] at H
      convert H using 2 <;> simp [g, pow_succ] <;> ring
    have hU : orderedBlock (2^n) false (fun j => g (j+2^n)) := by
      have H := ih (2*q+1)
      have hb : (!(2*q+1).testBit 0) = false := by
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mod]
      rw [hb] at H
      convert H using 2 <;> simp [g,pow_succ] <;> ring
    have hc : circle (2^(n+1)) g := by
      simpa [pow_succ,Nat.mul_comm] using join_circle (2^n) (Nat.two_pow_pos n) g hL hU
    have H := merge_ordered (n+1) (!q.testBit 0) g hc
    intro i j hij hj
    have hi : i<2^(n+1) := hij.trans hj
    dsimp only
    rw [stage_block n q f i hi, stage_block n q f j hj]
    exact H i j hij hj

theorem boolNetwork_ordered (n : Nat) (f : Nat → Bool) :
    orderedBlock (2^n) true (boolNetwork n f) := by
  simpa using boolNetwork_blocks n f 0

theorem network_sorted (levels : Nat) (f : Nat → Access) :
    ∀ i j, i < j → j < 2^levels →
      key (network key levels f i) ≤ key (network key levels f j) := by
  apply sorted_from_threshold key levels f
  intro t
  exact boolNetwork_ordered levels (fun i => decide (t ≤ key (f i)))

theorem network_pairwise (levels : Nat) (f : Nat → Access) :
    (List.ofFn (fun i : Fin (2^levels) => network key levels f i.val)).Pairwise
      (fun x y => key x ≤ key y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [List.getElem_ofFn] using network_sorted key levels f i j hij (by simpa using hj)

/-- Exact accepted network, no substituted sorter. -/
theorem bitonic_correct (levels : Nat) (as : List Access) [OfNat Access 0]
    (h : as.length ≤ 2^levels) :
    let initial : Nat → Access := fun i => as[i]?.getD 0
    let sorted := (List.range levels).foldl (fun previous stage =>
      (List.range (stage+1)).reverse.foldl (fun layer offset i =>
        let partner := Nat.xor i (2^offset)
        let lo := layer (Nat.min i partner)
        let hi := layer (Nat.max i partner)
        let increasing := !Nat.testBit i (stage+1)
        let takeSmaller := decide (i < partner) == increasing
        if takeSmaller == decide (key lo ≤ key hi) then lo else hi)
        previous) initial
    let out := List.ofFn (fun i : Fin (2^levels) => sorted i.val)
    out.Perm (as ++ List.replicate (2^levels-as.length) 0) ∧
      out.Pairwise (fun x y => key x ≤ key y) := by
  exact ⟨network_padded_perm key levels as 0 h, network_pairwise key levels _⟩


end TraceBitonic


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


namespace TraceReplay
variable {A R V : Type*} [DecidableEq A] [Zero V]
variable (address : R → A) (before after : R → V)
def newMemory (m : A → V) (r : R) : A → V :=
  fun a => if a = address r then after r else m a

def Replay (m : A → V) : List R → Prop
  | [] => True
  | r :: rs => before r = m (address r) ∧ Replay (newMemory address after m r) rs

def Chain (a : V) : List R → Prop
  | [] => True
  | r :: rs => before r = a ∧ Chain (after r) rs

theorem replay_iff_chain (m : A → V) (rs : List R) :
  Replay address before after m rs ↔
    ∀ a, Chain before after (m a) (rs.filter (fun r => decide (address r = a))) := by
  induction rs generalizing m with
  | nil => simp [Replay, Chain]
  | cons r rs ih =>
    rw [Replay, ih]
    constructor
    · rintro ⟨hr, hs⟩ a
      by_cases ha : address r = a
      · subst a
        simpa [List.filter_cons, Chain, newMemory, hr] using hs (address r)
      · simpa [List.filter_cons, ha, newMemory, Ne.symm ha] using hs a
    · intro h
      have ha := h (address r)
      simp [List.filter_cons, Chain] at ha
      refine ⟨ha.1, fun a => ?_⟩
      by_cases he : address r = a
      · subst a
        simpa [newMemory] using ha.2
      · simpa [List.filter_cons, he, newMemory, Ne.symm he] using h a

theorem fold_memory_filter (m : A → V) (rs : List R) (a : A) :
    rs.foldl (newMemory address after) m a =
    (rs.filter (fun r => decide (address r = a))).foldl (fun _ r => after r) (m a) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih, List.filter_cons]
    by_cases h : address r = a
    · simp [h, newMemory]
    · simp [h, newMemory, Ne.symm h]

variable (time : R → Nat)

theorem filter_order_eq {rs ss : List R} (p : rs.Perm ss)
    (h : rs.Pairwise (fun x y => time x < time y))
    (hs : ∀ a, (ss.filter (fun r => decide (address r = a))).Pairwise
      (fun x y => time x ≤ time y)) (a : A) :
    rs.filter (fun r => decide (address r = a)) =
    ss.filter (fun r => decide (address r = a)) := by
  apply List.Perm.eq_of_pairwise (le := fun x y => time x ≤ time y)
  · intro x y hx hy hxy hyx
    have hx' := (List.mem_filter.mp hx).1
    have hy' := p.mem_iff.mpr (List.mem_filter.mp hy).1
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx'
    obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hy'
    have htime : time x = time y := Nat.le_antisymm hxy hyx
    have hij : i = j := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hh | hh
      · have hrel := List.pairwise_iff_getElem.mp h i j hi hj hh
        rw [hxi, hyj, htime] at hrel
        exact (Nat.lt_irrefl _) hrel
      · have hrel := List.pairwise_iff_getElem.mp h j i hj hi hh
        rw [hyj, hxi, htime] at hrel
        exact (Nat.lt_irrefl _) hrel
    subst j
    exact hxi.symm.trans hyj
  · exact (h.filter _).imp Nat.le_of_lt
  · exact hs a
  · exact p.filter _

theorem replay_perm (m : A → V) {rs ss : List R} (p : rs.Perm ss)
    (h : rs.Pairwise (fun x y => time x < time y))
    (hs : ∀ a, (ss.filter (fun r => decide (address r = a))).Pairwise
      (fun x y => time x ≤ time y)) :
    Replay address before after m rs ↔ Replay address before after m ss := by
  rw [replay_iff_chain, replay_iff_chain]
  constructor <;> intro hh a
  · rw [← filter_order_eq address time p h hs a]
    exact hh a
  · rw [filter_order_eq address time p h hs a]
    exact hh a

theorem memory_perm (m : A → V) {rs ss : List R} (p : rs.Perm ss)
    (h : rs.Pairwise (fun x y => time x < time y))
    (hs : ∀ a, (ss.filter (fun r => decide (address r = a))).Pairwise
      (fun x y => time x ≤ time y)) :
    rs.foldl (newMemory address after) m = ss.foldl (newMemory address after) m := by
  funext a
  rw [fold_memory_filter, fold_memory_filter, filter_order_eq address time p h hs a]
end TraceReplay

namespace TraceReplay
variable {A R V : Type*} [LinearOrder A] [Zero V]
variable (address : R → A) (before after : R → V)

def prevMem (p : Option R) (a : A) : V :=
  match p with
  | none => 0
  | some r => if address r = a then after r else 0

def Adjacent (p : Option R) : List R → Prop
  | [] => True
  | r :: rs => before r = prevMem address after p (address r) ∧
      Adjacent (some r) rs

theorem replay_iff_adjacent (p : Option R) (rs : List R) (m : A → V)
    (hs : rs.Pairwise (fun x y => address x ≤ address y))
    (hp : ∀ r ∈ rs, ∀ q ∈ p, address q ≤ address r)
    (hm : ∀ r ∈ rs, m (address r) = prevMem address after p (address r)) :
    Replay address before after m rs ↔ Adjacent address before after p rs := by
  induction rs generalizing p m with
  | nil => simp [Replay, Adjacent]
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hs with ⟨hr, htail⟩
    rw [Replay, Adjacent, hm r (by simp)]
    have hm' : ∀ t ∈ rs, newMemory address after m r (address t) =
        prevMem address after (some r) (address t) := by
      intro t ht
      by_cases he : address r = address t
      · simp only [newMemory, prevMem, he, if_pos]
      · have hlt := lt_of_le_of_ne (hr t ht) he
        have hh := hm t (by simp [ht])
        cases p with
        | none => simpa [newMemory, prevMem, he, Ne.symm he] using hh
        | some q =>
          have hqr := hp r (by simp) q (by simp)
          have hqt : address q ≠ address t := ne_of_lt (lt_of_le_of_lt hqr hlt)
          simpa [newMemory, prevMem, he, Ne.symm he, hqt] using hh
    rw [ih (some r) (newMemory address after m r) htail (by simpa using hr) hm']

theorem replay_zero_iff_adjacent (rs : List R)
    (hs : rs.Pairwise (fun x y => address x ≤ address y)) :
    Replay address before after (fun _ => 0) rs ↔ Adjacent address before after none rs := by
  exact replay_iff_adjacent address before after none rs _ hs (by simp) (by simp [prevMem])

theorem adjacent_iff_indexed (p : Option R) (rs : List R) :
    Adjacent address before after p rs ↔
      ∀ i (hi : i < rs.length), before rs[i] =
        prevMem address after (if i = 0 then p else rs[i-1]?) (address rs[i]) := by
  induction rs generalizing p with
  | nil => simp [Adjacent]
  | cons r rs ih =>
    simp only [Adjacent]
    rw [ih]
    constructor
    · rintro ⟨hr, hs⟩ i hi
      cases i with
      | zero => simpa using hr
      | succ i =>
        have hi' : i < rs.length := by simpa using hi
        cases i with
        | zero => simpa using hs 0 hi'
        | succ i => simpa [Nat.succ_sub_one] using hs (i+1) hi'
    · intro hs
      refine ⟨by exact hs 0 (by simp), ?_⟩
      intro i hi
      have hi' : i+1 < (r::rs).length := by simpa using hi
      cases i with
      | zero => simpa using hs 1 hi'
      | succ i => simpa [Nat.succ_sub_one] using hs (i+2) hi'

end TraceReplay

namespace TraceReplay
variable {R : Type*} (present : R → Bool)

theorem filter_prefix {rs : List R}
    (h : rs.Pairwise (fun a b => present b = true → present a = true)) :
    rs = rs.filter present ++ rs.filter (fun r => !present r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases List.pairwise_cons.mp h with ⟨hr, hs⟩
    have hh := ih hs
    cases hp : present r with
    | true =>
      simp only [List.filter_cons, hp, if_pos, Bool.not_true, Bool.false_eq_true,
        if_false, List.cons_append]
      exact congrArg (List.cons r) hh
    | false =>
      have hnone : rs.filter present = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha pa
        exact Bool.false_ne_true (hp.symm.trans (hr a ha pa))
      simp [List.filter_cons, hp, hnone]
      simpa [hnone] using hh

variable (addr time : R → Nat) (B : Nat)

def packedKey (r : R) : Nat := ((if present r then 0 else 1) * B + addr r) * B + time r

theorem key_block (x y : R) (hB : 0 < B)
    (hx : addr x < B) (htx : time x < B) (hy : addr y < B) (hty : time y < B)
    (hkey : packedKey present addr time B x ≤ packedKey present addr time B y) :
    (present y = true → present x = true) ∧
    (present x = true → present y = true →
      addr x ≤ addr y ∧ (addr x = addr y → time x ≤ time y)) := by
  have aux : ((if present x then 0 else 1) * B + addr x) ≤
      ((if present y then 0 else 1) * B + addr y) := by
    by_contra h
    have h' : ((if present y then 0 else 1) * B + addr y) + 1 ≤
        ((if present x then 0 else 1) * B + addr x) := by omega
    have hm := Nat.mul_le_mul_right B h'
    unfold packedKey at hkey
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  cases hp : present x <;> cases hq : present y <;>
    simp [hp, hq] at aux ⊢
  · omega
  · refine ⟨aux, ?_⟩
    intro he
    unfold packedKey at hkey
    simp [hp, hq, he] at hkey
    omega

theorem present_prefix {rs : List R}
    (hB : 0 < B) (hb : ∀ r, addr r < B ∧ time r < B)
    (h : rs.Pairwise (fun a b => packedKey present addr time B a ≤ packedKey present addr time B b)) :
    rs = rs.filter present ++ rs.filter (fun r => !present r) := by
  apply filter_prefix present
  apply h.imp
  intro x y hxy
  exact (key_block present addr time B x y hB (hb x).1 (hb x).2 (hb y).1 (hb y).2 hxy).1

theorem filtered_key_address {rs : List R}
    (hB : 0 < B) (hb : ∀ r, addr r < B ∧ time r < B)
    (h : rs.Pairwise (fun a b => packedKey present addr time B a ≤ packedKey present addr time B b)) :
    (rs.filter present).Pairwise (fun x y => addr x ≤ addr y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hh := List.pairwise_iff_getElem.mp (h.filter present) i j hi hj hij
  exact ((key_block present addr time B _ _ hB (hb _).1 (hb _).2 (hb _).1 (hb _).2 hh).2
    (List.getElem_filter hi) (List.getElem_filter hj)).1

theorem filtered_key_time {rs : List R}
    (hB : 0 < B) (hb : ∀ r, addr r < B ∧ time r < B)
    (h : rs.Pairwise (fun a b => packedKey present addr time B a ≤ packedKey present addr time B b)) (a : Nat) :
    ((rs.filter present).filter (fun r => decide (addr r = a))).Pairwise (fun x y => time x ≤ time y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  let q := (rs.filter present).filter (fun r => decide (addr r = a))
  let x := q[i]
  let y := q[j]
  have hxy := List.pairwise_iff_getElem.mp ((h.filter present).filter (fun r => decide (addr r = a))) i j hi hj hij
  have hxmem : x ∈ q := List.getElem_mem hi
  have hymem : y ∈ q := List.getElem_mem hj
  have hx := List.mem_filter.mp (List.mem_filter.mp hxmem).1
  have hy := List.mem_filter.mp (List.mem_filter.mp hymem).1
  have hxa : addr x = a := of_decide_eq_true (List.mem_filter.mp hxmem).2
  have hya : addr y = a := of_decide_eq_true (List.mem_filter.mp hymem).2
  exact ((key_block present addr time B x y hB (hb x).1 (hb x).2 (hb y).1 (hb y).2 hxy).2 hx.2 hy.2).2 (hxa.trans hya.symm)

theorem timestamp_index_strict (rs : List R)
    (h : ∀ pair ∈ rs.zipIdx, time pair.1 = pair.2) :
    rs.Pairwise (fun x y => time x < time y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' := h (rs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  have hj' := h (rs[j], j) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
  change time rs[i] = i at hi'
  change time rs[j] = j at hj'
  simpa only [hi', hj'] using hij
end TraceReplay

namespace TraceReplay
variable {R V : Type*} [Zero V]
variable (present : R → Bool) (addr : R → Nat) (before after : R → V) (absent : R)

def sortedCheck (rs : List R) : Prop :=
  ∀ pair ∈ rs.zipIdx,
    let (cur,i) := pair
    let prev := if i = 0 then absent else (rs[i-1]?).getD absent
    present cur = true →
      before cur = (if present prev && present cur && decide (addr prev = addr cur) then after prev else 0)

theorem sortedCheck_iff_indexed (rs : List R) :
    sortedCheck present addr before after absent rs ↔
      ∀ i (hi : i < rs.length), present rs[i] = true →
        let prev := if i = 0 then absent else (rs[i-1]?).getD absent
        before rs[i] = (if present prev && present rs[i] && decide (addr prev = addr rs[i]) then after prev else 0) := by
  constructor
  · intro h i hi
    exact h (rs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  · intro h ⟨cur,i⟩ hm
    obtain ⟨h0, hi, he⟩ := List.mem_zipIdx hm
    simp at hi he
    simpa only [he] using h i hi

theorem sortedCheck_append {rs ss : List R}
    (ha : present absent = false)
    (hr : ∀ r ∈ rs, present r = true)
    (hs : ∀ s ∈ ss, present s = false) :
    sortedCheck present addr before after absent (rs ++ ss) ↔
      Adjacent addr before after none rs := by
  rw [sortedCheck_iff_indexed, adjacent_iff_indexed]
  have localEq : ∀ i (hi : i < rs.length) (his : i < (rs ++ ss).length),
      let prev := if i = 0 then absent else ((rs++ss)[i-1]?).getD absent
      (if present prev && present (getElem (rs ++ ss) i his) &&
        decide (addr prev = addr (getElem (rs ++ ss) i his)) then after prev else 0) =
      prevMem addr after (if i = 0 then none else rs[i-1]?) (addr rs[i]) := by
    intro i hi his
    simp only [List.getElem_append_left hi]
    by_cases hz : i = 0
    · simp [hz, prevMem, ha]
    · have hi' : i-1 < rs.length := by omega
      rw [if_neg hz, if_neg hz, List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      simp [prevMem, hr _ (List.getElem_mem hi'), hr _ (List.getElem_mem hi)]
  constructor
  · intro h i hi
    have hh := h i (by simp; omega) (by
      rw [List.getElem_append_left hi]; exact hr _ (List.getElem_mem hi))
    dsimp only at hh
    rw [localEq i hi (by simp; omega)] at hh
    simpa only [List.getElem_append_left hi] using hh
  · intro h i hi hp
    by_cases hir : i < rs.length
    · dsimp only
      rw [localEq i hir hi]
      simpa only [List.getElem_append_left hir] using h i hir
    · have hh := List.getElem_append_right (as := rs) (bs := ss) (i := i) (Nat.le_of_not_gt hir) (h₂ := hi)
      rw [hh] at hp
      have hlt : i-rs.length < ss.length := by simp at hi; omega
      have hn := hs (ss[i-rs.length]) (List.getElem_mem hlt)
      rw [hn] at hp
      contradiction

variable (time : R → Nat) (B : Nat)
theorem checked_memory_replay (rs sorted : List R)
    (ha : present absent = false)
    (hB : 0 < B) (hb : ∀ r, addr r < B ∧ time r < B)
    (p : rs.Perm sorted)
    (hclock : ∀ pair ∈ (rs.filter present).zipIdx, time pair.1 = pair.2)
    (hkey : sorted.Pairwise (fun a b => packedKey present addr time B a ≤ packedKey present addr time B b)) :
    sortedCheck present addr before after absent sorted ↔
      Replay addr before after (fun _ => 0) (rs.filter present) := by
  have heq := present_prefix present addr time B hB hb hkey
  conv_lhs => rw [heq]
  rw [sortedCheck_append present addr before after absent ha
    (fun _ h => (List.mem_filter.mp h).2) (by
       intro x h
       have hh := (List.mem_filter.mp h).2
       cases hp : present x <;> simp [hp] at hh ⊢)]
  rw [← replay_zero_iff_adjacent addr before after _
       (filtered_key_address present addr time B hB hb hkey)]
  exact (replay_perm addr before after time _ (p.filter present)
    (timestamp_index_strict time _ hclock)
    (filtered_key_time present addr time B hB hb hkey)).symm

theorem checked_memory_values (rs sorted : List R)
    (hB : 0 < B) (hb : ∀ r, addr r < B ∧ time r < B)
    (p : rs.Perm sorted)
    (hclock : ∀ pair ∈ (rs.filter present).zipIdx, time pair.1 = pair.2)
    (hkey : sorted.Pairwise (fun a b => packedKey present addr time B a ≤ packedKey present addr time B b)) :
    (rs.filter present).foldl (newMemory addr after) (fun _ => 0) =
      (sorted.filter present).foldl (newMemory addr after) (fun _ => 0) := by
  exact memory_perm addr after time _ (p.filter present)
    (timestamp_index_strict time _ hclock)
    (filtered_key_time present addr time B hB hb hkey)
end TraceReplay

namespace TracePack

theorem slice_bit_eq {n s k : Nat} {a b : BitVec n}
    (h : a.extractLsb' s k = b.extractLsb' s k)
    {i : Nat} (hs : s ≤ i) (hi : i < s + k) :
    a.getLsbD i = b.getLsbD i := by
  have h' := congrArg (fun x : BitVec k => x.getLsbD (i-s)) h
  have hk : i-s < k := by omega
  have hs' : s + (i-s) = i := by omega
  simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, hs'] using h'

theorem access_ext (w : Nat) {a b : BitVec (2+4*w)}
    (hp : a.getLsbD 0 = b.getLsbD 0) (hw : a.getLsbD 1 = b.getLsbD 1)
    (ha : a.extractLsb' 2 w = b.extractLsb' 2 w)
    (ht : a.extractLsb' (2+w) w = b.extractLsb' (2+w) w)
    (hb : a.extractLsb' (2+2*w) w = b.extractLsb' (2+2*w) w)
    (hf : a.extractLsb' (2+3*w) w = b.extractLsb' (2+3*w) w) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · simpa [h0] using hp
  by_cases h1 : i = 1
  · simpa [h1] using hw
  by_cases h2 : i < 2+w
  · exact slice_bit_eq ha (by omega) h2
  by_cases h3 : i < 2+2*w
  · exact slice_bit_eq ht (by omega) (by omega)
  by_cases h4 : i < 2+3*w
  · exact slice_bit_eq hb (by omega) (by omega)
  · exact slice_bit_eq hf (by omega) (by omega)

theorem row_ext (w stateWidth slots : Nat)
    {a b : BitVec (4 + 2*w + 2*stateWidth + slots*(2+4*w))}
    (ha : a.getLsbD 0 = b.getLsbD 0)
    (hg : a.getLsbD 1 = b.getLsbD 1)
    (hguess : a.extractLsb' 2 w = b.extractLsb' 2 w)
    (hsin : a.getLsbD (2+w) = b.getLsbD (2+w))
    (hsout : a.getLsbD (3+w) = b.getLsbD (3+w))
    (hc : a.extractLsb' (4+w) w = b.extractLsb' (4+w) w)
    (hentry : a.extractLsb' (4+2*w) stateWidth = b.extractLsb' (4+2*w) stateWidth)
    (hexit : a.extractLsb' (4+2*w+stateWidth) stateWidth = b.extractLsb' (4+2*w+stateWidth) stateWidth)
    (hr : ∀ j : Fin slots, a.extractLsb' (4+2*w+2*stateWidth+j.val*(2+4*w)) (2+4*w) =
      b.extractLsb' (4+2*w+2*stateWidth+j.val*(2+4*w)) (2+4*w)) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · simpa [h0] using ha
  by_cases h1 : i = 1
  · simpa [h1] using hg
  by_cases h2 : i < 2+w
  · exact slice_bit_eq hguess (by omega) h2
  by_cases h3 : i = 2+w
  · simpa [h3] using hsin
  by_cases h4 : i = 3+w
  · simpa [h4] using hsout
  by_cases h5 : i < 4+2*w
  · exact slice_bit_eq hc (by omega) (by omega)
  by_cases h6 : i < 4+2*w+stateWidth
  · exact slice_bit_eq hentry (by omega) (by omega)
  by_cases h7 : i < 4+2*w+2*stateWidth
  · exact slice_bit_eq hexit (by omega) (by omega)
  let base := 4+2*w+2*stateWidth
  let stride := 2+4*w
  let j := (i-base)/stride
  have hstride : 0 < stride := by dsimp [stride]; omega
  have hi' : i-base < slots*stride := by dsimp [base,stride]; omega
  have hj : j < slots := by
    dsimp [j]
    apply (Nat.div_lt_iff_lt_mul hstride).2
    simpa [Nat.mul_comm] using hi'
  have hd := Nat.mod_add_div (i-base) stride
  have hm := Nat.mod_lt (i-base) hstride
  have ht : i-base = j*stride + (i-base)%stride := by
    simpa [Nat.add_comm, Nat.mul_comm, j] using hd.symm
  apply slice_bit_eq (hr ⟨j,hj⟩)
  · change base+j*stride ≤ i
    omega
  · change i < base+j*stride+stride
    omega
end TracePack

namespace TracePack

def packBits (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem packBits_get (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (packBits f).getLsbD i = f ⟨i, hi⟩ := by
  rw [packBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

theorem packBits_slice (f : Fin n → Bool) (s k : Nat) (hs : s+k ≤ n)
    (b : BitVec k)
    (h : ∀ i : Fin k, f ⟨s+i.val, by omega⟩ = b.getLsbD i.val) :
    (packBits f).extractLsb' s k = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [packBits_get f (s+i) (by omega)]
  exact h ⟨i,hi⟩

def packAccess (w : Nat) (p wr : Bool) (a t b c : BitVec w) : BitVec (2+4*w) :=
  packBits (fun i =>
    if i.val = 0 then p else if i.val = 1 then wr else
    if i.val < 2+w then a.getLsbD (i.val-2) else
    if i.val < 2+2*w then t.getLsbD (i.val-(2+w)) else
    if i.val < 2+3*w then b.getLsbD (i.val-(2+2*w)) else c.getLsbD (i.val-(2+3*w)))

theorem packAccess_spec (w : Nat) (p wr : Bool) (a t b c : BitVec w) :
    let z := packAccess w p wr a t b c
    z.getLsbD 0 = p ∧ z.getLsbD 1 = wr ∧
    z.extractLsb' 2 w = a ∧ z.extractLsb' (2+w) w = t ∧
    z.extractLsb' (2+2*w) w = b ∧ z.extractLsb' (2+3*w) w = c := by
  dsimp [packAccess]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [packBits_get _ 0 (by omega)]
    simp
  · rw [packBits_get _ 1 (by omega)]
    simp
  all_goals apply packBits_slice _ _ _ (by omega); intro i
            have hi := i.isLt
            simp only [Fin.val_mk]
            split <;> try omega
            split <;> try omega
            split <;> try omega
            all_goals try split <;> try omega
            all_goals try split <;> try omega
            all_goals congr 1 <;> omega

end TracePack
namespace TracePack
def packRow (w sw slots : Nat) (active guesses : Bool) (guess : BitVec w)
    (sin sout : Bool) (clock : BitVec w) (entry exit : BitVec sw)
    (rec : Nat → BitVec (2+4*w)) : BitVec (4+2*w+2*sw+slots*(2+4*w)) :=
  packBits (fun i =>
    if i.val = 0 then active else if i.val = 1 then guesses else
    if i.val < 2+w then guess.getLsbD (i.val-2) else
    if i.val = 2+w then sin else if i.val = 3+w then sout else
    if i.val < 4+2*w then clock.getLsbD (i.val-(4+w)) else
    if i.val < 4+2*w+sw then entry.getLsbD (i.val-(4+2*w)) else
    if i.val < 4+2*w+2*sw then exit.getLsbD (i.val-(4+2*w+sw)) else
      (rec ((i.val-(4+2*w+2*sw))/(2+4*w))).getLsbD ((i.val-(4+2*w+2*sw))%(2+4*w)))

theorem packRow_spec (w sw slots : Nat) (active guesses : Bool) (guess : BitVec w)
    (sin sout : Bool) (clock : BitVec w) (entry exit : BitVec sw)
    (rec : Nat → BitVec (2+4*w)) :
    let z := packRow w sw slots active guesses guess sin sout clock entry exit rec
    z.getLsbD 0 = active ∧ z.getLsbD 1 = guesses ∧
    z.extractLsb' 2 w = guess ∧ z.getLsbD (2+w) = sin ∧ z.getLsbD (3+w) = sout ∧
    z.extractLsb' (4+w) w = clock ∧
    z.extractLsb' (4+2*w) sw = entry ∧ z.extractLsb' (4+2*w+sw) sw = exit ∧
    (∀ j : Fin slots, z.extractLsb' (4+2*w+2*sw+j.val*(2+4*w)) (2+4*w) = rec j.val) := by
  dsimp [packRow]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [packBits_get _ 0 (by omega)]
    simp
  · rw [packBits_get _ 1 (by omega)]
    simp
  · apply packBits_slice _ _ _ (by omega)
    intro i
    have hi := i.isLt
    simp [show ¬ 2+i.val=0 by omega, show ¬ 2+i.val=1 by omega, show 2+i.val<2+w by omega]
  · rw [packBits_get _ (2+w) (by omega)]
    simp [show ¬ 2+w=0 by omega, show ¬ 2+w=1 by omega]
  · rw [packBits_get _ (3+w) (by omega)]
    simp [show ¬ 3+w=0 by omega, show ¬ 3+w=1 by omega, show ¬ 3+w<2+w by omega, show ¬ 3+w=2+w by omega]
  · apply packBits_slice _ _ _ (by omega)
    intro i
    have hi := i.isLt
    simp [show ¬ 4+w+i.val=0 by omega, show ¬ 4+w+i.val=1 by omega,
      show ¬ 4+w+i.val<2+w by omega, show ¬ 4+w+i.val=2+w by omega,
      show ¬ 4+w+i.val=3+w by omega, show 4+w+i.val<4+2*w by omega,
      show 4+w+i.val-(4+w)=i.val by omega]
  · apply packBits_slice _ _ _ (by omega)
    intro i
    have hi := i.isLt
    simp [show ¬ 4+2*w+i.val=0 by omega, show ¬ 4+2*w+i.val=1 by omega,
      show ¬ 4+2*w+i.val<2+w by omega, show ¬ 4+2*w+i.val=2+w by omega,
      show ¬ 4+2*w+i.val=3+w by omega, show ¬ 4+2*w+i.val<4+2*w by omega,
      show 4+2*w+i.val<4+2*w+sw by omega,
      show 4+2*w+i.val-(4+2*w)=i.val by omega]
  · apply packBits_slice _ _ _ (by omega)
    intro i
    have hi := i.isLt
    simp [show ¬ 4+2*w+sw+i.val=0 by omega, show ¬ 4+2*w+sw+i.val=1 by omega,
      show ¬ 4+2*w+sw+i.val<2+w by omega, show ¬ 4+2*w+sw+i.val=2+w by omega,
      show ¬ 4+2*w+sw+i.val=3+w by omega, show ¬ 4+2*w+sw+i.val<4+2*w by omega,
      show ¬ 4+2*w+sw+i.val<4+2*w+sw by omega,
      show 4+2*w+sw+i.val<4+2*w+2*sw by omega,
      show 4+2*w+sw+i.val-(4+2*w+sw)=i.val by omega]
  · intro j
    have hj := j.isLt
    have hmul := Nat.mul_le_mul_right (2+4*w) (show j.val+1 ≤ slots by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    apply packBits_slice _ _ _ (by omega)
    intro i
    have h0 : 0 < 2+4*w := by omega
    have hi := i.isLt
    let pos := 4+2*w+2*sw+j.val*(2+4*w)+i.val
    have hp : pos-(4+2*w+2*sw) = j.val*(2+4*w)+i.val := by dsimp [pos]; omega
    have hdiv : (pos-(4+2*w+2*sw))/(2+4*w) = j.val := by
      rw [hp, Nat.mul_comm j.val, Nat.mul_add_div h0, Nat.div_eq_of_lt hi, Nat.add_zero]
    have hmod : (pos-(4+2*w+2*sw))%(2+4*w) = i.val := by
      rw [hp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    change (if pos=0 then active else if pos=1 then guesses else
      if pos<2+w then guess.getLsbD (pos-2) else
      if pos=2+w then sin else if pos=3+w then sout else
      if pos<4+2*w then clock.getLsbD (pos-(4+w)) else
      if pos<4+2*w+sw then entry.getLsbD (pos-(4+2*w)) else
      if pos<4+2*w+2*sw then exit.getLsbD (pos-(4+2*w+sw)) else
      (rec ((pos-(4+2*w+2*sw))/(2+4*w))).getLsbD ((pos-(4+2*w+2*sw))%(2+4*w))) =
      (rec j.val).getLsbD i.val
    have hpos : 4+2*w+2*sw ≤ pos := by dsimp [pos]; omega
    simp [show ¬pos=0 by omega, show ¬pos=1 by omega, show ¬pos<2+w by omega,
      show ¬pos=2+w by omega, show ¬pos=3+w by omega, show ¬pos<4+2*w by omega,
      show ¬pos<4+2*w+sw by omega, show ¬pos<4+2*w+2*sw by omega, hdiv, hmod]
end TracePack

namespace TraceRun
variable {Word Expr Assignment Configuration : Type*} [Zero Word]
abbrev Event (Word : Type*) := Word × Word × Option Word
abbrev StepLabel (Assignment Expr : Type*) :=
  Sum Assignment (Sum Expr (Sum Expr (Option (Expr × Expr))))
def StepArity (l : StepLabel Assignment Expr) : Type :=
  match l with
  | .inl _ => Fin 0
  | .inr (.inl _) => Bool
  | .inr (.inr _) => Unit

def run (slots : Nat) (choice : Option Word)
    (evaluate : List Word → Expr → Word × Bool)
    (assign : List Word → Assignment → Configuration)
    (readOld : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr))) :
    List Word → List (Event Word) → Bool → Option (Configuration × List (Event Word)) :=
  WType.elim _ (fun ⟨label,next⟩ replies events usedGuess =>
    let readExpr := evaluate replies
    let access (child : List Word → List (Event Word) → Bool → Option (Configuration × List (Event Word)))
        (address : Word) (written : Option Word) :=
      if events.length < slots then
        let old := readOld events address
        let response := if written.isSome then (0 : Word) else old
        child (replies ++ [response]) (events ++ [(address, old, written)]) usedGuess
      else none
    match label with
    | .inl a => if usedGuess = choice.isSome then some (assign replies a,events) else none
    | .inr (.inl guard) => next (readExpr guard).2 replies events usedGuess
    | .inr (.inr (.inl address)) => access (next ()) (readExpr address).1 none
    | .inr (.inr (.inr (.some (address,word)))) => access (next ()) (readExpr address).1 (some (readExpr word).1)
    | .inr (.inr (.inr .none)) =>
      match usedGuess, choice with
      | false, some word => next () (replies ++ [word]) events true
      | _, _ => none) processor

def Good (r : List (Event Word) → Word → Word) (es : List (Event Word)) : Prop :=
  ∀ i (hi : i < es.length), r (es.take i) es[i].1 = es[i].2.1

theorem good_append {readOld : List (Event Word) → Word → Word}
    {es : List (Event Word)} (h : Good readOld es) (a : Word) (wr : Option Word) :
    Good readOld (es ++ [(a,readOld es a,wr)]) := by
  intro i hi
  by_cases hs : i < es.length
  · rw [List.getElem_append_left hs, List.take_append_of_le_length (Nat.le_of_lt hs)]
    exact h i hs
  · have hi' : i = es.length := by simp at hi; omega
    subst i
    simp

theorem run_sound (slots : Nat) (choice : Option Word)
    (evaluate : List Word → Expr → Word × Bool)
    (assign : List Word → Assignment → Configuration)
    (readOld : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr)))
    (replies : List Word) (events : List (Event Word)) (usedGuess : Bool)
    (exit : Configuration) (out : List (Event Word))
    (hlen : events.length ≤ slots) (hgood : Good readOld events)
    (hr : run slots choice evaluate assign readOld processor replies events usedGuess = some (exit,out)) :
    events <+: out ∧ out.length ≤ slots ∧ Good readOld out := by
  induction processor generalizing replies events usedGuess with
  | mk label next ih =>
    cases label with
    | inl a =>
      simp [run, WType.elim] at hr
      obtain ⟨_, _, rfl⟩ := hr
      exact ⟨⟨[], by simp⟩, hlen, hgood⟩
    | inr label =>
      cases label with
      | inl guard =>
        exact ih (evaluate replies guard).2 replies events usedGuess hlen hgood hr
      | inr label =>
        cases label with
        | inl address =>
          simp only [run, WType.elim] at hr
          split at hr
          · rename_i hv
            let a := (evaluate replies address).1
            have hh := ih () (replies ++ [readOld events a])
                (events ++ [(a,readOld events a,none)]) usedGuess (by simp; omega)
                (good_append hgood a none) hr
            exact ⟨(List.prefix_append _ _).trans hh.1, hh.2⟩
          · contradiction
        | inr label =>
          cases label with
          | none =>
            cases usedGuess <;> cases choice <;> simp [run, WType.elim] at hr
            exact ih () _ _ _ hlen hgood hr
          | some aw =>
            simp only [run, WType.elim] at hr
            split at hr
            · rename_i hv
              let a := (evaluate replies aw.1).1
              let wr := some (evaluate replies aw.2).1
              have hh := ih () (replies ++ [0]) (events ++ [(a,readOld events a,wr)])
                usedGuess (by simp; omega) (good_append hgood a wr) hr
              exact ⟨(List.prefix_append _ _).trans hh.1, hh.2⟩
            · contradiction

end TraceRun

namespace TraceRun
variable {Word Expr Assignment Configuration : Type*} [Zero Word]

theorem good_prefix_read {r : List (Event Word) → Word → Word}
    {es out : List (Event Word)} {a old : Word} {wr : Option Word}
    (h : es ++ [(a,old,wr)] <+: out) (hg : Good r out) :
    r es a = old := by
  obtain ⟨tail, rfl⟩ := h
  have hi : es.length < ((es ++ [(a,old,wr)]) ++ tail).length := by simp
  have hh := hg es.length hi
  simp only [List.append_assoc] at hh
  simpa [List.take_append_of_le_length, List.getElem_append_right] using hh

theorem run_transfer (slots : Nat) (choice : Option Word)
    (evaluate : List Word → Expr → Word × Bool)
    (assign : List Word → Assignment → Configuration)
    (r₁ r₂ : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr)))
    (replies : List Word) (events : List (Event Word)) (usedGuess : Bool)
    (exit : Configuration) (out : List (Event Word))
    (hlen : events.length ≤ slots) (hgood : Good r₁ events)
    (hr : run slots choice evaluate assign r₁ processor replies events usedGuess = some (exit,out))
    (hgood₂ : Good r₂ out) :
    run slots choice evaluate assign r₂ processor replies events usedGuess = some (exit,out) := by
  induction processor generalizing replies events usedGuess with
  | mk label next ih =>
    cases label with
    | inl a => exact hr
    | inr label =>
      cases label with
      | inl guard =>
        exact ih (evaluate replies guard).2 replies events usedGuess hlen hgood hr
      | inr label =>
        cases label with
        | inl address =>
          simp only [run, WType.elim] at hr ⊢
          split at hr
          · rename_i hv
            rw [if_pos hv]
            let a := (evaluate replies address).1
            have hg := good_append hgood a none
            have hlen' : (events ++ [(a,r₁ events a,none)]).length ≤ slots := by simp; omega
            have hp := (run_sound slots choice evaluate assign r₁ (next ())
              (replies ++ [r₁ events a]) _ usedGuess exit out hlen' hg hr).1
            have hread := good_prefix_read hp hgood₂
            change run slots choice evaluate assign r₂ (next ())
              (replies ++ [r₂ events a]) (events ++ [(a,r₂ events a,none)]) usedGuess = _
            rw [hread]
            exact ih () _ _ _ hlen' hg hr
          · contradiction
        | inr label =>
          cases label with
          | none =>
            cases usedGuess <;> cases choice <;> simp [run, WType.elim] at hr ⊢
            exact ih () _ _ _ hlen hgood hr
          | some aw =>
            simp only [run, WType.elim] at hr ⊢
            split at hr
            · rename_i hv
              rw [if_pos hv]
              let a := (evaluate replies aw.1).1
              let wr := some (evaluate replies aw.2).1
              have hg := good_append hgood a wr
              have hlen' : (events ++ [(a,r₁ events a,wr)]).length ≤ slots := by simp; omega
              have hp := (run_sound slots choice evaluate assign r₁ (next ())
                (replies ++ [0]) _ usedGuess exit out hlen' hg hr).1
              have hread := good_prefix_read hp hgood₂
              change run slots choice evaluate assign r₂ (next ())
                (replies ++ [0]) (events ++ [(a,r₂ events a,wr)]) usedGuess = _
              rw [hread]
              exact ih () _ _ _ hlen' hg hr
            · contradiction
end TraceRun

namespace TraceRun
variable {Word Expr Assignment Configuration : Type*} [Zero Word]

def runFull (slots : Nat) (choice : Option Word)
    (evaluate : Word → List Word → Expr → Word × Bool)
    (assign : Word → List Word → Assignment → Configuration)
    (halted : Bool) (pc : Word)
    (readOld : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr))) :
    Option (Configuration × List (Event Word)) :=
  let instruction := readOld [] pc
  if halted then none
  else run slots choice (evaluate instruction) (assign instruction) readOld processor
      [] [(pc,instruction,none)] false

theorem good_single (r : List (Event Word) → Word → Word) (pc : Word) :
    Good r [(pc,r [] pc,none)] := by
  simpa using (good_append (es := []) (by simp [Good]) pc (none : Option Word))

theorem runFull_sound (slots : Nat) (hs : 0 < slots) (choice : Option Word)
    (evaluate : Word → List Word → Expr → Word × Bool)
    (assign : Word → List Word → Assignment → Configuration)
    (halted : Bool) (pc : Word)
    (readOld : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr)))
    (exit : Configuration) (out : List (Event Word))
    (hr : runFull slots choice evaluate assign halted pc readOld processor = some (exit,out)) :
    [(pc,readOld [] pc,none)] <+: out ∧ out.length ≤ slots ∧ Good readOld out := by
  unfold runFull at hr
  split at hr
  · contradiction
  · exact run_sound slots choice _ _ readOld processor [] _ false exit out (by simp; omega)
      (good_single readOld pc) hr

theorem runFull_transfer (slots : Nat) (hs : 0 < slots) (choice : Option Word)
    (evaluate : Word → List Word → Expr → Word × Bool)
    (assign : Word → List Word → Assignment → Configuration)
    (halted : Bool) (pc : Word)
    (r₁ r₂ : List (Event Word) → Word → Word)
    (processor : WType (StepArity (Assignment := Assignment) (Expr := Expr)))
    (exit : Configuration) (out : List (Event Word))
    (hr : runFull slots choice evaluate assign halted pc r₁ processor = some (exit,out))
    (hg : Good r₂ out) :
    runFull slots choice evaluate assign halted pc r₂ processor = some (exit,out) := by
  have hp := (runFull_sound slots hs choice evaluate assign halted pc r₁ processor exit out hr).1
  have he := good_prefix_read (es := []) (show [] ++ [(pc,r₁ [] pc,none)] <+: out by simpa using hp) hg
  unfold runFull at hr ⊢
  dsimp only
  dsimp only at hr
  rw [he]
  by_cases hhalt : halted = true
  · simp [hhalt] at hr
  · simp only [hhalt, if_false] at hr ⊢
    exact run_transfer slots choice _ _ r₁ r₂ processor [] _ false exit out
      (by simp; omega) (good_single r₁ pc) hr hg

end TraceRun


namespace TraceRun
variable {Word : Type*} [Zero Word] [DecidableEq Word]
def writeEvent (m : Word → Word) (e : Event Word) (a : Word) : Word :=
  if a = e.1 then e.2.2.getD (m a) else m a

def old (e : Event Word) := e.2.1
def new (e : Event Word) := e.2.2.getD e.2.1

theorem replay_event_update (m : Word → Word) (e : Event Word)
    (h : e.2.1 = m e.1) :
    TraceReplay.newMemory Prod.fst new m e = writeEvent m e := by
  funext a
  by_cases he : a = e.1
  · subst a
    simp [TraceReplay.newMemory, writeEvent, new, h]
  · simp [TraceReplay.newMemory, writeEvent, he]

theorem good_fold_cons (m : Word → Word) (e : Event Word) (es : List (Event Word)) :
    Good (fun prior a => prior.foldl writeEvent m a) (e :: es) ↔
      e.2.1 = m e.1 ∧ Good (fun prior a => prior.foldl writeEvent (writeEvent m e) a) es := by
  constructor
  · intro h
    have hf := (h 0 (by simp)).symm
    refine ⟨hf, ?_⟩
    intro i hi
    have hh := h (i+1) (by simpa using hi)
    simpa [List.take_succ_cons] using hh
  · rintro ⟨he, hr⟩ i hi
    cases i with
    | zero => exact he.symm
    | succ i =>
        have hn : i < es.length := by simpa using hi
        simpa [List.take_succ_cons] using hr i hn

theorem good_iff_replay (m : Word → Word) (es : List (Event Word)) :
    Good (fun prior a => prior.foldl writeEvent m a) es ↔
      TraceReplay.Replay Prod.fst old new m es := by
  induction es generalizing m with
  | nil => simp [Good, TraceReplay.Replay]
  | cons e es ih =>
      rw [good_fold_cons, TraceReplay.Replay, ih]
      constructor <;> rintro ⟨h,hh⟩
      · refine ⟨h, ?_⟩
        rw [replay_event_update _ _ h]
        exact hh
      · refine ⟨h, ?_⟩
        rw [← replay_event_update _ _ h]
        exact hh

theorem replay_fold_value (m : Word → Word) (es : List (Event Word))
    (h : TraceReplay.Replay Prod.fst old new m es) :
    es.foldl (TraceReplay.newMemory Prod.fst new) m = es.foldl writeEvent m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,ht⟩ := h
    simp only [List.foldl_cons]
    rw [ih _ ht, replay_event_update _ _ he]

end TraceRun

namespace TraceReplay
variable {A B R V : Type*} [DecidableEq A] [DecidableEq B] [Zero V]
variable (address : R → A) (before after : R → V) (f : A → B) (hf : Function.Injective f)
include hf

theorem replay_map_address (m : B → V) (rs : List R) :
    Replay (f ∘ address) before after m rs ↔ Replay address before after (m ∘ f) rs := by
  induction rs generalizing m with
  | nil => simp [Replay]
  | cons r rs ih =>
    rw [Replay, Replay, ih]
    have he : (newMemory (f ∘ address) after m r) ∘ f =
        newMemory address after (m ∘ f) r := by
        funext a
        simp [newMemory, hf.eq_iff]
    rw [he]
    rfl

theorem fold_map_address (m : B → V) (rs : List R) :
    (rs.foldl (newMemory (f ∘ address) after) m) ∘ f =
      rs.foldl (newMemory address after) (m ∘ f) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    funext a
    simp [newMemory, hf.eq_iff]

end TraceReplay

namespace TraceAccess
abbrev Access (w : Nat) := BitVec (2+4*w)
def present {w} (a : Access w) := a.getLsbD 0
def writes {w} (a : Access w) := a.getLsbD 1
def addr {w} (a : Access w) : BitVec w := a.extractLsb' 2 w
def time {w} (a : Access w) : BitVec w := a.extractLsb' (2+w) w
def before {w} (a : Access w) : BitVec w := a.extractLsb' (2+2*w) w
def after {w} (a : Access w) : BitVec w := a.extractLsb' (2+3*w) w
def key {w} (a : Access w) : Nat :=
    ((if present a then 0 else 1) * 2^w + (addr a).toNat) * 2^w + (time a).toNat
def sameAddress {w} (a b : Access w) : Bool :=
  present a && present b && addr a == addr b
def sortedMemoryOK {w} (sorted : List (Access w)) : Prop :=
    ∀ pair ∈ sorted.zipIdx,
      let (current,i) := pair
      let prev := if i = 0 then (0 : Access w) else (sorted[i-1]?).getD 0
      present current = true →
      before current = (if sameAddress prev current then after prev else 0)

theorem check_eq_generic {w} (sorted : List (Access w)) :
    sortedMemoryOK sorted ↔
    TraceReplay.sortedCheck present (fun a => (addr a).toNat) before after
      (0 : Access w) sorted := by
  simp only [sortedMemoryOK, TraceReplay.sortedCheck, sameAddress]
  constructor <;> intro h ⟨a,i⟩ hi hp
  · simpa [BitVec.toNat_inj, beq_eq_decide] using h (a,i) hi hp
  · simpa [BitVec.toNat_inj, beq_eq_decide] using h (a,i) hi hp

theorem memory_replay {w} (raw sorted : List (Access w)) (padding : Nat)
    (p : sorted.Perm (raw ++ List.replicate padding 0))
    (ht : ∀ q ∈ (raw.filter present).zipIdx, (time q.1).toNat = q.2)
    (hs : sorted.Pairwise (fun a b => key a ≤ key b)) :
    sortedMemoryOK sorted ↔
      TraceReplay.Replay addr before after (fun _ => 0) (raw.filter present) := by
  rw [check_eq_generic]
  have h := TraceReplay.checked_memory_replay present (fun a => (addr a).toNat)
     before after (0 : Access w) (fun a => (time a).toNat) (2^w)
     (raw ++ List.replicate padding 0) sorted
     (by simp [present]) (by positivity)
     (fun _ => ⟨BitVec.isLt _, BitVec.isLt _⟩)
     p.symm (by simpa [List.filter_append, present] using ht) hs
  rw [h]
  simp only [List.filter_append]
  have hf : (List.replicate padding (0 : Access w)).filter present = [] := by
    simp [present]
  rw [hf, List.append_nil]
  exact TraceReplay.replay_map_address addr before after (fun a : BitVec w => a.toNat)
    (fun _ _ h => BitVec.toNat_inj.mp h) (fun _ => 0) (raw.filter present)

def traceMemory {w} (sorted : List (Access w)) (a : BitVec w) : BitVec w :=
  sorted.foldl (fun word r => if present r && addr r == a then after r else word) 0

theorem traceMemory_fold {w} (sorted : List (Access w)) (a : BitVec w) :
    traceMemory sorted a =
      (sorted.filter present).foldl (TraceReplay.newMemory addr after) (fun _ => 0) a := by
  rw [TraceReplay.fold_memory_filter]
  unfold traceMemory
  rw [List.filter_filter]
  rw [List.foldl_filter]
  congr 1
  funext v r
  simp [beq_eq_decide, and_comm]

theorem final_memory {w} (raw sorted : List (Access w)) (padding : Nat)
    (p : sorted.Perm (raw ++ List.replicate padding 0))
    (ht : ∀ q ∈ (raw.filter present).zipIdx, (time q.1).toNat = q.2)
    (hs : sorted.Pairwise (fun a b => key a ≤ key b)) :
    traceMemory sorted =
      (raw.filter present).foldl (TraceReplay.newMemory addr after) (fun _ => 0) := by
  have hf : (List.replicate padding (0 : Access w)).filter present = [] := by
    simp [present]
  have h := TraceReplay.checked_memory_values present (fun a => (addr a).toNat)
      after (fun a => (time a).toNat) (2^w) (raw ++ List.replicate padding 0) sorted
      (by positivity) (fun _ => ⟨BitVec.isLt _, BitVec.isLt _⟩) p.symm
      (by simpa only [List.filter_append, hf, List.append_nil] using ht) hs
  simp only [List.filter_append, hf, List.append_nil] at h
  have hm := congrArg (fun g : Nat → BitVec w => g ∘ (@BitVec.toNat w)) h
  change (raw.filter present).foldl (TraceReplay.newMemory ((@BitVec.toNat w) ∘ addr) after) (fun _ => 0) ∘ (@BitVec.toNat w) =
    (sorted.filter present).foldl (TraceReplay.newMemory ((@BitVec.toNat w) ∘ addr) after) (fun _ => 0) ∘ (@BitVec.toNat w) at hm
  rw [TraceReplay.fold_map_address addr after _ (fun _ _ h => BitVec.toNat_inj.mp h),
    TraceReplay.fold_map_address addr after _ (fun _ _ h => BitVec.toNat_inj.mp h)] at hm
  funext a
  rw [traceMemory_fold]
  exact congrFun hm.symm a
end TraceAccess

namespace TraceList
variable {R : Type*}
def Stamped (time : R → Nat) (s : Nat) (l : List R) : Prop :=
  ∀ p ∈ l.zipIdx s, time p.1 = p.2

theorem stamped_cons (time : R → Nat) (s : Nat) (r : R) (rs : List R) :
    Stamped time s (r::rs) ↔ time r = s ∧ Stamped time (s+1) rs := by
  unfold Stamped
  rw [List.zipIdx_cons]
  simp only [List.mem_cons]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h,ht⟩ p (hp|hp)
    · subst p
      exact h
    · exact ht p hp

theorem unique_stamped (present : R → Bool) (time : R → Nat)
    (r : R → R → Prop)
    (hrel : ∀ x y, r x y →
      present x = present y ∧
      (present x = false → x = y) ∧
      (present x = true → time x = time y → x = y))
    {xs ys : List R} (h : List.Forall₂ r xs ys) (s : Nat)
    (hx : Stamped time s (xs.filter present))
    (hy : Stamped time s (ys.filter present)) :
    xs = ys := by
  induction h generalizing s with
  | nil => rfl
  | @cons a b as bs hab htail ih =>
    obtain ⟨hp, hfalse, htrue⟩ := hrel a b hab
    cases ha : present a with
    | false =>
      have hb := hp.symm.trans ha
      have he := hfalse ha
      have hx' : Stamped time s (as.filter present) := by simpa [ha] using hx
      have hy' : Stamped time s (bs.filter present) := by simpa [hb] using hy
      rw [he, ih s hx' hy']
    | true =>
      have hb := hp.symm.trans ha
      have hxa : time a = s ∧ Stamped time (s+1) (as.filter present) :=
        (stamped_cons time s a _).mp (by simpa [ha] using hx)
      have hyb : time b = s ∧ Stamped time (s+1) (bs.filter present) :=
        (stamped_cons time s b _).mp (by simpa [hb] using hy)
      have he := htrue ha (hxa.1.trans hyb.1.symm)
      rw [he, ih (s+1) hxa.2 hyb.2]

theorem adjacent_to_pairwise_inactive (active : R → Bool) (rs : List R)
    (h : ∀ pair ∈ rs.zip rs.tail, active pair.1 = false → active pair.2 = false) :
    rs.Pairwise (fun a b => active a = false → active b = false) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases rs with
    | nil => simp
    | cons s ss =>
      have hh : active r = false → active s = false := h (r,s) (by simp)
      have ht : ∀ pair ∈ (s::ss).zip (s::ss).tail, active pair.1 = false → active pair.2 = false := by
        intro pair hp
        exact h pair (by simp; exact Or.inr (by simpa using hp))
      have htail := ih ht
      refine List.pairwise_cons.mpr ⟨?_,htail⟩
      intro t ht hr
      rcases List.mem_cons.mp ht with he|he
      · subst t
        exact hh hr
      · exact (List.pairwise_cons.mp htail).1 t he (hh hr)

theorem padding_decomp [Zero R] (active : R → Bool) (rs : List R)
    (hzero : ∀ r ∈ rs, active r = false → r = 0)
    (hlinks : ∀ pair ∈ rs.zip rs.tail, active pair.1 = false → active pair.2 = false) :
    rs = rs.filter active ++ List.replicate (rs.length - (rs.filter active).length) 0 := by
  have hh := adjacent_to_pairwise_inactive active rs hlinks
  have hh' : rs.Pairwise (fun a b => active b = true → active a = true) := by
    apply hh.imp
    intro a b hh hb
    cases ha : active a
    · have := hh ha
      simp [hb] at this
    · rfl
  have hp := TraceReplay.filter_prefix active hh'
  have hz : ∀ r ∈ rs.filter (fun r => !active r), r = 0 := by
    intro r hr
    exact hzero r (List.mem_filter.mp hr).1 (by simpa using (List.mem_filter.mp hr).2)
  have hrep : rs.filter (fun r => !active r) = List.replicate ((rs.filter (fun r => !active r)).length) 0 := by
    exact List.eq_replicate_of_mem hz
  have hl : rs.length = (rs.filter active).length + (rs.filter (fun r => !active r)).length := by
    conv_lhs => rw [hp]
    simp
  calc
    rs = rs.filter active ++ rs.filter (fun r => !active r) := hp
    _ = rs.filter active ++ List.replicate ((rs.filter (fun r => !active r)).length) 0 := congrArg (fun t => rs.filter active ++ t) hrep
    _ = _ := by rw [show (rs.filter (fun r => !active r)).length = rs.length - (rs.filter active).length by omega]

end TraceList

namespace TraceAccess

def eventOf {w} (a : Access w) : TraceRun.Event (BitVec w) :=
  (addr a, before a, if writes a then some (after a) else none)

theorem eventOf_matches {w} (a : Access w) (e : TraceRun.Event (BitVec w))
    (ha : addr a = e.1) (hb : before a = e.2.1)
    (hw : writes a = e.2.2.isSome) (hf : after a = e.2.2.getD e.2.1) :
    eventOf a = e := by
  rcases e with ⟨address, old, wr⟩
  simp only at ha hb hw hf
  cases wr <;> simp [eventOf, ha, hb, hw, hf]

theorem record_replay_events {w} (m : BitVec w → BitVec w) (rs : List (Access w))
    (hread : ∀ a ∈ rs, writes a = false → before a = after a) :
    TraceReplay.Replay addr before after m rs ↔
      TraceReplay.Replay Prod.fst TraceRun.old TraceRun.new m (rs.map eventOf) := by
  induction rs generalizing m with
  | nil => rfl
  | cons a rs ih =>
    have hh : TraceRun.new (eventOf a) = after a := by
      by_cases hw : writes a = true
      · simp [TraceRun.new, eventOf, hw]
      · have hfalse : writes a = false := Bool.eq_false_iff.mpr hw
        simp [TraceRun.new, eventOf, hfalse, hread a (by simp) hfalse]
    simp only [List.map_cons, TraceReplay.Replay]
    have ht := ih (TraceReplay.newMemory addr after m a) (by
      intro b hb hw; exact hread b (by simp [hb]) hw)
    change before a = m (addr a) ∧ TraceReplay.Replay addr before after
      (TraceReplay.newMemory addr after m a) rs ↔
      before a = m (addr a) ∧ TraceReplay.Replay Prod.fst TraceRun.old TraceRun.new
      (TraceReplay.newMemory Prod.fst TraceRun.new m (eventOf a)) (rs.map eventOf)
    have hm : TraceReplay.newMemory Prod.fst TraceRun.new m (eventOf a) = TraceReplay.newMemory addr after m a := by
      funext x
      rw [TraceReplay.newMemory, TraceReplay.newMemory, hh]
      rfl
    rw [hm, ht]

theorem record_fold_events {w} (m : BitVec w → BitVec w) (rs : List (Access w))
    (hread : ∀ a ∈ rs, writes a = false → before a = after a) :
    rs.foldl (TraceReplay.newMemory addr after) m =
      (rs.map eventOf).foldl (TraceReplay.newMemory Prod.fst TraceRun.new) m := by
  induction rs generalizing m with
  | nil => rfl
  | cons a rs ih =>
    have hh : TraceRun.new (eventOf a) = after a := by
      by_cases hw : writes a = true
      · simp [TraceRun.new, eventOf, hw]
      · have hfalse : writes a = false := Bool.eq_false_iff.mpr hw
        simp [TraceRun.new, eventOf, hfalse, hread a (by simp) hfalse]
    have hm : TraceReplay.newMemory Prod.fst TraceRun.new m (eventOf a) = TraceReplay.newMemory addr after m a := by
      funext x
      rw [TraceReplay.newMemory, TraceReplay.newMemory, hh]
      rfl
    simp only [List.map_cons, List.foldl_cons, hm]
    exact ih _ (by intro b hb hw; exact hread b (by simp [hb]) hw)

theorem record_good {w} (m : BitVec w → BitVec w) (rs : List (Access w))
    (hread : ∀ a ∈ rs, writes a = false → before a = after a) :
    TraceReplay.Replay addr before after m rs ↔
      TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent m a) (rs.map eventOf) := by
  rw [TraceRun.good_iff_replay]
  exact record_replay_events m rs hread

theorem record_good_fold {w} (m : BitVec w → BitVec w) (rs : List (Access w))
    (hread : ∀ a ∈ rs, writes a = false → before a = after a)
    (h : TraceReplay.Replay addr before after m rs) :
    rs.foldl (TraceReplay.newMemory addr after) m =
      (rs.map eventOf).foldl TraceRun.writeEvent m := by
  rw [record_fold_events m rs hread]
  exact TraceRun.replay_fold_value m _ ((record_replay_events m rs hread).mp h)

end TraceAccess


/- High-level synthesis support; independent project-local proofs from Mathlib.
Architecture inspiration only, not imported/assumed: OpenAI math revision
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
lean/OAI/Hierarchy/GridWiringNetwork.lean railPin, source_read, network_eval;
lean/OAI/Computability/VPVNP/RAMTranscript.lean localRecords, Validator, validators_iff.
Verified source blobs respectively c67720db8961fde7986b245c540224f329bb5cbe and
a1a07cdde3d589f9b45ac200b695fdfeaa2c416e; license blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. No code imported.
-/
namespace SignedTraceHighLevel

/-- Each comparator stage can charge every wire, even though half that many
comparators suffice. The triangular stage schedule has at most L² layers.
These bounds include the exact degenerate N=0 and w=0 cases. -/
theorem levels_le (slots w N k : Nat) (hN : N ≤ 2^w) (hk : k ≤ N) :
    Nat.clog 2 (k + N*slots) ≤ w + Nat.clog 2 (slots+1) := by
  apply Nat.clog_le_of_le_pow
  calc
    k + N*slots ≤ N * (slots+1) := by nlinarith
    _ ≤ 2^w * (slots+1) := Nat.mul_le_mul_right _ hN
    _ ≤ 2^w * 2^(Nat.clog 2 (slots+1)) := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 2^(w + Nat.clog 2 (slots+1)) := by rw [pow_add]

theorem padded_le (slots N k : Nat) (hN : 0 < N) (hk : k ≤ N) :
    2^(Nat.clog 2 (k + N*slots)) ≤ 2*(slots+1)*N := by
  set m := k+N*slots
  by_cases hm : m ≤ 1
  · rw [Nat.clog_of_right_le_one hm]
    have : 1 ≤ (slots+1)*N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    nlinarith
  · have hm' : 1 < m := by omega
    have hlt := Nat.pow_pred_clog_lt_self 2 hm'
    change 2^(Nat.clog 2 m - 1) < m at hlt
    have hp : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm'
    have hp' : Nat.clog 2 m = (Nat.clog 2 m - 1)+1 := by omega
    calc
      2^(Nat.clog 2 m) = 2^(Nat.clog 2 m - 1) * 2 := by rw [← pow_succ, ← hp']
      _ ≤ 2*m := by nlinarith
      _ ≤ 2*(slots+1)*N := by dsimp [m]; nlinarith

theorem levels_poly (slots w N k : Nat) (hN : N ≤ 2^w) (hk : k ≤ N) :
    Nat.clog 2 (k+N*slots) ≤ (Nat.clog 2 (slots+1)+1)*(w+1) := by
  have h := levels_le slots w N k hN hk
  nlinarith

theorem layer_count_le (L : Nat) :
    ((List.range L).flatMap (fun stage => (List.range (stage+1)).reverse)).length ≤ L*L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp at *
    nlinarith

/-- Symbolic per-block budget, independent of the number of unreferenced pins.
A scanning algorithm may charge O(w) word operations per present/access slot,
plus one comparator operation per padded wire per layer. -/
theorem core_budget (registers slots A d w N k G : Nat)
    (hN : N ≤ 2^w) (hk : k ≤ N)
    (hG : G ≤ A * (w+1)^d *
      (N + k + N*slots +
        (if N = 0 then 0 else 2^(Nat.clog 2 (k+N*slots)) *
          (Nat.clog 2 (k+N*slots))^2))) :
    let traceBits := k*(2+4*w) + N*(4+2*w+2*((registers+1)*w)+slots*(2+4*w))
    traceBits + G ≤
      ((6 + 4 + 2*(registers+1)+6*slots) +
         A * (2+slots + 2*(slots+1)*(Nat.clog 2 (slots+1)+1)^2)) *
        N * (w+1)^(d+2) := by
  dsimp only
  by_cases hz : N = 0
  · subst N
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp at hG ⊢
    exact hG
  · have hp := padded_le slots N k (by omega) hk
    have hL := levels_poly slots w N k hN hk
    have hs : (Nat.clog 2 (k+N*slots))^2 ≤
        (Nat.clog 2 (slots+1)+1)^2*(w+1)^2 := by
      calc
        _ ≤ (((Nat.clog 2 (slots+1)+1)*(w+1)))^2 := Nat.pow_le_pow_left hL _
        _ = _ := by ring
    simp [hz] at hG
    have hsort := Nat.mul_le_mul hp hs
    have ht : k*(2+4*w) + N*(4+2*w+2*((registers+1)*w)+slots*(2+4*w)) ≤
        (6+4+2*(registers+1)+6*slots)*N*(w+1) := by
      have h1 : 2+4*w ≤ 6*(w+1) := by omega
      have h2 : 4+2*w+2*((registers+1)*w)+slots*(2+4*w) ≤
          (4+2*(registers+1)+6*slots)*(w+1) := by nlinarith
      have hm1 := Nat.mul_le_mul hk h1
      have hm2 := Nat.mul_le_mul_left N h2
      nlinarith
    have hb : 1 ≤ (w+1)^d := Nat.one_le_pow _ _ (by omega)
    have hw : w+1 ≤ (w+1)^2 := by nlinarith
    have hT : w+1 ≤ (w+1)^(d+2) := by
      rw [pow_add]
      calc
        _ ≤ (w+1)^2 := hw
        _ = 1*(w+1)^2 := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    have hT' := Nat.mul_le_mul_left ((6+4+2*(registers+1)+6*slots)*N) hT
    have hsum : N+k+N*slots+
       2^(Nat.clog 2 (k+N*slots))*(Nat.clog 2 (k+N*slots))^2 ≤
       (2+slots + 2*(slots+1)*(Nat.clog 2 (slots+1)+1)^2)*N*(w+1)^2 := by
      have hw2 : 1 ≤ (w+1)^2 := Nat.one_le_pow _ _ (by omega)
      have hlin : N+k+N*slots ≤ (2+slots)*N := by nlinarith
      have hlin' := Nat.mul_le_mul hlin hw2
      nlinarith
    have hmul := Nat.mul_le_mul_left (A*(w+1)^d) hsum
    calc
      _ ≤ (6+4+2*(registers+1)+6*slots)*N*(w+1)^(d+2) +
        A*(w+1)^d*((2+slots+2*(slots+1)*(Nat.clog 2 (slots+1)+1)^2)*N*(w+1)^2) := by omega
      _ = _ := by rw [pow_add]; ring

theorem boundary_budget (A d w N k slots outputWords G : Nat)
    (hG : G ≤ A*(w+1)^d *
      ((if N = 0 then 1 else 0) + outputWords*(2^(Nat.clog 2 (k+N*slots))+1))) :
    G ≤ A*((if N = 0 then 1 else 0) + outputWords*(2^(Nat.clog 2 (k+N*slots))+1))*(w+1)^d := by
  convert hG using 1 <;> ring

end SignedTraceHighLevel


namespace SignedTraceLocalChecks
abbrev Word (w : Nat) := BitVec w
abbrev Access (w : Nat) := BitVec (2+4*w)
abbrev Event (w : Nat) := Word w × Word w × Option (Word w)
def checkEvent {w : Nat} (a : Access w) (e : Option (Event w)) : Bool :=
  match e with
  | none => a == 0
  | some (address, old, written) =>
    a.getLsbD 0 &&
      (a.extractLsb' 2 w == address) &&
      (a.extractLsb' (2+2*w) w == old) &&
      (a.getLsbD 1 == written.isSome) &&
      (a.extractLsb' (2+3*w) w == written.getD old)

theorem checkEvent_spec {w : Nat} (a : Access w) (e : Option (Event w)) :
    checkEvent a e = true ↔
      match e with
      | none => a = 0
      | some (address,old,written) =>
        a.getLsbD 0 = true ∧ a.extractLsb' 2 w = address ∧
          a.extractLsb' (2+2*w) w = old ∧ a.getLsbD 1 = written.isSome ∧
          a.extractLsb' (2+3*w) w = written.getD old := by
  cases e with
  | none => simp [checkEvent]
  | some e => rcases e with ⟨addr, old, written⟩; simp [checkEvent, and_assoc]

def rowEventCheck {w slots : Nat} (record : Fin slots → Access w) (events : List (Event w)) : Bool :=
  decide (events.length ≤ slots) &&
    (List.ofFn (fun j : Fin slots => checkEvent (record j) events[j.val]?)).all id

theorem rowEventCheck_spec {w slots : Nat} (record : Fin slots → Access w)
    (events : List (Event w)) :
    rowEventCheck record events = true ↔ events.length ≤ slots ∧
      ∀ j, match events[j.val]? with
        | none => record j = 0
        | some (address,old,written) =>
          (record j).getLsbD 0 = true ∧ (record j).extractLsb' 2 w = address ∧
            (record j).extractLsb' (2+2*w) w = old ∧
            (record j).getLsbD 1 = written.isSome ∧
            (record j).extractLsb' (2+3*w) w = written.getD old := by
  simp [rowEventCheck, List.all_eq_true, List.mem_ofFn, checkEvent_spec]
  intro _
  rfl

/-- Exact localStep check, by inspecting its single deterministic run
result. No branching exponential in the word width, no existential enumeration. -/
def rowCheck {w slots stateWidth : Nat} (record : Fin slots → Access w)
    (clock : Word w) (step : Nat) (guesses : Bool) (guess : Word w)
    (out : BitVec stateWidth × Bool)
    (result : Option ((BitVec stateWidth × Bool) × List (Event w))) : Bool :=
  (clock.toNat == step) &&
    (guesses || guess == 0) &&
    match result with
    | none => false
    | some (exit, events) => (exit == out) && rowEventCheck record events

theorem rowCheck_spec {w slots stateWidth : Nat} (record : Fin slots → Access w)
    (clock : Word w) (step : Nat) (guesses : Bool) (guess : Word w)
    (out : BitVec stateWidth × Bool)
    (result : Option ((BitVec stateWidth × Bool) × List (Event w))) :
    rowCheck record clock step guesses guess out result = true ↔
      clock.toNat = step ∧ (guesses = false → guess = 0) ∧
      ∃ events, rowEventCheck record events = true ∧ result = some (out,events) := by
  cases guesses <;> cases result <;> simp [rowCheck, and_assoc]
  all_goals try aesop

/-- Filtering present slots leaves their chronology index equal to the
prefix count. Uses a count wide enough to represent every raw slot, not a
wrapping w-bit counter. -/
def timeScan {A : Type} (present : A → Bool) (time : A → Nat) : Nat → List A → Bool
  | _, [] => true
  | n, x :: xs =>
    if present x then (time x == n) && timeScan present time (n+1) xs
    else timeScan present time n xs

theorem timeScan_spec {A : Type} (present : A → Bool) (time : A → Nat)
    (xs : List A) (n : Nat) :
    timeScan present time n xs = true ↔
      ∀ p ∈ (xs.filter present).zipIdx n, time p.1 = p.2 := by
  induction xs generalizing n with
  | nil => simp [timeScan]
  | cons x xs ih =>
    cases h : present x <;> simp [timeScan, h, ih]

def countPresent {A : Type} (present : A → Bool) : List A → Nat
  | [] => 0
  | x::xs => (if present x then 1 else 0) + countPresent present xs
theorem countPresent_spec {A : Type} (present : A → Bool) (xs : List A) :
    countPresent present xs = (xs.filter present).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : present x <;> simp [countPresent,h,ih,Nat.add_comm]

theorem widthOK_scan {A : Type} (present : A → Bool) (time : A → Nat)
    (xs : List A) (N : Nat) :
    ((countPresent present xs ≤ N) ∧ timeScan present time 0 xs = true) ↔
      (xs.filter present).length ≤ N ∧
      ∀ p ∈ (xs.filter present).zipIdx, time p.1 = p.2 := by
  rw [countPresent_spec, timeScan_spec]

/-- Forward selector for a last active row: one fixed-width multiplexer
per physical row; no list allocation for filtering. -/
def exitScan {Row Config : Type} (active : Row → Bool) (exit : Row → Config)
    (initial : Config) (xs : List Row) : Config :=
  xs.foldl (fun cfg r => if active r then exit r else cfg) initial

theorem exitScan_spec {Row Config : Type} (active : Row → Bool) (exit : Row → Config)
    (initial : Config) (xs : List Row) :
    exitScan active exit initial xs =
      ((xs.filter active).getLast?.map exit).getD initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons r rs ih =>
    unfold exitScan
    rw [List.foldl_cons]
    change exitScan active exit (if active r then exit r else initial) rs = _
    rw [ih]
    cases h : active r
    · have hn : ¬ active r = true := by simp [h]
      rw [List.filter_cons_of_neg hn]
      rfl
    · simp only [h, if_true, List.filter_cons_of_pos h, List.getLast?_cons]
      cases hh : (rs.filter active).getLast? <;> rfl

/-- A local adjacency checker on one fixed previous/current pair. It is
exactly the specification quantified over the sorted list in the endpoint. -/
def memoryScan {A : Type} (valid : A → A → Bool) : A → List A → Bool
  | _, [] => true
  | prev, a :: as => valid prev a && memoryScan valid a as

theorem memoryScan_spec {A : Type} (valid : A → A → Bool)
    (prev : A) (xs : List A) :
    memoryScan valid prev xs = true ↔
      ∀ p ∈ xs.zip (prev::xs), valid p.2 p.1 = true := by
  induction xs generalizing prev with
  | nil => simp [memoryScan]
  | cons a as ih => simp [memoryScan, ih]

/-- Scanning valid memory records for each designated output costs one
comparison/multiplexer per padded slot, independent of the address space. -/
def lookupScan {A Address Word : Type} [BEq Address]
    (present : A → Bool) (addr : A → Address) (after : A → Word)
    (address : Address) (zero : Word) (xs : List A) : Word :=
  exitScan (fun a => present a && addr a == address) after zero xs

end SignedTraceLocalChecks
namespace SignedTraceLocalChecks

theorem memoryScan_zipIdx {A : Type} (valid : A → A → Bool)
    (zero : A) (xs : List A) :
    memoryScan valid zero xs = true ↔
      ∀ p ∈ xs.zipIdx,
        valid (if p.2 = 0 then zero else (xs[p.2-1]?).getD zero) p.1 = true := by
  rw [memoryScan_spec, List.forall_mem_iff_getElem, List.forall_mem_zipIdx']
  have hlen : (xs.zip (zero::xs)).length = xs.length := by simp
  constructor
  · intro h i hi
    have hj : i < (xs.zip (zero::xs)).length := by rwa [hlen]
    specialize h i hj
    rw [List.getElem_zip] at h
    cases i with
    | zero => simpa using h
    | succ i =>
      have hi' : i < xs.length := by omega
      simpa [List.getElem?_eq_getElem hi'] using h
  · intro h i hi
    have hj : i < xs.length := by rwa [hlen] at hi
    specialize h i hj
    rw [List.getElem_zip]
    cases i with
    | zero => simpa using h
    | succ i =>
      have hi' : i < xs.length := by omega
      simpa [List.getElem?_eq_getElem hi'] using h

def countScanBV {A : Type} {b : Nat} (present : A → Bool)
    (initial : BitVec b) (xs : List A) : BitVec b :=
  xs.foldl (fun counter a => if present a then counter + 1 else counter) initial

theorem countScanBV_toNat {A : Type} {b : Nat} (present : A → Bool)
    (initial : BitVec b) (xs : List A)
    (h : initial.toNat + xs.length < 2^b) :
    (countScanBV present initial xs).toNat =
      initial.toNat + countPresent present xs := by
  induction xs generalizing initial with
  | nil => simp [countScanBV,countPresent]
  | cons a xs ih =>
    simp only [countScanBV,List.foldl_cons]
    change (countScanBV present (if present a then initial+1 else initial) xs).toNat = _
    cases ha : present a
    · simp only [ha, Bool.false_eq_true, if_false]
      rw [ih _ (by simp at h; omega)]
      simp [countPresent,ha]
    · have hl : initial.toNat + 1 < 2^b := by simp at h; omega
      have hv : (initial+1).toNat = initial.toNat+1 := by
        rw [BitVec.toNat_add]
        have hb : 1 < 2^b := by omega
        have h1 : (1 : BitVec b).toNat = 1 := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        rw [h1, Nat.mod_eq_of_lt hl]
      simp only [ha, if_true]
      rw [ih _ (by rw [hv]; simp at h; omega), hv]
      simp [countPresent,ha,Nat.add_assoc]

def timeScanBV {A : Type} {b : Nat} (present : A → Bool) (time : A → Nat) :
    BitVec b → List A → Bool
  | _, [] => true
  | c,a::xs =>
    if present a then (time a == c.toNat) && timeScanBV present time (c+1) xs
    else timeScanBV present time c xs

theorem timeScanBV_exact {A : Type} {b : Nat} (present : A → Bool) (time : A → Nat)
    (xs : List A) (c : BitVec b) (h : c.toNat+xs.length < 2^b) :
    timeScanBV present time c xs = timeScan present time c.toNat xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    cases ha : present a
    · simp only [timeScanBV,timeScan,ha,Bool.false_eq_true,if_false]
      exact ih _ (by simp at h; omega)
    · have hl : c.toNat + 1 < 2^b := by simp at h; omega
      have hv : (c+1).toNat = c.toNat+1 := by
        rw [BitVec.toNat_add]
        have hb : 1 < 2^b := by omega
        have h1 : (1 : BitVec b).toNat = 1 := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        rw [h1, Nat.mod_eq_of_lt hl]
      simp only [timeScanBV,timeScan,ha,if_true]
      rw [ih _ (by rw [hv]; simp at h; omega),hv]

/-- The static raw length is strictly below this many bits of counter
capacity, even when N = 2^w. -/
theorem raw_counter_fits (slots N k w : Nat) (hk : k ≤ N) (hN : N ≤ 2^w) :
    k+N*slots < 2^(w+Nat.clog 2 (slots+1)+1) := by
  have h := Nat.le_pow_clog (b:=2) (by decide) (slots+1)
  calc
    _ ≤ N*(slots+1) := by nlinarith
    _ ≤ 2^w * (slots+1) := Nat.mul_le_mul_right _ hN
    _ ≤ 2^w * 2^(Nat.clog 2 (slots+1)) := Nat.mul_le_mul_left _ h
    _ < _ := by
      rw [pow_succ, pow_add]
      have hp : 0 < 2^w * 2^(Nat.clog 2 (slots+1)) := by positivity
      omega

end SignedTraceLocalChecks


namespace SignedTracePrefix

def adjacent {A : Type} (f : A → A → Bool) : List A → Bool
  | [] | [_] => true
  | a::b::xs => f a b && adjacent f (b::xs)

theorem adjacent_spec {A : Type} (f : A → A → Bool) (xs : List A) :
    adjacent f xs = true ↔ ∀ p ∈ xs.zip xs.tail, f p.1 p.2 = true := by
  induction xs with
  | nil => simp [adjacent]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons b xs => simp [adjacent, ih]

def isPrefix {A : Type} (active : A → Bool) (xs : List A) :=
    adjacent (fun a b => active a || !active b) xs = true

theorem prefix_spec {A : Type} (active : A → Bool) (xs : List A) :
    isPrefix active xs ↔ ∀ p ∈ xs.zip xs.tail, active p.1 = false → active p.2 = false := by
  unfold isPrefix
  rw [adjacent_spec]
  constructor
  · intro h p hp ha
    specialize h p hp
    simp [ha] at h
    exact h
  · intro h p hp
    cases ha : active p.1
    · simp [ha, h p hp ha]
    · simp [ha]

theorem prefix_tail {A : Type} (active : A → Bool) (a : A) (xs : List A)
    (hp : isPrefix active (a::xs)) : isPrefix active xs := by
  cases xs with
  | nil => rfl
  | cons b xs => simp [isPrefix,adjacent] at hp ⊢; exact hp.2

theorem inactive_filter_nil {A : Type} (active : A → Bool) (a : A) (xs : List A)
    (ha : active a = false) (hp : isPrefix active (a::xs)) :
    (xs.filter active) = [] := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    have hb : active b = false := by
      have h := (prefix_spec active (a::b::xs)).1 hp (a,b) (by simp) ha
      exact h
    simp [hb, ih b hb (prefix_tail active a (b::xs) hp)]

def activeCheck {A : Type} (active : A → Bool) (ok : A → Nat → Bool)
    (n : Nat) : List A → Bool
  | [] => true
  | a::xs => (!active a || ok a n) && activeCheck active ok (n+1) xs

theorem activeCheck_inactive {A : Type} (active : A → Bool) (ok : A → Nat → Bool)
    (n : Nat) (xs : List A) (h : xs.filter active = []) :
    activeCheck active ok n xs = true := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    cases ha : active a
    · have hh : xs.filter active = [] := by simpa only [List.filter_cons,ha,Bool.false_eq_true,if_false] using h
      simp [activeCheck,ha, ih _ hh]
    · simp [ha] at h

theorem activeCheck_spec {A : Type} (active : A → Bool) (ok : A → Nat → Bool)
    (n : Nat) (xs : List A) (hp : isPrefix active xs) :
    activeCheck active ok n xs = true ↔
      ∀ p ∈ (xs.filter active).zipIdx n, ok p.1 p.2 = true := by
  induction xs generalizing n with
  | nil => simp [activeCheck]
  | cons a xs ih =>
    have ht := prefix_tail active a xs hp
    cases ha : active a
    · have hnil := inactive_filter_nil active a xs ha hp
      simp [activeCheck, ha, hnil, activeCheck_inactive active ok (n+1) xs hnil]
    · simp [activeCheck, ha, ih _ ht]

theorem activeAdjacent_spec {A : Type} (active : A → Bool) (ok : A → A → Bool)
    (xs : List A) (hp : isPrefix active xs) :
    adjacent (fun a b => !(active a && active b) || ok a b) xs = true ↔
      ∀ p ∈ (xs.filter active).zip ((xs.filter active).tail), ok p.1 p.2 = true := by
  -- Compare the physical-row guard against adjacency in the active isPrefix.
  induction xs with
  | nil => simp [adjacent]
  | cons a xs ih =>
    have ht := prefix_tail active a xs hp
    cases xs with
    | nil => cases h : active a <;> simp [adjacent,h]
    | cons b xs =>
      cases ha : active a
      · have hn := inactive_filter_nil active a (b::xs) ha hp
        have htail := (ih ht).2 (by simp [hn])
        simp [adjacent,ha,hn,htail, -Bool.not_and]
      · cases hb : active b
        · have hn := inactive_filter_nil active b xs hb ht
          have htail := (ih ht).2 (by simp [hb,hn])
          simp [adjacent,ha,hb,hn,htail, -Bool.not_and]
        · simp [adjacent,ha,hb,ih ht, -Bool.not_and]

end SignedTracePrefix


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


namespace SignedTraceStructure
noncomputable section
open SignedTraceCircuit
abbrev Bits (n : Nat) := Fin n → Bool

/-- Pack the raw input and a finite array of actual child outputs without any
additional gates. Only the bit index changes. -/
def pack {I : Type} [Fintype I] {n m : Nat}
    (x : Bits n) (ys : I → Bits m) : Bits (n + Fintype.card I * m) := fun i =>
  Fin.addCases x (fun j =>
    let pair := finProdFinEquiv.symm j
    ys ((Fintype.equivFin I).symm pair.1) pair.2) i

def unpackX {I : Type} [Fintype I] {n m : Nat}
    (z : Bits (n+Fintype.card I*m)) : Bits n := fun i => z (Fin.castAdd _ i)

def unpackY {I : Type} [Fintype I] {n m : Nat}
    (z : Bits (n+Fintype.card I*m)) (a : I) : Bits m := fun j =>
  z (Fin.natAdd n (finProdFinEquiv ((Fintype.equivFin I) a,j)))

theorem unpackX_pack {I : Type} [Fintype I] {n m : Nat}
    (x : Bits n) (ys : I → Bits m) :
    unpackX (I:=I) (m:=m) (pack x ys) = x := by
  funext i
  simp [unpackX, pack]

@[simp] theorem unpackY_pack {I : Type} [Fintype I] {n m : Nat}
    (x : Bits n) (ys : I → Bits m) (a : I) :
    unpackY (n:=n) (m:=m) (pack x ys) a = ys a := by
  funext j
  simp only [unpackY, pack, Fin.addCases_right, Equiv.symm_apply_apply]

/-- Exact architecture-level structural compiler. The two wiring lemmas are
the only abstract inputs: serial composition charges sums, and disjoint
parallel composition packs child outputs beside the original input, charging
only the sum of their gate counts. No node assumes existence of a complete
program compiler. -/
theorem realize_node {I : Type} [Fintype I] {n m : Nat}
    (serial : ∀ {a b c K L : Nat} {f : Bits a → Bits b} {g : Bits b → Bits c},
      realizes f K → realizes g L → realizes (g ∘ f) (K+L))
    (parallel : ∀ (fs : I → Bits n → Bits m) (bounds : I → Nat),
      (∀ i, realizes (fs i) (bounds i)) →
      realizes (fun x => pack x (fun j => fs j x)) (∑ i, bounds i))
    (pre : I → Bits n → Bits n) (child : I → Bits n → Bits m)
    (post : Bits n → (I → Bits m) → Bits m)
    (preB childB : I → Nat) (postB : Nat)
    (hpre : ∀ i, realizes (pre i) (preB i))
    (hchild : ∀ i, realizes (child i) (childB i))
    (hpost : realizes (fun z => post (unpackX (I:=I) (m:=m) z)
      (unpackY (I:=I) (n:=n) (m:=m) z)) postB) :
    realizes (fun x => post x (fun i => child i (pre i x)))
      ((∑ i, (preB i + childB i)) + postB) := by
  have hpar := parallel (fun i => child i ∘ pre i) (fun i => preB i + childB i)
    (fun i => serial (hpre i) (hchild i))
  have h := serial hpar hpost
  have hy (x : Bits n) : unpackY (n:=n) (m:=m) (pack x (fun j => child j (pre j x))) =
      (fun j => child j (pre j x)) := by funext j; exact unpackY_pack x _ j
  simpa only [Function.comp_def, unpackX_pack, hy] using h

/-- Generic exact evaluator of a fixed finitely branching program/expression
tree. Input can include immutable row bits and packed mutable state.
The node's local preprocessing is explicit; every successor gets its own
transformed input. The final local postprocessor may choose one successor,
reject, or combine child outputs. -/
def evalTree {α : Type} {β : α → Type} (n m : Nat)
    (pre : ∀ a : α, β a → Bits n → Bits n)
    (post : ∀ a : α, Bits n → (β a → Bits m) → Bits m)
    (t : WType β) : Bits n → Bits m :=
  WType.elim (Bits n → Bits m)
    (fun node x => post node.1 x (fun i => node.2 i (pre node.1 i x))) t

def treeBudget {α : Type} {β : α → Type} [∀ a : α, Fintype (β a)]
    (p : ∀ a : α, β a → Nat) (q : α → Nat) (t : WType β) : Nat :=
  WType.elim Nat (fun node => (∑ i, (p node.1 i + node.2 i)) + q node.1) t

theorem tree_realizes {α : Type} {β : α → Type} [∀ a : α, Fintype (β a)]
    {n m : Nat}
    (serial : ∀ {a b c K L : Nat} {f : Bits a → Bits b} {g : Bits b → Bits c},
      realizes f K → realizes g L → realizes (g ∘ f) (K+L))
    (parallel : ∀ (a : α) (fs : β a → Bits n → Bits m) (bounds : β a → Nat),
      (∀ i, realizes (fs i) (bounds i)) →
      realizes (fun x => pack x (fun j => fs j x)) (∑ i, bounds i))
    (pre : ∀ a : α, β a → Bits n → Bits n)
    (post : ∀ a : α, Bits n → (β a → Bits m) → Bits m)
    (p : ∀ a : α, β a → Nat) (q : α → Nat)
    (hpre : ∀ a i, realizes (pre a i) (p a i))
    (hpost : ∀ a, realizes (fun z => post a (unpackX (I:=β a) (m:=m) z)
      (unpackY (I:=β a) (n:=n) (m:=m) z)) (q a))
    (t : WType β) : realizes (evalTree n m pre post t) (treeBudget p q t) := by
  induction t with
  | mk a f ih =>
    exact realize_node serial (parallel a) (pre a) (fun i => evalTree n m pre post (f i))
      (post a) (p a) (fun i => treeBudget p q (f i)) (q a) (hpre a) ih (hpost a)

theorem treeBudget_scale {α : Type} {β : α → Type} [∀ a : α, Fintype (β a)]
    (p : ∀ a : α, β a → Nat) (q : α → Nat) (K : Nat) (t : WType β) :
    treeBudget (fun a i => p a i*K) (fun a => q a*K) t = treeBudget p q t*K := by
  induction t with
  | mk a f ih =>
    change (∑ i, (p a i*K + treeBudget (fun a i => p a i*K) (fun a => q a*K) (f i))) + q a*K =
      ((∑ i, (p a i + treeBudget p q (f i))) + q a)*K
    simp_rw [ih, ← Nat.add_mul, ← Finset.sum_mul]
    exact (Nat.add_mul _ _ _).symm

/-- Uniform polynomial cost: processor/expression tree and primitive node
budgets fixed once; word width may vary. -/
theorem tree_poly {α : Type} {β : α → Type} [∀ a : α, Fintype (β a)]
    (n m : Nat → Nat)
    (serial : ∀ {a b c K L : Nat} {f : Bits a → Bits b} {g : Bits b → Bits c},
      realizes f K → realizes g L → realizes (g ∘ f) (K+L))
    (parallel : ∀ w (a : α) (fs : β a → Bits (n w) → Bits (m w)) (bounds : β a → Nat),
      (∀ i, realizes (fs i) (bounds i)) →
      realizes (fun x => pack x (fun j => fs j x)) (∑ i, bounds i))
    (pre : ∀ w (a : α), β a → Bits (n w) → Bits (n w))
    (post : ∀ w (a : α), Bits (n w) → (β a → Bits (m w)) → Bits (m w))
    (p : ∀ a : α, β a → Nat) (q : α → Nat) (d : Nat)
    (hpre : ∀ w a i, realizes (pre w a i) (p a i*(w+1)^d))
    (hpost : ∀ w a, realizes (fun z => post w a (unpackX (I:=β a) (m:=m w) z)
      (unpackY (I:=β a) (n:=n w) (m:=m w) z)) (q a*(w+1)^d))
    (t : WType β) : ∀ w,
      realizes (evalTree (n w) (m w) (pre w) (post w) t) (treeBudget p q t*(w+1)^d) := by
  intro w
  rw [← treeBudget_scale p q]
  exact tree_realizes serial (parallel w) (pre w) (post w)
    (fun a i => p a i*(w+1)^d) (fun a => q a*(w+1)^d) (hpre w) (hpost w) t

end
end SignedTraceStructure


namespace SignedTraceStructure
open SignedTraceCircuit

theorem pack_is_append {I : Type} [Fintype I] {n m : Nat}
    (x : Bits n) (ys : I → Bits m) :
    pack x ys = Fin.append x
      (SignedTraceAssembly.flatten (fun j : Fin (Fintype.card I) => ys ((Fintype.equivFin I).symm j))) := rfl

theorem tree_poly_actual {α : Type} {β : α → Type} [∀ a : α, Fintype (β a)]
    (n m : Nat → Nat)
    (pre : ∀ w (a : α), β a → Bits (n w) → Bits (n w))
    (post : ∀ w (a : α), Bits (n w) → (β a → Bits (m w)) → Bits (m w))
    (p : ∀ a : α, β a → Nat) (q : α → Nat) (d : Nat)
    (hpre : ∀ w a i, realizes (pre w a i) (p a i*(w+1)^d))
    (hpost : ∀ w a, realizes (fun z => post w a (unpackX (I:=β a) (m:=m w) z)
      (unpackY (I:=β a) (n:=n w) (m:=m w) z)) (q a*(w+1)^d))
    (t : WType β) : ∀ w,
      realizes (evalTree (n w) (m w) (pre w) (post w) t) (treeBudget p q t*(w+1)^d) := by
  have hserial : ∀ {a b c K L : Nat} {f : Bits a → Bits b} {g : Bits b → Bits c},
      realizes f K → realizes g L → realizes (g ∘ f) (K+L) := by
    intro a b c K L f g hf hg
    exact realizes_comp (f:=f) (g:=g) hf hg
  apply tree_poly n m hserial ?_ pre post p q d hpre hpost t
  intro w a fs bounds hfs
  simp_rw [pack_is_append]
  exact SignedTraceAssembly.realizes_family fs bounds hfs

end SignedTraceStructure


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

/-- The exact twenty-two cell operations of the reviewed language. -/
def op {w : Nat} (opcode : Fin 22) (args : Fin 3 → Cell w) : Cell w :=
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
  | 10 => (a.1*b.1,false)
  | 11 => (BitVec.udiv a.1 b.1,false)
  | 12 => (BitVec.umod a.1 b.1,false)
  | 13 => (0,a.1 == b.1)
  | 14 => (0,BitVec.ult a.1 b.1)
  | 15 => (0,BitVec.slt a.1 b.1)
  | 16 => if a.2 then b else c
  | 17 => (if a.2 then 1 else 0,a.2)
  | 18 => (a.1,a.1.getLsbD 0)
  | 19 => (BitVec.ofNat w w,false)
  | 20 => (a.1,a.2 == b.2)
  | _ => (a.1,a.1.getLsbD b.1.toNat)

abbrev Label (n : Nat) := Sum (Fin n) (Fin 22)
abbrev Arity {n : Nat} (a : Label n) : Type :=
  match a with | .inl _ => Fin 0 | .inr _ => Fin 3
abbrev Expr (n : Nat) := WType (@Arity n)

def evaluate {w n : Nat} (inputs : List (Cell w)) : Expr n → Cell w :=
  WType.elim (Cell w) (fun node =>
    match node with
    | ⟨.inl i, _⟩ => inputs[i.val]?.getD (0,false)
    | ⟨.inr opcode,args⟩ => op opcode args)

def inputCell {w n : Nat} (x : Bits (n*(w+1))) (i : Fin n) : Cell w :=
  decode (fun j => x (finProdFinEquiv (i,j)))

def exprBits {w n : Nat} (e : Expr n) (x : Bits (n*(w+1))) : Bits (w+1) :=
  encode (evaluate (List.ofFn (inputCell x)) e)

theorem leaf_bits {w n : Nat} (i : Fin n) (children : Arity (Sum.inl i : Label n) → Expr n) :
    exprBits (w:=w) (WType.mk (.inl i) children) =
      fun x j => x (finProdFinEquiv (i,j)) := by
  funext x j
  simp [exprBits, evaluate, WType.elim, inputCell, i.isLt]

def opBits {w : Nat} (opcode : Fin 22) (x : Bits (3*(w+1))) : Bits (w+1) :=
  encode (op opcode (fun i => inputCell x i))

theorem op_bits {w n : Nat} (opcode : Fin 22)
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

def exprBudget {n : Nat} (c : Fin 22 → Nat) : Expr n → Nat :=
  WType.elim Nat (fun node => match node with
    | ⟨.inl _, _⟩ => 0
    | ⟨.inr o, bs⟩ => (∑ i : Fin 3, bs i) + c o)

theorem exprBudget_scale {n : Nat} (c : Fin 22 → Nat) (K : Nat) (e : Expr n) :
    exprBudget (fun o => c o*K) e = exprBudget c e*K := by
  induction e with
  | mk a f ih =>
    rcases a with (i|o)
    · simp [exprBudget, WType.elim]
    · change (∑ i : Fin 3, exprBudget (fun o => c o*K) (f i)) + c o*K =
        ((∑ i : Fin 3, exprBudget c (f i)) + c o)*K
      simp_rw [ih, ← Finset.sum_mul, Nat.add_mul]

theorem expression_realizes {n w : Nat} (c : Fin 22 → Nat)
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

theorem expression_poly {n : Nat} (c : Fin 22 → Nat) (d : Nat)
    (hop : ∀ w o, realizes (opBits (w:=w) o) (c o * (w+1)^d))
    (e : Expr n) : ∀ w, realizes (exprBits (w:=w) e) (exprBudget c e*(w+1)^d) := by
  intro w
  rw [← exprBudget_scale c]
  exact expression_realizes _ (hop w) e

end SignedTraceExpr


namespace SignedTracePaths
open SignedTraceExpr
abbrev Assignment (regs n : Nat) := (Fin (regs+1) → Expr n) × Expr n
abbrev StepLabel (regs n : Nat) :=
  Sum (Assignment regs n) (Sum (Expr n) (Sum (Expr n) (Option (Expr n × Expr n))))
abbrev StepArity {regs n : Nat} (label : StepLabel regs n) : Type :=
  match label with
  | .inl _ => Fin 0
  | .inr (.inl _) => Bool
  | .inr (.inr _) => Unit
abbrev Processor (regs n : Nat) := WType (@StepArity regs n)

inductive Action (n : Nat)
  | guard : Expr n → Bool → Action n
  | access : Expr n → Option (Expr n) → Action n
  | guess : Action n

abbrev Path (regs n : Nat) := List (Action n) × Assignment regs n
def prefixPath {regs n : Nat} (act : Action n) (p : Path regs n) : Path regs n :=
  (act::p.1,p.2)

/-- Compile fixed processor tree into a finite list of paths. Branches are
selected by explicit guard literals; paths are fixed, independent of word
width, access bound N, input length, and raw pin contents. -/
def paths {regs n : Nat} (t : Processor regs n) : List (Path regs n) :=
  WType.elim (List (Path regs n)) (fun (node : Σ a : StepLabel regs n, StepArity a → List (Path regs n)) =>
    match node with
    | ⟨.inl assignment,_⟩ => [([],assignment)]
    | ⟨.inr (.inl guard),children⟩ =>
      (children false).map (prefixPath (.guard guard false)) ++
      (children true).map (prefixPath (.guard guard true))
    | ⟨.inr (.inr (.inl address)),children⟩ =>
      (children ()).map (prefixPath (.access address none))
    | ⟨.inr (.inr (.inr (some (address,word)))),children⟩ =>
      (children ()).map (prefixPath (.access address (some word)))
    | ⟨.inr (.inr (.inr none)),children⟩ =>
      (children ()).map (prefixPath .guess)) t

abbrev Word (w : Nat) := BitVec w
abbrev Event (w : Nat) := Word w × Word w × Option (Word w)
abbrev RunState (w : Nat) := List (Word w) × List (Event w) × Bool
abbrev Configuration (w regs : Nat) := BitVec ((regs+1)*w) × Bool
abbrev Result (w regs : Nat) := Option (Configuration w regs × List (Event w))

def registerState {w regs : Nat} (f : Fin (regs+1) → Word w) : BitVec ((regs+1)*w) :=
  BitVec.ofNat ((regs+1)*w)
    ((List.ofFn (fun r : Fin (regs+1) => r)).foldl
      (fun packed r => packed + (f r).toNat * 2^(r.val*w)) 0)

def finish {w regs n : Nat} (evalAt : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (asg : Assignment regs n) (st : RunState w) :
    Result w regs :=
  if st.2.2 = choice.isSome then
    some ((registerState (fun r => (evalAt st.1 (asg.1 r)).1),
      (evalAt st.1 asg.2).2), st.2.1)
  else none

def move {w n : Nat} (slots : Nat) (evalAt : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : List (Event w) → Word w → Word w)
    (action : Action n) (st : RunState w) : Option (RunState w) :=
  match action with
  | .guard e b =>
    if (evalAt st.1 e).2 = b then some st else none
  | .access address written =>
    if st.2.1.length < slots then
      let addr := (evalAt st.1 address).1
      let old := readOld st.2.1 addr
      let value := written.map (fun e => (evalAt st.1 e).1)
      let response := if value.isSome then 0 else old
      some (st.1 ++ [response], st.2.1 ++ [(addr,old,value)], st.2.2)
    else none
  | .guess =>
    match st.2.2,choice with
    | false,some word => some (st.1 ++ [word],st.2.1,true)
    | _,_ => none

def replay {w n : Nat} (slots : Nat) (evalAt : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : List (Event w) → Word w → Word w) :
    List (Action n) → RunState w → Option (RunState w)
  | [], st => some st
  | a::as, st =>
    (move slots evalAt choice readOld a st).bind (replay slots evalAt choice readOld as)

def pathEval {w regs n : Nat} (slots : Nat) (evalAt : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : List (Event w) → Word w → Word w)
    (p : Path regs n) (st : RunState w) : Result w regs :=
  (replay slots evalAt choice readOld p.1 st).bind (finish evalAt choice p.2)

def runTree {w regs n : Nat} (slots : Nat) (evalAt : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : List (Event w) → Word w → Word w)
    (t : Processor regs n) : RunState w → Result w regs :=
  WType.elim (RunState w → Result w regs) (fun (node : Σ a : StepLabel regs n, StepArity a → (RunState w → Result w regs)) st =>
    match node with
    | ⟨.inl assignment,_⟩ => finish evalAt choice assignment st
    | ⟨.inr (.inl guard),children⟩ => children (evalAt st.1 guard).2 st
    | ⟨.inr (.inr (.inl address)),children⟩ =>
      (move slots evalAt choice readOld (.access address none) st).bind (children ())
    | ⟨.inr (.inr (.inr (some (address,word)))),children⟩ =>
      (move slots evalAt choice readOld (.access address (some word)) st).bind (children ())
    | ⟨.inr (.inr (.inr none)),children⟩ =>
      (move slots evalAt choice readOld .guess st).bind (children ())) t

theorem pathEval_prefix {w regs n : Nat} (slots : Nat)
    (evalAt : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (readOld : List (Event w) → Word w → Word w)
    (a : Action n) (p : Path regs n) (st : RunState w) :
    pathEval slots evalAt choice readOld (prefixPath a p) st =
      (move slots evalAt choice readOld a st).bind (pathEval slots evalAt choice readOld p) := by
  simp [pathEval,prefixPath,replay,Option.bind_assoc]
  rfl

theorem findPaths_prefix {w regs n : Nat} (slots : Nat)
    (evalAt : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (readOld : List (Event w) → Word w → Word w)
    (a : Action n) (ps : List (Path regs n)) (st : RunState w) :
    (ps.map (prefixPath a)).findSome? (fun p => pathEval slots evalAt choice readOld p st) =
      (move slots evalAt choice readOld a st).bind
        (fun st' => ps.findSome? (fun p => pathEval slots evalAt choice readOld p st')) := by
  induction ps with
  | nil => cases move slots evalAt choice readOld a st <;> rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.findSome?_cons,pathEval_prefix, ih]
    cases h : move slots evalAt choice readOld a st <;> simp [h]

theorem runTree_paths {w regs n : Nat} (slots : Nat)
    (evalAt : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (readOld : List (Event w) → Word w → Word w)
    (t : Processor regs n) (st : RunState w) :
    runTree slots evalAt choice readOld t st =
      (paths t).findSome? (fun p => pathEval slots evalAt choice readOld p st) := by
  induction t generalizing st with
  | mk a f ih =>
    rcases a with (assignment|tail)
    · simp [runTree,paths,WType.elim,pathEval,replay]
    · rcases tail with (guard|tail)
      · cases hb : (evalAt st.1 guard).2 <;>
          simp [runTree, paths, WType.elim, List.findSome?_append, findPaths_prefix, move, hb]
        <;> first | exact ih false st | exact ih true st
      · rcases tail with (address|maybe)
        · simp only [runTree,paths,WType.elim,findPaths_prefix]
          congr 1
          funext x
          exact ih () x
        · cases maybe with
          | none =>
            simp only [runTree,paths,WType.elim,findPaths_prefix]
            congr 1
            funext x
            exact ih () x
          | some aw =>
            rcases aw with ⟨address,word⟩
            simp only [runTree,paths,WType.elim,findPaths_prefix]
            congr 1
            funext x
            exact ih () x

end SignedTracePaths

set_option maxRecDepth 4000
/- § A.4 fixed-width arithmetic, independent local Boolean circuit realization.
The exact shift/subtract quotient/remainder recurrence and prefix-width invariant
are the base Lean BitVec.Bitblast.divRec, Lawful, udiv_eq_divRec and umod_eq_divRec
from pinned Lean v4.38.0-rc2 (included by pinned Mathlib 6174942a3eb82a0cae809731eeda21bf09eece8c).
No external imported proof source other than Mathlib/base Lean; stage construction
and polynomial cost accounting are independently compiled here.
Inspiration-only inspection: OpenAI lean/OAI/Computability/VPVNP/RAMTapePublicExprCompiler.lean,
Git revision 25d68c071b4859f800ddbe07a3d51f37830104d2, blob
816b257cb68cdc64f4392c3fa6e581094362b2f2; declarations extra,nodes,compile,compile_computes
use fixed syntax and width-dependent costs. License Apache-2.0, lean/LICENSE blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64, both archived files verified by git hash-object.
That design motivates the additive node budget; it does not implement variable-divisor
bit-level division or supply any proof, and no OpenAI code is copied or imported.
-/
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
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
open SignedTraceCircuit SignedTraceAssembly
def stageWords {w : Nat} (i : Nat) (x : Bits (4*w)) : Fin 4 → BitVec w :=
  let n := pickWord x 0
  let d := pickWord x 1
  let q := pickWord x 2
  let r := pickWord x 3
  let r' := r.shiftConcat (n.getLsbD i)
  let lt := r'.ult d
  ![n,d,q.shiftConcat (!lt),if lt then r' else r'-d]

theorem stage_real (w i : Nat) :
    realizes (fun x : Bits (4*w) => flatten (fun j => wordBits (stageWords i x j))) (40*(w+1)^3) := by
  have hn := pick_real (k:=4) (w:=w) 0
  have hd := pick_real (k:=4) (w:=w) 1
  have hq := pick_real (k:=4) (w:=w) 2
  have hr := pick_real (k:=4) (w:=w) 3
  have hshift := shiftConcatReal hr (wordBit hn i)
  have hlt := wordPred hshift hd (realizes_wordUlt w)
  have hsub := realizes_word_comp hshift hd (realizes_wordSub w)
  have hq' := shiftConcatReal hq (realizes_not hlt)
  have hr' := realizes_wordMux hlt hshift hsub
  have h : ∀ j : Fin 4, realizes (fun x : Bits (4*w) => wordBits (stageWords i x j)) (10*(w+1)^3) := by
    intro j
    fin_cases j <;> simp only [stageWords, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · exact realizes_mono hn (Nat.zero_le _)
    · exact realizes_mono hd (Nat.zero_le _)
    · apply realizes_mono hq'
      nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w*w*w)]
    · apply realizes_mono hr'
      nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w*w*w)]
  have hh := realizes_fin_family _ (fun _ : Fin 4 => 10*(w+1)^3) h
  apply realizes_mono hh
  simp [Finset.sum_const, Fintype.card_fin]
  omega
end SignedTraceExtra
namespace SignedTraceExtra
open SignedTraceCircuit SignedTraceAssembly BitVec.Bitblast

def recWords {w : Nat} (m wn : Nat) (x : Bits (4*w)) : Bits (4*w) :=
  match m with
  | 0 => x
  | m+1 => recWords m (wn-1) (flatten (fun j => wordBits (stageWords (wn-1) x j)))

theorem rec_real (w m wn : Nat) :
    realizes (recWords (w:=w) m wn) (m*(40*(w+1)^3)) := by
  induction m generalizing wn with
  | zero => simpa [recWords] using realizes_input (n:=4*w) id
  | succ m ih =>
    have h := realizes_comp (stage_real w (wn-1)) (ih (wn-1))
    simpa [recWords,Nat.succ_mul,Nat.add_comm] using h

def stateBits {w : Nat} (args : DivModArgs w) (s : DivModState w) :=
  flatten (fun j : Fin 4 => wordBits (![args.n,args.d,s.q,s.r] j))

theorem stage_eq {w : Nat} (args : DivModArgs w) (s : DivModState w) :
    flatten (fun j => wordBits (stageWords (s.wn-1) (stateBits args s) j)) =
      stateBits args (divSubtractShift args s) := by
  unfold stateBits stageWords
  simp only [pick_flat, Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp only [BitVec.ult_eq_decide_lt]
  cases args with
  | mk n d =>
    change (flatten fun j => wordBits (![n,d,s.q.shiftConcat (!decide (s.r.shiftConcat (n.getLsbD (s.wn-1)) < d)),if decide (s.r.shiftConcat (n.getLsbD (s.wn-1)) < d) then s.r.shiftConcat (n.getLsbD (s.wn-1)) else s.r.shiftConcat (n.getLsbD (s.wn-1))-d] j)) = _
    simp only [divSubtractShift]
    by_cases hh : s.r.shiftConcat (n.getLsbD (s.wn-1)) < d <;> simp only [hh, decide_true, decide_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]

theorem rec_eq {w : Nat} (m : Nat) (args : DivModArgs w) (s : DivModState w) :
    recWords m s.wn (stateBits args s) = stateBits args (divRec m args s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [recWords,stage_eq,divRec_succ]
    have h : (divSubtractShift args s).wn = s.wn-1 := by
      cases args; simp only [divSubtractShift]; split <;> rfl
    rw [← h]; exact ih _

def initBits {w : Nat} (x : Bits (w+w)) :=
  stateBits ⟨(wordInput x).1,(wordInput x).2⟩ (DivModState.init w)

theorem init_real (w : Nat) : realizes (initBits (w:=w)) 0 := by
  have h := realizes_fin_family (fun j : Fin 4 => fun x : Bits (w+w) =>
      wordBits (![ (wordInput x).1,(wordInput x).2,0,0] j)) (fun _ => 0) (by
        intro j; fin_cases j
        · exact realizes_wordLeft _
        · exact realizes_wordRight _
        · exact realizes_const (wordBits (0 : BitVec w))
        · exact realizes_const (wordBits (0 : BitVec w)))
  exact h

theorem rawDivReal (w : Nat) :
    realizes (fun x : Bits (w+w) => recWords w w (initBits x)) (w*(40*(w+1)^3)) := by
  simpa using realizes_comp (init_real w) (rec_real w w w)

theorem rawProj (w : Nat) (i : Fin 4) :
    realizes (fun x : Bits (w+w) => wordBits (pickWord (recWords w w (initBits x)) i)) (w*(40*(w+1)^3)) := by
  simpa using realizes_comp (rawDivReal w) (pick_real (k:=4) (w:=w) i)

theorem div_nonzero (w : Nat) (x : Bits (w+w)) (h : (wordInput x).2 ≠ 0) :
    pickWord (recWords w w (initBits x)) 2 = (wordInput x).1 / (wordInput x).2 ∧
    pickWord (recWords w w (initBits x)) 3 = (wordInput x).1 % (wordInput x).2 := by
  have hp : 0 < (wordInput x).2 := by
    rw [BitVec.lt_def]
    by_contra! hz
    exact h (BitVec.eq_of_toNat_eq (by simpa using hz))
  unfold initBits
  change pickWord (recWords w (DivModState.init w).wn _) 2 = _ ∧
    pickWord (recWords w (DivModState.init w).wn _) 3 = _
  rw [rec_eq]
  unfold stateBits
  simp only [pick_flat, Matrix.cons_val_zero,Matrix.cons_val_succ]
  exact ⟨(udiv_eq_divRec hp).symm,(umod_eq_divRec hp).symm⟩
end SignedTraceExtra
namespace SignedTraceExtra
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr
theorem div_real (w : Nat) :
    realizes (fun x : Bits (w+w) => wordBits ((wordInput x).1 / (wordInput x).2)) (50*(w+1)^5) := by
  have he := realizes_eqConst (realizes_wordRight w) 0
  have hm := realizes_wordMux he (realizes_const (n:=w+w) (wordBits (0 : BitVec w))) (rawProj w 2)
  have eq : (fun x : Bits (w+w) => wordBits (if (wordInput x).2 == 0 then 0 else pickWord (recWords w w (initBits x)) 2)) =
    fun x => wordBits ((wordInput x).1 / (wordInput x).2) := by
    funext x
    by_cases h : (wordInput x).2 = 0
    · simp [h]
    · rw [show ((wordInput x).2 == (0 : BitVec w)) = false by exact beq_eq_false_iff_ne.mpr h]
      simp only [Bool.false_eq_true, ite_false, (div_nonzero w x h).1]
  rw [eq] at hm
  apply realizes_mono hm
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4),Nat.zero_le (w^5)]
theorem mod_real (w : Nat) :
    realizes (fun x : Bits (w+w) => wordBits ((wordInput x).1 % (wordInput x).2)) (50*(w+1)^5) := by
  have he := realizes_eqConst (realizes_wordRight w) 0
  have hm := realizes_wordMux he (realizes_wordLeft w) (rawProj w 3)
  have eq : (fun x : Bits (w+w) => wordBits (if (wordInput x).2 == 0 then (wordInput x).1 else pickWord (recWords w w (initBits x)) 3)) =
    fun x => wordBits ((wordInput x).1 % (wordInput x).2) := by
    funext x
    by_cases h : (wordInput x).2 = 0
    · simp [h]
    · rw [show ((wordInput x).2 == (0 : BitVec w)) = false by exact beq_eq_false_iff_ne.mpr h]
      simp only [Bool.false_eq_true, ite_false, (div_nonzero w x h).2]
  rw [eq] at hm
  apply realizes_mono hm
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4),Nat.zero_le (w^5)]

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

theorem op_0 (w : Nat) : realizes (opBits (w:=w) 0) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal z f); omega

theorem op_1 (w : Nat) : realizes (opBits (w:=w) 1) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_2 (w : Nat) : realizes (opBits (w:=w) 2) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_3 (w : Nat) : realizes (opBits (w:=w) 3) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_4 (w : Nat) : realizes (opBits (w:=w) 4) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_5 (w : Nat) : realizes (opBits (w:=w) 5) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.shiftLeft q.toNat) a b (realizes_wordShl w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_6 (w : Nat) : realizes (opBits (w:=w) 6) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.ushiftRight q.toNat) a b (realizes_wordUshr w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_7 (w : Nat) : realizes (opBits (w:=w) 7) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp (op:=fun p q => p.sshiftRight q.toNat) a b (realizes_wordSshr w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_8 (w : Nat) : realizes (opBits (w:=w) 8) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordAdd w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_9 (w : Nat) : realizes (opBits (w:=w) 9) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordSub w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_10 (w : Nat) : realizes (opBits (w:=w) 10) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp a b (realizes_wordMul w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_11 (w : Nat) : realizes (opBits (w:=w) 11) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp a b (div_real w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_12 (w : Nat) : realizes (opBits (w:=w) 12) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_word_comp a b (mod_real w)) f)
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_13 (w : Nat) : realizes (opBits (w:=w) 13) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_14 (w : Nat) : realizes (opBits (w:=w) 14) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_15 (w : Nat) : realizes (opBits (w:=w) 15) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_16 (w : Nat) : realizes (opBits (w:=w) 16) (60*(w+1)^5) := by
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
  apply realizes_mono hm; nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_17 (w : Nat) : realizes (opBits (w:=w) 17) (60*(w+1)^5) := by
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
  nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_18 (w : Nat) : realizes (opBits (w:=w) 18) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal a (wordBit a 0)); omega

theorem op_19 (w : Nat) : realizes (opBits (w:=w) 19) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal (realizes_const (wordBits (BitVec.ofNat w w))) f); omega

theorem op_20 (w : Nat) : realizes (opBits (w:=w) 20) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal a (realizes_boolEq af bf)); nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem op_21 (w : Nat) : realizes (opBits (w:=w) 21) (60*(w+1)^5) := by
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
  apply realizes_mono (cellReal a (wordPred (f:=fun p q => p.getLsbD q.toNat) a b (realizes_dynamicBit w))); nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w^3), Nat.zero_le (w^4), Nat.zero_le (w^5)]

theorem all_ops (w : Nat) (o : Fin 22) : realizes (opBits (w:=w) o) (60*(w+1)^5) := by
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
  · exact op_18 w
  · exact op_19 w
  · exact op_20 w
  · exact op_21 w
end SignedTraceExtra

namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths
abbrev Bits (n : Nat) := Fin n → Bool

def cellInputs {w regs slots literals : Nat}
    (entry : Configuration w regs) (clock instruction : BitVec w)
    (replies : List (BitVec w)) (constants : Fin literals → Cell w) :
    List (Cell w) :=
  (List.ofFn (fun r : Fin (regs+1) => (entry.1.extractLsb' (r.val*w) w,false)) ++ [(0,entry.2)]) ++
    [(clock,false),(instruction,false)] ++
      List.ofFn (fun i : Fin slots => match replies[i.val]? with
        | none => (0,false)
        | some response => (response,true)) ++ List.ofFn constants

@[simp] theorem cellInputs_length {w regs slots literals : Nat}
    (entry : Configuration w regs) (clock instruction : BitVec w)
    (replies : List (BitVec w)) (constants : Fin literals → Cell w) :
    (cellInputs (slots:=slots) entry clock instruction replies constants).length =
      regs+4+slots+literals := by
  simp [cellInputs]; omega

def evalAt {w regs slots literals : Nat} (entry : Configuration w regs)
    (clock instruction : BitVec w) (replies : List (BitVec w))
    (constants : Fin literals → Cell w) (e : Expr (regs+4+slots+literals)) : Cell w :=
  evaluate (cellInputs (slots:=slots) entry clock instruction replies constants) e

def packCells {w n : Nat} (cells : Fin n → Cell w) : Bits (n*(w+1)) :=
  flatten (fun i => encode (cells i))

@[simp] theorem inputCell_packCells {w n : Nat} (cells : Fin n → Cell w) (i : Fin n) :
    inputCell (packCells cells) i = cells i := by
  simp [inputCell,packCells]

theorem exprBits_packCells {w n : Nat} (cells : Fin n → Cell w) (e : Expr n) :
    exprBits (w:=w) e (packCells cells) = encode (evaluate (List.ofFn cells) e) := by
  have h : inputCell (packCells cells) = cells := funext (inputCell_packCells cells)
  simp [exprBits,h]

theorem expr_comp_cells {n w p : Nat} (cells : Bits p → Fin n → Cell w)
    (B : Fin n → Nat) (h : ∀ i, realizes (fun x => encode (cells x i)) (B i))
    (c : Fin 22 → Nat) (hop : ∀ o, realizes (opBits (w:=w) o) (c o))
    (e : Expr n) :
    realizes (fun x => encode (evaluate (List.ofFn (cells x)) e))
      ((∑ i, B i) + exprBudget c e) := by
  have hi := realizes_fin_family (fun i x => encode (cells x i)) B h
  have he := expression_realizes c hop e
  have hh := realizes_comp hi he
  change realizes (fun x => exprBits e (packCells (cells x))) _ at hh
  simpa only [exprBits_packCells] using hh

theorem pathEval_success {w regs n : Nat} (slots : Nat)
    (ev : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (rd : List (Event w) → Word w → Word w)
    (t : Processor regs n) (st : RunState w) (p : SignedTracePaths.Path regs n)
    (hp : p ∈ paths t) (z : Configuration w regs × List (Event w))
    (hz : pathEval slots ev choice rd p st = some z) :
    runTree slots ev choice rd t st = some z := by
  induction t generalizing st p with
  | mk a f ih =>
    rcases a with (assignment|tail)
    · simp [paths,WType.elim] at hp
      subst p
      simpa [runTree,WType.elim,pathEval,replay] using hz
    · rcases tail with (guard|tail)
      · simp only [paths,WType.elim,List.mem_append,List.mem_map] at hp
        rcases hp with (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
        · rw [pathEval_prefix] at hz
          by_cases h : (ev st.1 guard).2 = false
          · simp [move,h] at hz
            simpa [runTree,WType.elim,h] using ih false st q hq hz
          · simp [move,h] at hz
        · rw [pathEval_prefix] at hz
          by_cases h : (ev st.1 guard).2 = true
          · simp [move,h] at hz
            simpa [runTree,WType.elim,h] using ih true st q hq hz
          · simp [move,h] at hz
      · rcases tail with (addr|maybe)
        · simp only [paths,WType.elim,List.mem_map] at hp
          obtain ⟨q,hq,rfl⟩ := hp
          rw [pathEval_prefix] at hz
          cases hm : move slots ev choice rd (.access addr none) st with
          | none => simp [hm] at hz
          | some st' =>
            simp [hm] at hz
            simpa [runTree,WType.elim,hm] using ih () st' q hq hz
        · cases maybe with
          | none =>
            simp only [paths,WType.elim,List.mem_map] at hp
            obtain ⟨q,hq,rfl⟩ := hp
            rw [pathEval_prefix] at hz
            cases hm : move slots ev choice rd .guess st with
            | none => simp [hm] at hz
            | some st' =>
              simp [hm] at hz
              simpa [runTree,WType.elim,hm] using ih () st' q hq hz
          | some aw =>
            rcases aw with ⟨addr,word⟩
            simp only [paths,WType.elim,List.mem_map] at hp
            obtain ⟨q,hq,rfl⟩ := hp
            rw [pathEval_prefix] at hz
            cases hm : move slots ev choice rd (.access addr (some word)) st with
            | none => simp [hm] at hz
            | some st' =>
              simp [hm] at hz
              simpa [runTree,WType.elim,hm] using ih () st' q hq hz

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

/-- Fixed action paths have static progress counts; an invalid path still has
a total symbolic state, but its validity bit prevents it from being accepted. -/
def totalMove {w n : Nat} (slots : Nat) (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : Nat → Word w)
    (a : Action n) (st : RunState w) : Bool × RunState w :=
  match a with
  | .guard e b => ((ev st.1 e).2 == b,st)
  | .access address written =>
    let addr := (ev st.1 address).1
    let old := readOld st.2.1.length
    let value := written.map (fun e => (ev st.1 e).1)
    let response := if value.isSome then 0 else old
    (decide (st.2.1.length < slots),
      (st.1 ++ [response], st.2.1 ++ [(addr,old,value)], st.2.2))
  | .guess =>
    (!st.2.2 && choice.isSome,(st.1 ++ [choice.getD 0],st.2.1,true))

theorem move_total {w n : Nat} (slots : Nat) (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : Nat → Word w)
    (a : Action n) (st : RunState w) :
    move slots ev choice (fun events _ => readOld events.length) a st =
      if (totalMove slots ev choice readOld a st).1 then
        some (totalMove slots ev choice readOld a st).2 else none := by
  cases a with
  | guard e b => simp [move,totalMove]
  | access address written =>
    by_cases h : st.2.1.length < slots <;> simp [move,totalMove,h]
  | guess =>
    rcases st with ⟨replies,events,used⟩
    cases used <;> cases choice <;> rfl

def totalReplay {w n : Nat} (slots : Nat) (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : Nat → Word w) :
    List (Action n) → RunState w → Bool × RunState w
  | [],st => (true,st)
  | a::as,st =>
    let next := totalMove slots ev choice readOld a st
    let rest := totalReplay slots ev choice readOld as next.2
    (next.1 && rest.1, rest.2)

theorem replay_total {w n : Nat} (slots : Nat) (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (readOld : Nat → Word w)
    (as : List (Action n)) (st : RunState w) :
    replay slots ev choice (fun events _ => readOld events.length) as st =
      if (totalReplay slots ev choice readOld as st).1 then
        some (totalReplay slots ev choice readOld as st).2 else none := by
  induction as generalizing st with
  | nil => rfl
  | cons a as ih =>
    simp only [replay,move_total,totalReplay]
    by_cases h : (totalMove slots ev choice readOld a st).1 = true
    · simp [h,ih]
    · simp [Bool.eq_false_iff.mpr h]

def replyCount {n : Nat} : List (Action n) → Nat
  | [] => 0
  | .guard _ _ :: as => replyCount as
  | .access _ _ :: as => 1+replyCount as
  | .guess :: as => 1+replyCount as

def accessCount {n : Nat} : List (Action n) → Nat
  | [] => 0
  | .guard _ _ :: as => accessCount as
  | .access _ _ :: as => 1+accessCount as
  | .guess :: as => accessCount as

theorem totalReplay_lengths {w n : Nat} (slots : Nat)
    (ev : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (rd : Nat → Word w) (as : List (Action n)) (st : RunState w) :
    (totalReplay slots ev choice rd as st).2.1.length = st.1.length + replyCount as ∧
    (totalReplay slots ev choice rd as st).2.2.1.length = st.2.1.length + accessCount as := by
  induction as generalizing st with
  | nil => simp [totalReplay,replyCount,accessCount]
  | cons a as ih =>
    simp only [totalReplay]
    rw [(ih _).1,(ih _).2]
    cases a <;> simp [totalMove, replyCount,accessCount] <;> omega

def checkedPath {w regs n slots : Nat} (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (rd : Nat → Word w)
    (record : Fin slots → SignedTraceLocalChecks.Access w)
    (out : Configuration w regs) (p : SignedTracePaths.Path regs n) (st : RunState w) : Bool :=
  let z := totalReplay slots ev choice rd p.1 st
  z.1 && (z.2.2.2 == choice.isSome) &&
    (((registerState (fun r => (ev z.2.1 (p.2.1 r)).1)), (ev z.2.1 p.2.2).2) == out) &&
    SignedTraceLocalChecks.rowEventCheck record z.2.2.1

theorem checkedPath_spec {w regs n slots : Nat} (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (rd : Nat → Word w)
    (record : Fin slots → SignedTraceLocalChecks.Access w)
    (out : Configuration w regs) (p : SignedTracePaths.Path regs n) (st : RunState w) :
    checkedPath ev choice rd record out p st = true ↔
    ∃ events, SignedTraceLocalChecks.rowEventCheck record events = true ∧
      pathEval slots ev choice (fun events _ => rd events.length) p st = some (out,events) := by
  simp only [checkedPath,pathEval,replay_total]
  cases h : (totalReplay slots ev choice rd p.1 st).1
  · simp
  · simp only [ite_true, Option.bind_some, finish, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    by_cases hg : (totalReplay slots ev choice rd p.1 st).2.2.2 = choice.isSome
    · simp [hg]
      aesop
    · simp [hg]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

def checkedTree {w regs n slots : Nat} (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (rd : Nat → Word w)
    (record : Fin slots → SignedTraceLocalChecks.Access w)
    (out : Configuration w regs) (t : Processor regs n) (st : RunState w) : Bool :=
  (paths t).any (fun p => checkedPath ev choice rd record out p st)

theorem checkedTree_spec {w regs n slots : Nat} (ev : List (Word w) → Expr n → Cell w)
    (choice : Option (Word w)) (rd : Nat → Word w)
    (record : Fin slots → SignedTraceLocalChecks.Access w)
    (out : Configuration w regs) (t : Processor regs n) (st : RunState w) :
    checkedTree ev choice rd record out t st = true ↔
    ∃ events, SignedTraceLocalChecks.rowEventCheck record events = true ∧
      runTree slots ev choice (fun events _ => rd events.length) t st =
        some (out,events) := by
  simp only [checkedTree,List.any_eq_true,checkedPath_spec]
  constructor
  · rintro ⟨p,hp,events,hcheck,hp'⟩
    exact ⟨events,hcheck,pathEval_success slots ev choice _ t _ p hp _ hp'⟩
  · rintro ⟨events,hcheck,hrun⟩
    rw [runTree_paths] at hrun
    obtain ⟨p,hp,hp'⟩ := List.exists_of_findSome?_eq_some hrun
    exact ⟨p,hp,events,hcheck,hp'⟩

/-- Fixed-index word slice is a wiring-only circuit even when the slice
extends beyond the end of the source row, where the exact semantics pads zero. -/
theorem realizes_slice {n w : Nat} (start : Nat) :
    realizes (fun (x : Bits n) => wordBits ((SignedTraceCircuit.pack x).extractLsb' start w)) 0 := by
  have h (i : Fin w) : realizes (fun (x : Bits n) (_ : Fin 1) =>
    wordBits ((SignedTraceCircuit.pack x).extractLsb' start w) i) 0 := by
    by_cases hi : start+i.val < n
    · have he : (fun (x : Bits n) (_ : Fin 1) =>
        wordBits ((SignedTraceCircuit.pack x).extractLsb' start w) i) =
        fun x _ => x ⟨start+i.val,hi⟩ := by
          funext x j
          simp only [wordBits,BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and]
          exact pack_bit x ⟨start+i.val,hi⟩
      rw [he]
      exact realizes_input (fun _ => ⟨_,hi⟩)
    · have he : (fun (x : Bits n) (_ : Fin 1) =>
        wordBits ((SignedTraceCircuit.pack x).extractLsb' start w) i) =
        fun _ _ => false := by
          funext x j
          simp only [wordBits,BitVec.getLsbD_extractLsb',i.isLt,decide_true,Bool.true_and]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
      rw [he]
      exact realizes_const _
  simpa using realizes_fan _ 0 h

theorem realizes_cell_pair {n w A B : Nat} (word : Bits n → BitVec w)
    (flag : Bits n → Bool) (hw : realizes (fun x => wordBits (word x)) A)
    (hb : realizes (fun x (_ : Fin 1) => flag x) B) :
    realizes (fun x => encode (word x,flag x)) (A+B) := by
  have h := realizes_parallel hw hb
  convert h using 1
  funext x i
  refine Fin.lastCases ?_ ?_ i
  · rw [show Fin.last w = Fin.natAdd w (0 : Fin 1) by ext; simp]
    rw [Fin.append_right]
    simp [encode, ← show Fin.last w = Fin.natAdd w (0 : Fin 1) by ext; simp]
  · intro j
    rw [show j.castSucc = Fin.castAdd 1 j by rfl, Fin.append_left]
    simp [encode,wordBits, ← show j.castSucc = Fin.castAdd 1 j by rfl]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths
abbrev RowWidth (w regs slots : Nat) := 4+2*w+2*((regs+1)*w)+slots*(2+4*w)
abbrev Row (w regs slots : Nat) := BitVec (RowWidth w regs slots)

def entry {w regs slots : Nat} (r : Row w regs slots) : Configuration w regs :=
  (r.extractLsb' (4+2*w) ((regs+1)*w),r.getLsbD (2+w))
def exit {w regs slots : Nat} (r : Row w regs slots) : Configuration w regs :=
  (r.extractLsb' (4+2*w+(regs+1)*w) ((regs+1)*w),r.getLsbD (3+w))
def record {w regs slots : Nat} (r : Row w regs slots) (j : Nat) :
    SignedTraceLocalChecks.Access w :=
  r.extractLsb' (4+2*w+2*((regs+1)*w)+j*(2+4*w)) (2+4*w)
def oldWord {w regs slots : Nat} (r : Row w regs slots) (j : Nat) : Word w :=
  (record (w:=w) (regs:=regs) (slots:=slots) r j).extractLsb' (2+2*w) w
def rowChoice {w regs slots : Nat} (r : Row w regs slots) : Option (Word w) :=
  if r.getLsbD 1 then some (r.extractLsb' 2 w) else none

def halted {w regs slots literals : Nat} (constants : Fin literals → Cell w)
    (e : Expr (regs+4+slots+literals)) (config : Configuration w regs) : Bool :=
  (evalAt (slots:=slots) config 0 0 [] constants e).2

def accepted {w regs slots literals : Nat} (constants : Fin literals → Cell w)
    (haltExpr acceptExpr : Expr (regs+4+slots+literals))
    (config : Configuration w regs) : Bool :=
  halted (slots:=slots) constants haltExpr config &&
    (evalAt (slots:=slots) config 0 0 [] constants acceptExpr).2

def instructionRun {w regs slots literals : Nat} (constants : Fin literals → Cell w)
    (processor : Processor regs (regs+4+slots+literals))
    (haltExpr : Expr (regs+4+slots+literals)) (r : Row w regs slots) :
    Result w regs :=
  let config := entry (w:=w) (regs:=regs) (slots:=slots) r
  let pc := config.1.extractLsb' 0 w
  let clock := r.extractLsb' (4+w) w
  let rd := oldWord (w:=w) (regs:=regs) (slots:=slots) r
  let inst := rd 0
  let choice := rowChoice (w:=w) (regs:=regs) (slots:=slots) r
  if halted (slots:=slots) constants haltExpr config then none
  else runTree slots (fun replies => evalAt (slots:=slots) config clock inst replies constants)
    choice (fun earlier _ => rd earlier.length) processor ([],[(pc,inst,none)],false)

def localRowCheck {w regs slots literals : Nat} (constants : Fin literals → Cell w)
    (processor : Processor regs (regs+4+slots+literals))
    (haltExpr : Expr (regs+4+slots+literals)) (r : Row w regs slots) (step : Nat) : Bool :=
  let config := entry (w:=w) (regs:=regs) (slots:=slots) r
  let pc := config.1.extractLsb' 0 w
  let clock := r.extractLsb' (4+w) w
  let rd := oldWord (w:=w) (regs:=regs) (slots:=slots) r
  let inst := rd 0
  let choice := rowChoice (w:=w) (regs:=regs) (slots:=slots) r
  (clock.toNat == step) && (r.getLsbD 1 || r.extractLsb' 2 w == 0) &&
    !halted (slots:=slots) constants haltExpr config &&
    checkedTree (slots:=slots) (fun replies => evalAt (slots:=slots) config clock inst replies constants)
      choice rd (fun j => record (w:=w) (regs:=regs) (slots:=slots) r j.val)
      (exit (w:=w) (regs:=regs) (slots:=slots) r) processor ([],[(pc,inst,none)],false)

theorem localRowCheck_spec {w regs slots literals : Nat} (constants : Fin literals → Cell w)
    (processor : Processor regs (regs+4+slots+literals))
    (haltExpr : Expr (regs+4+slots+literals)) (r : Row w regs slots) (step : Nat) :
    localRowCheck constants processor haltExpr r step = true ↔
    (r.extractLsb' (4+w) w).toNat = step ∧
      (r.getLsbD 1 = false → r.extractLsb' 2 w = 0) ∧
      ∃ events, SignedTraceLocalChecks.rowEventCheck
        (fun j : Fin slots => record (w:=w) (regs:=regs) (slots:=slots) r j.val) events = true ∧
        instructionRun constants processor haltExpr r =
          some (exit (w:=w) (regs:=regs) (slots:=slots) r,events) := by
  simp only [localRowCheck, instructionRun, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true, checkedTree_spec]
  cases h : halted (slots:=slots) constants haltExpr (entry (w:=w) (regs:=regs) (slots:=slots) r) <;>
    cases hg : r.getLsbD 1 <;> simp [h,hg, and_assoc]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem foldl_weighted {α : Type} (f : α → Nat) (xs : List α) (z : Nat) :
    xs.foldl (fun acc x => acc + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a as ih => simp [ih,Nat.add_assoc]

theorem word_toNat_bits {w : Nat} (x : Word w) :
    x.toNat = ∑ i : Fin w, if x.getLsbD i.val then 2^i.val else 0 := by
  have h := congrArg BitVec.toNat (pack_inverse x)
  change (packNat (fun i : Fin w => x.getLsbD i.val)) % 2^w = x.toNat at h
  rw [Nat.mod_eq_of_lt (packNat_lt _)] at h
  exact h.symm

theorem registerState_bits {w regs : Nat} (f : Fin (regs+1) → Word w) :
    wordBits (registerState f) = flatten (fun j => wordBits (f j)) := by
  let z := flatten (fun j => wordBits (f j))
  have hn : packNat z = ∑ r : Fin (regs+1), (f r).toNat * 2^(r.val*w) := by
    unfold packNat
    calc
      _ = ∑ p : Fin (regs+1) × Fin w, if z (finProdFinEquiv p) then 2^(finProdFinEquiv p).val else 0 := by
        exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro r _
        rw [word_toNat_bits (f r),Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show z (finProdFinEquiv (r,i)) = (f r).getLsbD i.val from flatten_pair _ _ _]
        change (if (f r).getLsbD i.val then 2^(i.val+w*r.val) else 0) = _
        rw [pow_add]
        split <;> simp_all [Nat.mul_comm]
  have hs : registerState f = SignedTraceCircuit.pack z := by
    unfold registerState SignedTraceCircuit.pack
    rw [foldl_weighted]
    rw [List.map_ofFn,List.sum_ofFn,Nat.zero_add]
    change BitVec.ofNat _ (∑ r : Fin (regs+1), (f r).toNat * 2^(r.val*w)) = _
    rw [← hn]
  rw [hs]
  exact funext (pack_bit z)

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths
/-- The reviewed curried WType runner, with exact assignment/guard/access/guess
clauses. This is the accepted evaluator before the named path refactor. -/
def runRaw {w regs n : Nat} (slots : Nat)
    (ev : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (readOld : List (Event w) → Word w → Word w) (processor : Processor regs n) :
    List (Word w) → List (Event w) → Bool → Result w regs :=
  WType.elim (List (Word w) → List (Event w) → Bool → Result w regs)
    (fun (node : Σ a : StepLabel regs n, StepArity a → (List (Word w) → List (Event w) → Bool → Result w regs))
      replies events usedGuess =>
      let readExpr := ev replies
      let access (next : List (Word w) → List (Event w) → Bool → Result w regs)
          (address : Word w) (written : Option (Word w)) : Result w regs :=
        if events.length < slots then
          let old := readOld events address
          let response := if written.isSome then 0 else old
          next (replies ++ [response]) (events ++ [(address,old,written)]) usedGuess
        else none
      match node with
      | ⟨.inl (nextRegisters,nextSign),_⟩ =>
        if usedGuess = choice.isSome then
          some ((registerState (fun r => (readExpr (nextRegisters r)).1),(readExpr nextSign).2),events)
        else none
      | ⟨.inr (.inl guard),next⟩ => next (readExpr guard).2 replies events usedGuess
      | ⟨.inr (.inr (.inl address)),next⟩ => access (next ()) (readExpr address).1 none
      | ⟨.inr (.inr (.inr (some (address,word)))),next⟩ =>
        access (next ()) (readExpr address).1 (some (readExpr word).1)
      | ⟨.inr (.inr (.inr none)),next⟩ =>
        match usedGuess,choice with
        | false,some word => next () (replies ++ [word]) events true
        | _,_ => none) processor

theorem runRaw_eq_tree {w regs n : Nat} (slots : Nat)
    (ev : List (Word w) → Expr n → Cell w) (choice : Option (Word w))
    (rd : List (Event w) → Word w → Word w) (processor : Processor regs n)
    (replies : List (Word w)) (events : List (Event w)) (used : Bool) :
    runRaw slots ev choice rd processor replies events used =
      runTree slots ev choice rd processor (replies,events,used) := by
  induction processor generalizing replies events used with
  | mk a f ih =>
    rcases a with (asg|tail)
    · rcases asg with ⟨regs,sign⟩
      rfl
    · rcases tail with (guard|tail)
      · simpa [runRaw,runTree,WType.elim] using ih ((ev replies guard).2) replies events used
      · rcases tail with (address|maybe)
        · by_cases h : events.length < slots
          · simpa [runRaw,runTree,WType.elim,move,h] using ih () (replies ++ [rd events (ev replies address).1]) (events ++ [((ev replies address).1,rd events (ev replies address).1,none)]) used
          · simp [runRaw,runTree,WType.elim,move,h]
        · cases maybe with
          | none =>
            cases used <;> cases choice <;> simp [runRaw,runTree,WType.elim,move]
            rename_i value
            simpa [runRaw,runTree,move] using ih () (replies ++ [value]) events true
          | some aw =>
            rcases aw with ⟨address,word⟩
            by_cases h : events.length < slots
            · simpa [runRaw,runTree,WType.elim,move,h] using ih () (replies ++ [(0 : Word w)]) (events ++ [((ev replies address).1,rd events (ev replies address).1,some (ev replies word).1)]) used
            · simp [runRaw,runTree,WType.elim,move,h]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

/-- Uniform width-polynomial gates; the coefficient depends on a fixed
symbolic function family but not on width or its input. -/
def Poly {n m : Nat → Nat} (d : Nat)
    (f : ∀ w, Bits (n w) → Bits (m w)) : Prop :=
  ∃ A : Nat, ∀ w, realizes (f w) (A*(w+1)^d)

theorem poly_const {n m : Nat → Nat} (d : Nat) (v : ∀ w, Bits (m w)) :
    Poly (n:=n) d (fun w _ => v w) :=
  ⟨0,fun w => by simpa using realizes_const (n:=n w) (v w)⟩

theorem poly_comp {n m p : Nat → Nat} {d : Nat}
    {f : ∀ w, Bits (n w) → Bits (m w)} {g : ∀ w, Bits (m w) → Bits (p w)}
    (hf : Poly d f) (hg : Poly d g) : Poly d (fun w x => g w (f w x)) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,fun w => ?_⟩
  rw [Nat.add_mul]
  exact realizes_comp (hA w) (hB w)

theorem poly_parallel {n m p : Nat → Nat} {d : Nat}
    {f : ∀ w, Bits (n w) → Bits (m w)} {g : ∀ w, Bits (n w) → Bits (p w)}
    (hf : Poly d f) (hg : Poly d g) :
    Poly (n:=n) (m:=fun w => m w+p w) d (fun w x => Fin.append (f w x) (g w x)) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,fun w => ?_⟩
  rw [Nat.add_mul]
  exact realizes_parallel (hA w) (hB w)

theorem poly_select {n m p : Nat → Nat} {d : Nat}
    {f : ∀ w, Bits (n w) → Bits (m w)}
    (hf : Poly d f) (sel : ∀ w, Fin (p w) → Fin (m w)) :
    Poly d (fun w x i => f w x (sel w i)) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A,fun w => realizes_select (hA w) (sel w)⟩

theorem poly_family {n m : Nat → Nat} {d k : Nat}
    (fs : Fin k → ∀ w, Bits (n w) → Bits (m w))
    (hfs : ∀ i, Poly d (fs i)) :
    Poly (n:=n) (m:=fun w => k*m w) d (fun w x => flatten (fun i => fs i w x)) := by
  classical
  choose A hA using hfs
  refine ⟨∑ i, A i,fun w => ?_⟩
  rw [Finset.sum_mul]
  exact realizes_fin_family (fun i => fs i w) (fun i => A i*(w+1)^d) (fun i => hA i w)

theorem poly_expr {n : Nat → Nat} {cells d : Nat}
    (c : Fin 22 → Nat) (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (inputs : Fin cells → ∀ w, Bits (n w) → Cell w)
    (h : ∀ i, Poly d (fun w x => encode (inputs i w x)))
    (e : Expr cells) :
    Poly d (fun w x => encode (evaluate (List.ofFn (fun i => inputs i w x)) e)) := by
  have h1 := poly_family (fun i w x => encode (inputs i w x)) h
  have h2 : Poly (n:=fun w => cells*(w+1)) d (fun w => exprBits (w:=w) e) :=
    ⟨exprBudget c e, expression_poly c d hop e⟩
  have h3 := poly_comp h1 h2
  have hm : (fun w (x : Bits (n w)) => exprBits (w:=w) e
      (flatten (fun i => encode (inputs i w x)))) =
      (fun w x => encode (evaluate (List.ofFn (fun i => inputs i w x)) e)) := by
    funext w x
    exact exprBits_packCells _ _
  rw [hm] at h3
  exact h3

theorem poly_slice {n m : Nat → Nat} (d : Nat) (start : Nat → Nat) :
    Poly (n:=n) (m:=m) d
      (fun w x => wordBits ((SignedTraceCircuit.pack x).extractLsb' (start w) (m w))) :=
  ⟨0,fun w => by simpa using realizes_slice (n:=n w) (w:=m w) (start w)⟩

theorem poly_cell {n : Nat → Nat} {d : Nat}
    (word : ∀ w, Bits (n w) → Word w) (flag : ∀ w, Bits (n w) → Bool)
    (hw : Poly d (fun w x => wordBits (word w x)))
    (hb : Poly d (fun w x (_ : Fin 1) => flag w x)) :
    Poly d (fun w x => encode (word w x,flag w x)) := by
  obtain ⟨A,hA⟩ := hw
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B,fun w => ?_⟩
  rw [Nat.add_mul]
  exact realizes_cell_pair _ _ (hA w) (hB w)

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

abbrev WordFamily (n : Nat → Nat) := ∀ w, Bits (n w) → Word w
abbrev BoolFamily (n : Nat → Nat) := ∀ w, Bits (n w) → Bool
abbrev CellFamily (n : Nat → Nat) := ∀ w, Bits (n w) → Cell w
def PWord {n : Nat → Nat} (d : Nat) (f : WordFamily n) : Prop :=
  Poly d (fun w x => wordBits (f w x))
def PBool {n : Nat → Nat} (d : Nat) (f : BoolFamily n) : Prop :=
  Poly d (fun w x (_ : Fin 1) => f w x)
def PCell {n : Nat → Nat} (d : Nat) (f : CellFamily n) : Prop :=
  Poly d (fun w x => encode (f w x))

theorem pword_const {n : Nat → Nat} (d : Nat) (v : ∀ w, Word w) :
    PWord (n:=n) d (fun w _ => v w) := poly_const d (fun w => wordBits (v w))
theorem pbool_const {n : Nat → Nat} (d : Nat) (v : ∀ w, Bool) :
    PBool (n:=n) d (fun w _ => v w) := poly_const d (fun w _ => v w)
theorem pcell_const {n : Nat → Nat} (d : Nat) (v : ∀ w, Cell w) :
    PCell (n:=n) d (fun w _ => v w) := poly_const d (fun w => encode (v w))
theorem pcell_pair {n : Nat → Nat} {d : Nat} {f : WordFamily n} {g : BoolFamily n}
    (hf : PWord d f) (hg : PBool d g) : PCell d (fun w x => (f w x,g w x)) :=
  poly_cell f g hf hg
theorem pcell_word {n : Nat → Nat} {d : Nat} {f : CellFamily n}
    (hf : PCell d f) : PWord d (fun w x => (f w x).1) := by
  have h := poly_select hf (fun w (i : Fin w) => i.castSucc)
  have he : (fun w (x : Bits (n w)) (i : Fin w) => encode (f w x) i.castSucc) =
      (fun w x => wordBits (f w x).1) := by funext w x i; simp [encode,wordBits]
  rw [he] at h
  exact h
theorem pcell_flag {n : Nat → Nat} {d : Nat} {f : CellFamily n}
    (hf : PCell d f) : PBool d (fun w x => (f w x).2) := by
  have h := poly_select hf (fun w (_ : Fin 1) => Fin.last w)
  unfold PBool
  convert h using 2
  simp [encode]

def inputFamilies {n : Nat → Nat} {regs slots literals : Nat}
    (reg : Fin (regs+1) → WordFamily n) (sign : BoolFamily n)
    (clock inst : WordFamily n) (replies : List (WordFamily n))
    (constants : ∀ w, Fin literals → Cell w) : List (CellFamily n) :=
  List.ofFn (fun r w x => (reg r w x,false)) ++ [(fun w x => (0,sign w x))] ++
    [(fun w x => (clock w x,false)),(fun w x => (inst w x,false))] ++
    List.ofFn (fun j : Fin slots => match replies[j.val]? with
      | none => (fun _ _ => (0,false))
      | some response => (fun w x => (response w x,true))) ++
    List.ofFn (fun i w _ => constants w i)

@[simp] theorem inputFamilies_length {n : Nat → Nat} {regs slots literals : Nat}
    (reg : Fin (regs+1) → WordFamily n) (sign : BoolFamily n)
    (clock inst : WordFamily n) (replies : List (WordFamily n))
    (constants : ∀ w, Fin literals → Cell w) :
    (inputFamilies (slots:=slots) reg sign clock inst replies constants).length =
      regs+4+slots+literals := by simp [inputFamilies]; omega

theorem inputFamilies_poly {n : Nat → Nat} {regs slots literals d : Nat}
    (reg : Fin (regs+1) → WordFamily n) (sign : BoolFamily n)
    (clock inst : WordFamily n) (replies : List (WordFamily n))
    (constants : ∀ w, Fin literals → Cell w)
    (hr : ∀ i, PWord d (reg i)) (hs : PBool d sign)
    (hc : PWord d clock) (hi : PWord d inst)
    (hp : ∀ r ∈ replies, PWord d r) :
    ∀ f ∈ inputFamilies (slots:=slots) reg sign clock inst replies constants, PCell d f := by
  intro f hf
  simp only [inputFamilies,List.mem_append,List.mem_singleton,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_ofFn] at hf
  rcases hf with ((((⟨i,rfl⟩|rfl)|(rfl|rfl))|⟨j,rfl⟩)|⟨i,rfl⟩)
  · exact pcell_pair (hr _) (pbool_const _ _)
  · exact pcell_pair (pword_const _ _) hs
  · exact pcell_pair hc (pbool_const _ _)
  · exact pcell_pair hi (pbool_const _ _)
  · cases h : replies[j.val]? with
    | none => exact pcell_const _ _
    | some r =>
      exact pcell_pair (hp r (List.mem_of_getElem? h)) (pbool_const _ _)
  · exact pcell_const _ _

theorem evalMap_inputFamilies {n : Nat → Nat} {regs slots literals : Nat}
    (entry : ∀ w, Bits (n w) → Configuration w regs)
    (clock inst : WordFamily n) (replies : List (WordFamily n))
    (constants : ∀ w, Fin literals → Cell w) (w : Nat) (x : Bits (n w)) :
    (inputFamilies (regs:=regs) (slots:=slots) (fun r w x => (entry w x).1.extractLsb' (r.val*w) w)
      (fun w x => (entry w x).2) clock inst replies constants).map (fun f => f w x) =
    cellInputs (slots:=slots) (entry w x) (clock w x) (inst w x)
      (replies.map (fun f => f w x)) (constants w) := by
  simp only [inputFamilies,cellInputs,List.map_append,List.map_cons,List.map_nil,
    List.map_ofFn,Function.comp_def]
  congr 3
  funext j
  rw [List.getElem?_map]
  cases replies[j.val]? <;> rfl

theorem poly_evalAt {n : Nat → Nat} {regs slots literals d : Nat}
    (c : Fin 22 → Nat) (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (entry : ∀ w, Bits (n w) → Configuration w regs)
    (clock inst : WordFamily n) (replies : List (WordFamily n))
    (constants : ∀ w, Fin literals → Cell w)
    (hr : ∀ r : Fin (regs+1), PWord d (fun w x => (entry w x).1.extractLsb' (r.val*w) w))
    (hs : PBool d (fun w x => (entry w x).2))
    (hc : PWord d clock) (hi : PWord d inst)
    (hp : ∀ r ∈ replies, PWord d r)
    (e : Expr (regs+4+slots+literals)) :
    PCell d (fun w x => evalAt (slots:=slots) (entry w x) (clock w x) (inst w x)
      (replies.map (fun f => f w x)) (constants w) e) := by
  let fs := inputFamilies (regs:=regs) (slots:=slots) (fun r w x => (entry w x).1.extractLsb' (r.val*w) w)
      (fun w x => (entry w x).2) clock inst replies constants
  have hlen : fs.length = regs+4+slots+literals := inputFamilies_length _ _ _ _ _ _
  let inputs (i : Fin (regs+4+slots+literals)) := fs[i.val]'(by rw [hlen]; exact i.isLt)
  have hp' : ∀ i, PCell d (inputs i) := fun i =>
    inputFamilies_poly (slots:=slots) _ _ _ _ _ _ hr hs hc hi hp _ (List.getElem_mem _)
  have h := poly_expr c hop inputs hp' e
  have he (w : Nat) (x : Bits (n w)) :
    List.ofFn (fun i => inputs i w x) = fs.map (fun f => f w x) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [inputs]
  simp only [he,fs,evalMap_inputFamilies] at h
  exact h

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem pbool_and {n : Nat → Nat} {d : Nat} {a b : BoolFamily n}
    (ha : PBool d a) (hb : PBool d b) : PBool d (fun w x => a w x && b w x) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B+1,fun w => ?_⟩
  apply realizes_mono (realizes_and (hA w) (hB w))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have h := Nat.one_le_pow d (w+1) (by omega)
  omega
theorem pbool_or {n : Nat → Nat} {d : Nat} {a b : BoolFamily n}
    (ha : PBool d a) (hb : PBool d b) : PBool d (fun w x => a w x || b w x) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B+1,fun w => ?_⟩
  apply realizes_mono (realizes_or (hA w) (hB w))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have h := Nat.one_le_pow d (w+1) (by omega)
  omega
theorem pbool_not {n : Nat → Nat} {d : Nat} {a : BoolFamily n}
    (ha : PBool d a) : PBool d (fun w x => !a w x) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨A+1,fun w => ?_⟩
  apply realizes_mono (realizes_not (hA w))
  rw [Nat.add_mul,Nat.one_mul]
  have h := Nat.one_le_pow d (w+1) (by omega)
  omega
theorem pbool_eq {n : Nat → Nat} {d : Nat} {a b : BoolFamily n}
    (ha : PBool d a) (hb : PBool d b) : PBool d (fun w x => a w x == b w x) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B+1,fun w => ?_⟩
  apply realizes_mono (realizes_boolEq (hA w) (hB w))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have h := Nat.one_le_pow d (w+1) (by omega)
  omega

abbrev EventFamily (n : Nat → Nat) :=
  WordFamily n × WordFamily n × Option (WordFamily n)
abbrev RunFamily (n : Nat → Nat) := List (WordFamily n) × List (EventFamily n) × Bool
def eventEval {n : Nat → Nat} (e : EventFamily n) (w : Nat) (x : Bits (n w)) : Event w :=
  (e.1 w x,e.2.1 w x,e.2.2.map (fun f => f w x))
def runEval {n : Nat → Nat} (st : RunFamily n) (w : Nat) (x : Bits (n w)) : RunState w :=
  (st.1.map (fun f => f w x),st.2.1.map (fun e => eventEval e w x),st.2.2)
def PEvent {n : Nat → Nat} (d : Nat) (e : EventFamily n) : Prop :=
  PWord d e.1 ∧ PWord d e.2.1 ∧ ∀ f ∈ e.2.2, PWord d f
def PRun {n : Nat → Nat} (d : Nat) (st : RunFamily n) : Prop :=
  (∀ f ∈ st.1, PWord d f) ∧ (∀ e ∈ st.2.1, PEvent d e)

def totalMoveFamily {n : Nat → Nat} {cells : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) (a : Action cells) (st : RunFamily n) :
    BoolFamily n × RunFamily n :=
  match a with
  | .guard e b => ((fun w x => (ev st.1 e w x).2 == b),st)
  | .access address written =>
    let addr := fun w x => (ev st.1 address w x).1
    let old := rd st.2.1.length
    let value := written.map (fun e w x => (ev st.1 e w x).1)
    let response := if value.isSome then (fun w _ => (0 : Word w)) else old
    ((fun _ _ => decide (st.2.1.length < slots)),
      (st.1 ++ [response],st.2.1 ++ [(addr,old,value)],st.2.2))
  | .guess =>
    ((fun w x => !st.2.2 && guessFlag w x),
      (st.1 ++ [guessValue],st.2.1,true))

theorem totalMoveFamily_poly {n : Nat → Nat} {cells d : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) (a : Action cells) (st : RunFamily n)
    (he : ∀ replies, (∀ f ∈ replies, PWord d f) → ∀ e, PCell d (ev replies e))
    (hg : PBool d guessFlag) (hv : PWord d guessValue) (hr : ∀ j, PWord d (rd j))
    (h : PRun d st) :
    PBool d (totalMoveFamily slots ev guessFlag guessValue rd a st).1 ∧
    PRun d (totalMoveFamily slots ev guessFlag guessValue rd a st).2 := by
  rcases h with ⟨hrep,hevents⟩
  cases a with
  | guard e b =>
    exact ⟨pbool_eq (pcell_flag (he _ hrep _)) (pbool_const _ _),hrep,hevents⟩
  | access address written =>
    cases written with
    | none =>
      refine ⟨pbool_const _ _,?_,?_⟩
      · intro f hf
        simp [totalMoveFamily] at hf
        rcases hf with hf|rfl
        · exact hrep _ hf
        · exact hr _
      · intro f hf
        simp [totalMoveFamily] at hf
        rcases hf with hf|rfl
        · exact hevents _ hf
        · exact ⟨pcell_word (he _ hrep _),hr _,by simp⟩
    | some word =>
      refine ⟨pbool_const _ _,?_,?_⟩
      · intro f hf
        simp [totalMoveFamily] at hf
        rcases hf with hf|rfl
        · exact hrep _ hf
        · exact pword_const _ _
      · intro f hf
        simp [totalMoveFamily] at hf
        rcases hf with hf|rfl
        · exact hevents _ hf
        · refine ⟨pcell_word (he _ hrep _),hr _,?_⟩
          intro f hf
          simp at hf
          subst f
          exact pcell_word (he _ hrep _)
  | guess =>
    refine ⟨pbool_and (pbool_const _ _) hg,?_,hevents⟩
    intro f hf
    simp [totalMoveFamily] at hf
    rcases hf with hf|rfl
    · exact hrep _ hf
    · exact hv

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

def totalReplayFamily {n : Nat → Nat} {cells : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) : List (Action cells) → RunFamily n → BoolFamily n × RunFamily n
  | [],st => ((fun _ _ => true),st)
  | a::as,st =>
    let next := totalMoveFamily slots ev guessFlag guessValue rd a st
    let rest := totalReplayFamily slots ev guessFlag guessValue rd as next.2
    ((fun w x => next.1 w x && rest.1 w x),rest.2)

theorem totalReplayFamily_poly {n : Nat → Nat} {cells d : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) (as : List (Action cells)) (st : RunFamily n)
    (he : ∀ replies, (∀ f ∈ replies, PWord d f) → ∀ e, PCell d (ev replies e))
    (hg : PBool d guessFlag) (hv : PWord d guessValue) (hr : ∀ j, PWord d (rd j))
    (h : PRun d st) :
    PBool d (totalReplayFamily slots ev guessFlag guessValue rd as st).1 ∧
    PRun d (totalReplayFamily slots ev guessFlag guessValue rd as st).2 := by
  induction as generalizing st with
  | nil => exact ⟨pbool_const _ _,h⟩
  | cons a as ih =>
    have hn := totalMoveFamily_poly slots ev guessFlag guessValue rd a st he hg hv hr h
    have ht := ih _ hn.2
    exact ⟨pbool_and hn.1 ht.1,ht.2⟩

theorem totalMoveFamily_eval {n : Nat → Nat} {cells : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) (a : Action cells) (st : RunFamily n)
    (w : Nat) (x : Bits (n w))
    (evRaw : List (Word w) → Expr cells → Cell w) (choice : Option (Word w))
    (he : ∀ replies e, ev replies e w x = evRaw (replies.map (fun f => f w x)) e)
    (hg : guessFlag w x = choice.isSome) (hv : guessValue w x = choice.getD 0) :
    let z := totalMoveFamily slots ev guessFlag guessValue rd a st
    (z.1 w x,runEval z.2 w x) =
      totalMove slots evRaw choice (fun j => rd j w x) a (runEval st w x) := by
  cases a with
  | guard e b => simp [totalMoveFamily,totalMove,runEval,he]
  | access address written =>
    cases written <;>
      simp [totalMoveFamily,totalMove,runEval,eventEval,he,List.map_append]
  | guess => simp [totalMoveFamily,totalMove,runEval,hg,hv]

theorem totalReplayFamily_eval {n : Nat → Nat} {cells : Nat} (slots : Nat)
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n)
    (rd : Nat → WordFamily n) (as : List (Action cells)) (st : RunFamily n)
    (w : Nat) (x : Bits (n w))
    (evRaw : List (Word w) → Expr cells → Cell w) (choice : Option (Word w))
    (he : ∀ replies e, ev replies e w x = evRaw (replies.map (fun f => f w x)) e)
    (hg : guessFlag w x = choice.isSome) (hv : guessValue w x = choice.getD 0) :
    let z := totalReplayFamily slots ev guessFlag guessValue rd as st
    (z.1 w x,runEval z.2 w x) =
      totalReplay slots evRaw choice (fun j => rd j w x) as (runEval st w x) := by
  induction as generalizing st with
  | nil => rfl
  | cons a as ih =>
    have ha := totalMoveFamily_eval slots ev guessFlag guessValue rd a st w x evRaw choice he hg hv
    have hb := ih (totalMoveFamily slots ev guessFlag guessValue rd a st).2
    simp only at ha hb
    simp only [totalReplayFamily,totalReplay]
    rw [← ha, ← hb]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem pvec_eq {n m : Nat → Nat} {d K : Nat}
    {a b : ∀ w, Bits (n w) → BitVec (m w)}
    (ha : Poly d (fun w x => wordBits (a w x)))
    (hb : Poly d (fun w x => wordBits (b w x)))
    (hm : ∀ w, 2*m w ≤ K*(w+1)^d) :
    PBool d (fun w x => a w x == b w x) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B+K,fun w => ?_⟩
  have h := realizes_comp (realizes_parallel (hA w) (hB w)) (realizes_wordEq (m w))
  simp only [wordInput_append] at h
  apply realizes_mono h
  rw [Nat.add_mul,Nat.add_mul]
  have := hm w
  omega

theorem width_bound (w d : Nat) (hd : 1 ≤ d) : w+1 ≤ (w+1)^d := by
  calc
    w+1 = (w+1)^1 := by simp
    _ ≤ (w+1)^d := Nat.pow_le_pow_right (by omega) hd

theorem pword_eq {n : Nat → Nat} {d : Nat} {a b : WordFamily n}
    (ha : PWord d a) (hb : PWord d b) (hd : 1 ≤ d) :
    PBool d (fun w x => a w x == b w x) :=
  pvec_eq (K:=2) ha hb (fun w => by have := width_bound w d hd; omega)

theorem pbool_list_all {n : Nat → Nat} {d : Nat} (fs : List (BoolFamily n))
    (h : ∀ f ∈ fs, PBool d f) : PBool d (fun w x => (fs.map (fun f => f w x)).all id) := by
  induction fs with
  | nil => exact pbool_const _ _
  | cons f fs ih =>
    exact pbool_and (h f (by simp)) (ih (fun f hf => h f (by simp [hf])))


theorem poly_bit {n : Nat → Nat} (d : Nat) (i : Nat → Nat) :
    PBool (n:=n) d (fun w x => (SignedTraceCircuit.pack x).getLsbD (i w)) := by
  let f := fun w (x : Bits (n w)) => wordBits ((SignedTraceCircuit.pack x).extractLsb' (i w) 1)
  have hf := poly_slice (n:=n) (m:=fun _ => 1) d i
  have he : (fun w (x : Bits (n w)) (_ : Fin 1) => (SignedTraceCircuit.pack x).getLsbD (i w)) = f := by
    funext w x j
    have hj : j.val = 0 := by omega
    simp [f,wordBits,BitVec.getLsbD_extractLsb',hj]
  unfold PBool
  rw [he]
  exact hf

def eventCheckFamily {n : Nat → Nat}
    (record : ∀ w, Bits (n w) → SignedTraceLocalChecks.Access w)
    (event : Option (EventFamily n)) : BoolFamily n :=
  fun w x => SignedTraceLocalChecks.checkEvent (record w x) (event.map (fun e => eventEval e w x))

theorem eventCheckFamily_poly {n : Nat → Nat} {d : Nat}
    (record : ∀ w, Bits (n w) → SignedTraceLocalChecks.Access w)
    (event : Option (EventFamily n)) (hd : 1 ≤ d)
    (hwhole : Poly d (fun w x => wordBits (record w x)))
    (hp : PBool d (fun w x => (record w x).getLsbD 0))
    (hw : PBool d (fun w x => (record w x).getLsbD 1))
    (ha : PWord d (fun w x => (record w x).extractLsb' 2 w))
    (ho : PWord d (fun w x => (record w x).extractLsb' (2+2*w) w))
    (hf : PWord d (fun w x => (record w x).extractLsb' (2+3*w) w))
    (he : ∀ e ∈ event, PEvent d e) :
    PBool d (eventCheckFamily record event) := by
  cases event with
  | none =>
    exact pvec_eq (K:=12) hwhole (poly_const d (fun w => wordBits (0 : BitVec (2+4*w))))
      (fun w => by have := width_bound w d hd; omega)
  | some e =>
    obtain ⟨haddr,hold,hwrite⟩ := he e (by simp)
    rcases e with ⟨addr,old,write⟩
    cases write with
    | none =>
      exact pbool_and
        (pbool_and (pbool_and (pbool_and hp (pword_eq ha haddr hd)) (pword_eq ho hold hd))
          (pbool_eq hw (pbool_const _ _))) (pword_eq hf hold hd)
    | some v =>
      exact pbool_and
        (pbool_and (pbool_and (pbool_and hp (pword_eq ha haddr hd)) (pword_eq ho hold hd))
          (pbool_eq hw (pbool_const _ _))) (pword_eq hf (hwrite v (by simp)) hd)

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem pvec_slice {n m k : Nat → Nat} {d : Nat}
    (v : ∀ w, Bits (n w) → BitVec (m w)) (start : Nat → Nat)
    (hv : Poly d (fun w x => wordBits (v w x))) :
    Poly (m:=k) d (fun w x => wordBits ((v w x).extractLsb' (start w) (k w))) := by
  have h := poly_comp hv (poly_slice (n:=m) (m:=k) d start)
  have he (w : Nat) (x : Bits (n w)) : SignedTraceCircuit.pack (wordBits (v w x)) = v w x := pack_inverse _
  simpa only [he] using h

theorem pvec_bit {n m : Nat → Nat} {d : Nat}
    (v : ∀ w, Bits (n w) → BitVec (m w)) (i : Nat → Nat)
    (hv : Poly d (fun w x => wordBits (v w x))) :
    PBool d (fun w x => (v w x).getLsbD (i w)) := by
  have h := poly_comp hv (poly_bit (n:=m) d i)
  unfold PBool
  have he (w : Nat) (x : Bits (n w)) : SignedTraceCircuit.pack (wordBits (v w x)) = v w x := pack_inverse _
  simpa only [he] using h

theorem pbool_list_any {n : Nat → Nat} {d : Nat} (fs : List (BoolFamily n))
    (h : ∀ f ∈ fs, PBool d f) : PBool d (fun w x => (fs.map (fun f => f w x)).any id) := by
  induction fs with
  | nil => exact pbool_const _ _
  | cons f fs ih =>
    exact pbool_or (h f (by simp)) (ih (fun f hf => h f (by simp [hf])))

theorem rowEventFamily_poly {n : Nat → Nat} {d slots : Nat}
    (record : Fin slots → ∀ w, Bits (n w) → SignedTraceLocalChecks.Access w)
    (events : List (EventFamily n)) (hd : 1 ≤ d)
    (hr : ∀ j, Poly d (fun w x => wordBits (record j w x)))
    (he : ∀ e ∈ events, PEvent d e) :
    PBool d (fun w x => SignedTraceLocalChecks.rowEventCheck
      (fun j => record j w x) (events.map (fun e => eventEval e w x))) := by
  let fs := List.ofFn (fun j : Fin slots => eventCheckFamily (record j) events[j.val]?)
  have hf : ∀ f ∈ fs, PBool d f := by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    apply eventCheckFamily_poly _ _ hd (hr j)
      (pvec_bit _ _ (hr j)) (pvec_bit _ _ (hr j))
      (pvec_slice _ _ (hr j)) (pvec_slice _ _ (hr j)) (pvec_slice _ _ (hr j))
    intro e h
    exact he e (List.mem_of_getElem? (by simpa using h))
  have h := pbool_and (pbool_const (n:=n) d (fun _ => decide (events.length ≤ slots)))
    (pbool_list_all fs hf)
  convert h using 1
  funext w x
  simp only [SignedTraceLocalChecks.rowEventCheck,List.length_map]
  congr 1
  dsimp [fs,eventCheckFamily]
  rw [List.map_ofFn]
  congr 2
  funext j
  simp [eventCheckFamily,Function.comp_def,List.getElem?_map]

theorem finishCheck_poly {n : Nat → Nat} {regs cells d : Nat}
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (st : RunFamily n) (assign : Assignment regs cells)
    (out : ∀ w, Bits (n w) → Configuration w regs)
    (hd : 1 ≤ d) (he : ∀ e, PCell d (ev st.1 e))
    (hout : Poly d (fun w x => wordBits (out w x).1))
    (hsign : PBool d (fun w x => (out w x).2)) :
    PBool d (fun w x =>
      ((registerState (fun r => (ev st.1 (assign.1 r) w x).1),(ev st.1 assign.2 w x).2) == out w x)) := by
  have hs := poly_family (fun r : Fin (regs+1) => fun w x => wordBits (ev st.1 (assign.1 r) w x).1)
    (fun r => pcell_word (he (assign.1 r)))
  simp_rw [← registerState_bits] at hs
  have heq := pvec_eq (K:=2*(regs+1)) hs hout (fun w => by
    have hh := Nat.mul_le_mul_left (2*(regs+1)) (width_bound w d hd)
    nlinarith)
  have hflag := pbool_eq (pcell_flag (he assign.2)) hsign
  have h := pbool_and heq hflag
  exact h

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem checkedTree_poly {n : Nat → Nat} {regs cells d slots : Nat}
    (ev : List (WordFamily n) → Expr cells → CellFamily n)
    (guessFlag : BoolFamily n) (guessValue : WordFamily n) (rd : Nat → WordFamily n)
    (record : Fin slots → ∀ w, Bits (n w) → SignedTraceLocalChecks.Access w)
    (out : ∀ w, Bits (n w) → Configuration w regs)
    (st : RunFamily n) (t : Processor regs cells)
    (evRaw : ∀ w, Bits (n w) → List (Word w) → Expr cells → Cell w)
    (choice : ∀ w, Bits (n w) → Option (Word w))
    (he : ∀ replies, (∀ f ∈ replies, PWord d f) → ∀ e, PCell d (ev replies e))
    (hg : PBool d guessFlag) (hv : PWord d guessValue) (hr : ∀ j, PWord d (rd j))
    (h : PRun d st)
    (hsem : ∀ w x replies e, ev replies e w x = evRaw w x (replies.map (fun f => f w x)) e)
    (hgs : ∀ w x, guessFlag w x = (choice w x).isSome)
    (hvs : ∀ w x, guessValue w x = (choice w x).getD 0)
    (hd : 1 ≤ d) (hrec : ∀ j, Poly d (fun w x => wordBits (record j w x)))
    (hout : Poly d (fun w x => wordBits (out w x).1))
    (hsign : PBool d (fun w x => (out w x).2)) :
    PBool d (fun w x => checkedTree (evRaw w x) (choice w x) (fun j => rd j w x)
      (fun j => record j w x) (out w x) t (runEval st w x)) := by
  let fs := (paths t).map (fun p : SignedTracePaths.Path regs cells => fun w (x : Bits (n w)) =>
    checkedPath (evRaw w x) (choice w x) (fun j => rd j w x)
      (fun j => record j w x) (out w x) p (runEval st w x))
  have hf : ∀ f ∈ fs, PBool d f := by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    let z := totalReplayFamily slots ev guessFlag guessValue rd p.1 st
    have hz := totalReplayFamily_poly slots ev guessFlag guessValue rd p.1 st he hg hv hr h
    have hz' := pbool_and (pbool_and (pbool_and hz.1
      (pbool_eq (pbool_const (n:=n) d (fun _ => z.2.2.2)) hg))
      (finishCheck_poly ev z.2 p.2 out hd (he _ hz.2.1) hout hsign))
      (rowEventFamily_poly record z.2.2.1 hd hrec hz.2.2)
    have hs (w : Nat) (x : Bits (n w)) :=
      totalReplayFamily_eval slots ev guessFlag guessValue rd p.1 st w x
        (evRaw w x) (choice w x) (hsem w x) (hgs w x) (hvs w x)
    unfold PBool at hz' ⊢
    convert hz' using 1
    congr 1
    funext w x i
    simp only [checkedPath,← hs w x]
    simp only [z,runEval, hsem, hgs]
  have hh := pbool_list_any fs hf
  convert hh using 1
  funext w x
  simp [checkedTree,fs,List.map_map,Function.comp_def,List.any_map]

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

theorem rawRow_poly {regs slots literals : Nat}
    (c : Fin 22 → Nat) (d : Nat) (hd : 1 ≤ d)
    (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (constants : ∀ w, Fin literals → Cell w)
    (processor : Processor regs (regs+4+slots+literals))
    (haltExpr : Expr (regs+4+slots+literals)) (step : Nat → Nat) :
    PBool (n:=fun w => RowWidth w regs slots) d
      (fun w x => localRowCheck (constants w) processor haltExpr (SignedTraceCircuit.pack x) (step w)) := by
  let n := fun w => RowWidth w regs slots
  let row := fun w (x : Bits (n w)) => SignedTraceCircuit.pack x
  let input := fun w x => entry (w:=w) (regs:=regs) (slots:=slots) (row w x)
  let output := fun w x => exit (w:=w) (regs:=regs) (slots:=slots) (row w x)
  let choice := fun w x => rowChoice (w:=w) (regs:=regs) (slots:=slots) (row w x)
  let clock := fun w x => (row w x).extractLsb' (4+w) w
  let record' := fun j w x => record (w:=w) (regs:=regs) (slots:=slots) (row w x) j
  let rd := fun j w x => oldWord (w:=w) (regs:=regs) (slots:=slots) (row w x) j
  let pc := fun w x => (input w x).1.extractLsb' 0 w
  let gf := fun w x => (row w x).getLsbD 1
  let gw := fun w x => (row w x).extractLsb' 2 w
  let gv := fun w x => (choice w x).getD 0
  have hentry : Poly d (fun w x => wordBits (input w x).1) := poly_slice d (fun w => 4+2*w)
  have hsign : PBool d (fun w x => (input w x).2) := poly_bit d (fun w => 2+w)
  have hreg : ∀ r : Fin (regs+1), PWord d (fun w x => (input w x).1.extractLsb' (r.val*w) w) :=
    fun r => pvec_slice _ _ hentry
  have hclock : PWord d clock := poly_slice d _
  have hrec : ∀ j, Poly d (fun w x => wordBits (record' j w x)) :=
    fun j => poly_slice d _
  have hrd : ∀ j, PWord d (rd j) := fun j => pvec_slice _ _ (hrec j)
  have hpc : PWord d pc := pvec_slice _ _ hentry
  have hgf : PBool d gf := poly_bit d _
  have hgw : PWord d gw := poly_slice d _
  have hchoice (w : Nat) (x : Bits (n w)) : gf w x = (choice w x).isSome := by
    simp [gf,choice,rowChoice]; split <;> simp_all
  have hgv : PWord d gv := by
    refine ⟨3,fun w => ?_⟩
    have h1 := realizes_slice (n:=n w) (w:=w) 2
    have h2 : realizes (fun x : Bits (n w) => fun _ : Fin 1 => (row w x).getLsbD 1) 0 := by
      have h := realizes_slice (n:=n w) (w:=1) 1
      convert h using 1
      funext x i
      have hi : i.val = 0 := by omega
      simp [row,wordBits,hi]
    have ht := realizes_wordMux h2 h1 (realizes_const (n:=n w) (wordBits (0 : Word w)))
    have ht' : realizes (fun x => wordBits (gv w x)) (w*(0+0+0+3)) := by
      convert ht using 1
      funext x i
      simp [gv,choice,rowChoice,row]
      split <;> rfl
    apply realizes_mono ht'
    have := width_bound w d hd
    omega
  have hout : Poly d (fun w x => wordBits (output w x).1) := poly_slice d _
  have hos : PBool d (fun w x => (output w x).2) := poly_bit d _
  let ev := fun (replies : List (WordFamily n)) (e : Expr (regs+4+slots+literals)) w x =>
    evalAt (slots:=slots) (input w x) (clock w x) (rd 0 w x)
      (replies.map (fun f => f w x)) (constants w) e
  have hev : ∀ replies, (∀ f ∈ replies, PWord d f) → ∀ e, PCell d (ev replies e) :=
    fun replies h e => poly_evalAt c hop input clock (rd 0) replies constants hreg hsign hclock (hrd 0) h e
  let st : RunFamily n := ([],[(pc,rd 0,none)],false)
  have hst : PRun d st := by
    refine ⟨by simp [st],?_⟩
    intro e he
    simp [st] at he
    subst e
    exact ⟨hpc,hrd 0,by simp⟩
  have htree := checkedTree_poly ev gf gv rd (fun j : Fin slots => record' j.val) output st processor
    (fun w x replies => evalAt (slots:=slots) (input w x) (clock w x) (rd 0 w x) replies (constants w))
    choice hev hgf hgv hrd hst (fun _ _ _ _ => rfl) hchoice (fun _ _ => rfl) hd
    (fun j => hrec j.val) hout hos
  have hhalt : PBool d (fun w x => halted (slots:=slots) (constants w) haltExpr (input w x)) :=
    pcell_flag (poly_evalAt c hop input (fun _ _ => 0) (fun _ _ => 0) [] constants hreg hsign
      (pword_const _ _) (pword_const _ _) (by simp) haltExpr)
  have hclockeq : PBool d (fun w x => (clock w x).toNat == step w) := by
    have h0 := pword_eq hclock (pword_const (n:=n) d (fun w => BitVec.ofNat w (step w))) hd
    -- Step can exceed representable width; guard is a width-dependent constant.
    have h1 := pbool_and (pbool_const (n:=n) d (fun w => decide (step w < 2^w))) h0
    convert h1 using 1
    funext w x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      have ht := (clock w x).isLt
      constructor
      · omega
      · apply BitVec.eq_of_toNat_eq
        simp [h,Nat.mod_eq_of_lt (show step w < 2^w by omega)]
    · rintro ⟨hs,h⟩
      have he := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hs] using he
  have hguess := pbool_or hgf (pword_eq hgw (pword_const (n:=n) d (fun _ => 0)) hd)
  have hfull := pbool_and (pbool_and (pbool_and hclockeq hguess) (pbool_not hhalt)) htree
  convert hfull using 1
  funext w x
  rfl

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

/-- The fixed family polynomial guarantee upgrades to a uniform coefficient
over all finite, width-dependent literal banks and representable step values.
At each width choose a parameter maximizing its minimal gate count; use the
family theorem on these worst cases. -/
theorem uniform_family {P : Nat → Type} [∀ w, Fintype (P w)] [∀ w, Nonempty (P w)]
    (R : ∀ w, P w → Nat → Prop) (d : Nat)
    (mono : ∀ w p a b, R w p a → a ≤ b → R w p b)
    (hf : ∀ p : ∀ w, P w, ∃ A, ∀ w, R w (p w) (A*(w+1)^d)) :
    ∃ A, ∀ w p, R w p (A*(w+1)^d) := by
  classical
  have hex (w : Nat) (p : P w) : ∃ A, R w p A := by
    let f : ∀ v, P v := fun v => if h : v=w then h.symm ▸ p else Classical.choice inferInstance
    obtain ⟨A,hA⟩ := hf f
    exact ⟨_,by simpa [f] using hA w⟩
  let cost := fun w p => Nat.find (hex w p)
  have hcost (w : Nat) : ∃ p : P w, ∀ q : P w, cost w q ≤ cost w p := by
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (P w))
      (cost w) Finset.univ_nonempty
    exact ⟨p,fun q => hp q (Finset.mem_univ q)⟩
  choose p hp using hcost
  obtain ⟨A,hA⟩ := hf p
  refine ⟨A,fun w q => mono w q _ _ (Nat.find_spec (hex w q)) ?_⟩
  exact (hp w q).trans (Nat.find_min' (hex w (p w)) (hA w))

theorem rawRow_poly_uniform {regs slots literals : Nat}
    (c : Fin 22 → Nat) (d : Nat) (hd : 1 ≤ d)
    (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (processor : Processor regs (regs+4+slots+literals))
    (haltExpr : Expr (regs+4+slots+literals)) :
    ∃ A : Nat, ∀ (w : Nat) (constants : Fin literals → Cell w) (step : Word w),
      realizes (fun (x : Bits (RowWidth w regs slots)) (_ : Fin 1) =>
        localRowCheck constants processor haltExpr (SignedTraceCircuit.pack x) step.toNat)
        (A*(w+1)^d) := by
  let P := fun w => (Fin literals → Cell w) × Word w
  let R := fun w (p : P w) B => realizes (fun (x : Bits (RowWidth w regs slots)) (_ : Fin 1) =>
      localRowCheck p.1 processor haltExpr (SignedTraceCircuit.pack x) p.2.toNat) B
  have h := uniform_family (P:=P) R d (fun w p a b => realizes_mono)
    (fun p => rawRow_poly c d hd hop (fun w => (p w).1) processor haltExpr (fun w => (p w).2.toNat))
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun w constants step => hA w (constants,step)⟩

end SignedTraceLocalCompiler
namespace SignedTraceLocalCompiler
open SignedTraceCircuit SignedTraceAssembly SignedTraceExpr SignedTracePaths

def configDecode {w regs : Nat} (x : Bits ((regs+1)*w+1)) : Configuration w regs :=
  ((SignedTraceCircuit.pack x).extractLsb' 0 ((regs+1)*w),
    (SignedTraceCircuit.pack x).getLsbD ((regs+1)*w))

theorem configChecks_poly {regs slots literals : Nat}
    (c : Fin 22 → Nat) (d : Nat)
    (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (constants : ∀ w, Fin literals → Cell w)
    (haltExpr acceptExpr : Expr (regs+4+slots+literals)) :
    PBool (n:=fun w => (regs+1)*w+1) d (fun w x =>
      halted (slots:=slots) (constants w) haltExpr (configDecode x)) ∧
    PBool (n:=fun w => (regs+1)*w+1) d (fun w x =>
      accepted (slots:=slots) (constants w) haltExpr acceptExpr (configDecode x)) := by
  let n := fun w => (regs+1)*w+1
  let config := fun w (x : Bits (n w)) => configDecode x
  have hstate : Poly d (fun w x => wordBits (config w x).1) := poly_slice d _
  have hreg : ∀ r : Fin (regs+1), PWord d (fun w x => (config w x).1.extractLsb' (r.val*w) w) :=
    fun r => pvec_slice _ _ hstate
  have hsign : PBool d (fun w x => (config w x).2) := poly_bit d _
  have he (e : Expr (regs+4+slots+literals)) :
      PCell d (fun w x => evalAt (slots:=slots) (config w x) 0 0 [] (constants w) e) :=
    poly_evalAt c hop config (fun _ _ => 0) (fun _ _ => 0) [] constants hreg hsign
      (pword_const _ _) (pword_const _ _) (by simp) e
  have hhalt := pcell_flag (he haltExpr)
  exact ⟨hhalt,pbool_and hhalt (pcell_flag (he acceptExpr))⟩

theorem configChecks_uniform {regs slots literals : Nat}
    (c : Fin 22 → Nat) (d : Nat)
    (hop : ∀ w o, realizes (opBits (w:=w) o) (c o*(w+1)^d))
    (haltExpr acceptExpr : Expr (regs+4+slots+literals)) :
    ∃ A, ∀ (w : Nat) (constants : Fin literals → Cell w),
      realizes (fun (x : Bits ((regs+1)*w+1)) (_ : Fin 1) =>
        halted (slots:=slots) constants haltExpr (configDecode x)) (A*(w+1)^d) ∧
      realizes (fun (x : Bits ((regs+1)*w+1)) (_ : Fin 1) =>
        accepted (slots:=slots) constants haltExpr acceptExpr (configDecode x)) (A*(w+1)^d) := by
  let P := fun w => Fin literals → Cell w
  let R := fun w (p : P w) B =>
    realizes (fun (x : Bits ((regs+1)*w+1)) (_ : Fin 1) =>
      halted (slots:=slots) p haltExpr (configDecode x)) B ∧
    realizes (fun (x : Bits ((regs+1)*w+1)) (_ : Fin 1) =>
      accepted (slots:=slots) p haltExpr acceptExpr (configDecode x)) B
  apply uniform_family (P:=P) R d
  · intro w p a b h hab
    exact ⟨realizes_mono h.1 hab, realizes_mono h.2 hab⟩
  · intro p
    obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := configChecks_poly c d hop p haltExpr acceptExpr
    refine ⟨A+B,fun w => ⟨?_,?_⟩⟩
    · exact realizes_mono (hA w) (Nat.mul_le_mul_right _ (by omega))
    · exact realizes_mono (hB w) (Nat.mul_le_mul_right _ (by omega))

end SignedTraceLocalCompiler


namespace TraceBridge
open TraceAccess
abbrev Event (w : Nat) := TraceRun.Event (BitVec w)

def recordMatches {w} (a : Access w) (e : Option (Event w)) : Prop :=
  match e with
  | none => a = 0
  | some (address, old, written) =>
    present a = true ∧ addr a = address ∧ before a = old ∧
    writes a = written.isSome ∧ after a = written.getD old

theorem slots_match {w} (rs : List (Access w)) (es : List (Event w))
    (hlen : es.length ≤ rs.length)
    (h : ∀ i (hi : i < rs.length), recordMatches rs[i] es[i]?) :
    (rs.filter present).map eventOf = es ∧
      ∀ a ∈ rs.filter present, writes a = false → before a = after a := by
  induction rs generalizing es with
  | nil =>
    have he : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst es
    simp
  | cons a rs ih =>
    have hh := h 0 (by simp)
    have htail : ∀ i (hi : i < rs.length), recordMatches rs[i] es[i+1]? := by
      intro i hi
      exact h (i+1) (by simpa using Nat.succ_lt_succ hi)
    cases es with
    | nil =>
      simp [recordMatches] at hh
      subst a
      have ht := ih [] (by simp) (by simpa using htail)
      simpa [present] using ht
    | cons e es =>
      obtain ⟨address,old,wr⟩ := e
      simp only [List.getElem_cons_zero, List.getElem?_cons_zero, recordMatches] at hh
      have ht := ih es (by simpa using hlen) (by simpa using htail)
      obtain ⟨hp,ha,hb,hw,hf⟩ := hh
      have he := eventOf_matches a (address,old,wr) ha hb hw hf
      simp only [List.filter_cons, hp, if_true, List.map_cons, he, ht.1,
        List.mem_cons, true_and]
      intro b hbmem hbw
      rcases hbmem with rfl | hmem
      · rw [hw] at hbw
        cases wr <;> simp_all
      · exact ht.2 b hmem hbw

theorem row_events {w slots} (rec : Fin slots → Access w) (es : List (Event w))
    (hlen : es.length ≤ slots)
    (h : ∀ j, recordMatches (rec j) es[j.val]?) :
    ((List.ofFn rec).filter present).map eventOf = es ∧
      ∀ a ∈ (List.ofFn rec).filter present, writes a = false → before a = after a := by
  apply slots_match _ _ (by simpa using hlen)
  intro i hi
  simpa only [List.getElem_ofFn] using h ⟨i, by simpa using hi⟩

def initStep {w} (state : (BitVec w → BitVec w) × List (Event w))
    (p : BitVec w × BitVec w) : (BitVec w → BitVec w) × List (Event w) :=
  let e : Event w := (p.1, state.1 p.1, some p.2)
  (TraceRun.writeEvent state.1 e, state.2 ++ [e])

def initMatch {w} (a : Access w) (p : BitVec w × BitVec w) : Prop :=
  present a = true ∧ writes a = true ∧ addr a = p.1 ∧ after a = p.2

end TraceBridge

namespace TraceBridge
open TraceAccess
theorem init_sound {w} (rs : List (Access w)) (ps : List (BitVec w × BitVec w))
    (m : BitVec w → BitVec w) (acc : List (Event w))
    (h : List.Forall₂ initMatch rs ps)
    (hr : TraceReplay.Replay addr before after m rs) :
    ps.foldl initStep (m,acc) =
      ((rs.map eventOf).foldl TraceRun.writeEvent m, acc ++ rs.map eventOf) := by
  induction h generalizing m acc with
  | nil => simp
  | @cons a p rs ps hp hs ih =>
    rcases p with ⟨address,word⟩
    obtain ⟨hpres,hw,ha,hf⟩ := hp
    obtain ⟨hbefore,htail⟩ := hr
    have he : eventOf a = (address,m address,some word) := by
      simp [eventOf,ha,hf,hw,hbefore]
    have hmem : TraceRun.writeEvent m (eventOf a) =
        TraceReplay.newMemory addr after m a := by
      rw [he]
      funext b
      simp [TraceRun.writeEvent, TraceReplay.newMemory, ha,hf]
    simp only [List.foldl_cons, List.map_cons, initStep, ← he]
    rw [ih _ _ (by rwa [hmem]), List.append_assoc]
    rfl

end TraceBridge

namespace TraceBridge
open TraceAccess

theorem replay_append {A R V : Type*} [DecidableEq A] [Zero V]
    (addr : R → A) (before after : R → V) (m : A → V) (xs ys : List R) :
    TraceReplay.Replay addr before after m (xs ++ ys) ↔
      TraceReplay.Replay addr before after m xs ∧
      TraceReplay.Replay addr before after (xs.foldl (TraceReplay.newMemory addr after) m) ys := by
  induction xs generalizing m with
  | nil => simp [TraceReplay.Replay]
  | cons r rs ih =>
    simp only [List.cons_append, List.foldl_cons, TraceReplay.Replay, ih]
    tauto

theorem good_append_iff {w} (m : BitVec w → BitVec w) (xs ys : List (Event w)) :
    TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent m a) (xs ++ ys) ↔
      TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent m a) xs ∧
      TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent
        (xs.foldl TraceRun.writeEvent m) a) ys := by
  simp only [TraceRun.good_iff_replay]
  rw [replay_append]
  constructor
  · intro ⟨hx,hy⟩
    exact ⟨hx, by rwa [TraceRun.replay_fold_value _ _ hx] at hy⟩
  · intro ⟨hx,hy⟩
    exact ⟨hx, by rwa [TraceRun.replay_fold_value _ _ hx]⟩

end TraceBridge

namespace TraceBridge
open TraceAccess
theorem rows_flat {w : Nat} {R : Type*} (records : R → List (Access w))
    (rows : List R) (events : List (List (Event w)))
    (h : List.Forall₂ (fun r es => ((records r).filter present).map eventOf = es ∧
      ∀ a ∈ (records r).filter present, writes a = false → before a = after a) rows events) :
    ((rows.flatMap records).filter present).map eventOf = events.flatten ∧
      ∀ a ∈ (rows.flatMap records).filter present, writes a = false → before a = after a := by
  induction h with
  | nil => simp
  | cons hf ht ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, hf.1, ih.1,
      List.flatten_cons, List.mem_append, true_and]
    intro a ha hw
    exact ha.elim (fun h => hf.2 a h hw) (fun h => ih.2 a h hw)

theorem inactive_records {w : Nat} {R : Type*} [Zero R]
    (records : R → List (Access w)) (rows : List R) (active : R → Bool)
    (hzero : ∀ a ∈ records 0, present a = false)
    (h : ∀ r ∈ rows, active r = false → r = 0) :
    (rows.flatMap records).filter present = ((rows.filter active).flatMap records).filter present := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have ht := ih (fun r hr => h r (by simp [hr]))
    cases ha : active r with
    | true => simp [List.filter_cons, ha, ht]
    | false =>
      have hz := h r (by simp) ha
      subst r
      have he : (records (0 : R)).filter present = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have hp := List.mem_filter.mp ha
        rw [hzero _ hp.1] at hp
        simp at hp
      simp [List.filter_cons, ha, he, ht]

end TraceBridge

namespace TraceBridge
abbrev Step (w : Nat) (Configuration : Type*) :=
  Configuration × Option (BitVec w) × BitVec w × Configuration × List (Event w)
abbrev Execution (w : Nat) (Configuration : Type*) :=
  Configuration × (BitVec w → BitVec w) × Nat × List (Step w Configuration)

variable {w : Nat} {Configuration : Type*}
abbrev Runner (w : Nat) (Configuration : Type*) :=
  Configuration → BitVec w → Option (BitVec w) →
    (List (Event w) → BitVec w → BitVec w) → Option (Configuration × List (Event w))
def execStep (N : Nat) (run : Runner w Configuration) (result : Option (Execution w Configuration))
    (choice : Option (BitVec w)) : Option (Execution w Configuration) :=
  result.bind fun (entry,memory,count,steps) =>
    let clock := BitVec.ofNat w steps.length
    (run entry clock choice (fun earlier a => earlier.foldl TraceRun.writeEvent memory a)).bind
      fun (exit,events) =>
        let nextCount := count + events.length
        if nextCount ≤ N then
          some (exit, events.foldl TraceRun.writeEvent memory, nextCount,
            steps ++ [(entry,choice,clock,exit,events)])
        else none

def stepEvents (s : Step w Configuration) := s.2.2.2.2

def stepChoice (s : Step w Configuration) := s.2.1

def validFrom (run : Runner w Configuration) :
    Configuration → Nat → List (Step w Configuration) → Prop
  | _, _, [] => True
  | entry, clock, s :: ss =>
    s.1 = entry ∧ s.2.2.1 = BitVec.ofNat w clock ∧
    (∀ readOld, TraceRun.Good readOld (stepEvents s) →
      run entry s.2.2.1 (stepChoice s) readOld = some (s.2.2.2.1, stepEvents s)) ∧
    validFrom run s.2.2.2.1 (clock+1) ss

def lastExit (entry : Configuration) (ss : List (Step w Configuration)) : Configuration :=
  ss.getLast?.elim entry (fun s => s.2.2.2.1)

theorem lastExit_cons (entry : Configuration) (s : Step w Configuration) (ss : List (Step w Configuration)) :
    lastExit entry (s :: ss) = lastExit s.2.2.2.1 ss := by
  cases ss with
  | nil => simp [lastExit]
  | cons r rs =>
    simp only [lastExit, List.getLast?_cons_cons]
    cases h : (r::rs).getLast? with
    | none => simp at h
    | some t => rfl

theorem execute_sound (N : Nat) (run : Runner w Configuration)
    (entry : Configuration) (memory : BitVec w → BitVec w) (count : Nat)
    (acc ss : List (Step w Configuration))
    (hv : validFrom run entry acc.length ss)
    (hg : TraceRun.Good (fun earlier a => earlier.foldl TraceRun.writeEvent memory a)
      (ss.flatMap stepEvents))
    (hcount : count + (ss.flatMap stepEvents).length ≤ N) :
    (ss.map stepChoice).foldl (execStep N run) (some (entry,memory,count,acc)) =
      some (lastExit entry ss, (ss.flatMap stepEvents).foldl TraceRun.writeEvent memory,
        count + (ss.flatMap stepEvents).length, acc ++ ss) := by
  induction ss generalizing entry memory count acc with
  | nil => simp [lastExit]
  | cons s ss ih =>
    obtain ⟨hentry,hclock,hrun,htail⟩ := hv
    rw [List.flatMap_cons, good_append_iff] at hg
    obtain ⟨hg1,hg2⟩ := hg
    have hr := hrun _ hg1
    have hc : count + (stepEvents s).length ≤ N := by
      simp only [List.flatMap_cons, List.length_append] at hcount
      omega
    have hcons : (entry, stepChoice s, BitVec.ofNat w acc.length, s.2.2.2.1,stepEvents s) = s := by
      rcases s with ⟨e,c,t,x,es⟩
      simp only [stepChoice, stepEvents] at *
      simp [hentry,hclock]
    simp only [List.map_cons, List.foldl_cons, execStep, Option.bind_some]
    rw [← hclock, hr]
    simp only [Option.bind_some, hc, ite_true]
    rw [hclock, hcons]
    have ht : validFrom run s.2.2.2.1 (acc ++ [s]).length ss := by
      simpa using htail
    have hh : count + (stepEvents s).length + (ss.flatMap stepEvents).length ≤ N := by
      simpa [List.flatMap_cons, Nat.add_assoc] using hcount
    rw [ih _ _ _ _ ht hg2 hh, lastExit_cons]
    simp [List.flatMap_cons, List.foldl_append, Nat.add_assoc, List.append_assoc]

end TraceBridge

namespace TraceBridge
variable {w : Nat} {Configuration : Type*}
theorem exec_none (N : Nat) (run : Runner w Configuration)
    (cs : List (Option (BitVec w))) :
    cs.foldl (execStep N run) none = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem execute_complete (N slots : Nat) (run : Runner w Configuration)
    (runOK : ∀ entry clock choice readOld exit es,
      run entry clock choice readOld = some (exit,es) →
      0 < es.length ∧ es.length ≤ slots ∧ TraceRun.Good readOld es ∧
      ∀ readOld', TraceRun.Good readOld' es →
        run entry clock choice readOld' = some (exit,es))
    (entry : Configuration) (memory : BitVec w → BitVec w) (count : Nat)
    (acc : List (Step w Configuration)) (cs : List (Option (BitVec w)))
    (result : Execution w Configuration)
    (hcount : count ≤ N)
    (h : cs.foldl (execStep N run) (some (entry,memory,count,acc)) = some result) :
    ∃ ss : List (Step w Configuration),
      ss.map stepChoice = cs ∧ validFrom run entry acc.length ss ∧
      TraceRun.Good (fun earlier a => earlier.foldl TraceRun.writeEvent memory a)
        (ss.flatMap stepEvents) ∧
      count + (ss.flatMap stepEvents).length ≤ N ∧
      (∀ s ∈ ss, 0 < (stepEvents s).length ∧ (stepEvents s).length ≤ slots) ∧
      result = (lastExit entry ss, (ss.flatMap stepEvents).foldl TraceRun.writeEvent memory,
        count + (ss.flatMap stepEvents).length, acc ++ ss) := by
  induction cs generalizing entry memory count acc with
  | nil =>
    have he : result = (entry,memory,count,acc) := by simpa using h.symm
    exact ⟨[], by simp [validFrom, TraceRun.Good, lastExit, hcount, he]⟩
  | cons c cs ih =>
    let clock := BitVec.ofNat w acc.length
    let readOld := fun earlier a => List.foldl TraceRun.writeEvent memory earlier a
    have h' : cs.foldl (execStep N run)
      ((run entry clock c readOld).bind (fun (exit,es) =>
        if count + es.length ≤ N then some (exit, es.foldl TraceRun.writeEvent memory,
          count + es.length, acc ++ [(entry,c,clock,exit,es)]) else none)) = some result := h
    cases hr : run entry clock c readOld with
    | none =>
      rw [hr] at h'
      simp [exec_none] at h'
    | some out =>
      obtain ⟨exit,es⟩ := out
      rw [hr] at h'
      simp only [Option.bind_some] at h'
      by_cases hb : count + es.length ≤ N
      · rw [if_pos hb] at h'
        let s : Step w Configuration := (entry,c,clock,exit,es)
        obtain ⟨hpos,hslt,hgood,htransfer⟩ := runOK _ _ _ _ _ _ hr
        obtain ⟨ss,hcs,hv,hg,hbound,hslots,hres⟩ := ih exit _ _ (acc ++ [s]) hb h'
        refine ⟨s::ss, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s, stepChoice, hcs]
        · exact ⟨rfl,rfl,htransfer, by simpa using hv⟩
        · simp only [List.flatMap_cons, good_append_iff]
          exact ⟨hgood,hg⟩
        · simpa [s, stepEvents, Nat.add_assoc] using hbound
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨hpos,hslt⟩
          · exact hslots t ht
        · rw [hres,lastExit_cons]
          simp [s, stepEvents, List.foldl_append, Nat.add_assoc, List.append_assoc]
      · rw [if_neg hb, exec_none] at h'
        contradiction

theorem row_count_le_access_count (ss : List (Step w Configuration))
    (h : ∀ s ∈ ss, 0 < (stepEvents s).length) :
    ss.length ≤ (ss.flatMap stepEvents).length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have hx := h s (by simp)
    have ht := ih (fun s hs => h s (by simp [hs]))
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

end TraceBridge

namespace TraceBridge
open TraceAccess
def packEvent {w : Nat} (stamp : Nat) (e : Event w) : Access w :=
  TracePack.packAccess w true e.2.2.isSome e.1 (BitVec.ofNat w stamp) e.2.1 (e.2.2.getD e.2.1)

theorem packEvent_fields {w} (stamp : Nat) (e : Event w) :
    present (packEvent stamp e) = true ∧
    time (packEvent stamp e) = BitVec.ofNat w stamp ∧
    recordMatches (packEvent stamp e) (some e) := by
  rcases e with ⟨a,b,c⟩
  obtain ⟨hp,hw,ha,ht,hb,hf⟩ := TracePack.packAccess_spec w true c.isSome a
    (BitVec.ofNat w stamp) b (c.getD b)
  exact ⟨hp, ht, hp,ha,hb,hw,hf⟩

def packEvents {w : Nat} : Nat → List (Event w) → List (Access w)
  | _, [] => []
  | stamp,e::es => packEvent stamp e :: packEvents (stamp+1) es

theorem packEvents_length {w} (stamp : Nat) (es : List (Event w)) :
    (packEvents stamp es).length = es.length := by
  induction es generalizing stamp with
  | nil => rfl
  | cons e es ih => simp [packEvents, ih]

theorem packEvents_get {w} (stamp : Nat) (es : List (Event w)) (i : Nat)
    (hi : i < es.length) :
    (packEvents stamp es)[i]'(by rwa [packEvents_length]) = packEvent (stamp+i) es[i] := by
  induction es generalizing stamp i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [packEvents]
    | succ i =>
      simp only [packEvents, List.getElem_cons_succ]
      rw [ih (stamp+1) i (by simpa using hi)]
      congr 1
      omega

theorem packEvents_stamped {w} (stamp : Nat) (es : List (Event w))
    (h : stamp + es.length ≤ 2^w) :
    TraceList.Stamped (fun a => (time a).toNat) stamp (packEvents stamp es) := by
  induction es generalizing stamp with
  | nil => simp [packEvents, TraceList.Stamped]
  | cons e es ih =>
    rw [packEvents, TraceList.stamped_cons]
    refine ⟨?_, ih _ (by simp at h; omega)⟩
    rw [(packEvent_fields stamp e).2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    simp at h
    omega

theorem packEvents_filter {w} (stamp : Nat) (es : List (Event w)) :
    (packEvents stamp es).filter present = packEvents stamp es := by
  induction es generalizing stamp with
  | nil => rfl
  | cons e es ih =>
    simp [packEvents, (packEvent_fields stamp e).1, ih]

theorem packEvents_eventOf {w} (stamp : Nat) (es : List (Event w)) :
    (packEvents stamp es).map eventOf = es := by
  induction es generalizing stamp with
  | nil => rfl
  | cons e es ih =>
    have h := (packEvent_fields stamp e).2.2
    rcases e with ⟨a,b,c⟩
    obtain ⟨_,ha,hb,hw,hf⟩ := h
    have he := eventOf_matches _ (a,b,c) ha hb hw hf
    simp [packEvents, ih, he]

def packSlot {w} (stamp : Nat) (es : List (Event w)) (i : Nat) : Access w :=
  (es[i]?).elim 0 (packEvent (stamp+i))

theorem packSlot_matches {w} (stamp : Nat) (es : List (Event w)) (i : Nat) :
    recordMatches (packSlot stamp es i) es[i]? := by
  unfold packSlot
  cases h : es[i]? with
  | none => rfl
  | some e => exact (packEvent_fields (stamp+i) e).2.2

end TraceBridge

namespace TraceBridge
open TraceAccess

theorem init_all_present {w} (rs : List (Access w)) (ps : List (BitVec w × BitVec w))
    (h : List.Forall₂ initMatch rs ps) :
    rs.filter present = rs ∧ ∀ a ∈ rs, writes a = true := by
  induction h with
  | nil => simp
  | cons hp ht ih =>
    obtain ⟨hpres,hw,_,_⟩ := hp
    simp [hpres, ih.1, hw]
    exact ih.2

theorem init_complete {w} (ps : List (BitVec w × BitVec w))
    (m : BitVec w → BitVec w) (acc : List (Event w)) :
    ∃ es, (ps.foldl initStep (m,acc)) =
      (es.foldl TraceRun.writeEvent m, acc ++ es) ∧
      TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent m a) es ∧
      List.Forall₂ (fun (p : BitVec w × BitVec w) (e : Event w) =>
        e.1 = p.1 ∧ e.2.2 = some p.2) ps es := by
  induction ps generalizing m acc with
  | nil =>
    exact ⟨[], by simp [TraceRun.Good]⟩
  | cons p ps ih =>
    let e : Event w := (p.1,m p.1,some p.2)
    obtain ⟨es,he,hg,hm⟩ := ih (TraceRun.writeEvent m e) (acc ++ [e])
    refine ⟨e::es, ?_, ?_, .cons ⟨rfl,rfl⟩ hm⟩
    · simp only [List.foldl_cons, initStep]
      rw [he]
      simp [List.append_assoc]
    · change TraceRun.Good _ ([e] ++ es)
      rw [good_append_iff]
      exact ⟨by simp [TraceRun.Good,e], hg⟩

theorem packEvents_initMatch {w} (ps : List (BitVec w × BitVec w)) (es : List (Event w))
    (h : List.Forall₂ (fun (p : BitVec w × BitVec w) (e : Event w) =>
      e.1 = p.1 ∧ e.2.2 = some p.2) ps es) (stamp : Nat) :
    List.Forall₂ initMatch (packEvents stamp es) ps := by
  induction h generalizing stamp with
  | nil => exact .nil
  | @cons p e ps es he ht ih =>
    apply List.Forall₂.cons _ (ih _)
    rcases e with ⟨a,b,c⟩
    obtain ⟨ha,hc⟩ := he
    obtain ⟨hp,hw,haddr,htime,hb,hf⟩ := TracePack.packAccess_spec w true c.isSome
      a (BitVec.ofNat w stamp) b (c.getD b)
    change c = some p.2 at hc
    refine ⟨hp, ?_, haddr.trans ha, ?_⟩
    · change (TracePack.packAccess w true c.isSome a (BitVec.ofNat w stamp) b (c.getD b)).getLsbD 1 = true
      rw [hw,hc]
      rfl
    · change (TracePack.packAccess w true c.isSome a (BitVec.ofNat w stamp) b (c.getD b)).extractLsb' (2+3*w) w = p.2
      rw [hf,hc]
      rfl
end TraceBridge

namespace TraceBridge
open TraceAccess
theorem packSlots_eq {w slots} (stamp : Nat) (es : List (Event w)) (h : es.length ≤ slots) :
    List.ofFn (fun i : Fin slots => packSlot stamp es i.val) =
      packEvents stamp es ++ List.replicate (slots-es.length) 0 := by
  apply List.ext_getElem
  · simp [packEvents_length]; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases he : i < es.length
    · have hh : i < (packEvents stamp es).length := by rwa [packEvents_length]
      rw [List.getElem_append_left hh, packEvents_get stamp es i he]
      simp [packSlot, List.getElem?_eq_getElem he]
    · have hh : ¬i < (packEvents stamp es).length := by simpa [packEvents_length] using he
      rw [List.getElem_append_right (Nat.le_of_not_gt hh)]
      simp [packSlot, List.getElem?_eq_none (Nat.le_of_not_gt he)]

theorem packSlots_filter {w slots} (stamp : Nat) (es : List (Event w)) (h : es.length ≤ slots) :
    (List.ofFn (fun i : Fin slots => packSlot stamp es i.val)).filter present = packEvents stamp es := by
  rw [packSlots_eq stamp es h, List.filter_append, packEvents_filter]
  simp [present]

theorem packEvents_append {w} (stamp : Nat) (xs ys : List (Event w)) :
    packEvents stamp (xs ++ ys) =
      packEvents stamp xs ++ packEvents (stamp+xs.length) ys := by
  induction xs generalizing stamp with
  | nil => simp [packEvents]
  | cons x xs ih =>
    simp only [List.cons_append, packEvents, ih, List.length_cons]
    rw [show stamp + 1 + xs.length = stamp + (xs.length + 1) by omega]

theorem packEvents_readPreserve {w} (stamp : Nat) (es : List (Event w)) :
    ∀ a ∈ packEvents stamp es, writes a = false → before a = after a := by
  induction es generalizing stamp with
  | nil => simp [packEvents]
  | cons e es ih =>
    intro a ha hw
    simp only [packEvents,List.mem_cons] at ha
    rcases ha with rfl | ha
    · rcases e with ⟨ad,old,wr⟩
      have hm := (packEvent_fields stamp (ad,old,wr)).2.2
      obtain ⟨_,_,hb,hwrite,hafter⟩ := hm
      rw [hwrite] at hw
      cases wr <;> simp_all
    · exact ih _ _ ha hw
end TraceBridge

namespace TraceBridge
theorem runFull_OK {w : Nat} {Configuration Expr Assignment : Type*} (slots : Nat) (hs : 0 < slots)
    (evalAt : Configuration → BitVec w → BitVec w → List (BitVec w) → Expr → BitVec w × Bool)
    (assign : Configuration → BitVec w → BitVec w → List (BitVec w) → Assignment → Configuration)
    (halted : Configuration → Bool) (pc : Configuration → BitVec w)
    (processor : WType (TraceRun.StepArity (Assignment := Assignment) (Expr := Expr))) :
    ∀ entry clock choice readOld exit es,
      TraceRun.runFull slots choice (evalAt entry clock) (assign entry clock)
        (halted entry) (pc entry) readOld processor = some (exit,es) →
      0 < es.length ∧ es.length ≤ slots ∧ TraceRun.Good readOld es ∧
        ∀ readOld', TraceRun.Good readOld' es →
          TraceRun.runFull slots choice (evalAt entry clock) (assign entry clock)
            (halted entry) (pc entry) readOld' processor = some (exit,es) := by
  intro entry clock choice readOld exit es hr
  obtain ⟨hp,hl,hg⟩ := TraceRun.runFull_sound slots hs choice (evalAt entry clock)
    (assign entry clock) (halted entry) (pc entry) readOld processor exit es hr
  refine ⟨by have := hp.length_le; simp at this; omega, hl,hg,?_⟩
  intro readOld' hgood
  exact TraceRun.runFull_transfer slots hs choice _ _ _ _ readOld readOld' processor exit es hr hgood
end TraceBridge

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
abbrev Access := TraceAccess.Access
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

/-- A fold over statically wired items, with raw pins retained for free
at each stage. Gate cost is additive, not multiplied by the accumulator width. -/
theorem realizes_scan {n m k A B : Nat}
    (initial : Bits n → Bits m)
    (step : Fin k → Bits n → Bits m → Bits m)
    (hi : realizes initial A)
    (hs : ∀ i, realizes (fun x : Bits (n+m) =>
       step i (fun j => x (j.castAdd m)) (fun j => x (j.natAdd n))) B) :
    realizes (fun x => (List.ofFn fun i : Fin k => i).foldl (fun acc i => step i x acc) (initial x))
       (A+k*B) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    have hh := ih (fun i => step i.castSucc) (fun i => hs i.castSucc)
    have hp := realizes_parallel (realizes_input (n:=n) (m:=n) id) hh
    have hc := realizes_comp hp (hs (Fin.last k))
    have he : (fun x : Bits n => step (Fin.last k)
      (fun j => Fin.append x ((List.ofFn fun i : Fin k=>i).foldl
         (fun acc i => step i.castSucc x acc) (initial x)) (j.castAdd m))
      (fun j => Fin.append x ((List.ofFn fun i : Fin k=>i).foldl
        (fun acc i => step i.castSucc x acc) (initial x)) (j.natAdd n))) =
      fun x => (List.ofFn fun i : Fin (k+1)=>i).foldl (fun acc i => step i x acc) (initial x) := by
      funext x
      simp only [Fin.append_left,Fin.append_right]
      rw [List.ofFn_succ_last, List.foldl_append]
      have hm : List.ofFn (fun i : Fin k=>i.castSucc) = (List.ofFn (fun i : Fin k=>i)).map Fin.castSucc := by
        simp [Function.comp_def]
      rw [hm,List.foldl_map]
      rfl
    simp only [id_eq] at hc
    rw [he] at hc
    simpa [Nat.succ_mul,Nat.add_assoc] using hc

/-- Constant-address memory lookup, fixed padded records, and a single
word accumulator. Inputs are raw circuit pins; each access is wired to them. -/
def lookupBits {n k w : Nat} (record : Fin k → Fin (2+4*w) → Fin n)
    (address : BitVec w) (x : Bits n) : BitVec w :=
  (List.ofFn fun i : Fin k => pack (fun j => x (record i j))).foldl
      (fun old a => if TraceAccess.present a && TraceAccess.addr a == address
                    then TraceAccess.after a else old) 0

theorem realizes_lookup {n k w : Nat} (record : Fin k → Fin (2+4*w) → Fin n)
    (address : BitVec w) :
    realizes (fun x => wordBits (lookupBits record address x))
      (k*(w*(2*w+4))) := by
  let step (i : Fin k) (x : Bits n) (acc : Bits w) : Bits w :=
    wordBits (if TraceAccess.present (pack fun j=>x (record i j)) &&
        TraceAccess.addr (pack fun j=>x (record i j)) == address
      then TraceAccess.after (pack fun j=>x (record i j)) else pack acc)
  have hs : ∀ i, realizes (fun x : Bits (n+w)=>step i
      (fun j=>x (j.castAdd w)) (fun j=>x (j.natAdd n))) (w*(2*w+4)) := by
    intro i
    let f : Fin (2+4*w) → Fin (n+w) := fun j=>(record i j).castAdd w
    have hp : realizes (fun x (_ : Fin 1)=>TraceAccess.present (pack fun j=>x (f j))) 0 := by
      have he : (fun x : Bits (n+w) => fun _ : Fin 1 => TraceAccess.present (pack fun j=>x (f j))) = fun x _ => x (f ⟨0,by omega⟩) := by
        funext x j; exact pack_bit _ ⟨0,by omega⟩
      rw [he]; exact bit_pin _
    have ha := extract_pins (a:=2) (b:=w) f (by omega)
    have he := realizes_eqConst ha address
    have hm := realizes_and hp he
    have hw := extract_pins (a:=2+3*w) (b:=w) f (by omega)
    have hv := word_pins (n:=n+w) (m:=w) (fun j=>j.natAdd n)
    have hh := realizes_wordMux hm hw hv
    simpa [step,f,TraceAccess.addr,TraceAccess.after,Nat.add_assoc] using hh
  have h := realizes_scan (fun _ : Bits n=>wordBits (0 : BitVec w)) step
      (realizes_const (wordBits (0 : BitVec w))) hs
  have he : (fun x : Bits n => (List.ofFn fun i : Fin k=>i).foldl
      (fun acc i=>step i x acc) (wordBits (0 : BitVec w))) =
       fun x=>wordBits (lookupBits record address x) := by
    funext x
    unfold lookupBits
    have hm : List.ofFn (fun i : Fin k=>pack (fun j=>x (record i j))) = (List.ofFn (fun i : Fin k=>i)).map (fun i=>pack (fun j=>x (record i j))) := by simp [Function.comp_def]
    rw [hm,List.foldl_map]
    generalize (List.ofFn fun i : Fin k=>i) = xs
    generalize (0 : BitVec w) = initial
    induction xs generalizing initial with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      change _ = _
      rw [show step i x (wordBits initial) = wordBits
          (if TraceAccess.present (pack fun j=>x (record i j)) &&
            TraceAccess.addr (pack fun j=>x (record i j)) == address
           then TraceAccess.after (pack fun j=>x (record i j)) else initial) by
             simp only [step]; rw [show pack (wordBits initial) = initial from pack_inverse initial]]
      exact ih _
  rw [he] at h
  simpa using h
end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
theorem radix_le {B a b c d : Nat} (hc : c < B) (hd : d < B) :
    a*B+c ≤ b*B+d ↔ a < b ∨ a=b ∧ c≤d := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab|hab|hab
    · exact Or.inl hab
    · exact Or.inr ⟨hab,by subst b; omega⟩
    · have hmul := Nat.mul_le_mul_right B (show b+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hmul
      omega
  · rintro (hab|⟨rfl,hcd⟩)
    · have hm := Nat.mul_le_mul_right B (show a+1 ≤ b by omega)
      rw [Nat.add_mul,one_mul] at hm
      omega
    · omega

def keyLE {w : Nat} (a b : TraceAccess.Access w) : Bool :=
  (present a && !present b) ||
    ((present a == present b) &&
       ((addr a).ult (addr b) || ((addr a == addr b) && !(time b).ult (time a))))

theorem keyLE_spec {w : Nat} (a b : TraceAccess.Access w) :
    keyLE a b = decide (TraceAccess.key a ≤ TraceAccess.key b) := by
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  simp only [keyLE,Bool.or_eq_true,Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq,BitVec.ult_eq_decide,decide_eq_true_eq,decide_eq_false_iff_not,not_lt]
  unfold TraceAccess.key
  rw [radix_le (time a).isLt (time b).isLt]
  have ha := (addr a).isLt
  have hb := (addr b).isLt
  cases hpa : present a <;> cases hpb : present b <;>
    simp [hpa,hpb,BitVec.toNat_inj] <;> omega

theorem realizes_keyLE {n w : Nat} (f g : Fin (2+4*w) → Fin n) :
    realizes (fun x (_ : Fin 1) => keyLE (pack (fun j=>x (f j))) (pack (fun j=>x (g j))))
      (20*w+10) := by
  have p (h : Fin (2+4*w) → Fin n) :
      realizes (fun x (_ : Fin 1)=>present (pack fun j=>x (h j))) 0 := by
    have he : (fun x : Bits n => fun _ : Fin 1=>present (pack fun j=>x (h j))) =
        fun x _=>x (h ⟨0,by omega⟩) := by
      funext x i; exact pack_bit _ ⟨0,by omega⟩
    rw [he]; exact bit_pin _
  have af := extract_pins (a:=2) (b:=w) f (by omega)
  have ag := extract_pins (a:=2) (b:=w) g (by omega)
  have tf := extract_pins (a:=2+w) (b:=w) f (by omega)
  have tg := extract_pins (a:=2+w) (b:=w) g (by omega)
  have h := realizes_or (realizes_and (p f) (realizes_not (p g)))
      (realizes_and (realizes_boolEq (p f) (p g)) (realizes_or (word_ult af ag)
        (realizes_and (word_eq af ag) (realizes_not (word_ult tg tf)))))
  apply realizes_mono (by simpa only [keyLE,TraceAccess.addr,TraceAccess.time] using h)
  omega

theorem realizes_compare_pick {n w : Nat} (f g : Fin (2+4*w) → Fin n) (smaller : Bool) :
    realizes (fun x => wordBits (if smaller == decide (TraceAccess.key (pack (fun j=>x (f j))) ≤
         TraceAccess.key (pack (fun j=>x (g j)))) then pack (fun j=>x (f j)) else pack (fun j=>x (g j))))
      ((2+4*w)*(20*w+14)) := by
  have hs := realizes_boolEq (realizes_const (n:=n) (m:=1) (fun _=>smaller)) (realizes_keyLE f g)
  have h := realizes_wordMux hs (word_pins f) (word_pins g)
  simpa only [keyLE_spec,Nat.zero_add,Nat.add_zero,Nat.add_assoc,show 10+1+3=14 by decide] using h

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
def flatWord {k m : Nat} (x : Bits (k*m)) (i : Fin k) : BitVec m :=
  pack (fun j=>x (finProdFinEquiv (i,j)))
def bitonicLayer {w : Nat} (levels stage offset : Nat) (ho : offset < levels)
    (x : Bits (2^levels*(2+4*w))) : Bits (2^levels*(2+4*w)) :=
  flatten (fun i => wordBits (TraceBitonic.layer (TraceAccess.key (w:=w)) stage offset
    (fun j => if hj : j<2^levels then flatWord x ⟨j,hj⟩ else 0) i.val))

theorem realizes_bitonicLayer {w : Nat} (levels stage offset : Nat) (ho : offset < levels) :
    realizes (bitonicLayer (w:=w) levels stage offset ho)
       (2^levels*((2+4*w)*(20*w+14))) := by
  let fs (i : Fin (2^levels)) (x : Bits (2^levels*(2+4*w))) : Bits (2+4*w) :=
    wordBits (TraceBitonic.layer (TraceAccess.key (w:=w)) stage offset
      (fun j => if hj : j<2^levels then flatWord x ⟨j,hj⟩ else 0) i.val)
  have hh : ∀ i, realizes (fs i) ((2+4*w)*(20*w+14)) := by
    intro i
    let p := TraceBitonic.partner levels offset ho i
    let f : Fin (2+4*w)→Fin (2^levels*(2+4*w)) := fun j=>finProdFinEquiv (min i p,j)
    let g : Fin (2+4*w)→Fin (2^levels*(2+4*w)) := fun j=>finProdFinEquiv (max i p,j)
    have h := realizes_compare_pick f g (decide (i.val<p.val) == !i.val.testBit (stage+1))
    have he : fs i = fun x=>wordBits (if (decide (i.val<p.val) == !i.val.testBit (stage+1)) ==
          decide (TraceAccess.key (pack fun j=>x (f j)) ≤ TraceAccess.key (pack fun j=>x (g j))) then
           pack fun j=>x (f j) else pack fun j=>x (g j)) := by
      funext x
      have hmin := (min i p).isLt
      have hmax := (max i p).isLt
      have hm : (min i p).val = min i.val p.val := Fin.val_min i p
      have hM : (max i p).val = max i.val p.val := Fin.val_max i p
      dsimp [fs,TraceBitonic.layer]
      change wordBits (if (decide (i.val<p.val) == !i.val.testBit (stage+1)) == _ then _ else _) = _
      have hpp : i.val ^^^ 2^offset = p.val := rfl
      simp only [hpp]
      have hlo : (if hj : i.val.min p.val < 2^levels then flatWord x ⟨i.val.min p.val,hj⟩ else 0) =
          pack (fun j=>x (f j)) := by
        have hlt : i.val.min p.val < 2^levels := by omega
        rw [dif_pos hlt]
        have heq : (⟨i.val.min p.val,hlt⟩ : Fin (2^levels)) = min i p := Fin.ext hm.symm
        rw [heq]; rfl
      have hhi : (if hj : i.val.max p.val < 2^levels then flatWord x ⟨i.val.max p.val,hj⟩ else 0) =
          pack (fun j=>x (g j)) := by
        have hlt : i.val.max p.val < 2^levels := by omega
        rw [dif_pos hlt]
        have heq : (⟨i.val.max p.val,hlt⟩ : Fin (2^levels)) = max i p := Fin.ext hM.symm
        rw [heq]; rfl
      have hlt1 : i.val.min p.val < 2^levels := by omega
      have hlt2 : i.val.max p.val < 2^levels := by omega
      simp only [dif_pos hlt1,dif_pos hlt2]
      have e1 : (⟨i.val.min p.val,hlt1⟩ : Fin (2^levels)) = min i p := Fin.ext hm.symm
      have e2 : (⟨i.val.max p.val,hlt2⟩ : Fin (2^levels)) = max i p := Fin.ext hM.symm
      rw [e1,e2]
      rfl
    rw [he]; exact h
  have h := realizes_fin_family fs (fun _=> (2+4*w)*(20*w+14)) hh
  change realizes (fun x=>flatten (fun i=>fs i x)) _
  simpa using h
end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
def memoryCheck {w : Nat} (a b : TraceAccess.Access w) : Bool :=
  !present b || before b == (if sameAddress a b then after a else 0)

theorem memoryCheck_spec {w : Nat} (a b : TraceAccess.Access w) :
    memoryCheck a b = true ↔ present b = true →
        before b = (if sameAddress a b then after a else 0) := by
  cases h : present b <;> simp [memoryCheck,h]

theorem present_pins {n w : Nat} (f : Fin (2+4*w) → Fin n) :
    realizes (fun x (_ : Fin 1)=>present (pack fun j=>x (f j))) 0 := by
  have he : (fun x : Bits n => fun _ : Fin 1=>present (pack fun j=>x (f j))) =
        fun x _=>x (f ⟨0,by omega⟩) := by
    funext x i; exact pack_bit _ ⟨0,by omega⟩
  rw [he]; exact bit_pin _

theorem realizes_memoryCheck {n w : Nat} (f g : Fin (2+4*w) → Fin n) :
    realizes (fun x (_ : Fin 1)=>memoryCheck (pack fun j=>x (f j)) (pack fun j=>x (g j)))
      (w*(2*w+5)+2*w+2) := by
  have af := extract_pins (a:=2) (b:=w) f (by omega)
  have ag := extract_pins (a:=2) (b:=w) g (by omega)
  have hsame := realizes_and (realizes_and (present_pins f) (present_pins g)) (word_eq af ag)
  have hafter := extract_pins (a:=2+3*w) (b:=w) f (by omega)
  have hbefore := extract_pins (a:=2+2*w) (b:=w) g (by omega)
  have hm := realizes_wordMux hsame hafter (realizes_const (n:=n) (wordBits (0 : BitVec w)))
  have he := word_eq hbefore hm
  have h := realizes_or (realizes_not (present_pins g)) he
  have hcost : 0+1+(0+w*(0+0+1+(0+0+2*w)+1+0+0+3)+2*w)+1 = w*(2*w+5)+2*w+2 := by ring
  rw [hcost] at h
  exact h

theorem realizes_initialMemoryCheck {n w : Nat} (g : Fin (2+4*w) → Fin n) :
    realizes (fun x (_ : Fin 1)=>memoryCheck 0 (pack fun j=>x (g j))) (2*w+2) := by
  have hb := extract_pins (a:=2+2*w) (b:=w) g (by omega)
  have h := realizes_or (realizes_not (present_pins g)) (realizes_eqConst hb 0)
  have hcost : 0+1+(0+2*w)+1 = 2*w+2 := by omega
  rw [hcost] at h
  simpa [memoryCheck,sameAddress,TraceAccess.present,TraceAccess.before] using h

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
def padWires {n k m p : Nat} (f : Fin k → Fin m → Fin n) (x : Bits n) : Bits (p*m) :=
    flatten (fun i : Fin p => if hi : i.val<k then fun j=>x (f ⟨i.val,hi⟩ j) else fun _=>false)

theorem realizes_padWires {n k m p : Nat} (f : Fin k → Fin m → Fin n) :
    realizes (padWires (p:=p) f) 0 := by
  have h : ∀ i : Fin p, realizes (fun x : Bits n=> if hi : i.val<k then
      fun j=>x (f ⟨i.val,hi⟩ j) else fun _=>false) 0 := by
    intro i
    by_cases hi : i.val<k
    · simpa [hi] using realizes_input (f ⟨i.val,hi⟩)
    · simpa [hi] using realizes_const (n:=n) (m:=m) (fun _=>false)
  change realizes (fun x=>flatten (fun i : Fin p=> if hi : i.val<k then fun j=>x (f ⟨i.val,hi⟩ j) else fun _=>false)) 0
  simpa using realizes_fin_family _ (fun _=>0) h
end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
def schedule (levels : Nat) : List (Nat×Nat) :=
  (List.range levels).flatMap fun s => ((List.range (s+1)).reverse).map (fun o=>(s,o))
theorem schedule_length (levels : Nat) : (schedule levels).length = TraceBitonic.depth levels := by
  simp [schedule, TraceBitonic.depth, List.length_flatMap]
theorem schedule_offset (levels : Nat) (a : Nat×Nat) (ha : a ∈ schedule levels) : a.2<levels := by
  simp only [schedule,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at ha
  obtain ⟨s,hs,o,ho,rfl⟩ := ha
  omega

def layerTotal {w : Nat} (levels : Nat) (a : Nat×Nat)
    (x : Bits (2^levels*(2+4*w))) : Bits (2^levels*(2+4*w)) :=
  if h : a.2<levels then bitonicLayer (w:=w) levels a.1 a.2 h x else x

def sortedBits {w : Nat} (levels : Nat) (x : Bits (2^levels*(2+4*w))) :=
    (schedule levels).foldl (fun acc a=>layerTotal (w:=w) levels a acc) x

theorem realizes_sortedBits (w levels : Nat) :
    realizes (sortedBits (w:=w) levels)
      (TraceBitonic.depth levels*(2^levels*((2+4*w)*(20*w+14)))) := by
  let B := 2^levels*((2+4*w)*(20*w+14))
  let fs := (schedule levels).map (fun a=>(layerTotal (w:=w) levels a,B))
  have hfs : ∀ f ∈ fs, realizes f.1 f.2 := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    have ho := schedule_offset _ _ ha
    change realizes (layerTotal (w:=w) levels a) B
    have he : layerTotal (w:=w) levels a = bitonicLayer (w:=w) levels a.1 a.2 ho := by
      funext x; unfold layerTotal; rw [dif_pos ho]
    rw [he]; exact realizes_bitonicLayer (w:=w) levels a.1 a.2 ho
  have h := realizes_stages (realizes_input (n:=2^levels*(2+4*w)) id) fs hfs
  have he : (fun x : Bits (2^levels*(2+4*w))=>fs.foldl (fun y f=>f.1 y) (fun j=>x (id j))) =
       sortedBits (w:=w) levels := by
    funext x
    simp [fs,sortedBits,List.foldl_map,Function.comp_def]
  rw [he] at h
  have hc : (fs.map Prod.snd).sum = TraceBitonic.depth levels * B := by
    simp [fs,List.map_map,Function.comp_def,schedule_length]
  rw [hc] at h
  simpa [B] using h

/-- One flat bitonic layer realizes the same native word layer on every
in-range index. Outside the range no value is consulted. -/
theorem flatWord_layer {w : Nat} (levels stage offset : Nat) (ho : offset<levels)
    (x : Bits (2^levels*(2+4*w))) (f : Nat→TraceAccess.Access w)
    (hf : ∀ i : Fin (2^levels), flatWord x i = f i.val) (i : Fin (2^levels)) :
    flatWord (bitonicLayer (w:=w) levels stage offset ho x) i =
      TraceBitonic.layer TraceAccess.key stage offset f i.val := by
  have hpack : flatWord (bitonicLayer (w:=w) levels stage offset ho x) i =
    TraceBitonic.layer TraceAccess.key stage offset
      (fun j=>if hj : j<2^levels then flatWord x ⟨j,hj⟩ else 0) i.val := by
    unfold flatWord bitonicLayer
    simp only [flatten_pair]
    exact pack_inverse _
  rw [hpack]
  let p := TraceBitonic.partner levels offset ho i
  have hp : p.val = i.val ^^^ 2^offset := rfl
  have hm : i.val.min p.val < 2^levels := lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
  have hM : i.val.max p.val < 2^levels := max_lt i.isLt p.isLt
  have hx : i.val.xor (2^offset) < 2^levels := p.isLt
  have hm' : i.val.min (i.val.xor (2^offset)) < 2^levels := lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
  have hM' : i.val.max (i.val.xor (2^offset)) < 2^levels := max_lt i.isLt hx
  simp only [TraceBitonic.layer, dif_pos hm',dif_pos hM',hf]

theorem schedule_fold {A : Type} (step : Nat→Nat→A→A) (levels : Nat) (x : A) :
    (schedule levels).foldl (fun acc a=>step a.1 a.2 acc) x =
      (List.range levels).foldl (fun prev s=>((List.range (s+1)).reverse).foldl
        (fun acc o=>step s o acc) prev) x := by
  unfold schedule
  rw [List.foldl_flatMap]
  congr 1
  funext acc s
  rw [List.foldl_map]

theorem sortedBits_native {w : Nat} (levels : Nat)
    (x : Bits (2^levels*(2+4*w))) (f : Nat→TraceAccess.Access w)
    (hf : ∀ i : Fin (2^levels), flatWord x i = f i.val) (i : Fin (2^levels)) :
    flatWord (sortedBits (w:=w) levels x) i = TraceBitonic.network TraceAccess.key levels f i.val := by
  unfold sortedBits TraceBitonic.network
  rw [← schedule_fold (fun s o acc => TraceBitonic.layer TraceAccess.key s o acc)]
  generalize hs : schedule levels = as
  have ho : ∀ a ∈ as, a.2<levels := by rw [← hs]; exact schedule_offset _
  clear hs
  induction as generalizing x f with
  | nil => exact hf i
  | cons a as ih =>
    simp only [List.foldl_cons]
    have ha := ho a (by simp)
    apply ih
    · intro j
      have he : layerTotal (w:=w) levels a x = bitonicLayer (w:=w) levels a.1 a.2 ha x := by
        unfold layerTotal; rw [dif_pos ha]
      rw [he]
      exact flatWord_layer levels _ _ ha x f hf j
    · intro b hb; exact ho b (by simp [hb])

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
def initializationCheck {w : Nat} (a : TraceAccess.Access w) (address value : BitVec w) : Bool :=
    present a && writes a && addr a == address && after a == value
theorem initializationCheck_spec {w : Nat} (a : TraceAccess.Access w) (address value : BitVec w) :
    initializationCheck a address value = true ↔
      present a = true ∧ writes a = true ∧ addr a = address ∧ after a = value := by
  simp [initializationCheck,and_assoc]
theorem writes_pins {n w : Nat} (f : Fin (2+4*w) → Fin n) :
    realizes (fun x (_ : Fin 1)=>writes (pack fun j=>x (f j))) 0 := by
  have he : (fun x : Bits n => fun _ : Fin 1=>writes (pack fun j=>x (f j))) =
        fun x _=>x (f ⟨1,by omega⟩) := by
    funext x i; exact pack_bit _ ⟨1,by omega⟩
  rw [he]; exact bit_pin _
theorem realizes_initializationCheck {n w : Nat} (f : Fin (2+4*w) → Fin n)
    (address : BitVec w) (value : Bits n→BitVec w)
    (hv : realizes (fun x=>wordBits (value x)) 0) :
    realizes (fun x (_ : Fin 1)=>initializationCheck (pack fun j=>x (f j)) address (value x))
       (4*w+3) := by
  have ha := extract_pins (a:=2) (b:=w) f (by omega)
  have hw := extract_pins (a:=2+3*w) (b:=w) f (by omega)
  have h := realizes_and (realizes_and (realizes_and (present_pins f) (writes_pins f))
      (realizes_eqConst ha address)) (word_eq hw hv)
  have hc : 0+0+1+(0+2*w)+1+(0+0+2*w)+1=4*w+3 := by omega
  rw [hc] at h
  exact h
end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
/-- Concrete memory predicate for a whole flat sorted array. -/
def sortedMemoryBits {k w : Nat} (x : Bits (k*(2+4*w))) : Bool :=
    decide (∀ i : Fin k,
      memoryCheck (if h : 0 < i.val then flatWord x ⟨i.val-1,by omega⟩ else 0)
        (flatWord x i) = true)
theorem realizes_sortedMemoryBits (k w : Nat) :
    realizes (fun x : Bits (k*(2+4*w)) => fun _ : Fin 1=>sortedMemoryBits x)
      (k*(w*(2*w+5)+2*w+3)) := by
  apply realizes_all
  intro i
  let g : Fin (2+4*w) → Fin (k*(2+4*w)) := fun j=>finProdFinEquiv (i,j)
  by_cases hi : 0 < i.val
  · let f : Fin (2+4*w) → Fin (k*(2+4*w)) := fun j=>finProdFinEquiv (⟨i.val-1,by omega⟩,j)
    simpa only [dif_pos hi,flatWord,f,g] using realizes_memoryCheck f g
  · have h := realizes_initialMemoryCheck g
    have hh := realizes_mono h (show 2*w+2 ≤ w*(2*w+5)+2*w+2 by omega)
    simpa only [dif_neg hi,flatWord,g] using hh

theorem sortedMemoryBits_spec {k w : Nat} (x : Bits (k*(2+4*w))) :
    sortedMemoryBits x = true ↔
      TraceAccess.sortedMemoryOK (List.ofFn (fun i : Fin k=>flatWord x i)) := by
  unfold sortedMemoryBits TraceAccess.sortedMemoryOK
  simp only [decide_eq_true_eq,List.forall_mem_zipIdx',List.length_ofFn]
  constructor
  · intro h i hi
    have hh := h ⟨i,hi⟩
    by_cases hz : i = 0
    · subst i; simpa [memoryCheck_spec] using hh
    · have hp : 0 < i := Nat.pos_of_ne_zero hz
      have hpred : i-1<k := by omega
      simpa [memoryCheck_spec,hz,hp,hpred,List.getElem?_eq_getElem] using hh
  · intro h i
    have hi := i.isLt
    have hh := h i.val hi
    by_cases hz : i.val = 0
    · have hp : ¬ 0 < i.val := by omega
      have he : i = (⟨0,by omega⟩ : Fin k) := Fin.ext hz
      rw [he]
      simpa [memoryCheck_spec,hz,hp] using hh
    · have hp : 0 < i.val := Nat.pos_of_ne_zero hz
      have hpred : i.val-1<k := by omega
      simpa [memoryCheck_spec,hz,hp,hpred,List.getElem?_eq_getElem] using hh

/-- An exit selection scan from an arbitrary initial word, retaining raw
pins and using one conditional word select per row. -/
def exitBits {n k w : Nat} (active : Fin k → Fin n)
    (result : Fin k → Fin w → Fin n) (initial : Fin w → Fin n) (x : Bits n) : BitVec w :=
    (List.ofFn fun i : Fin k=>i).foldl
      (fun acc i=>if x (active i) then pack (fun j=>x (result i j)) else acc)
      (pack (fun j=>x (initial j)))
theorem realizes_exitBits {n k w : Nat} (active : Fin k → Fin n)
    (result : Fin k → Fin w → Fin n) (initial : Fin w → Fin n) :
    realizes (fun x=>wordBits (exitBits active result initial x)) (k*(3*w)) := by
  let step (i : Fin k) (x : Bits n) (acc : Bits w) :=
    wordBits (if x (active i) then pack (fun j=>x (result i j)) else pack acc)
  have hs : ∀ i, realizes (fun x : Bits (n+w)=>step i
       (fun j=>x (j.castAdd w)) (fun j=>x (j.natAdd n))) (3*w) := by
    intro i
    have h := realizes_wordMux (bit_pin ((active i).castAdd w))
      (word_pins (fun j : Fin w=>(result i j).castAdd w)) (word_pins (fun j : Fin w=>j.natAdd n))
    simpa [step,Nat.mul_comm] using h
  have h := realizes_scan (fun x=>wordBits (pack (fun j=>x (initial j)))) step
     (word_pins initial) hs
  have he : (fun x : Bits n=> (List.ofFn fun i : Fin k=>i).foldl
      (fun acc i=>step i x acc) (wordBits (pack fun j=>x (initial j)))) =
      fun x=>wordBits (exitBits active result initial x) := by
    funext x
    unfold exitBits
    generalize (List.ofFn fun i : Fin k=>i) = xs
    generalize (pack (fun j=>x (initial j))) = init
    induction xs generalizing init with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      rw [show step i x (wordBits init) =
          wordBits (if x (active i) then pack (fun j=>x (result i j)) else init) by
            simp only [step]; rw [show pack (wordBits init) = init from pack_inverse init]]
      exact ih _
  rw [he] at h
  simpa using h

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
theorem realizes_extend {n w b : Nat} (f : Fin w → Fin n) :
    realizes (fun x : Bits n=>wordBits ((pack (fun j=>x (f j))).zeroExtend b)) 0 := by
  have h : ∀ i : Fin b, realizes (fun x (_ : Fin 1)=>
      ((pack (fun j=>x (f j))).zeroExtend b).getLsbD i.val) 0 := by
    intro i
    by_cases hi : i.val < w
    · have he : (fun x : Bits n=> fun _ : Fin 1=>
         ((pack (fun j=>x (f j))).zeroExtend b).getLsbD i.val) =
          fun x _=>x (f ⟨i.val,hi⟩) := by
        funext x j
        simpa [BitVec.getLsbD_setWidth,i.isLt] using pack_bit (fun j=>x (f j)) ⟨i.val,hi⟩
      rw [he]; exact bit_pin _
    · have he : (fun x : Bits n=> fun _ : Fin 1=>
         ((pack (fun j=>x (f j))).zeroExtend b).getLsbD i.val) =
          fun _ _=>false := by
        funext x j
        simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge, Nat.le_of_not_gt hi]
      rw [he]; exact realizes_const (fun _=>false)
  change realizes (fun x i=>((pack (fun j=>x (f j))).zeroExtend b).getLsbD i.val) 0
  simpa only [Nat.mul_zero] using realizes_fan _ 0 h

/-- Single timestamp/check-and-count stage. A count register large enough
to represent physical slots is independent of the data width. -/
def timeUpdate {w b : Nat} (a : TraceAccess.Access w) (count : BitVec b) (ok : Bool) :
    BitVec b × Bool :=
  (if present a then count+1 else count,
   ok && (!present a || (time a).zeroExtend b == count))

theorem realizes_timeUpdate {n w b : Nat}
    (f : Fin (2+4*w)→Fin n) (c : Fin b→Fin n) (valid : Fin n) :
    realizes (fun x=>Fin.append (wordBits (timeUpdate (pack fun j=>x (f j))
      (pack fun j=>x (c j)) (x valid)).1)
      (fun _ : Fin 1=>(timeUpdate (pack fun j=>x (f j))
      (pack fun j=>x (c j)) (x valid)).2)) (b*(b*(5*b+2)+3)+2*b+3) := by
  have hp := present_pins f
  have hc := word_pins c
  have hplus := realizes_word_comp hc (realizes_const (n:=n) (wordBits (1 : BitVec b))) (realizes_wordAdd b)
  have hcount := realizes_wordMux hp hplus hc
  let tm : Fin w→Fin n := fun j=>f ⟨2+w+j.val,by have := j.isLt; omega⟩
  have ht : realizes (fun x : Bits n=>wordBits ((time (pack fun j=>x (f j))).zeroExtend b)) 0 := by
    have he : (fun x : Bits n=>time (pack fun j=>x (f j))) = fun x=>pack (fun j=>x (tm j)) := by
      funext x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [time,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
      have h1 : 2+w+i < 2+4*w := by omega
      rw [show (pack (fun j=>x (f j))).getLsbD (2+w+i) = x (f ⟨2+w+i,h1⟩) from pack_bit _ ⟨_,h1⟩]
      exact (pack_bit (fun j=>x (tm j)) ⟨i,hi⟩).symm
    rw [show (fun x : Bits n=>wordBits ((time (pack fun j=>x (f j))).zeroExtend b)) = fun x=>wordBits ((pack (fun j=>x (tm j))).zeroExtend b) by funext x; rw [congrFun he x]]
    exact realizes_extend tm
  have hok := realizes_and (bit_pin valid) (realizes_or (realizes_not hp) (word_eq ht hc))
  have h := realizes_parallel hcount hok
  have hcost : b*(0+(0+0+b*(5*b+2))+0+3)+(0+(0+1+(0+0+2*b)+1)+1) = b*(b*(5*b+2)+3)+2*b+3 := by ring
  rw [hcost] at h
  exact h

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
abbrev TimeState (b : Nat) := BitVec b × Bool
def timeEncode {b : Nat} (s : TimeState b) : Bits (b+1) :=
  Fin.append (wordBits s.1) (fun _ : Fin 1=>s.2)
def timeDecode {b : Nat} (x : Bits (b+1)) : TimeState b :=
  (pack (fun j=>x (j.castAdd 1)),x (Fin.last b))
theorem timeDecode_encode {b : Nat} (s : TimeState b) : timeDecode (timeEncode s) = s := by
  rcases s with ⟨c,ok⟩
  simp only [timeDecode,timeEncode,Fin.append_left,Prod.mk.injEq]
  constructor
  · exact pack_inverse c
  · exact Fin.append_right (wordBits c) (fun _ : Fin 1=>ok) 0

def timeFold {n k w b : Nat} (f : Fin k → Fin (2+4*w) → Fin n)
    (x : Bits n) : TimeState b :=
  (List.ofFn fun i : Fin k=>i).foldl
    (fun acc i=> timeUpdate (pack (fun j=>x (f i j))) acc.1 acc.2) (0,true)

theorem realizes_timeFold {n k w b : Nat} (f : Fin k → Fin (2+4*w) → Fin n) :
    realizes (fun x=>timeEncode (timeFold (b:=b) f x))
      (k*(b*(b*(5*b+2)+3)+2*b+3)) := by
  let step (i : Fin k) (x : Bits n) (acc : Bits (b+1)) :=
    timeEncode (timeUpdate (pack (fun j=>x (f i j))) (timeDecode acc).1 (timeDecode acc).2)
  have hs : ∀ i, realizes (fun x : Bits (n+(b+1))=>step i
      (fun j=>x (j.castAdd (b+1))) (fun j=>x (j.natAdd n)))
      (b*(b*(5*b+2)+3)+2*b+3) := by
    intro i
    exact realizes_timeUpdate (fun j=>(f i j).castAdd (b+1))
       (fun j=>(j.castAdd 1).natAdd n) ((Fin.last b).natAdd n)
  have h := realizes_scan (fun _ : Bits n=>timeEncode (0,true)) step
     (realizes_const (timeEncode (0,true))) hs
  have he : (fun x : Bits n => (List.ofFn fun i : Fin k=>i).foldl
      (fun acc i=>step i x acc) (timeEncode (0,true))) =
      fun x=>timeEncode (timeFold (b:=b) f x) := by
    funext x
    unfold timeFold
    generalize (List.ofFn fun i : Fin k=>i) = xs
    generalize ((0,true) : TimeState b) = initial
    induction xs generalizing initial with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      rw [show step i x (timeEncode initial) =
         timeEncode (timeUpdate (pack fun j=>x (f i j)) initial.1 initial.2) by
           simp only [step,timeDecode_encode]]
      exact ih _
  rw [he] at h
  simpa using h

theorem timeFold_general {w b : Nat} (xs : List (TraceAccess.Access w))
    (c : BitVec b) (ok : Bool) (hb : w ≤ b) :
    xs.foldl (fun (s : TimeState b) a=>timeUpdate a s.1 s.2) (c,ok) =
     (SignedTraceLocalChecks.countScanBV present c xs,
      ok && SignedTraceLocalChecks.timeScanBV present (fun a=>(time a).toNat) c xs) := by
  induction xs generalizing c ok with
  | nil => simp [SignedTraceLocalChecks.countScanBV,SignedTraceLocalChecks.timeScanBV]
  | cons a xs ih =>
    simp only [List.foldl_cons]
    change List.foldl (fun s a=>timeUpdate a s.1 s.2) ((timeUpdate a c ok).1,(timeUpdate a c ok).2) xs = _
    rw [ih]
    simp only [timeUpdate]
    cases h : present a
    · simp [h,SignedTraceLocalChecks.countScanBV,SignedTraceLocalChecks.timeScanBV]
    · have he : ((time a).zeroExtend b == c) = ((time a).toNat == c.toNat) := by
        apply Bool.eq_iff_iff.2
        simp only [beq_iff_eq]
        rw [← BitVec.toNat_inj]
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le (time a).isLt (Nat.pow_le_pow_right (by decide) hb))]
      simp [h,he,SignedTraceLocalChecks.countScanBV,SignedTraceLocalChecks.timeScanBV,Bool.and_assoc]

end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly TraceAccess
def timeBound {n k w : Nat} (b N : Nat) (f : Fin k→Fin (2+4*w)→Fin n) (x : Bits n) : Bool :=
  let s := timeFold (b:=b) f x
  s.2 && !((BitVec.ofNat b N).ult s.1)
theorem realizes_timeBound {n k w : Nat} (b N : Nat) (f : Fin k→Fin (2+4*w)→Fin n) :
    realizes (fun x (_ : Fin 1)=>timeBound b N f x)
      (k*(b*(b*(5*b+2)+3)+2*b+3)+6*b+3) := by
  have h := realizes_timeFold (b:=b) f
  have hs := word_pins (n:=b+1) (fun j : Fin b=>j.castAdd 1)
  have hc := realizes_const (n:=b+1) (wordBits (BitVec.ofNat b N))
  have hh := realizes_and (bit_pin (Fin.last b)) (realizes_not (word_ult hc hs))
  have h' := realizes_comp h hh
  have he : (fun x : Bits n=> fun _ : Fin 1=>
      (timeEncode (timeFold (b:=b) f x)) (Fin.last b) &&
      !((BitVec.ofNat b N).ult (pack fun j=>(timeEncode (timeFold (b:=b) f x)) (j.castAdd 1)))) =
     fun x _=>timeBound b N f x := by
    funext x j
    have h1 := timeDecode_encode (timeFold (b:=b) f x)
    change ((timeDecode (timeEncode (timeFold (b:=b) f x))).2 &&
      !((BitVec.ofNat b N).ult (timeDecode (timeEncode (timeFold (b:=b) f x))).1)) = _
    rw [h1]; rfl
  rw [he] at h'
  have hcost : k*(b*(b*(5*b+2)+3)+2*b+3)+(0+(0+0+(6*b+1)+1)+1) =
      k*(b*(b*(5*b+2)+3)+2*b+3)+6*b+3 := by omega
  rw [hcost] at h'; exact h'

theorem timeBound_spec {n k w : Nat} (b N : Nat) (f : Fin k→Fin (2+4*w)→Fin n) (x : Bits n)
    (hb : w ≤ b) (hk : k < 2^b) (hN : N < 2^b) :
    let raw := List.ofFn (fun i : Fin k=>pack (fun j=>x (f i j)))
    timeBound b N f x = true ↔
      (raw.filter present).length ≤ N ∧
      ∀ p ∈ (raw.filter present).zipIdx, (time p.1).toNat = p.2 := by
  let raw := List.ofFn (fun i : Fin k=>pack (fun j=>x (f i j)))
  have hr : raw.length = k := by simp [raw]
  have hf : timeFold (b:=b) f x = raw.foldl
      (fun (s : TimeState b) a=>timeUpdate a s.1 s.2) (0,true) := by
    unfold timeFold raw
    rw [show List.ofFn (fun i : Fin k=>pack (fun j=>x (f i j))) =
      (List.ofFn (fun i : Fin k=>i)).map (fun i=>pack (fun j=>x (f i j))) by simp [Function.comp_def]]
    rw [List.foldl_map]
  change timeBound b N f x = true ↔ _
  unfold timeBound
  rw [hf,timeFold_general _ _ _ hb]
  have hlen : (0 : BitVec b).toNat + raw.length < 2^b := by simp [hr,hk]
  rw [SignedTraceLocalChecks.timeScanBV_exact _ _ _ _ hlen]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',BitVec.ult_eq_decide,decide_eq_false_iff_not,not_lt]
  rw [SignedTraceLocalChecks.countScanBV_toNat _ _ _ hlen]
  simp only [BitVec.toNat_zero,zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hN,
    SignedTraceLocalChecks.countPresent_spec,SignedTraceLocalChecks.timeScan_spec]
  simpa [raw] using (and_comm (a:=∀ p ∈ (raw.filter present).zipIdx, (time p.1).toNat = p.2) (b:=(raw.filter present).length ≤ N))
end TraceGlobal

namespace TraceGlobal
open SignedTraceCircuit SignedTraceAssembly
def rowPadding {m : Nat} (r : BitVec m) : Bool := r.getLsbD 0 || r == 0
theorem rowPadding_spec {m : Nat} (r : BitVec m) :
    rowPadding r = true ↔ (r.getLsbD 0 = false → r = 0) := by
  cases h : r.getLsbD 0 <;> simp [rowPadding,h]
theorem realizes_rowPadding {n m : Nat} (hm : 0 < m) (f : Fin m→Fin n) :
    realizes (fun x (_ : Fin 1)=>rowPadding (pack fun j=>x (f j))) (2*m+1) := by
  have h := realizes_or (bit_pin (f ⟨0,hm⟩)) (realizes_eqConst (word_pins f) 0)
  have he : (fun x : Bits n=> fun _ : Fin 1=>x (f ⟨0,hm⟩) || (pack fun j=>x (f j)) == 0) =
     fun x _=>rowPadding (pack fun j=>x (f j)) := by
    funext x i
    unfold rowPadding
    rw [show (pack fun j=>x (f j)).getLsbD 0 = x (f ⟨0,hm⟩) from pack_bit _ ⟨0,hm⟩]
  rw [he] at h
  simpa using h

def rowLink {m w s : Nat} (r t : BitVec m) : Bool :=
  !(t.getLsbD 0) || (r.extractLsb' (4+2*w+s) s == t.extractLsb' (4+2*w) s &&
      r.getLsbD (3+w) == t.getLsbD (2+w))
theorem rowLink_spec {m w s : Nat} (r t : BitVec m) :
    rowLink (w:=w) (s:=s) r t = true ↔ (t.getLsbD 0 = true →
      r.extractLsb' (4+2*w+s) s = t.extractLsb' (4+2*w) s ∧
      r.getLsbD (3+w) = t.getLsbD (2+w)) := by
  cases h : t.getLsbD 0 <;> simp [rowLink,h]
theorem realizes_rowLink {n m w s : Nat} (hm : 4+2*w+2*s ≤ m)
    (f g : Fin m→Fin n) :
    realizes (fun x (_ : Fin 1)=>rowLink (w:=w) (s:=s)
      (pack fun j=>x (f j)) (pack fun j=>x (g j))) (2*s+4) := by
  have h0 : 0 < m := by omega
  have h1 : 3+w < m := by omega
  have h2 : 2+w < m := by omega
  have ha := extract_pins (a:=4+2*w+s) (b:=s) f (by omega)
  have hb := extract_pins (a:=4+2*w) (b:=s) g (by omega)
  have h := realizes_or (realizes_not (bit_pin (g ⟨0,h0⟩)))
    (realizes_and (word_eq ha hb) (realizes_boolEq (bit_pin (f ⟨3+w,h1⟩)) (bit_pin (g ⟨2+w,h2⟩))))
  have he : (fun x : Bits n=> fun _ : Fin 1=>!x (g ⟨0,h0⟩) ||
      (((pack fun j=>x (f j)).extractLsb' (4+2*w+s) s ==
        (pack fun j=>x (g j)).extractLsb' (4+2*w) s) &&
       (x (f ⟨3+w,h1⟩) == x (g ⟨2+w,h2⟩)))) =
        fun x _=>rowLink (w:=w) (s:=s) (pack fun j=>x (f j)) (pack fun j=>x (g j)) := by
    funext x i
    unfold rowLink
    rw [show (pack fun j=>x (g j)).getLsbD 0 = x (g ⟨0,h0⟩) from pack_bit _ ⟨0,h0⟩,
        show (pack fun j=>x (f j)).getLsbD (3+w) = x (f ⟨3+w,h1⟩) from pack_bit _ ⟨_,h1⟩,
        show (pack fun j=>x (g j)).getLsbD (2+w) = x (g ⟨2+w,h2⟩) from pack_bit _ ⟨_,h2⟩]
  rw [he] at h
  have hc : 0+1+(0+0+2*s+(0+0+1)+1)+1=2*s+4 := by omega
  rw [hc] at h; exact h

end TraceGlobal
namespace TraceCore
open SignedTraceCircuit
theorem bits_length {w} (a : BitVec w) : (bits a).length = w := by simp [bits]
theorem bits_get {w} (a : BitVec w) (i : Fin w) :
    (bits a)[i.val]'(by rw [bits_length]; exact i.isLt) = a.getLsbD i.val := by
  simp [bits]
theorem blocks_length {w} (xs : List (BitVec w)) :
    (xs.flatMap bits).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons,bits_length,ih,Nat.add_mul,Nat.add_comm]
theorem block_get {w} (xs : List (BitVec w)) (i : Nat) (hi : i < xs.length)
    (j : Fin w) :
    (xs.flatMap bits)[i*w+j.val]'(by rw [blocks_length]; have := Nat.mul_le_mul_right w (show i+1 ≤ xs.length by omega); rw [Nat.add_mul,Nat.one_mul] at this; omega) =
      xs[i].getLsbD j.val := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [bits_length]; exact j.isLt)]
      exact bits_get a j
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem_append_right (by rw [bits_length]; omega)]
      simp only [bits_length]
      have h : i*w+w+j.val-w=i*w+j.val := by omega
      simp only [h]
      exact ih i (by simpa using hi)

theorem blockFn_get {k w} (f : Fin k → BitVec w) (i : Fin k) (j : Fin w) :
    ((List.ofFn f).flatMap bits)[i.val*w+j.val]'(by rw [blocks_length,List.length_ofFn]; have := Nat.mul_le_mul_right w (show i.val+1 ≤ k by omega); rw [Nat.add_mul,Nat.one_mul] at this; omega) = (f i).getLsbD j.val := by
  rw [block_get (List.ofFn f) i.val (by simp) j, List.getElem_ofFn]
end TraceCore

namespace TraceCore
open SignedTraceCircuit
structure Layout where
  initRows : Nat
  N : Nat
  rowWidth : Nat
  accessWidth : Nat
  stateWidth : Nat
  inputWords : Nat
  outputWords : Nat
  w : Nat

def Layout.inputSize (l : Layout) :=
  l.initRows*l.accessWidth + l.N*l.rowWidth +
    (l.stateWidth+1+(l.inputWords+l.outputWords)*l.w)

def Layout.traceSize (l : Layout) := l.initRows*l.accessWidth+l.N*l.rowWidth

def Layout.pins (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w) : List Bool :=
  (List.ofFn a).flatMap bits ++ (List.ofFn r).flatMap bits ++ bits state ++ [sign] ++
    (List.ofFn input).flatMap bits ++ (List.ofFn output).flatMap bits

theorem Layout.pins_length (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w) :
    (l.pins a r state sign input output).length = l.inputSize := by
  simp only [Layout.pins,Layout.inputSize,List.length_append,blocks_length,bits_length,List.length_ofFn,List.length_cons,List.length_nil,Nat.add_mul]
  omega

def Layout.initPin (l : Layout) (i : Fin l.initRows) (j : Fin l.accessWidth) : Fin l.inputSize :=
  ⟨i.val*l.accessWidth+j.val, by
    unfold Layout.inputSize
    have h := Nat.mul_le_mul_right l.accessWidth (show i.val+1 ≤ l.initRows by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega⟩

def Layout.rowPin (l : Layout) (i : Fin l.N) (j : Fin l.rowWidth) : Fin l.inputSize :=
  ⟨l.initRows*l.accessWidth+i.val*l.rowWidth+j.val, by
    unfold Layout.inputSize
    have h := Nat.mul_le_mul_right l.rowWidth (show i.val+1 ≤ l.N by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega⟩

def Layout.statePin (l : Layout) (j : Fin l.stateWidth) : Fin l.inputSize :=
  ⟨l.initRows*l.accessWidth+l.N*l.rowWidth+j.val, by unfold Layout.inputSize; omega⟩

def Layout.signPin (l : Layout) : Fin l.inputSize :=
  ⟨l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth, by unfold Layout.inputSize; omega⟩

def Layout.inputPin (l : Layout) (i : Fin l.inputWords) (j : Fin l.w) : Fin l.inputSize :=
  ⟨l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth+1+i.val*l.w+j.val, by
    unfold Layout.inputSize
    have h := Nat.mul_le_mul_right l.w (show i.val+1 ≤ l.inputWords by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [Nat.add_mul]
    omega⟩

def Layout.outputPin (l : Layout) (i : Fin l.outputWords) (j : Fin l.w) : Fin l.inputSize :=
  ⟨l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val, by
    unfold Layout.inputSize
    have h := Nat.mul_le_mul_right l.w (show i.val+1 ≤ l.outputWords by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [Nat.add_mul]
    omega⟩

def Layout.assignment (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w) :
    (Fin l.inputSize → Bool) := fun i => ((l.pins a r state sign input output)[i.val]?).getD false

theorem Layout.assignment_list (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w) :
    List.ofFn (l.assignment a r state sign input output) = l.pins a r state sign input output := by
  apply List.ext_getElem
  · simp [pins_length]
  · intro i hi hj
    simp [assignment, List.getElem?_eq_getElem hj]
end TraceCore

namespace TraceCore
open SignedTraceCircuit
variable (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w)

theorem Layout.initPin_spec (i : Fin l.initRows) (j : Fin l.accessWidth) :
    l.assignment a r state sign input output (l.initPin i j) = (a i).getLsbD j.val := by
  unfold Layout.assignment Layout.initPin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  have hb : i.val*l.accessWidth+j.val < ((List.ofFn a).flatMap bits).length := by
    rw [blocks_length,List.length_ofFn]
    have h := Nat.mul_le_mul_right l.accessWidth (show i.val+1≤l.initRows by omega)
    rw [Nat.add_mul,Nat.one_mul] at h; omega
  rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]
  simp only [Option.getD_some]
  exact blockFn_get a i j

theorem Layout.rowPin_spec (i : Fin l.N) (j : Fin l.rowWidth) :
    l.assignment a r state sign input output (l.rowPin i j) = (r i).getLsbD j.val := by
  unfold Layout.assignment Layout.rowPin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.initRows*l.accessWidth+i.val*l.rowWidth+j.val-l.initRows*l.accessWidth=i.val*l.rowWidth+j.val by omega]
  have hb : i.val*l.rowWidth+j.val < ((List.ofFn r).flatMap bits).length := by
    rw [blocks_length,List.length_ofFn]
    have h := Nat.mul_le_mul_right l.rowWidth (show i.val+1≤l.N by omega)
    rw [Nat.add_mul,Nat.one_mul] at h; omega
  rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]
  simp only [Option.getD_some]
  exact blockFn_get r i j

theorem Layout.statePin_spec (j : Fin l.stateWidth) :
    l.assignment a r state sign input output (l.statePin j) = state.getLsbD j.val := by
  unfold Layout.assignment Layout.statePin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.initRows*l.accessWidth+l.N*l.rowWidth+j.val-l.initRows*l.accessWidth=l.N*l.rowWidth+j.val by omega]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.N*l.rowWidth+j.val-l.N*l.rowWidth=j.val by omega]
  have hb : j.val < (bits state).length := by rw [bits_length]; exact j.isLt
  rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]
  simp only [Option.getD_some]
  exact bits_get state j

theorem Layout.signPin_spec :
    l.assignment a r state sign input output l.signPin = sign := by
  unfold Layout.assignment Layout.signPin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth-l.initRows*l.accessWidth=l.N*l.rowWidth+l.stateWidth by omega]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.N*l.rowWidth+l.stateWidth-l.N*l.rowWidth=l.stateWidth by omega]
  rw [List.getElem?_append_right (by rw [bits_length])]
  simp [bits_length]
end TraceCore

namespace TraceCore
open SignedTraceCircuit
variable (l : Layout) (a : Fin l.initRows → BitVec l.accessWidth)
    (r : Fin l.N → BitVec l.rowWidth) (state : BitVec l.stateWidth) (sign : Bool)
    (input : Fin l.inputWords → BitVec l.w) (output : Fin l.outputWords → BitVec l.w)
theorem Layout.inputPin_spec (i : Fin l.inputWords) (j : Fin l.w) :
    l.assignment a r state sign input output (l.inputPin i j) = (input i).getLsbD j.val := by
  unfold Layout.assignment Layout.inputPin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth+1+i.val*l.w+j.val-l.initRows*l.accessWidth=l.N*l.rowWidth+l.stateWidth+1+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.N*l.rowWidth+l.stateWidth+1+i.val*l.w+j.val-l.N*l.rowWidth=l.stateWidth+1+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by rw [bits_length]; omega)]
  simp only [bits_length]
  rw [show l.stateWidth+1+i.val*l.w+j.val-l.stateWidth=1+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons,List.length_nil,Nat.zero_add]
  rw [show 1+i.val*l.w+j.val-1=i.val*l.w+j.val by omega]
  have hb : i.val*l.w+j.val < ((List.ofFn input).flatMap bits).length := by
    rw [blocks_length,List.length_ofFn]
    have h := Nat.mul_le_mul_right l.w (show i.val+1≤l.inputWords by omega)
    rw [Nat.add_mul,Nat.one_mul] at h; omega
  rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]
  simp only [Option.getD_some]
  exact blockFn_get input i j

theorem Layout.outputPin_spec (i : Fin l.outputWords) (j : Fin l.w) :
    l.assignment a r state sign input output (l.outputPin i j) = (output i).getLsbD j.val := by
  unfold Layout.assignment Layout.outputPin Layout.pins
  simp only [Fin.val_mk,List.append_assoc]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.initRows*l.accessWidth+l.N*l.rowWidth+l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val-l.initRows*l.accessWidth=l.N*l.rowWidth+l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.N*l.rowWidth+l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val-l.N*l.rowWidth=l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by rw [bits_length]; omega)]
  simp only [bits_length]
  rw [show l.stateWidth+1+l.inputWords*l.w+i.val*l.w+j.val-l.stateWidth=1+l.inputWords*l.w+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons,List.length_nil,Nat.zero_add]
  rw [show 1+l.inputWords*l.w+i.val*l.w+j.val-1=l.inputWords*l.w+i.val*l.w+j.val by omega]
  rw [List.getElem?_append_right (by rw [blocks_length,List.length_ofFn]; omega)]
  simp only [blocks_length,List.length_ofFn]
  rw [show l.inputWords*l.w+i.val*l.w+j.val-l.inputWords*l.w=i.val*l.w+j.val by omega]
  have hb : i.val*l.w+j.val < ((List.ofFn output).flatMap bits).length := by
    rw [blocks_length,List.length_ofFn]
    have h := Nat.mul_le_mul_right l.w (show i.val+1≤l.outputWords by omega)
    rw [Nat.add_mul,Nat.one_mul] at h; omega
  rw [List.getElem?_eq_getElem hb]
  simpa only [Option.getD_some] using blockFn_get output i j
end TraceCore

namespace TraceCore
open SignedTraceCircuit
def Layout.rawPin (l : Layout) (slots base : Nat) (hs : 0 < slots)
    (hw : base+slots*l.accessWidth ≤ l.rowWidth)
    (i : Fin (l.initRows+l.N*slots)) (j : Fin l.accessWidth) : Fin l.inputSize :=
  if hi : i.val < l.initRows then l.initPin ⟨i.val,hi⟩ j else
    l.rowPin ⟨(i.val-l.initRows)/slots, by
      apply (Nat.div_lt_iff_lt_mul hs).2
      have := i.isLt
      omega⟩
      ⟨base+((i.val-l.initRows)%slots)*l.accessWidth+j.val, by
      have h := Nat.mod_lt (i.val-l.initRows) hs
      have h' := Nat.mul_le_mul_right l.accessWidth (show ((i.val-l.initRows)%slots)+1 ≤ slots by omega)
      rw [Nat.add_mul,Nat.one_mul] at h'
      omega⟩

theorem Layout.rawPin_init (l : Layout) (slots base : Nat) (hs : 0 < slots)
    (hw : base+slots*l.accessWidth ≤ l.rowWidth)
    (i : Fin (l.initRows+l.N*slots)) (j : Fin l.accessWidth) (hi : i.val < l.initRows) :
    l.rawPin slots base hs hw i j = l.initPin ⟨i.val,hi⟩ j := by simp [rawPin,hi]
end TraceCore

namespace TraceCore
open SignedTraceCircuit
theorem Layout.rawPin_row (l : Layout) (slots base : Nat) (hs : 0 < slots)
    (hw : base+slots*l.accessWidth ≤ l.rowWidth)
    (i : Fin (l.initRows+l.N*slots)) (j : Fin l.accessWidth) (hi : ¬ i.val < l.initRows) :
    ∃ (row : Fin l.N) (bit : Fin l.rowWidth),
      row.val = (i.val-l.initRows)/slots ∧ bit.val = base+((i.val-l.initRows)%slots)*l.accessWidth+j.val ∧
      l.rawPin slots base hs hw i j = l.rowPin row bit := by
  unfold rawPin
  rw [dif_neg hi]
  exact ⟨_,_,rfl,rfl,rfl⟩
end TraceCore

namespace TraceCore
open SignedTraceCircuit
theorem uniform_flat_length {A B : Type*} (m : Nat) (f : A → Fin m → B) (xs : List A) :
    (xs.flatMap fun a => List.ofFn (f a)).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul,Nat.add_comm]

theorem uniform_flat_get {A B : Type*} (m : Nat) (f : A → Fin m → B) (xs : List A)
    (i : Nat) (hi : i < xs.length) (j : Fin m) :
    (xs.flatMap fun a => List.ofFn (f a))[i*m+j.val]'(by
      rw [uniform_flat_length]; have h := Nat.mul_le_mul_right m (show i+1≤xs.length by omega)
      rw [Nat.add_mul,Nat.one_mul] at h; omega) = f xs[i] j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using j.isLt),List.getElem_ofFn]
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
      simp only [List.length_ofFn]
      simp only [show i*m+m+j.val-m=i*m+j.val by omega]
      exact ih i (by simpa using hi)

theorem Layout.rawPin_spec (l : Layout) (slots base : Nat) (hs : 0 < slots)
    (hw : base+slots*l.accessWidth ≤ l.rowWidth)
    (a : Fin l.initRows → BitVec l.accessWidth) (r : Fin l.N → BitVec l.rowWidth)
    (state : BitVec l.stateWidth) (sign : Bool) (input : Fin l.inputWords → BitVec l.w)
    (output : Fin l.outputWords → BitVec l.w) :
    List.ofFn (fun i : Fin (l.initRows+l.N*slots) => pack (fun j : Fin l.accessWidth =>
      l.assignment a r state sign input output (l.rawPin slots base hs hw i j))) =
    List.ofFn a ++ (List.ofFn r).flatMap (fun row =>
      List.ofFn fun j : Fin slots => row.extractLsb' (base+j.val*l.accessWidth) l.accessWidth) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,uniform_flat_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    have hi' : i < l.initRows+l.N*slots := by simpa using hi
    by_cases hb : i < l.initRows
    · rw [List.getElem_append_left (by simpa using hb),List.getElem_ofFn]
      have he : (fun j : Fin l.accessWidth =>
          l.assignment a r state sign input output (l.rawPin slots base hs hw ⟨i,hi'⟩ j)) =
          fun j => (a ⟨i,hb⟩).getLsbD j.val := by
        funext j
        rw [Layout.rawPin_init _ _ _ _ _ _ _ hb, Layout.initPin_spec]
      rw [he,pack_inverse]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hb)]
      simp only [List.length_ofFn]
      let q : Fin l.N := ⟨(i-l.initRows)/slots, (Nat.div_lt_iff_lt_mul hs).2 (by omega)⟩
      let k : Fin slots := ⟨(i-l.initRows)%slots,Nat.mod_lt _ hs⟩
      have heq : q.val*slots+k.val = i-l.initRows := by
        dsimp [q,k]
        simpa [Nat.mul_comm] using Nat.div_add_mod (i-l.initRows) slots
      have hrow := uniform_flat_get slots (fun row (j : Fin slots) =>
        (row : BitVec l.rowWidth).extractLsb' (base+j.val*l.accessWidth) l.accessWidth)
        (List.ofFn r) q.val (by simp) k
      simp only [heq,List.getElem_ofFn] at hrow
      rw [hrow]
      apply BitVec.eq_of_getLsbD_eq
      intro b hbit
      rw [pack_bit _ ⟨b,hbit⟩]
      obtain ⟨row,bit,hq,hb',hr⟩ := Layout.rawPin_row l slots base hs hw ⟨i,hi'⟩ ⟨b,hbit⟩ hb
      rw [hr,Layout.rowPin_spec]
      have hrq : row=q := Fin.ext hq
      subst row
      simp only [hb']
      simp [BitVec.getLsbD_extractLsb',hbit,Nat.add_assoc,k]
end TraceCore
set_option maxRecDepth 4000
def tracePositiveSortTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w → 0 < N →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        let l : TraceCore.Layout := {initRows := initRows, N := N, rowWidth := rowWidth, accessWidth := accessWidth, stateWidth := stateWidth, inputWords := inputWords, outputWords := outputWords, w := w}
        let B := C*N*(w+1)^d
        let tape (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace) :=
          l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
        ∃ (sort : (Fin inputSize → Bool) → Fin (padded*accessWidth) → Bool)
          (width mem : (Fin inputSize → Bool) → Bool),
          SignedTraceCircuit.realizes sort B ∧ SignedTraceCircuit.realizes (fun x (_ : Fin 1) => width x) B ∧
          SignedTraceCircuit.realizes (fun x (_ : Fin 1) => mem x) B ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace),
            let x := tape initialConfig input prescribedOutput t
            (∀ i : Fin padded, ∀ j : Fin accessWidth,
              sort x ⟨i.val*accessWidth+j.val, by have h := Nat.mul_le_mul_right accessWidth (show i.val+1 ≤ padded by omega); rw [Nat.add_mul,Nat.one_mul] at h; omega⟩ = (bitonic levels (raw t) i).getLsbD j.val) ∧
            (width x = true ↔ widthOK (List.filter present (raw t))) ∧
            (mem x = true ↔ sortedMemoryOK (List.ofFn (bitonic levels (raw t))))

def tracePositiveRowsTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w → 0 < N →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        let l : TraceCore.Layout := {initRows := initRows, N := N, rowWidth := rowWidth, accessWidth := accessWidth, stateWidth := stateWidth, inputWords := inputWords, outputWords := outputWords, w := w}
        let B := C*N*(w+1)^d
        let tape (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace) :=
          l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
        ∃ (padding steps : (Fin inputSize → Bool) → Bool),
          SignedTraceCircuit.realizes (fun x (_ : Fin 1) => padding x) B ∧
          SignedTraceCircuit.realizes (fun x (_ : Fin 1) => steps x) B ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace),
            let x := tape initialConfig input prescribedOutput t
            (padding x = true ↔ paddingOK (List.ofFn t.2)) ∧
            (padding x = true → (steps x = true ↔ stepsOK (decode t)))

def tracePositiveInitTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w → 0 < N →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        let l : TraceCore.Layout := {initRows := initRows, N := N, rowWidth := rowWidth, accessWidth := accessWidth, stateWidth := stateWidth, inputWords := inputWords, outputWords := outputWords, w := w}
        let B := C*N*(w+1)^d
        let tape (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace) :=
          l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
        ∃ (init initialState : (Fin inputSize → Bool) → Bool),
          SignedTraceCircuit.realizes (fun x (_ : Fin 1) => init x) B ∧
          SignedTraceCircuit.realizes (fun x (_ : Fin 1) => initialState x) B ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace),
            let x := tape initialConfig input prescribedOutput t
            (init x = true ↔ initChecks input t) ∧ initialState x = initialStateOK initialConfig t

def tracePositiveExitTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w → 0 < N →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        let l : TraceCore.Layout := {initRows := initRows, N := N, rowWidth := rowWidth, accessWidth := accessWidth, stateWidth := stateWidth, inputWords := inputWords, outputWords := outputWords, w := w}
        let B := C*N*(w+1)^d
        let tape (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace) :=
          l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
        ∃ (exit : (Fin inputSize → Bool) → Fin (stateWidth+1) → Bool)
          (accept : (Fin (stateWidth+1) → Bool) → Bool),
          SignedTraceCircuit.realizes exit B ∧ SignedTraceCircuit.realizes (fun x (_ : Fin 1) => accept x) B ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output) (t : Trace),
            let x := tape initialConfig input prescribedOutput t
            (∀ i : Fin stateWidth, exit x (i.castAdd 1) = (traceExit initialConfig t).1.getLsbD i.val) ∧
            exit x (Fin.last stateWidth) = (traceExit initialConfig t).2 ∧
            accept (exit x) = accepted (traceExit initialConfig t)

set_option maxRecDepth 4000
def traceForwardTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let sorted (t : Trace) := List.ofFn (bitonic levels (raw t))
        let checks (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (t : Trace) : Prop :=
          initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧
            widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t) ∧
            initialStateOK initialConfig t = true ∧ accepted (traceExit initialConfig t) = true ∧
            outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (sorted t)) = true
        ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          ∀ t : Trace, checks initialConfig input prescribedOutput t →
          ∃ result, execute initialConfig input (traceChoices t) = Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true ∧
            represents input t result

def traceReverseTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let sorted (t : Trace) := List.ofFn (bitonic levels (raw t))
        let checks (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (t : Trace) : Prop :=
          initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧
            widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t) ∧
            initialStateOK initialConfig t = true ∧ accepted (traceExit initialConfig t) = true ∧
            outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (sorted t)) = true
        ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          (∀ t : Trace, (
          ∃ result, execute initialConfig input (traceChoices t) = Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true ∧
            represents input t result) → checks initialConfig input prescribedOutput t) ∧
          (∀ choices : List (Option Word),
            acceptingExecution initialConfig input prescribedOutput choices →
              ∃! t : Trace, traceChoices t = choices ∧ checks initialConfig input prescribedOutput t)

def traceCoreTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        ∃ (core : List Gate) (coreCheck runCheck : Nat)
          (sortedWires : Fin padded → Fin accessWidth → Nat)
          (exitWord : Fin stateWidth → Nat) (exitSign : Nat),
          wellFormed inputSize core ∧
          coreCheck < 2 + inputSize + core.length ∧
          runCheck < 2 + inputSize + core.length ∧
          (∀ i j, sortedWires i j < 2 + inputSize + core.length) ∧
          (∀ i, exitWord i < 2 + inputSize + core.length) ∧
          exitSign < 2 + inputSize + core.length ∧
          traceBits + core.length ≤ C * N * (w+1)^d ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          let pins := bits initialConfig.1 ++ [initialConfig.2] ++
            List.flatMap bits (List.ofFn input) ++
            List.flatMap bits (List.ofFn prescribedOutput)
          let circuitInputs (t : Trace) :=
            List.flatMap bits (List.ofFn t.1) ++
            List.flatMap bits (List.ofFn t.2) ++ pins
          let coreWires (t : Trace) := eval (circuitInputs t) core
          let checked (t : Trace) := wire (coreWires t) coreCheck
          let sorted (t : Trace) : List Access :=
            List.ofFn (fun i : Fin padded => wordAt (coreWires t) (sortedWires i))
          ∀ t : Trace,
            sorted t = List.ofFn (bitonic levels (raw t)) ∧
            (checked t = true ↔
              initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧
                widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t)) ∧
            (wordAt (coreWires t) exitWord, wire (coreWires t) exitSign) = traceExit initialConfig t ∧
            (0 < N → wire (coreWires t) runCheck =
              (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t)))

def traceCircuitTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        ∃ (core boundary : _root_.List Gate) (coreCheck runCheck : _root_.Nat)
          (sortedWires : _root_.Fin padded → _root_.Fin accessWidth → _root_.Nat)
          (exitWord : _root_.Fin stateWidth → _root_.Nat)
          (exitSign acceptingWire negativeWire : _root_.Nat),
          (wellFormed inputSize (core ++ boundary) ∧
          coreCheck < 2 + inputSize + _root_.List.length core ∧
          runCheck < 2 + inputSize + _root_.List.length core ∧
          (∀ i j, sortedWires i j < 2 + inputSize + _root_.List.length core) ∧
          (∀ i, exitWord i < 2 + inputSize + _root_.List.length core) ∧
          exitSign < 2 + inputSize + _root_.List.length core ∧
          acceptingWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          negativeWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          traceBits + _root_.List.length core ≤ C * N * (w + 1) ^ d ∧
          _root_.List.length boundary ≤
            C * ((if N = 0 then 1 else 0) + outputWords * (padded + 1)) * (w + 1) ^ d ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          let pins := bits initialConfig.1 ++ [initialConfig.2] ++
            _root_.List.flatMap bits (_root_.List.ofFn input) ++
            _root_.List.flatMap bits (_root_.List.ofFn prescribedOutput)
          let circuitInputs (t : Trace) :=
            _root_.List.flatMap bits (_root_.List.ofFn t.1) ++
              _root_.List.flatMap bits (_root_.List.ofFn t.2) ++ pins
          let coreWires (t : Trace) := eval (circuitInputs t) core
          let fullWires (t : Trace) := eval (circuitInputs t) (core ++ boundary)
          let checked (t : Trace) := wire (coreWires t) coreCheck
          let sorted (t : Trace) : _root_.List Access :=
            _root_.List.ofFn (fun i : _root_.Fin padded => wordAt (coreWires t) (sortedWires i))
          let circuitAccepts (t : Trace) := wire (fullWires t) acceptingWire
          let circuitNegative (t : Trace) := wire (fullWires t) negativeWire
          let acceptingTrace (t : Trace) : Prop := circuitAccepts t = true
          let weight (t : Trace) : _root_.Int :=
            if circuitAccepts t then signWeight (circuitNegative t) else 0
          (∀ t : Trace,
            sorted t = _root_.List.ofFn (bitonic levels (raw t)) ∧
            _root_.List.Perm (sorted t)
              (raw t ++ _root_.List.replicate (padded - _root_.List.length (raw t)) (0 : Access)) ∧
            _root_.List.Pairwise (fun a b => key a ≤ key b) (sorted t) ∧
            (checked t = true ↔
              initChecks input t ∧ paddingOK (_root_.List.ofFn t.2) ∧ stepsOK (decode t) ∧
                widthOK (_root_.List.filter present (raw t)) ∧ sortedMemoryOK (sorted t)) ∧
            (wordAt (coreWires t) exitWord, wire (coreWires t) exitSign) = traceExit initialConfig t ∧
            (0 < N → wire (coreWires t) runCheck =
              (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t))) ∧
            (let exit := traceExit initialConfig t
             circuitAccepts t =
               (checked t && initialStateOK initialConfig t && accepted exit &&
                 outputOK prescribedOutput exit (traceMemory (sorted t)))) ∧
            circuitNegative t = (traceExit initialConfig t).2))

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
def traceCoreZeroTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∀ (C d w : _root_.Nat),
    let N := 0
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        ∃ (core : List Gate) (coreCheck runCheck : Nat)
          (sortedWires : Fin padded → Fin accessWidth → Nat)
          (exitWord : Fin stateWidth → Nat) (exitSign : Nat),
          wellFormed inputSize core ∧
          coreCheck < 2 + inputSize + core.length ∧
          runCheck < 2 + inputSize + core.length ∧
          (∀ i j, sortedWires i j < 2 + inputSize + core.length) ∧
          (∀ i, exitWord i < 2 + inputSize + core.length) ∧
          exitSign < 2 + inputSize + core.length ∧
          traceBits + core.length ≤ C * N * (w+1)^d ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          let pins := bits initialConfig.1 ++ [initialConfig.2] ++
            List.flatMap bits (List.ofFn input) ++
            List.flatMap bits (List.ofFn prescribedOutput)
          let circuitInputs (t : Trace) :=
            List.flatMap bits (List.ofFn t.1) ++
            List.flatMap bits (List.ofFn t.2) ++ pins
          let coreWires (t : Trace) := eval (circuitInputs t) core
          let checked (t : Trace) := wire (coreWires t) coreCheck
          let sorted (t : Trace) : List Access :=
            List.ofFn (fun i : Fin padded => wordAt (coreWires t) (sortedWires i))
          ∀ t : Trace,
            sorted t = List.ofFn (bitonic levels (raw t)) ∧
            (checked t = true ↔
              initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧
                widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t)) ∧
            (wordAt (coreWires t) exitWord, wire (coreWires t) exitSign) = traceExit initialConfig t ∧
            (0 < N → wire (coreWires t) runCheck =
              (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t)))


theorem traceCoreZeroWitness : traceCoreZeroTarget := by
  unfold traceCoreZeroTarget
  dsimp only
  intro registers extraAccesses literals processor haltExpr acceptExpr C d w constants inputWords outputWords initialization outputLocations
  refine ⟨[], if initialization.length = 0 then 1 else 0, 0, fun _ _ => 0, fun i => 2+i.val, 2+(registers+1)*w, ?_⟩
  simp only [Nat.zero_mul, Nat.zero_min, Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.length_nil, List.zipIdx_nil, List.not_mem_nil, false_implies, implies_true, true_and, show Nat.clog 2 0 = 0 by decide, pow_zero, List.ofFn_zero, List.flatMap_nil, List.nil_append, List.filter_nil, List.head?_nil, List.getLast?_nil, List.range_zero, List.foldl_nil, List.getElem?_nil, Option.getD_none, List.zip_nil_left, List.zip_nil_right, Nat.zero_le, Nat.lt_irrefl]
  refine ⟨by split <;> omega, by omega, fun _ _ => by omega, fun i => by have := i.isLt; omega, by omega, ?_⟩
  intro initialConfig input output t
  let pins := SignedTraceCircuit.bits initialConfig.1 ++ [initialConfig.2] ++
    (List.ofFn input).flatMap SignedTraceCircuit.bits ++ (List.ofFn output).flatMap SignedTraceCircuit.bits
  have hzero : SignedTraceCircuit.wordAt (SignedTraceCircuit.eval pins []) (fun _ : Fin (2+4*w) => 0) = 0 := by
    rw [SignedTraceCircuit.wordAt_pack]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [SignedTraceCircuit.pack_bit _ ⟨i,hi⟩,SignedTraceCircuit.const0]
    simp
  have hsort : List.ofFn (fun _ : Fin 1 => SignedTraceCircuit.wordAt (SignedTraceCircuit.eval pins []) (fun _ : Fin (2+4*w) => 0)) =
      List.ofFn (fun _ : Fin 1 => (0 : BitVec (2+4*w))) := by rw [hzero]
  refine ⟨?_,?_,?_⟩
  · exact hsort
  · change (SignedTraceCircuit.eval pins []).getD (if initialization.length = 0 then 1 else 0) false = true ↔
      (initialization.length ≤ 0 ∧ True) ∧ TraceAccess.sortedMemoryOK
        (List.ofFn fun _ : Fin 1 => SignedTraceCircuit.wordAt (SignedTraceCircuit.eval pins []) (fun _ : Fin (2+4*w) => 0))
    rw [hsort]
    have hc : TraceAccess.sortedMemoryOK (List.ofFn (fun _ : Fin 1 => (0 : BitVec (2+4*w)))) := by
      intro p hp hpres
      have h : p.1 = 0 := by simp at hp; simp [hp]
      simp [TraceAccess.present, h] at hpres
    rw [show (TraceAccess.sortedMemoryOK (List.ofFn (fun _ : Fin 1 => (0 : BitVec (2+4*w))))) ↔ True from iff_true_intro hc]
    by_cases h : initialization.length = 0
    · simp only [h, ite_true, SignedTraceCircuit.const1, Nat.le_zero, true_and]
    · simp only [h, ite_false, SignedTraceCircuit.const0, Bool.false_eq_true, Nat.le_zero, false_and, iff_self]
  · refine ⟨?_,trivial⟩
    change (SignedTraceCircuit.wordAt (SignedTraceCircuit.eval pins []) (fun i : Fin ((registers+1)*w) => 2+i.val),
        (SignedTraceCircuit.eval pins []).getD (2+(registers+1)*w) false) = initialConfig
    apply Prod.ext
    · rw [SignedTraceCircuit.wordAt_pack]
      have hh : (fun i : Fin ((registers+1)*w) => (SignedTraceCircuit.eval pins []).getD (2+i.val) false) =
          fun i => initialConfig.1.getLsbD i.val := by
        funext i
        simp only [pins,SignedTraceCircuit.eval,SignedTraceCircuit.bits,List.foldl_nil,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_cons_succ]
        rw [Nat.add_comm 2 i.val]
        simp only [List.getElem?_cons_succ,List.append_assoc]
        rw [List.getElem?_append_left (by simp)]
        simp
      rw [hh,SignedTraceCircuit.pack_inverse]
    · simp only [pins,SignedTraceCircuit.eval,SignedTraceCircuit.bits,List.foldl_nil,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_cons_succ]
      rw [Nat.add_comm 2 ((registers+1)*w)]
      simp only [List.getElem?_cons_succ,List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp
namespace TraceCore
open SignedTraceCircuit SignedTraceAssembly

/-- Circuit outputs are a jointly evaluated bundle; no hidden assumptions of free wire computation. -/
def bundle {n m e : Nat} (sort : Bits n → Bits m) (exit : Bits n → Bits e)
    (check run : Bits n → Bool) (x : Bits n) : Bits (m+(e+(1+1))) :=
  Fin.append (sort x) (Fin.append (exit x) (Fin.append (fun _ : Fin 1 => check x) (fun _ : Fin 1 => run x)))

theorem realizes_bundle {n m e A B C D} {sort : Bits n → Bits m} {exit : Bits n → Bits e}
    {check run : Bits n → Bool}
    (hs : realizes sort A) (he : realizes exit B)
    (hc : realizes (fun x (_ : Fin 1) => check x) C)
    (hr : realizes (fun x (_ : Fin 1) => run x) D) :
    realizes (bundle sort exit check run) (A+(B+(C+D))) :=
  realizes_parallel hs (realizes_parallel he (realizes_parallel hc hr))

theorem bundle_witness {n m e A B C D} {sort : Bits n → Bits m} {exit : Bits n → Bits e}
    {check run : Bits n → Bool}
    (hs : realizes sort A) (he : realizes exit B)
    (hc : realizes (fun x (_ : Fin 1) => check x) C)
    (hr : realizes (fun x (_ : Fin 1) => run x) D) :
    ∃ (gs : List Gate) (sw : Fin m → Nat) (ew : Fin e → Nat) (cw rw : Nat),
      wellFormed n gs ∧ gs.length ≤ A+B+C+D ∧
      (∀ i, sw i < 2+n+gs.length) ∧ (∀ i, ew i < 2+n+gs.length) ∧
      cw < 2+n+gs.length ∧ rw < 2+n+gs.length ∧
      ∀ x : Bits n,
        (∀ i, (eval (List.ofFn x) gs).getD (sw i) false = sort x i) ∧
        (∀ i, (eval (List.ofFn x) gs).getD (ew i) false = exit x i) ∧
        (eval (List.ofFn x) gs).getD cw false = check x ∧
        (eval (List.ofFn x) gs).getD rw false = run x := by
  obtain ⟨c,hc,hcost,h⟩ := realizes_bundle hs he hc hr
  let si (i : Fin m) : Fin (m+(e+(1+1))) := i.castAdd _
  let ei (i : Fin e) : Fin (m+(e+(1+1))) := (i.castAdd (1+1)).natAdd m
  let ci : Fin (m+(e+(1+1))) := ((0 : Fin 1).castAdd 1).natAdd e |>.natAdd m
  let ri : Fin (m+(e+(1+1))) := ((0 : Fin 1).natAdd 1).natAdd e |>.natAdd m
  refine ⟨c.gates, c.outputs ∘ si, c.outputs ∘ ei, c.outputs ci, c.outputs ri,
    hc.1, by omega, fun i => hc.2 _, fun i => hc.2 _, hc.2 _, hc.2 _, ?_⟩
  intro x
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hh := congrFun (h x) (si i)
    simpa [Circuit.run,bundle,si,Function.comp_def] using hh
  · intro i
    have hh := congrFun (h x) (ei i)
    simpa [Circuit.run,bundle,ei,Function.comp_def] using hh
  · have hh := congrFun (h x) ci
    simpa only [Circuit.run,bundle,ci,Fin.append_right,Fin.append_left] using hh
  · have hh := congrFun (h x) ri
    simpa only [Circuit.run,bundle,ri,Fin.append_right,Fin.append_left] using hh
end TraceCore

namespace TraceCore
open SignedTraceCircuit SignedTraceAssembly
theorem realizes_checked {n A B C D E} {init padding steps width mem : Bits n → Bool}
    (hi : realizes (fun x (_ : Fin 1) => init x) A)
    (hp : realizes (fun x (_ : Fin 1) => padding x) B)
    (hs : realizes (fun x (_ : Fin 1) => steps x) C)
    (hw : realizes (fun x (_ : Fin 1) => width x) D)
    (hm : realizes (fun x (_ : Fin 1) => mem x) E) :
    realizes (fun x (_ : Fin 1) => init x && padding x && steps x && width x && mem x)
      (A+B+C+D+E+4) := by
  have h := realizes_and (realizes_and (realizes_and (realizes_and hi hp) hs) hw) hm
  exact realizes_mono h (by omega)

theorem core_bundle {n m e A B C D E} {sort : Bits n → Bits m} {exit : Bits n → Bits e}
    {check initialState : Bits n → Bool} {accepted : Bits e → Bool}
    (hs : realizes sort A) (he : realizes exit B)
    (hc : realizes (fun x (_ : Fin 1) => check x) C)
    (hi : realizes (fun x (_ : Fin 1) => initialState x) D)
    (ha : realizes (fun x (_ : Fin 1) => accepted x) E) :
    ∃ (gs : List Gate) (sw : Fin m → Nat) (ew : Fin e → Nat) (cw rw : Nat),
      wellFormed n gs ∧ gs.length ≤ A+2*B+2*C+D+E+2 ∧
      (∀ i, sw i < 2+n+gs.length) ∧ (∀ i, ew i < 2+n+gs.length) ∧
      cw < 2+n+gs.length ∧ rw < 2+n+gs.length ∧
      ∀ x : Bits n,
        (∀ i, (eval (List.ofFn x) gs).getD (sw i) false = sort x i) ∧
        (∀ i, (eval (List.ofFn x) gs).getD (ew i) false = exit x i) ∧
        (eval (List.ofFn x) gs).getD cw false = check x ∧
        (eval (List.ofFn x) gs).getD rw false = (check x && initialState x && accepted (exit x)) := by
  have ha' := realizes_comp he ha
  have hr := realizes_and (realizes_and hc hi) ha'
  obtain ⟨gs,sw,ew,cw,rw,hwf,hcost,h1,h2,h3,h4,h⟩ := bundle_witness hs he hc hr
  exact ⟨gs,sw,ew,cw,rw,hwf,by omega,h1,h2,h3,h4,h⟩
end TraceCore
set_option maxRecDepth 4000
namespace TracePositiveSort
open SignedTraceCircuit SignedTraceAssembly TraceGlobal
def costC (slots : Nat) := 300*(slots+1)*(Nat.clog 2 (slots+1)+2)^3
def sortCost (w levels : Nat) := TraceBitonic.depth levels*(2^levels*((2+4*w)*(20*w+14)))
def memCost (w levels : Nat) := 2^levels*(w*(2*w+5)+2*w+3)
def countCost (k b : Nat) := k*(b*(b*(5*b+2)+3)+2*b+3)+6*b+3

theorem sort_mem_bound (slots w N k : Nat) (hN : N ≤ 2^w) (hp : 0<N) (hk : k≤N) :
    sortCost w (Nat.clog 2 (k+N*slots)) + memCost w (Nat.clog 2 (k+N*slots)) ≤ costC slots*N*(w+1)^4 := by
  let L := Nat.clog 2 (k+N*slots)
  let q := Nat.clog 2 (slots+1)+2
  have hL : L ≤ q*(w+1) := by
    have h := SignedTraceHighLevel.levels_poly slots w N k hN hk
    dsimp [L,q]; nlinarith [Nat.zero_le w]
  have hP : 2^L ≤ 2*(slots+1)*N := SignedTraceHighLevel.padded_le slots N k hp hk
  have hdepth : TraceBitonic.depth L ≤ L^2 := by
    have h := TraceBitonic.depth_twice L
    by_cases hz : L=0
    · simp [hz,TraceBitonic.depth]
    · have hh := Nat.mul_le_mul_left L (show L+1 ≤ 2*L by omega)
      nlinarith
  have hdq : TraceBitonic.depth L ≤ q^2*(w+1)^2 := by
    calc
      _ ≤ L^2 := hdepth
      _ ≤ (q*(w+1))^2 := Nat.pow_le_pow_left hL _
      _ = _ := by ring
  have hword : (2+4*w)*(20*w+14) ≤ 80*(w+1)^2 := by nlinarith [Nat.zero_le w]
  have hmem : w*(2*w+5)+2*w+3 ≤ 10*(w+1)^2 := by nlinarith [Nat.zero_le (w*w)]
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hw : 1 ≤ (w+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbudget : 2^L*(TraceBitonic.depth L*((2+4*w)*(20*w+14)) + (w*(2*w+5)+2*w+3)) ≤
      2*(slots+1)*N*(q^2*(w+1)^2*(80*(w+1)^2)+10*(w+1)^2) := by
    exact Nat.mul_le_mul hP (Nat.add_le_add (Nat.mul_le_mul hdq hword) hmem)
  change TraceBitonic.depth L*(2^L*((2+4*w)*(20*w+14))) + 2^L*(w*(2*w+5)+2*w+3) ≤ _
  calc
    _ = 2^L*(TraceBitonic.depth L*((2+4*w)*(20*w+14))+(w*(2*w+5)+2*w+3)) := by ring
    _ ≤ _ := hbudget
    _ ≤ 2*(slots+1)*N*(q^3*(w+1)^4*90) := by
      apply Nat.mul_le_mul_left
      have hq2 : q^2 ≤ q^3 := by nlinarith [Nat.mul_le_mul_left (q^2) hq]
      have hw2 : (w+1)^2 ≤ (w+1)^4 := by
        rw [show 4=2+2 by decide,pow_add]
        exact le_mul_of_one_le_right (Nat.zero_le _) hw
      have h1 := Nat.mul_le_mul_right ((w+1)^4*80) hq2
      have h2 := Nat.mul_le_mul (Nat.one_le_pow 3 q (by omega)) hw2
      nlinarith
    _ ≤ _ := by
      change 2*(slots+1)*N*(q^3*(w+1)^4*90) ≤ 300*(slots+1)*q^3*N*(w+1)^4
      nlinarith [Nat.zero_le ((slots+1)*N*q^3*(w+1)^4)]

theorem count_bound (slots w N k : Nat) (hp : 0<N) (hk : k≤N) :
    countCost (k+N*slots) (w+Nat.clog 2 (slots+1)+1) ≤ costC slots*N*(w+1)^4 := by
  let q := Nat.clog 2 (slots+1)+2
  let b := w+Nat.clog 2 (slots+1)+1
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hb : b+1 ≤ q*(w+1) := by dsimp [b,q]; nlinarith [Nat.zero_le w]
  have hb3 : (b+1)^3 ≤ q^3*(w+1)^3 := by
    calc
      _ ≤ (q*(w+1))^3 := Nat.pow_le_pow_left hb _
      _ = _ := by ring
  have hk' : k+N*slots ≤ (slots+1)*N := by nlinarith
  have hpoly : b*(b*(5*b+2)+3)+2*b+3 ≤ 12*(b+1)^3 := by nlinarith [Nat.zero_le (b*b)]
  have htail : 6*b+3 ≤ 9*(b+1)^3 := by nlinarith [Nat.zero_le (b*b),Nat.zero_le (b^3)]
  have hN' : 1 ≤ (slots+1)*N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hA := Nat.mul_le_mul hk' (hpoly.trans (Nat.mul_le_mul_left 12 hb3))
  have hB := Nat.mul_le_mul hN' (htail.trans (Nat.mul_le_mul_left 9 hb3))
  have hW : (w+1)^3 ≤ (w+1)^4 := by
    rw [show 4=3+1 by decide,pow_add]; simp
  calc
    _ ≤ (slots+1)*N*(12*(q^3*(w+1)^3)) + (slots+1)*N*(9*(q^3*(w+1)^3)) := by
      change (k+N*slots)*(b*(b*(5*b+2)+3)+2*b+3)+6*b+3 ≤ _
      omega
    _ = 21*(slots+1)*N*q^3*(w+1)^3 := by ring
    _ ≤ 21*(slots+1)*N*q^3*(w+1)^4 := Nat.mul_le_mul_left _ hW
    _ ≤ _ := by
      change 21*(slots+1)*N*q^3*(w+1)^4 ≤ 300*(slots+1)*q^3*N*(w+1)^4
      nlinarith [Nat.zero_le ((slots+1)*N*q^3*(w+1)^4)]
end TracePositiveSort

set_option maxHeartbeats 5000000 in
theorem tracePositiveSort : tracePositiveSortTarget := by
  unfold tracePositiveSortTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr
  refine ⟨TracePositiveSort.costC slots,4,by unfold TracePositiveSort.costC; positivity,?_⟩
  intro w N hN hpos Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight l B tape
  let k := initRows+N*slots
  let base := 4+2*w+2*stateWidth
  let b := w+Nat.clog 2 (slots+1)+1
  have hslots : 0 < slots := by dsimp [slots]; omega
  have hrow : base+slots*l.accessWidth ≤ l.rowWidth := by rfl
  let f : Fin k → Fin (2+4*w) → Fin inputSize := l.rawPin slots base hslots hrow
  let st : SignedTraceAssembly.Bits inputSize → SignedTraceAssembly.Bits (padded*accessWidth) :=
    fun x => TraceGlobal.sortedBits (w:=w) levels (TraceGlobal.padWires (p:=padded) f x)
  let wd : SignedTraceAssembly.Bits inputSize → Bool := TraceGlobal.timeBound b N f
  let mm : SignedTraceAssembly.Bits inputSize → Bool := fun x => TraceGlobal.sortedMemoryBits (st x)
  have hs := SignedTraceCircuit.realizes_comp (TraceGlobal.realizes_padWires (p:=padded) f) (TraceGlobal.realizes_sortedBits w levels)
  have hst : SignedTraceCircuit.realizes st (TracePositiveSort.sortCost w levels) := by
    rw [Nat.zero_add] at hs
    exact hs
  have hwd := TraceGlobal.realizes_timeBound b N f
  have hmm := SignedTraceCircuit.realizes_comp hst (TraceGlobal.realizes_sortedMemoryBits padded w)
  have hbudget := TracePositiveSort.sort_mem_bound slots w N initRows hN hpos (Nat.min_le_left N initCount)
  have hbudgetW := TracePositiveSort.count_bound slots w N initRows hpos (Nat.min_le_left N initCount)
  have hsortB : SignedTraceCircuit.realizes st B := SignedTraceCircuit.realizes_mono hst (by
    change TracePositiveSort.sortCost w levels ≤ TracePositiveSort.costC slots*N*(w+1)^4
    exact (Nat.le_add_right _ _).trans hbudget)
  have hwidthB : SignedTraceCircuit.realizes (fun x (_ : Fin 1) => wd x) B :=
    SignedTraceCircuit.realizes_mono hwd hbudgetW
  have hmemB : SignedTraceCircuit.realizes (fun x (_ : Fin 1) => mm x) B :=
    SignedTraceCircuit.realizes_mono hmm hbudget
  refine ⟨st,wd,mm,hsortB,hwidthB,hmemB,?_⟩
  intro initialConfig input prescribedOutput t x
  have hraw : List.ofFn (fun i : Fin k => SignedTraceCircuit.pack (fun j => x (f i j))) = raw t := by
    exact TraceCore.Layout.rawPin_spec l slots base hslots hrow t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
  have hrawLen : (raw t).length = k := by rw [← hraw,List.length_ofFn]
  let rawF : Nat → Access := fun i => ((raw t)[i]?).getD 0
  have hstart : ∀ i : Fin padded, TraceGlobal.flatWord (TraceGlobal.padWires (p:=padded) f x) i = rawF i.val := by
    intro i
    unfold TraceGlobal.flatWord TraceGlobal.padWires
    simp only [SignedTraceAssembly.flatten_pair]
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      have hget : (raw t)[i.val]? = some (SignedTraceCircuit.pack (fun j => x (f ⟨i.val,hi⟩ j))) := by
        rw [← hraw]
        rw [List.getElem?_eq_getElem (l:=List.ofFn (fun i : Fin k => SignedTraceCircuit.pack (fun j => x (f i j)))) (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn]
      simp [rawF,hget]
    · rw [dif_neg hi]
      have hget : (raw t)[i.val]? = none := List.getElem?_eq_none (by rw [hrawLen]; omega)
      simp [rawF,hget]
      have hh := SignedTraceCircuit.pack_inverse (0 : BitVec (2+4*w))
      have he : (fun _ : Fin (2+4*w) => false) = (fun i => (0 : BitVec (2+4*w)).getLsbD i.val) := by
        funext i; exact BitVec.getLsbD_zero.symm
      rw [he]; exact hh
  have hsortNative (i : Fin padded) : TraceGlobal.flatWord (st x) i = bitonic levels (raw t) i := by
    exact TraceGlobal.sortedBits_native levels _ rawF hstart i
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h := congrArg (fun a : Access => a.getLsbD j.val) (hsortNative i)
    change (SignedTraceCircuit.pack (fun j => st x (finProdFinEquiv (i,j)))).getLsbD j.val = _ at h
    rw [SignedTraceCircuit.pack_bit _ j] at h
    convert h using 2
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  · have hk := SignedTraceLocalChecks.raw_counter_fits slots N initRows w (Nat.min_le_left N initCount) hN
    have hNb : N < 2^b := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+Nat.clog 2 (slots+1) by omega)
      dsimp [b]; rw [pow_succ]
      have hp := Nat.two_pow_pos (w+Nat.clog 2 (slots+1)); omega
    have h := TraceGlobal.timeBound_spec b N f x (by dsimp [b]; omega) hk hNb
    change wd x = true ↔ _
    dsimp only at h
    rw [h,hraw]
    rfl
  · have h := TraceGlobal.sortedMemoryBits_spec (st x)
    change TraceGlobal.sortedMemoryBits (st x) = true ↔ _
    rw [h]
    have he : (List.ofFn (fun i : Fin padded => TraceGlobal.flatWord (st x) i)) = List.ofFn (bitonic levels (raw t)) := congrArg List.ofFn (funext hsortNative)
    rw [he]
    rfl
namespace TracePositiveRows
open SignedTraceCircuit SignedTraceAssembly SignedTracePrefix
abbrev Bits (n : Nat) := Fin n → Bool

theorem forall_index {R : Type} {N : Nat} (r : Fin N → R) (P : R → Nat → Prop) :
    (∀ i : Fin N, P (r i) i.val) ↔ ∀ p ∈ (List.ofFn r).zipIdx, P p.1 p.2 := by
  rw [List.forall_mem_zipIdx']
  constructor
  · intro h i hi
    simpa using h ⟨i,by simpa using hi⟩
  · intro h i
    simpa using h i.val (by simp)

theorem forall_adj {R : Type} {N : Nat} (r : Fin N → R) (P : R → R → Prop) :
    (∀ (i : Fin N) (h : i.val+1 < N), P (r i) (r ⟨i.val+1,h⟩)) ↔
      ∀ p ∈ (List.ofFn r).zip (List.ofFn r).tail, P p.1 p.2 := by
  rw [List.forall_mem_iff_getElem]
  have hl : ((List.ofFn r).zip (List.ofFn r).tail).length = N-1 := by simp
  constructor
  · intro h i hi
    rw [List.getElem_zip]
    have hj : i+1<N := by omega
    simpa only [List.getElem_ofFn,List.getElem_tail] using h ⟨i,by omega⟩ hj
  · intro h i hi
    have hj : i.val < ((List.ofFn r).zip (List.ofFn r).tail).length := by omega
    specialize h i.val hj
    rw [List.getElem_zip] at h
    simpa only [List.getElem_ofFn,List.getElem_tail] using h

theorem activeCheck_physical {R : Type} (a : R → Bool) (ok : R → Nat → Bool) (n : Nat) (xs : List R) :
    activeCheck a ok n xs = true ↔ ∀ p ∈ xs.zipIdx n, (!a p.1 || ok p.1 p.2) = true := by
  induction xs generalizing n with
  | nil => simp [activeCheck]
  | cons x xs ih => simp [activeCheck, ih]

def active {m : Nat} (r : BitVec m) := r.getLsbD 0
def linkedCheck {m w s : Nat} (r t : BitVec m) : Bool :=
    r.extractLsb' (4+2*w+s) s == t.extractLsb' (4+2*w) s &&
      r.getLsbD (3+w) == t.getLsbD (2+w)

def padOK {m : Nat} (xs : List (BitVec m)) : Prop :=
    (∀ r ∈ xs, active r = false → r = 0) ∧
    (∀ p ∈ xs.zip xs.tail, active p.1 = false → active p.2 = false)

def stepsOK {m w s : Nat} (check : BitVec m → Nat → Bool) (xs : List (BitVec m)) : Prop :=
    (∀ p ∈ (xs.filter active).zipIdx, check p.1 p.2 = true) ∧
    (∀ p ∈ (xs.filter active).zip (xs.filter active).tail, linkedCheck (w:=w) (s:=s) p.1 p.2 = true)

theorem pad_spec {m N : Nat} (r : Fin N → BitVec m) :
    ((∀ i, TraceGlobal.rowPadding (r i) = true) ∧
      (∀ (i : Fin N) (h : i.val+1 < N), (active (r i) || !active (r ⟨i.val+1,h⟩)) = true)) ↔
      padOK (List.ofFn r) := by
  simp only [TraceGlobal.rowPadding_spec, padOK, List.mem_ofFn, forall_exists_index]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun y i he => he ▸ h i,?_⟩
    have h' := (forall_adj r (fun a b => (active a || !active b) = true)).mp g
    exact (prefix_spec active _).mp ((adjacent_spec _ _).mpr h')
  · rintro ⟨h,g⟩
    refine ⟨fun i => h (r i) i rfl,?_⟩
    exact (forall_adj r (fun a b => (active a || !active b) = true)).mpr ((adjacent_spec _ _).mp ((prefix_spec active _).mpr g))

theorem steps_spec {m w s N : Nat} (r : Fin N → BitVec m)
    (check : BitVec m → Nat → Bool) (hp : padOK (List.ofFn r)) :
    ((∀ i : Fin N, (!active (r i) || check (r i) i.val) = true) ∧
      (∀ (i : Fin N) (h : i.val+1 < N), TraceGlobal.rowLink (w:=w) (s:=s) (r i) (r ⟨i.val+1,h⟩) = true)) ↔
      stepsOK (w:=w) (s:=s) check (List.ofFn r) := by
  have hprefix := (prefix_spec active _).mpr hp.2
  have hl := (forall_index r (fun a i => (!active a || check a i) = true)).trans
    ((activeCheck_physical active check 0 (List.ofFn r)).symm.trans (activeCheck_spec active check 0 _ hprefix))
  have he : (∀ (i : Fin N) (h : i.val+1 < N),
      TraceGlobal.rowLink (w:=w) (s:=s) (r i) (r ⟨i.val+1,h⟩) = true) ↔
    adjacent (fun a b => !(active a && active b) || linkedCheck (w:=w) (s:=s) a b) (List.ofFn r) = true := by
    rw [forall_adj r (fun a b => TraceGlobal.rowLink (w:=w) (s:=s) a b = true),adjacent_spec]
    constructor <;> intro h p hm
    · have hh := h p hm
      cases ha : active p.1 <;> cases hb : active p.2 <;>
        simp [TraceGlobal.rowLink,linkedCheck,active] at ha hb hh ⊢
      all_goals simp_all
    · have hh := h p hm
      have hpp := hp.2 p hm
      cases ha : active p.1 <;> cases hb : active p.2 <;>
        simp [TraceGlobal.rowLink,linkedCheck,active] at ha hb hh hpp ⊢
      all_goals simp_all
  exact and_congr hl (he.trans (activeAdjacent_spec active _ _ hprefix))

end TracePositiveRows
namespace TracePositiveRows
open SignedTraceCircuit SignedTraceAssembly SignedTracePrefix

def nextCheck {n m N : Nat} (r : Bits n → Fin N → BitVec m)
    (f : BitVec m → BitVec m → Bool) (x : Bits n) (i : Fin N) : Bool :=
  if h : i.val+1 < N then f (r x i) (r x ⟨i.val+1,h⟩) else true

theorem nextCheck_spec {n m N : Nat} (r : Bits n → Fin N → BitVec m)
    (f : BitVec m → BitVec m → Bool) (x : Bits n) :
    (∀ i, nextCheck r f x i = true) ↔
      ∀ (i : Fin N) (h : i.val+1<N), f (r x i) (r x ⟨i.val+1,h⟩) = true := by
  constructor
  · intro h i hi
    simpa [nextCheck,hi] using h i
  · intro h i
    by_cases hi : i.val+1<N
    · simpa [nextCheck,hi] using h i hi
    · simp [nextCheck,hi]

theorem realizes_next {n m N B : Nat} (r : Bits n → Fin N → BitVec m)
    (f : BitVec m → BitVec m → Bool)
    (h : ∀ (i : Fin N) (hi : i.val+1<N), realizes
      (fun x (_ : Fin 1) => f (r x i) (r x ⟨i.val+1,hi⟩)) B) :
    realizes (fun x (_ : Fin 1) => decide (∀ i, nextCheck r f x i = true)) (N*(B+1)) := by
  apply realizes_all
  intro i
  by_cases hi : i.val+1 < N
  · simpa [nextCheck,hi] using h i hi
  · have hc := realizes_const (n:=n) (m:=1) (fun _=>true)
    simpa [nextCheck,hi] using realizes_mono hc (Nat.zero_le B)

theorem active_pin {n m : Nat} (hm : 0 < m) (f : Fin m → Fin n) :
    realizes (fun x (_ : Fin 1) => active (pack (fun j => x (f j)))) 0 := by
  have h := TraceGlobal.bit_pin (f ⟨0,hm⟩)
  have he : (fun (x : Bits n) (_ : Fin 1) => active (pack (fun j => x (f j)))) =
    fun x _ => x (f ⟨0,hm⟩) := by
      funext x j
      exact pack_bit _ ⟨0,hm⟩
  rw [he]
  exact h

theorem realize_rows {n m N w s L : Nat} (hm : 4+2*w+2*s ≤ m)
    (pins : Fin N → Fin m → Fin n) (check : BitVec m → Nat → Bool)
    (hc : ∀ i : Fin N, realizes (fun x (_ : Fin 1) => check (pack fun j => x (pins i j)) i.val) L) :
    ∃ (padding steps : Bits n → Bool),
      realizes (fun x (_ : Fin 1) => padding x) (N*(2*m+2)+N*3+1) ∧
      realizes (fun x (_ : Fin 1) => steps x) (N*(L+3)+N*(2*s+5)+1) ∧
      ∀ x, let r := fun i => pack (fun j => x (pins i j))
        (padding x = true ↔ padOK (List.ofFn r)) ∧
        (padding x = true → (steps x = true ↔ stepsOK (w:=w) (s:=s) check (List.ofFn r))) := by
  classical
  let r := fun (x : Bits n) (i : Fin N) => pack (fun j => x (pins i j))
  let p := fun x => decide (∀ i, TraceGlobal.rowPadding (r x i) = true)
  let pf := fun (a b : BitVec m) => active a || !active b
  let q := fun x => decide (∀ i, nextCheck r pf x i = true)
  let u := fun x => decide (∀ i : Fin N, (!active (r x i) || check (r x i) i.val) = true)
  let v := fun x => decide (∀ i, nextCheck r (TraceGlobal.rowLink (w:=w) (s:=s)) x i = true)
  have hp : realizes (fun x (_ : Fin 1) => p x) (N*(2*m+2)) := by
    apply realizes_all
    intro i
    exact TraceGlobal.realizes_rowPadding (by omega) (pins i)
  have hq : realizes (fun x (_ : Fin 1) => q x) (N*3) := by
    apply realizes_next
    intro i hi
    exact realizes_or (active_pin (by omega) (pins i))
      (realizes_not (active_pin (by omega) (pins ⟨i.val+1,hi⟩)))
  have hu : realizes (fun x (_ : Fin 1) => u x) (N*(L+3)) := by
    apply realizes_all
    intro i
    have hh := realizes_or (realizes_not (active_pin (by omega) (pins i))) (hc i)
    exact realizes_mono hh (by omega)
  have hv : realizes (fun x (_ : Fin 1) => v x) (N*(2*s+5)) := by
    apply realizes_next
    intro i hi
    exact TraceGlobal.realizes_rowLink hm (pins i) (pins ⟨i.val+1,hi⟩)
  refine ⟨fun x => p x && q x,fun x => u x && v x,realizes_and hp hq,realizes_and hu hv,?_⟩
  intro x
  have hpad : (p x && q x) = true ↔ padOK (List.ofFn (r x)) := by
    simp only [p,q,Bool.and_eq_true,decide_eq_true_eq,nextCheck_spec,pf]
    exact pad_spec _
  refine ⟨hpad,?_⟩
  intro h
  simp only [u,v,Bool.and_eq_true,decide_eq_true_eq,nextCheck_spec]
  exact steps_spec (r x) check (hpad.mp h)

end TracePositiveRows

theorem traceWType_elim_cast {α M : Type} {β γ : α → Type} (h : β = γ)
    (f : (Σ a, β a → M) → M) (g : (Σ a, γ a → M) → M)
    (hf : ∀ a (b : β a → M), f ⟨a,b⟩ = g ⟨a,fun j => b (cast (congrFun h a).symm j)⟩)
    (t : WType β) :
    WType.elim M f t = WType.elim M g (cast (congrArg WType h) t) := by
  subst γ
  have he : f = g := by
    funext node
    rcases node with ⟨a,b⟩
    simpa using hf a b
  rw [he]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem tracePositiveRows : tracePositiveRowsTarget := by
  unfold tracePositiveRowsTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr
  have hAr : StepArity = @SignedTracePaths.StepArity registers inputCount := by
    funext label
    rcases label with (a|a)
    · rfl
    · rcases a with (a|a)
      · rfl
      · rfl
  let proc : SignedTracePaths.Processor registers inputCount := cast (congrArg WType hAr) processor
  obtain ⟨A,hA⟩ := SignedTraceLocalCompiler.rawRow_poly_uniform (regs:=registers) (slots:=slots) (literals:=literals) (fun _ => 60) 5 (by decide)
    SignedTraceExtra.all_ops proc haltExpr
  let K := 6+2*(registers+1)+6*slots
  let C := A+2*K+2*(registers+1)+30
  refine ⟨C,5,by dsimp [C]; omega,?_⟩
  intro w N hN hpos Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight l B tape
  let check : Row → Nat → Bool := SignedTraceLocalCompiler.localRowCheck (slots:=slots) constants proc haltExpr
  have hlocal (i : Fin N) : SignedTraceCircuit.realizes
      (fun (x : Fin l.inputSize → Bool) (_ : Fin 1) =>
        check (SignedTraceCircuit.pack (fun j => x (l.rowPin i j))) i.val) (A*(w+1)^5) := by
    have h := SignedTraceCircuit.realizes_comp (SignedTraceCircuit.realizes_input (l.rowPin i))
      (hA w constants (BitVec.ofNat w i.val))
    simpa only [Nat.zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hN),check] using h
  obtain ⟨pad,st,hpad,hst,hspec⟩ := TracePositiveRows.realize_rows
    (n:=l.inputSize) (m:=rowWidth) (N:=N) (w:=w) (s:=stateWidth) (L:=A*(w+1)^5)
    (by dsimp [rowWidth]; omega) l.rowPin check hlocal
  have hpow : w+1 ≤ (w+1)^5 := SignedTraceLocalCompiler.width_bound w 5 (by decide)
  have hw : rowWidth ≤ K*(w+1) := by
    dsimp [rowWidth,stateWidth,accessWidth,K]
    nlinarith
  have hsw : stateWidth ≤ (registers+1)*(w+1)^5 := by
    dsimp [stateWidth]
    exact Nat.mul_le_mul_left _ (by omega)
  have hwp : rowWidth ≤ K*(w+1)^5 := hw.trans (Nat.mul_le_mul_left _ hpow)
  have hT : 1 ≤ (w+1)^5 := by omega
  have hpBound : N*(2*rowWidth+2)+N*3+1 ≤ B := by
    have h : 2*rowWidth+2+3+1 ≤ C*(w+1)^5 := by
      dsimp [C]
      nlinarith
    have hh := Nat.mul_le_mul_left N h
    dsimp [B]
    calc
      _ ≤ N*(2*rowWidth+2+3+1) := by nlinarith
      _ ≤ N*(C*(w+1)^5) := hh
      _ = _ := by ring
  have hsBound : N*(A*(w+1)^5+3)+N*(2*stateWidth+5)+1 ≤ B := by
    have h : A*(w+1)^5+3+(2*stateWidth+5)+1 ≤ C*(w+1)^5 := by
      dsimp [C]
      nlinarith
    have hh := Nat.mul_le_mul_left N h
    dsimp [B]
    calc
      _ ≤ N*(A*(w+1)^5+3+(2*stateWidth+5)+1) := by nlinarith
      _ ≤ N*(C*(w+1)^5) := hh
      _ = _ := by ring
  refine ⟨pad,st,SignedTraceCircuit.realizes_mono hpad hpBound,SignedTraceCircuit.realizes_mono hst hsBound,?_⟩
  have hev : ∀ inputs : List Cell, SignedTraceExpr.evaluate inputs = evaluate inputs := by
    intro inputs
    dsimp only [SignedTraceExpr.evaluate,evaluate]
    apply congrArg (fun f => WType.elim Cell f)
    funext node
    rcases node with ⟨a,b⟩
    rcases a with i|o <;> rfl
  have heval (cfg : Configuration) (clock instruction : Word) (replies : List Word) :
      SignedTraceLocalCompiler.evalAt (slots:=slots) cfg clock instruction replies constants =
        evalAt cfg clock instruction replies := by
    funext e
    unfold SignedTraceLocalCompiler.evalAt
    rw [hev]
    unfold evalAt SignedTraceLocalCompiler.cellInputs registerAt
    dsimp only
    congr 4
    funext i
    cases replies[i.val]? <;> rfl
  have hhalt (cfg : Configuration) :
      SignedTraceLocalCompiler.halted (slots:=slots) constants haltExpr cfg = halted cfg := by
    unfold SignedTraceLocalCompiler.halted halted
    rw [heval]
  have hchoice (r : Row) : SignedTraceLocalCompiler.rowChoice (w:=w) (regs:=registers) (slots:=slots) r = rowChoice r := rfl
  have hrun (r : Row) :
      SignedTraceLocalCompiler.instructionRun constants proc haltExpr r =
      runInstruction (stateIn r,signIn r) (clockIn r) (rowChoice r) (fun earlier _ => before (record r earlier.length)) := by
    let cfg := (stateIn r,signIn r)
    let rd := fun j => before (record r j)
    let inst := rd 0
    have hrd (j : Nat) : SignedTraceLocalCompiler.oldWord (w:=w) (regs:=registers) (slots:=slots) r j = rd j := rfl
    have hent : SignedTraceLocalCompiler.entry (w:=w) (regs:=registers) (slots:=slots) r = cfg := rfl
    unfold SignedTraceLocalCompiler.instructionRun
    simp only [hent,hrd,hchoice,hhalt,heval]
    unfold runInstruction
    dsimp only
    by_cases hh : halted (stateIn r,signIn r) = true
    · simp [hh,cfg]
    · simp only [hh,Bool.false_eq_true,if_false]
      rw [← SignedTraceLocalCompiler.runRaw_eq_tree]
      unfold SignedTraceLocalCompiler.runRaw proc
      simp only [heval,cfg,rd,clockIn,pc,registerState,SignedTracePaths.registerState,List.length_nil,hh,Bool.false_eq_true,if_false]
      symm
      apply congrArg (fun f : List Word → List Event → Bool → Option (Configuration × List Event) => f [] [(pc (stateIn r,signIn r),before (record r 0),none)] false)
      apply traceWType_elim_cast hAr
      intro a b
      rcases a with (a|a)
      · rcases a with ⟨p,q⟩; rfl
      · rcases a with (a|a)
        · rfl
        · rcases a with (a|a)
          · rfl
          · cases a with
            | none =>
              funext replies events used
              cases used <;> cases h : rowChoice r <;> rfl
            | some a => rcases a with ⟨p,q⟩; rfl
  have hlocalSpec (r : Row) (i : Nat) : check r i = true ↔ localStep r i := by
    rw [show check r i = true ↔ _ from SignedTraceLocalCompiler.localRowCheck_spec constants proc haltExpr r i]
    rw [hrun]
    constructor
    · rintro ⟨hc,hg,es,hev,hr⟩
      refine ⟨hc,hg,es,?_,hr⟩
      rw [SignedTraceLocalChecks.rowEventCheck_spec] at hev
      refine ⟨hev.1,?_⟩
      intro j
      have hh := hev.2 j
      cases hh' : es[j.val]? with
      | none => simpa only [hh',record,SignedTraceLocalCompiler.record,accessWidth,stateWidth] using hh
      | some e =>
        rcases e with ⟨a,b,c⟩
        simpa only [hh',record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,accessWidth,stateWidth] using hh
    · rintro ⟨hc,hg,es,hev,hr⟩
      refine ⟨hc,hg,es,?_,hr⟩
      rw [SignedTraceLocalChecks.rowEventCheck_spec]
      refine ⟨hev.1,?_⟩
      intro j
      have hh := hev.2 j
      cases hh' : es[j.val]? with
      | none => simpa only [hh',record,SignedTraceLocalCompiler.record,accessWidth,stateWidth] using hh
      | some e =>
        rcases e with ⟨a,b,c⟩
        simpa only [hh',record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,accessWidth,stateWidth] using hh
  intro initialConfig input prescribedOutput t
  let x := tape initialConfig input prescribedOutput t
  have hr (i : Fin N) : SignedTraceCircuit.pack (fun j => x (l.rowPin i j)) = t.2 i := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [show (SignedTraceCircuit.pack (fun j => x (l.rowPin i j))).getLsbD j =
      x (l.rowPin i ⟨j,hj⟩) from SignedTraceCircuit.pack_bit _ ⟨j,hj⟩]
    exact l.rowPin_spec t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput i ⟨j,hj⟩
  have h := hspec x
  dsimp only at h
  have hrow : (fun i : Fin N => SignedTraceCircuit.pack (fun j => x (l.rowPin i j))) = t.2 := funext hr
  erw [hrow] at h
  refine ⟨h.1,?_⟩
  intro hp
  have ht := h.2 hp
  refine ht.trans ?_
  constructor
  · intro hh
    refine ⟨?_,?_⟩
    · intro p hp
      exact (hlocalSpec p.1 p.2).mp (hh.1 p hp)
    · intro p hp
      have hlink := hh.2 p hp
      simpa only [TracePositiveRows.linkedCheck,Bool.and_eq_true,beq_iff_eq] using hlink
  · intro hh
    refine ⟨?_,?_⟩
    · intro p hp
      exact (hlocalSpec p.1 p.2).mpr (hh.1 p hp)
    · intro p hp
      simpa only [TracePositiveRows.linkedCheck,Bool.and_eq_true,beq_iff_eq] using hh.2 p hp

namespace TracePositiveInit
open SignedTraceCircuit SignedTraceAssembly
def initFn {n k w : Nat} (count N : Nat) (f : Fin k → Fin (2+4*w) → Fin n)
    (address : Fin k → BitVec w) (value : Fin k → Bits n → BitVec w) (x : Bits n) : Bool :=
  decide (count ≤ N) && decide (∀ i, TraceGlobal.initializationCheck
    (pack fun j => x (f i j)) (address i) (value i x) = true)

theorem realizes_initFn {n k w : Nat} (count N : Nat)
    (f : Fin k → Fin (2+4*w) → Fin n) (address : Fin k → BitVec w)
    (value : Fin k → Bits n → BitVec w)
    (hv : ∀ i, realizes (fun x => wordBits (value i x)) 0) :
    realizes (fun x (_ : Fin 1) => initFn count N f address value x) (k*(4*w+4)+1) := by
  have h := realizes_all
    (fun x i => TraceGlobal.initializationCheck (pack fun j => x (f i j)) (address i) (value i x))
    (4*w+3) (fun i => TraceGlobal.realizes_initializationCheck (f i) (address i) (value i) (hv i))
  have hh := realizes_and (realizes_const (n:=n) (m:=1) (fun _ => decide (count ≤ N))) h
  simpa [initFn] using hh

def firstFn {n m w sw : Nat} (f : Fin m → Fin n) (state : Fin sw → Fin n)
    (sign : Fin n) (x : Bits n) : Bool :=
  let r := pack (fun j => x (f j))
  !(r.getLsbD 0) ||
    (r.extractLsb' (4+2*w) sw == pack (fun j => x (state j)) &&
      r.getLsbD (2+w) == x sign)

theorem realizes_firstFn {n m w sw : Nat} (hm : 4+2*w+sw ≤ m)
    (f : Fin m → Fin n) (state : Fin sw → Fin n) (sign : Fin n) :
    realizes (fun x (_ : Fin 1) => firstFn (w:=w) f state sign x) (2*sw+4) := by
  have h0 : 0 < m := by omega
  have h1 : 2+w < m := by omega
  have he := TraceGlobal.extract_pins (a:=4+2*w) (b:=sw) f hm
  have h := realizes_or (realizes_not (TraceGlobal.bit_pin (f ⟨0,h0⟩)))
    (realizes_and (TraceGlobal.word_eq he (TraceGlobal.word_pins state))
      (realizes_boolEq (TraceGlobal.bit_pin (f ⟨2+w,h1⟩)) (TraceGlobal.bit_pin sign)))
  have heq : (fun x : Bits n => fun _ : Fin 1 =>
        !x (f ⟨0,h0⟩) ||
          ((pack fun j => x (f j)).extractLsb' (4+2*w) sw == pack (fun j => x (state j)) &&
            x (f ⟨2+w,h1⟩) == x sign)) =
      fun x _ => firstFn (w:=w) f state sign x := by
    funext x i
    unfold firstFn
    dsimp only
    rw [show (pack fun j => x (f j)).getLsbD 0 = x (f ⟨0,h0⟩) from pack_bit _ ⟨0,h0⟩,
      show (pack fun j => x (f j)).getLsbD (2+w) = x (f ⟨_,h1⟩) from pack_bit _ ⟨_,h1⟩]
  rw [heq] at h
  exact realizes_mono h (by omega)
end TracePositiveInit

namespace TracePositiveInit
open SignedTraceCircuit SignedTraceAssembly TraceAccess
theorem zipCheck_index {A B : Type*} {k : Nat} (f : Fin k → A) (ys : List B)
    (hk : k ≤ ys.length) (P : A × B → Prop) :
    (∀ p ∈ (List.ofFn f).zip ys, P p) ↔
      ∀ i : Fin k, P (f i, ys[i.val]'(i.isLt.trans_le hk)) := by
  have hl : ((List.ofFn f).zip ys).length = k := by simp [List.length_zip, Nat.min_eq_left hk]
  constructor
  · intro h i
    have hh := h _ (List.getElem_mem (l := (List.ofFn f).zip ys) (n:=i.val) (by rw [hl]; exact i.isLt))
    simpa only [List.getElem_zip,List.getElem_ofFn] using hh
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < k := by rwa [hl] at hi
    simpa only [List.getElem_zip,List.getElem_ofFn] using h ⟨i,hi'⟩

@[reducible] def mkLayout (regs slots w N k inputWords outputWords : Nat) : TraceCore.Layout :=
  ⟨k,N,4+2*w+2*((regs+1)*w)+slots*(2+4*w),2+4*w,(regs+1)*w,inputWords,outputWords,w⟩

theorem positiveInit {regs slots w N inputWords outputWords : Nat}
    (hN : 0 < N)
    (initialization : List (BitVec w × (BitVec w ⊕ Fin inputWords))) :
    let k := Nat.min N initialization.length
    let l := mkLayout regs slots w N k inputWords outputWords
    let B := (2*(regs+1)+6)*N*(w+1)
    ∃ (init initialState : Bits l.inputSize → Bool),
      realizes (fun x (_ : Fin 1) => init x) B ∧
      realizes (fun x (_ : Fin 1) => initialState x) B ∧
      ∀ (initialConfig : BitVec l.stateWidth × Bool) (input : Fin inputWords → BitVec w)
        (output : Fin outputWords → BitVec w) (a : Fin k → BitVec l.accessWidth)
        (r : Fin N → BitVec l.rowWidth),
        let x := l.assignment a r initialConfig.1 initialConfig.2 input output
        (init x = true ↔ initialization.length ≤ N ∧
          ∀ pair ∈ (List.ofFn a).zip (initialization.map (fun p => (p.1,Sum.elim (fun word => word) input p.2))),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2) ∧
        initialState x = (match (List.ofFn r).head? with
          | none => true
          | some first => !(first.getLsbD 0) ||
            (first.extractLsb' (4+2*w) l.stateWidth == initialConfig.1 &&
              first.getLsbD (2+w) == initialConfig.2)) := by
  let k := Nat.min N initialization.length
  let l := mkLayout regs slots w N k inputWords outputWords
  have hk : k ≤ initialization.length := Nat.min_le_right _ _
  have hkn : k ≤ N := Nat.min_le_left _ _
  let recordPin : Fin k → Fin (2+4*w) → Fin l.inputSize := fun i j => l.initPin i j
  let p : Fin k → BitVec w × (BitVec w ⊕ Fin inputWords) :=
    fun i => initialization[i.val]'(i.isLt.trans_le hk)
  let address (i : Fin k) := (p i).1
  let value (i : Fin k) (x : Bits l.inputSize) : BitVec w :=
    match (p i).2 with
    | .inl v => v
    | .inr j => pack (fun b => x (l.inputPin j b))
  let i0 : Fin N := ⟨0,hN⟩
  let rowPin := l.rowPin i0
  let f := initFn initialization.length N recordPin address value
  let g := firstFn (w:=w) rowPin l.statePin l.signPin
  have hv (i : Fin k) : realizes (fun x => wordBits (value i x)) 0 := by
    unfold value
    split
    · rename_i v hv
      exact realizes_const (wordBits v)
    · exact TraceGlobal.word_pins _
  have hinit := realizes_initFn initialization.length N recordPin address value hv
  have hfirst := realizes_firstFn (w:=w) (sw:=l.stateWidth) (m:=l.rowWidth)
    (by dsimp [l,mkLayout]; omega) rowPin l.statePin l.signPin
  have hbudget1 : k*(4*w+4)+1 ≤ (2*(regs+1)+6)*N*(w+1) := by
    have h := Nat.mul_le_mul_right (4*w+4) hkn
    have hpos : 1 ≤ N*(w+1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    calc
      k*(4*w+4)+1 ≤ N*(4*w+4)+N*(w+1) := by omega
      _ = 5*N*(w+1) := by ring
      _ ≤ (2*(regs+1)+6)*N*(w+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hbudget2 : 2*l.stateWidth+4 ≤ (2*(regs+1)+6)*N*(w+1) := by
    dsimp [l,mkLayout]
    have h := Nat.mul_le_mul_right ((2*(regs+1)+6)*(w+1)) (show 1≤N by omega)
    nlinarith
  refine ⟨f,g,realizes_mono hinit hbudget1,realizes_mono hfirst hbudget2,?_⟩
  intro initialConfig input output a r
  change Fin k → BitVec (2+4*w) at a
  change Fin N → BitVec (4+2*w+2*((regs+1)*w)+slots*(2+4*w)) at r
  change BitVec ((regs+1)*w) × Bool at initialConfig
  dsimp only
  let x := l.assignment a r initialConfig.1 initialConfig.2 input output
  have hrecord (i : Fin k) : pack (fun j => x (recordPin i j)) = a i := by
    have h : (fun j : Fin (2+4*w) => x (recordPin i j)) = fun j => (a i).getLsbD j.val := by
      funext j
      exact TraceCore.Layout.initPin_spec l a r initialConfig.1 initialConfig.2 input output i j
    rw [h,pack_inverse]
  have hvalue (i : Fin k) : value i x = Sum.elim (fun word => word) input (p i).2 := by
    unfold value
    split
    · rename_i v hv
      rw [hv]; rfl
    · rename_i j hj
      have h : (fun b : Fin w => x (l.inputPin j b)) = fun b => (input j).getLsbD b.val := by
        funext b
        exact TraceCore.Layout.inputPin_spec l a r initialConfig.1 initialConfig.2 input output j b
      rw [h,pack_inverse,hj]; rfl
  have hrow : pack (fun j => x (rowPin j)) = r i0 := by
    have h : (fun j : Fin l.rowWidth => x (rowPin j)) = fun j => (r i0).getLsbD j.val := by
      funext j
      exact TraceCore.Layout.rowPin_spec l a r initialConfig.1 initialConfig.2 input output i0 j
    rw [h,pack_inverse]
  have hstate : pack (fun j => x (l.statePin j)) = initialConfig.1 := by
    have h : (fun j : Fin l.stateWidth => x (l.statePin j)) = fun j => initialConfig.1.getLsbD j.val := by
      funext j
      exact TraceCore.Layout.statePin_spec l a r initialConfig.1 initialConfig.2 input output j
    rw [h,pack_inverse]
  have hsign : x l.signPin = initialConfig.2 :=
    TraceCore.Layout.signPin_spec l a r initialConfig.1 initialConfig.2 input output
  constructor
  · change f x = true ↔ _
    unfold f initFn
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [zipCheck_index a _ (by simpa using hk)]
    simp only [List.getElem_map,hrecord,hvalue,TraceGlobal.initializationCheck_spec]
    rfl
  · change g x = _
    unfold g firstFn
    dsimp only
    rw [hrow,hstate,hsign]
    have hh : (List.ofFn r).head? = some (r i0) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [hN]), List.getElem_ofFn]
    rw [hh]
end TracePositiveInit

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tracePositiveInit : tracePositiveInitTarget := by
  unfold tracePositiveInitTarget
  dsimp only
  intro registers extraAccesses literals processor haltExpr acceptExpr
  refine ⟨2*(registers+1)+6,1,by omega,?_⟩
  intro w N hwidth hN constants inputWords outputWords initialization outputLocations
  obtain ⟨f,g,hf,hg,h⟩ := TracePositiveInit.positiveInit (regs:=registers) (slots:=extraAccesses+1)
    (outputWords:=outputWords) hN initialization
  refine ⟨f,g,?_,?_,?_⟩
  · simpa only [pow_one,TracePositiveInit.mkLayout,TraceCore.Layout.inputSize] using hf
  · simpa only [pow_one,TracePositiveInit.mkLayout,TraceCore.Layout.inputSize] using hg
  · intro initialConfig input prescribedOutput t
    have hh := h initialConfig input prescribedOutput t.1 t.2
    dsimp only [TracePositiveInit.mkLayout,TraceAccess.present,TraceAccess.writes,TraceAccess.addr,TraceAccess.after] at hh
    convert hh using 1 <;> try rfl
    cases hhead : (List.ofFn t.2).head? <;> simp only [hhead]
namespace TracePositiveExit
open SignedTraceCircuit SignedTraceAssembly
def encode {m : Nat} (cfg : BitVec m × Bool) : Bits (m+1) :=
  Fin.append (wordBits cfg.1) (fun _ : Fin 1=>cfg.2)
def packed {m : Nat} (cfg : BitVec m × Bool) : BitVec (m+1) :=
  pack (encode cfg)
theorem bits_packed {m : Nat} (cfg : BitVec m × Bool) : wordBits (packed cfg) = encode cfg := by
  funext i
  exact pack_bit _ i
theorem configDecode_encode {regs w : Nat} (cfg : BitVec ((regs+1)*w) × Bool) :
    SignedTraceLocalCompiler.configDecode (encode cfg) = cfg := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change ((pack (encode cfg)).extractLsb' 0 ((regs+1)*w)).getLsbD i = _
    simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and]
    rw [show (pack (encode cfg)).getLsbD i = encode cfg ((⟨i,hi⟩ : Fin ((regs+1)*w)).castAdd 1) from pack_bit (encode cfg) ((⟨i,hi⟩ : Fin ((regs+1)*w)).castAdd 1)]
    exact Fin.append_left _ _ _
  · change (pack (encode cfg)).getLsbD ((regs+1)*w) = cfg.2
    rw [show (pack (encode cfg)).getLsbD ((regs+1)*w) = encode cfg (Fin.last _) from pack_bit (encode cfg) (Fin.last _)]
    exact Fin.append_right _ _ (0 : Fin 1)

theorem exitBits_correct {n k m : Nat} {R : Type} (rows : Fin k → R) (active : R → Bool)
    (out : R → BitVec m × Bool) (cfg : BitVec m × Bool)
    (a : Fin k→Fin n) (r : Fin k→Fin (m+1)→Fin n) (p : Fin (m+1)→Fin n)
    (x : Bits n)
    (ha : ∀ i, x (a i) = active (rows i))
    (hr : ∀ i j, x (r i j) = encode (out (rows i)) j)
    (hp : ∀ j, x (p j) = encode cfg j) :
    wordBits (TraceGlobal.exitBits a r p x) =
      encode ((((List.ofFn rows).filter active).getLast?.map out).getD cfg) := by
  unfold TraceGlobal.exitBits
  have h1 : (fun j=>x (p j)) = encode cfg := funext hp
  rw [h1]
  clear h1 hp
  have h2 (i : Fin k) : (fun j=>x (r i j)) = encode (out (rows i)) := funext (hr i)
  simp_rw [ha,h2]
  change wordBits ((List.ofFn fun i : Fin k=>i).foldl
       (fun acc i=>if active (rows i) then packed (out (rows i)) else acc) (packed cfg)) = _
  have hs : (List.ofFn (fun i : Fin k=>i)).map rows = List.ofFn rows := by simp [Function.comp_def]
  rw [← hs]
  have hfold : (List.ofFn fun i : Fin k=>i).foldl
       (fun acc i=>if active (rows i) then packed (out (rows i)) else acc) (packed cfg) =
      packed (((List.ofFn (fun i : Fin k=>i)).map rows).foldl
        (fun acc a=>if active a then out a else acc) cfg) := by
    rw [List.foldl_map]
    generalize (List.ofFn fun i : Fin k=>i) = xs
    induction xs generalizing cfg with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      cases h : active (rows i) <;> simp [h,ih]
  rw [hfold,bits_packed]
  change encode (SignedTraceLocalChecks.exitScan active out cfg ((List.ofFn fun i : Fin k=>i).map rows)) = _
  rw [SignedTraceLocalChecks.exitScan_spec]
end TracePositiveExit

set_option maxHeartbeats 0 in
theorem tracePositiveExit : tracePositiveExitTarget := by
  classical
  unfold tracePositiveExitTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity
  intro processor haltExpr acceptExpr
  obtain ⟨A,hA⟩ := SignedTraceLocalCompiler.configChecks_uniform
    (regs:=registers) (slots:=slots) (literals:=literals) (fun _=>60) 5 SignedTraceExtra.all_ops haltExpr acceptExpr
  refine ⟨A+3*(registers+2)+1,5,by omega,?_⟩
  intro w N hN hpos
  intro Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell
  intro constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation
  intro inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight l B tape
  let a : Fin N→Fin inputSize := fun i=>l.rowPin i ⟨0,by change 0 < rowWidth; unfold rowWidth; omega⟩
  let r : Fin N→Fin (stateWidth+1)→Fin inputSize := fun i =>
    Fin.append (fun j : Fin stateWidth=>l.rowPin i ⟨4+2*w+stateWidth+j.val,by
      change 4+2*w+stateWidth+j.val < rowWidth
      have hj := j.isLt
      unfold rowWidth
      omega⟩) (fun _ : Fin 1=>l.rowPin i ⟨3+w,by
        change 3+w < rowWidth; unfold rowWidth; omega⟩)
  let p : Fin (stateWidth+1)→Fin inputSize := Fin.append l.statePin (fun _ : Fin 1=>l.signPin)
  let exit (x : Fin inputSize→Bool) : Fin (stateWidth+1)→Bool :=
    SignedTraceCircuit.wordBits (TraceGlobal.exitBits a r p x)
  let accept (x : Fin (stateWidth+1)→Bool) := accepted (SignedTraceLocalCompiler.configDecode x)
  have hexit : SignedTraceCircuit.realizes exit (N*(3*(stateWidth+1))) := TraceGlobal.realizes_exitBits a r p
  have haccept : SignedTraceCircuit.realizes (fun x (_ : Fin 1)=>accept x) (A*(w+1)^5) := by
    have he : ∀ cfg : Configuration, SignedTraceLocalCompiler.accepted constants haltExpr acceptExpr cfg = accepted cfg := by
      intro cfg
      have hev : ∀ inputs : List Cell, SignedTraceExpr.evaluate inputs = evaluate inputs := by
        intro inputs
        dsimp only [SignedTraceExpr.evaluate,evaluate]
        apply congrArg (fun f=>WType.elim Cell f)
        funext node
        rcases node with ⟨a,b⟩
        rcases a with i|o <;> rfl
      dsimp only [SignedTraceLocalCompiler.accepted,SignedTraceLocalCompiler.halted,
        SignedTraceLocalCompiler.evalAt,accepted,halted,evalAt,SignedTraceLocalCompiler.cellInputs,registerAt]
      rw [hev]
      rfl
    have hh := (hA w constants).2
    simp only [he,accept] at hh ⊢
    exact hh
  have hpow : w+1 ≤ (w+1)^5 := by
    have h : (w+1)^1 ≤ (w+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa using h
  have hwidth : 3*(stateWidth+1) ≤ 3*(registers+2)*(w+1) := by
    change 3*((registers+1)*w+1) ≤ _
    nlinarith
  have hExitCost : N*(3*(stateWidth+1)) ≤ B := by
    have h1 := Nat.mul_le_mul_left (3*(registers+2)) hpow
    have h2 := Nat.mul_le_mul_right ((w+1)^5) (show 3*(registers+2) ≤ A+3*(registers+2)+1 by omega)
    calc
      _ ≤ N*(3*(registers+2)*(w+1)) := Nat.mul_le_mul_left _ hwidth
      _ ≤ N*(3*(registers+2)*(w+1)^5) := Nat.mul_le_mul_left _ h1
      _ ≤ N*((A+3*(registers+2)+1)*(w+1)^5) := Nat.mul_le_mul_left _ h2
      _ = B := by change _ = (A+3*(registers+2)+1)*N*(w+1)^5; ring
  have hAcceptCost : A*(w+1)^5 ≤ B := by
    have hA' : A ≤ (A+3*(registers+2)+1)*N := by
      have h1 : A ≤ A+3*(registers+2)+1 := by omega
      exact h1.trans (by simpa using Nat.mul_le_mul_left (A+3*(registers+2)+1) (show 1≤N by omega))
    exact Nat.mul_le_mul_right _ hA'
  refine ⟨exit,accept,SignedTraceCircuit.realizes_mono hexit hExitCost,SignedTraceCircuit.realizes_mono haccept hAcceptCost,?_⟩
  intro initialConfig input prescribedOutput t x
  have ha : ∀ i : Fin N, x (a i) = active (t.2 i) := by
    intro i
    exact TraceCore.Layout.rowPin_spec l t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput i ⟨0,by change 0 < rowWidth; unfold rowWidth; omega⟩
  have hr : ∀ (i : Fin N) (j : Fin (stateWidth+1)),
    x (r i j) = TracePositiveExit.encode (stateOut (t.2 i),signOut (t.2 i)) j := by
    intro i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      have hpin : r i (k.castAdd 1) = l.rowPin i ⟨4+2*w+stateWidth+k.val,by
        change 4+2*w+stateWidth+k.val < rowWidth
        have hk := k.isLt
        unfold rowWidth
        omega⟩ := Fin.append_left _ _ k
      rw [hpin]
      simp only [TracePositiveExit.encode,Fin.append_left]
      change l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
        (l.rowPin i _) = (stateOut (t.2 i)).getLsbD k.val
      rw [TraceCore.Layout.rowPin_spec]
      change (t.2 i).getLsbD (4+2*w+stateWidth+k.val) =
        ((t.2 i).extractLsb' (4+2*w+stateWidth) stateWidth).getLsbD k.val
      simp only [BitVec.getLsbD_extractLsb',k.isLt,decide_true,Bool.true_and]
    · intro k
      have hpin : r i (k.natAdd stateWidth) = l.rowPin i ⟨3+w,by
        change 3+w < rowWidth; unfold rowWidth; omega⟩ := Fin.append_right _ _ k
      rw [hpin]
      simp only [TracePositiveExit.encode,Fin.append_right]
      exact TraceCore.Layout.rowPin_spec l t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput i ⟨3+w,by change 3+w < rowWidth; unfold rowWidth; omega⟩
  have hp : ∀ j : Fin (stateWidth+1), x (p j) = TracePositiveExit.encode initialConfig j := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      have hpin : p (k.castAdd 1) = l.statePin k := Fin.append_left _ _ k
      rw [hpin]
      simp only [TracePositiveExit.encode,Fin.append_left]
      exact TraceCore.Layout.statePin_spec l t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput k
    · intro k
      have hpin : p (k.natAdd stateWidth) = l.signPin := Fin.append_right _ _ k
      rw [hpin]
      simp only [TracePositiveExit.encode,Fin.append_right]
      exact TraceCore.Layout.signPin_spec l t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
  have he := TracePositiveExit.exitBits_correct t.2 active (fun r=>(stateOut r,signOut r)) initialConfig a r p x ha hr hp
  have he' : exit x = TracePositiveExit.encode (traceExit initialConfig t) := by
    change exit x = TracePositiveExit.encode _
    unfold traceExit
    change exit x = TracePositiveExit.encode (match ((List.ofFn t.2).filter active).getLast? with
      | none=>initialConfig | some last=>(stateOut last,signOut last))
    cases h : ((List.ofFn t.2).filter active).getLast? <;> simpa [h,exit] using he
  rw [he']
  refine ⟨?_,?_,?_⟩
  · intro i; exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ (0 : Fin 1)
  · change accepted (SignedTraceLocalCompiler.configDecode (TracePositiveExit.encode (traceExit initialConfig t))) = _
    rw [TracePositiveExit.configDecode_encode]
set_option maxHeartbeats 3000000 in
theorem traceCoreComplete : traceCoreTarget := by
  classical
  unfold traceCoreTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr
  obtain ⟨cs,ds,hcs,HS⟩ := tracePositiveSort registers extraAccesses literals processor haltExpr acceptExpr
  obtain ⟨cr,dr,hcr,HR⟩ := tracePositiveRows registers extraAccesses literals processor haltExpr acceptExpr
  obtain ⟨ci,di,hci,HI⟩ := tracePositiveInit registers extraAccesses literals processor haltExpr acceptExpr
  obtain ⟨ce,de,hce,HE⟩ := tracePositiveExit registers extraAccesses literals processor haltExpr acceptExpr
  let K := cs+cr+ci+ce+registers+slots+10
  let d := ds+dr+di+de+1
  refine ⟨40*K,d,by dsimp [K]; omega,?_⟩
  intro w N hN
  by_cases hz : N=0
  · subst N
    exact traceCoreZeroWitness registers extraAccesses literals processor haltExpr acceptExpr (40*K) d w
  have hp : 0<N := by omega
  intro Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight
  obtain ⟨sort,width,mem,hs,hw,hm,Hsort⟩ := HS w N hN hp constants inputWords outputWords initialization outputLocations
  obtain ⟨padding,steps,hpadd,hsteps,Hrows⟩ := HR w N hN hp constants inputWords outputWords initialization outputLocations
  obtain ⟨init,initialState,hi,his,Hinit⟩ := HI w N hN hp constants inputWords outputWords initialization outputLocations
  obtain ⟨exit,accept,he,ha,Hexit⟩ := HE w N hN hp constants inputWords outputWords initialization outputLocations
  let B := K*N*(w+1)^d
  have hB : 1 ≤ B := by
    have h : 0 < B := by dsimp [B,K]; positivity
    omega
  have bound (c e : Nat) (hc : c ≤ K) (hed : e ≤ d) : c*N*(w+1)^e ≤ B := by
    dsimp [B]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right N hc) (Nat.pow_le_pow_right (by omega) hed)
  have bs := bound cs ds (by dsimp [K]; omega) (by dsimp [d]; omega)
  have br := bound cr dr (by dsimp [K]; omega) (by dsimp [d]; omega)
  have bi := bound ci di (by dsimp [K]; omega) (by dsimp [d]; omega)
  have be := bound ce de (by dsimp [K]; omega) (by dsimp [d]; omega)
  have hcheck := TraceCore.realizes_checked
    (SignedTraceCircuit.realizes_mono hi bi) (SignedTraceCircuit.realizes_mono hpadd br)
    (SignedTraceCircuit.realizes_mono hsteps br) (SignedTraceCircuit.realizes_mono hw bs)
    (SignedTraceCircuit.realizes_mono hm bs)
  obtain ⟨gs,sw,ew,cw,rw,hwf,hcost,hsw,hew,hcw,hrw,hh⟩ :=
    TraceCore.core_bundle (SignedTraceCircuit.realizes_mono hs bs)
      (SignedTraceCircuit.realizes_mono he be) hcheck
      (SignedTraceCircuit.realizes_mono his bi) (SignedTraceCircuit.realizes_mono ha be)
  let idx (i : Fin padded) (j : Fin accessWidth) : Fin (padded*accessWidth) :=
    ⟨i.val*accessWidth+j.val, by have h := Nat.mul_le_mul_right accessWidth (show i.val+1 ≤ padded by omega); rw [Nat.add_mul,Nat.one_mul] at h; omega⟩
  refine ⟨gs,cw,rw,fun i j => sw (idx i j),fun i=>ew (i.castAdd 1),ew (Fin.last stateWidth),hwf,hcw,hrw,fun i j=>hsw _,fun i=>hew _,hew _,?_,?_⟩
  · have hinit : initRows ≤ N := Nat.min_le_left _ _
    have htrace : traceBits ≤ 10*B := by
      have hrow : rowWidth+accessWidth ≤ 10*K*(w+1) := by
        dsimp [rowWidth,accessWidth,stateWidth,K]
        nlinarith
      have h1 := Nat.mul_le_mul_right accessWidth hinit
      have h2 := Nat.mul_le_mul_left N hrow
      have h3 := Nat.pow_le_pow_right (show 0<w+1 by omega) (show 1≤d by dsimp [d]; omega)
      have h4 := Nat.mul_le_mul_left (10*K*N) h3
      dsimp [traceBits,B]
      rw [pow_one] at h4
      nlinarith
    have hsum : traceBits+gs.length ≤ 40*B := by omega
    simpa only [B,Nat.mul_assoc] using hsum
  · intro initialConfig input prescribedOutput pins circuitInputs coreWires checked sorted t
    let l : TraceCore.Layout := ⟨initRows,N,rowWidth,accessWidth,stateWidth,inputWords,outputWords,w⟩
    let x : Fin inputSize → Bool := l.assignment t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput
    have hx : List.ofFn x = circuitInputs t := by
      calc
        List.ofFn x = l.pins t.1 t.2 initialConfig.1 initialConfig.2 input prescribedOutput := TraceCore.Layout.assignment_list l _ _ _ _ _ _
        _ = circuitInputs t := by simp only [TraceCore.Layout.pins, l, circuitInputs, pins, bits, SignedTraceCircuit.bits, List.append_assoc] <;> rfl
    obtain ⟨hso,hwd,hmm⟩ := Hsort initialConfig input prescribedOutput t
    obtain ⟨hpa,hst⟩ := Hrows initialConfig input prescribedOutput t
    obtain ⟨hin,hist⟩ := Hinit initialConfig input prescribedOutput t
    obtain ⟨hex,hes,hac⟩ := Hexit initialConfig input prescribedOutput t
    obtain ⟨hsort,hexx,hcc,hrr⟩ := hh x
    rw [hx] at hsort hexx hcc hrr
    have hsort' : sorted t = List.ofFn (bitonic levels (raw t)) := by
      change List.ofFn (fun i : Fin padded => wordAt (coreWires t) (fun j => sw (idx i j))) = _
      congr 1
      funext i
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [show wordAt (coreWires t) (fun j=>sw (idx i j)) =
          SignedTraceCircuit.wordAt (SignedTraceCircuit.eval (circuitInputs t) gs) (fun j=>sw (idx i j)) by rfl]
      rw [SignedTraceCircuit.wordAt_bit _ _ ⟨j,hj⟩]
      exact (hsort (idx i ⟨j,hj⟩)).trans (hso i ⟨j,hj⟩)
    have hc : checked t = (init x && padding x && steps x && width x && mem x) := hcc
    have hcheck' : checked t = true ↔ initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧ widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t) := by
      rw [hc,hsort']
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨⟨⟨⟨hi,hp⟩,hs⟩,hw⟩,hm⟩
        exact ⟨hin.mp hi,hpa.mp hp,(hst hp).mp hs,hwd.mp hw,hmm.mp hm⟩
      · rintro ⟨hi,hp,hs,hw,hm⟩
        exact ⟨⟨⟨⟨hin.mpr hi,hpa.mpr hp⟩,(hst (hpa.mpr hp)).mpr hs⟩,hwd.mpr hw⟩,hmm.mpr hm⟩
    have hexit' : (wordAt (coreWires t) (fun i=>ew (i.castAdd 1)), wire (coreWires t) (ew (Fin.last stateWidth))) = traceExit initialConfig t := by
      apply Prod.ext
      · apply BitVec.eq_of_getLsbD_eq
        intro j hj
        change (SignedTraceCircuit.wordAt (SignedTraceCircuit.eval (circuitInputs t) gs) (fun i=>ew (i.castAdd 1))).getLsbD j = _
        rw [SignedTraceCircuit.wordAt_bit _ _ ⟨j,hj⟩]
        exact (hexx _).trans (hex ⟨j,hj⟩)
      · exact (hexx _).trans hes
    refine ⟨hsort',hcheck',hexit',?_⟩
    intro _
    change (SignedTraceCircuit.eval (circuitInputs t) gs).getD rw false = _
    change initialState x = initialStateOK initialConfig t at hist
    change accept (exit x) = accepted (traceExit initialConfig t) at hac
    rw [hrr,←hc,hist,hac]
namespace TraceForward
open TraceBridge TraceAccess
variable {w : Nat} {R C : Type*}
def rowRep (entry exit : R → C) (choice : R → Option (BitVec w))
    (clock : R → BitVec w) (extra : R → List (Event w) → Prop)
    (r : R) (s : Step w C) : Prop :=
  entry r = s.1 ∧ exit r = s.2.2.2.1 ∧ choice r = s.2.1 ∧ clock r = s.2.2.1 ∧ extra r (stepEvents s)

theorem assemble_steps (run : Runner w C) (entry exit : R → C)
    (choice : R → Option (BitVec w)) (clock : R → BitVec w)
    (extra : R → List (Event w) → Prop)
    (rows : List R) (initial : C) (k : Nat)
    (hfirst : ∀ r, rows.head? = some r → entry r = initial)
    (hlink : ∀ p ∈ rows.zip rows.tail, exit p.1 = entry p.2)
    (hlocal : ∀ p ∈ rows.zipIdx k, clock p.1 = BitVec.ofNat w p.2 ∧
      ∃ es, extra p.1 es ∧ ∀ rd, TraceRun.Good rd es →
        run (entry p.1) (clock p.1) (choice p.1) rd = some (exit p.1,es)) :
    ∃ ss : List (Step w C), rows.Forall₂ (rowRep entry exit choice clock extra) ss ∧
       validFrom run initial k ss ∧
       ss.map stepChoice = rows.map choice ∧
       lastExit initial ss = (rows.getLast?).elim initial exit := by
  induction rows generalizing initial k with
  | nil => exact ⟨[],.nil, trivial,rfl,rfl⟩
  | cons r rs ih =>
    have he := hfirst r (by simp)
    have h := hlocal (r,k) (by simp)
    obtain ⟨hc,es,hx,hr⟩ := h
    have hfirst' : ∀ a, rs.head? = some a → entry a = exit r := by
      intro a ha; cases rs with
      | nil => simp at ha
      | cons b bs =>
        simp at ha; subst b
        exact (hlink (r,a) (by simp)).symm
    have hlink' : ∀ p ∈ rs.zip rs.tail, exit p.1 = entry p.2 := by
      intro p hp
      apply hlink
      cases rs with
      | nil => simp at hp
      | cons b bs => simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons]; exact Or.inr hp
    obtain ⟨ss,hrep,hvalid,hchoice,hlast⟩ := ih (exit r) (k+1) hfirst' hlink'
      (fun p hp => hlocal p (by simp [hp]))
    let s : Step w C := (entry r,choice r,clock r,exit r,es)
    refine ⟨s::ss,.cons ⟨rfl,rfl,rfl,rfl,hx⟩ hrep,⟨he,hc,?_,hvalid⟩,?_,?_⟩
    · intro rd hg; rw [← he]; exact hr rd hg
    · simp [stepChoice,s,hchoice]
    · rw [lastExit_cons,hlast]
      cases rs with
      | nil => rfl
      | cons b bs =>
        rw [List.getLast?_cons_cons]
        cases hh : (b::bs).getLast? with
        | none => simp at hh
        | some v => rfl
theorem zip_map_eq {α β : Type*} (f : α → β) (l : List α) :
    ∀ p ∈ l.zip (l.map f), p.2 = f p.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p hp
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
    rcases hp with rfl|hp
    · rfl
    · exact ih p hp
end TraceForward

set_option maxHeartbeats 8000000 in
theorem traceSemanticForward : traceForwardTarget := by
  unfold traceForwardTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr w N hN Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents sorted checks initialConfig input prescribedOutput t h
  obtain ⟨hi,hpad,hsteps,hwidth,hmem,hfirst,haccept,hout⟩ := h
  let rows := decode t
  let ent : Row → Configuration := fun r => (stateIn r,signIn r)
  let ext : Row → Configuration := fun r => (stateOut r,signOut r)
  let extra : Row → List Event → Prop := fun r es => (guesses r = false → guess r = 0) ∧ rowHasEvents r es
  have hplen : (List.ofFn t.2) = rows ++ List.replicate (N-rows.length) 0 := by
    simpa only [List.length_ofFn,rows,decode] using TraceList.padding_decomp active (List.ofFn t.2) hpad.1 hpad.2
  have hstart : ∀ r, rows.head? = some r → ent r = initialConfig := by
    intro r hr
    have hh : (List.ofFn t.2).head? = some r := by
      rw [hplen,List.head?_append,hr]; rfl
    have hp : active r = true := (List.mem_filter.mp (show r ∈ decode t from List.mem_of_head? hr)).2
    change (match (List.ofFn t.2).head? with | none => true | some a => !(active a) || (stateIn a == initialConfig.1 && signIn a == initialConfig.2)) = true at hfirst
    rw [hh] at hfirst
    have hpair : stateIn r = initialConfig.1 ∧ signIn r = initialConfig.2 := by simpa [hp] using hfirst
    exact Prod.ext hpair.1 hpair.2
  have hlinks : ∀ p ∈ rows.zip rows.tail, ext p.1 = ent p.2 := by
    intro p hp
    exact Prod.ext (hsteps.2 p hp).1 (hsteps.2 p hp).2
  have hlocal : ∀ p ∈ rows.zipIdx, clockIn p.1 = BitVec.ofNat w p.2 ∧
      ∃ es, extra p.1 es ∧ ∀ rd, TraceRun.Good rd es →
        runInstruction (ent p.1) (clockIn p.1) (rowChoice p.1) rd = some (ext p.1,es) := by
    intro p hp
    obtain ⟨hc,hg,es,hev,hr⟩ := hsteps.1 p hp
    refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by rw [← hc]; exact (clockIn p.1).isLt)],es,⟨hg,hev⟩,?_⟩
    let assign : Configuration → Word → Word → List Word → Assignment → Configuration :=
      fun entry clock instruction replies a =>
        (registerState (fun r => (evalAt entry clock instruction replies (a.1 r)).1),
          (evalAt entry clock instruction replies a.2).2)
    have hre : ∀ entry clock choice rd, runInstruction entry clock choice rd =
      TraceRun.runFull slots choice (evalAt entry clock) (assign entry clock) (halted entry) (pc entry) rd processor := by
      intro entry clock choice rd
      dsimp only [runInstruction, TraceRun.runFull, TraceRun.run, assign]
      congr 1
      apply congrArg (fun f => WType.elim (List Word → List Event → Bool → Option (Configuration × List Event)) f processor [] [(pc entry,rd [] (pc entry),none)] false)
      funext node replies events usedGuess
      rcases node with ⟨a,b⟩
      rcases a with (a|a)
      · rfl
      · rcases a with (a|a)
        · rfl
        · rcases a with (a|a)
          · rfl
          · cases a <;> rfl
    have hOK := TraceBridge.runFull_OK slots (by dsimp [slots]; omega) evalAt assign halted pc processor
      (ent p.1) (clockIn p.1) (rowChoice p.1) (fun earlier _ => before (record p.1 earlier.length)) (ext p.1) es
    have hr' : TraceRun.runFull slots (rowChoice p.1) (evalAt (ent p.1) (clockIn p.1))
        (assign (ent p.1) (clockIn p.1)) (halted (ent p.1)) (pc (ent p.1))
        (fun earlier _ => before (record p.1 earlier.length)) processor = some (ext p.1,es) :=
      (hre (ent p.1) (clockIn p.1) (rowChoice p.1) _).symm.trans hr
    intro rd hg
    exact (hre (ent p.1) (clockIn p.1) (rowChoice p.1) rd).trans ((hOK hr').2.2.2 rd hg)
  obtain ⟨ss,hrep,hvalid,hchoice,hlast⟩ := TraceForward.assemble_steps runInstruction ent ext rowChoice clockIn extra rows initialConfig 0 hstart hlinks hlocal
  let rs := List.ofFn t.1
  let ps := initWrites input
  let body := (rows.flatMap records).filter present
  have hinitlen : rs.length = ps.length := by
    simp [rs,ps,initWrites,initRows,Nat.min_eq_right hi.1,initCount]
  have hinitMatch : List.Forall₂ TraceBridge.initMatch rs ps := by
    apply List.forall₂_iff_zip.mpr
    exact ⟨hinitlen,fun hp => hi.2 _ hp⟩
  have hpres : rs.filter present = rs := (TraceBridge.init_all_present rs ps hinitMatch).1
  have hreadInit : ∀ a ∈ rs, writes a = false → before a = after a := by
    intro a ha hf
    have ht := (TraceBridge.init_all_present rs ps hinitMatch).2 a ha
    change TraceAccess.writes a = false at hf
    rw [ht] at hf
    contradiction
  have hraw : (raw t).filter present = rs ++ body := by
    change (rs ++ (List.ofFn t.2).flatMap records).filter present = _
    change (rs ++ (List.ofFn t.2).flatMap records).filter TraceAccess.present = _
    rw [List.filter_append,show rs.filter TraceAccess.present = rs from hpres,TraceBridge.inactive_records records (List.ofFn t.2) active]
    · rfl
    · intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      simp [records, record, present, TraceAccess.present, BitVec.getLsbD_zero]
      all_goals exact BitVec.getLsbD_zero
    · exact hpad.1
  have hlenRaw : (raw t).length = initRows + N*slots := by
    change (rs ++ (List.ofFn t.2).flatMap records).length = _
    rw [List.length_append,List.length_flatMap]
    simp only [rs, List.length_ofFn]
    have hh : (List.ofFn t.2).map (fun r => (records r).length) = List.replicate N slots := by
      rw [List.map_ofFn]
      have he : (fun r => (records r).length) ∘ t.2 = (fun _ : Fin N => slots) := by
        funext i; simp [records,slots]
      rw [he]; exact List.ofFn_const _ _
    rw [hh,List.sum_replicate]
    rfl
  have hsort := TraceBitonic.bitonic_correct key levels (raw t) (by rw [hlenRaw]; exact Nat.le_pow_clog (by decide : 1 < 2) _)
  have hreplay := (TraceAccess.memory_replay (raw t) (sorted t) (padded-(raw t).length) hsort.1 hwidth.2 hsort.2).mp hmem
  change TraceReplay.Replay TraceAccess.addr TraceAccess.before TraceAccess.after (fun _ => 0) ((raw t).filter present) at hreplay
  rw [hraw,TraceBridge.replay_append] at hreplay
  have hiMem := TraceBridge.init_sound rs ps (fun _ => 0) [] hinitMatch hreplay.1
  have hstepRows : List.Forall₂ (fun r es => ((records r).filter present).map TraceAccess.eventOf = es ∧
      ∀ a ∈ (records r).filter present, writes a = false → before a = after a) rows (ss.map TraceBridge.stepEvents) := by
    rw [List.forall₂_map_right_iff]
    apply hrep.imp
    intro r s hs
    refine TraceBridge.row_events (fun j : Fin slots => record r j.val) (TraceBridge.stepEvents s) hs.2.2.2.2.2.1 ?_
    intro j
    have hj := hs.2.2.2.2.2.2 j
    unfold TraceBridge.recordMatches
    cases hopt : (TraceBridge.stepEvents s)[j.val]? with
    | none => simpa only [hopt] using hj
    | some e =>
      rcases e with ⟨address,old,wr⟩
      simpa only [hopt,present,addr,before,writes,after,TraceAccess.present,TraceAccess.addr,TraceAccess.before,TraceAccess.writes,TraceAccess.after] using hj
  have hmapped := TraceBridge.rows_flat records rows (ss.map TraceBridge.stepEvents) hstepRows
  have bodyMap : body.map TraceAccess.eventOf = ss.flatMap TraceBridge.stepEvents := by
    exact hmapped.1
  have hmemInit := TraceAccess.record_good_fold (fun _ => 0) rs hreadInit hreplay.1
  have hiMem' : initialMemoryAndEvents input =
      ((rs.map TraceAccess.eventOf).foldl writeEvent (fun _ => 0), rs.map TraceAccess.eventOf) := by
    exact hiMem
  have hreadBody : ∀ a ∈ body, writes a = false → before a = after a := hmapped.2
  have hbReplay := hreplay.2
  rw [hmemInit] at hbReplay
  have hg := (TraceAccess.record_good _ body hreadBody).mp hbReplay
  rw [bodyMap] at hg
  have hcount : initCount + (ss.flatMap TraceBridge.stepEvents).length ≤ N := by
    have h := hwidth.1
    rw [hraw,List.length_append] at h
    rw [← bodyMap,List.length_map]
    simpa [rs,initRows,Nat.min_eq_right hi.1] using h
  let result : Execution := (TraceBridge.lastExit initialConfig ss,
    (ss.flatMap TraceBridge.stepEvents).foldl writeEvent (initialMemoryAndEvents input).1,
    initCount + (ss.flatMap TraceBridge.stepEvents).length, ss)
  have hexec : execute initialConfig input (traceChoices t) = some result := by
    have he := TraceBridge.execute_sound N runInstruction initialConfig (initialMemoryAndEvents input).1 initCount [] ss hvalid
      (by rw [hiMem']; exact hg) hcount
    change (if initCount ≤ N then (traceChoices t).foldl (TraceBridge.execStep N runInstruction) (some (initialConfig,(initialMemoryAndEvents input).1,initCount,[])) else none) = _
    rw [if_pos hi.1]
    change (rows.map rowChoice).foldl _ _ = _
    rw [← hchoice]
    rw [List.nil_append] at he
    exact he
  have hexit : result.1 = traceExit initialConfig t := by
    change TraceBridge.lastExit initialConfig ss = _
    rw [hlast]
    change rows.getLast?.elim initialConfig ext = (match rows.getLast? with | none => initialConfig | some r => ext r)
    cases rows.getLast? <;> rfl
  have hfinal := TraceAccess.final_memory (raw t) (sorted t) (padded-(raw t).length) hsort.1 hwidth.2 hsort.2
  change TraceAccess.traceMemory (sorted t) = ((raw t).filter present).foldl (TraceReplay.newMemory TraceAccess.addr TraceAccess.after) (fun _ => 0) at hfinal
  rw [hraw,List.foldl_append,hmemInit,TraceAccess.record_good_fold _ body hreadBody hbReplay,bodyMap] at hfinal
  have hresultMem : result.2.1 = traceMemory (sorted t) := by
    change (ss.flatMap TraceBridge.stepEvents).foldl writeEvent (initialMemoryAndEvents input).1 = _
    rw [hiMem']
    exact hfinal.symm
  refine ⟨result,hexec,by rw [hexit]; exact haccept,by rw [hexit,hresultMem]; exact hout,?_⟩
  change (initialMemoryAndEvents input).2.length = initRows ∧ _ 
  refine ⟨by rw [hiMem']; simp [rs],?_,hpad,hwidth,?_,hrep.length_eq,?_⟩
  · rw [hiMem']
    intro pair hp
    -- prove initialization zip matches same record
    obtain ⟨a,e⟩ := pair
    have hsame := TraceForward.zip_map_eq TraceAccess.eventOf rs
    have hw := (TraceBridge.init_all_present rs ps hinitMatch).2 a (List.of_mem_zip hp).1
    have hpresent : present a = true := by
      have hm : a ∈ rs.filter present := by rw [hpres]; exact (List.of_mem_zip hp).1
      exact (List.mem_filter.mp hm).2
    have he : e = TraceAccess.eventOf a := hsame (a,e) hp
    subst e
    change TraceAccess.present a = true ∧ TraceAccess.writes a = true ∧ _
    simp [TraceAccess.eventOf,hw,show TraceAccess.present a = true from hpresent]
    exact ⟨rfl,rfl,rfl⟩
  · rw [hraw,List.length_append]
    change rs.length + body.length = initCount + (ss.flatMap TraceBridge.stepEvents).length
    rw [← bodyMap,List.length_map]
    simp [rs,initRows,Nat.min_eq_right hi.1]
  · intro pair hp
    have hh := List.forall₂_zip hrep hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.1,hh.2.2.2.2.2⟩

def traceForwardExitTarget : Prop :=
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let sorted (t : Trace) := List.ofFn (bitonic levels (raw t))
        let checks (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (t : Trace) : Prop :=
          initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧
            widthOK (List.filter present (raw t)) ∧ sortedMemoryOK (sorted t) ∧
            initialStateOK initialConfig t = true ∧ accepted (traceExit initialConfig t) = true ∧
            outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (sorted t)) = true
        ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          ∀ t : Trace, checks initialConfig input prescribedOutput t →
          ∃ result, execute initialConfig input (traceChoices t) = Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true ∧
            result.1 = traceExit initialConfig t ∧ represents input t result

theorem traceSemanticForwardExit : traceForwardExitTarget := by
  unfold traceForwardExitTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr w N hN Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents sorted checks initialConfig input prescribedOutput t h
  obtain ⟨hi,hpad,hsteps,hwidth,hmem,hfirst,haccept,hout⟩ := h
  let rows := decode t
  let ent : Row → Configuration := fun r => (stateIn r,signIn r)
  let ext : Row → Configuration := fun r => (stateOut r,signOut r)
  let extra : Row → List Event → Prop := fun r es => (guesses r = false → guess r = 0) ∧ rowHasEvents r es
  have hplen : (List.ofFn t.2) = rows ++ List.replicate (N-rows.length) 0 := by
    simpa only [List.length_ofFn,rows,decode] using TraceList.padding_decomp active (List.ofFn t.2) hpad.1 hpad.2
  have hstart : ∀ r, rows.head? = some r → ent r = initialConfig := by
    intro r hr
    have hh : (List.ofFn t.2).head? = some r := by
      rw [hplen,List.head?_append,hr]; rfl
    have hp : active r = true := (List.mem_filter.mp (show r ∈ decode t from List.mem_of_head? hr)).2
    change (match (List.ofFn t.2).head? with | none => true | some a => !(active a) || (stateIn a == initialConfig.1 && signIn a == initialConfig.2)) = true at hfirst
    rw [hh] at hfirst
    have hpair : stateIn r = initialConfig.1 ∧ signIn r = initialConfig.2 := by simpa [hp] using hfirst
    exact Prod.ext hpair.1 hpair.2
  have hlinks : ∀ p ∈ rows.zip rows.tail, ext p.1 = ent p.2 := by
    intro p hp
    exact Prod.ext (hsteps.2 p hp).1 (hsteps.2 p hp).2
  have hlocal : ∀ p ∈ rows.zipIdx, clockIn p.1 = BitVec.ofNat w p.2 ∧
      ∃ es, extra p.1 es ∧ ∀ rd, TraceRun.Good rd es →
        runInstruction (ent p.1) (clockIn p.1) (rowChoice p.1) rd = some (ext p.1,es) := by
    intro p hp
    obtain ⟨hc,hg,es,hev,hr⟩ := hsteps.1 p hp
    refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by rw [← hc]; exact (clockIn p.1).isLt)],es,⟨hg,hev⟩,?_⟩
    let assign : Configuration → Word → Word → List Word → Assignment → Configuration :=
      fun entry clock instruction replies a =>
        (registerState (fun r => (evalAt entry clock instruction replies (a.1 r)).1),
          (evalAt entry clock instruction replies a.2).2)
    have hre : ∀ entry clock choice rd, runInstruction entry clock choice rd =
      TraceRun.runFull slots choice (evalAt entry clock) (assign entry clock) (halted entry) (pc entry) rd processor := by
      intro entry clock choice rd
      dsimp only [runInstruction, TraceRun.runFull, TraceRun.run, assign]
      congr 1
      apply congrArg (fun f => WType.elim (List Word → List Event → Bool → Option (Configuration × List Event)) f processor [] [(pc entry,rd [] (pc entry),none)] false)
      funext node replies events usedGuess
      rcases node with ⟨a,b⟩
      rcases a with (a|a)
      · rfl
      · rcases a with (a|a)
        · rfl
        · rcases a with (a|a)
          · rfl
          · cases a <;> rfl
    have hOK := TraceBridge.runFull_OK slots (by dsimp [slots]; omega) evalAt assign halted pc processor
      (ent p.1) (clockIn p.1) (rowChoice p.1) (fun earlier _ => before (record p.1 earlier.length)) (ext p.1) es
    have hr' : TraceRun.runFull slots (rowChoice p.1) (evalAt (ent p.1) (clockIn p.1))
        (assign (ent p.1) (clockIn p.1)) (halted (ent p.1)) (pc (ent p.1))
        (fun earlier _ => before (record p.1 earlier.length)) processor = some (ext p.1,es) :=
      (hre (ent p.1) (clockIn p.1) (rowChoice p.1) _).symm.trans hr
    intro rd hg
    exact (hre (ent p.1) (clockIn p.1) (rowChoice p.1) rd).trans ((hOK hr').2.2.2 rd hg)
  obtain ⟨ss,hrep,hvalid,hchoice,hlast⟩ := TraceForward.assemble_steps runInstruction ent ext rowChoice clockIn extra rows initialConfig 0 hstart hlinks hlocal
  let rs := List.ofFn t.1
  let ps := initWrites input
  let body := (rows.flatMap records).filter present
  have hinitlen : rs.length = ps.length := by
    simp [rs,ps,initWrites,initRows,Nat.min_eq_right hi.1,initCount]
  have hinitMatch : List.Forall₂ TraceBridge.initMatch rs ps := by
    apply List.forall₂_iff_zip.mpr
    exact ⟨hinitlen,fun hp => hi.2 _ hp⟩
  have hpres : rs.filter present = rs := (TraceBridge.init_all_present rs ps hinitMatch).1
  have hreadInit : ∀ a ∈ rs, writes a = false → before a = after a := by
    intro a ha hf
    have ht := (TraceBridge.init_all_present rs ps hinitMatch).2 a ha
    change TraceAccess.writes a = false at hf
    rw [ht] at hf
    contradiction
  have hraw : (raw t).filter present = rs ++ body := by
    change (rs ++ (List.ofFn t.2).flatMap records).filter present = _
    change (rs ++ (List.ofFn t.2).flatMap records).filter TraceAccess.present = _
    rw [List.filter_append,show rs.filter TraceAccess.present = rs from hpres,TraceBridge.inactive_records records (List.ofFn t.2) active]
    · rfl
    · intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      simp [records, record, present, TraceAccess.present, BitVec.getLsbD_zero]
      all_goals exact BitVec.getLsbD_zero
    · exact hpad.1
  have hlenRaw : (raw t).length = initRows + N*slots := by
    change (rs ++ (List.ofFn t.2).flatMap records).length = _
    rw [List.length_append,List.length_flatMap]
    simp only [rs, List.length_ofFn]
    have hh : (List.ofFn t.2).map (fun r => (records r).length) = List.replicate N slots := by
      rw [List.map_ofFn]
      have he : (fun r => (records r).length) ∘ t.2 = (fun _ : Fin N => slots) := by
        funext i; simp [records,slots]
      rw [he]; exact List.ofFn_const _ _
    rw [hh,List.sum_replicate]
    rfl
  have hsort := TraceBitonic.bitonic_correct key levels (raw t) (by rw [hlenRaw]; exact Nat.le_pow_clog (by decide : 1 < 2) _)
  have hreplay := (TraceAccess.memory_replay (raw t) (sorted t) (padded-(raw t).length) hsort.1 hwidth.2 hsort.2).mp hmem
  change TraceReplay.Replay TraceAccess.addr TraceAccess.before TraceAccess.after (fun _ => 0) ((raw t).filter present) at hreplay
  rw [hraw,TraceBridge.replay_append] at hreplay
  have hiMem := TraceBridge.init_sound rs ps (fun _ => 0) [] hinitMatch hreplay.1
  have hstepRows : List.Forall₂ (fun r es => ((records r).filter present).map TraceAccess.eventOf = es ∧
      ∀ a ∈ (records r).filter present, writes a = false → before a = after a) rows (ss.map TraceBridge.stepEvents) := by
    rw [List.forall₂_map_right_iff]
    apply hrep.imp
    intro r s hs
    refine TraceBridge.row_events (fun j : Fin slots => record r j.val) (TraceBridge.stepEvents s) hs.2.2.2.2.2.1 ?_
    intro j
    have hj := hs.2.2.2.2.2.2 j
    unfold TraceBridge.recordMatches
    cases hopt : (TraceBridge.stepEvents s)[j.val]? with
    | none => simpa only [hopt] using hj
    | some e =>
      rcases e with ⟨address,old,wr⟩
      simpa only [hopt,present,addr,before,writes,after,TraceAccess.present,TraceAccess.addr,TraceAccess.before,TraceAccess.writes,TraceAccess.after] using hj
  have hmapped := TraceBridge.rows_flat records rows (ss.map TraceBridge.stepEvents) hstepRows
  have bodyMap : body.map TraceAccess.eventOf = ss.flatMap TraceBridge.stepEvents := by
    exact hmapped.1
  have hmemInit := TraceAccess.record_good_fold (fun _ => 0) rs hreadInit hreplay.1
  have hiMem' : initialMemoryAndEvents input =
      ((rs.map TraceAccess.eventOf).foldl writeEvent (fun _ => 0), rs.map TraceAccess.eventOf) := by
    exact hiMem
  have hreadBody : ∀ a ∈ body, writes a = false → before a = after a := hmapped.2
  have hbReplay := hreplay.2
  rw [hmemInit] at hbReplay
  have hg := (TraceAccess.record_good _ body hreadBody).mp hbReplay
  rw [bodyMap] at hg
  have hcount : initCount + (ss.flatMap TraceBridge.stepEvents).length ≤ N := by
    have h := hwidth.1
    rw [hraw,List.length_append] at h
    rw [← bodyMap,List.length_map]
    simpa [rs,initRows,Nat.min_eq_right hi.1] using h
  let result : Execution := (TraceBridge.lastExit initialConfig ss,
    (ss.flatMap TraceBridge.stepEvents).foldl writeEvent (initialMemoryAndEvents input).1,
    initCount + (ss.flatMap TraceBridge.stepEvents).length, ss)
  have hexec : execute initialConfig input (traceChoices t) = some result := by
    have he := TraceBridge.execute_sound N runInstruction initialConfig (initialMemoryAndEvents input).1 initCount [] ss hvalid
      (by rw [hiMem']; exact hg) hcount
    change (if initCount ≤ N then (traceChoices t).foldl (TraceBridge.execStep N runInstruction) (some (initialConfig,(initialMemoryAndEvents input).1,initCount,[])) else none) = _
    rw [if_pos hi.1]
    change (rows.map rowChoice).foldl _ _ = _
    rw [← hchoice]
    rw [List.nil_append] at he
    exact he
  have hexit : result.1 = traceExit initialConfig t := by
    change TraceBridge.lastExit initialConfig ss = _
    rw [hlast]
    change rows.getLast?.elim initialConfig ext = (match rows.getLast? with | none => initialConfig | some r => ext r)
    cases rows.getLast? <;> rfl
  have hfinal := TraceAccess.final_memory (raw t) (sorted t) (padded-(raw t).length) hsort.1 hwidth.2 hsort.2
  change TraceAccess.traceMemory (sorted t) = ((raw t).filter present).foldl (TraceReplay.newMemory TraceAccess.addr TraceAccess.after) (fun _ => 0) at hfinal
  rw [hraw,List.foldl_append,hmemInit,TraceAccess.record_good_fold _ body hreadBody hbReplay,bodyMap] at hfinal
  have hresultMem : result.2.1 = traceMemory (sorted t) := by
    change (ss.flatMap TraceBridge.stepEvents).foldl writeEvent (initialMemoryAndEvents input).1 = _
    rw [hiMem']
    exact hfinal.symm
  refine ⟨result,hexec,by rw [hexit]; exact haccept,by rw [hexit,hresultMem]; exact hout,hexit,?_⟩
  change (initialMemoryAndEvents input).2.length = initRows ∧ _ 
  refine ⟨by rw [hiMem']; simp [rs],?_,hpad,hwidth,?_,hrep.length_eq,?_⟩
  · rw [hiMem']
    intro pair hp
    -- prove initialization zip matches same record
    obtain ⟨a,e⟩ := pair
    have hsame := TraceForward.zip_map_eq TraceAccess.eventOf rs
    have hw := (TraceBridge.init_all_present rs ps hinitMatch).2 a (List.of_mem_zip hp).1
    have hpresent : present a = true := by
      have hm : a ∈ rs.filter present := by rw [hpres]; exact (List.of_mem_zip hp).1
      exact (List.mem_filter.mp hm).2
    have he : e = TraceAccess.eventOf a := hsame (a,e) hp
    subst e
    change TraceAccess.present a = true ∧ TraceAccess.writes a = true ∧ _
    simp [TraceAccess.eventOf,hw,show TraceAccess.present a = true from hpresent]
    exact ⟨rfl,rfl,rfl⟩
  · rw [hraw,List.length_append]
    change rs.length + body.length = initCount + (ss.flatMap TraceBridge.stepEvents).length
    rw [← bodyMap,List.length_map]
    simp [rs,initRows,Nat.min_eq_right hi.1]
  · intro pair hp
    have hh := List.forall₂_zip hrep hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.1,hh.2.2.2.2.2⟩

namespace TraceReverse
open TraceAccess TraceBridge
abbrev Row (w regs slots : Nat) := SignedTraceLocalCompiler.Row w regs slots
abbrev Config (w regs : Nat) := SignedTracePaths.Configuration w regs
abbrev Step (w regs : Nat) := TraceBridge.Step w (Config w regs)
abbrev Runner (w regs : Nat) := TraceBridge.Runner w (Config w regs)
abbrev Execution (w regs : Nat) := TraceBridge.Execution w (Config w regs)
def active {w regs slots : Nat} (r : Row w regs slots) := r.getLsbD 0
def guesses {w regs slots : Nat} (r : Row w regs slots) := r.getLsbD 1
def guess {w regs slots : Nat} (r : Row w regs slots) := r.extractLsb' 2 w
def clockIn {w regs slots : Nat} (r : Row w regs slots) := r.extractLsb' (4+w) w
def entry {w regs slots : Nat} (r : Row w regs slots) : Config w regs :=
  SignedTraceLocalCompiler.entry (w:=w) (regs:=regs) (slots:=slots) r
def exit {w regs slots : Nat} (r : Row w regs slots) : Config w regs :=
  SignedTraceLocalCompiler.exit (w:=w) (regs:=regs) (slots:=slots) r
def record {w regs slots : Nat} (r : Row w regs slots) (j : Nat) : Access w :=
  SignedTraceLocalCompiler.record (w:=w) (regs:=regs) (slots:=slots) r j
def records {w regs slots : Nat} (r : Row w regs slots) :=
  List.ofFn (fun j : Fin slots => record (w:=w) (regs:=regs) (slots:=slots) r j.val)
def choice {w regs slots : Nat} (r : Row w regs slots) : Option (BitVec w) :=
  SignedTraceLocalCompiler.rowChoice (w:=w) (regs:=regs) (slots:=slots) r
def rowHasEvents {w regs slots : Nat} (r : Row w regs slots) (es : List (Event w)) : Prop :=
  es.length ≤ slots ∧ ∀ j : Fin slots, recordMatches (record (w:=w) (regs:=regs) (slots:=slots) r j.val) es[j.val]?
def rowMatch {w regs slots : Nat} (r : Row w regs slots) (s : Step w regs) : Prop :=
  entry (w:=w) (regs:=regs) (slots:=slots) r = s.1 ∧
  exit (w:=w) (regs:=regs) (slots:=slots) r = s.2.2.2.1 ∧
  choice (w:=w) (regs:=regs) (slots:=slots) r = s.2.1 ∧
  (guesses (w:=w) (regs:=regs) (slots:=slots) r = false → guess (w:=w) (regs:=regs) (slots:=slots) r = 0) ∧
  clockIn (w:=w) (regs:=regs) (slots:=slots) r = s.2.2.1 ∧
  rowHasEvents (w:=w) (regs:=regs) (slots:=slots) r s.2.2.2.2

def packStep {w regs slots : Nat} (stamp : Nat) (s : Step w regs) : Row w regs slots :=
  TracePack.packRow w ((regs+1)*w) slots true s.2.1.isSome (s.2.1.getD 0)
    s.1.2 s.2.2.2.1.2 s.2.2.1 s.1.1 s.2.2.2.1.1
    (packSlot stamp (stepEvents s))

theorem packStep_spec {w regs slots : Nat} (stamp : Nat) (s : Step w regs)
    (h : (stepEvents s).length ≤ slots) :
    active (w:=w) (regs:=regs) (slots:=slots) (packStep stamp s) = true ∧
    rowMatch (w:=w) (regs:=regs) (slots:=slots) (packStep stamp s) s ∧
    records (w:=w) (regs:=regs) (slots:=slots) (packStep stamp s) =
      List.ofFn (fun j : Fin slots => packSlot stamp (stepEvents s) j.val) := by
  obtain ⟨ha,hg,hguess,hsin,hsout,hc,he,hx,hr⟩ :=
    TracePack.packRow_spec w ((regs+1)*w) slots true s.2.1.isSome (s.2.1.getD 0)
      s.1.2 s.2.2.2.1.2 s.2.2.1 s.1.1 s.2.2.2.1.1 (packSlot stamp (stepEvents s))
  refine ⟨ha,⟨?_,?_,?_,?_,hc,⟨h,?_⟩⟩,?_⟩
  · exact Prod.ext he hsin
  · exact Prod.ext hx hsout
  · change (if (packStep (slots:=slots) stamp s).getLsbD 1 then some
      ((packStep (slots:=slots) stamp s).extractLsb' 2 w) else none) = _
    unfold packStep
    rw [hg,hguess]
    cases s.2.1 <;> rfl
  · intro hh
    change (packStep (slots:=slots) stamp s).getLsbD 1 = false at hh
    unfold packStep at hh
    rw [hg] at hh
    change (packStep (slots:=slots) stamp s).extractLsb' 2 w = 0
    unfold packStep
    rw [hguess]
    cases hcs : s.2.1 <;> simp_all
  · intro j
    change recordMatches ((packStep (slots:=slots) stamp s).extractLsb'
      (4+2*w+2*((regs+1)*w)+j.val*(2+4*w)) (2+4*w)) _
    unfold packStep
    rw [hr j]
    exact packSlot_matches _ _ _
  · unfold records
    congr 1
    funext j
    exact hr j

def packSteps {w regs slots : Nat} : Nat → List (Step w regs) → List (Row w regs slots)
  | _, [] => []
  | k,s::ss => packStep k s :: packSteps (k+(stepEvents s).length) ss

theorem packSteps_spec {w regs slots : Nat} (stamp : Nat) (ss : List (Step w regs))
    (h : ∀ s ∈ ss, (stepEvents s).length ≤ slots) :
    (packSteps (slots:=slots) stamp ss).length = ss.length ∧
    (∀ r ∈ packSteps (slots:=slots) stamp ss, active (w:=w) (regs:=regs) (slots:=slots) r = true) ∧
    List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) (packSteps stamp ss) ss ∧
    (((packSteps (slots:=slots) stamp ss).flatMap (records (w:=w) (regs:=regs) (slots:=slots))).filter present) =
       packEvents stamp (ss.flatMap stepEvents) := by
  induction ss generalizing stamp with
  | nil => simp [packSteps,packEvents]
  | cons s ss ih =>
    have hs := h s (by simp)
    obtain ⟨ha,hm,hr⟩ := packStep_spec (slots:=slots) stamp s hs
    obtain ⟨hl,hact,hmatch,hflat⟩ := ih (stamp+(stepEvents s).length) (fun z hz => h z (by simp [hz]))
    refine ⟨by simp [packSteps,hl],?_,.cons hm hmatch,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ha
      · exact hact r hr
    · simp only [packSteps,List.flatMap_cons,List.filter_append,hr,packSlots_filter stamp _ hs,hflat]
      rw [packEvents_append]

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

def sameRecord {w : Nat} (a b : Access w) : Prop :=
  present a = present b ∧
    (present a = false → a = b) ∧
    (present a = true → (time a).toNat = (time b).toNat → a = b)

theorem recordMatches_same {w : Nat} (a b : Access w) (e : Option (Event w))
    (ha : recordMatches a e) (hb : recordMatches b e) : sameRecord a b := by
  cases e with
  | none =>
    change a = 0 at ha
    change b = 0 at hb
    subst a; subst b
    simp [sameRecord]
  | some event =>
    rcases event with ⟨address,old,written⟩
    obtain ⟨hpa,haa,hba,hwa,hfa⟩ := ha
    obtain ⟨hpb,hab,hbb,hwb,hfb⟩ := hb
    refine ⟨hpa.trans hpb.symm, by simp [hpa],?_⟩
    intro _ ht
    exact TracePack.access_ext w (hpa.trans hpb.symm) (hwa.trans hwb.symm)
      (haa.trans hab.symm) (BitVec.toNat_inj.mp ht) (hba.trans hbb.symm) (hfa.trans hfb.symm)

theorem rowMatch_records_same {w regs slots : Nat} (a b : Row w regs slots) (s : Step w regs)
    (ha : rowMatch (w:=w) (regs:=regs) (slots:=slots) a s)
    (hb : rowMatch (w:=w) (regs:=regs) (slots:=slots) b s) :
    List.Forall₂ sameRecord (records (w:=w) (regs:=regs) (slots:=slots) a)
      (records (w:=w) (regs:=regs) (slots:=slots) b) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [records]
  · intro i hi hj
    have h : i < slots := by simpa [records] using hi
    simp only [records,List.get_eq_getElem,List.getElem_ofFn]
    exact recordMatches_same _ _ _ (ha.2.2.2.2.2.2 ⟨i,h⟩) (hb.2.2.2.2.2.2 ⟨i,h⟩)

theorem choice_fields {w regs slots : Nat} (a b : Row w regs slots)
    (hc : choice (w:=w) (regs:=regs) (slots:=slots) a = choice (w:=w) (regs:=regs) (slots:=slots) b)
    (ha : guesses (w:=w) (regs:=regs) (slots:=slots) a = false →
      guess (w:=w) (regs:=regs) (slots:=slots) a = 0)
    (hb : guesses (w:=w) (regs:=regs) (slots:=slots) b = false →
      guess (w:=w) (regs:=regs) (slots:=slots) b = 0) :
    a.getLsbD 1 = b.getLsbD 1 ∧ a.extractLsb' 2 w = b.extractLsb' 2 w := by
  cases hga : a.getLsbD 1 <;> cases hgb : b.getLsbD 1 <;>
    simp [choice,SignedTraceLocalCompiler.rowChoice,guesses,guess,hga,hgb] at hc ha hb ⊢
  all_goals first | exact ha.trans hb.symm | exact hc

theorem rowMatch_eq {w regs slots : Nat} (a b : Row w regs slots) (s : Step w regs)
    (ha : rowMatch (w:=w) (regs:=regs) (slots:=slots) a s)
    (hb : rowMatch (w:=w) (regs:=regs) (slots:=slots) b s)
    (haa : active (w:=w) (regs:=regs) (slots:=slots) a = true)
    (hab : active (w:=w) (regs:=regs) (slots:=slots) b = true)
    (hr : records (w:=w) (regs:=regs) (slots:=slots) a =
      records (w:=w) (regs:=regs) (slots:=slots) b) : a = b := by
  obtain ⟨hentry,hexit,hchoice,hguess,hclock,hevents⟩ := ha
  obtain ⟨hentry',hexit',hchoice',hguess',hclock',hevents'⟩ := hb
  obtain ⟨hg,hv⟩ := choice_fields a b (hchoice.trans hchoice'.symm) hguess hguess'
  apply TracePack.row_ext w ((regs+1)*w) slots (haa.trans hab.symm) hg hv
    (congrArg Prod.snd (hentry.trans hentry'.symm)) (congrArg Prod.snd (hexit.trans hexit'.symm))
    (hclock.trans hclock'.symm) (congrArg Prod.fst (hentry.trans hentry'.symm))
    (congrArg Prod.fst (hexit.trans hexit'.symm))
  intro j
  have h := congrArg (fun l : List (Access w) => l[j.val]?) hr
  simpa [records,record,SignedTraceLocalCompiler.record,List.getElem?_ofFn,j.isLt] using h

theorem rows_sameRecords {w regs slots : Nat} (as bs : List (Row w regs slots)) (ss : List (Step w regs))
    (ha : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) as ss)
    (hb : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) bs ss) :
    List.Forall₂ sameRecord
      (as.flatMap (records (w:=w) (regs:=regs) (slots:=slots)))
      (bs.flatMap (records (w:=w) (regs:=regs) (slots:=slots))) := by
  induction ha generalizing bs with
  | nil => cases hb; exact .nil
  | @cons a s as ss hma htail ih =>
    cases hb with
    | @cons b _ bs _ hmb htb =>
      simp only [List.flatMap_cons]
      exact List.rel_append (rowMatch_records_same a b s hma hmb) (ih _ htb)

theorem rowsMatch_eq {w regs slots : Nat} (as bs : List (Row w regs slots)) (ss : List (Step w regs))
    (ha : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) as ss)
    (hb : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) bs ss)
    (haa : ∀ r ∈ as, active (w:=w) (regs:=regs) (slots:=slots) r = true)
    (hab : ∀ r ∈ bs, active (w:=w) (regs:=regs) (slots:=slots) r = true)
    (hr : as.flatMap (records (w:=w) (regs:=regs) (slots:=slots)) =
      bs.flatMap (records (w:=w) (regs:=regs) (slots:=slots))) : as = bs := by
  induction ha generalizing bs with
  | nil => cases hb; rfl
  | @cons a s as ss hma htail ih =>
    cases hb with
    | @cons b _ bs _ hmb htb =>
      simp only [List.flatMap_cons] at hr
      have hlen : (records (w:=w) (regs:=regs) (slots:=slots) a).length =
          (records (w:=w) (regs:=regs) (slots:=slots) b).length := by simp [records]
      obtain ⟨he,ht⟩ := List.append_inj hr hlen
      have hrow := rowMatch_eq a b s hma hmb (haa _ (by simp)) (hab _ (by simp)) he
      rw [hrow,ih _ htb (fun r hr => haa r (by simp [hr])) (fun r hr => hab r (by simp [hr])) ht]

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

def localStep {w regs slots : Nat} (run : Runner w regs) (r : Row w regs slots) (i : Nat) : Prop :=
  (clockIn (w:=w) (regs:=regs) (slots:=slots) r).toNat = i ∧
  (guesses (w:=w) (regs:=regs) (slots:=slots) r = false → guess (w:=w) (regs:=regs) (slots:=slots) r = 0) ∧
  ∃ es, rowHasEvents (w:=w) (regs:=regs) (slots:=slots) r es ∧
    run (entry (w:=w) (regs:=regs) (slots:=slots) r)
      (clockIn (w:=w) (regs:=regs) (slots:=slots) r)
      (choice (w:=w) (regs:=regs) (slots:=slots) r)
      (fun earlier _ => before (record (w:=w) (regs:=regs) (slots:=slots) r earlier.length)) =
    some (exit (w:=w) (regs:=regs) (slots:=slots) r,es)

theorem rowHasEvents_good {w regs slots : Nat} (r : Row w regs slots) (es : List (Event w))
    (h : rowHasEvents (w:=w) (regs:=regs) (slots:=slots) r es) :
    TraceRun.Good (fun earlier _ => before (record (w:=w) (regs:=regs) (slots:=slots) r earlier.length)) es := by
  intro i hi
  have hj : i < slots := by have := h.1; omega
  have hmatch := h.2 ⟨i,hj⟩
  rw [List.getElem?_eq_getElem hi] at hmatch
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  exact hmatch.2.2.1

theorem rowMatch_local {w regs slots : Nat} (run : Runner w regs)
    (r : Row w regs slots) (s : Step w regs) (i : Nat)
    (hr : rowMatch (w:=w) (regs:=regs) (slots:=slots) r s) (hi : i < 2^w)
    (hc : s.2.2.1 = BitVec.ofNat w i)
    (hs : ∀ readOld, TraceRun.Good readOld (stepEvents s) →
      run s.1 s.2.2.1 (stepChoice s) readOld = some (s.2.2.2.1,stepEvents s)) :
    localStep (slots:=slots) run r i := by
  obtain ⟨he,hx,hch,hg,hclk,hm⟩ := hr
  refine ⟨?_,hg,stepEvents s,hm,?_⟩
  · rw [hclk,hc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  · rw [he,hx,hch,hclk]
    exact hs _ (rowHasEvents_good r _ hm)

theorem rows_valid {w regs slots : Nat} (run : Runner w regs)
    (entry0 : Config w regs) (start : Nat) (rs : List (Row w regs slots)) (ss : List (Step w regs))
    (hm : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) rs ss)
    (hv : validFrom run entry0 start ss) (hb : start+ss.length ≤ 2^w) :
    (∀ p ∈ rs.zipIdx start, localStep (slots:=slots) run p.1 p.2) ∧
    (∀ p ∈ rs.zip rs.tail, exit (w:=w) (regs:=regs) (slots:=slots) p.1 =
       entry (w:=w) (regs:=regs) (slots:=slots) p.2) ∧
    (∀ r, rs.head? = some r → entry (w:=w) (regs:=regs) (slots:=slots) r = entry0) ∧
    (rs.getLast?.elim entry0 (exit (w:=w) (regs:=regs) (slots:=slots))) = lastExit entry0 ss := by
  induction hm generalizing entry0 start with
  | nil => simp [lastExit]
  | @cons r s rs ss hm ht ih =>
    obtain ⟨he,hc,hr,hv'⟩ := hv
    obtain ⟨hl,hlk,hh,hx⟩ := ih s.2.2.2.1 (start+1) hv' (by simp at hb; omega)
    have hm' : rowMatch (w:=w) (regs:=regs) (slots:=slots) r s := hm
    have hr0 := rowMatch_local run r s start hm (by simp at hb; omega) hc (by
      intro rd hd; rw [he]; exact hr rd hd)
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      rw [List.zipIdx_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hr0
      · exact hl p hp
    · cases rs with
      | nil => simp
      | cons r' rs =>
        intro p hp
        simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hm'.2.1.trans (hh _ rfl).symm
        · exact hlk p hp
    · intro a ha
      have h : a = r := by simpa using ha.symm
      subst a
      exact hm'.1.trans he
    · rw [lastExit_cons]
      cases rs with
      | nil =>
        have hs : ss = [] := by cases ht; rfl
        subst ss
        exact hm'.2.1
      | cons r' rs =>
        cases hL : (r'::rs).getLast? with
        | none => simp at hL
        | some r => simpa [hL] using hx

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

def paddingOK {w regs slots : Nat} (rs : List (Row w regs slots)) : Prop :=
  (∀ r ∈ rs, active (w:=w) (regs:=regs) (slots:=slots) r = false → r = 0) ∧
  ∀ p ∈ rs.zip rs.tail, active (w:=w) (regs:=regs) (slots:=slots) p.1 = false →
    active (w:=w) (regs:=regs) (slots:=slots) p.2 = false

def widthOK {w : Nat} (N : Nat) (as : List (Access w)) :=
  as.length ≤ N ∧ TraceList.Stamped (fun a => (time a).toNat) 0 as

def raw {w regs slots : Nat} (as : List (Access w)) (rs : List (Row w regs slots)) :=
  as ++ rs.flatMap (records (w:=w) (regs:=regs) (slots:=slots))

def decoded {w regs slots : Nat} (rs : List (Row w regs slots)) :=
  rs.filter (active (w:=w) (regs:=regs) (slots:=slots))

def initialMatches {w : Nat} (a : Access w) (e : Event w) : Prop :=
  present a = true ∧ writes a = true ∧ addr a = e.1 ∧ before a = e.2.1 ∧ after a = e.2.2.getD e.2.1

def represents {w regs slots : Nat} (N : Nat) (initEvents : List (Event w))
    (as : List (Access w)) (rs : List (Row w regs slots)) (result : Execution w regs) : Prop :=
  List.Forall₂ initialMatches as initEvents ∧ paddingOK (w:=w) (regs:=regs) (slots:=slots) rs ∧
  widthOK N ((raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present) ∧
  ((raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present).length = result.2.2.1 ∧
  List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots))
    (decoded (w:=w) (regs:=regs) (slots:=slots) rs) result.2.2.2

theorem padded_pack {w regs slots N : Nat} (stamp : Nat) (ss : List (Step w regs))
    (h : ∀ s ∈ ss, (stepEvents s).length ≤ slots) (hlen : ss.length ≤ N) :
    let rows := packSteps (slots:=slots) stamp ss
    let rs := rows ++ List.replicate (N-ss.length) (0 : Row w regs slots)
    rs.length = N ∧ paddingOK (w:=w) (regs:=regs) (slots:=slots) rs ∧
    decoded (w:=w) (regs:=regs) (slots:=slots) rs = rows ∧
    List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) rows ss ∧
    ((rs.flatMap (records (w:=w) (regs:=regs) (slots:=slots))).filter present) =
      packEvents stamp (ss.flatMap stepEvents) := by
  obtain ⟨hl,ha,hm,hf⟩ := packSteps_spec (slots:=slots) stamp ss h
  let rows := packSteps (slots:=slots) stamp ss
  let rs := rows ++ List.replicate (N-ss.length) (0 : Row w regs slots)
  have hd : decoded (w:=w) (regs:=regs) (slots:=slots) rs = rows := by
    unfold decoded rs
    rw [List.filter_append, List.filter_eq_self.mpr ha]
    simp [active,rows]
  refine ⟨by simp [rs,rows,hl]; omega,⟨?_,?_⟩,hd,hm,?_⟩
  · intro r hr hi
    change r ∈ rows ++ List.replicate _ _ at hr
    rcases List.mem_append.mp hr with hr|hr
    · rw [ha r hr] at hi; contradiction
    · exact List.eq_of_mem_replicate hr
  · change ∀ p ∈ rs.zip rs.tail, active (w:=w) (regs:=regs) (slots:=slots) p.1 = false →
      active (w:=w) (regs:=regs) (slots:=slots) p.2 = false
    have hpad (l : List (Row w regs slots)) (n : Nat)
        (hl : ∀ r ∈ l, active (w:=w) (regs:=regs) (slots:=slots) r = true) :
        ∀ p ∈ (l ++ List.replicate n 0).zip (l ++ List.replicate n 0).tail,
          active (w:=w) (regs:=regs) (slots:=slots) p.1 = false →
          active (w:=w) (regs:=regs) (slots:=slots) p.2 = false := by
      induction l with
      | nil =>
        intro p hp _
        have hb := (List.of_mem_zip hp).2
        have hmem := List.mem_of_mem_tail hb
        rw [List.eq_of_mem_replicate hmem]
        simp [active]
      | cons a l ih =>
        simp only [List.cons_append,List.tail_cons]
        cases hq : l ++ List.replicate n (0 : Row w regs slots) with
        | nil => simp
        | cons b bs =>
          simp only [List.zip_cons_cons,List.mem_cons]
          intro p hp hf
          rcases hp with rfl|hp
          · rw [hl a (by simp)] at hf; contradiction
          · have h := ih (fun r hr => hl r (by simp [hr])) p
            rw [hq] at h
            exact h hp hf
    exact hpad rows _ ha
  · have hz : ∀ a ∈ records (w:=w) (regs:=regs) (slots:=slots) (0 : Row w regs slots), present a = false := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      simp [record,SignedTraceLocalCompiler.record,present]
    rw [inactive_records _ _ (active (w:=w) (regs:=regs) (slots:=slots)) hz (by
      intro r hr hi
      change r ∈ rows ++ List.replicate _ _ at hr
      rcases List.mem_append.mp hr with hr|hr
      · rw [ha r hr] at hi; contradiction
      · exact List.eq_of_mem_replicate hr )]
    change ((decoded (w:=w) (regs:=regs) (slots:=slots) rs).flatMap _).filter present = _ 
    rw [hd]
    exact hf

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

theorem initial_pack_matches {w : Nat} (es : List (Event w)) (h : ∀ e ∈ es, e.2.2.isSome = true)
    (stamp : Nat) : List.Forall₂ initialMatches (packEvents stamp es) es := by
  induction es generalizing stamp with
  | nil => exact .nil
  | cons e es ih =>
    rcases e with ⟨a,b,c⟩
    have hm := (packEvent_fields stamp (a,b,c)).2.2
    obtain ⟨hp,ha,hb,hw,hf⟩ := hm
    refine .cons ⟨hp,hw.trans (h (a,b,c) (by simp)),ha,hb,hf⟩ (ih (fun e he => h e (by simp [he])) _)

theorem construct_represents {w regs slots N : Nat} (initEvents : List (Event w))
    (ss : List (Step w regs)) (result : Execution w regs)
    (he : ∀ e ∈ initEvents, e.2.2.isSome = true)
    (hs : ∀ s ∈ ss, 0 < (stepEvents s).length ∧ (stepEvents s).length ≤ slots)
    (hc : result.2.2.1 = initEvents.length + (ss.flatMap stepEvents).length)
    (hsteps : result.2.2.2 = ss) (hbound : result.2.2.1 ≤ N) (hN : N ≤ 2^w) :
    ∃ as : List (Access w), ∃ rs : List (Row w regs slots),
      as.length = initEvents.length ∧ rs.length = N ∧
      represents (w:=w) (regs:=regs) (slots:=slots) N initEvents as rs result := by
  let as := packEvents 0 initEvents
  have hl := row_count_le_access_count ss (fun s hs' => (hs s hs').1)
  have hn : ss.length ≤ N := by omega
  let rs := packSteps (slots:=slots) initEvents.length ss ++ List.replicate (N-ss.length) (0 : Row w regs slots)
  obtain ⟨hrlen,hpad,hdec,hm,hflat⟩ := padded_pack (slots:=slots) (N:=N) initEvents.length ss
    (fun s hs' => (hs s hs').2) hn
  have hraw : (raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present =
      packEvents 0 (initEvents ++ ss.flatMap stepEvents) := by
    unfold raw as
    rw [List.filter_append, packEvents_filter,hflat,packEvents_append]
    simp
  refine ⟨as,rs,packEvents_length _ _,hrlen,initial_pack_matches _ he _,hpad,?_,?_,?_⟩
  · rw [hraw]
    refine ⟨?_,packEvents_stamped 0 _ (by rw [Nat.zero_add,List.length_append]; omega)⟩
    rw [packEvents_length,List.length_append]
    omega
  · rw [hraw,packEvents_length,List.length_append, hc]
  · rw [hsteps,hdec]
    exact hm

theorem initial_same {w : Nat} (a b : Access w) (e : Event w)
    (ha : initialMatches a e) (hb : initialMatches b e) : sameRecord a b := by
  obtain ⟨hpa,hwa,haa,hba,hfa⟩ := ha
  obtain ⟨hpb,hwb,hab,hbb,hfb⟩ := hb
  refine ⟨hpa.trans hpb.symm,by simp [hpa],?_⟩
  intro _ ht
  exact TracePack.access_ext w (hpa.trans hpb.symm) (hwa.trans hwb.symm)
    (haa.trans hab.symm) (BitVec.toNat_inj.mp ht) (hba.trans hbb.symm) (hfa.trans hfb.symm)

theorem init_sameRecords {w : Nat} (as bs : List (Access w)) (es : List (Event w))
    (ha : List.Forall₂ initialMatches as es) (hb : List.Forall₂ initialMatches bs es) :
    List.Forall₂ sameRecord as bs := by
  induction ha generalizing bs with
  | nil => cases hb; exact .nil
  | cons hma ht ih =>
    cases hb with
    | cons hmb htb => exact .cons (initial_same _ _ _ hma hmb) (ih _ htb)

theorem represents_unique {w regs slots N : Nat} (initEvents : List (Event w))
    (as bs : List (Access w)) (rs ts : List (Row w regs slots)) (result : Execution w regs)
    (ha : represents (w:=w) (regs:=regs) (slots:=slots) N initEvents as rs result)
    (hb : represents (w:=w) (regs:=regs) (slots:=slots) N initEvents bs ts result)
    (hl : rs.length = ts.length) : as = bs ∧ rs = ts := by
  obtain ⟨hai,hpa,hwa,hca,hma⟩ := ha
  obtain ⟨hbi,hpb,hwb,hcb,hmb⟩ := hb
  let ar := decoded (w:=w) (regs:=regs) (slots:=slots) rs
  let br := decoded (w:=w) (regs:=regs) (slots:=slots) ts
  have hr := List.rel_append (init_sameRecords as bs initEvents hai hbi)
    (rows_sameRecords ar br result.2.2.2 hma hmb)
  have hz : ∀ a ∈ records (w:=w) (regs:=regs) (slots:=slots) (0 : Row w regs slots), present a = false := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp [record,SignedTraceLocalCompiler.record,present]
  have hfa : ((raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present) =
      ((as ++ ar.flatMap (records (w:=w) (regs:=regs) (slots:=slots))).filter present) := by
    unfold raw ar decoded
    rw [List.filter_append,List.filter_append,inactive_records _ _ _ hz hpa.1]
  have hfb : ((raw (w:=w) (regs:=regs) (slots:=slots) bs ts).filter present) =
      ((bs ++ br.flatMap (records (w:=w) (regs:=regs) (slots:=slots))).filter present) := by
    unfold raw br decoded
    rw [List.filter_append,List.filter_append,inactive_records _ _ _ hz hpb.1]
  have hraw := TraceList.unique_stamped present (fun a => (time a).toNat) sameRecord
    (fun a b h => h) hr 0 (by rw [← hfa]; exact hwa.2) (by rw [← hfb]; exact hwb.2)
  obtain ⟨hi,hrest⟩ := List.append_inj hraw (hai.length_eq.trans hbi.length_eq.symm)
  have hdecode := rowsMatch_eq ar br result.2.2.2 hma hmb
    (fun r h => (List.mem_filter.mp h).2) (fun r h => (List.mem_filter.mp h).2) hrest
  refine ⟨hi,?_⟩
  have ha' := TraceList.padding_decomp (active (w:=w) (regs:=regs) (slots:=slots)) rs hpa.1 hpa.2
  have hb' := TraceList.padding_decomp (active (w:=w) (regs:=regs) (slots:=slots)) ts hpb.1 hpb.2
  change rs = ar ++ List.replicate (rs.length-ar.length) 0 at ha'
  change ts = br ++ List.replicate (ts.length-br.length) 0 at hb'
  rw [ha',hl,hdecode,← hb']

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

theorem initMatches_data {w : Nat} (as : List (Access w)) (es : List (Event w))
    (h : List.Forall₂ initialMatches as es) (he : ∀ e ∈ es, e.2.2.isSome = true) :
    as.filter present = as ∧ as.map eventOf = es ∧ ∀ a ∈ as, writes a = true := by
  induction h with
  | nil => simp
  | @cons a e as es hma ht ih =>
    obtain ⟨hp,hw,had,hold,hafter⟩ := hma
    have he' := he e (by simp)
    have hm := eventOf_matches a e had hold (hw.trans he'.symm) hafter
    obtain ⟨hf,hm',hw'⟩ := ih (fun e hmem => he e (by simp [hmem]))
    simp [hp,hw,hm,hf,hm']; exact hw'

theorem represents_data {w regs slots N : Nat} (as : List (Access w)) (rs : List (Row w regs slots))
    (initEvents : List (Event w)) (result : Execution w regs)
    (h : represents (w:=w) (regs:=regs) (slots:=slots) N initEvents as rs result)
    (he : ∀ e ∈ initEvents, e.2.2.isSome = true) :
    let all := (raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present
    all.map eventOf = initEvents ++ result.2.2.2.flatMap stepEvents ∧
    ∀ a ∈ all, writes a = false → before a = after a := by
  obtain ⟨hf,hm,hw⟩ := initMatches_data as initEvents h.1 he
  let rows := decoded (w:=w) (regs:=regs) (slots:=slots) rs
  have hrows : List.Forall₂ (fun r es => ((records (w:=w) (regs:=regs) (slots:=slots) r).filter present).map eventOf = es ∧
      ∀ a ∈ (records (w:=w) (regs:=regs) (slots:=slots) r).filter present, writes a = false → before a = after a)
      rows (result.2.2.2.map stepEvents) := by
    rw [List.forall₂_map_right_iff]
    apply h.2.2.2.2.imp
    intro r s hm
    exact row_events _ _ hm.2.2.2.2.2.1 hm.2.2.2.2.2.2
  obtain ⟨hmap,hread⟩ := rows_flat _ _ _ hrows
  have hz : ∀ a ∈ records (w:=w) (regs:=regs) (slots:=slots) (0 : Row w regs slots), present a = false := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp [record,SignedTraceLocalCompiler.record,present]
  change _ ∧ _
  simp only [raw,List.filter_append,hf,inactive_records _ _ _ hz h.2.1.1,List.map_append,hm,hmap,
    ]
  constructor
  · exact congrArg (fun l => initEvents ++ l) hmap
  · intro a ha haw
    rcases List.mem_append.mp ha with ha|ha
    · rw [hw a ha] at haw; contradiction
    · exact hread a ha haw

theorem rows_choices {w regs slots : Nat} (rs : List (Row w regs slots)) (ss : List (Step w regs))
    (h : List.Forall₂ (rowMatch (w:=w) (regs:=regs) (slots:=slots)) rs ss) :
    rs.map (choice (w:=w) (regs:=regs) (slots:=slots)) = ss.map stepChoice := by
  induction h with
  | nil => rfl
  | cons hm ht ih =>
    simp only [List.map_cons,ih,stepChoice]
    rw [hm.2.2.1]

theorem initWrites_match {w : Nat} (as : List (Access w)) (es : List (Event w)) (ps : List (BitVec w × BitVec w))
    (ha : List.Forall₂ initialMatches as es)
    (hp : List.Forall₂ (fun (p : BitVec w × BitVec w) (e : Event w) => e.1 = p.1 ∧ e.2.2 = some p.2) ps es) :
    List.Forall₂ initMatch as ps := by
  induction ha generalizing ps with
  | nil => cases hp; exact .nil
  | @cons a e as es hma ht ih =>
    cases hp with
    | @cons p _ ps _ hmp htp =>
      obtain ⟨hpres,hw,had,hold,hafter⟩ := hma
      refine .cons ⟨hpres,hw,had.trans hmp.1,?_⟩ (ih _ htp)
      rw [hafter,hmp.2]
      rfl

theorem initial_head_from_pad {w regs slots : Nat} (rs : List (Row w regs slots))
    (hp : paddingOK (w:=w) (regs:=regs) (slots:=slots) rs)
    (entry0 : Config w regs)
    (h : ∀ r, (decoded (w:=w) (regs:=regs) (slots:=slots) rs).head? = some r →
      entry (w:=w) (regs:=regs) (slots:=slots) r = entry0) :
    (match rs.head? with
      | none => true
      | some r => !(active (w:=w) (regs:=regs) (slots:=slots) r) ||
        ((entry (w:=w) (regs:=regs) (slots:=slots) r).1 == entry0.1 &&
          (entry (w:=w) (regs:=regs) (slots:=slots) r).2 == entry0.2)) = true := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    cases ha : active (w:=w) (regs:=regs) (slots:=slots) r
    · simp [ha]
    · have he := h r (by simp [decoded,ha])
      simp [ha,he]

end TraceReverse
namespace TraceReverse
open TraceAccess TraceBridge

theorem initEvents_data {w : Nat} (ps : List (BitVec w × BitVec w)) :
    let init := ps.foldl initStep ((fun _ => 0), [])
    init.2.length = ps.length ∧
    init.1 = init.2.foldl TraceRun.writeEvent (fun _=>0) ∧
    TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent (fun _=>0) a) init.2 ∧
    List.Forall₂ (fun (p : BitVec w × BitVec w) (e : Event w) => e.1=p.1 ∧ e.2.2=some p.2) ps init.2 ∧
    ∀ e ∈ init.2, e.2.2.isSome = true := by
  dsimp
  obtain ⟨es,he,hg,hm⟩ := init_complete ps (fun _=> (0 : BitVec w)) []
  erw [he]
  simp only [List.nil_append]
  refine ⟨hm.length_eq.symm,rfl,hg,hm,?_⟩
  clear he hg
  intro e he
  induction hm with
  | nil => simp at he
  | cons h ht ih =>
    rcases List.mem_cons.mp he with rfl|he
    · rw [h.2]; rfl
    · exact ih he

def execute {w regs : Nat} (N : Nat) (run : Runner w regs)
    (initial : Config w regs) (ps : List (BitVec w × BitVec w))
    (choices : List (Option (BitVec w))) : Option (Execution w regs) :=
  if ps.length ≤ N then
    let init := ps.foldl initStep ((fun _ => 0), [])
    choices.foldl (execStep N run) (some (initial,init.1,ps.length,[]))
  else none

theorem execute_data {w regs slots N : Nat} (run : Runner w regs)
    (runOK : ∀ entry clock choice readOld exit es,
      run entry clock choice readOld = some (exit,es) →
      0 < es.length ∧ es.length ≤ slots ∧ TraceRun.Good readOld es ∧
      ∀ readOld', TraceRun.Good readOld' es → run entry clock choice readOld' = some (exit,es))
    (initial : Config w regs) (ps : List (BitVec w × BitVec w))
    (choices : List (Option (BitVec w))) (result : Execution w regs)
    (h : execute N run initial ps choices = some result) :
    let init := ps.foldl initStep ((fun _ => 0), [])
    let ss := result.2.2.2
    ps.length ≤ N ∧ ss.map stepChoice = choices ∧ validFrom run initial 0 ss ∧
    TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent init.1 a) (ss.flatMap stepEvents) ∧
    ps.length + (ss.flatMap stepEvents).length ≤ N ∧
    (∀ s ∈ ss, 0 < (stepEvents s).length ∧ (stepEvents s).length ≤ slots) ∧
    result.1 = lastExit initial ss ∧
    result.2.1 = (ss.flatMap stepEvents).foldl TraceRun.writeEvent init.1 ∧
    result.2.2.1 = ps.length + (ss.flatMap stepEvents).length := by
  by_cases hp : ps.length ≤ N
  · simp only [execute,hp,if_true] at h
    obtain ⟨ss,hcs,hv,hg,hb,hs,hr⟩ := execute_complete N slots run runOK initial _ _ [] choices result hp h
    rw [hr]
    exact ⟨hp,hcs,hv,hg,hb,hs,rfl,rfl,rfl⟩
  · simp [execute,hp] at h

/-- Checks for the same physical row/record arrays. Sorted output may be
any permutation with exact padded zeros and ascending keys; the accepted
bitonic network supplies both. -/
theorem represents_reverse {w regs slots N : Nat} (run : Runner w regs)
    (runOK : ∀ entry clock choice readOld exit es,
      run entry clock choice readOld = some (exit,es) →
      0 < es.length ∧ es.length ≤ slots ∧ TraceRun.Good readOld es ∧
      ∀ readOld', TraceRun.Good readOld' es → run entry clock choice readOld' = some (exit,es))
    (initial : Config w regs) (ps : List (BitVec w × BitVec w))
    (as : List (Access w)) (rs : List (Row w regs slots))
    (result : Execution w regs) (choices : List (Option (BitVec w)))
    (hN : N ≤ 2^w)
    (he : execute N run initial ps choices = some result)
    (hr : represents (w:=w) (regs:=regs) (slots:=slots) N
      (ps.foldl initStep ((fun _=>0),[])).2 as rs result)
    (sorted : List (Access w)) (padding : Nat)
    (hperm : sorted.Perm (raw (w:=w) (regs:=regs) (slots:=slots) as rs ++ List.replicate padding 0))
    (hsort : sorted.Pairwise (fun a b => key a ≤ key b)) :
    let rows := decoded (w:=w) (regs:=regs) (slots:=slots) rs
    ps.length ≤ N ∧ List.Forall₂ initMatch as ps ∧
    (∀ p ∈ rows.zipIdx, localStep (slots:=slots) run p.1 p.2) ∧
    (∀ p ∈ rows.zip rows.tail, exit (w:=w) (regs:=regs) (slots:=slots) p.1 =
      entry (w:=w) (regs:=regs) (slots:=slots) p.2) ∧
    sortedMemoryOK sorted ∧
    (match rs.head? with
      | none => true
      | some r => !(active (w:=w) (regs:=regs) (slots:=slots) r) ||
        ((entry (w:=w) (regs:=regs) (slots:=slots) r).1 == initial.1 &&
          (entry (w:=w) (regs:=regs) (slots:=slots) r).2 == initial.2)) = true ∧
    rows.getLast?.elim initial (exit (w:=w) (regs:=regs) (slots:=slots)) = result.1 ∧
    traceMemory sorted = result.2.1 := by
  let init := ps.foldl initStep ((fun _=>0),[])
  let all := (raw (w:=w) (regs:=regs) (slots:=slots) as rs).filter present
  obtain ⟨hilen,him,hig,himp,hinit⟩ := initEvents_data ps
  obtain ⟨hpn,hchoice,hvalid,hgood,hbound,hslots,hexit,hmem,hcount⟩ :=
    execute_data (slots:=slots) run runOK initial ps choices result he
  have hrowcount := row_count_le_access_count result.2.2.2 (fun s hs => (hslots s hs).1)
  obtain ⟨hloc,hlink,hhead,hlast⟩ := rows_valid run initial 0 _ _ hr.2.2.2.2 hvalid (by omega)
  have hdata := represents_data as rs init.2 result hr hinit
  have hg : TraceRun.Good (fun prior a => prior.foldl TraceRun.writeEvent (fun _=>0) a) (all.map eventOf) := by
    rw [hdata.1,good_append_iff]
    exact ⟨hig,by rwa [← him]⟩
  have hreplay := (record_good (fun _=>0) all hdata.2).mpr hg
  have hmem' := TraceAccess.final_memory (raw (w:=w) (regs:=regs) (slots:=slots) as rs) sorted padding hperm hr.2.2.1.2 hsort
  change traceMemory sorted = all.foldl (TraceReplay.newMemory addr after) (fun _=>0) at hmem'
  rw [record_good_fold _ _ hdata.2 hreplay,hdata.1,List.foldl_append,← him,← hmem] at hmem'
  refine ⟨hpn,initWrites_match _ _ _ hr.1 himp,hloc,hlink,?_,
    initial_head_from_pad rs hr.2.1 initial hhead,hlast.trans hexit.symm,hmem'⟩
  exact (memory_replay _ sorted padding hperm hr.2.2.1.2 hsort).mpr hreplay

end TraceReverse
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem traceSemanticReverse (hF : traceForwardTarget) : traceReverseTarget := by
  unfold traceReverseTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr w N hN Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents sorted checks initialConfig input prescribedOutput
  let assign : Configuration → Word → Word → List Word → Assignment → Configuration :=
    fun entry clock instruction replies a =>
      (registerState (fun r => (evalAt entry clock instruction replies (a.1 r)).1),
        (evalAt entry clock instruction replies a.2).2)
  have hre : ∀ entry clock choice rd, runInstruction entry clock choice rd =
    TraceRun.runFull slots choice (evalAt entry clock) (assign entry clock) (halted entry) (pc entry) rd processor := by
    intro entry clock choice rd
    dsimp only [runInstruction, TraceRun.runFull, TraceRun.run, assign]
    congr 1
    apply congrArg (fun f => WType.elim (List Word → List Event → Bool → Option (Configuration × List Event)) f processor [] [(pc entry,rd [] (pc entry),none)] false)
    funext node replies events usedGuess
    rcases node with ⟨a,b⟩
    rcases a with (a|a)
    · rfl
    · rcases a with (a|a)
      · rfl
      · rcases a with (a|a)
        · rfl
        · cases a <;> rfl
  have hrunOK : ∀ entry clock choice rd exit es,
      runInstruction entry clock choice rd = some (exit,es) →
      0 < es.length ∧ es.length ≤ slots ∧ TraceRun.Good rd es ∧
      ∀ rd', TraceRun.Good rd' es → runInstruction entry clock choice rd' = some (exit,es) := by
    intro entry clock choice rd exit es hr
    rw [hre] at hr
    obtain ⟨hpos,hsl,hg,ht⟩ := TraceBridge.runFull_OK slots (by dsimp [slots]; omega) evalAt assign halted pc processor entry clock choice rd exit es hr
    exact ⟨hpos,hsl,hg,fun rd' hg' => (hre entry clock choice rd').trans (ht rd' hg')⟩
  let ps := initWrites input
  have hpsLen : ps.length = initCount := by simp [ps,initWrites,initCount]
  have hinit : initialMemoryAndEvents input = ps.foldl TraceBridge.initStep ((fun _ => 0),[]) := by
    dsimp only [initialMemoryAndEvents,ps]
    congr 1
  have hexec (cs : List (Option Word)) :
      execute initialConfig input cs = TraceReverse.execute (regs:=registers) N runInstruction initialConfig ps cs := by
    unfold execute TraceReverse.execute
    rw [hpsLen, hinit]
    by_cases h : initCount ≤ N <;> simp only [h,ite_true,ite_false]
    congr 1
  have hEvents (r : Row) (es : List Event) :
      rowHasEvents r es ↔ TraceReverse.rowHasEvents (w:=w) (regs:=registers) (slots:=slots) r es := by
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro j
      have hh := h.2 j
      change TraceBridge.recordMatches (TraceReverse.record (w:=w) (regs:=registers) (slots:=slots) r j.val) es[j.val]? 
      cases he : es[j.val]? with
      | none => simpa only [he,TraceBridge.recordMatches,record,TraceReverse.record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,TraceAccess.present,TraceAccess.writes,TraceAccess.addr,TraceAccess.before,TraceAccess.after,accessWidth,stateWidth] using hh
      | some e =>
        rcases e with ⟨a,b,c⟩
        simpa only [he,TraceBridge.recordMatches,record,TraceReverse.record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,TraceAccess.present,TraceAccess.writes,TraceAccess.addr,TraceAccess.before,TraceAccess.after,accessWidth,stateWidth] using hh
    · intro h
      refine ⟨h.1,?_⟩
      intro j
      have hh := h.2 j
      cases he : es[j.val]? with
      | none => simpa only [he,TraceBridge.recordMatches,record,TraceReverse.record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,TraceAccess.present,TraceAccess.writes,TraceAccess.addr,TraceAccess.before,TraceAccess.after,accessWidth,stateWidth] using hh
      | some e =>
        rcases e with ⟨a,b,c⟩
        simpa only [he,TraceBridge.recordMatches,record,TraceReverse.record,SignedTraceLocalCompiler.record,present,writes,addr,before,after,TraceAccess.present,TraceAccess.writes,TraceAccess.addr,TraceAccess.before,TraceAccess.after,accessWidth,stateWidth] using hh
  have hRep (t : Trace) (r : Execution) :
      represents input t r ↔ TraceReverse.represents (w:=w) (regs:=registers) (slots:=slots)
        N (ps.foldl TraceBridge.initStep ((fun _=>0),[])).2 (List.ofFn t.1) (List.ofFn t.2) r := by
    constructor
    · intro h
      obtain ⟨hlen,hin,hpad,hw,hcount,hrlen,hrows⟩ := h
      refine ⟨?_,hpad,hw,hcount,?_⟩
      · apply List.forall₂_iff_zip.mpr
        rw [← hinit]
        refine ⟨by simpa using hlen.symm,?_⟩
        intro a e he
        exact hin (a,e) he
      · apply List.forall₂_iff_zip.mpr
        refine ⟨hrlen,?_⟩
        intro a e he
        rcases e with ⟨en,ch,cl,ex,es⟩
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hrows (a,en,ch,cl,ex,es) he
        exact ⟨h1,h2,h3,h4,h5,(hEvents _ _).mp h6⟩
    · intro h
      obtain ⟨hin,hpad,hw,hcount,hrows⟩ := h
      have hi := List.forall₂_iff_zip.mp hin
      rw [← hinit] at hi
      have hr := List.forall₂_iff_zip.mp hrows
      refine ⟨by simpa using hi.1.symm,?_,hpad,hw,hcount,hr.1,?_⟩
      · intro p hp
        obtain ⟨a,e⟩ := p
        exact hi.2 hp
      · intro p hp
        obtain ⟨a,e⟩ := p
        rcases e with ⟨en,ch,cl,ex,es⟩
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hr.2 hp
        exact ⟨h1,h2,h3,h4,h5,(hEvents _ _).mpr h6⟩
  have hforward (t : Trace) (h : checks initialConfig input prescribedOutput t) :
      ∃ result, execute initialConfig input (traceChoices t) = some result ∧ accepted result.1 = true ∧
        outputOK prescribedOutput result.1 result.2.1 = true ∧ represents input t result :=
    hF registers extraAccesses literals processor haltExpr acceptExpr w N hN constants inputWords outputWords
      initialization outputLocations initialConfig input prescribedOutput t h
  have hreverse (t : Trace) (result : Execution)
      (he : execute initialConfig input (traceChoices t) = some result)
      (ha : accepted result.1 = true) (ho : outputOK prescribedOutput result.1 result.2.1 = true)
      (hr : represents input t result) : checks initialConfig input prescribedOutput t := by
    have h := (hRep t result).mp hr
    have hraw : (raw t).length = initRows+N*slots := by simp [raw,records,List.length_flatMap,Function.comp_def,slots]
    have hpadded : (raw t).length ≤ padded := by
      rw [hraw]; exact Nat.le_pow_clog (by decide) _
    obtain ⟨hp,hs⟩ := TraceBitonic.bitonic_correct key levels (raw t) hpadded
    obtain ⟨hpn,hini,hloc,hlink,hmem,hstart,hexit,hfinal⟩ :=
      TraceReverse.represents_reverse (slots:=slots) runInstruction hrunOK initialConfig ps (List.ofFn t.1) (List.ofFn t.2)
        result (traceChoices t) hN ((hexec _).symm.trans he) h (sorted t) (padded-(raw t).length) hp hs
    have hinitcheck : initChecks input t := ⟨by simpa [hpsLen] using hpn,fun p hp => List.forall₂_zip hini hp⟩
    have hstep : stepsOK (decode t) := by
      refine ⟨?_,?_⟩
      · intro p hp
        obtain ⟨hc,hg,es,hm2,hrun⟩ := hloc p hp
        exact ⟨hc,hg,es,(hEvents _ _).mpr hm2,hrun⟩
      · intro p hp
        have hh := hlink p hp
        exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    have hexit' : traceExit initialConfig t = result.1 := by
      change (match (decode t).getLast? with | none => initialConfig | some r => (stateOut r,signOut r)) = _
      change (decode t).getLast?.elim initialConfig (fun r => (stateOut r,signOut r)) = result.1 at hexit
      cases hL : (decode t).getLast? <;> simpa only [hL,Option.elim] using hexit
    have hstart' : initialStateOK initialConfig t = true := by
      unfold initialStateOK
      cases hH : (List.ofFn t.2).head? <;> simpa only [hH,initialStateOK,active,stateIn,signIn,TraceReverse.active,TraceReverse.entry,SignedTraceLocalCompiler.entry,stateWidth] using hstart
    refine ⟨hinitcheck,h.2.1,hstep,h.2.2.1,hmem,hstart',?_,?_⟩
    · rwa [hexit']
    · rw [hexit',show traceMemory (sorted t) = result.2.1 from hfinal]
      exact ho
  refine ⟨?_,?_⟩
  · intro t h
    obtain ⟨result,he,ha,ho,hr⟩ := h
    exact hreverse t result he ha ho hr
  · intro cs h
    obtain ⟨result,he,ha,ho⟩ := h
    have hExec := (hexec cs).symm.trans he
    obtain ⟨hpn,hcs,hvalid,hgood,hbound,hslots,hexit,hmem,hcount⟩ :=
      TraceReverse.execute_data (slots:=slots) runInstruction hrunOK initialConfig ps cs result hExec
    obtain ⟨hilen,him,hig,himp,hiwrites⟩ := TraceReverse.initEvents_data ps
    have hcount' : result.2.2.1 = (ps.foldl TraceBridge.initStep ((fun _=>0),[])).2.length +
        (result.2.2.2.flatMap TraceBridge.stepEvents).length := by rw [hilen,hcount]
    obtain ⟨as,rs,has,hrs,hr⟩ := TraceReverse.construct_represents (regs:=registers) (slots:=slots)
      (ps.foldl TraceBridge.initStep ((fun _=>0),[])).2 result.2.2.2 result hiwrites hslots hcount' rfl
      (by omega) hN
    have hlen : as.length = initRows := by
      rw [has,hilen,hpsLen]
      exact (Nat.min_eq_right (hpsLen ▸ hpn)).symm
    let t : Trace := (fun i => as[i.val]'(by rw [hlen]; exact i.isLt),
      fun i => rs[i.val]'(by rw [hrs]; exact i.isLt))
    have ht1 : List.ofFn t.1 = as := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        simp [t]
    have ht2 : List.ofFn t.2 = rs := by
      apply List.ext_getElem
      · simp [hrs]
      · intro i hi hj
        simp [t]
    have hrep : represents input t result := by
      apply (hRep t result).mpr
      rw [ht1,ht2]
      exact hr
    have htChoice : traceChoices t = cs := by
      change (TraceReverse.decoded (w:=w) (regs:=registers) (slots:=slots) (List.ofFn t.2)).map
        (TraceReverse.choice (w:=w) (regs:=registers) (slots:=slots)) = _
      rw [ht2,TraceReverse.rows_choices _ _ hr.2.2.2.2,hcs]
    refine ⟨t,⟨htChoice,hreverse t result (by rwa [htChoice]) ha ho hrep⟩,?_⟩
    intro t' ht'
    obtain ⟨r',he',ha',ho',hr'⟩ := hforward t' ht'.2
    rw [ht'.1,he] at he'
    have hrEq : r' = result := Option.some.inj he'.symm
    subst r'
    have huniq := TraceReverse.represents_unique (regs:=registers) (slots:=slots)
      _ (List.ofFn t'.1) (List.ofFn t.1) (List.ofFn t'.2) (List.ofFn t.2) result
      ((hRep t' result).mp hr') ((hRep t result).mp hrep) (by simp)
    apply Prod.ext
    · exact List.ofFn_inj.mp huniq.1
    · exact List.ofFn_inj.mp huniq.2
namespace TraceBoundary
open SignedTraceCircuit SignedTraceAssembly TraceGlobal TraceAccess
def outputWord {n k w regs : Nat} (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n)
    (loc : Sum (Fin (regs+1)) (BitVec w)) (x : Bits n) : BitVec w :=
  loc.elim (fun r => (pack (fun j=>x (exit j))).extractLsb' (r.val*w) w)
    (fun addr => lookupBits record addr x)

theorem realizes_outputWord {n k w regs : Nat} (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n)
    (loc : Sum (Fin (regs+1)) (BitVec w)) :
    realizes (fun x=>wordBits (outputWord exit record loc x)) (k*(w*(2*w+4))) := by
  cases loc with
  | inl r =>
    have hr : r.val*w+w ≤ (regs+1)*w := by
      have h := Nat.mul_le_mul_right w (show r.val+1 ≤ regs+1 by omega)
      simpa [Nat.add_mul] using h
    exact realizes_mono (extract_pins exit hr) (Nat.zero_le _)
  | inr a => exact realizes_lookup record a

def outputCheck {n k w regs outputs : Nat} (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n) (locations : Fin outputs → Sum (Fin (regs+1)) (BitVec w))
    (pins : Fin outputs → Fin w → Fin n) (x : Bits n) : Bool :=
  (List.ofFn (fun i : Fin outputs => outputWord exit record (locations i) x ==
    pack (fun j=>x (pins i j)))).all id

theorem realizes_outputCheck {n k w regs outputs : Nat} (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n) (locations : Fin outputs → Sum (Fin (regs+1)) (BitVec w))
    (pins : Fin outputs → Fin w → Fin n) :
    realizes (fun x (_ : Fin 1)=>outputCheck exit record locations pins x)
      (outputs*(k*(w*(2*w+4))+2*w+1)) := by
  let f (x : Bits n) (i : Fin outputs) := outputWord exit record (locations i) x == pack (fun j=>x (pins i j))
  have hf : ∀ i, realizes (fun x (_ : Fin 1)=>f x i) (k*(w*(2*w+4))+2*w) := by
    intro i
    simpa only [f,Nat.add_zero] using word_eq (realizes_outputWord exit record (locations i)) (word_pins (pins i))
  have h := realizes_all f (k*(w*(2*w+4))+2*w) hf
  have he : (fun x (j : Fin 1)=>decide (∀ i,f x i=true)) = fun x _=>outputCheck exit record locations pins x := by
    funext x j; apply Bool.eq_iff_iff.2
    simp [outputCheck,f,List.all_eq_true,List.mem_ofFn]
  rw [he] at h; exact h

def boundaryCheck {n k w regs outputs : Nat} (run : Bits n → Bool)
    (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n) (locations : Fin outputs → Sum (Fin (regs+1)) (BitVec w))
    (pins : Fin outputs → Fin w → Fin n) (x : Bits n) : Bool :=
  run x && outputCheck exit record locations pins x

theorem realizes_boundaryCheck {n k w regs outputs A : Nat} (run : Bits n→Bool)
    (hr : realizes (fun x (_ : Fin 1)=>run x) A)
    (exit : Fin ((regs+1)*w) → Fin n)
    (record : Fin k → Fin (2+4*w)→Fin n) (locations : Fin outputs → Sum (Fin (regs+1)) (BitVec w))
    (pins : Fin outputs → Fin w → Fin n) :
    realizes (fun x (_ : Fin 1)=>boundaryCheck run exit record locations pins x)
      (A+outputs*(k*(w*(2*w+4))+2*w+2)) := by
  by_cases ho : outputs=0
  · subst outputs
    simpa [boundaryCheck,outputCheck] using hr
  · have h := realizes_and hr (realizes_outputCheck exit record locations pins)
    apply realizes_mono h
    have : 1 ≤ outputs := by omega
    nlinarith

theorem boundaryCost (A k w outputs : Nat) :
    outputs*(k*(w*(2*w+4))+2*w+2) ≤ 8*outputs*(k+1)*(w+1)^2 := by
  have h : k*(w*(2*w+4))+2*w+2 ≤ 8*(k+1)*(w+1)^2 := by
    nlinarith [Nat.zero_le (k*w^2),Nat.zero_le (k*w)]
  calc
    _ ≤ outputs*(8*(k+1)*(w+1)^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Given any exact core, connect a new boundary circuit to its existing
wires; every supplied wire stays unmodified, including the sign. -/
theorem attach_boundary {n m A : Nat} (core : List Gate)
    (hc : wellFormed n core) (pins : Fin m → Nat)
    (hp : ∀ i, pins i < 2+n+core.length)
    (run : Bits m → Bool) (hr : realizes (fun x (_ : Fin 1)=>run x) A) :
    ∃ boundary : List Gate, ∃ accepting : Nat,
      wellFormed n (core++boundary) ∧ accepting < 2+n+(core++boundary).length ∧
      boundary.length ≤ A ∧
      ∀ (x : Bits n),
        (eval (List.ofFn x) (core++boundary)).getD accepting false =
          run (fun i=>(eval (List.ofFn x) core).getD (pins i) false) := by
  let c : Circuit n 0 := ⟨core,Fin.elim0⟩
  have hcv : c.valid := ⟨hc,fun i=>Fin.elim0 i⟩
  obtain ⟨d,hd,hA,hdRun⟩ := hr
  let whole := splice c pins d
  let boundary := d.gates.map (mapGate (relabel (2+m) (2+n+core.length) (initialMap pins)))
  have hall := splice_valid c pins d hcv hd hp
  refine ⟨boundary,whole.outputs 0,?_,?_,?_,?_⟩
  · exact hall.1
  · exact hall.2 0
  · simpa [boundary] using hA
  · intro x
    have he := congrFun (splice_eval c pins d hd hp x) 0
    rw [hdRun] at he
    exact he

end TraceBoundary

namespace TraceBoundary
open SignedTraceCircuit SignedTraceAssembly
theorem prefix_wire (inputs : List Bool) (core boundary : List Gate) (i : Nat)
    (hi : i < 2+inputs.length+core.length) :
    (eval inputs (core++boundary)).getD i false = (eval inputs core).getD i false := by
  rw [eval_append]
  exact fold_old _ _ (by simpa using hi)
end TraceBoundary

namespace TraceBoundary
open SignedTraceCircuit SignedTraceAssembly
theorem configDecode_pins {w regs : Nat} (v : BitVec ((regs+1)*w)) (sg : Bool)
    (x : Bits ((regs+1)*w+1))
    (hv : ∀ i : Fin ((regs+1)*w), x (i.castAdd 1) = v.getLsbD i.val)
    (hs : x (Fin.last _) = sg) :
    SignedTraceLocalCompiler.configDecode x = (v,sg) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change ((pack x).extractLsb' 0 ((regs+1)*w)).getLsbD i = _
    simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,hi,decide_true,Bool.true_and]
    rw [show (pack x).getLsbD i = x ((⟨i,hi⟩ : Fin ((regs+1)*w)).castAdd 1) from pack_bit x ((⟨i,hi⟩ : Fin ((regs+1)*w)).castAdd 1)]
    exact hv ⟨i,hi⟩
  · change (pack x).getLsbD ((regs+1)*w) = sg
    rw [show (pack x).getLsbD ((regs+1)*w) = x (Fin.last _) from pack_bit x (Fin.last _)]
    exact hs
end TraceBoundary

namespace TraceBoundary
open SignedTraceCircuit
theorem flatBits_length {k w : Nat} (f : Fin k→BitVec w) :
    (List.flatMap bits (List.ofFn f)).length = k*w := by
  simp [List.length_flatMap,bits,Function.comp_def,List.sum_ofFn]
theorem flatBits_get {k w : Nat} (f : Fin k→BitVec w)
    (i : Fin k) (j : Fin w) :
    (List.flatMap bits (List.ofFn f))[i.val*w+j.val]'(by
      rw [flatBits_length]
      have h := Nat.mul_le_mul_right w (show i.val+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      omega) = (f i).getLsbD j.val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun i=>?_) i
    · simp [List.ofFn_succ,List.flatMap,bits,List.getElem_append_left]
    · simp only [List.ofFn_succ,List.flatMap_cons]
      rw [List.getElem_append_right]
      · have he : i.succ.val*w+j.val-(bits (f 0)).length = i.val*w+j.val := by
          simp [bits,Nat.succ_mul]; omega
        simp only [he]
        exact ih (fun i=>f i.succ) i
      · simp [bits,Nat.succ_mul]
        omega
end TraceBoundary


set_option maxHeartbeats 0 in
theorem traceCore_to_Circuit (H : traceCoreTarget) : traceCircuitTarget := by
  classical
  unfold traceCoreTarget at H
  unfold traceCircuitTarget
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity
  intro processor haltExpr acceptExpr
  obtain ⟨C,d,hC,Hcore⟩ := H registers extraAccesses literals processor haltExpr acceptExpr
  obtain ⟨A,hA⟩ := SignedTraceLocalCompiler.configChecks_uniform
    (regs:=registers) (slots:=slots) (literals:=literals) (fun _=>60) 5 SignedTraceExtra.all_ops haltExpr acceptExpr
  refine ⟨C+A+20,d+5,by omega,?_⟩
  intro w N hN
  intro Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell
  intro constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation
  intro inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight
  obtain ⟨core,coreCheck,runCheck,sortedWires,exitWord,exitSign,hWF,hcheck,hrun,hsort,hexit,hsign,hcost,hcorrect⟩ :=
    Hcore w N hN constants inputWords outputWords initialization outputLocations
  let m := 2+inputSize+core.length
  let pins : Fin m→Nat := fun i=>i.val
  let cc : Fin m := ⟨coreCheck,hcheck⟩
  let rc : Fin m := ⟨runCheck,hrun⟩
  let ex : Fin stateWidth→Fin m := fun i=>⟨exitWord i,hexit i⟩
  let sg : Fin m := ⟨exitSign,hsign⟩
  let sr : Fin padded→Fin accessWidth→Fin m := fun i j=>⟨sortedWires i j,hsort i j⟩
  let po : Fin outputWords→Fin w→Fin m := fun i j=>
    ⟨2+traceBits+stateWidth+1+inputWords*w+i.val*w+j.val,by
       have hi := i.isLt
       have hj := j.isLt
       have hi' := Nat.mul_le_mul_right w (show i.val+1 ≤ outputWords by omega)
       change _ < 2 + (traceBits + (stateWidth+1+(inputWords+outputWords)*w)) + core.length
       rw [Nat.add_mul, Nat.one_mul] at hi'
       rw [Nat.add_mul]
       omega⟩
  let conf : Fin (stateWidth+1)→Fin m := Fin.addCases ex (fun _=>sg)
  let acceptFun (x : Fin m→Bool) : Bool := accepted (SignedTraceLocalCompiler.configDecode (fun i=>x (conf i)))
  have hac : SignedTraceCircuit.realizes (fun x (_ : Fin 1)=>acceptFun x) (A*(w+1)^5) := by
    have hh := SignedTraceCircuit.realizes_comp (SignedTraceCircuit.realizes_input conf) (hA w constants).2
    have he : ∀ cfg : Configuration, SignedTraceLocalCompiler.accepted constants haltExpr acceptExpr cfg = accepted cfg := by
      intro cfg
      have hev : ∀ inputs : List Cell, SignedTraceExpr.evaluate inputs = evaluate inputs := by
        intro inputs
        dsimp only [SignedTraceExpr.evaluate,evaluate]
        apply congrArg (fun f=>WType.elim Cell f)
        funext node
        rcases node with ⟨a,b⟩
        rcases a with i|o <;> rfl
      dsimp only [SignedTraceLocalCompiler.accepted,SignedTraceLocalCompiler.halted,
        SignedTraceLocalCompiler.evalAt,accepted,halted,evalAt,SignedTraceLocalCompiler.cellInputs,registerAt]
      rw [hev]
      rfl
    simp only [Nat.zero_add,he,acceptFun] at hh ⊢
    exact hh
  let runFun (x : Fin m→Bool) : Bool := if N=0 then x cc && acceptFun x else x rc
  let B := if N=0 then A*(w+1)^5+1 else 0
  have hrunFun : SignedTraceCircuit.realizes (fun x (_ : Fin 1)=>runFun x) B := by
    by_cases hz : N=0
    · simpa [runFun,B,hz] using SignedTraceCircuit.realizes_and (TraceGlobal.bit_pin cc) hac
    · simpa [runFun,B,hz] using TraceGlobal.bit_pin rc
  let boundaryFun := TraceBoundary.boundaryCheck runFun ex sr outputLocations po
  have hbf := TraceBoundary.realizes_boundaryCheck runFun hrunFun ex sr outputLocations po
  obtain ⟨boundary,acceptingWire,hwhole,haccept,hbCost,hbEval⟩ :=
    TraceBoundary.attach_boundary core hWF pins (fun i=>i.isLt) boundaryFun hbf
  refine ⟨core,boundary,coreCheck,runCheck,sortedWires,exitWord,exitSign,acceptingWire,exitSign,
     hwhole,hcheck,hrun,hsort,hexit,hsign,haccept,?_,?_,?_,?_⟩
  · change exitSign < 2+inputSize+(core++boundary).length
    rw [List.length_append]
    change exitSign < 2+inputSize+core.length at hsign
    exact lt_of_lt_of_le hsign (by omega)
  · have hp : (w+1)^d ≤ (w+1)^(d+5) := Nat.pow_le_pow_right (by omega) (by omega)
    exact hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_right N (by omega)) hp)
  · have hB := TraceBoundary.boundaryCost 0 padded w outputWords
    have hw0 : 1 ≤ (w+1)^5 := Nat.one_le_pow _ _ (by omega)
    have hp : (w+1)^5 ≤ (w+1)^(d+5) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : (w+1)^2 ≤ (w+1)^(d+5) := Nat.pow_le_pow_right (by omega) (by omega)
    have he : B ≤ (if N=0 then 1 else 0)*(A+1)*(w+1)^(d+5) := by
      by_cases hz : N=0
      · simp only [B,hz,if_true,one_mul]
        calc
          _ ≤ (A+1)*(w+1)^5 := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ hp
      · simp [B,hz]
    have hout := hB.trans (Nat.mul_le_mul_left (8*outputWords*(padded+1)) hp2)
    calc
      boundary.length ≤ B+outputWords*(padded*(w*(2*w+4))+2*w+2) := hbCost
      _ ≤ (if N=0 then 1 else 0)*(A+1)*(w+1)^(d+5)+
           8*outputWords*(padded+1)*(w+1)^(d+5) := Nat.add_le_add he hout
      _ ≤ (C+A+20)*((if N=0 then 1 else 0)+outputWords*(padded+1))*(w+1)^(d+5) := by
        rw [← Nat.add_mul]
        apply Nat.mul_le_mul_right
        have ha : A+1 ≤ C+A+20 := by omega
        have hb : 8 ≤ C+A+20 := by omega
        calc
          _ ≤ (if N=0 then 1 else 0)*(C+A+20) + (C+A+20)*(outputWords*(padded+1)) := by
            apply Nat.add_le_add (Nat.mul_le_mul_left _ ha)
            simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (outputWords*(padded+1)) hb
          _ = _ := by ring
  · intro initialConfig input prescribedOutput pinsL circuitInputs coreWires fullWires checked sorted circuitAccepts circuitNegative acceptingTrace weight t
    obtain ⟨hs,hcheckT,hexitT,hrunT⟩ := hcorrect initialConfig input prescribedOutput t
    change sorted t = List.ofFn (bitonic levels (raw t)) at hs
    change (wordAt (coreWires t) exitWord,wire (coreWires t) exitSign) = traceExit initialConfig t at hexitT
    change (0 < N → wire (coreWires t) runCheck = (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t))) at hrunT
    have hraw : (raw t).length = initRows+N*slots := by
      simp [raw,records,List.length_flatMap,Function.comp_def,List.sum_ofFn,slots]
    have hpad : (raw t).length ≤ padded := by
      rw [hraw]; exact Nat.le_pow_clog (by decide) _
    obtain ⟨hperm,hpair⟩ := TraceBitonic.bitonic_correct key levels (raw t) hpad
    have hp1 : (sorted t).Perm (raw t ++ List.replicate (padded-(raw t).length) (0:Access)) := by rw [hs]; exact hperm
    have hp2 : (sorted t).Pairwise (fun a b=>key a ≤ key b) := by rw [hs]; exact hpair
    have hlen : (circuitInputs t).length = inputSize := by
      change (List.flatMap SignedTraceCircuit.bits (List.ofFn t.1) ++
        List.flatMap SignedTraceCircuit.bits (List.ofFn t.2) ++
        (SignedTraceCircuit.bits initialConfig.1 ++ [initialConfig.2] ++
          List.flatMap SignedTraceCircuit.bits (List.ofFn input) ++
          List.flatMap SignedTraceCircuit.bits (List.ofFn prescribedOutput))).length = _
      simp only [List.length_append,TraceBoundary.flatBits_length,SignedTraceCircuit.bits,List.length_ofFn,List.length_singleton]
      change _ = initRows*accessWidth+N*rowWidth+(stateWidth+1+(inputWords+outputWords)*w)
      rw [Nat.add_mul]; omega
    let x : Fin inputSize→Bool := fun i=>(circuitInputs t)[i.val]'(by rw [hlen]; exact i.isLt)
    have hx : List.ofFn x = circuitInputs t := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        simp [x]
    let y : Fin m→Bool := fun i=>wire (coreWires t) i.val
    have hConfig : SignedTraceLocalCompiler.configDecode (fun i=>y (conf i)) = traceExit initialConfig t := by
      rw [← hexitT]
      apply TraceBoundary.configDecode_pins
      · intro i
        simp only [conf,Fin.addCases_left]
        change (coreWires t).getD (exitWord i) false = (wordAt (coreWires t) exitWord).getLsbD i.val
        exact (SignedTraceCircuit.wordAt_bit _ _ _).symm
      · rw [show Fin.last stateWidth = (0 : Fin 1).natAdd stateWidth from Fin.ext rfl]
        simp only [conf,Fin.addCases_right]
        rfl
    have hRun : runFun y = (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t)) := by
      by_cases hz : N=0
      · have hIO : initialStateOK initialConfig t = true := by
          simp [initialStateOK,hz]
        change (if N=0 then y cc && acceptFun y else y rc) = _
        rw [if_pos hz,hIO]
        change (checked t && accepted (SignedTraceLocalCompiler.configDecode (fun i=>y (conf i)))) = _
        rw [hConfig]; simp
      · change (if N=0 then y cc && acceptFun y else y rc) = _
        rw [if_neg hz]
        exact hrunT (Nat.pos_of_ne_zero hz)
    have hSR : ∀ i : Fin padded, SignedTraceCircuit.pack (fun j=>y (sr i j)) = wordAt (coreWires t) (sortedWires i) := by
      intro i; change SignedTraceCircuit.pack (fun j=>(coreWires t).getD (sortedWires i j) false) = SignedTraceCircuit.wordAt (coreWires t) (sortedWires i); exact (SignedTraceCircuit.wordAt_pack _ _).symm
    have hExWord : SignedTraceCircuit.pack (fun j=>y (ex j)) = (traceExit initialConfig t).1 := by
      rw [← hexitT]
      change SignedTraceCircuit.pack (fun j=>(coreWires t).getD (exitWord j) false) = SignedTraceCircuit.wordAt (coreWires t) exitWord
      exact (SignedTraceCircuit.wordAt_pack _ _).symm
    have hPO : ∀ i : Fin outputWords, SignedTraceCircuit.pack (fun j=>y (po i j)) = prescribedOutput i := by
      intro i
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [show (SignedTraceCircuit.pack (fun j=>y (po i j))).getLsbD k = y (po i ⟨k,hk⟩) from SignedTraceCircuit.pack_bit (fun j=>y (po i j)) ⟨k,hk⟩]
      let pre := List.flatMap SignedTraceCircuit.bits (List.ofFn t.1) ++
        List.flatMap SignedTraceCircuit.bits (List.ofFn t.2) ++
        SignedTraceCircuit.bits initialConfig.1 ++ [initialConfig.2] ++
        List.flatMap SignedTraceCircuit.bits (List.ofFn input)
      have hpre : pre.length = traceBits+stateWidth+1+inputWords*w := by
        simp only [pre,List.length_append,TraceBoundary.flatBits_length,SignedTraceCircuit.bits,List.length_ofFn,List.length_singleton]
        change initRows*accessWidth+N*rowWidth+stateWidth+1+inputWords*w = _
        rfl
      have hci : circuitInputs t = pre ++ List.flatMap SignedTraceCircuit.bits (List.ofFn prescribedOutput) := by
        simp only [circuitInputs,pinsL,pre,List.append_assoc]
        rfl
      have hi := Nat.mul_le_mul_right w (show i.val+1≤outputWords by omega)
      rw [Nat.add_mul,Nat.one_mul] at hi
      have hlt : i.val*w+k < outputWords*w := by omega
      have hsize : inputSize = pre.length+outputWords*w := by
        calc
          _ = (circuitInputs t).length := hlen.symm
          _ = (pre ++ List.flatMap SignedTraceCircuit.bits (List.ofFn prescribedOutput)).length := congrArg List.length hci
          _ = _ := by simp only [List.length_append,TraceBoundary.flatBits_length]
      have hidx : pre.length+i.val*w+k < inputSize := by
        rw [hsize]
        simpa only [Nat.add_assoc] using Nat.add_lt_add_left hlt pre.length
      let q : Fin inputSize := ⟨pre.length+i.val*w+k,hidx⟩
      change (eval (circuitInputs t) core).getD (2+traceBits+stateWidth+1+inputWords*w+i.val*w+k) false = _
      have he : 2+traceBits+stateWidth+1+inputWords*w+i.val*w+k = 2+q.val := by
        simp only [q,hpre]; omega
      rw [he,← hx]
      change (SignedTraceCircuit.eval (List.ofFn x) core).getD (2+q.val) false = _
      rw [SignedTraceCircuit.input_wire]
      change (circuitInputs t)[q.val]'(by rw [hlen]; exact q.isLt) = _
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by rw [hlen]; exact q.isLt),hci,List.getElem?_append_right]
      · have he : q.val-pre.length=i.val*w+k := by simp [q]; omega
        rw [he,List.getElem?_eq_getElem (by rw [TraceBoundary.flatBits_length]; exact hlt)]
        rw [TraceBoundary.flatBits_get prescribedOutput i ⟨k,hk⟩]
      · change pre.length ≤ pre.length+i.val*w+k
        exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    have hOutput : TraceBoundary.outputCheck ex sr outputLocations po y =
        outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (sorted t)) := by
      unfold TraceBoundary.outputCheck outputOK
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [hPO]
      unfold TraceBoundary.outputWord
      cases hl : outputLocations i with
      | inl r =>
        simp only [Sum.elim_inl]
        rw [hExWord]
      | inr a =>
        simp only [Sum.elim_inr,TraceGlobal.lookupBits]
        have hList : (List.ofFn (fun i : Fin padded=>SignedTraceCircuit.pack (fun j=>y (sr i j)))) = sorted t := by
          change _ = List.ofFn (fun i=>wordAt (coreWires t) (sortedWires i))
          congr 1
          funext i; exact hSR i
        rw [hList]
        rfl
    refine ⟨hs,hp1,hp2,hcheckT,hexitT,hrunT,?_,?_⟩
    · have he := hbEval x
      rw [hx] at he
      change circuitAccepts t = boundaryFun y at he
      rw [he]
      change (runFun y && TraceBoundary.outputCheck ex sr outputLocations po y) = _
      rw [hRun,hOutput]
    · change (SignedTraceCircuit.eval (circuitInputs t) (core++boundary)).getD exitSign false = _
      rw [TraceBoundary.prefix_wire _ _ _ _ (by rw [hlen]; exact hsign)]
      exact congrArg Prod.snd hexitT


/- Full exact reviewed endpoint, without changing the source statement. The supporting proofs above are project-local and use only pinned Mathlib/Lean. The cited OpenAI implementation was consulted only for architectural inspiration, never as proof or axiom supplier. No genuine original-paper error with counterexample has been established in this endpoint. -/
set_option maxHeartbeats 4000000 in
theorem traceFullProof :
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        ∃ (core boundary : _root_.List Gate) (coreCheck runCheck : _root_.Nat)
          (sortedWires : _root_.Fin padded → _root_.Fin accessWidth → _root_.Nat)
          (exitWord : _root_.Fin stateWidth → _root_.Nat)
          (exitSign acceptingWire negativeWire : _root_.Nat),
          (wellFormed inputSize (core ++ boundary) ∧
          coreCheck < 2 + inputSize + _root_.List.length core ∧
          runCheck < 2 + inputSize + _root_.List.length core ∧
          (∀ i j, sortedWires i j < 2 + inputSize + _root_.List.length core) ∧
          (∀ i, exitWord i < 2 + inputSize + _root_.List.length core) ∧
          exitSign < 2 + inputSize + _root_.List.length core ∧
          acceptingWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          negativeWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          traceBits + _root_.List.length core ≤ C * N * (w + 1) ^ d ∧
          _root_.List.length boundary ≤
            C * ((if N = 0 then 1 else 0) + outputWords * (padded + 1)) * (w + 1) ^ d ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          let pins := bits initialConfig.1 ++ [initialConfig.2] ++
            _root_.List.flatMap bits (_root_.List.ofFn input) ++
            _root_.List.flatMap bits (_root_.List.ofFn prescribedOutput)
          let circuitInputs (t : Trace) :=
            _root_.List.flatMap bits (_root_.List.ofFn t.1) ++
              _root_.List.flatMap bits (_root_.List.ofFn t.2) ++ pins
          let coreWires (t : Trace) := eval (circuitInputs t) core
          let fullWires (t : Trace) := eval (circuitInputs t) (core ++ boundary)
          let checked (t : Trace) := wire (coreWires t) coreCheck
          let sorted (t : Trace) : _root_.List Access :=
            _root_.List.ofFn (fun i : _root_.Fin padded => wordAt (coreWires t) (sortedWires i))
          let circuitAccepts (t : Trace) := wire (fullWires t) acceptingWire
          let circuitNegative (t : Trace) := wire (fullWires t) negativeWire
          let acceptingTrace (t : Trace) : Prop := circuitAccepts t = true
          let weight (t : Trace) : _root_.Int :=
            if circuitAccepts t then signWeight (circuitNegative t) else 0
          (∀ t : Trace,
            sorted t = _root_.List.ofFn (bitonic levels (raw t)) ∧
            _root_.List.Perm (sorted t)
              (raw t ++ _root_.List.replicate (padded - _root_.List.length (raw t)) (0 : Access)) ∧
            _root_.List.Pairwise (fun a b => key a ≤ key b) (sorted t) ∧
            (checked t = true ↔
              initChecks input t ∧ paddingOK (_root_.List.ofFn t.2) ∧ stepsOK (decode t) ∧
                widthOK (_root_.List.filter present (raw t)) ∧ sortedMemoryOK (sorted t)) ∧
            (wordAt (coreWires t) exitWord, wire (coreWires t) exitSign) = traceExit initialConfig t ∧
            (0 < N → wire (coreWires t) runCheck =
              (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t))) ∧
            (let exit := traceExit initialConfig t
             circuitAccepts t =
               (checked t && initialStateOK initialConfig t && accepted exit &&
                 outputOK prescribedOutput exit (traceMemory (sorted t)))) ∧
            (acceptingTrace t ↔
              ∃ result, execute initialConfig input (traceChoices t) = _root_.Option.some result ∧
                accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true ∧
                represents input t result) ∧
            (¬ acceptingTrace t → weight t = 0) ∧
            (∀ result, execute initialConfig input (traceChoices t) = _root_.Option.some result →
              acceptingTrace t → weight t = signWeight result.1.2)) ∧
          ∀ choices : _root_.List (_root_.Option Word),
            acceptingExecution initialConfig input prescribedOutput choices ↔
              _root_.ExistsUnique (fun t : Trace => traceChoices t = choices ∧ acceptingTrace t))
 := by
  classical
  intro registers extraAccesses literals slots Register inputCount ExprLabel ExprArity Expr Assignment StepLabel StepArity processor haltExpr acceptExpr
  obtain ⟨C,d,hC,H⟩ := traceCore_to_Circuit traceCoreComplete registers extraAccesses literals processor haltExpr acceptExpr
  refine ⟨C,d,hC,?_⟩
  intro w N hN Word stateWidth State Configuration accessWidth Access rowWidth Row Gate eval wellFormed bits wordAt active guesses guess signIn signOut clockIn stateIn stateOut record present writes addr time before after records widthOK linked key bitonic Event registerAt registerState Cell constants evaluate evalAt halted accepted pc runInstruction rowChoice rowHasEvents localStep stepsOK paddingOK sameAddress sortedMemoryOK writeEvent Step Execution OutputLocation inputWords outputWords initialization outputLocations Input Output initCount initRows Trace levels padded raw decode initWrites initChecks initialMemoryAndEvents execute outputOK acceptingExecution traceChoices initialStateOK traceExit traceMemory represents traceBits pinBits inputSize wire signWeight
  obtain ⟨core,boundary,coreCheck,runCheck,sortedWires,exitWord,exitSign,acceptingWire,negativeWire,hWF,hcc,hrc,hsw,hew,hes,haw,hnw,hcost,hcostB,Hcorrect⟩ :=
    H w N hN constants inputWords outputWords initialization outputLocations
  refine ⟨core,boundary,coreCheck,runCheck,sortedWires,exitWord,exitSign,acceptingWire,negativeWire,hWF,hcc,hrc,hsw,hew,hes,haw,hnw,hcost,hcostB,?_⟩
  intro initialConfig input prescribedOutput pins circuitInputs coreWires fullWires checked sorted circuitAccepts circuitNegative acceptingTrace weight
  have HF := traceSemanticForwardExit registers extraAccesses literals processor haltExpr acceptExpr w N hN constants inputWords outputWords initialization outputLocations initialConfig input prescribedOutput
  obtain ⟨HR,HU⟩ := traceSemanticReverse traceSemanticForward registers extraAccesses literals processor haltExpr acceptExpr w N hN constants inputWords outputWords initialization outputLocations initialConfig input prescribedOutput
  let good (t : Trace) : Prop :=
    initChecks input t ∧ paddingOK (List.ofFn t.2) ∧ stepsOK (decode t) ∧ widthOK (List.filter present (raw t)) ∧
    sortedMemoryOK (List.ofFn (bitonic levels (raw t))) ∧ initialStateOK initialConfig t = true ∧
    accepted (traceExit initialConfig t) = true ∧ outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (List.ofFn (bitonic levels (raw t)))) = true
  have HA (t : Trace) : acceptingTrace t ↔ good t := by
    obtain ⟨hso,hperm,hpair,hchk,hex,hrun,hacc,hneg⟩ := Hcorrect initialConfig input prescribedOutput t
    change circuitAccepts t = true ↔ good t
    change circuitAccepts t = (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t) && outputOK prescribedOutput (traceExit initialConfig t) (traceMemory (sorted t))) at hacc
    change sorted t = List.ofFn (bitonic levels (raw t)) at hso
    change checked t = true ↔ _ at hchk
    rw [hacc]
    simp only [Bool.and_eq_true]
    rw [hchk]
    change _ ↔ good t
    dsimp only [good]
    rw [← hso]
    tauto
  constructor
  · intro t
    obtain ⟨hso,hperm,hpair,hchk,hex,hrun,hacc,hneg⟩ := Hcorrect initialConfig input prescribedOutput t
    refine ⟨hso,hperm,hpair,hchk,hex,hrun,hacc,?_,?_,?_⟩
    · constructor
      · intro h
        obtain ⟨res,he,ha,ho,_,hr⟩ := HF t ((HA t).mp h)
        exact ⟨res,he,ha,ho,hr⟩
      · intro h
        exact (HA t).mpr (HR t h)
    · intro h
      change ¬ circuitAccepts t = true at h
      change (if circuitAccepts t then signWeight (circuitNegative t) else 0) = 0
      simp [h]
    · intro result he h
      obtain ⟨res,he',ha,ho,hex',hr⟩ := HF t ((HA t).mp h)
      have eq : res = result := Option.some.inj (he'.symm.trans he)
      subst res
      change circuitAccepts t = true at h
      change circuitNegative t = (traceExit initialConfig t).2 at hneg
      change (if circuitAccepts t then signWeight (circuitNegative t) else 0) = signWeight result.1.2
      rw [h,if_pos rfl,hneg,hex']
  · intro choices
    constructor
    · intro h
      obtain ⟨t,⟨ht,hg⟩,hu⟩ := HU choices h
      refine ⟨t,⟨ht,(HA t).mpr hg⟩,?_⟩
      intro y hy
      exact hu y ⟨hy.1,(HA y).mp hy.2⟩
    · rintro ⟨t,⟨ht,hg⟩,_⟩
      obtain ⟨res,he,ha,ho,_,hr⟩ := HF t ((HA t).mp hg)
      exact ⟨res,by rw [←ht]; exact he,ha,ho⟩


theorem SignedTraceVerification : (
∀ (registers extraAccesses literals : _root_.Nat),
  let slots := extraAccesses + 1
  let Register := _root_.Fin (registers + 1)
  let inputCount := registers + 4 + slots + literals
  let ExprLabel := _root_.Sum (_root_.Fin inputCount) (_root_.Fin 22)
  let ExprArity (label : ExprLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr _ => _root_.Fin 3
  let Expr := _root_.WType ExprArity
  let Assignment := (Register → Expr) × Expr
  let StepLabel := _root_.Sum Assignment (_root_.Sum Expr (_root_.Sum Expr (_root_.Option (Expr × Expr))))
  let StepArity (label : StepLabel) :=
    match label with
    | _root_.Sum.inl _ => _root_.Fin 0
    | _root_.Sum.inr (_root_.Sum.inl _) => _root_.Bool
    | _root_.Sum.inr (_root_.Sum.inr _) => _root_.Unit
  ∀ (processor : _root_.WType StepArity) (haltExpr acceptExpr : Expr),
  ∃ (C d : _root_.Nat), 0 < C ∧
  ∀ (w N : _root_.Nat), N ≤ 2 ^ w →
    let Word := _root_.BitVec w
    let stateWidth := (registers + 1) * w
    let State := _root_.BitVec stateWidth
    let Configuration := State × _root_.Bool
    let accessWidth := 2 + 4 * w
    let Access := _root_.BitVec accessWidth
    let rowWidth := 4 + 2 * w + 2 * stateWidth + slots * accessWidth
    let Row := _root_.BitVec rowWidth
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let eval (inputs : _root_.List _root_.Bool) (gates : _root_.List Gate) :
        _root_.Array _root_.Bool :=
      _root_.List.foldl (fun wires gate =>
        let a := _root_.Array.getD wires gate.2.1 false
        let b := _root_.Array.getD wires gate.2.2 false
        _root_.Array.push wires
          (_root_.Nat.testBit gate.1.val ((if a then 2 else 0) + (if b then 1 else 0))))
        (_root_.List.toArray (false :: true :: inputs)) gates
    let wellFormed (inputCount : _root_.Nat) (gates : _root_.List Gate) : Prop :=
      ∀ pair ∈ _root_.List.zipIdx gates,
        pair.1.2.1 < 2 + inputCount + pair.2 ∧ pair.1.2.2 < 2 + inputCount + pair.2
    let bits {n : _root_.Nat} (x : _root_.BitVec n) :=
      _root_.List.ofFn (fun i : _root_.Fin n => _root_.BitVec.getLsbD x i.val)
    let wordAt {n : _root_.Nat} (wires : _root_.Array _root_.Bool)
        (outputs : _root_.Fin n → _root_.Nat) : _root_.BitVec n :=
      _root_.BitVec.ofNat n
        (_root_.List.foldl (fun value bit =>
          value + if _root_.Array.getD wires (outputs bit) false then 2 ^ bit.val else 0)
          0 (_root_.List.ofFn (fun bit : _root_.Fin n => bit)))
    let active (r : Row) := _root_.BitVec.getLsbD r 0
    let guesses (r : Row) := _root_.BitVec.getLsbD r 1
    let guess (r : Row) : Word := _root_.BitVec.extractLsb' 2 w r
    let signIn (r : Row) := _root_.BitVec.getLsbD r (2 + w)
    let signOut (r : Row) := _root_.BitVec.getLsbD r (3 + w)
    let clockIn (r : Row) : Word := _root_.BitVec.extractLsb' (4 + w) w r
    let stateIn (r : Row) : State := _root_.BitVec.extractLsb' (4 + 2 * w) stateWidth r
    let stateOut (r : Row) : State :=
      _root_.BitVec.extractLsb' (4 + 2 * w + stateWidth) stateWidth r
    let record (r : Row) (j : _root_.Nat) : Access :=
      _root_.BitVec.extractLsb' (4 + 2 * w + 2 * stateWidth + j * accessWidth) accessWidth r
    let present (a : Access) := _root_.BitVec.getLsbD a 0
    let writes (a : Access) := _root_.BitVec.getLsbD a 1
    let addr (a : Access) : Word := _root_.BitVec.extractLsb' 2 w a
    let time (a : Access) : Word := _root_.BitVec.extractLsb' (2 + w) w a
    let before (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 2 * w) w a
    let after (a : Access) : Word := _root_.BitVec.extractLsb' (2 + 3 * w) w a
    let records (r : Row) := _root_.List.ofFn (fun j : _root_.Fin slots => record r j.val)
    let widthOK (as : _root_.List Access) : Prop :=
      _root_.List.length as ≤ N ∧ ∀ pair ∈ _root_.List.zipIdx as,
        _root_.BitVec.toNat (time pair.1) = pair.2
    let linked (r s : Row) : Prop := stateOut r = stateIn s ∧ signOut r = signIn s
    let key (a : Access) : _root_.Nat :=
      ((if present a then 0 else 1) * 2 ^ w + _root_.BitVec.toNat (addr a)) *
        2 ^ w + _root_.BitVec.toNat (time a)
    let bitonic (levels : _root_.Nat) (as : _root_.List Access) :
        _root_.Fin (2 ^ levels) → Access :=
      let initial : _root_.Nat → Access := fun i => _root_.Option.getD (_root_.GetElem?.getElem? as i) 0
      let sorted := _root_.List.foldl (fun previous stage =>
        _root_.List.foldl (fun layer offset i =>
          let partner := _root_.Nat.xor i (2 ^ offset)
          let lo := layer (_root_.Nat.min i partner)
          let hi := layer (_root_.Nat.max i partner)
          let increasing := !_root_.Nat.testBit i (stage + 1)
          let takeSmaller := _root_.Decidable.decide (i < partner) == increasing
          if takeSmaller == _root_.Decidable.decide (key lo ≤ key hi) then lo else hi)
          previous (_root_.List.reverse (_root_.List.range (stage + 1))))
        initial (_root_.List.range levels)
      fun i => sorted i.val
    let Event := Word × Word × _root_.Option Word
    let registerAt (state : State) (r : Register) : Word :=
      _root_.BitVec.extractLsb' (r.val * w) w state
    let registerState (f : Register → Word) : State :=
      _root_.BitVec.ofNat stateWidth
        (_root_.List.foldl (fun packed r =>
          packed + _root_.BitVec.toNat (f r) * 2 ^ (r.val * w))
          0 (_root_.List.ofFn (fun r : Register => r)))
    let Cell := Word × _root_.Bool
    ∀ (constants : _root_.Fin literals → Cell),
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
            | 10 => (a.1 * b.1, false)
            | 11 => (_root_.BitVec.udiv a.1 b.1, false)
            | 12 => (_root_.BitVec.umod a.1 b.1, false)
            | 13 => (0, a.1 == b.1)
            | 14 => (0, _root_.BitVec.ult a.1 b.1)
            | 15 => (0, _root_.BitVec.slt a.1 b.1)
            | 16 => if a.2 then b else c
            | 17 => (if a.2 then 1 else 0, a.2)
            | 18 => (a.1, _root_.BitVec.getLsbD a.1 0)
            | 19 => (_root_.BitVec.ofNat w w, false)
            | 20 => (a.1, a.2 == b.2)
            | _ => (a.1, _root_.BitVec.getLsbD a.1 (_root_.BitVec.toNat b.1)))
      let evalAt (entry : Configuration) (clock instruction : Word)
          (replies : _root_.List Word) : Expr → Cell :=
        let registersAndSign :=
          _root_.List.ofFn (fun r : Register => (registerAt entry.1 r, false)) ++ [(0, entry.2)]
        let replyCells := _root_.List.ofFn (fun i : _root_.Fin slots =>
          match _root_.GetElem?.getElem? replies i.val with
          | _root_.Option.none => ((0 : Word), false)
          | _root_.Option.some response => (response, true))
        evaluate (registersAndSign ++ [(clock, false), (instruction, false)] ++
          replyCells ++ _root_.List.ofFn constants)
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
      let rowChoice (r : Row) : _root_.Option Word :=
        if guesses r then _root_.Option.some (guess r) else _root_.Option.none
      let rowHasEvents (r : Row) (events : _root_.List Event) : Prop :=
        _root_.List.length events ≤ slots ∧
        ∀ j : _root_.Fin slots,
          let a := record r j.val
          match _root_.GetElem?.getElem? events j.val with
          | _root_.Option.none => a = 0
          | _root_.Option.some (address, old, written) =>
            present a = true ∧ addr a = address ∧ before a = old ∧
            writes a = _root_.Option.isSome written ∧ after a = _root_.Option.getD written old
      let localStep (r : Row) (step : _root_.Nat) : Prop :=
        _root_.BitVec.toNat (clockIn r) = step ∧
        (guesses r = false → guess r = 0) ∧
        ∃ events, rowHasEvents r events ∧
          runInstruction (stateIn r, signIn r) (clockIn r) (rowChoice r)
            (fun earlier _ => before (record r (_root_.List.length earlier))) =
            _root_.Option.some ((stateOut r, signOut r), events)
      let stepsOK (run : _root_.List Row) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx run, localStep pair.1 pair.2) ∧
        (∀ pair ∈ _root_.List.zip run (_root_.List.tail run), linked pair.1 pair.2)
      let paddingOK (rows : _root_.List Row) : Prop :=
        (∀ r ∈ rows, active r = false → r = 0) ∧
        (∀ pair ∈ _root_.List.zip rows (_root_.List.tail rows),
          active pair.1 = false → active pair.2 = false)
      let sameAddress (a b : Access) : _root_.Bool :=
        present a && present b && addr a == addr b
      let sortedMemoryOK (sorted : _root_.List Access) : Prop :=
        (∀ pair ∈ _root_.List.zipIdx sorted,
          let (current, i) := pair
          let prev := if i = 0 then (0 : Access)
            else _root_.Option.getD (_root_.GetElem?.getElem? sorted (i - 1)) 0
          present current = true →
            before current = (if sameAddress prev current then after prev else 0))
      let writeEvent (memory : Word → Word) (event : Event) (address : Word) : Word :=
        if address = event.1 then _root_.Option.getD event.2.2 (memory address)
        else memory address
      let Step := Configuration × _root_.Option Word × Word × Configuration × _root_.List Event
      let Execution := Configuration × (Word → Word) × _root_.Nat × _root_.List Step
      let OutputLocation := _root_.Sum Register Word
      ∀ (inputWords outputWords : _root_.Nat)
        (initialization : _root_.List (Word × _root_.Sum Word (_root_.Fin inputWords)))
        (outputLocations : _root_.Fin outputWords → OutputLocation),
        let Input := _root_.Fin inputWords → Word
        let Output := _root_.Fin outputWords → Word
        let initCount := _root_.List.length initialization
        let initRows := _root_.Nat.min N initCount
        let Trace := (_root_.Fin initRows → Access) × (_root_.Fin N → Row)
        let levels := _root_.Nat.clog 2 (initRows + N * slots)
        let padded := 2 ^ levels
        let raw (t : Trace) :=
          _root_.List.ofFn t.1 ++ _root_.List.flatMap records (_root_.List.ofFn t.2)
        let decode (t : Trace) := _root_.List.filter active (_root_.List.ofFn t.2)
        let initWrites (input : Input) : _root_.List (Word × Word) :=
          _root_.List.map (fun (address, source) =>
            (address, _root_.Sum.elim (fun word => word) input source)) initialization
        let initChecks (input : Input) (t : Trace) : Prop :=
          initCount ≤ N ∧
          ∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) (initWrites input),
            present pair.1 = true ∧ writes pair.1 = true ∧
              addr pair.1 = pair.2.1 ∧ after pair.1 = pair.2.2
        let initialMemoryAndEvents (input : Input) : (Word → Word) × _root_.List Event :=
          _root_.List.foldl (fun (memory, events) (address, word) =>
            let event : Event := (address, memory address, _root_.Option.some word)
            (writeEvent memory event, events ++ [event]))
            ((fun _ => 0), []) (initWrites input)
        let execute (initialConfig : Configuration) (input : Input)
            (choices : _root_.List (_root_.Option Word)) : _root_.Option Execution :=
          if initCount ≤ N then
            _root_.List.foldl (fun result choice =>
              _root_.Option.bind result (fun (entry, memory, count, steps) =>
                let clock := _root_.BitVec.ofNat w (_root_.List.length steps)
                _root_.Option.bind
                  (runInstruction entry clock choice
                    (fun earlier address => (_root_.List.foldl writeEvent memory earlier) address))
                  (fun (exit, events) =>
                    let nextCount := count + _root_.List.length events
                    if nextCount ≤ N then
                      _root_.Option.some (exit, _root_.List.foldl writeEvent memory events,
                        nextCount, steps ++ [(entry, choice, clock, exit, events)])
                    else _root_.Option.none)))
              (_root_.Option.some (initialConfig, (initialMemoryAndEvents input).1, initCount, []))
              choices
          else _root_.Option.none
        let outputOK (prescribedOutput : Output) (config : Configuration)
            (memory : Word → Word) : _root_.Bool :=
          _root_.List.all (_root_.List.ofFn (fun i : _root_.Fin outputWords =>
            let word := _root_.Sum.elim (registerAt config.1) memory (outputLocations i)
            word == prescribedOutput i)) (fun b => b)
        let acceptingExecution (initialConfig : Configuration) (input : Input)
            (prescribedOutput : Output) (choices : _root_.List (_root_.Option Word)) : Prop :=
          ∃ result, execute initialConfig input choices = _root_.Option.some result ∧
            accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true
        let traceChoices (t : Trace) := _root_.List.map rowChoice (decode t)
        let initialStateOK (initialConfig : Configuration) (t : Trace) : _root_.Bool :=
          match _root_.List.head? (_root_.List.ofFn t.2) with
          | _root_.Option.none => true
          | _root_.Option.some first =>
              !(active first) || (stateIn first == initialConfig.1 && signIn first == initialConfig.2)
        let traceExit (initialConfig : Configuration) (t : Trace) : Configuration :=
          match _root_.List.getLast? (decode t) with
          | _root_.Option.none => initialConfig
          | _root_.Option.some last => (stateOut last, signOut last)
        let traceMemory (sorted : _root_.List Access) (address : Word) : Word :=
          _root_.List.foldl (fun word a =>
            if present a && addr a == address then after a else word) (0 : Word) sorted
        let represents (input : Input) (t : Trace) (result : Execution) : Prop :=
          let rows := decode t
          let steps := result.2.2.2
          let initEvents := (initialMemoryAndEvents input).2
          _root_.List.length initEvents = initRows ∧
          (∀ pair ∈ _root_.List.zip (_root_.List.ofFn t.1) initEvents,
            let (a, address, old, written) := pair
            present a = true ∧ writes a = true ∧ addr a = address ∧
              before a = old ∧ after a = _root_.Option.getD written old) ∧
          paddingOK (_root_.List.ofFn t.2) ∧
          widthOK (_root_.List.filter present (raw t)) ∧
          _root_.List.length (_root_.List.filter present (raw t)) = result.2.2.1 ∧
          _root_.List.length rows = _root_.List.length steps ∧
          ∀ pair ∈ _root_.List.zip rows steps,
            let (entry, choice, clock, exit, events) := pair.2
            let r := pair.1
            (stateIn r, signIn r) = entry ∧ (stateOut r, signOut r) = exit ∧
              rowChoice r = choice ∧ (guesses r = false → guess r = 0) ∧
              clockIn r = clock ∧ rowHasEvents r events
        let traceBits := initRows * accessWidth + N * rowWidth
        let pinBits := stateWidth + 1 + (inputWords + outputWords) * w
        let inputSize := traceBits + pinBits
        let wire (wires : _root_.Array _root_.Bool) (i : _root_.Nat) :=
          _root_.Array.getD wires i false
        let signWeight (negative : _root_.Bool) : _root_.Int := if negative then -1 else 1
        ∃ (core boundary : _root_.List Gate) (coreCheck runCheck : _root_.Nat)
          (sortedWires : _root_.Fin padded → _root_.Fin accessWidth → _root_.Nat)
          (exitWord : _root_.Fin stateWidth → _root_.Nat)
          (exitSign acceptingWire negativeWire : _root_.Nat),
          (wellFormed inputSize (core ++ boundary) ∧
          coreCheck < 2 + inputSize + _root_.List.length core ∧
          runCheck < 2 + inputSize + _root_.List.length core ∧
          (∀ i j, sortedWires i j < 2 + inputSize + _root_.List.length core) ∧
          (∀ i, exitWord i < 2 + inputSize + _root_.List.length core) ∧
          exitSign < 2 + inputSize + _root_.List.length core ∧
          acceptingWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          negativeWire < 2 + inputSize + _root_.List.length (core ++ boundary) ∧
          traceBits + _root_.List.length core ≤ C * N * (w + 1) ^ d ∧
          _root_.List.length boundary ≤
            C * ((if N = 0 then 1 else 0) + outputWords * (padded + 1)) * (w + 1) ^ d ∧
          ∀ (initialConfig : Configuration) (input : Input) (prescribedOutput : Output),
          let pins := bits initialConfig.1 ++ [initialConfig.2] ++
            _root_.List.flatMap bits (_root_.List.ofFn input) ++
            _root_.List.flatMap bits (_root_.List.ofFn prescribedOutput)
          let circuitInputs (t : Trace) :=
            _root_.List.flatMap bits (_root_.List.ofFn t.1) ++
              _root_.List.flatMap bits (_root_.List.ofFn t.2) ++ pins
          let coreWires (t : Trace) := eval (circuitInputs t) core
          let fullWires (t : Trace) := eval (circuitInputs t) (core ++ boundary)
          let checked (t : Trace) := wire (coreWires t) coreCheck
          let sorted (t : Trace) : _root_.List Access :=
            _root_.List.ofFn (fun i : _root_.Fin padded => wordAt (coreWires t) (sortedWires i))
          let circuitAccepts (t : Trace) := wire (fullWires t) acceptingWire
          let circuitNegative (t : Trace) := wire (fullWires t) negativeWire
          let acceptingTrace (t : Trace) : Prop := circuitAccepts t = true
          let weight (t : Trace) : _root_.Int :=
            if circuitAccepts t then signWeight (circuitNegative t) else 0
          (∀ t : Trace,
            sorted t = _root_.List.ofFn (bitonic levels (raw t)) ∧
            _root_.List.Perm (sorted t)
              (raw t ++ _root_.List.replicate (padded - _root_.List.length (raw t)) (0 : Access)) ∧
            _root_.List.Pairwise (fun a b => key a ≤ key b) (sorted t) ∧
            (checked t = true ↔
              initChecks input t ∧ paddingOK (_root_.List.ofFn t.2) ∧ stepsOK (decode t) ∧
                widthOK (_root_.List.filter present (raw t)) ∧ sortedMemoryOK (sorted t)) ∧
            (wordAt (coreWires t) exitWord, wire (coreWires t) exitSign) = traceExit initialConfig t ∧
            (0 < N → wire (coreWires t) runCheck =
              (checked t && initialStateOK initialConfig t && accepted (traceExit initialConfig t))) ∧
            (let exit := traceExit initialConfig t
             circuitAccepts t =
               (checked t && initialStateOK initialConfig t && accepted exit &&
                 outputOK prescribedOutput exit (traceMemory (sorted t)))) ∧
            (acceptingTrace t ↔
              ∃ result, execute initialConfig input (traceChoices t) = _root_.Option.some result ∧
                accepted result.1 = true ∧ outputOK prescribedOutput result.1 result.2.1 = true ∧
                represents input t result) ∧
            (¬ acceptingTrace t → weight t = 0) ∧
            (∀ result, execute initialConfig input (traceChoices t) = _root_.Option.some result →
              acceptingTrace t → weight t = signWeight result.1.2)) ∧
          ∀ choices : _root_.List (_root_.Option Word),
            acceptingExecution initialConfig input prescribedOutput choices ↔
              _root_.ExistsUnique (fun t : Trace => traceChoices t = choices ∧ acceptingTrace t))
) :=
(by exact traceFullProof)
