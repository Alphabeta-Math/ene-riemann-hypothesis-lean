import Mathlib

set_option maxHeartbeats 2000000

namespace BenesWire
abbrev Gate := Fin 16 × Nat × Nat
def step (w : Array Bool) (g : Gate) : Array Bool :=
  w.push (g.1.val.testBit ((if w.getD g.2.1 false then 2 else 0) +
    (if w.getD g.2.2 false then 1 else 0)))
def eval (w : Array Bool) (gs : List Gate) := gs.foldl step w
def valid (n : Nat) (gs : List Gate) :=
  ∀ p ∈ gs.zipIdx, p.1.2.1 < n+p.2 ∧ p.1.2.2 < n+p.2
def tab (f : Bool → Bool → Bool) : Fin 16 :=
  ⟨(if f false false then 1 else 0) + (if f false true then 2 else 0) +
    (if f true false then 4 else 0) + (if f true true then 8 else 0), by split <;> split <;> split <;> split <;> omega⟩

theorem tab_spec (f : Bool → Bool → Bool) (a b : Bool) :
    (tab f).val.testBit ((if a then 2 else 0) + (if b then 1 else 0)) = f a b := by
  cases a <;> cases b <;> simp only [tab] <;>
    cases h₀ : f false false <;> cases h₁ : f false true <;>
    cases h₂ : f true false <;> cases h₃ : f true true <;> simp [h₀,h₁,h₂,h₃] <;> decide

@[simp] theorem size_eval (w : Array Bool) (gs : List Gate) :
    (eval w gs).size = w.size + gs.length := by
  induction gs generalizing w with
  | nil => simp [eval]
  | cons g gs ih =>
    change (eval (step w g) gs).size = _
    rw [ih]; simp [step]; omega

theorem eval_old (w : Array Bool) (gs : List Gate) (i : Nat) (hi : i < w.size) :
    (eval w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (eval (step w g) gs).getD i false = _
    rw [ih]
    · simp [step, Array.getD, hi, Array.getElem_push_lt] <;> omega
    · simp [step]; omega

theorem eval_append (w : Array Bool) (g h : List Gate) :
    eval w (g ++ h) = eval (eval w g) h := List.foldl_append ..

theorem valid_cons (n : Nat) (g : Gate) (gs : List Gate) :
    valid n (g :: gs) ↔ (g.2.1 < n ∧ g.2.2 < n) ∧ valid (n+1) gs := by
  simp only [valid, List.forall_mem_zipIdx, List.length_cons]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 (by omega)
    · intro i hi
      have hh := h (i+1) (by omega)
      change gs[i].2.1 < n + (0+(i+1)) ∧ gs[i].2.2 < n + (0+(i+1)) at hh
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  · rintro ⟨h₀,h⟩ i hi
    cases i with
    | zero => simpa using h₀
    | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i (by omega)

theorem valid_append (n : Nat) (g h : List Gate) :
    valid n (g ++ h) ↔ valid n g ∧ valid (n+g.length) h := by
  induction g generalizing n with
  | nil => simp [valid]
  | cons a g ih =>
    rw [List.cons_append, valid_cons, valid_cons, ih]
    simp only [List.length_cons]
    have : n+1+g.length = n+(g.length+1) := by omega
    rw [this]
    tauto

theorem gate_value (w : Array Bool) (f : Bool → Bool → Bool) (x y : Nat) :
    (step w (tab f,x,y)).getD w.size false =
      f (w.getD x false) (w.getD y false) := by
  simp only [step, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
  exact tab_spec f _ _

-- A fragment over arbitrary existing wires; all output pins are absolute indices.
structure Frag (n m : Nat) where
  gates : List Gate
  outs : Fin m → Nat
  sound : valid n gates
  bound : ∀ j, outs j < n+gates.length

def Frag.run {n m} (p : Frag n m) (w : Array Bool) : Fin m → Bool :=
  fun j => (eval w p.gates).getD (p.outs j) false

def project (n m : Nat) (p : Fin m → Fin n) : Frag n m where
  gates := []
  outs j := (p j).val
  sound := by simp [valid]
  bound j := by simpa using (p j).isLt

def compose {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k) : Frag n k where
  gates := p.gates ++ q.gates
  outs := q.outs
  sound := (valid_append ..).mpr ⟨p.sound,q.sound⟩
  bound j := by simpa [Nat.add_assoc] using q.bound j

theorem compose_run {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k)
    (w : Array Bool) :
    (compose p q).run w = q.run (eval w p.gates) := by
  funext j
  simp [Frag.run,compose,eval_append]

def oneGate (n : Nat) (f : Bool → Bool → Bool) (x y : Fin n) : Frag n 1 where
  gates := [(tab f,x.val,y.val)]
  outs _ := n
  sound := by simp [valid_cons,valid,x.isLt,y.isLt]
  bound _ := by simp

theorem oneGate_run {n} (w : Array Bool) (hw : w.size=n)
    (f : Bool → Bool → Bool) (x y : Fin n) (j : Fin 1) :
    (oneGate n f x y).run w j = f (w.getD x.val false) (w.getD y.val false) := by
  simp [oneGate,Frag.run,eval]
  have h := gate_value w f x.val y.val
  simpa only [hw, Array.getD_eq_getD_getElem?] using h


inductive Expr (n : Nat)
  | pin : Fin n → Expr n
  | app : (Bool → Bool → Bool) → Expr n → Expr n → Expr n

def Expr.denote {n} (w : Array Bool) : Expr n → Bool
  | .pin i => w.getD i.val false
  | .app f a b => f (a.denote w) (b.denote w)
def Expr.cost {n} : Expr n → Nat
  | .pin _ => 0
  | .app _ a b => a.cost+b.cost+1

def Expr.lift {n} (e : Expr n) (k : Nat) : Expr (n+k) :=
  match e with
  | .pin i => .pin ⟨i.val, by omega⟩
  | .app f a b => .app f (a.lift k) (b.lift k)

theorem Expr.lift_cost {n} (e : Expr n) k : (e.lift k).cost = e.cost := by
  induction e with
  | pin => rfl
  | app f a b ia ib => simp [Expr.lift,Expr.cost,ia,ib]

theorem Expr.lift_denote {n} (e : Expr n) (w : Array Bool) (hw : w.size=n) (g : List Gate) :
    (e.lift g.length).denote (eval w g) = e.denote w := by
  induction e with
  | pin i =>
    apply eval_old
    simpa [hw] using i.isLt
  | app f a b ia ib => simp [Expr.lift,Expr.denote,ia,ib]


-- Expressions over an existing shared array of pins. The word bounds below
-- count gates separately from already compiled operands.
def Expr.and {n} (a b : Expr n) := Expr.app (· && ·) a b
def Expr.or {n} (a b : Expr n) := Expr.app (· || ·) a b
def Expr.xor {n} (a b : Expr n) := Expr.app Bool.xor a b
def Expr.mux {n} (c a b : Expr n) :=
  Expr.or (Expr.and c a) (Expr.app (fun x y => !x && y) c b)
theorem Expr.mux_denote {n} (c a b : Expr n) (w : Array Bool) :
    (c.mux a b).denote w = if c.denote w then a.denote w else b.denote w := by
  simp [Expr.mux,Expr.and,Expr.or,Expr.denote]; cases c.denote w <;> simp

def eqWord {n} (one : Expr n) (xs : List (Expr n × Expr n)) : Expr n :=
  xs.foldr (fun p v => Expr.app (· && ·) (Expr.app (· == ·) p.1 p.2) v) one

theorem eqWord_correct {n} (one : Expr n) (xs : List (Expr n × Expr n)) (w : Array Bool)
    (ho : one.denote w = true) :
    (eqWord one xs).denote w = true ↔ ∀ p ∈ xs, p.1.denote w = p.2.denote w := by
  induction xs with
  | nil => simp [eqWord,ho]
  | cons p xs ih =>
    change ((p.1.denote w == p.2.denote w) && (eqWord one xs).denote w) = true ↔ _
    simp [ih]


theorem Expr.denote_old {n} (e : Expr n) (w : Array Bool) (g : List Gate)
    (hN : n ≤ w.size) : e.denote (eval w g) = e.denote w := by
  induction e with
  | pin i => exact eval_old _ _ _ (by omega)
  | app f a b ia ib => simp [Expr.denote,ia,ib]

theorem Expr.compile {n} (e : Expr n) :
    ∀ N (hN : n ≤ N), ∃ p : Frag N 1, p.gates.length ≤ e.cost ∧
    ∀ w, w.size = N → p.run w 0 = e.denote w := by
  induction e with
  | pin i =>
    intro N hN
    refine ⟨project N 1 (fun _ => ⟨i.val, by omega⟩), by simp [project,Expr.cost], ?_⟩
    intro w hw; rfl
  | app f a b ia ib =>
    intro N hN
    obtain ⟨p,hp,ep⟩ := ia N hN
    obtain ⟨q,hq,eq⟩ := ib (N+p.gates.length) (by omega)
    let n' := N+p.gates.length+q.gates.length
    let x : Fin n' := ⟨p.outs 0, by have := p.bound 0; dsimp [n']; omega⟩
    let y : Fin n' := ⟨q.outs 0, by exact q.bound 0⟩
    let r := oneGate n' f x y
    let t := compose p (compose q r)
    refine ⟨t, ?_, ?_⟩
    · simp [t,r,compose,oneGate,Expr.cost]; omega
    · intro w hw
      rw [show t = compose p (compose q r) by rfl, compose_run, compose_run]
      have hw' : (eval w p.gates).size = N+p.gates.length := by simp [hw]
      have hw'' : (eval (eval w p.gates) q.gates).size = n' := by simp [hw,n']
      rw [show r = oneGate n' f x y by rfl, oneGate_run _ hw'']
      have hx : (eval (eval w p.gates) q.gates).getD x.val false = a.denote w := by
        rw [eval_old _ _ _ (by dsimp [x]; rw [hw']; exact p.bound 0)]
        exact ep w hw
      have hy : (eval (eval w p.gates) q.gates).getD y.val false = b.denote w := by
        change q.run (eval w p.gates) 0 = _
        rw [eq _ hw']
        exact Expr.denote_old b w p.gates (by omega)
      simp [Expr.denote,hx,hy]
theorem eqWord_cost {n} (one : Expr n) (xs : List (Expr n × Expr n)) :
    (eqWord one xs).cost = one.cost + (xs.map (fun p => p.1.cost+p.2.cost+2)).sum := by
  induction xs with
  | nil => simp [eqWord]
  | cons p xs ih =>
    change p.1.cost+p.2.cost+1+(eqWord one xs).cost+1 = _
    simp [ih]; omega

-- Scan an explicit finite table of predicate/value pins, choosing first match.
-- A fixed output bit needs only two conjunctions and one OR per row.
def scan {n} (z : Expr n) (rows : List (Expr n × Expr n)) : Expr n :=
  rows.foldr (fun p acc => p.1.mux p.2 acc) z

def scanVal (z : Bool) (rows : List (Bool × Bool)) : Bool :=
  rows.foldr (fun p acc => if p.1 then p.2 else acc) z

theorem scan_correct {n} (z : Expr n) (rows : List (Expr n × Expr n)) (w : Array Bool) :
    (scan z rows).denote w = scanVal (z.denote w) (rows.map (fun p => (p.1.denote w,p.2.denote w))) := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    change (p.1.mux p.2 (scan z rows)).denote w = _
    rw [Expr.mux_denote,ih]; rfl

theorem scanVal_unique (z b : Bool) (rows : List (Bool × Bool))
    (hit : (true,b) ∈ rows) (all : ∀ p ∈ rows, p.1 = true → p.2 = b) :
    scanVal z rows = b := by
  induction rows with
  | nil => simp at hit
  | cons p rows ih =>
    by_cases h : p.1 = true
    · simp [scanVal,h,all p (by simp) h]
    · have hr : (true,b) ∈ rows := by
        rcases List.mem_cons.mp hit with he | he
        · subst p; simp at h
        · exact he
      change (if p.1 then p.2 else scanVal z rows) = b
      rw [if_neg h]
      exact ih hr (fun p hp => all p (by simp [hp]))

theorem scan_cost {n} (z : Expr n) (rows : List (Expr n × Expr n)) :
    (scan z rows).cost = z.cost + (rows.map (fun p => 2*p.1.cost+p.2.cost+3)).sum := by
  induction rows with
  | nil => simp [scan]
  | cons p rows ih =>
    change (p.1.mux p.2 (scan z rows)).cost = _
    simp [Expr.mux,Expr.or,Expr.and,Expr.cost,ih]; omega


def unsignedValue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2^bs.length else 0) + unsignedValue bs
theorem unsignedValue_bound (bs : List Bool) : unsignedValue bs < 2^bs.length := by
  induction bs with
  | nil => simp [unsignedValue]
  | cons b bs ih =>
    simp only [unsignedValue,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

-- MSB first comparison; input bits are shared pins in the intended use.
def lessWord {n} (zero : Expr n) (rows : List (Expr n × Expr n)) : Expr n :=
  rows.foldr (fun p acc => Expr.or (Expr.app (fun x y => !x && y) p.1 p.2)
    (Expr.and (Expr.app (· == ·) p.1 p.2) acc)) zero

theorem lessWord_correct {n} (zero : Expr n) (rows : List (Expr n × Expr n))
    (w : Array Bool) (hz : zero.denote w = false) :
    (lessWord zero rows).denote w = decide
      (unsignedValue (rows.map (fun p => p.1.denote w)) <
       unsignedValue (rows.map (fun p => p.2.denote w))) := by
  induction rows with
  | nil => simp [lessWord,unsignedValue,hz]
  | cons p rows ih =>
    have h₁ := unsignedValue_bound (rows.map (fun p => p.1.denote w))
    have h₂ := unsignedValue_bound (rows.map (fun p => p.2.denote w))
    change ((!p.1.denote w && p.2.denote w) ||
      ((p.1.denote w == p.2.denote w) && (lessWord zero rows).denote w)) = _
    rw [ih]
    simp only [List.map_cons,unsignedValue,List.length_map] at *
    cases ha : p.1.denote w <;> cases hb : p.2.denote w <;> simp [ha,hb] <;> omega

theorem lessWord_cost {n} (z : Expr n) (rows : List (Expr n × Expr n)) :
    (lessWord z rows).cost = z.cost + (rows.map (fun p => 2*p.1.cost+2*p.2.cost+4)).sum := by
  induction rows with
  | nil => simp [lessWord]
  | cons p rows ih =>
    change (Expr.or (Expr.app (fun x y => !x && y) p.1 p.2)
    (Expr.and (Expr.app (· == ·) p.1 p.2) (lessWord z rows))).cost = _
    simp [Expr.or,Expr.and,Expr.cost,ih]; omega
end BenesWire



namespace BenesWire
def retain {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k) : Frag n (m+k) where
  gates := p.gates ++ q.gates
  outs := Fin.addCases p.outs q.outs
  sound := (valid_append ..).mpr ⟨p.sound,q.sound⟩
  bound j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left,List.length_append]
      have := p.bound i; omega
    · simp only [Fin.addCases_right,List.length_append]
      have := q.bound i; omega

theorem retain_left {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k)
    (a : Array Bool) (ha : a.size = n) (i : Fin m) :
    (retain p q).run a (Fin.castAdd k i) = p.run a i := by
  simp only [Frag.run,retain,Fin.addCases_left,eval_append]
  apply eval_old
  rw [size_eval,ha]
  exact p.bound i

theorem retain_right {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k)
    (a : Array Bool) (i : Fin k) :
    (retain p q).run a (Fin.natAdd m i) = q.run (eval a p.gates) i := by
  simp [Frag.run,retain,eval_append]

theorem batchExpr {n m B : Nat} (e : Fin m → Expr n) (hc : ∀ i, (e i).cost ≤ B) :
    ∀ N (hN : n ≤ N), ∃ p : Frag N m, p.gates.length ≤ m*B ∧
      ∀ w, w.size=N → ∀ i, p.run w i = (e i).denote w := by
  induction m with
  | zero =>
    intro N hN
    refine ⟨project N 0 (fun i => i.elim0), by simp [project], ?_⟩
    intro w hw i; exact i.elim0
  | succ m ih =>
    intro N hN
    obtain ⟨p,hp,ep⟩ := ih (fun i => e (Fin.castSucc i)) (fun i => hc (Fin.castSucc i)) N hN
    obtain ⟨q,hq,eq⟩ := (e (Fin.last m)).compile (N+p.gates.length) (by omega)
    refine ⟨retain p q, ?_, ?_⟩
    · have h := hc (Fin.last m)
      simp [retain,Nat.succ_mul]; omega
    · intro w hw i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have he : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
        change (retain p q).run w (Fin.last m) = _
        conv_lhs => rw [he]
        rw [retain_right, eq _ (by simp [hw])]
        exact Expr.denote_old _ _ _ (by omega)
      · exact (retain_left p q w hw i).trans (ep w hw i)

end BenesWire

namespace BenesWire
-- Finite lookup contracts work for forward addresses and inverse scan alike:
-- for forward scan match the fixed row index; inverse scan matches its value.
def lookupBit {n} (z one : Expr n) (rows : List (List (Expr n × Expr n) × Expr n)) :=
  scan z (rows.map (fun p => (eqWord one p.1,p.2)))

theorem lookupBit_correct {n} (z one : Expr n)
    (rows : List (List (Expr n × Expr n) × Expr n)) (w : Array Bool)
    (b : Bool) (ho : one.denote w = true)
    (hit : ∃ p ∈ rows, (∀ x ∈ p.1, x.1.denote w = x.2.denote w) ∧ p.2.denote w = b)
    (all : ∀ p ∈ rows, (∀ x ∈ p.1, x.1.denote w = x.2.denote w) → p.2.denote w = b) :
    (lookupBit z one rows).denote w = b := by
  unfold lookupBit
  rw [scan_correct]
  apply scanVal_unique
  · obtain ⟨p,hp,hq,hb⟩ := hit
    apply List.mem_map.mpr
    refine ⟨(eqWord one p.1,p.2), List.mem_map.mpr ⟨p,hp,rfl⟩, ?_⟩
    simp [(eqWord_correct one p.1 w ho).mpr hq,hb]
  · intro p hp hh
    obtain ⟨r,hr,hrp⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,htr⟩ := List.mem_map.mp hr
    subst r; subst p
    exact all t ht ((eqWord_correct one t.1 w ho).mp hh)

theorem lookupBit_cost {n} (z one : Expr n)
    (rows : List (List (Expr n × Expr n) × Expr n))
    (hz : z.cost=0) (ho : one.cost=0)
    (k : Nat) (h : ∀ p ∈ rows, p.1.length ≤ k ∧ p.2.cost=0 ∧
      ∀ x ∈ p.1, x.1.cost=0 ∧ x.2.cost=0) :
    (lookupBit z one rows).cost ≤ rows.length*(4*k+3) := by
  unfold lookupBit
  rw [scan_cost,hz,Nat.zero_add,List.map_map]
  induction rows with
  | nil => simp
  | cons p rows ih =>
    have hp := h p (by simp)
    have hr : ∀ q ∈ rows, q.1.length ≤ k ∧ q.2.cost=0 ∧
        ∀ x ∈ q.1, x.1.cost=0 ∧ x.2.cost=0 := fun q hq => h q (by simp [hq])
    have he : (eqWord one p.1).cost = 2*p.1.length := by
      rw [eqWord_cost,ho,Nat.zero_add]
      have ht : ∀ x ∈ p.1, x.1.cost+x.2.cost+2 = 2 := by
        intro x hx; have := hp.2.2 x hx; omega
      have hm : p.1.map (fun x => x.1.cost+x.2.cost+2) = p.1.map (fun _ => 2) := by
        apply List.map_congr_left; exact ht
      rw [hm]; simp [Nat.mul_comm]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,he,hp.2.1]
    have hi := ih hr
    have hk := hp.1
    rw [Nat.add_mul,Nat.one_mul]
    omega
end BenesWire

namespace BenesWire
def pairs {N k} (x y : Fin k → Fin N) : List (Expr N × Expr N) :=
  List.ofFn (fun i => (Expr.pin (x i), Expr.pin (y i)))

theorem pairs_correct {N k} (x y : Fin k → Fin N) (w : Array Bool) :
    (∀ p ∈ pairs x y, p.1.denote w = p.2.denote w) ↔
    (∀ i, w.getD (x i).val false = w.getD (y i).val false) := by
  simp [pairs,List.mem_ofFn,Expr.denote]

def lookupRows {N k} (a : Fin k → Fin N) (keys : BitVec k → Fin k → Fin N)
    (v : BitVec k → Fin N) : List (List (Expr N × Expr N) × Expr N) :=
  (List.ofFn (fun x : Fin (2^k) => BitVec.ofNat k x.val)).map (fun x => (pairs a (keys x), Expr.pin (v x)))

theorem lookupRows_correct {N k} (a : Fin k → Fin N)
    (keys : BitVec k → Fin k → Fin N) (v : BitVec k → Fin N)
    (z one : Fin N) (w : Array Bool) (ho : w.getD one.val false = true)
    (target : BitVec k) (rowKey : BitVec k → BitVec k)
    (keyInj : Function.Injective rowKey)
    (ha : ∀ i, w.getD (a i).val false = (rowKey target).getLsbD i.val)
    (hk : ∀ x i, w.getD (keys x i).val false = (rowKey x).getLsbD i.val) :
    (lookupBit (.pin z) (.pin one) (lookupRows a keys v)).denote w =
      w.getD (v target).val false := by
  apply lookupBit_correct (Expr.pin z) (Expr.pin one) _ w _ (by exact ho)
  · refine ⟨(pairs a (keys target), .pin (v target)), ?_, ?_, rfl⟩
    · apply List.mem_map.mpr
      refine ⟨target, ?_, rfl⟩
      apply List.mem_ofFn.mpr
      exact ⟨⟨target.toNat,target.toFin.isLt⟩, by simp⟩
    · apply (pairs_correct ..).mpr
      intro i; rw [ha,hk]
  · intro p hp h
    obtain ⟨x,hx,hpx⟩ := List.mem_map.mp hp
    subst p
    have hh := (pairs_correct a (keys x) w).mp h
    have he : rowKey target = rowKey x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hhi := hh ⟨i,hi⟩
      rw [ha,hk] at hhi
      exact hhi
    have hs := keyInj he
    subst x
    rfl

theorem lookupRows_cost {N k} (a : Fin k → Fin N)
    (keys : BitVec k → Fin k → Fin N) (v : BitVec k → Fin N) (z one : Fin N) :
    (lookupBit (.pin z) (.pin one) (lookupRows a keys v)).cost ≤ 2^k*(4*k+3) := by
  have hl : (lookupRows a keys v).length = 2^k := by simp [lookupRows]
  rw [← hl]
  apply lookupBit_cost _ _ _ rfl rfl
  intro p hp
  obtain ⟨x,hx,hpx⟩ := List.mem_map.mp hp
  subst p
  simp [pairs,Expr.cost,List.mem_ofFn]

end BenesWire

namespace BenesWire
def rowPin (m n : Nat) (i : Fin m) (j : Fin n) : Fin (2+m*n) :=
  ⟨2+i.val*n+j.val, by
    have h : i.val*n+j.val < (i.val+1)*n := by rw [Nat.add_mul]; omega
    have h' : (i.val+1)*n ≤ m*n := Nat.mul_le_mul_right _ i.isLt
    omega⟩

def rowInputs {m n} (f : Fin m → Fin n → Bool) : Array Bool :=
  (false :: true :: (List.ofFn (fun i => List.ofFn (f i))).flatten).toArray

theorem rowInputs_flat {m n} (f : Fin m → Fin n → Bool) (hn : 0<n) :
    (List.ofFn (fun i => List.ofFn (f i))).flatten = List.ofFn (fun k : Fin (m*n) =>
      f ⟨k.val/n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩ ⟨k.val%n,Nat.mod_lt _ hn⟩) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  congr 1
  · ext
    change i.val = (i.val*n+j.val)/n
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt]
    simp
  · ext
    change j.val = (i.val*n+j.val)%n
    simp [Nat.mod_eq_of_lt j.isLt]

theorem rowInputs_size {m n} (f : Fin m → Fin n → Bool) :
    (rowInputs f).size = 2+m*n := by
  by_cases hn : 0<n
  · unfold rowInputs; rw [rowInputs_flat f hn]; simp; omega
  · have he : n=0 := by omega
    subst n; simp [rowInputs]

theorem rowInputs_bit {m n} (f : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (rowInputs f).getD (rowPin m n i j).val false = f i j := by

  have hn : 0<n := Nat.zero_lt_of_lt j.isLt
  have h : i.val*n+j.val < m*n := by
    have h1 : i.val*n+j.val < (i.val+1)*n := by rw [Nat.add_mul]; omega
    exact h1.trans_le (Nat.mul_le_mul_right _ i.isLt)
  unfold rowInputs
  rw [rowInputs_flat f hn]
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray]
  have hidx : (rowPin m n i j).val = (i.val*n+j.val+1)+1 := by simp [rowPin]; omega
  rw [hidx]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp only [List.getElem_ofFn,Option.getD_some]
  congr 1
  · ext
    change (i.val*n+j.val)/n = i.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt]; simp
  · ext
    change (i.val*n+j.val)%n = j.val
    simp [Nat.mod_eq_of_lt j.isLt]
end BenesWire

namespace BenesWire
theorem unsignedValue_bits {k} (x : BitVec k) :
    unsignedValue (List.ofFn (fun i : Fin k => x.getMsbD i.val)) = x.toNat := by
  induction k with
  | zero => simp [unsignedValue,BitVec.of_length_zero]
  | succ k ih =>
    obtain ⟨y,b,rfl⟩ : ∃ (y : BitVec k) (b : Bool), x = BitVec.cons b y :=
      ⟨x.setWidth k,x.msb,(BitVec.cons_msb_setWidth x).symm⟩
    rw [List.ofFn_succ,BitVec.toNat_cons']
    simp [unsignedValue,BitVec.toNat_cons',ih,Nat.shiftLeft_eq]
    cases b <;> simp

theorem lessWord_BitVec {N k} (z : Fin N) (a b : Fin k → Fin N) (w : Array Bool)
    (x y : BitVec k) (hz : w.getD z.val false = false)
    (ha : ∀ i, w.getD (a i).val false = x.getMsbD i.val)
    (hb : ∀ i, w.getD (b i).val false = y.getMsbD i.val) :
    (lessWord (.pin z) (pairs a b)).denote w = decide (x.toNat < y.toNat) := by
  rw [lessWord_correct (Expr.pin z) (pairs a b) w (by exact hz)]
  simp [pairs,List.map_ofFn,Function.comp_def,Expr.denote,ha,hb,unsignedValue_bits]
end BenesWire

namespace BenesWire
theorem wordLookup {N k} (z one : Fin N) (a : Fin k → Fin N)
    (keys values : BitVec k → Fin k → Fin N) :
    ∃ p : Frag N k, p.gates.length ≤ k*(2^k*(4*k+3)) ∧
    ∀ w, w.size=N → w.getD one.val false = true →
    ∀ target (rowKey : BitVec k → BitVec k), Function.Injective rowKey →
    (∀ i, w.getD (a i).val false = (rowKey target).getLsbD i.val) →
    (∀ x i, w.getD (keys x i).val false = (rowKey x).getLsbD i.val) →
    ∀ i, p.run w i = w.getD (values target i).val false := by
  let e (i : Fin k) := lookupBit (.pin z) (.pin one) (lookupRows a keys (fun x => values x i))
  obtain ⟨p,hp,ep⟩ := batchExpr e (fun i => lookupRows_cost a keys (fun x => values x i) z one) N (le_refl N)
  refine ⟨p,hp,?_⟩
  intro w hw ho target rowKey hinj ha hk i
  rw [ep w hw i]
  exact lookupRows_correct a keys (fun x => values x i) z one w ho target rowKey hinj ha hk

def constPins {N k} (z one : Fin N) (x : BitVec k) (i : Fin k) : Fin N :=
  if x.getLsbD i.val then one else z

theorem constPins_correct {N k} (z one : Fin N) (w : Array Bool)
    (hz : w.getD z.val false = false) (ho : w.getD one.val false = true)
    (x : BitVec k) (i : Fin k) :
    w.getD (constPins z one x i).val false = x.getLsbD i.val := by
  simp [constPins]; split <;> simp_all

-- A single fixed forward lookup or inverse lookup: independent of actual
-- permutation bits when selecting the circuit; invalid tables remain total.
theorem lookupForward {N k} (z one : Fin N) (a : Fin k → Fin N)
    (table : BitVec k → Fin k → Fin N) :
    ∃ p : Frag N k, p.gates.length ≤ k*(2^k*(4*k+3)) ∧
    ∀ w, w.size=N → w.getD z.val false = false → w.getD one.val false = true →
    ∀ x (f : BitVec k → BitVec k),
    (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
    (∀ y i, w.getD (table y i).val false = (f y).getLsbD i.val) →
    ∀ i, p.run w i = (f x).getLsbD i.val := by
  obtain ⟨p,hp,ep⟩ := wordLookup z one a (constPins z one) table
  refine ⟨p,hp,?_⟩
  intro w hw hz ho x f ha hf i
  rw [ep w hw ho x id Function.injective_id ha (constPins_correct z one w hz ho) i]
  exact hf x i

theorem lookupInverse {N k} (z one : Fin N) (a : Fin k → Fin N)
    (table : BitVec k → Fin k → Fin N) :
    ∃ p : Frag N k, p.gates.length ≤ k*(2^k*(4*k+3)) ∧
    ∀ w, w.size=N → w.getD z.val false = false → w.getD one.val false = true →
    ∀ x (π : BitVec k ≃ BitVec k),
    (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
    (∀ y i, w.getD (table y i).val false = (π y).getLsbD i.val) →
    ∀ i, p.run w i = (π.symm x).getLsbD i.val := by
  obtain ⟨p,hp,ep⟩ := wordLookup z one a table (constPins z one)
  refine ⟨p,hp,?_⟩
  intro w hw hz ho x π ha hf i
  rw [ep w hw ho (π.symm x) π π.injective (by simpa using ha) hf i]
  exact constPins_correct z one w hz ho (π.symm x) i

end BenesWire

namespace BenesWire
def flipWord {k} (x : BitVec k) : BitVec k := x ^^^ BitVec.ofNat k 1

theorem flipWord_bit {k} (x : BitVec k) (i : Fin k) :
    (flipWord x).getLsbD i.val = if i.val=0 then !x.getLsbD i.val else x.getLsbD i.val := by
  simp only [flipWord,BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,i.isLt,decide_true,Bool.true_and]
  by_cases h : i.val=0
  · simp [h]
  · have ht : Nat.testBit 1 i.val = false := by
      cases ht : Nat.testBit 1 i.val <;> simp_all [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [h,ht]

theorem makeFlip {N k} (a : Fin k → Fin N) :
    ∃ p : Frag N k, p.gates.length ≤ k ∧
    ∀ w, w.size=N → ∀ x : BitVec k,
      (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
      ∀ i, p.run w i = (flipWord x).getLsbD i.val := by
  let e (i : Fin k) : Expr N :=
    if i.val=0 then .app (fun x _ => !x) (.pin (a i)) (.pin (a i)) else .pin (a i)
  have hc : ∀ i, (e i).cost ≤ 1 := by intro i; simp [e]; split <;> simp [Expr.cost]
  obtain ⟨p,hp,ep⟩ := batchExpr e hc N (le_refl _)
  refine ⟨p,by simpa using hp,?_⟩
  intro w hw x ha i
  rw [ep w hw,flipWord_bit]
  dsimp [e]; split <;> simp [ha,Expr.denote]

def WordSpec {N k} (z one : Fin N) (a : Fin k → Fin N)
    (table : BitVec k → Fin k → Fin N)
    (F : (BitVec k ≃ BitVec k) → BitVec k → BitVec k)
    (B : Nat) : Prop :=
  ∃ p : Frag N k, p.gates.length ≤ B ∧
    ∀ w, w.size=N → w.getD z.val false = false → w.getD one.val false = true →
    ∀ x (π : BitVec k ≃ BitVec k),
    (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
    (∀ y i, w.getD (table y i).val false = (π y).getLsbD i.val) →
    ∀ i, p.run w i = (F π x).getLsbD i.val

def liftPin {N m} (p : Frag N m) (i : Fin N) : Fin (N+p.gates.length) :=
  ⟨i.val,by omega⟩
def outPin {N m} (p : Frag N m) (i : Fin m) : Fin (N+p.gates.length) :=
  ⟨p.outs i,p.bound i⟩

theorem WordSpec.comp {k} (F G : (BitVec k ≃ BitVec k) → BitVec k → BitVec k)
    (B C : Nat)
    (hF : ∀ N z one a table, WordSpec (N:=N) z one a table F B)
    (hG : ∀ N z one a table, WordSpec (N:=N) z one a table G C) :
    ∀ N z one a table, WordSpec (N:=N) z one a table (fun π => G π ∘ F π) (B+C) := by
  intro N z one a table
  obtain ⟨p,hp,ep⟩ := hF N z one a table
  obtain ⟨q,hq,eq⟩ := hG (N+p.gates.length) (liftPin p z) (liftPin p one)
    (outPin p) (fun x i => liftPin p (table x i))
  refine ⟨compose p q,by simp [compose]; omega,?_⟩
  intro w hw hz ho x π hx ht i
  rw [compose_run]
  have hw' : (eval w p.gates).size = N+p.gates.length := by simp [hw]
  have hkeep (i : Fin N) :
      (eval w p.gates).getD (liftPin p i).val false = w.getD i.val false :=
    eval_old _ _ _ (by rw [hw]; exact i.isLt)
  apply eq _ hw' (by rw [hkeep]; exact hz) (by rw [hkeep]; exact ho) (F π x) π
  · intro j; exact ep w hw hz ho x π hx ht j
  · intro y j; rw [hkeep]; exact ht y j

theorem specForward {k} : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) (fun π x => π x) (k*(2^k*(4*k+3))) := by
  intro N z one a table
  obtain ⟨p,hp,ep⟩ := lookupForward z one a table
  exact ⟨p,hp,fun w hw hz ho x π hx ht => ep w hw hz ho x π hx ht⟩

theorem specInverse {k} : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) (fun π x => π.symm x) (k*(2^k*(4*k+3))) :=
  fun _ z one a table => lookupInverse z one a table

theorem specFlip {k} : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) (fun _π x => flipWord x) k := by
  intro N z one a table
  obtain ⟨p,hp,ep⟩ := makeFlip a
  exact ⟨p,hp,fun w hw _ _ x _π hx _ht => ep w hw x hx⟩

end BenesWire

namespace BenesWire
def orbitStep {k} (π : BitVec k ≃ BitVec k) (a : BitVec k) :=
  flipWord (π.symm (flipWord (π a)))
def orbitBudget (k : Nat) := k*(2^k*(4*k+3))+k+k*(2^k*(4*k+3))+k
theorem specOrbitStep {k} : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) orbitStep (orbitBudget k) := by
  exact WordSpec.comp _ _ _ _
    (WordSpec.comp _ _ _ _ (WordSpec.comp _ _ _ _ specForward specFlip) specInverse)
    specFlip

theorem specId {k} : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) (fun _π x => x) 0 := by
  intro N z one a table
  refine ⟨project N k a,by simp [project],?_⟩
  intro w hw hz ho x π hx ht i
  exact hx i

theorem specIter {k} (t : Nat) : ∀ N z one a table, WordSpec (N:=N) z one a table
    (k:=k) (fun π x => (orbitStep π)^[t] x) (t*orbitBudget k) := by
  induction t with
  | zero => simpa using (specId (k:=k))
  | succ t ih =>
    have h := WordSpec.comp _ _ _ _ ih (specOrbitStep (k:=k))
    rw [Nat.succ_mul]
    simpa only [Function.iterate_succ'] using h

end BenesWire

namespace BenesWire
theorem lessWord_pin_cost {N k} (z : Fin N) (a b : Fin k → Fin N) :
    (lessWord (.pin z) (pairs a b)).cost = 4*k := by
  rw [lessWord_cost]
  simp [Expr.cost,pairs,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem minWord {N k} (z : Fin N) (a b : Fin k → Fin N) :
    ∃ p : Frag N k, p.gates.length ≤ k*(8*k+3) ∧
    ∀ w, w.size=N → w.getD z.val false = false →
    ∀ x y : BitVec k,
    (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
    (∀ i, w.getD (b i).val false = y.getLsbD i.val) →
    ∀ i, p.run w i = (if x.toNat < y.toNat then x else y).getLsbD i.val := by
  let c := lessWord (.pin z) (pairs (a ∘ Fin.rev) (b ∘ Fin.rev))
  let e (i : Fin k) := c.mux (.pin (a i)) (.pin (b i))
  have hc : c.cost = 4*k := lessWord_pin_cost ..
  have h : ∀ i, (e i).cost ≤ 8*k+3 := by
    intro i
    simp [e,Expr.mux,Expr.or,Expr.and,Expr.cost,hc]; omega
  obtain ⟨p,hp,ep⟩ := batchExpr e h N (le_refl N)
  refine ⟨p,hp,?_⟩
  intro w hw hz x y hx hy i
  rw [ep w hw]
  have hcmp : c.denote w = decide (x.toNat < y.toNat) := by
    apply lessWord_BitVec z _ _ w _ _ hz
    · intro j
      rw [Function.comp_apply,hx,BitVec.getMsbD_eq_getLsbD]
      simp [j.isLt,Fin.rev] <;> congr 1 <;> omega
    · intro j
      rw [Function.comp_apply,hy,BitVec.getMsbD_eq_getLsbD]
      simp [j.isLt,Fin.rev] <;> congr 1 <;> omega
  change (c.mux (.pin (a i)) (.pin (b i))).denote w = _
  rw [Expr.mux_denote,hcmp]
  simp [Expr.denote,hx,hy]
  split <;> simp_all

def minResult {k} (x y : BitVec k) := if x.toNat < y.toNat then x else y
theorem minResult_nat {k} (x y : BitVec k) :
    (minResult x y).toNat = min x.toNat y.toNat := by
  unfold minResult
  split <;> simp [Nat.min_eq_left,Nat.min_eq_right] <;> omega

theorem specMin {k} (F G : (BitVec k ≃ BitVec k) → BitVec k → BitVec k)
    (B C : Nat)
    (hF : ∀ N z one a table, WordSpec (N:=N) z one a table F B)
    (hG : ∀ N z one a table, WordSpec (N:=N) z one a table G C) :
    ∀ N z one a table, WordSpec (N:=N) z one a table
      (fun π x => minResult (F π x) (G π x)) (B+C+k*(8*k+3)) := by
  intro N z one a table
  obtain ⟨p,hp,ep⟩ := hF N z one a table
  obtain ⟨q,hq,eq⟩ := hG (N+p.gates.length) (liftPin p z) (liftPin p one)
    (fun i => liftPin p (a i)) (fun y i => liftPin p (table y i))
  obtain ⟨r,hr,er⟩ := minWord (liftPin q (liftPin p z))
    (fun i => liftPin q (outPin p i)) (outPin q)
  refine ⟨compose p (compose q r),by simp [compose]; omega,?_⟩
  intro w hw hz ho x π hx ht i
  rw [compose_run,compose_run]
  have hwp : (eval w p.gates).size = N+p.gates.length := by simp [hw]
  have hwq : (eval (eval w p.gates) q.gates).size =
     N+p.gates.length+q.gates.length := by simp [hw]
  have hkeep (i : Fin N) :
      (eval w p.gates).getD (liftPin p i).val false = w.getD i.val false :=
    eval_old _ _ _ (by rw [hw]; exact i.isLt)
  have hkeep' (i : Fin (N+p.gates.length)) :
      (eval (eval w p.gates) q.gates).getD (liftPin q i).val false =
      (eval w p.gates).getD i.val false :=
    eval_old _ _ _ (by rw [hwp]; exact i.isLt)
  apply er _ hwq (by rw [hkeep',hkeep]; exact hz) (F π x) (G π x)
  · intro j
    rw [hkeep']
    exact ep w hw hz ho x π hx ht j
  · intro j
    apply eq _ hwp (by rw [hkeep]; exact hz) (by rw [hkeep]; exact ho) x π
    · intro j; rw [hkeep]; exact hx j
    · intro y j; rw [hkeep]; exact ht y j

end BenesWire

namespace BenesWire
def orbitPrefix {k} (π : BitVec k ≃ BitVec k) (a : BitVec k) : Nat → BitVec k
  | 0 => a
  | t+1 => minResult (orbitPrefix π a t) ((orbitStep π)^[t] a)

theorem orbitPrefix_nat {k} (π : BitVec k ≃ BitVec k) (a : BitVec k) (t : Nat) :
    (orbitPrefix π a t).toNat =
      ((List.range t).map (fun i => ((orbitStep π)^[i] a).toNat)).foldl min a.toNat := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbitPrefix,minResult_nat,ih,List.range_succ,List.map_append,List.foldl_append]
    rfl

def prefixBudget (k t : Nat) : Nat :=
  match t with
  | 0 => 0
  | t+1 => prefixBudget k t + t*orbitBudget k + k*(8*k+3)

theorem prefixBudget_bound (k t : Nat) :
    prefixBudget k t ≤ t*(t*orbitBudget k+k*(8*k+3)) := by
  induction t with
  | zero => simp [prefixBudget]
  | succ t ih =>
    rw [prefixBudget]
    have h := Nat.mul_le_mul_left t (show t*orbitBudget k+k*(8*k+3) ≤ (t+1)*orbitBudget k+k*(8*k+3) by
      rw [Nat.add_mul]; omega)
    rw [Nat.add_mul]
    have h' : (t+1)*orbitBudget k+k*(8*k+3) ≥ t*orbitBudget k+k*(8*k+3) := by
      rw [Nat.add_mul]; omega
    omega

theorem specPrefix {k} (t : Nat) :
    ∀ N z one a table, WordSpec (N:=N) z one a table (k:=k)
      (fun π x => orbitPrefix π x t) (prefixBudget k t) := by
  induction t with
  | zero => exact specId
  | succ t ih =>
    exact specMin _ _ _ _ ih (specIter t)

theorem compareWord {N k} (z : Fin N) (a b : Fin k → Fin N) :
    ∃ p : Frag N 1, p.gates.length ≤ 4*k ∧
    ∀ w, w.size=N → w.getD z.val false = false →
    ∀ x y : BitVec k,
    (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
    (∀ i, w.getD (b i).val false = y.getLsbD i.val) →
    p.run w 0 = decide (x.toNat < y.toNat) := by
  let e := lessWord (.pin z) (pairs (a ∘ Fin.rev) (b ∘ Fin.rev))
  obtain ⟨p,hp,ep⟩ := Expr.compile e N (le_refl N)
  refine ⟨p,hp.trans (le_of_eq (lessWord_pin_cost ..)),?_⟩
  intro w hw hz x y hx hy
  rw [ep w hw]
  apply lessWord_BitVec z _ _ w _ _ hz
  · intro j
    rw [Function.comp_apply,hx,BitVec.getMsbD_eq_getLsbD]
    simp [j.isLt,Fin.rev] <;> congr 1 <;> omega
  · intro j
    rw [Function.comp_apply,hy,BitVec.getMsbD_eq_getLsbD]
    simp [j.isLt,Fin.rev] <;> congr 1 <;> omega

def orbitColor {k} (π : BitVec k ≃ BitVec k) (a : BitVec k) :=
  decide ((orbitPrefix π (flipWord a) (2^k)).toNat < (orbitPrefix π a (2^k)).toNat)

theorem specColor {N k} (z one : Fin N) (a : Fin k → Fin N)
    (table : BitVec k → Fin k → Fin N) :
    ∃ p : Frag N 1, p.gates.length ≤
      (k+prefixBudget k (2^k))+prefixBudget k (2^k)+4*k ∧
      ∀ w, w.size=N → w.getD z.val false = false → w.getD one.val false = true →
      ∀ x (π : BitVec k ≃ BitVec k),
      (∀ i, w.getD (a i).val false = x.getLsbD i.val) →
      (∀ y i, w.getD (table y i).val false = (π y).getLsbD i.val) →
      p.run w 0 = orbitColor π x := by
  obtain ⟨p,hp,ep⟩ := WordSpec.comp _ _ _ _ (specFlip (k:=k)) (specPrefix (k:=k) (2^k))
    N z one a table
  obtain ⟨q,hq,eq⟩ := specPrefix (k:=k) (2^k) (N+p.gates.length)
    (liftPin p z) (liftPin p one) (fun i => liftPin p (a i)) (fun y i => liftPin p (table y i))
  obtain ⟨r,hr,er⟩ := compareWord (liftPin q (liftPin p z))
    (fun i => liftPin q (outPin p i)) (outPin q)
  refine ⟨compose p (compose q r),by simp [compose]; omega,?_⟩
  intro w hw hz ho x π hx ht
  rw [compose_run,compose_run]
  have hwp : (eval w p.gates).size = N+p.gates.length := by simp [hw]
  have hwq : (eval (eval w p.gates) q.gates).size =
     N+p.gates.length+q.gates.length := by simp [hw]
  have hkeep (i : Fin N) :
      (eval w p.gates).getD (liftPin p i).val false = w.getD i.val false :=
    eval_old _ _ _ (by rw [hw]; exact i.isLt)
  have hkeep' (i : Fin (N+p.gates.length)) :
      (eval (eval w p.gates) q.gates).getD (liftPin q i).val false =
      (eval w p.gates).getD i.val false :=
    eval_old _ _ _ (by rw [hwp]; exact i.isLt)
  apply er _ hwq (by rw [hkeep',hkeep]; exact hz) (orbitPrefix π (flipWord x) (2^k)) (orbitPrefix π x (2^k))
  · intro j
    rw [hkeep']
    exact ep w hw hz ho x π hx ht j
  · intro j
    apply eq _ hwp (by rw [hkeep]; exact hz) (by rw [hkeep]; exact ho) x π
    · intro j; rw [hkeep]; exact hx j
    · intro y j; rw [hkeep]; exact ht y j

end BenesWire

namespace BenesWire
theorem n_le_twopow (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have : 0 < (2:Nat)^k := by positivity
    omega

theorem colorBudget_bound (k : Nat) :
    (k+prefixBudget k (2^k))+prefixBudget k (2^k)+4*k ≤ 64*(2^k)^5 := by
  let T := (2:Nat)^k
  have hT : 1 ≤ T := by
    have h : 0<T := by dsimp [T]; positivity
    omega
  have hk : k ≤ T := n_le_twopow k
  have h1 : k*(T*(4*k+3)) ≤ T*(T*(7*T)) := by
    apply Nat.mul_le_mul hk
    apply Nat.mul_le_mul_left
    omega
  have h2 : orbitBudget k ≤ 16*T^3 := by
    unfold orbitBudget
    change k*(T*(4*k+3))+k+k*(T*(4*k+3))+k ≤ _
    have hh : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 0<T by omega) (show 1≤3 by decide)
    nlinarith
  have h3 : k*(8*k+3) ≤ 11*T^2 := by
    calc
      _ ≤ T*(11*T) := Nat.mul_le_mul hk (by omega)
      _ = _ := by ring
  have h4 := prefixBudget_bound k T
  have h5 : T*(T*orbitBudget k+k*(8*k+3)) ≤ T*(T*(16*T^3)+11*T^2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3)
  have h6 : T*(T*(16*T^3)+11*T^2) ≤ 27*T^5 := by
    have hh : T^3 ≤ T^5 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ = 16*T^5+11*T^3 := by ring
      _ ≤ _ := by omega
  have hb : prefixBudget k T ≤ 27*T^5 := h4.trans (h5.trans h6)
  have he : k ≤ T^5 := hk.trans (by simpa using Nat.pow_le_pow_right (show 0<T by omega) (show 1≤5 by decide))
  change k+prefixBudget k T+prefixBudget k T+4*k ≤ 64*T^5
  omega
end BenesWire

namespace BenesWire
def nativeInput {k} (π : BitVec k ≃ BitVec k) : Array Bool :=
  rowInputs (fun (i : Fin (2^k)) (j : Fin k) => (π (BitVec.ofNat k i.val)).getLsbD j.val)

def nativeZero (k : Nat) : Fin (2+2^k*k) := ⟨0,by omega⟩
def nativeOne (k : Nat) : Fin (2+2^k*k) := ⟨1,by omega⟩
def tablePin {k} (x : BitVec k) (i : Fin k) : Fin (2+2^k*k) :=
  rowPin (2^k) k ⟨x.toNat,x.toFin.isLt⟩ i

theorem nativeZero_read {k} (π : BitVec k ≃ BitVec k) :
    (nativeInput π).getD (nativeZero k).val false = false := by
  simp [nativeInput,rowInputs,nativeZero,Array.getD]

theorem nativeOne_read {k} (π : BitVec k ≃ BitVec k) :
    (nativeInput π).getD (nativeOne k).val false = true := by
  simp [nativeInput,rowInputs,nativeOne,Array.getD]

theorem nativeTable_read {k} (π : BitVec k ≃ BitVec k) (x : BitVec k) (i : Fin k) :
    (nativeInput π).getD (tablePin x i).val false = (π x).getLsbD i.val := by
  unfold nativeInput tablePin
  rw [rowInputs_bit]
  simp

theorem nativeColor {k} (x : BitVec k) :
    ∃ p : Frag (2+2^k*k) 1, p.gates.length ≤ 64*(2^k)^5 ∧
    ∀ π : BitVec k ≃ BitVec k, p.run (nativeInput π) 0 = orbitColor π x := by
  obtain ⟨p,hp,ep⟩ := specColor (nativeZero k) (nativeOne k)
    (constPins (nativeZero k) (nativeOne k) x) tablePin
  refine ⟨p,hp.trans (colorBudget_bound k),?_⟩
  intro π
  apply ep _ (rowInputs_size _) (nativeZero_read π) (nativeOne_read π) x π
  · exact constPins_correct _ _ _ (nativeZero_read π) (nativeOne_read π) x
  · exact nativeTable_read π

end BenesWire
namespace BenesLocal
abbrev A (n : Nat) := BitVec n
def join {n : Nat} (b : Bool) (a : A n) : A (n+1) := BitVec.ofNat (n+1) (2*a.toNat + b.toNat)
def hi {n : Nat} (a : A (n+1)) : A n := BitVec.ofNat n (a.toNat/2)
def lo {n : Nat} (a : A (n+1)) : Bool := a.getLsbD 0
def flip {n : Nat} (a : A (n+1)) : A (n+1) := BitVec.xor a (BitVec.ofNat (n+1) 1)
def depth (n : Nat) := 2*n-1
abbrev Config (n : Nat) := Fin (depth n) → BitVec (n-1) → Bool
def bit {n : Nat} (s : Fin (depth n)) := Nat.min s.val (depth n - 1 - s.val)
def partner {n : Nat} (s : Fin (depth n)) (a : A n) : A n :=
  BitVec.xor a (BitVec.ofNat n (2^bit s))
def pairIndex {n : Nat} (s : Fin (depth n)) (a : A n) : BitVec (n-1) :=
  BitVec.ofNat (n-1) (a.toNat % 2^bit s + 2^bit s * (a.toNat / 2^(bit s+1)))
def run {n : Nat} (cfg : Config n) (a : A n) : A n :=
  (List.ofFn (fun s : Fin (depth n) => s)).foldl
    (fun pos s => if cfg s (pairIndex s pos) then partner s pos else pos) a
-- table is an array/function of n-bit destination addresses; on invalid tables
-- deterministic methods may output arbitrary settings (correctness is only for permutations).
def q {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) := π.symm (flip (π a))
def f {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) := flip (q π a)
def orbitMin {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) : Nat :=
  ((List.range (2^(n+1))).map (fun k => ((f π)^[k] a).toNat)).foldl min a.toNat
def color {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) : Bool :=
  decide (orbitMin π (flip a) < orbitMin π a)
def choose {n : Nat} (π : A (n+1) ≃ A (n+1)) (b : Bool) (x : A n) : A (n+1) :=
  if color π (join false x) = b then join false x else join true x
def child {n : Nat} (π : A (n+1) ≃ A (n+1)) (b : Bool) (x : A n) : A n :=
  hi (π (choose π b x))
def firstSetting {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A n) : Bool := color π (join false a)
def lastSetting {n : Nat} (π : A (n+1) ≃ A (n+1)) (y : A n) : Bool := color π (π.symm (join false y))
end BenesLocal
namespace BenesWire
theorem orbitStep_eq {n} (π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1)) :
    orbitStep π = BenesLocal.f π := rfl
theorem orbitColor_eq {n} (π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1)) (a : BenesLocal.A (n+1)) :
    orbitColor π a = BenesLocal.color π a := by
  unfold orbitColor BenesLocal.color
  rw [orbitPrefix_nat,orbitPrefix_nat,orbitStep_eq]
  rfl
theorem nativeColor_exact {n} (a : BenesLocal.A (n+1)) :
    ∃ p : Frag (2+2^(n+1)*(n+1)) 1, p.gates.length ≤ 64*(2^(n+1))^5 ∧
      ∀ π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1),
        p.run (nativeInput π) 0 = BenesLocal.color π a := by
  obtain ⟨p,hp,ep⟩ := nativeColor a
  refine ⟨p,hp,?_⟩
  intro π
  rw [ep,orbitColor_eq]
end BenesWire

namespace BenesOrbit
open Function
open BenesLocal

theorem flip_flip {n : Nat} (a : A (n+1)) : BenesLocal.flip (BenesLocal.flip a) = a := by
  change (a ^^^ BitVec.ofNat (n+1) 1) ^^^ BitVec.ofNat (n+1) 1 = a
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem flip_ne {n : Nat} (a : A (n+1)) : BenesLocal.flip a ≠ a := by
  intro h
  have h' := (BitVec.xor_right_inj a).mp (show a ^^^ BitVec.ofNat (n+1) 1 =
      a ^^^ (0#(n+1)) by simpa only [BitVec.xor_zero] using (show a ^^^ BitVec.ofNat (n+1) 1 = a from h))
  have hnat := congrArg BitVec.toNat h'
  change 1 % 2^(n+1) = 0 at hnat
  have hpow : 1 < 2^(n+1) := by
    rw [pow_succ]
    have hpos : 0 < 2^n := by positivity
    omega
  rw [Nat.mod_eq_of_lt hpow] at hnat
  omega

theorem q_q {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) : q π (q π a) = a := by
  simp [q, flip_flip]

theorem q_ne {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) : q π a ≠ a := by
  intro h
  exact flip_ne (π a) (by simpa [q] using congrArg π h)

theorem inj_f {n : Nat} (π : A (n+1) ≃ A (n+1)) : Injective (f π) := by
  intro a b h
  have hq : q π a = q π b := by simpa only [f, flip_flip] using congrArg BenesLocal.flip h
  simpa only [q_q] using congrArg (q π) hq

theorem f_flip_f {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    f π (BenesLocal.flip (f π a)) = BenesLocal.flip a := by
  simp [f, flip_flip, q_q]

theorem flip_not_iterate {n : Nat} (π : A (n+1) ≃ A (n+1)) (k : Nat)
    (a : A (n+1)) : (f π)^[k] a ≠ BenesLocal.flip a := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    intro he
    rcases k with _ | k
    · exact flip_ne a he.symm
    rcases k with _ | j
    · have hh : f π a = BenesLocal.flip a := he
      have hq : q π a = a := by simpa only [f, flip_flip] using congrArg BenesLocal.flip hh
      exact q_ne π a hq
    · have hs : f π ((f π)^[j] (f π a)) = BenesLocal.flip a := by
        calc
          _ = (f π)^[j.succ] (f π a) := (iterate_succ_apply' (f π) j _).symm
          _ = (f π)^[j.succ.succ] a := (iterate_succ_apply (f π) j.succ a).symm
          _ = BenesLocal.flip a := he
      have ht : (f π)^[j] (f π a) = BenesLocal.flip (f π a) :=
        inj_f π (hs.trans (f_flip_f π a).symm)
      exact ih j (by omega) (f π a) ht

theorem orbit_disjoint {n : Nat} (π : A (n+1) ≃ A (n+1)) (i j : Nat)
    (a : A (n+1)) : (f π)^[i] a ≠ (f π)^[j] (BenesLocal.flip a) := by
  intro h
  by_cases hij : j ≤ i
  · have he : (f π)^[j] ((f π)^[i-j] a) = (f π)^[j] (BenesLocal.flip a) := by
      rw [← iterate_add_apply, show j + (i-j) = i by omega]; exact h
    exact flip_not_iterate π (i-j) a ((inj_f π).iterate j he)
  · have he : (f π)^[i] ((f π)^[j-i] (BenesLocal.flip a)) = (f π)^[i] a := by
      rw [← iterate_add_apply, show i + (j-i) = j by omega]; exact h.symm
    apply flip_not_iterate π (j-i) (BenesLocal.flip a)
    simpa only [flip_flip] using (inj_f π).iterate i he

theorem foldMin_mem (a : Nat) (xs : List Nat) :
    xs.foldl min a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min a b)) with he | hxs
    · rcases le_total a b with h | h
      · apply List.mem_cons.mpr; left; exact he.trans (min_eq_left h)
      · apply List.mem_cons.mpr; right; apply List.mem_cons.mpr; left; exact he.trans (min_eq_right h)
    · simp [hxs]

theorem foldMin_le (a : Nat) (xs : List Nat) (b : Nat) (hb : b ∈ a :: xs) :
    xs.foldl min a ≤ b := by
  induction xs generalizing a b with
  | nil =>
    have h : b = a := by simpa using hb
    simp [h]
  | cons c xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with he | hb
    · rw [he]; exact (ih (min a c) (min a c) (List.mem_cons_self ..)).trans (min_le_left ..)
    · rcases List.mem_cons.mp hb with he | hb
      · rw [he]; exact (ih (min a c) (min a c) (List.mem_cons_self ..)).trans (min_le_right ..)
      · exact ih (min a c) b (List.mem_cons_of_mem _ hb)

theorem orbitMin_spec {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    (∃ i < 2^(n+1), orbitMin π a = ((f π)^[i] a).toNat) ∧
    (∀ i < 2^(n+1), orbitMin π a ≤ ((f π)^[i] a).toNat) := by
  unfold orbitMin
  constructor
  · rcases List.mem_cons.mp (foldMin_mem a.toNat _) with h | h
    · exact ⟨0, by positivity, by simpa using h⟩
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp h
      exact ⟨i, List.mem_range.mp hi, he.symm⟩
  · intro i hi
    apply foldMin_le
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem period_pos {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    0 < minimalPeriod (f π) a :=
  minimalPeriod_pos_of_mem_periodicPts ((inj_f π).mem_periodicPts a)

theorem period_bound {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    minimalPeriod (f π) a ≤ 2^(n+1) := by
  simpa only [show Fintype.card (A (n+1)) = 2^(n+1) by rw [← FinEnum.card_eq_fintypeCard]; rfl] using
    (minimalPeriod_le_card (f := f π) (x := a))

theorem orbitMin_le_all {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) (i : Nat) :
    orbitMin π a ≤ ((f π)^[i] a).toNat := by
  have hm : i % minimalPeriod (f π) a < 2^(n+1) :=
    (Nat.mod_lt _ (period_pos π a)).trans_le (period_bound π a)
  rw [← iterate_mod_minimalPeriod_eq]
  exact (orbitMin_spec π a).2 _ hm

theorem orbitMin_f {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    orbitMin π (f π a) = orbitMin π a := by
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := (orbitMin_spec π a).1
    have hp : 0 < minimalPeriod (f π) a := period_pos π a
    have heq : (f π)^[i + minimalPeriod (f π) a - 1] (f π a) = (f π)^[i] a := by
      rw [← iterate_succ_apply, show (i + minimalPeriod (f π) a - 1).succ =
          i + minimalPeriod (f π) a by omega, iterate_add_apply]
      rw [show (f π)^[minimalPeriod (f π) a] a = a from isPeriodicPt_minimalPeriod _ _]
    rw [he, ← heq]
    exact orbitMin_le_all π (f π a) _
  · obtain ⟨i, _, he⟩ := (orbitMin_spec π (f π a)).1
    rw [he, ← iterate_succ_apply]
    exact orbitMin_le_all π a _

theorem orbitMin_ne_flip {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    orbitMin π a ≠ orbitMin π (BenesLocal.flip a) := by
  intro h
  obtain ⟨i, _, hi⟩ := (orbitMin_spec π a).1
  obtain ⟨j, _, hj⟩ := (orbitMin_spec π (BenesLocal.flip a)).1
  exact orbit_disjoint π i j a (BitVec.toNat_injective (hi.symm.trans (h.trans hj)))

theorem color_flip {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    color π (BenesLocal.flip a) = ! color π a := by
  unfold color
  rw [flip_flip]
  have hn := orbitMin_ne_flip π a
  rcases lt_or_gt_of_ne hn with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

theorem color_f {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    color π (f π a) = color π a := by
  unfold color
  rw [orbitMin_f]
  have h := orbitMin_f π (BenesLocal.flip (f π a))
  rw [f_flip_f] at h
  rw [← h]

theorem color_q {n : Nat} (π : A (n+1) ≃ A (n+1)) (a : A (n+1)) :
    color π (q π a) = ! color π a := by
  have h := color_flip π (f π a)
  rw [color_f] at h
  simpa only [f, flip_flip] using h

end BenesOrbit

namespace BenesLocal
theorem join_nat {n} (b : Bool) (a : A n) :
    (join b a).toNat = 2*a.toNat+b.toNat := by
  unfold join
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h := a.isLt
  rw [Nat.pow_succ]
  cases b <;> simp <;> omega

theorem hi_nat {n} (a : A (n+1)) : (hi a).toNat = a.toNat/2 := by
  unfold hi
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h := a.isLt
  rw [Nat.pow_succ] at h
  omega

@[simp] theorem hi_join {n} (b : Bool) (a : A n) : hi (join b a)=a := by
  rw [← BitVec.toNat_inj, hi_nat,join_nat]
  cases b <;> simp <;> omega
@[simp] theorem lo_join {n} (b : Bool) (a : A n) : lo (join b a)=b := by
  unfold lo BitVec.getLsbD
  rw [join_nat,Nat.testBit_zero]
  cases b <;> simp <;> omega
theorem join_hi_lo {n} (a : A (n+1)) : join (lo a) (hi a)=a := by
  rw [← BitVec.toNat_inj,join_nat,hi_nat]
  unfold lo BitVec.getLsbD
  rw [Nat.testBit_zero]
  by_cases h : a.toNat % 2 = 1 <;> simp [h] <;> omega

theorem flip_join {n} (b : Bool) (a : A n) : flip (join b a)=join (!b) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((join b a) ^^^ BitVec.ofNat (n+1) 1).getLsbD i = _
  rw [BitVec.getLsbD_xor]
  cases i with
  | zero =>
    change (lo (join b a) ^^ (BitVec.ofNat (n+1) 1).getLsbD 0) = lo (join (!b) a)
    simp [lo_join]
  | succ i =>
    simp only [BitVec.getLsbD_one]
    simp only [Nat.succ_ne_zero, decide_false, Bool.and_false, Bool.xor_false]
    simp only [BitVec.getLsbD,join_nat,Nat.testBit_succ]
    have hb : (2*a.toNat+b.toNat)/2=a.toNat := by cases b <;> simp <;> omega
    have hb' : (2*a.toNat+(!b).toNat)/2=a.toNat := by cases b <;> simp <;> omega
    rw [hb,hb']
theorem flip_hi {n} (a : A (n+1)) : hi (flip a)=hi a := by
  conv_lhs => rw [← join_hi_lo a,flip_join,hi_join]
theorem flip_lo {n} (a : A (n+1)) : lo (flip a)=!lo a := by
  conv_lhs => rw [← join_hi_lo a,flip_join,lo_join]
theorem flip_invol {n} (a : A (n+1)) : flip (flip a)=a := by
  rw [← join_hi_lo a,flip_join,flip_join,Bool.not_not]

theorem same_hi {n} {a b : A (n+1)} (h : hi a=hi b) : a=b ∨ a=flip b := by
  have ha := join_hi_lo a
  have hb := join_hi_lo b
  by_cases hl : lo a=lo b
  · left; rw [← ha,← hb,h,hl]
  · right
    calc
      a = join (lo a) (hi a) := ha.symm
      _ = join (!lo b) (hi b) := by rw [h]; congr 1; cases haL : lo a <;> cases hbL : lo b <;> simp_all
      _ = flip (join (lo b) (hi b)) := (flip_join _ _).symm
      _ = flip b := congrArg flip hb

variable {n : Nat} (π : A (n+1) ≃ A (n+1))
variable (hF : ∀ a, color π (flip a)=!color π a) (hQ : ∀ a, color π (q π a)=!color π a)

@[simp] theorem hi_choose (b : Bool) (x : A n) : hi (choose π b x)=x := by
  unfold choose; split <;> simp

include hF
theorem color_choose (b : Bool) (x : A n) : color π (choose π b x)=b := by
  unfold choose; split
  · assumption
  · rename_i h
    have hh := hF (join false x)
    simp [flip_join] at hh
    rw [hh]
    cases b <;> cases hC : color π (join false x) <;> simp_all

theorem choose_of_color (a : A (n+1)) : choose π (color π a) (hi a)=a := by
  have hc := color_choose π hF (color π a) (hi a)
  rcases same_hi (hi_choose π (color π a) (hi a)) with h|h
  · exact h
  · rw [h,hF] at hc
    cases hC : color π a <;> simp_all

include hQ
theorem child_injective (b : Bool) : Function.Injective (child π b) := by
  intro x y h
  rcases same_hi h with hxy|hxy
  · have hh := congrArg hi (π.injective hxy)
    simpa using hh
  · have hh : choose π b x = q π (choose π b y) := by
      unfold q
      rw [← hxy,π.symm_apply_apply]
    have hcol := color_choose π hF b x
    rw [hh,hQ,color_choose π hF b y] at hcol
    cases b <;> contradiction

noncomputable def childEquiv (b : Bool) : A n ≃ A n :=
  Equiv.ofBijective (child π b) ⟨child_injective π hF hQ b, Finite.injective_iff_surjective.mp (child_injective π hF hQ b)⟩

omit hQ in
theorem first_route (a : A (n+1)) :
    (if firstSetting π (hi a) then flip a else a)= join (color π a) (hi a) := by
  obtain ⟨b,x,hx⟩ := (show ∃ b x, a=join b x from ⟨lo a,hi a,(join_hi_lo a).symm⟩)
  subst a
  unfold firstSetting
  simp only [hi_join]
  cases b
  · cases hc : color π (join false x) <;> simp [hc,flip_join]
  · have h := hF (join false x)
    simp [flip_join] at h
    cases hc : color π (join false x) <;> simp_all [flip_join]

omit hF in
theorem last_route (a : A (n+1)) :
    (if lastSetting π (hi (π a)) then flip (join (color π a) (hi (π a)))
      else join (color π a) (hi (π a))) = π a := by
  let y := hi (π a)
  have hc : color π (π.symm (join true y)) = ! color π (π.symm (join false y)) := by
    have h := hQ (π.symm (join false y))
    simpa [q,flip_join] using h
  have ha := join_hi_lo (π a)
  change (if lastSetting π y then _ else _) = _
  by_cases hb : lo (π a)=true
  · have ha' : π a=join true y := by simpa [hb,y] using ha.symm
    have hca : color π a = color π (π.symm (join true y)) := by rw [← ha',π.symm_apply_apply]
    rw [ha',hca,hc]
    unfold lastSetting
    cases color π (π.symm (join false y)) <;> simp [flip_join]
  · have hb' : lo (π a)=false := by cases hL : lo (π a) <;> simp_all
    have ha' : π a=join false y := by simpa [hb',y] using ha.symm
    have hca : color π a = color π (π.symm (join false y)) := by rw [← ha',π.symm_apply_apply]
    rw [ha',hca]
    unfold lastSetting
    cases color π (π.symm (join false y)) <;> simp [flip_join]

end BenesLocal
namespace BenesLocal
theorem bit_lt {n} (s : Fin (depth n)) : bit s < n := by
  unfold bit depth at *
  have := s.isLt
  unfold depth at this
  simp only [Nat.min_def]
  split <;> omega

def inner {n : Nat} (hn : 0<n) (s : Fin (depth n)) : Fin (depth (n+1)) :=
  ⟨s.val+1,by have := s.isLt; unfold depth at *; omega⟩
theorem bit_inner {n : Nat} (hn : 0<n) (s : Fin (depth n)) : bit (inner hn s)=bit s+1 := by
  unfold bit inner depth
  have := s.isLt
  unfold depth at this
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem join_bits0 {n} (b : Bool) (x : A n) : (join b x).getLsbD 0=b := lo_join b x
theorem join_bitsS {n} (b : Bool) (x : A n) (i : Nat) : (join b x).getLsbD (i+1)=x.getLsbD i := by
  simp only [BitVec.getLsbD,join_nat,Nat.testBit_succ]
  have h : (2*x.toNat+b.toNat)/2=x.toNat := by cases b <;> simp <;> omega
  rw [h]

theorem partner_inner {n} (hn : 0<n) (s : Fin (depth n)) (b : Bool) (x : A n) :
    partner (inner hn s) (join b x)=join b (partner s x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((join b x) ^^^ BitVec.ofNat (n+1) (2^bit (inner hn s))).getLsbD i = _
  rw [BitVec.getLsbD_xor,bit_inner]
  have hb := bit_lt s
  have hpow : 2^bit s < 2^n := Nat.pow_lt_pow_right (by decide) hb
  have hpow' : 2^(bit s+1) < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  cases i with
  | zero =>
    rw [join_bits0,join_bits0,BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_two_pow]
    simp
  | succ i =>
    rw [join_bitsS,join_bitsS]
    change _ = (x ^^^ BitVec.ofNat n (2^bit s)).getLsbD i
    rw [BitVec.getLsbD_xor]
    have hi' : i<n := by omega
    rw [BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_two_pow]
    simp [hi,hi',Nat.succ_eq_add_one]

theorem mod_double (x P : Nat) (hP : 0<P) (b : Bool) :
    (2*x+b.toNat) % (2*P) = 2*(x%P)+b.toNat := by
  have hm := Nat.mod_lt x hP
  have hd := Nat.mod_add_div x P
  have h : 2*x+b.toNat=2*P*(x/P)+(2*(x%P)+b.toNat) := by
    calc
      _ = 2*(x%P+P*(x/P))+b.toNat := by rw [hd]
      _ = _ := by ring
  rw [h,Nat.mul_add_mod,Nat.mod_eq_of_lt]
  cases b <;> simp <;> omega

theorem div_double (x P : Nat) (hP : 0<P) (b : Bool) :
    (2*x+b.toNat) / (2*P) = x/P := by
  have hm := Nat.mod_lt x hP
  have hd := Nat.mod_add_div x P
  have h : 2*x+b.toNat=2*P*(x/P)+(2*(x%P)+b.toNat) := by
    calc
      _ = 2*(x%P+P*(x/P))+b.toNat := by rw [hd]
      _ = _ := by ring
  have hb : 2*(x%P)+b.toNat < 2*P := by cases b <;> simp <;> omega
  rw [h,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hb,Nat.add_zero]

theorem pairIndex_nat_lt {n} (hn : 0<n) (s : Fin (depth n)) (x : A n) :
    x.toNat % 2^bit s + 2^bit s*(x.toNat/2^(bit s+1)) < 2^(n-1) := by
  have hb := bit_lt s
  have hn' : n = (bit s+1)+(n-1-bit s) := by omega
  have hx := x.isLt
  have hpos : 0<2^bit s := pow_pos (by decide) _
  have hpos' : 0<2^(bit s+1) := pow_pos (by decide) _
  have hq : x.toNat/2^(bit s+1) < 2^(n-1-bit s) := by
    apply (Nat.div_lt_iff_lt_mul hpos').2
    calc
      x.toNat < 2^n := hx
      _ = 2^(n-1-bit s)*2^(bit s+1) := by rw [← Nat.pow_add]; congr 1; omega
  have hm := Nat.mod_lt x.toNat hpos
  have hu := Nat.mul_le_mul_left (2^bit s) (show x.toNat/2^(bit s+1)+1 ≤ 2^(n-1-bit s) by omega)
  rw [Nat.mul_add,Nat.mul_one] at hu
  have he : 2^(n-1)=2^bit s*2^(n-1-bit s) := by rw [← Nat.pow_add]; congr 1; omega
  rw [he]; omega

theorem pairIndex_inner {n} (hn : 0<n) (s : Fin (depth n)) (b : Bool) (x : A n) :
    pairIndex (inner hn s) (join b x) =
      (join b (pairIndex s x)).cast (by omega : n-1+1=(n+1)-1) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_cast,join_nat]
  unfold pairIndex
  rw [bit_inner,join_nat]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (pairIndex_nat_lt hn s x)]
  have hpos : 0<2^bit s := pow_pos (by decide) _
  have hpos' : 0<2^(bit s+1) := pow_pos (by decide) _
  have hmod := mod_double x.toNat (2^bit s) hpos b
  have hdiv := div_double x.toNat (2^(bit s+1)) hpos' b
  have hp : 2^(bit s+1)=2*2^bit s := by rw [Nat.pow_succ]; ring
  have hpp : 2^(bit s+1+1)=2*2^(bit s+1) := by rw [Nat.pow_succ]; ring
  rw [← hp] at hmod
  rw [← hpp] at hdiv
  rw [hmod,hdiv]
  nth_rw 1 [hp]
  have heq : 2*(x.toNat % 2^bit s)+b.toNat + 2*2^bit s*(x.toNat/2^(bit s+1)) =
      2*(x.toNat % 2^bit s + 2^bit s*(x.toNat/2^(bit s+1)))+b.toNat := by ring
  rw [heq]
  apply Nat.mod_eq_of_lt
  have h := pairIndex_nat_lt hn s x
  have he : 2^((n+1)-1)=2*2^(n-1) := by rw [show (n+1)-1=(n-1)+1 by omega,Nat.pow_succ]; ring
  rw [he]
  cases b <;> simp <;> omega
end BenesLocal
namespace BenesLocal
def fstStage {n : Nat} : Fin (depth (n+1)) := ⟨0, by unfold depth; omega⟩
def lstStage {n : Nat} : Fin (depth (n+1)) := ⟨depth (n+1)-1, by unfold depth; omega⟩
@[simp] theorem bit_fst {n : Nat} : bit (fstStage (n:=n))=0 := by simp [bit,fstStage]
@[simp] theorem bit_lst {n : Nat} : bit (lstStage (n:=n))=0 := by simp [bit,lstStage]

theorem partner_firstlast {n} (s : Fin (depth (n+1))) (hs : bit s = 0) (x : A (n+1)) :
    partner s x=flip x := by simp [partner,hs,flip]
theorem pairIndex_firstlast {n} (s : Fin (depth (n+1))) (hs : bit s = 0) (x : A (n+1)) :
    pairIndex s x=hi x := by simp [pairIndex,hs,hi,Nat.mod_one]

def step {n} (cfg : Config n) (x : A n) (s : Fin (depth n)) : A n :=
  if cfg s (pairIndex s x) then partner s x else x

def combine {n : Nat} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n) : Config (n+1) :=
  fun s p =>
    if h0 : s.val=0 then firstSetting π p
    else if h1 : s.val=depth (n+1)-1 then lastSetting π p
    else
      let t : Fin (depth n) := ⟨s.val-1, by have h := s.isLt; unfold depth at *; omega⟩
      let q := p.cast (by omega : (n+1)-1=(n-1)+1)
      cfg (lo q) t (hi q)

theorem combine_first {n} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n) (x : A (n+1))
    (hF : ∀ a, color π (flip a)=!color π a) :
    step (combine hn π cfg) x fstStage=join (color π x) (hi x) := by
  unfold step combine
  rw [dif_pos (show (fstStage (n:=n)).val=0 from rfl)]
  rw [partner_firstlast _ (bit_fst),pairIndex_firstlast _ (bit_fst)]
  exact first_route π hF x

theorem combine_last {n} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n) (x : A (n+1))
    (hQ : ∀ a, color π (q π a)=!color π a) :
    step (combine hn π cfg) (join (color π x) (hi (π x))) lstStage=π x := by
  have hlast : (lstStage (n:=n)).val ≠ 0 := by simp [lstStage,depth]; omega
  unfold step combine
  rw [dif_neg hlast,dif_pos (show (lstStage (n:=n)).val=depth (n+1)-1 from rfl)]
  rw [partner_firstlast _ bit_lst,pairIndex_firstlast _ bit_lst,hi_join]
  exact last_route π hQ x

theorem combine_middle {n} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n)
    (b : Bool) (x : A n) (s : Fin (depth n)) :
    step (combine hn π cfg) (join b x) (inner hn s)=join b (step (cfg b) x s) := by
  have h0 : (inner hn s).val ≠ 0 := by simp [inner]
  have h1 : (inner hn s).val ≠ depth (n+1)-1 := by
    have := s.isLt; change s.val+1 ≠ depth (n+1)-1; unfold depth at *; omega
  unfold step combine
  rw [dif_neg h0,dif_neg h1,pairIndex_inner hn,partner_inner hn]
  simp only [BitVec.cast_cast,BitVec.cast_eq,hi_join,lo_join]
  have h : (⟨(inner hn s).val-1, by have := s.isLt; unfold inner depth at *; omega⟩ : Fin (depth n)) = s := by ext; simp [inner]
  simp [h]
  split <;> rfl

theorem fold_middle {n} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n)
    (b : Bool) (l : List (Fin (depth n))) (x : A n) :
    (l.map (inner hn)).foldl (step (combine hn π cfg)) (join b x) =
      join b (l.foldl (step (cfg b)) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [List.map_cons,List.foldl_cons,combine_middle]; exact ih _

theorem stage_list {n} (hn : 0<n) :
    List.ofFn (fun s : Fin (depth (n+1)) => s) =
      fstStage :: (List.ofFn (fun s : Fin (depth n) => s)).map (inner hn) ++ [lstStage] := by
  apply List.ext_getElem
  · simp only [List.length_cons,List.length_append,List.length_map,List.length_ofFn,List.length_singleton,List.length_nil]; unfold depth; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    cases i with
    | zero => simp [fstStage]
    | succ i =>
      simp only [List.cons_append,List.getElem_cons_succ]
      by_cases hi : i < depth n
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [inner,List.getElem_map,List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using hi)]
        apply Fin.ext
        have : i=depth n := by simp only [List.length_cons,List.length_append,List.length_map,List.length_ofFn,List.length_singleton,List.length_nil] at h2; unfold depth at *; omega
        simp [lstStage,this,depth]; omega

theorem run_combine {n} (hn : 0<n) (π : A (n+1) ≃ A (n+1)) (cfg : Bool → Config n)
    (hF : ∀ a, color π (flip a)=!color π a)
    (hQ : ∀ a, color π (q π a)=!color π a)
    (hr : ∀ b x, run (cfg b) x = child π b x) (x : A (n+1)) :
    run (combine hn π cfg) x=π x := by
  change (List.ofFn (fun s : Fin (depth (n+1)) => s)).foldl (step (combine hn π cfg)) x = _
  rw [stage_list hn]
  simp only [List.cons_append,List.foldl_cons,List.foldl_append]
  rw [combine_first hn π cfg x hF,fold_middle hn π cfg]
  change step (combine hn π cfg) (join (color π x) (run (cfg (color π x)) (hi x))) lstStage = _
  rw [hr]
  unfold child
  rw [choose_of_color π hF x]
  exact combine_last hn π cfg x hQ

theorem routing_exists (hF : ∀ {n} (π : A (n+1) ≃ A (n+1)) a, color π (flip a)=!color π a)
    (hQ : ∀ {n} (π : A (n+1) ≃ A (n+1)) a, color π (q π a)=!color π a) :
    ∀ n (π : A n ≃ A n), ∃ cfg : Config n, ∀ x, run cfg x=π x := by
  intro n
  induction n with
  | zero =>
    intro π
    exact ⟨fun _ _ => false, fun x => by exact Subsingleton.elim _ _⟩
  | succ n ih =>
    intro π
    by_cases hn : n=0
    · subst n
      let cfg : Config 1 := fun _ _ => lo (π (join false 0#0))
      refine ⟨cfg,?_⟩
      intro a
      have h := join_hi_lo a
      have h0 : hi a=0#0 := BitVec.of_length_zero
      rw [h0] at h
      rw [← h]
      cases lo a
      · have hπ := join_hi_lo (π (join false 0#0))
        have hp : hi (π (join false 0#0))=0#0 := BitVec.of_length_zero
        rw [hp] at hπ
        change (if lo (π (join false 0#0)) then flip (join false 0#0) else join false 0#0)=π (join false 0#0)
        rw [← hπ,flip_join]
        cases lo (π (join false 0#0)) <;> rfl
      · have hp : π (join true 0#0)=flip (π (join false 0#0)) := by
          have h' : hi (π (join true 0#0))=hi (π (join false 0#0)) := by rw [BitVec.of_length_zero (x:=hi (π (join true 0#0))),BitVec.of_length_zero (x:=hi (π (join false 0#0)))]
          rcases same_hi h' with hh|hh
          · have := congrArg lo (π.injective hh)
            simp at this
          · exact hh
        have hπ := join_hi_lo (π (join false 0#0))
        have hz : hi (π (join false 0#0))=0#0 := BitVec.of_length_zero
        rw [hz] at hπ
        change (if lo (π (join false 0#0)) then flip (join true 0#0) else join true 0#0)=π (join true 0#0)
        rw [hp,← hπ,flip_join,flip_join]
        cases lo (π (join false 0#0)) <;> rfl
    · have hn' : 0<n := by omega
      have hc : ∀ b, ∃ cfg : Config n, ∀ x, run cfg x=child π b x :=
        fun b => ih (childEquiv π (hF π) (hQ π) b)
      choose cfg hcfg using hc
      exact ⟨combine hn' π cfg, run_combine hn' π cfg (hF π) (hQ π) hcfg⟩
end BenesLocal


/- Source inspiration: OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2 (lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64, Apache-2.0).
OAI/Hierarchy/GridWiringNetwork.lean (blob c67720db8961fde7986b245c540224f329bb5cbe), railPin, source_read, network_eval: typed pin maps and local evaluation correspondence motivate the actual remapped wires in this construction.
OAI/Computability/VPVNP/RAMTranscript.lean (blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e), localRecords, Validator, validators_iff: local semantic obligations composed to global correspondence; no source text or proof imported or assumed.
All code here newly proved locally with pinned Mathlib; BenesWire interface supplied by companion native helper.
-/
namespace BenesCompiler

abbrev Gate := Fin 16 × Nat × Nat
def step (state : Array Bool) (gate : Gate) : Array Bool :=
  let x := state.getD gate.2.1 false
  let y := state.getD gate.2.2 false
  state.push (Nat.testBit gate.1.val ((if x then 2 else 0) + (if y then 1 else 0)))

def run (state : Array Bool) (gates : List Gate) := gates.foldl step state

theorem step_size (state : Array Bool) (g : Gate) :
    (step state g).size = state.size + 1 := by simp [step]

theorem run_size (state : Array Bool) (gates : List Gate) :
    (run state gates).size = state.size + gates.length := by
  induction gates generalizing state with
  | nil => simp [run]
  | cons g gs ih =>
    simp only [run,List.foldl_cons,List.length_cons] at *
    rw [ih,step_size]
    omega

theorem step_preserves (state : Array Bool) (g : Gate) (i : Nat) (hi : i < state.size) :
    (step state g).getD i false = state.getD i false := by
  simp [step,Array.getD,hi,Nat.le_of_lt hi,Array.getElem_push_lt hi]

theorem run_preserves (state : Array Bool) (gates : List Gate) (i : Nat) (hi : i < state.size) :
    (run state gates).getD i false = state.getD i false := by
  induction gates generalizing state with
  | nil => rfl
  | cons g gs ih =>
    change (run (step state g) gs).getD i false = _
    rw [ih _ (by rw [step_size]; omega)]
    exact step_preserves state g i hi

theorem run_append (state : Array Bool) (gs hs : List Gate) :
  run state (gs ++ hs) = run (run state gs) hs := by simp [run,List.foldl_append]

theorem poly_rec (cost : Nat → Nat) (c k : Nat) (c0 : cost 0 ≤ c)
    (rec : ∀ n, cost (n+1) ≤ 2 * cost n + c * (2^(n+1))^k) :
    ∀ n, cost n ≤ c * (2^n)^(k+2) := by
  intro n
  induction n with
  | zero => simpa using c0
  | succ n ih =>
    have hpow : 4 ≤ 2^(k+2) := by
      rw [pow_add]
      have h : 0 < 2^k := by positivity
      omega
    have hT : 0 < (2:Nat)^n := by positivity
    have hT' : 2 ≤ (2:Nat)^(n+1) := by rw [pow_succ]; omega
    have h1 : 4 * (c * (2^n)^(k+2)) ≤ c * (2^(n+1))^(k+2) := by
      rw [pow_succ 2 n, mul_pow]
      calc
        _ = (c * (2^n)^(k+2)) * 4 := by ring
        _ ≤ (c * (2^n)^(k+2)) * 2^(k+2) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
    have h2 : 4 * (c * (2^(n+1))^k) ≤ c * (2^(n+1))^(k+2) := by
      rw [pow_add]
      have h : 4 ≤ ((2:Nat)^(n+1))^2 := by nlinarith
      calc
        _ = (c * (2^(n+1))^k) * 4 := by ring
        _ ≤ (c * (2^(n+1))^k) * ((2:Nat)^(n+1))^2 := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    have hr := rec n
    omega
def fresh (state : Array Bool) (g : Gate) :=
  Nat.testBit g.1.val ((if state.getD g.2.1 false then 2 else 0) +
    (if state.getD g.2.2 false then 1 else 0))

theorem step_fresh (state : Array Bool) (g : Gate) :
  (step state g).getD state.size false = fresh state g := by
  simp [step,fresh,Array.getD]

def remap (i0 dst : Nat) (m : Nat → Nat) (i : Nat) :=
  if i < i0 then m i else dst + (i - i0)

def mapGate (r : Nat → Nat) (g : Gate) : Gate :=
  (g.1,r g.2.1,r g.2.2)

def wf (i : Nat) : List Gate → Prop
  | [] => True
  | g::gs => g.2.1 < i ∧ g.2.2 < i ∧ wf (i+1) gs

theorem remap_lt {i0 dst : Nat} {m : Nat → Nat}
    (hm : ∀ i < i0, m i < dst) {j i : Nat}
    (hi : i < i0+j) : remap i0 dst m i < dst+j := by
  unfold remap
  split
  · have := hm i ‹i < i0›; omega
  · omega

theorem wf_copy (i0 dst : Nat) (m : Nat → Nat) (hm : ∀ i < i0, m i < dst)
    (gs : List Gate) (k : Nat) (h : wf (i0+k) gs) :
    wf (dst+k) (gs.map (mapGate (remap i0 dst m))) := by
  induction gs generalizing k with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨h1,h2,h3⟩ := h
    change remap i0 dst m g.2.1 < dst+k ∧ remap i0 dst m g.2.2 < dst+k ∧ _
    refine ⟨remap_lt hm h1,remap_lt hm h2,?_⟩
    convert ih (k+1) (by simpa [Nat.add_assoc] using h3) using 1 <;> omega

theorem run_copy (i0 dst : Nat) (m : Nat → Nat) (hm : ∀ i < i0, m i < dst)
    (gs : List Gate) (k : Nat) (a b : Array Bool)
    (ha : a.size = i0+k) (hb : b.size = dst+k)
    (hw : wf (i0+k) gs)
    (hmatch : ∀ i < i0+k, a.getD i false = b.getD (remap i0 dst m i) false) :
    ∀ i < i0+k+gs.length,
      (run a gs).getD i false =
      (run b (gs.map (mapGate (remap i0 dst m)))).getD (remap i0 dst m i) false := by
  induction gs generalizing k a b with
  | nil => simpa [run] using hmatch
  | cons g gs ih =>
    obtain ⟨h1,h2,h3⟩ := hw
    intro i hi
    let g' := mapGate (remap i0 dst m) g
    change (run (step a g) gs).getD i false = (run (step b g') (gs.map _)).getD _ false
    apply ih (k+1) (step a g) (step b g')
    · rw [step_size,ha]; omega
    · rw [step_size,hb]; omega
    · simpa [Nat.add_assoc] using h3
    · intro j hj
      by_cases hl : j < i0+k
      · rw [step_preserves _ _ _ (by omega),step_preserves _ _ _ (by rw [hb]; exact remap_lt hm hl)]
        exact hmatch j hl
      · have he : j = i0+k := by omega
        subst j
        have hr : remap i0 dst m (i0+k) = dst+k := by simp [remap]
        rw [hr,← ha,← hb,step_fresh,step_fresh]
        simp [fresh,g',mapGate,hmatch g.2.1 h1,hmatch g.2.2 h2]
    · simpa [List.length_cons] using (show i < i0+(k+1)+gs.length by simp only [List.length_cons] at hi; omega)
theorem wf_append (i : Nat) (gs hs : List Gate) :
    wf i (gs ++ hs) ↔ wf i gs ∧ wf (i+gs.length) hs := by
  induction gs generalizing i with
  | nil => simp [wf]
  | cons g gs ih =>
    simp only [List.cons_append,wf,List.length_cons,ih]
    rw [show i+1+gs.length = i+(gs.length+1) by omega]
    tauto

theorem wf_zipIdx (i : Nat) (gs : List Gate) (a : Nat) :
    wf (i+a) gs ↔ ∀ entry ∈ gs.zipIdx a,
      entry.1.2.1 < i + entry.2 ∧ entry.1.2.2 < i + entry.2 := by
  induction gs generalizing a with
  | nil => simp [wf]
  | cons g gs ih =>
    simp only [wf,List.zipIdx_cons,List.mem_cons,forall_eq_or_imp]
    have h := ih (a+1)
    rw [← h,← Nat.add_assoc]
    tauto

theorem copy_initial_wf (i0 dst : Nat) (m : Nat → Nat) (hm : ∀ i < i0, m i < dst)
    (gs : List Gate) (h : wf i0 gs) :
    wf dst (gs.map (mapGate (remap i0 dst m))) := by
  simpa using wf_copy i0 dst m hm gs 0 (by simpa using h)

theorem copy_initial_run (i0 dst : Nat) (m : Nat → Nat) (hm : ∀ i < i0, m i < dst)
    (gs : List Gate) (a b : Array Bool)
    (ha : a.size = i0) (hb : b.size = dst) (hw : wf i0 gs)
    (hmatch : ∀ i < i0, a.getD i false = b.getD (m i) false) :
    ∀ i < i0+gs.length, (run a gs).getD i false =
      (run b (gs.map (mapGate (remap i0 dst m)))).getD (remap i0 dst m i) false := by
  apply run_copy i0 dst m hm gs 0 a b ha hb hw
  intro i hi
  rw [Nat.add_zero] at hi
  simpa [remap, hi] using hmatch i hi

end BenesCompiler

namespace BenesCompiler
open BenesWire
def place {n m dst : Nat} (p : Frag n m) (embedding : Fin n → Fin dst) : Frag dst m where
  gates := p.gates.map (mapGate (remap n dst (fun i => if h : i < n then (embedding ⟨i,h⟩).val else 0)))
  outs j := remap n dst (fun i => if h : i < n then (embedding ⟨i,h⟩).val else 0) (p.outs j)
  sound := (wf_zipIdx dst _ 0).mp (by
    rw [Nat.add_zero]
    apply copy_initial_wf
    · intro i hi; simp only [dif_pos hi]; exact (embedding ⟨i,hi⟩).isLt
    · have h := (wf_zipIdx n p.gates 0).mpr p.sound; simpa using h)
  bound j := by
    simp only [List.length_map]
    apply remap_lt
    · intro i hi; simp only [dif_pos hi]; exact (embedding ⟨i,hi⟩).isLt
    · exact p.bound j

theorem place_length {n m dst : Nat} (p : Frag n m) (embedding : Fin n → Fin dst) :
    (place p embedding).gates.length = p.gates.length := by simp [place]

theorem place_run {n m dst : Nat} (p : Frag n m) (embedding : Fin n → Fin dst)
    (a b : Array Bool) (ha : a.size = n) (hb : b.size = dst)
    (hm : ∀ i : Fin n, a.getD i.val false = b.getD (embedding i).val false) :
    (place p embedding).run b = p.run a := by
  funext j
  symm
  change (run a p.gates).getD (p.outs j) false =
    (run b (p.gates.map _)).getD _ false
  apply copy_initial_run n dst _ _ p.gates a b ha hb _ _ _ (p.bound j)
  · intro i hi; simp only [dif_pos hi]; exact (embedding ⟨i,hi⟩).isLt
  · have h := (wf_zipIdx n p.gates 0).mpr p.sound; simpa using h
  · intro i hi; simpa only [dif_pos hi] using hm ⟨i,hi⟩

-- Plug the outputs of p into the input pins of q, without recomputing p.
def serial {n m k} (p : Frag n m) (q : Frag m k) : Frag n k :=
  compose p (place q (fun i => ⟨p.outs i,p.bound i⟩))

theorem serial_length {n m k} (p : Frag n m) (q : Frag m k) :
   (serial p q).gates.length = p.gates.length+q.gates.length := by
  simp [serial,compose,place]

theorem serial_run {n m k} (p : Frag n m) (q : Frag m k) (a : Array Bool)
    (ha : a.size = n) (b : Array Bool) (hb : b.size = m)
    (h : ∀ i : Fin m, b.getD i.val false = p.run a i) :
    (serial p q).run a = q.run b := by
  unfold serial
  rw [compose_run]
  apply place_run _ _ b _ hb
  · rw [size_eval,ha]
  · exact h


def retain {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k) : Frag n (m+k) where
  gates := p.gates ++ q.gates
  outs := Fin.addCases p.outs q.outs
  sound := (valid_append ..).mpr ⟨p.sound,q.sound⟩
  bound j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left,List.length_append]
      have := p.bound i; omega
    · simp only [Fin.addCases_right,List.length_append]
      have := q.bound i; omega

theorem retain_left {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k)
    (a : Array Bool) (ha : a.size = n) (i : Fin m) :
    (retain p q).run a (Fin.castAdd k i) = p.run a i := by
  simp only [Frag.run,retain,Fin.addCases_left,eval_append]
  apply eval_old
  rw [size_eval,ha]
  exact p.bound i

theorem retain_right {n m k} (p : Frag n m) (q : Frag (n+p.gates.length) k)
    (a : Array Bool) (i : Fin k) :
    (retain p q).run a (Fin.natAdd m i) = q.run (eval a p.gates) i := by
  simp [Frag.run,retain,eval_append]

def parallel {n m k} (p : Frag n m) (q : Frag n k) : Frag n (m+k) :=
  retain p (place q (fun i => ⟨i.val,by have := i.isLt; omega⟩))

theorem parallel_length {n m k} (p : Frag n m) (q : Frag n k) :
    (parallel p q).gates.length = p.gates.length+q.gates.length := by
  simp [parallel,retain,place]

theorem parallel_left {n m k} (p : Frag n m) (q : Frag n k)
    (a : Array Bool) (ha : a.size = n) (i : Fin m) :
    (parallel p q).run a (Fin.castAdd k i) = p.run a i :=
  retain_left p _ a ha i

theorem parallel_right {n m k} (p : Frag n m) (q : Frag n k)
    (a : Array Bool) (ha : a.size = n) (i : Fin k) :
    (parallel p q).run a (Fin.natAdd m i) = q.run a i := by
  unfold parallel
  rw [retain_right,place_run _ _ a _ ha (by rw [size_eval,ha])]
  intro j
  symm
  exact eval_old a p.gates j.val (by simpa [ha] using j.isLt)

end BenesCompiler

namespace BenesCompiler
theorem n_le_slots (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2:Nat)^n := by positivity
    omega

theorem endpoint_budget (n c k len : Nat) (h : len ≤ c*(2^n)^(k+2)) :
    2+2^n*n+len+(2*n-1)*2^(n-1) ≤ (c+5)*(2^n)^(k+2) := by
  let T := (2:Nat)^n
  change 2+T*n+len+(2*n-1)*2^(n-1) ≤ (c+5)*T^(k+2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hn : n ≤ T := n_le_slots n
  have hs : (2:Nat)^(n-1) ≤ T := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : T^2 ≤ T^(k+2) := Nat.pow_le_pow_right hT (by omega)
  have h1 : T*n ≤ T^2 := by simpa [pow_two] using Nat.mul_le_mul_left T hn
  have h2 : (2*n-1)*2^(n-1) ≤ 2*T^2 := by
    calc
      _ ≤ (2*T)*T := Nat.mul_le_mul (by omega) hs
      _ = _ := by ring
  have h3 : 2 ≤ 2*T^2 := by nlinarith
  have h4 : (c+5)*T^(k+2) = c*T^(k+2)+5*T^(k+2) := by ring
  change len ≤ c*T^(k+2) at h
  omega
end BenesCompiler

namespace BenesNext
open BenesLocal BenesWire
def I (n : Nat) := 2+2^n*n
def O (n : Nat) := depth n * 2^(n-1)
def ix {n} (s : Fin (depth n)) (p : A (n-1)) : Fin (O n) :=
  ⟨s.val*2^(n-1)+p.toNat, by
    have h := p.isLt
    have hs := s.isLt
    unfold O
    calc
      _ < (s.val+1)*2^(n-1) := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)⟩
noncomputable def childP {n} (π : A (n+1) ≃ A (n+1)) (b : Bool) : A n ≃ A n :=
  childEquiv π (BenesOrbit.color_flip π) (BenesOrbit.color_q π) b
end BenesNext

namespace BenesNext
open BenesLocal BenesWire

theorem childP_bit {n} (π : A (n+1) ≃ A (n+1)) (b : Bool) (x : A n) (j : Nat) :
    (childP π b x).getLsbD j =
    if color π (join false x) = b then (π (join false x)).getLsbD (j+1)
    else (π (join true x)).getLsbD (j+1) := by
  change (hi (π (choose π b x))).getLsbD j = _
  unfold choose
  split
  · have h := congrArg (fun a : A (n+1) => a.getLsbD (j+1)) (join_hi_lo (π (join false x)))
    simpa only [join_bitsS] using h
  · have h := congrArg (fun a : A (n+1) => a.getLsbD (j+1)) (join_hi_lo (π (join true x)))
    simpa only [join_bitsS] using h

theorem native_pin_cases (n : Nat) (i : Fin (I n)) :
    i = nativeZero n ∨ i = nativeOne n ∨ ∃ (x : A n) (j : Fin n), i = tablePin x j := by
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  by_cases h1 : i.val = 1
  · right; left; exact Fin.ext h1
  right; right
  have hi := i.isLt
  unfold I at hi
  have hn : 0<n := by
    by_contra hh
    have hz : n=0 := by omega
    subst n
    change i.val < 2 at hi
    omega
  let k := i.val-2
  have hk : k < 2^n*n := by dsimp [k]; omega
  have hx : k/n < 2^n := (Nat.div_lt_iff_lt_mul hn).mpr hk
  refine ⟨BitVec.ofNat n (k/n), ⟨k%n,Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  simp only [tablePin,rowPin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  have hh := Nat.mod_add_div k n
  rw [Nat.mul_comm n (k/n)] at hh
  dsimp [k] at *
  omega

theorem childBitFrag (n : Nat) (b : Bool) (i : Fin (I n)) :
    ∃ p : Frag (I (n+1)) 1, p.gates.length ≤ 64*(2^(n+1))^5+3 ∧
    ∀ π : A (n+1) ≃ A (n+1), p.run (nativeInput π) 0 = (nativeInput (childP π b)).getD i.val false := by
  rcases native_pin_cases n i with h|h|⟨x,j,h⟩
  · subst i
    exact ⟨project _ 1 (fun _ => nativeZero (n+1)), by simp [project], fun π => by
      change (nativeInput π).getD (nativeZero (n+1)).val false = _
      rw [nativeZero_read,nativeZero_read]⟩
  · subst i
    exact ⟨project _ 1 (fun _ => nativeOne (n+1)), by simp [project], fun π => by
      change (nativeInput π).getD (nativeOne (n+1)).val false = _
      rw [nativeOne_read,nativeOne_read]⟩
  · subst i
    obtain ⟨p,hp,ep⟩ := nativeColor_exact (join false x)
    let jin : Fin (n+1) := ⟨j.val+1,by omega⟩
    let c : Expr (I (n+1)+p.gates.length) := .pin (outPin p 0)
    let a : Expr (I (n+1)+p.gates.length) := .pin (liftPin p (tablePin (join false x) jin))
    let d : Expr (I (n+1)+p.gates.length) := .pin (liftPin p (tablePin (join true x) jin))
    let e := if b then c.mux a d else c.mux d a
    have he : e.cost = 3 := by cases b <;> rfl
    obtain ⟨q,hq,eq⟩ := e.compile _ (Nat.le_refl _)
    refine ⟨compose p q, ?_, ?_⟩
    · simp [compose]; omega
    · intro π
      have hw : (nativeInput π).size = I (n+1) := rowInputs_size _
      have hsize : (eval (nativeInput π) p.gates).size = I (n+1)+p.gates.length := by rw [size_eval,hw]
      unfold I at *
      rw [compose_run, eq _ hsize, nativeTable_read, childP_bit]
      have hc : c.denote (eval (nativeInput π) p.gates) = color π (join false x) := ep π
      have ha : a.denote (eval (nativeInput π) p.gates) = (π (join false x)).getLsbD (j.val+1) := by
        change (eval (nativeInput π) p.gates).getD (tablePin (join false x) jin).val false = _
        rw [eval_old _ _ _ (by rw [hw]; exact (tablePin (join false x) jin).isLt),nativeTable_read]
      have hd : d.denote (eval (nativeInput π) p.gates) = (π (join true x)).getLsbD (j.val+1) := by
        change (eval (nativeInput π) p.gates).getD (tablePin (join true x) jin).val false = _
        rw [eval_old _ _ _ (by rw [hw]; exact (tablePin (join true x) jin).isLt),nativeTable_read]
      cases b
      · rw [show e = c.mux d a from rfl, Expr.mux_denote,hc,hd,ha]
        cases color π (join false x) <;> rfl
      · rw [show e = c.mux a d from rfl, Expr.mux_denote,hc,ha,hd]

theorem singletonBatch {N m B : Nat} {σ : Type} (w : σ → Array Bool) (hw : ∀ s, (w s).size=N)
    (v : σ → Fin m → Bool)
    (h : ∀ i, ∃ p : Frag N 1, p.gates.length ≤ B ∧ ∀ s, p.run (w s) 0 = v s i) :
    ∃ p : Frag N m, p.gates.length ≤ m*B ∧ ∀ s i, p.run (w s) i = v s i := by
  induction m with
  | zero =>
    exact ⟨project N 0 (fun i => i.elim0), by simp [project], fun s i => i.elim0⟩
  | succ m ih =>
    obtain ⟨p,hp,ep⟩ := ih (fun s i => v s i.castSucc) (fun i => h i.castSucc)
    obtain ⟨q,hq,eq⟩ := h (Fin.last m)
    refine ⟨BenesCompiler.parallel p q, ?_, ?_⟩
    · rw [BenesCompiler.parallel_length,Nat.succ_mul]; omega
    · intro s i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have he : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
        conv_lhs => rw [he]
        rw [BenesCompiler.parallel_right p q _ (hw s),eq]
      · exact (BenesCompiler.parallel_left p q _ (hw s) i).trans (ep s i)

theorem childFrag (n : Nat) (b : Bool) : ∃ p : BenesWire.Frag (I (n+1)) (I n), p.gates.length ≤ 512*(2^(n+1))^7 ∧ ∀ (π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1)) (i : Fin (I n)), p.run (BenesWire.nativeInput π) i = (BenesWire.nativeInput (childP π b)).getD i.val false := by
  obtain ⟨p,hp,ep⟩ := singletonBatch (fun π : A (n+1) ≃ A (n+1) => nativeInput π)
    (fun _ => rowInputs_size _) (fun π i => (nativeInput (childP π b)).getD i.val false) (childBitFrag n b)
  refine ⟨p,hp.trans ?_,ep⟩
  let T := (2:Nat)^(n+1)
  have hT : 2 ≤ T := by
    dsimp [T]; rw [pow_succ]
    have h : 0<2^n := by positivity
    omega
  have hn : n ≤ T := (Nat.le_succ n).trans (n_le_twopow _)
  have hpow : 2^n ≤ T := by dsimp [T]; rw [pow_succ]; omega
  have hI : I n ≤ 2*T^2 := by
    unfold I
    have := Nat.mul_le_mul hpow hn
    nlinarith
  have hB : 64*T^5+3 ≤ 128*T^5 := by
    have : 0 < T^5 := by positivity
    omega
  calc
    _ ≤ (2*T^2)*(128*T^5) := Nat.mul_le_mul hI hB
    _ ≤ 512*T^7 := by ring_nf; omega
end BenesNext

namespace BenesNext
open BenesLocal BenesWire BenesCompiler

theorem batch_single {N m B : Nat} (parts : Fin m → Frag N 1)
    (h : ∀ i, (parts i).gates.length ≤ B) :
    ∃ p : Frag N m, p.gates.length ≤ m*B ∧
      ∀ a : Array Bool, a.size=N → ∀ i, p.run a i=(parts i).run a 0 := by
  induction m with
  | zero =>
    refine ⟨project N 0 (fun i => Fin.elim0 i),by simp [project],?_⟩
    intro a ha i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨p,hp,ep⟩ := ih (fun i => parts i.castSucc) (fun i => h i.castSucc)
    let q := parts (Fin.last m)
    refine ⟨parallel p q,?_ ,?_⟩
    · rw [parallel_length,Nat.succ_mul]
      exact Nat.add_le_add hp (h (Fin.last m))
    · intro a ha i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (parallel p q).run a (Fin.natAdd m (0 : Fin 1)) = q.run a 0
        exact parallel_right p q a ha 0
      · change (parallel p q).run a (Fin.castAdd 1 j) = (parts j.castSucc).run a 0
        rw [parallel_left p q a ha j,ep a ha j]

theorem outer_budget (n : Nat) :
    2^n * (128*(2^(n+1))^5) ≤ 512*(2^(n+1))^7 := by
  let T := 2^(n+1)
  have ht : 1≤T := by dsimp [T]; exact Nat.one_le_pow _ _ (by decide)
  have hn : 2^n ≤ T := by dsimp [T]; rw [Nat.pow_succ]; omega
  change 2^n*(128*T^5) ≤ 512*T^7
  calc
    _ ≤ T*(128*T^5) := Nat.mul_le_mul_right _ hn
    _ = 128*T^6 := by ring
    _ ≤ 512*T^7 := by
      have h := Nat.pow_le_pow_right (show 0<T by omega) (show 6≤7 by decide)
      omega

theorem firstFrag (n : Nat) : ∃ p : BenesWire.Frag (I (n+1)) (2^n),
    p.gates.length ≤ 512*(2^(n+1))^7 ∧
    ∀ (π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1)) (x : BenesLocal.A n),
      p.run (BenesWire.nativeInput π) x.toFin = BenesLocal.firstSetting π x := by
  have h : ∀ i : Fin (2^n), ∃ p : Frag (I (n+1)) 1,
    p.gates.length ≤ 64*(2^(n+1))^5 ∧ ∀ π : A (n+1) ≃ A (n+1),
    p.run (nativeInput π) 0=firstSetting π (BitVec.ofNat n i.val) := by
    intro i
    exact nativeColor_exact (join false (BitVec.ofNat n i.val))
  choose parts hp ep using h
  obtain ⟨p,hb,eb⟩ := batch_single parts hp
  refine ⟨p, hb.trans (le_trans (Nat.mul_le_mul_left _ (show 64*(2^(n+1))^5≤128*(2^(n+1))^5 by omega)) (outer_budget n)),?_⟩
  intro π x
  rw [eb (nativeInput π) (rowInputs_size _) x.toFin,ep]
  simp

theorem nativeLast {n} (x : A n) :
    ∃ p : Frag (I (n+1)) 1, p.gates.length ≤ 128*(2^(n+1))^5 ∧
      ∀ π : A (n+1) ≃ A (n+1), p.run (nativeInput π) 0=lastSetting π x := by
  let k := n+1
  let z := nativeZero k
  let o := nativeOne k
  let v := join false x
  let a := constPins z o v
  obtain ⟨p,hp,ep⟩ := specInverse (k:=k) (I k) z o a tablePin
  obtain ⟨q,hq,eq⟩ := specColor (liftPin p z) (liftPin p o) (outPin p)
    (fun y i => liftPin p (tablePin y i))
  refine ⟨compose p q,?_,?_⟩
  · have hc := hq.trans (colorBudget_bound k)
    have hk := n_le_slots k
    let T := 2^k
    have hT : 0<T := pow_pos (by decide) _
    have h1 : k*(T*(4*k+3))≤T*(T*(7*T)) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by omega))
    have h2 : T*(T*(7*T))=7*T^3 := by ring
    rw [h2] at h1
    have h3 : T^3≤T^5 := Nat.pow_le_pow_right hT (by decide)
    simp only [compose,List.length_append]
    change p.gates.length+q.gates.length ≤ 128*T^5
    change p.gates.length ≤ k*(T*(4*k+3)) at hp
    change q.gates.length ≤ 64*T^5 at hc
    omega
  · intro π
    rw [compose_run]
    have hw : (nativeInput π).size=I k := rowInputs_size _
    have hkeep (i : Fin (I k)) :
        (eval (nativeInput π) p.gates).getD (liftPin p i).val false =
        (nativeInput π).getD i.val false :=
      eval_old _ _ _ (by rw [hw]; exact i.isLt)
    have hw' : (eval (nativeInput π) p.gates).size = I k+p.gates.length := by
      rw [size_eval,hw]
    unfold lastSetting
    rw [← orbitColor_eq]
    apply eq _ hw' (by exact (hkeep z).trans (nativeZero_read π))
      (by exact (hkeep o).trans (nativeOne_read π)) (π.symm v) π
    · intro j
      exact ep _ hw (nativeZero_read π) (nativeOne_read π) v π
        (constPins_correct _ _ _ (nativeZero_read π) (nativeOne_read π) v)
        (nativeTable_read π) j
    · intro y j
      exact (hkeep (tablePin y j)).trans (nativeTable_read π y j)

theorem lastFrag (n : Nat) : ∃ p : BenesWire.Frag (I (n+1)) (2^n),
    p.gates.length ≤ 512*(2^(n+1))^7 ∧
    ∀ (π : BenesLocal.A (n+1) ≃ BenesLocal.A (n+1)) (x : BenesLocal.A n),
      p.run (BenesWire.nativeInput π) x.toFin = BenesLocal.lastSetting π x := by
  have h : ∀ i : Fin (2^n), ∃ p : Frag (I (n+1)) 1,
    p.gates.length ≤ 128*(2^(n+1))^5 ∧ ∀ π : A (n+1) ≃ A (n+1),
    p.run (nativeInput π) 0=lastSetting π (BitVec.ofNat n i.val) :=
      fun i => nativeLast (BitVec.ofNat n i.val)
  choose parts hp ep using h
  obtain ⟨p,hb,eb⟩ := batch_single parts hp
  refine ⟨p,hb.trans (outer_budget n),?_⟩
  intro π x
  rw [eb (nativeInput π) (rowInputs_size _) x.toFin,ep]
  simp
end BenesNext


namespace BenesNext
open BenesLocal BenesWire
open BenesCompiler

def decodeStage {n : Nat} (j : Fin (O (n+1))) : Fin (depth (n+1)) :=
  ⟨j.val / 2^n, by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [O] using j.isLt⟩

def decodePair {n : Nat} (j : Fin (O (n+1))) : A n :=
  BitVec.ofNat n (j.val % 2^n)

theorem decodeStage_ix {n : Nat} (s : Fin (depth (n+1))) (x : A n) :
    decodeStage (ix s x) = s := by
  apply Fin.ext
  change (s.val * 2^n + x.toNat) / 2^n = s.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt x.isLt]
  simp

theorem decodePair_ix {n : Nat} (s : Fin (depth (n+1))) (x : A n) :
    decodePair (ix s x) = x := by
  unfold decodePair ix
  simp [Nat.mod_eq_of_lt x.isLt]

def routeOutput {n : Nat} (hn : 0<n) (s : Fin (depth (n+1))) (x : A n) :
    Fin ((2^n+2^n)+(O n+O n)) :=
  if h0 : s.val=0 then Fin.castAdd (O n+O n) (Fin.castAdd (2^n) x.toFin)
  else if h1 : s.val=depth (n+1)-1 then Fin.castAdd (O n+O n) (Fin.natAdd (2^n) x.toFin)
  else
    let t : Fin (depth n) := ⟨s.val-1, by have h := s.isLt; unfold depth at *; omega⟩
    let q := x.cast (by omega : n=(n-1)+1)
    Fin.natAdd (2^n+2^n) (if lo q then Fin.natAdd (O n) (ix t (hi q)) else Fin.castAdd (O n) (ix t (hi q)))

def reindexFrag {a b c : Nat} (p : Frag a b) (e : Fin c → Fin b) : Frag a c :=
  ⟨p.gates,fun i => p.outs (e i),p.sound,fun i => p.bound (e i)⟩

theorem reindexFrag_run {a b c : Nat} (p : Frag a b) (e : Fin c → Fin b) (w : Array Bool) (i : Fin c) :
    (reindexFrag p e).run w i = p.run w (e i) := rfl

theorem assemble {n : Nat} (hn : 0<n) (f l : Frag (I (n+1)) (2^n)) (u v : Frag (I (n+1)) (O n)) :
∃ p : Frag (I (n+1)) (O (n+1)), p.gates.length ≤ f.gates.length+l.gates.length+u.gates.length+v.gates.length ∧ ∀ w : Array Bool, w.size=I (n+1) → ∀ (π : A (n+1) ≃ A (n+1)), (∀ x : A n, f.run w x.toFin = firstSetting π x) → (∀ x : A n, l.run w x.toFin = lastSetting π x) → ∀ (s : Fin (depth (n+1))) (x : A n), p.run w (ix s x) = combine hn π (fun b t y => if b then v.run w (ix t y) else u.run w (ix t y)) s x := by
  let r := parallel (parallel f l) (parallel u v)
  let p := reindexFrag r (fun j => routeOutput hn (decodeStage j) (decodePair j))
  refine ⟨p,?_,?_⟩
  · simp [p,r,reindexFrag,parallel_length]; omega
  · intro w hw π hf hl s x
    change (reindexFrag r _).run w (ix s x) = _
    rw [reindexFrag_run,decodeStage_ix,decodePair_ix]
    unfold routeOutput combine
    by_cases h0 : s.val=0
    · rw [dif_pos h0,dif_pos h0]
      rw [show r = parallel (parallel f l) (parallel u v) from rfl, parallel_left _ _ _ hw, parallel_left _ _ _ hw]
      exact hf x
    · rw [dif_neg h0,dif_neg h0]
      by_cases h1 : s.val=depth (n+1)-1
      · rw [dif_pos h1,dif_pos h1]
        rw [show r = parallel (parallel f l) (parallel u v) from rfl, parallel_left _ _ _ hw, parallel_right _ _ _ hw]
        exact hl x
      · rw [dif_neg h1,dif_neg h1]
        rw [show r = parallel (parallel f l) (parallel u v) from rfl, parallel_right _ _ _ hw]
        split
        · rename_i h
          simp only [h,if_true]
          exact parallel_right u v w hw _
        · rename_i h
          simp only [h,if_false]
          exact parallel_left u v w hw _
end BenesNext
namespace BenesNext
open BenesLocal BenesWire BenesCompiler

def Good {n : Nat} (p : Frag (I n) (O n)) : Prop :=
  ∀ π : A n ≃ A n, ∀ a, BenesLocal.run (fun s x => p.run (nativeInput π) (ix s x)) a = π a

def ChildSupplier := ∀ (n : Nat) (b : Bool), ∃ p : Frag (I (n+1)) (I n),
  p.gates.length ≤ 512*(2^(n+1))^7 ∧
  ∀ (π : A (n+1) ≃ A (n+1)) (i : Fin (I n)),
    p.run (nativeInput π) i = (nativeInput (childP π b)).getD i.val false

def FirstSupplier := ∀ n : Nat, ∃ p : Frag (I (n+1)) (2^n),
  p.gates.length ≤ 512*(2^(n+1))^7 ∧
  ∀ (π : A (n+1) ≃ A (n+1)) (x : A n),
    p.run (nativeInput π) x.toFin = firstSetting π x

def LastSupplier := ∀ n : Nat, ∃ p : Frag (I (n+1)) (2^n),
  p.gates.length ≤ 512*(2^(n+1))^7 ∧
  ∀ (π : A (n+1) ≃ A (n+1)) (x : A n),
    p.run (nativeInput π) x.toFin = lastSetting π x

def AssembleSupplier := ∀ {n : Nat} (hn : 0<n)
    (f l : Frag (I (n+1)) (2^n)) (u v : Frag (I (n+1)) (O n)),
  ∃ p : Frag (I (n+1)) (O (n+1)),
    p.gates.length ≤ f.gates.length+l.gates.length+u.gates.length+v.gates.length ∧
    ∀ w : Array Bool, w.size=I (n+1) →
    ∀ (π : A (n+1) ≃ A (n+1)),
    (∀ x : A n, f.run w x.toFin = firstSetting π x) →
    (∀ x : A n, l.run w x.toFin = lastSetting π x) →
    ∀ (s : Fin (depth (n+1))) (x : A n),
    p.run w (ix s x) = combine hn π
      (fun b t y => if b then v.run w (ix t y) else u.run w (ix t y)) s x

def budget : Nat → Nat
  | 0 => 0
  | n+1 => 2*budget n + 2048*(2^(n+1))^7

theorem base_zero : ∃ p : Frag (I 0) (O 0), p.gates.length = 0 ∧ Good p := by
  let p := project (I 0) (O 0) (fun i => Fin.elim0 i)
  exact ⟨p,rfl,fun π a => Subsingleton.elim _ _⟩

def oneFrag : Frag (I 1) (O 1) :=
  project (I 1) (O 1) (fun _ => tablePin (join false (0#0)) (0 : Fin 1))

theorem base_one : Good oneFrag := by
  intro π a
  have hread (s : Fin (depth 1)) (x : A 0) :
      oneFrag.run (nativeInput π) (ix s x) = lo (π (join false 0#0)) := by
    change (nativeInput π).getD (tablePin (join false (0#0)) (0 : Fin 1)).val false = _
    exact nativeTable_read π _ _
  have hcfg : (fun s x => oneFrag.run (nativeInput π) (ix s x)) =
      (fun (_ : Fin (depth 1)) (_ : A 0) => lo (π (join false 0#0))) := by
    funext s x
    exact hread s x
  rw [hcfg]
  have h := join_hi_lo a
  have h0 : hi a=0#0 := BitVec.of_length_zero
  rw [h0] at h
  rw [← h]
  cases lo a
  · have hπ := join_hi_lo (π (join false 0#0))
    have hp : hi (π (join false 0#0))=0#0 := BitVec.of_length_zero
    rw [hp] at hπ
    change (if lo (π (join false 0#0)) then flip (join false 0#0) else join false 0#0)=π (join false 0#0)
    rw [← hπ,flip_join]
    cases lo (π (join false 0#0)) <;> rfl
  · have hp : π (join true 0#0)=flip (π (join false 0#0)) := by
      have h' : hi (π (join true 0#0))=hi (π (join false 0#0)) := by rw [BitVec.of_length_zero (x:=hi (π (join true 0#0))),BitVec.of_length_zero (x:=hi (π (join false 0#0)))]
      rcases same_hi h' with hh|hh
      · have := congrArg lo (π.injective hh)
        simp at this
      · exact hh
    have hπ := join_hi_lo (π (join false 0#0))
    have hz : hi (π (join false 0#0))=0#0 := BitVec.of_length_zero
    rw [hz] at hπ
    change (if lo (π (join false 0#0)) then flip (join true 0#0) else join true 0#0)=π (join true 0#0)
    rw [hp,← hπ,flip_join,flip_join]
    cases lo (π (join false 0#0)) <;> rfl

theorem recursiveFrag (hc : ChildSupplier) (hf : FirstSupplier) (hl : LastSupplier)
    (ha : AssembleSupplier) :
    ∀ n, ∃ p : Frag (I n) (O n), p.gates.length ≤ budget n ∧ Good p := by
  intro n
  induction n with
  | zero =>
    obtain ⟨p,hp,hg⟩ := base_zero
    exact ⟨p,by simp [hp,budget],hg⟩
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨oneFrag,by simp [oneFrag,project],base_one⟩
    · have hn : 0<n := by omega
      obtain ⟨p,hp,hg⟩ := ih
      obtain ⟨u,hu,eu⟩ := hc n false
      obtain ⟨v,hv,ev⟩ := hc n true
      obtain ⟨f,hf',ef⟩ := hf n
      obtain ⟨l,hl',el⟩ := hl n
      obtain ⟨r,hr,er⟩ := ha hn f l (serial u p) (serial v p)
      refine ⟨r,?_,?_⟩
      · rw [serial_length,serial_length] at hr
        simp only [budget]
        omega
      · intro π a
        let cfg : Bool → Config n := fun b t y =>
          if b then (serial v p).run (nativeInput π) (ix t y) else (serial u p).run (nativeInput π) (ix t y)
        have hcfg : (fun s x => r.run (nativeInput π) (ix s x)) = combine hn π cfg := by
          funext s x
          exact er _ (rowInputs_size _) π (ef π) (el π) s x
        rw [hcfg]
        apply run_combine hn π cfg (BenesOrbit.color_flip π) (BenesOrbit.color_q π) _ a
        intro b x
        have e (b : Bool) : cfg b = fun s y => p.run (nativeInput (childP π b)) (ix s y) := by
          funext s y
          cases b
          · simp only [cfg,Bool.false_eq_true,if_false]
            rw [serial_run u p (nativeInput π) (rowInputs_size _) (nativeInput (childP π false)) (rowInputs_size _)
              (fun i => (eu π i).symm)]
          · simp only [cfg,if_true]
            rw [serial_run v p (nativeInput π) (rowInputs_size _) (nativeInput (childP π true)) (rowInputs_size _)
              (fun i => (ev π i).symm)]
        rw [e b]
        exact hg (childP π b) x

theorem budget_bound (n : Nat) : budget n ≤ 2048*(2^n)^9 := by
  exact poly_rec budget 2048 7 (by simp [budget]) (fun n => by rw [budget]) n


theorem exactEndpoint (hc : ChildSupplier) (hf : FirstSupplier) (hl : LastSupplier)
    (ha : AssembleSupplier) :
∃ (C exponent : _root_.Nat), 0 < C ∧
  ∀ n : _root_.Nat,
    let T : _root_.Nat := 2 ^ n
    let Address := _root_.BitVec n
    let depth := 2 * n - 1
    let Stage := _root_.Fin depth
    let PairIndex := _root_.BitVec (n - 1)
    let bit (s : Stage) := _root_.Nat.min s.val (depth - 1 - s.val)
    let partner (s : Stage) (a : Address) :=
      _root_.BitVec.xor a (_root_.BitVec.ofNat n (2 ^ bit s))
    let pairIndex (s : Stage) (a : Address) : PairIndex :=
      let b := bit s
      let low := a.toNat % (2 ^ b)
      let high := a.toNat / (2 ^ (b + 1))
      _root_.BitVec.ofNat (n - 1) (low + 2 ^ b * high)
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let inputCount := 2 + T * n
    ∃ (gates : _root_.List Gate) (outputs : Stage → PairIndex → _root_.Nat),
      inputCount + gates.length + depth * 2 ^ (n - 1) ≤ C * T ^ exponent ∧
      (∀ entry ∈ _root_.List.zipIdx gates,
        entry.1.2.1 < inputCount + entry.2 ∧ entry.1.2.2 < inputCount + entry.2) ∧
      (∀ s p, outputs s p < inputCount + gates.length) ∧
      ∀ π : _root_.Equiv Address Address,
        let inputRows := _root_.List.ofFn (fun a : _root_.Fin T =>
          _root_.List.ofFn (fun b : _root_.Fin n =>
            _root_.BitVec.getLsbD (π (_root_.BitVec.ofNat n a.val)) b.val))
        let inputs := _root_.List.toArray (false :: true :: _root_.List.flatten inputRows)
        let wires := _root_.List.foldl (fun (state : _root_.Array _root_.Bool) gate =>
          let x := _root_.Array.getD state gate.2.1 false
          let y := _root_.Array.getD state gate.2.2 false
          let index : _root_.Nat := (if x then 2 else 0) + (if y then 1 else 0)
          _root_.Array.push state (_root_.Nat.testBit gate.1.val index)) inputs gates
        let setting (s : Stage) (p : PairIndex) :=
          _root_.Array.getD wires (outputs s p) false
        ∀ a : Address,
          _root_.List.foldl
            (fun position s =>
              if setting s (pairIndex s position) then partner s position else position)
            a (_root_.List.ofFn (fun s : Stage => s)) = π a := by
  refine ⟨2053,9,by decide,?_⟩
  intro n
  obtain ⟨p,hp,hg⟩ := recursiveFrag hc hf hl ha n
  refine ⟨p.gates,fun s x => p.outs (ix s x),?_,p.sound,p.bound |> fun h s x => h (ix s x),?_⟩
  · exact endpoint_budget n 2048 7 p.gates.length (hp.trans (budget_bound n))
  · exact hg
end BenesNext
/- Article § A.8 p.118, paper.tex lines 8949–8968: alternating cycles between input and output pairs generate two exact child tables; recursively route each child. The deterministic choice is implemented by bounded orbit minima and explicit Boolean gate remapping, not an oracle. The final exact theorem is supplied by fixed child, outer-layer and assembly circuits with the uniform polynomial bound 2053*(2^n)^9. No mathematical defect found at this source endpoint. Actual OpenAI sources GridWiringNetwork (blob c67720db8961fde7986b245c540224f329bb5cbe) and RAMTranscript (blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e), revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64, inspected and independently verified as strategy inspiration only, no imported proofs. -/


theorem BenesSlotPermutationNetwork : (
∃ (C exponent : _root_.Nat), 0 < C ∧
  ∀ n : _root_.Nat,
    let T : _root_.Nat := 2 ^ n
    let Address := _root_.BitVec n
    let depth := 2 * n - 1
    let Stage := _root_.Fin depth
    let PairIndex := _root_.BitVec (n - 1)
    let bit (s : Stage) := _root_.Nat.min s.val (depth - 1 - s.val)
    let partner (s : Stage) (a : Address) :=
      _root_.BitVec.xor a (_root_.BitVec.ofNat n (2 ^ bit s))
    let pairIndex (s : Stage) (a : Address) : PairIndex :=
      let b := bit s
      let low := a.toNat % (2 ^ b)
      let high := a.toNat / (2 ^ (b + 1))
      _root_.BitVec.ofNat (n - 1) (low + 2 ^ b * high)
    let Gate := _root_.Fin 16 × _root_.Nat × _root_.Nat
    let inputCount := 2 + T * n
    ∃ (gates : _root_.List Gate) (outputs : Stage → PairIndex → _root_.Nat),
      inputCount + gates.length + depth * 2 ^ (n - 1) ≤ C * T ^ exponent ∧
      (∀ entry ∈ _root_.List.zipIdx gates,
        entry.1.2.1 < inputCount + entry.2 ∧ entry.1.2.2 < inputCount + entry.2) ∧
      (∀ s p, outputs s p < inputCount + gates.length) ∧
      ∀ π : _root_.Equiv Address Address,
        let inputRows := _root_.List.ofFn (fun a : _root_.Fin T =>
          _root_.List.ofFn (fun b : _root_.Fin n =>
            _root_.BitVec.getLsbD (π (_root_.BitVec.ofNat n a.val)) b.val))
        let inputs := _root_.List.toArray (false :: true :: _root_.List.flatten inputRows)
        let wires := _root_.List.foldl (fun (state : _root_.Array _root_.Bool) gate =>
          let x := _root_.Array.getD state gate.2.1 false
          let y := _root_.Array.getD state gate.2.2 false
          let index : _root_.Nat := (if x then 2 else 0) + (if y then 1 else 0)
          _root_.Array.push state (_root_.Nat.testBit gate.1.val index)) inputs gates
        let setting (s : Stage) (p : PairIndex) :=
          _root_.Array.getD wires (outputs s p) false
        ∀ a : Address,
          _root_.List.foldl
            (fun position s =>
              if setting s (pairIndex s position) then partner s position else position)
            a (_root_.List.ofFn (fun s : Stage => s)) = π a
) :=
(by
  exact BenesNext.exactEndpoint BenesNext.childFrag BenesNext.firstFrag BenesNext.lastFrag BenesNext.assemble)
