import Personal.SourceSeedFactory
import Personal.SourceFanConstructionDefinitions
import Personal.SeedViewBridgeDefinitions

/- Exact registered decision scopes, center, environment and initialization.
These are source data and ordinary finite-label checks, not price theorems. -/
noncomputable section
namespace EnePaper.RegisteredSeedContext

def center (q : Nat) (hq : Nat.Prime q) (n : Nat) (low : Bool)
    (moduli : List Nat) : Type :=
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  letI := _root_.Classical.propDecidable
  let Point := _root_.Real × _root_.Real
  let O : Point := (0, 0)
  let toPlane (p : Point) : Plane :=
    _root_.WithLp.toLp 2 (fun i : _root_.Fin 2 => if i = 0 then p.1 else p.2)
  let dot (x P : Point) : _root_.Real := x.1 * P.1 + x.2 * P.2
  let support (B : _root_.Finset Point) (P : Point) : _root_.Real :=
    if h : _root_.Finset.Nonempty B then _root_.Finset.sup' B h (fun x => dot x P) else 0
  let integral (f : _root_.Real → _root_.Real) : _root_.Real :=
    (1 / 2) * _root_.intervalIntegral f 0 (2 * _root_.Real.pi)
      _root_.MeasureTheory.MeasureSpace.volume
  let direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
  let vertices (points : _root_.Finset Point) :=
    points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
      (_root_.convexHull _root_.Real (points : _root_.Set Point)))
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  let ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
  let logq := _root_.Real.log (q : _root_.Real)
  let modulus (magnitude slack : _root_.Real) :=
    q ^ ceilNat ((_root_.Real.log magnitude + slack) / logq)
  let Word (n : _root_.Nat) := _root_.Fin n → _root_.Fin q
  let Perm (n : _root_.Nat) := _root_.Equiv.Perm (_root_.Fin n)
  let Env (n : _root_.Nat) :=
    Word n × Perm n × Word n × (_root_.Nat → _root_.Fin n → _root_.Int)
  let Signal (n : _root_.Nat) :=
    _root_.Nat × _root_.Real × (Env n → _root_.Fin n → _root_.Nat → _root_.Int)
  let Leg (n : _root_.Nat) := Point × (Env n → _root_.Int)
  let Plan (n : _root_.Nat) := _root_.List _root_.Nat × _root_.List (Leg n)
  let atSites {n : _root_.Nat} (points : _root_.Finset Point) (x : Env n → _root_.Int) :=
    points.toList.map (fun p => (p, x))
  let vectorCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Env n → _root_.Fin n → _root_.Int) : _root_.List (Leg n) :=
    (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
  let signalCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Signal n) : _root_.List (Leg n) :=
    ((_root_.List.range (x.1 + 1)).map
      (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
  let planCenter {n : _root_.Nat} (low : _root_.Bool)
      (moduli : _root_.List _root_.Nat) : Type :=
    let A := _root_.Fin n → _root_.Fin (if low then q else 1)
    let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
      _root_.Fin (moduli.get d)
    let Center := Word n × Perm n × A × Fresh
    Center
  let environment {n : _root_.Nat} (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
      (c : planCenter (n := n) low moduli) : Env n :=
    (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
      if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
  planCenter (n := n) low moduli

def environment (q : Nat) (hq : Nat.Prime q) (n : Nat) (low : Bool)
    (moduli : List Nat) (c : center q hq n low moduli) : SourcePath.Env q n :=
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  letI := _root_.Classical.propDecidable
  let Point := _root_.Real × _root_.Real
  let O : Point := (0, 0)
  let toPlane (p : Point) : Plane :=
    _root_.WithLp.toLp 2 (fun i : _root_.Fin 2 => if i = 0 then p.1 else p.2)
  let dot (x P : Point) : _root_.Real := x.1 * P.1 + x.2 * P.2
  let support (B : _root_.Finset Point) (P : Point) : _root_.Real :=
    if h : _root_.Finset.Nonempty B then _root_.Finset.sup' B h (fun x => dot x P) else 0
  let integral (f : _root_.Real → _root_.Real) : _root_.Real :=
    (1 / 2) * _root_.intervalIntegral f 0 (2 * _root_.Real.pi)
      _root_.MeasureTheory.MeasureSpace.volume
  let direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
  let vertices (points : _root_.Finset Point) :=
    points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
      (_root_.convexHull _root_.Real (points : _root_.Set Point)))
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  let ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
  let logq := _root_.Real.log (q : _root_.Real)
  let modulus (magnitude slack : _root_.Real) :=
    q ^ ceilNat ((_root_.Real.log magnitude + slack) / logq)
  let Word (n : _root_.Nat) := _root_.Fin n → _root_.Fin q
  let Perm (n : _root_.Nat) := _root_.Equiv.Perm (_root_.Fin n)
  let Env (n : _root_.Nat) :=
    Word n × Perm n × Word n × (_root_.Nat → _root_.Fin n → _root_.Int)
  let Signal (n : _root_.Nat) :=
    _root_.Nat × _root_.Real × (Env n → _root_.Fin n → _root_.Nat → _root_.Int)
  let Leg (n : _root_.Nat) := Point × (Env n → _root_.Int)
  let Plan (n : _root_.Nat) := _root_.List _root_.Nat × _root_.List (Leg n)
  let atSites {n : _root_.Nat} (points : _root_.Finset Point) (x : Env n → _root_.Int) :=
    points.toList.map (fun p => (p, x))
  let vectorCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Env n → _root_.Fin n → _root_.Int) : _root_.List (Leg n) :=
    (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
  let signalCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Signal n) : _root_.List (Leg n) :=
    ((_root_.List.range (x.1 + 1)).map
      (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
  let planCenter {n : _root_.Nat} (low : _root_.Bool)
      (moduli : _root_.List _root_.Nat) : Type :=
    let A := _root_.Fin n → _root_.Fin (if low then q else 1)
    let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
      _root_.Fin (moduli.get d)
    let Center := Word n × Perm n × A × Fresh
    Center
  let environment {n : _root_.Nat} (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
      (c : planCenter (n := n) low moduli) : Env n :=
    (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
      if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
  environment (n := n) low moduli c

def initialLegs (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real)
    (k : Nat) (low : Bool) : List (SourcePath.Leg q n) :=
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  letI := _root_.Classical.propDecidable
  let Point := _root_.Real × _root_.Real
  let O : Point := (0, 0)
  let toPlane (p : Point) : Plane :=
    _root_.WithLp.toLp 2 (fun i : _root_.Fin 2 => if i = 0 then p.1 else p.2)
  let dot (x P : Point) : _root_.Real := x.1 * P.1 + x.2 * P.2
  let support (B : _root_.Finset Point) (P : Point) : _root_.Real :=
    if h : _root_.Finset.Nonempty B then _root_.Finset.sup' B h (fun x => dot x P) else 0
  let integral (f : _root_.Real → _root_.Real) : _root_.Real :=
    (1 / 2) * _root_.intervalIntegral f 0 (2 * _root_.Real.pi)
      _root_.MeasureTheory.MeasureSpace.volume
  let direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
  let vertices (points : _root_.Finset Point) :=
    points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
      (_root_.convexHull _root_.Real (points : _root_.Set Point)))
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  let ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
  let logq := _root_.Real.log (q : _root_.Real)
  let modulus (magnitude slack : _root_.Real) :=
    q ^ ceilNat ((_root_.Real.log magnitude + slack) / logq)
  let Word (n : _root_.Nat) := _root_.Fin n → _root_.Fin q
  let Perm (n : _root_.Nat) := _root_.Equiv.Perm (_root_.Fin n)
  let Env (n : _root_.Nat) :=
    Word n × Perm n × Word n × (_root_.Nat → _root_.Fin n → _root_.Int)
  let Signal (n : _root_.Nat) :=
    _root_.Nat × _root_.Real × (Env n → _root_.Fin n → _root_.Nat → _root_.Int)
  let Leg (n : _root_.Nat) := Point × (Env n → _root_.Int)
  let Plan (n : _root_.Nat) := _root_.List _root_.Nat × _root_.List (Leg n)
  let atSites {n : _root_.Nat} (points : _root_.Finset Point) (x : Env n → _root_.Int) :=
    points.toList.map (fun p => (p, x))
  let vectorCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Env n → _root_.Fin n → _root_.Int) : _root_.List (Leg n) :=
    (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
  let signalCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Signal n) : _root_.List (Leg n) :=
    ((_root_.List.range (x.1 + 1)).map
      (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
  let planCenter {n : _root_.Nat} (low : _root_.Bool)
      (moduli : _root_.List _root_.Nat) : Type :=
    let A := _root_.Fin n → _root_.Fin (if low then q else 1)
    let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
      _root_.Fin (moduli.get d)
    let Center := Word n × Perm n × A × Fresh
    Center
  let environment {n : _root_.Nat} (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
      (c : planCenter (n := n) low moduli) : Env n :=
    (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
      if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
  let permCode {n : _root_.Nat} (c : Env n) : _root_.Int :=
    (_root_.Fintype.equivFin (Perm n) c.2.1).val
  let circuit {n : _root_.Nat} (B A : _root_.Real) (k : _root_.Nat) (low : _root_.Bool) :=
    let T₀ := B ^ (120 : _root_.Nat)
    let U := B ^ (130 : _root_.Nat)
    let g := B ^ (-200 : _root_.Int)
    let wf := B ^ (-250 : _root_.Int)
    let W₀ := B ^ (5000 : _root_.Nat)
    let χ := B ^ (-12 : _root_.Int)
    let p := B ^ (6000 : _root_.Nat)
    let Kcom : _root_.Finset Point := {O, (-W₀, 0), (-W₀ * T₀, -W₀)}
    let K₀ : _root_.Finset Point := {O, (-W₀, 0), (W₀, W₀)}
    let Kin := K₀ ∪ Kcom
    let S : _root_.Finset Point := {O, (-p, 0), (p, 0), (-p, -p), (p, -p)}
    let Kup : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), -(B ^ 210)) Kcom
    let Kdown : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), B ^ 210) Kcom
    let initial : Plan n :=
      ([], vectorCopies (n := n) Kin (fun c i => (c.1 i).val) ++
        atSites (n := n) S (permCode (n := n)) ++
        if low then vectorCopies (n := n) Kin (fun c i => (c.2.2.1 i).val) else [])
    initial.2
  circuit (n := n) B A k low

def centerFintype (q : Nat) (hq : Nat.Prime q) (n : Nat) (low : Bool)
    (moduli : List Nat) : Fintype (center q hq n low moduli) := by
  unfold center
  infer_instance

#print axioms center
#print axioms environment
#print axioms initialLegs
end EnePaper.RegisteredSeedContext
