import Personal.SourceOperationPaths
/-! One source run for all lanes, with scalar calls counted per lane.
The seed projection is computed from the live HighSeed circuit. The correction
loops follow FewerThanMPads-cut-expanded-v5, with terminal arithmetic from
(15.7) of Hexagon 2612.02867v1. The construction uses no endpoint as a premise. -/

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace EnePaper.SourcePath

open HighDigitInputs (scaleCount slotCount minimumSpeed windowCount)
local instance (I : Type) : DecidableEq I := Classical.decEq I
local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev Entry := Bool × Nat
abbrev BitIndex := Fin 2 × Nat
abbrev Window (q m : Nat) (xi : Real) := Fin (windowCount q m xi)
abbrev Scale (m : Nat) (xi : Real) := Fin (scaleCount m xi)
abbrev Count (m : Nat) (xi : Real) := Option (Scale m xi) → Nat
abbrev PadKey (q m : Nat) (xi : Real) := Entry × BitIndex × (Window q m xi × Scale m xi)
abbrev Vector (q n : Nat) := Nat → Nat → Expr q n
abbrev Table (q n m : Nat) (xi : Real) := Count m xi → Vector q n

def countDegree {m : Nat} {xi : Real} (eta : Count m xi) : Nat :=
  Finset.univ.sum eta

def markedDegree {m : Nat} {xi : Real} (eta : Count m xi) : Nat :=
  (Finset.univ : Finset (Scale m xi)).sum (fun d => eta (some d))

def countList {m : Nat} {xi : Real} (eta : Count m xi) : List Nat :=
  eta none :: List.ofFn (fun d : Scale m xi => eta (some d))

def subcounts {m : Nat} {xi : Real} (eta : Count m xi) : List (Count m xi) :=
  ((Finset.univ : Finset ((c : Option (Scale m xi)) → Fin (eta c + 1))).toList.map
    (fun rho c => (rho c).val)).mergeSort (fun rho sigma => decide (countDegree rho ≤ countDegree sigma))

def diff {m : Nat} {xi : Real} (eta rho : Count m xi) : Count m xi :=
  fun c => eta c - rho c

def binomial {m : Nat} {xi : Real} (eta rho : Count m xi) : Int :=
  ((Finset.univ.prod (fun c => Nat.choose (eta c) (rho c))) : Nat)

def bitOrigin (entry : Entry) (b : BitIndex) : BitOrigin :=
  ⟨entry.1, entry.2, b.1, b.2⟩

def bitCoefficient (b : BitIndex) : Int :=
  if b.1.val = 0 then (2 : Int) ^ b.2 else -(2 : Int) ^ b.2

def bitIndices {q n : Nat} (x : Signal q n) : List BitIndex :=
  (List.ofFn (fun b : Fin 2 => b)).flatMap
    (fun b => (List.range (1 + Nat.log 2 (Nat.ceil x.2.1))).map (fun t => (b, t)))

def bitFrom {q n : Nat} (x : Signal q n) (b : BitIndex) : Signal q n :=
  (0, 1, fun env lane _ =>
    let z := x.2.2 env lane 0
    let a := if b.1.val = 0 then z.toNat else (-z).toNat
    ((a / 2 ^ b.2) % 2 : Nat))

structure Input (q n : Nat) where
  m : Nat
  xi : Real
  r₀ : Nat
  j : Nat
  B : Real
  exponent : Real
  Cs : Real
  phase : Nat → Real
  fraction : Nat → Nat → Set.Icc (0 : Real) 1

def Input.M₀ {q n : Nat} (p : Input q n) : Real := p.B ^ (210 : Nat)
def Input.u {q n : Nat} (p : Input q n) : Real := (p.m : Real) * p.M₀
def Input.wall {q n : Nat} (p : Input q n) : Real := p.u ^ (60 : Nat)
def Input.destination {q n : Nat} (p : Input q n) : Point := (p.u ^ (40 : Nat), 0)
def Input.tolerance {q n : Nat} (p : Input q n) : Real :=
  Real.exp (-(p.Cs + 1) * Real.log (p.m : Real) ^ (2 : Nat))

def Input.windowLeft {q n : Nat} (p : Input q n) (w : Window q p.m p.xi) : Real :=
  2 ^ w.val * minimumSpeed q p.m p.xi

def Input.bandStart {q n : Nat} (p : Input q n)
    (w : Window q p.m p.xi) (d : Scale p.m p.xi) : Real :=
  Real.rpow (p.m : Real) (-p.xi) * 2 ^ d.val * p.windowLeft w / 8

def Input.alpha {q n : Nat} (p : Input q n) (i : Nat) : Count p.m p.xi
  | none => i - slotCount p.m p.xi
  | some _ => 2 * p.m

def Input.cuts {q n : Nat} (p : Input q n) (edge : Nat → Real)
    (packet iw : Nat) : List Real :=
  let arcPairs := Nat.ceil (Real.pi * p.u ^ (30 : Nat))
  let period := 2 * Real.pi
  let baseAngle (i : Nat) : Real := p.phase packet + (i : Real) / (arcPairs : Real) * Real.pi
  let liftRay (a : Real) : Real :=
    a - period * (Int.floor ((a - p.phase packet) / period) : Real)
  let regularCuts := Finset.image baseAngle (Finset.range (2 * arcPairs + 1))
  (insert (liftRay (Real.arctan (edge (iw - 1))))
    (insert (liftRay (Real.arctan (edge iw))) regularCuts)).sort (· ≤ ·)

def Input.sample {q n : Nat} (p : Input q n) (packet : Nat) (cuts : List Real) (cell : Nat) :
    Point :=
  let a := cuts.getD cell 0
  let b := cuts.getD (cell + 1) 0
  direction (a + (p.fraction packet cell).val * (b - a))

def Input.clock {q n : Nat} (p : Input q n) (edge : Nat → Real) (ix iy : Nat) (P : Point) :
    Real :=
  let ell := (P.2 - edge ix * P.1) / (edge (iy - 1) - edge ix)
  max (-10) (min 10 (P.1 / max ell (norm P / (100 * p.M₀))))

structure Localized (q n : Nat) where
  value : Expr q n
  sites : Finset Point

structure Pad (q n : Nat) where
  fresh : Nat
  value : Signal q n

structure Prepared (q n m : Nat) (xi : Real) where
  run : Run q n
  localized : Entry → Localized q n
  pads : PadKey q m xi → Pad q n
  residueCopies : List (Leg q n)
  seedMagnitudes : List (Entry × Real)

def packetEntry {q n : Nat} (packet : Packet q n) : Entry :=
  (packet.1, packet.2.1)

def prepare {q n : Nat} (p : Input q n) (seed : SeedInputs q n) : Prepared q n p.m p.xi :=
  let (plan, packets, edge, _) := seed
  let firstEntries := (packets.map packetEntry).eraseDups
  let epsilonLocal := Real.rpow (p.m : Real) (-200) / (max 1 firstEntries.length : Nat)
  let localized := firstEntries.foldl
    (fun (acc : Run q n × (Entry → Localized q n) × List (Entry × Real)) entry =>
      match packets.find? (fun packet => packetEntry packet == entry) with
      | none => acc
      | some packet =>
        let (_, ix, _, _, x, holding, _, _, _, _) := packet
        let a := Real.arctan (edge (ix - 1))
        let b := Real.arctan (edge ix)
        let index : Index := ⟨0, .localization entry.1 entry.2, [], 0, 0, 0, none, none, none⟩
        let f := emit acc.1 index holding (.atom (.seedX entry.1 entry.2) x) a
          [a, b, a + Real.pi, b + Real.pi, a + 2 * Real.pi] p.wall p.exponent epsilonLocal
        (f.1, fun key =>
          if key = entry then ⟨f.2.1 0, f.2.2.getD 0 {origin}⟩ else acc.2.1 key,
          acc.2.2 ++ [(entry, (f.2.1 0).erase.2.1)]))
    (⟨plan, []⟩, fun _ => ⟨.zero, {origin}⟩, [])
  let windows := List.ofFn (fun w : Window q p.m p.xi => w)
  let pairs := windows.flatMap (fun w => List.ofFn (fun d : Scale p.m p.xi => (w, d)))
  let gamma : Int := (q : Int) ^ p.r₀
  let pads := firstEntries.foldl
    (fun (acc : Plan q n × (PadKey q p.m p.xi → Pad q n) × List (Leg q n)) entry =>
      let x := localized.2.1 entry
      (bitIndices x.value.erase).foldl (fun acc b =>
        pairs.foldl (fun acc wd =>
          let fresh := acc.1.1.length
          let pad : Signal q n := (0, q, fun env lane _ => env.2.2.2 fresh lane)
          let bit := bitFrom x.value.erase b
          let copies := vectorCopies {p.destination} (fun env lane =>
            (gamma * bit.2.2 env lane 0 + pad.2.2 env lane 0) % (q : Int))
          ((acc.1.1 ++ [q], acc.1.2 ++ signalCopies x.sites pad),
            fun key => if key = (entry, b, wd) then ⟨fresh, pad⟩ else acc.2.1 key,
            acc.2.2 ++ copies)) acc) acc)
    (localized.1.plan, fun _ => ⟨0, zeroSignal⟩, [])
  ⟨{ localized.1 with plan := pads.1 }, localized.2.1, pads.2.1, pads.2.2, localized.2.2⟩

structure Letter (q n : Nat) where
  origin : AtomOrigin
  value : Signal q n

def windowLetters {q n : Nat} (p : Input q n) (prep : Prepared q n p.m p.xi)
    (entry : Entry) (b : BitIndex) (bit : Letter q n)
    (w : Window q p.m p.xi) (d : Scale p.m p.xi) : Letter q n × Letter q n :=
  let gamma : Int := (q : Int) ^ p.r₀
  let pad := prep.pads (entry, b, (w, d))
  let key := bitOrigin entry b
  (⟨.low key w.val d.val gamma pad.fresh, sumSignals 0 [scaleSignal gamma bit.value, pad.value]⟩,
    ⟨.pad key w.val d.val pad.fresh, pad.value⟩)

def emptyVector {q n : Nat} : Vector q n := fun _ _ => .zero

def oneCell {q n : Nat} (src : Nat) (input : Nat → Expr q n) : Vector q n :=
  fun d r => if d = src then input r else .zero

def sumVector {q n : Nat} (xs : List (Vector q n)) : Vector q n :=
  fun d r => .sum (xs.map (fun x => x d r))

structure Grid where
  packet : Nat
  start : Real
  cuts : List Real
  time : Nat → Real
  endCells : List Nat

def Grid.cells (g : Grid) : List Nat := List.range (g.cuts.length - 1)

def mkGrid {q n : Nat} (p : Input q n) (edge : Nat → Real) (sector : Nat → Set Real)
    (packet ix iy iw : Nat) : Grid :=
  let cuts := p.cuts edge packet iw
  let time d := p.clock edge ix iy (p.sample packet cuts d)
  let endCells := (List.range (cuts.length - 1)).filter (fun d =>
    let P := direction ((cuts.getD d 0 + cuts.getD (d + 1) 0) / 2)
    0 < P.1 ∧ P.2 / P.1 ∈ sector iw)
  ⟨packet, p.phase packet, cuts, time, endCells⟩

def total {q n : Nat} (g : Grid) (x : Vector q n) (r : Nat) : Expr q n :=
  .sum (g.cells.map (fun d => x d r))

def project {q n : Nat} (g : Grid) (c : Nat) (v : Real) (h : Nat)
    (fast : Bool) (x : Vector q n) : Vector q n :=
  fun d r => if decide (v * h ≤ g.time d - g.time c) = fast then x d r else .zero

def mainFan {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (position : Index) (input : Expr q n) : Run q n × (Nat → Expr q n) × List (Finset Point) :=
  emit run position {origin} input g.start g.cuts p.wall p.exponent p.tolerance

def split {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (position : Index) (limit : Nat) (input : Nat → Expr q n) : Run q n × Vector q n :=
  (List.range (limit + 1)).foldl (fun acc r =>
    let out := mainFan p g acc.1 { position with marker := r } (input r)
    (out.1, fun d s => if s = r then out.2.1 d else acc.2 d s)) (run, emptyVector)

def fastTable {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) : Run q n × Table q n p.m p.xi :=
  (subcounts target).foldl (fun acc eta =>
    if countDegree eta = 0 then (acc.1, fun sigma =>
      if sigma = eta then oneCell c input else acc.2 sigma)
    else
      let index : Index := ⟨g.packet, .fast i w.val c, countList eta, base, countDegree eta,
        0, none, none, none⟩
      let scalar (r : Nat) : Expr q n :=
        .sum (((subcounts eta).filter (fun rho => 0 < countDegree rho)).flatMap fun rho =>
          ((subcounts rho).filter (fun e => e none = 0 ∧ countDegree e ≤ r ∧
            r - countDegree e ≤ base + markedDegree (diff eta rho))).map fun e =>
            let eDeg := countDegree e
            let sign : Int := (-1) ^ (countDegree rho - eDeg)
            let coefficient := sign * binomial eta rho * binomial rho e
            let factors := (Finset.univ : Finset (Option (Scale p.m p.xi))).toList.flatMap
              (fun color => match color with
                | none => List.replicate (rho none) bit
                | some d => List.replicate (rho (some d) - e (some d)) (letters d).1 ++
                    List.replicate (e (some d)) (letters d).2)
            let product := factors.foldl (fun a b => Expr.letterProduct false b.origin b.value a)
              (total g (acc.2 (diff eta rho)) (r - eDeg))
            .atIndex { index with marker := r, jump := some (countList rho, countList e) }
              (.scale coefficient product))
      let X := split p g acc.1 index (base + markedDegree eta) scalar
      let F := project g c (p.windowLeft w) (countDegree eta) true X.2
      (X.1, fun sigma => if sigma = eta then
        fun d r => .atIndex { index with marker := r, cell := some d } (.scale (-1) (F d r))
        else acc.2 sigma)) (run, fun _ => emptyVector)

def inverseTable {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) : Run q n × Table q n p.m p.xi :=
  (subcounts target).foldl (fun acc eta =>
    if countDegree eta = 0 then (acc.1, fun sigma =>
      if sigma = eta then oneCell c input else acc.2 sigma)
    else
      let index : Index := ⟨g.packet, .inverse i w.val c, countList eta, base, countDegree eta,
        0, none, none, none⟩
      let jumps := ((subcounts eta).filter (fun rho => 0 < countDegree rho)).flatMap
        (fun rho => g.cells.map (fun src => (rho, src)))
      let (next, calls) := jumps.foldl (fun (state : Run q n × List (Vector q n)) (rho, src) =>
        let lower := diff eta rho
        let f := fastTable p g i bit letters state.1 w src (base + markedDegree lower)
          (acc.2 lower src) rho
        (f.1, (fun d r => Expr.atIndex
          { index with marker := r, cell := some d, jump := some (countList rho, []) }
          (.scale (binomial eta rho) (f.2 rho d r))) :: state.2)) (acc.1, [])
      let W := project g c (2 * p.windowLeft w) (countDegree eta) false (sumVector calls)
      (next, fun sigma => if sigma = eta then
        fun d r => .atIndex { index with marker := r, cell := some d } (.scale (-1) (W d r))
        else acc.2 sigma)) (run, fun _ => emptyVector)

def composeWindow {q n : Nat} (p : Input q n) (g : Grid) (i : Nat)
    (bit : Letter q n) (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (input : Table q n p.m p.xi) :
    Run q n × Table q n p.m p.xi :=
  let alpha := p.alpha i
  let calls := (subcounts alpha).flatMap (fun sigma => g.cells.map (fun src => (sigma, src)))
  calls.foldl (fun state (sigma, src) =>
    let table := inverseTable p g i bit letters state.1 w src (markedDegree sigma)
      (input sigma src) (diff alpha sigma)
    (table.1, fun eta =>
      if ∀ c, sigma c ≤ eta c then
        let rho := diff eta sigma
        let index : Index := ⟨g.packet, .convolution i w.val src, countList eta, markedDegree sigma,
          countDegree eta, 0, none, none, some (countList sigma)⟩
        sumVector [state.2 eta, fun d r =>
          .atIndex { index with marker := r, cell := some d }
            (.scale (binomial eta sigma) (table.2 rho d r))]
      else state.2 eta)) (run, fun _ => emptyVector)

def compute {q n : Nat} (p : Input q n) (g : Grid) (prep : Prepared q n p.m p.xi)
    (entry : Entry) (b : BitIndex) (run : Run q n) (anchor : Nat → Expr q n) (i : Nat) :
    Run q n × Table q n p.m p.xi × Expr q n :=
  let k := slotCount p.m p.xi
  let bit : Letter q n := ⟨.bit (bitOrigin entry b), bitFrom (prep.localized entry).value.erase b⟩
  let alpha := p.alpha i
  let a := HighDigitAssembly.bitCoefficient k i
  let input : Vector q n := fun d r => if r = 0 then anchor d else .zero
  let correction := (1 + (-1 : Int) ^ i) * a
  let index : Index := ⟨g.packet, .rightBit i, countList (fun _ => 0 : Count p.m p.xi),
    0, 0, 0, none, none, none⟩
  let bitFan := if correction = 0 then (run, emptyVector) else
    split p g run index 0 (fun _ => .letterProduct true bit.origin bit.value (total g input 0))
  let Hi : Vector q n := fun d r => .atIndex { index with marker := r, cell := some d }
    (.sum [.scale (-a) (input d r), .scale correction (bitFan.2 d r)])
  let initial : Table q n p.m p.xi := fun eta => if countDegree eta = 0 then Hi else emptyVector
  let windows := List.ofFn (fun w : Window q p.m p.xi => w)
  let result := windows.reverse.foldl (fun acc w =>
    composeWindow p g i bit (windowLetters p prep entry b bit w) acc.1 w acc.2)
    (bitFan.1, initial)
  let residues := (Finset.Icc p.m k).toList.flatMap (fun r =>
    g.endCells.map (fun d =>
      Expr.atIndex ⟨g.packet, .endCell i, countList alpha, 0, countDegree alpha,
        r, some d, none, none⟩ (result.2 alpha d r)))
  (result.1, result.2, .atIndex ⟨g.packet, .markerSum i, countList alpha,
    0, countDegree alpha, 0, none, none, none⟩ (.sum residues))

structure PacketResult (q n : Nat) where
  packet : Nat
  entry : Entry
  grid : Grid
  seedAnchorMagnitude : Real
  seedPacketMagnitude : Real
  weightedCorrection : Expr q n
  replacement : Expr q n
  restored : Expr q n

structure LaneProgram (q n : Nat) where
  originalPlan : Plan q n
  run : Run q n
  packets : List (PacketResult q n)
  restoredSum : Expr q n
  destinationCopies : List (Leg q n)
  seedMagnitudes : List (Entry × Real)
  underlyingSeed : SeedInputs q n

/-- Fewer's full correction traversal with the source terminal arithmetic.
Destination residue copies are separately exposed, since the Fewer retained
plan does not insert those legs. No fresh labels are required for those copies. -/
def build {q n : Nat} (p : Input q n) (seed : SeedInputs q n) : LaneProgram q n :=
  let (plan, packets, edge, sector) := seed
  let prep := prepare p seed
  let k := slotCount p.m p.xi
  let result := (List.ofFn (fun id : Fin packets.length => id)).foldl
    (fun (state : Run q n × List (PacketResult q n)) id =>
      let packet := packets.get id
      let (side, ix, iy, iw, _, _, y, _, ws, _) := packet
      let entry := packetEntry packet
      let g := mkGrid p edge sector id.val ix iy iw
      let anchor := mainFan p g state.1 ⟨id.val, .anchor, [], 0, 0, 0, none, none, none⟩
        (.atom (.anchor id.val) y)
      let (next, corrections) := (bitIndices (prep.localized entry).value.erase).foldl
        (fun (state : Run q n × List (Expr q n)) b =>
          let (next, terms) := (Finset.Icc k (2 * k - 1)).toList.foldl
            (fun (state : Run q n × List (Expr q n)) i =>
              let coefficient := compute p g prep entry b state.1 anchor.2.1 i
              (coefficient.1, state.2 ++ [coefficient.2.2])) (state.1, [])
          (next, state.2 ++ [.scale (bitCoefficient b) (.sum terms)])) (anchor.1, [])
      let correction : Expr q n := .sum corrections
      let w : Expr q n := .atom (.seedW id.val) (ws iw)
      let replacement : Expr q n := .sum [.scale ((q : Int) ^ p.j) w,
        .scale (-((q : Int) ^ (p.j - k * p.r₀))) correction]
      let restored := if side then Expr.permute replacement else .scale (-1) replacement
      (next, state.2 ++ [⟨id.val, entry, g, y.2.1, (ws iw).2.1, correction, replacement, restored⟩]))
    (prep.run, [])
  ⟨plan, result.1, result.2, .sum (result.2.map PacketResult.restored),
    prep.residueCopies, prep.seedMagnitudes, seed⟩

def runFromLive {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat) (xi Rstar Cf Cs : Real)
    (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    LaneProgram q n :=
  let B := Real.rpow (Rstar * ((N - j : Nat) : Real) ^ (4 : Nat)) Cf
  let p : Input q n := ⟨m, xi, r₀, j, B, SourceFanConstruction.exponent q hq, Cs, phase, fraction⟩
  build p (highSeed q hq n B).inputs

/-- The same arithmetic producer on the exact operational seed of Fewer v5.
Kept callable so the two upstream projections can be checked independently. -/
def runFromFewer {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat) (xi Rstar Cf Cs : Real)
    (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    LaneProgram q n :=
  let B := Real.rpow (Rstar * ((N - j : Nat) : Real) ^ (4 : Nat)) Cf
  let p : Input q n := ⟨m, xi, r₀, j, B, SourceFanConstruction.exponent q hq, Cs, phase, fraction⟩
  build p (fewerSeed q hq n B p.exponent q false)

/-- The actual arithmetic root for a lane is shared as syntax across lanes.
The environment and lane select the independent integer coordinates. -/
def LaneProgram.terminalPaths {q n : Nat} (program : LaneProgram q n) :
    List (List PathStep) :=
  program.restoredSum.paths

/-- Split inputs include computations later projected away from the result. -/
def LaneProgram.splitInputPaths {q n : Nat} (program : LaneProgram q n) :
    List (Nat × List (List PathStep)) :=
  program.run.emissions.map (fun e => (e.ref.offset, e.input.paths))

def LaneProgram.planWithDestinationCopies {q n : Nat} (p : LaneProgram q n) : Plan q n :=
  append p.run.plan p.destinationCopies

def LaneProgram.retainedView {q n : Nat} (p : LaneProgram q n) (hq : Nat.Prime q) :
    FiniteRead.View (planCenter (q := q) (n := n) false p.run.plan.1) :=
  SeedViewBridge.ofIntegerLegs (p.planWithDestinationCopies.2.map (fun (site, value) =>
    (site, fun c => value (environment hq false p.run.plan.1 c))))

def LaneProgram.value {q n : Nat} (p : LaneProgram q n) (hq : Nat.Prime q)
    (env : planCenter (q := q) (n := n) false p.run.plan.1) (lane : Fin n) : Int :=
  p.restoredSum.erase.2.2 (environment hq false p.run.plan.1 env) lane 0

end EnePaper.SourcePath
