import Personal.MultiRoundSourcePlan
import Personal.PackedUniformCompiler
import Personal.PackedVerifierMachine

/- Partial declarative source relation for a single repack base scan and
sender task, §A.5, pp.99-100; source Le Blanc CC BY 4.0.
Uses existing local MultiRoundSourcePlan definitions. No compiler, checked
execution, or theorem correctness included in issuance. Width/tree codec
is a local proposed representation of padded lane records. No external
Lean source imported or adapted in this file. -/

namespace RepackTaskDomain
open PackedSourceInterface PackedPhaseCompiler PackedPlanOrigin
open PackedKeyDictionaryDefinitions MultiRoundSourcePlan
set_option autoImplicit false

def laneBits (l : Lane) : List Bool :=
  encList enc l.widths ++ enc (serialize l.tree).length ++ serialize l.tree

def laneRecord (w : Nat) (l : Lane) : Option (List Bool) :=
  cutLane w (laneBits l)

def parseLane (bs : List Bool) : Option Lane := do
  let (widths,s) ← readList readNat bs
  let (n,s) ← readNat s
  if n > s.length then none else
  let tree ← parse (s.take n)
  if !(s.drop n).all (! ·) then none else
  let lane : Lane := ⟨widths,tree⟩
  if laneRecord bs.length lane == some bs then some lane else none

def cosetRecord (w : Nat) (ls : List Lane) : Option (List Bool) :=
  (ls.mapM (laneRecord w)).map List.flatten

def parseCoset (w low : Nat) (bs : List Bool) : Option (List Lane) := do
  if w == 0 || bs.length != w*low then none else
  (List.range low).mapM fun i => parseLane ((bs.drop (i*w)).take w)

def localReport (d : DeclaredScan) (base : Nat) : Option CellList := do
  let r ← d.bases[base]?
  let rs ← d.candidates.mapM fun c => c[base]?
  pure ([r.lanes,r.loadSum,r.squaredLoadSum,r.groupSize] ++
    rs.flatMap fun c =>
      c.slices.flatMap (fun s => [s.count,s.total]) ++
      [c.groupTotalsSquaredSum] ++
      PackedUniformCompiler.encInt (centeredNumerator c))

def localScan (a : PublicRepack) (d : DeclaredScan) (base : Nat)
    (ls : List Lane) : Bool :=
  ls.length == a.high*a.low &&
  match d.bases[base]? with
  | none => false
  | some r =>
    r == ⟨ls.length,(ls.map (load a.m)).sum,
      ((ls.map (load a.m)).map (·^2)).sum,r.groupSize⟩ &&
    d.candidates.map (fun c => c[base]?) ==
      (candidates a.high a.poly a.shears).map
        (fun t => some (stats a.m a.high a.low a.poly a.R r.groupSize ls t))

-- A public plan is issued from the declared report without reading any
-- lane. Include all candidate statistics in the paid header, not merely
-- the chosen affine map/move-wire descriptors.
structure IssuedRepackTask where
  phase : Nat
  base : Nat
  short : Nat
  recordWidth : Nat
  lengths : List Nat
  header : CellList
  cap : Nat
  deriving DecidableEq, Repr

def issue (a : PublicRepack) (d : DeclaredScan)
    (short phase recordWidth base cap : Nat) : Option IssuedRepackTask := do
  if recordWidth == 0 then none else
  let h ← publicRepackHeader short phase recordWidth a d base
  let r ← localReport d base
  let payload := h.header.drop (3+2*h.lengths.length) ++ r
  let header := taskHeader short payload h.lengths
  if !header.all (· < 2^short) || header.length*short+h.lengths.sum > cap then none else
  pure ⟨phase,base,short,recordWidth,h.lengths,header,cap⟩

def paidCost (t : IssuedRepackTask) : Nat :=
  t.header.length*t.short+t.lengths.sum

def paidBits (t : IssuedRepackTask) (args : List (List Bool)) : List Bool :=
  (t.header.flatMap (toBits t.short)) ++ args.flatten

-- The incoming records are the actual tape, not extra private parameters.
-- Outgoing records are in original source low-lane order; receiving task
-- applies the known displacement. Check every bit including padding.
-- This local task has no dictionary halts, choices, or negative weight.
def accepts (a : PublicRepack) (d : DeclaredScan)
    (t : IssuedRepackTask) (args : List (List Bool)) : Bool :=
  ((do
    if issue a d t.short t.phase t.recordWidth t.base t.cap != some t ||
       args.map List.length != t.lengths then none else
    let r ← issueRepack a d
    let cosets ← (args.take a.high).mapM (parseCoset t.recordWidth a.low)
    if !localScan a d t.base cosets.flatten then none else
    let out ← ((repackMoveWires t.phase t.recordWidth a d r).filter
        (fun w => w.source.base == t.base)).mapM
          (fun w => do
            let ls ← cosets[w.source.high]?
            cosetRecord t.recordWidth ls)
    if out == args.drop a.high then some () else none) : Option Unit).isSome

def sourceWeight (a : PublicRepack) (d : DeclaredScan)
    (t : IssuedRepackTask) (args : List (List Bool)) : Int :=
  if accepts a d t args then 1 else 0

example : parseLane ([false,false]) = none := by decide
#guard (issue testPublic testReport 16 0 1 0 100000).isSome
#guard (issue testPublic testReport 16 0 1 0 1).isNone

def fixtureLane : Lane := ⟨[], negativeKey⟩
def fixtureBits : List Bool := (laneRecord 256 fixtureLane).getD []
#guard parseLane fixtureBits == some fixtureLane
#guard parseLane (fixtureBits.take 255 ++ [true]) == none
#guard (issue testPublic testReport 16 0 256 0 100000).isSome
def fixtureAccepted : Bool := ((do
  let t ← issue testPublic testReport 16 0 256 0 100000
  pure (accepts testPublic testReport t (List.replicate t.lengths.length fixtureBits))) :
    Option Bool).getD false
#guard fixtureAccepted
def fixtureBadPadding : Bool := ((do
  let t ← issue testPublic testReport 16 0 256 0 100000
  pure (accepts testPublic testReport t
    ((List.replicate (t.lengths.length-1) fixtureBits) ++ [fixtureBits.take 255 ++ [true]]))) :
    Option Bool).getD false
#guard !fixtureBadPadding
#print axioms issue
#print axioms accepts
#print axioms sourceWeight
end RepackTaskDomain
