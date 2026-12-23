import Personal.DelayedRadixVerifier
import Personal.RoutingControlCompiler
/- Lemma A.10 and §A.7, Antoine-Auguste Le Blanc, hexagon:2612.02867v1, CC BY 4.0.
   Consulted OpenAI math (Apache-2.0), revision 25d68c071b4859f800ddbe07a3d51f37830104d2:
   lean/OAI/Hierarchy/TaggedSortLiftFour.lean first_pair/four_pass;
   TaggedSortLiftRecursive.lean whole, dyadic_four_pass, common-clock comment;
   TaggedRadixChainCalls.lean install_chain (ordered bank);
   TaggedRadixTerminal.lean entry/paired_packed (terminal scan, different data).
   Also inspected TaggedRadixPack.lean StableGuess/unique_stable_sort (lines 34–43),
   TaggedRadixOrder.lean order/field_le (11–43), TaggedAlign.lean advance/dest
   (16–32), TaggedExact.lean row/sorted_iff (25–48), and
   TaggedShorterCompaction.lean row/packedPairs/wire/network (20–47).
   These confirm the stable tie rule, digit order, adjacent destination checking,
   and fixed typed incidence; no independent compaction adaptation is claimed.
   Independent executable construction from the paper's four-pass argument,
   with the cited common-clock scheme. No external code/proofs imported.
   Numerical bounds, adequacy and actual ordinary-gate compilation of radix
   instructions are not asserted. -/
namespace EnePaper.DelayedLiftCompiler
open RoutingControlInterface RoutingTraceWireBinding DelayedRadixVerifier

structure LiftRun (u : Nat) where
  result : List (BitVec u)
  clock : List (List (Call (u)))
  deriving DecidableEq

def parallelClock {u : Nat} (n : Nat) (rs : List (LiftRun u)) :=
  (List.range n).map fun i => rs.flatMap fun r => r.clock[i]?.getD []

def getWord {u : Nat} (xs : List (BitVec u)) (i : Nat) := xs[i]?.getD 0

def lowWords {u : Nat} (n : Nat) : List (BitVec u) := List.replicate n 0
def highWords {u : Nat} (n : Nat) : List (BitVec u) :=
  List.replicate n (BitVec.ofNat u (2^u-1))

def columns {u : Nat} (c r : Nat) (xs : List (BitVec u)) :=
  (List.range c).map fun i => (List.range r).map fun j => getWord xs (i+c*j)

def deal {u : Nat} (c r : Nat) (xs : List (BitVec u)) :=
  (List.range c).map fun d => (List.range r).map fun j =>
    getWord xs ((j%c)*r + (j/c)*c + d)

def rows {u : Nat} (c r : Nat) (xs : List (BitVec u)) :=
  (List.range (c*r)).map fun j => getWord xs ((j%c)*r+j/c)

def splitWidth (n base : Nat) :=
  ((List.range (Nat.log2 n+1)).map (fun i => 2^i) |>.takeWhile
    (fun c => c ≤ n/base && 4*c*c*c ≤ n)).getLastD 1

def small {u : Nat} (height : Nat) (xs : List (BitVec u)) : Option (LiftRun u) := do
  let n := 2^height
  if xs.length > n then none else
    let c := sortingCall BitVec.toNat (xs ++ highWords (n-xs.length))
    if !c.check height then none else
      pure ⟨c.output.take xs.length, [[c]]⟩

/-- The common clock has exactly 4^fuel instants. Smaller branches repeat
    real sorts rather than pretending a missing exact call is switchable. -/
def lifted {u : Nat} (height : Nat) : Nat → List (BitVec u) → Option (LiftRun u)
  | 0, xs => small height xs
  | fuel+1, xs => do
    let n := xs.length
    let base := 2^height
    let tick := 4^fuel
    if n ≤ base then
      let p ← lifted height fuel xs
      let q ← lifted height fuel p.result
      let r ← lifted height fuel q.result
      let s ← lifted height fuel r.result
      pure ⟨s.result,p.clock++q.clock++r.clock++s.clock⟩
    else
      let c := splitWidth n base
      let r := n/c
      if c < 2 || c*r != n || r%c != 0 || r%2 != 0 || r < 4*c*c then none else
        let p ← (columns c r xs).mapM (lifted height fuel)
        let q ← (deal c r (p.flatMap LiftRun.result)).mapM (lifted height fuel)
        let mid := rows c r (q.flatMap LiftRun.result)
        let z ← (chunks r mid).mapM (lifted height fuel)
        let half := r/2
        let shifted := lowWords half ++ z.flatMap LiftRun.result ++ highWords half
        let s ← (chunks r shifted).mapM (lifted height fuel)
        pure ⟨(s.flatMap LiftRun.result).drop half |>.take n,
          parallelClock tick p ++ parallelClock tick q ++
          parallelClock tick z ++ parallelClock tick s⟩

def paddedLength (n : Nat) := 2^((List.range (n+1)).find? (fun e => n ≤ 2^e) |>.getD n)

/-- Decorate each pack by lexicographic (digit, original position) above
    its complete payload. All real words are strictly between sentinels. -/
def decorate {w t : Nat} (u shift bits b pos : Nat) (i : Nat)
    (xs : List (Access w t)) : BitVec u :=
  let d := ((xs.find? live).map (digit shift bits)).getD (2^bits)
  BitVec.ofNat u (1+2*(packWord b xs).toNat+2^(1+b*(2+3*w+t))*(i+2^pos*d))

def liftedPack {w t : Nat} (height width shift bits b fuel : Nat)
    (p : RadixPass w t) : Option (LiftRun width × List (List (Access w t))) := do
  let n := p.inputPacks.length
  let pos := (List.range (n+1)).find? (fun e => n ≤ 2^e) |>.getD n
  if b*(2+3*w+t)+pos+bits+2 > width then none else
    let input := p.inputPacks.zipIdx.map fun (xs,i) => decorate width shift bits b pos i xs
    let padded := input ++ highWords (paddedLength (max (2^height) n)-n)
    let s ← lifted height fuel padded
    let output := (s.result.take n).map fun x =>
      (List.range b).map fun j =>
        BitVec.ofNat (2+3*w+t) (x.toNat/2^(1+j*(2+3*w+t)))
    pure (s, output)

structure BankEntry (width : Nat) where
  radixIndex : Nat
  instant : Nat
  ordinal : Nat
  call : Call width

def passBank {w t : Nat} (height width shift bits b fuel i : Nat)
    (p : RadixPass w t) : Option (List (BankEntry width) × List (Access w t)) := do
  let lc ← p.locals.flatMapM fun l => do
    let x ← positionedCall height l.sortCall
    let x ← widenCall width x
    let y ← widenCall width l.reversedCall
    pure [x,y]
  let (pack,output) ← liftedPack height width shift bits b fuel p
  let localBank := (List.range 2).flatMap fun j =>
    (lc.zipIdx.filter (fun (_,k) => k%2 == j)).map fun (call,k) => ⟨i,j,k/2,call⟩
  let packBank := pack.clock.zipIdx.flatMap fun (cs,j) =>
    cs.zipIdx.map fun (call,k) => ⟨i,j+2,k,call⟩
  pure (localBank++packBank,output.flatten)

def chainBank {w t : Nat} (height width bits b enlarged fuel : Nat)
    (xs : List (Access w t)) : Option (List (BankEntry width) × List (Access w t)) := do
  if bits == 0 then none else
    (List.range ((w+t+bits-1)/bits)).foldlM (fun (bank,ys) i => do
      let p ← pass height (i*bits) bits b enlarged ys
      let (calls,out) ← passBank height width (i*bits) bits b fuel i p
      pure (bank++calls,out)) ([],xs)

def bankPort (C : Block m g w N a b g₁ w₁ g₂ w₂) (bank : List (BankEntry w₂))
    (i : Fin b) (p : TagPins g₂ w₂) : Option (Port C × Bool) :=
  (bank[i.val]?).map fun row => (delayedSocket C i p,row.call.pin p)

/-- Extract the exact three native tagged sections from the actual
    socket assignment, rather than accepting a second free call witness. -/
def readCall (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (i : Fin b) : Call w₂ :=
  let bit := fun p => portValue C x setting internal (delayedSocket C i p)
  ⟨List.ofFn (fun r : Fin (2^g₂) => RoutingTraceWireBinding.pack
    (fun j : Fin w₂ => bit (.inl (r,j)))),
   List.ofFn (fun r : Fin (2^g₂) => RoutingTraceWireBinding.pack
    (fun j : Fin w₂ => bit (.inr (.inl (r,j))))),
   List.ofFn (fun r : Fin (2^g₂) => (RoutingTraceWireBinding.pack
    (fun j : Fin g₂ => bit (.inr (.inr (r,j))))).toNat)⟩

def stablePair (x y : Nat × Nat) : Bool :=
  x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)
def stableAdjacency : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | x::y::xs => stablePair x y && stableAdjacency (y::xs)

def stableCallCheck {u : Nat} (height : Nat) (key : BitVec u → Nat)
    (c : Call u) : Bool :=
  c.check height && stableAdjacency ((c.output.map key).zip c.tags)

def bankCheck (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (bank : List (BankEntry w₂)) : Prop :=
  bank.length = b ∧ ∀ i : Fin b, ∀ p,
    ∃ q v row, bank[i.val]? = some row ∧ row.call.check g₂ = true ∧
      bankPort C bank i p = some (q,v) ∧ portValue C x setting internal q = v

/-- All unused reserved delayed sockets use actual identity zero calls.
   These are not switchable calls: the delayed native signature has no flag. -/
def idleCall (height width : Nat) : Call width :=
  ⟨List.replicate (2^height) 0,List.replicate (2^height) 0,List.range (2^height)⟩

def padBank (height width stages capacity : Nat) (bank : List (BankEntry width)) :
    Option (List (BankEntry width)) :=
  if bank.length > capacity then none else
    some (bank ++ (List.range (capacity-bank.length)).map
      (fun j => ⟨stages,0,j,idleCall height width⟩))

def terminalCheck {w t : Nat} (init : Nat) (input output : List (Access w t)) : Bool :=
  chronologicalCheck init input && scan none output

def referenceResultCheck {w t : Nat} (input output : List (Access w t)) : Bool :=
  ((stableOrder key (input.filter live)).map Prod.fst == output.filter live)

def chainCheck {C : Block m g w N a b g₁ w₁ g₂ w₂} {p t init cap slots state : Nat}
    (L : TraceLayout C init cap (2+3*p+t) (4+p+2*state+slots*(2+3*p+t)))
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (bits pack enlarged fuel : Nat) : Prop :=
  let xs := tiles L internal
  match chainBank g₂ w₂ bits pack enlarged fuel xs with
  | none => False
  | some (bank,ys) => terminalCheck init xs ys = true ∧ match padBank g₂ w₂ ((p+t+bits-1)/bits) b bank with
    | none => False
    | some padded => bankCheck C x setting internal padded

example : (lifted 4 1 ([15,1,7,2] : List (BitVec 8))).map
    (fun r => (r.result,r.clock.length)) = some ([1,2,7,15],4) := by decide
example : (lifted 4 1 ((List.range 32).reverse.map (BitVec.ofNat 8))).map
    (fun r => r.result) = some ((List.range 32).map (BitVec.ofNat 8)) := by decide
example : (chainBank 4 40 2 2 12 1 [r0,r1,r2,r3]).map
    (fun r => r.2.filter live) = some [r1,r3,r0,r2] := by decide


/-- Static word references, independent of record values. A call is addressed
    by its recursive path, including repeated small calls. -/
inductive WordRef
  | input (row : Nat)
  | sentinel (high : Bool)
  | output (path : List Nat) (row : Nat)
  deriving DecidableEq
structure GraphCall where
  path : List Nat
  inputs : List WordRef
  deriving DecidableEq
structure LiftGraph where
  result : List WordRef
  clock : List (List GraphCall)
  deriving DecidableEq

def staticClock (n : Nat) (graphs : List LiftGraph) :=
  (List.range n).map fun i => graphs.flatMap fun r => r.clock[i]?.getD []
def staticColumns (c r : Nat) (xs : List WordRef) :=
  (List.range c).map fun i => (List.range r).map fun j => xs[i+c*j]?.getD (.sentinel true)
def staticDeal (c r : Nat) (xs : List WordRef) :=
  (List.range c).map fun d => (List.range r).map fun j =>
    xs[(j%c)*r+(j/c)*c+d]?.getD (.sentinel true)
def staticRows (c r : Nat) (xs : List WordRef) :=
  (List.range (c*r)).map fun j => xs[(j%c)*r+j/c]?.getD (.sentinel true)

def graphLift (height : Nat) : Nat → List Nat → List WordRef → Option LiftGraph
  | 0,path,xs =>
    let n := 2^height
    if xs.length > n then none else
      some ⟨(List.range xs.length).map (WordRef.output path),
        [[⟨path,xs++List.replicate (n-xs.length) (.sentinel true)⟩]]⟩
  | fuel+1,path,xs => do
    let n := xs.length
    let base := 2^height
    let tick := 4^fuel
    if n ≤ base then
      let p ← graphLift height fuel (path++[0]) xs
      let q ← graphLift height fuel (path++[1]) p.result
      let r ← graphLift height fuel (path++[2]) q.result
      let s ← graphLift height fuel (path++[3]) r.result
      pure ⟨s.result,p.clock++q.clock++r.clock++s.clock⟩
    else
      let c := splitWidth n base
      let r := n/c
      if c < 2 || c*r != n || r%c != 0 || r%2 != 0 || r < 4*c*c then none else
        let run := fun k (bs : List (List WordRef)) =>
          bs.zipIdx.mapM fun (ys,j) => graphLift height fuel (path++[k,j]) ys
        let p ← run 0 (staticColumns c r xs)
        let q ← run 1 (staticDeal c r (p.flatMap LiftGraph.result))
        let z ← run 2 (chunks r (staticRows c r (q.flatMap LiftGraph.result)))
        let half := r/2
        let shifted := List.replicate half (.sentinel false) ++ z.flatMap LiftGraph.result ++
          List.replicate half (.sentinel true)
        let s ← run 3 (chunks r shifted)
        pure ⟨(s.flatMap LiftGraph.result).drop half |>.take n,
          staticClock tick p ++ staticClock tick q ++ staticClock tick z ++ staticClock tick s⟩

def liftGraph (height n fuel : Nat) : Option LiftGraph :=
  graphLift height fuel [] ((List.range n).map WordRef.input ++
    List.replicate (paddedLength (max (2^height) n)-n) (.sentinel true))

/-- Map each graph output to its exact native delayed socket, without any
    externally supplied permutation of call occurrences. Offsets count the
    preceding calls in prior radix passes and the two local calls per block. -/
def graphOutputPort (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (offset : Nat) (graph : LiftGraph) (path : List Nat) (row : Fin (2^g₂))
    (bit : Fin w₂) : Option (Port C) := do
  let (_,i) ← (graph.clock.flatten.zipIdx.find? (fun (c,_) => c.path == path))
  if h : offset+i < b then
    pure (delayedSocket C ⟨offset+i,h⟩ (.inr (.inl (row,bit))))
  else none

def graphInputPort (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (offset i : Nat) (row : Fin (2^g₂)) (bit : Fin w₂) : Option (Port C) :=
  if h : offset+i < b then
    some (delayedSocket C ⟨offset+i,h⟩ (.inl (row,bit)))
  else none

inductive GraphSource (C : Block m g w N a b g₁ w₁ g₂ w₂)
  | initial (row : Nat) (bit : Fin w₂)
  | constant (v : Bool)
  | port (p : Port C)

/-- Every graph link has its particular consuming native socket and a
    producing native socket or literal or initial packed word bit. -/
def graphLink (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (offset : Nat) (graph : LiftGraph) (i : Nat) (row : Fin (2^g₂))
    (bit : Fin w₂) : Option (Port C × GraphSource C) := do
  let call ← graph.clock.flatten[i]?
  let word ← call.inputs[row.val]?
  let dst ← graphInputPort C offset i row bit
  let src ← (match word with
    | .input j => some (GraphSource.initial j bit)
    | .sentinel v => some (GraphSource.constant v)
    | .output path j =>
      if h : j < 2^g₂ then
        (graphOutputPort C offset graph path ⟨j,h⟩ bit).map GraphSource.port
      else none)
  pure (dst,src)

structure PassLayout where
  offset : Nat
  inputRecords : Nat
  blocks : Nat
  packs : Nat
  graph : LiftGraph

/-- Fixed pass geometry depends only on public lengths, not guessed trace
    values. Its offsets address the same ordered local-sort, reverse-sort,
    then lifted-pack bank constructed above. -/
def passLayout (height b enlarged fuel offset records : Nat) : Option PassLayout := do
  let half := 2^height/2
  if half == 0 || b == 0 || enlarged% b != 0 then none else
    let blocks := (records+half-1)/half
    let packs := blocks*(enlarged/b)
    let graph ← liftGraph height packs fuel
    pure ⟨offset,records,blocks,packs,graph⟩

def PassLayout.packStart (l : PassLayout) := l.offset+2*l.blocks
def PassLayout.nextOffset (l : PassLayout) := l.packStart+l.graph.clock.flatten.length

def chainLayout (height bits b enlarged fuel keyWidth records : Nat) :
    Option (List PassLayout) := do
  if bits == 0 then none else
    let (ls,_) ← (List.range ((keyWidth+bits-1)/bits)).foldlM
      (fun (ls,n) _ => do
        let offset := (ls.getLast?).map PassLayout.nextOffset |>.getD 0
        let l ← passLayout height b enlarged fuel offset n
        pure (ls++[l],l.packs*b)) ([],records)
    pure ls

/-- Source of each payload bit of a packed input is a concrete reversed-call
    input bit. Extra decoration fields (key from first live record, stable
    position) are separate from the payload wires. -/
def packedPayloadPort (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (l : PassLayout) (pack enlarged accessWidth packIndex payloadBit : Nat) :
    Option (Port C) := do
  let record := packIndex*pack+payloadBit/accessWidth
  let block := record/enlarged
  let row := record%enlarged
  let bit := payloadBit%accessWidth
  if h : row < 2^g₂ then
    if k : bit < w₂ then
      graphInputPort C l.offset (l.blocks+block) ⟨row,h⟩ ⟨bit,k⟩
    else none
  else none

/-- Reverse-call output must equal the sorted old half, with all newly
    supplied gap records zero. Returns exact paired native ports for an
    old record bit. Position and gap-complement predicates are additional. -/
def reverseOldLink (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (l : PassLayout) (block : Nat) (row : Fin (2^g₂)) (bit : Fin w₂) :
    Option (Port C × Port C) := do
  if h : l.offset+block < b then
    if k : l.offset+l.blocks+block < b then
      pure (delayedSocket C ⟨l.offset+block,h⟩ (.inr (.inl (row,bit))),
        delayedSocket C ⟨l.offset+l.blocks+block,k⟩ (.inr (.inl (row,bit))))
    else none
  else none

/-- An output pack (before undecorating it) is a graph result reference to
    one of the actual terminal delayed call outputs. -/
def packResultPort (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (l : PassLayout) (packIndex bit : Nat) : Option (Port C) := do
  let word ← l.graph.result[packIndex]?
  match word with
  | .output path row =>
    if h : row < 2^g₂ then
      if k : bit < w₂ then graphOutputPort C l.packStart l.graph path ⟨row,h⟩ ⟨bit,k⟩
      else none
    else none
  | _ => none

/-- Link a local-sort unadorned record input in pass i+1 to the payload
    field of pass i's final sorted pack. Padded end records are checked
    separately against zero. -/
def consecutivePayload (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (old next : PassLayout) (pack accessWidth record bit : Nat) :
    Option (Port C × Port C) := do
  let src ← packResultPort C old (record/pack) (1+(record%pack)*accessWidth+bit)
  let row := record%(2^g₂/2)
  if h : row < 2^g₂ then
    if k : bit < w₂ then
      let dst ← graphInputPort C next.offset (record/(2^g₂/2)) ⟨row,h⟩ ⟨bit,k⟩
      pure (src,dst)
    else none
  else none

/-- Same physical edge, opposite incidences, not merely equal observed
    Boolean values in some chosen witness. -/
def sameWire (C : Block m g w N a b g₁ w₁ g₂ w₂) (src dst : Port C) : Prop :=
  ∃ j : Fin C.2.2.1, ∃ side : Bool,
    C.2.2.2.2.1 src = .inr (.inr (j,side)) ∧
    C.2.2.2.2.1 dst = .inr (.inr (j,!side))

/-- Exact equality/copy tables on all sockets of a gate. Used when a
    payload bit also feeds a comparison or digit extraction gate. -/
def isCopyGate (C : Block m g w N a b g₁ w₁ g₂ w₂) (i : Fin C.1) : Prop :=
  2 ≤ (C.2.1 i).val ∧ ∀ v : BitsOf (C.2.1 i).val,
    C.2.2.2.2.2 i v = if ∀ j k, v j = v k then 1 else 0

noncomputable section
-- Explicit gate-and-wire path, not a statement about selected witness bits.
inductive CopyPath (C : Block m g w N a b g₁ w₁ g₂ w₂) : Port C → Port C → Prop
  | direct {src dst} : sameWire C src dst → CopyPath C src dst
  | through {src dst} (i : Fin C.1) (j k : Fin (C.2.1 i).val) :
      j ≠ k → isCopyGate C i → sameWire C src (.inl ⟨i,j⟩) →
      CopyPath C (.inl ⟨i,k⟩) dst → CopyPath C src dst
end

/-- All fixed inter-call graph links at actual sockets. Initial decoration
    bits require the missing ordinary-gate compiler. A literal port is
    prescribed by the native Block's constant reference. -/
def fixedGraphIncidence (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (offset : Nat) (graph : LiftGraph) : Prop :=
  ∀ i : Fin graph.clock.flatten.length, ∀ row bit,
    ∃ dst src, graphLink C offset graph i.val row bit = some (dst,src) ∧
      match src with
      | .initial _ _ => True
      | .constant z => C.2.2.2.2.1 dst = .inr (.inl (.inl z))
      | .port p => CopyPath C p dst

/-- Exact local pack payload links, excluding the separate key/position
    decoration fields. A graph input directly sourced from the first-level
    reverse call is an actual shared native edge. -/
def packPayloadIncidence (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (l : PassLayout) (pack enlarged accessWidth : Nat) : Prop :=
  ∀ i : Fin l.graph.clock.flatten.length, ∀ row bit,
    ∀ dst p, graphLink C l.packStart l.graph i.val row bit = some (dst,.initial p bit) →
      0 < bit.val → bit.val ≤ pack*accessWidth →
      ∃ src, packedPayloadPort C l pack enlarged accessWidth p (bit.val-1) = some src ∧
        CopyPath C src dst

def reversePayloadIncidence (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (l : PassLayout) (accessWidth : Nat) : Prop :=
  ∀ block : Fin l.blocks, ∀ row : Fin (2^g₂), row.val < 2^g₂/2 →
    ∀ bit : Fin w₂, bit.val < accessWidth →
      ∃ src dst, reverseOldLink C l block.val row bit = some (src,dst) ∧ CopyPath C src dst

def consecutiveIncidence (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (old next : PassLayout) (pack accessWidth : Nat) : Prop :=
  ∀ record : Fin next.inputRecords, ∀ bit : Fin accessWidth,
    ∃ src dst, consecutivePayload C old next pack accessWidth record.val bit.val =
      some (src,dst) ∧ CopyPath C src dst

/-- Pair successive pass geometries. All per-pass graph links quantified
    here are actual sockets of the one common retained Block, not arbitrary
    circuit relations. Completeness of decorations/position gates and
    chronological RAM transition gates remains to be constructed. -/
def fixedChainIncidence (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (ls : List PassLayout) (pack enlarged accessWidth : Nat) : Prop :=
  (∀ l ∈ ls, fixedGraphIncidence C l.packStart l.graph ∧
    packPayloadIncidence C l pack enlarged accessWidth ∧
    reversePayloadIncidence C l accessWidth) ∧
  ∀ pair ∈ ls.zip ls.tail, consecutiveIncidence C pair.1 pair.2 pack accessWidth

example : (liftGraph 4 32 1).map (fun q => q.clock.map List.length) =
    some [2,2,2,3] := by decide
example : (liftGraph 4 32 1).map (fun q => q.result.length) = some 32 := by decide
example : (lifted 4 1 ((List.range 32).reverse.map (BitVec.ofNat 8))).map
    (fun q => q.clock.map List.length) = some [2,2,2,3] := by decide
example : (chainLayout 4 2 2 12 1 5 4).map
    (fun ls => ls.getLast?.map PassLayout.nextOffset) =
      (chainBank 4 40 2 2 12 1 [r0,r1,r2,r3]).map
        (fun p => some p.1.length) := by decide
example : (idleCall 4 40).check 4 = true := by decide
example : terminalCheck 2 [r0,r1,r2,r3] [r1,r3,0,r0,r2] = true := by decide
example : terminalCheck 2 [r0,r1,r2,r3] [r1,r3,0,r0,record false 1 2 0 0] = false := by decide

/-- Logical wires used to generate the concrete ripple counter. -/
inductive Ref | signal (n : Nat) | fixed (v : Bool) | config (i : Nat)
  deriving DecidableEq
inductive CountKind | xor | and | equal | zero | fan
  deriving DecidableEq
def CountKind.arity : CountKind → Fin 4
  | .xor | .and | .fan => 3
  | .equal => 2
  | .zero => 1
def CountKind.table (k : CountKind) : BitsOf k.arity.val → Fin 3 :=
  match k with
  | .xor => GateKind.xor.table
  | .and => GateKind.and.table
  | .equal => GateKind.copy.table
  | .zero => GateKind.assert0.table
  | .fan => fun v => if v ⟨0,by decide⟩ == v ⟨1,by decide⟩ &&
      v ⟨0,by decide⟩ == v ⟨2,by decide⟩ then 1 else 0

structure CountGate where
  kind : CountKind
  refs : List Ref

def newSum (a width row bit : Nat) := a + 2*(width*row+bit)
def newCarry (a width row bit : Nat) := newSum a width row bit+1
def previous (a width row bit : Nat) : Ref :=
  if row == 0 then .fixed false else .signal (newSum a width (row-1) bit)
def carryIn (a width row bit : Nat) : Ref :=
  if bit == 0 then .signal row else .signal (newCarry a width row (bit-1))
def countNodes (a width : Nat) : List CountGate :=
  ((List.range a).flatMap fun r =>
    ((List.range width).flatMap fun j =>
      [⟨.xor,[previous a width r j,carryIn a width r j,.signal (newSum a width r j)]⟩,
       ⟨.and,[previous a width r j,carryIn a width r j,.signal (newCarry a width r j)]⟩]) ++
    (if width == 0 then [⟨.zero,[.signal r]⟩] else
      [⟨.zero,[.signal (newCarry a width r (width-1))]⟩])) ++
  (List.range width).map fun j => ⟨.equal,[previous a width a j,.config j]⟩

abbrev Occurrence := Nat × Nat
def countUses (a width : Nat) (s : Nat) : List Occurrence :=
  let gates := countNodes a width
  ((gates.zipIdx).flatMap fun (g,i) =>
    (g.refs.zipIdx.filter (fun (ref,_) => ref == .signal s)).map
      (fun (_,j) => (i,j))) ++
    (if s < a then [(gates.length,s)] else [])

def signalCount (a width : Nat) := a+2*a*width
def fanNodes (a width : Nat) : List (Nat × Nat) :=
  (List.range (signalCount a width)).flatMap fun s =>
    (List.range ((countUses a width s).length-2)).map fun k => (s,k)
def counterKinds (a width : Nat) :=
  (countNodes a width).map CountGate.kind ++ (fanNodes a width).map fun _ => CountKind.fan
def counterArity (a width : Nat) (i : Fin (counterKinds a width).length) :=
  ((counterKinds a width)[i.val]'i.isLt).arity
def wireSpan (a width s : Nat) := 2*(countUses a width s).length-3
def wireBase (a width s : Nat) := ((List.range s).map (wireSpan a width)).sum
def wireCount (a width : Nat) := wireBase a width (signalCount a width)

def countWire {m g w N a width : Nat} (s offset : Nat) (side : Bool) :
    WireRef m g w N width (wireCount a width) :=
  if h : wireBase a width s+offset < wireCount a width then
    .inr (.inr (⟨wireBase a width s+offset,h⟩,side))
  else .inr (.inl (.inl false))

def occurrenceWire {m g w N a width : Nat} (s : Nat) (o : Occurrence) :
    WireRef m g w N width (wireCount a width) :=
  let uses := countUses a width s
  let k := (uses.zipIdx.find? (fun (p,_) => p == o)).map Prod.snd |>.getD 0
  if k == 0 then countWire s 0 false
  else if k+1 == uses.length then countWire s (2*(k-1)) true
  else countWire s (2*k-1) true

def ordinaryRef {m g w N a width : Nat} (i j : Nat) :
    WireRef m g w N width (wireCount a width) :=
  match ((countNodes a width)[i]?.bind (fun n => n.refs[j]?)) with
  | some (.fixed v) => .inr (.inl (.inl v))
  | some (.config k) => if h : k < width then .inr (.inl (.inr ⟨k,h⟩))
      else .inr (.inl (.inl false))
  | some (.signal s) => occurrenceWire s (i,j)
  | none => match (fanNodes a width)[i-(countNodes a width).length]? with
    | none => .inr (.inl (.inl false))
    | some (s,k) => if j == 0 then countWire s (2*k) true
      else countWire s (2*k+j) false

/-- Actual native Block containing counter gates and explicit fanout trees.
    Nonflag call sockets supplied by the other (not yet built) compiler;
    this fragment does not determine the delayed radix gates. -/
def flagBlock {m g w N a b g₁ w₁ g₂ w₂ : Nat} (width : Nat)
    (other : CallSocket a b g₁ w₁ g₂ w₂ →
      WireRef m g w N width (wireCount a width)) :
    Block m g w N a b g₁ w₁ g₂ w₂ :=
  ⟨(counterKinds a width).length, counterArity a width, wireCount a width, width,
    (fun p => match p with
      | .inl ⟨i,j⟩ => ordinaryRef (a:=a) (width:=width) i.val j.val
      | .inr (.inl (i,.inr _)) =>
          occurrenceWire (a:=a) (width:=width) i.val ((countNodes a width).length,i.val)
      | .inr p => other p),
    fun i => ((counterKinds a width)[i.val]'i.isLt).table⟩

example : (countNodes 2 2).length = 12 := by decide
example : CountKind.fan.table (fun i => i.val < 2) = 0 := by decide
example : countUses 2 2 0 = [(0,1),(1,1),(12,0)] := by decide
#print axioms readCall
#print axioms stableCallCheck
#print axioms fixedChainIncidence
#print axioms chainLayout
#print axioms consecutivePayload
#print axioms graphLink
#print axioms graphLift
#print axioms flagBlock
#print axioms countNodes
#print axioms lifted
#print axioms liftedPack
#print axioms chainBank
#print axioms chainCheck
#print axioms terminalCheck
end EnePaper.DelayedLiftCompiler
