import Personal.RoutingGeometryDomain
import Personal.RoutingProcessorSemantics
import Personal.DelayedLiftCompiler

/- Antoine-Auguste Le Blanc, CC BY 4.0, paper.tex §A.7 8425–8583.
   Fixed local address layout, ordered source/target traffic and descriptor
   accounting. Checks distinct writable storage at both endpoint buffers and
   child data pins; no semantic independence after arbitrary ordinary gates.
   Design inspiration: OpenAI math, Apache-2.0, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, actual pinned
   lean/OAI/Computability/VPVNP/SlotGraph.lean, blob
   83249abceb571b7792fe0f9d1fcd84db95add586, lines 17–54:
   SlotGraph.target and LiftedSlots.actualTarget, separate ordered incoming
   and outgoing slots. The local variable-width ordered bundle implementation
   below is independently written; no proof or code is imported.
   Also consulted actual lean/OAI/Hierarchy/FactorPinIntervals.lean at
   the same revision, blob 4b6c1fbc070088a97d067a7d8e5a9dc122e655a2,
   Layout/slot/address lines 54–99: distinguish bit ownership from a
   physical address. Native writableStorage and parent offsets below
   are independent definitions, not an adaptation of its proof.
   No claim of source table realization, gate construction or paper theorem. -/
namespace EnePaper.RoutingGeometryGlobalBinding
open RoutingControlInterface RoutingControlCompiler RoutingTraceWireBinding
open RoutingProcessorSemantics

inductive Branch
  | ordinary | high | low
  deriving DecidableEq, Repr
-- One substitution block contributes b on ONE demanded edge, not b times
-- the number of demanded edges, nor the shared correction-code traffic.
def corrected (b : Nat) : Branch → Nat × Nat
  | .ordinary => (0,0)
  | .high => (b,0)
  | .low => (0,b)
def branchOrder (ordinary high low : Nat) : List Branch :=
  List.replicate ordinary .ordinary ++ List.replicate high .high ++ List.replicate low .low
def withCorrected (b : Nat) (k : Branch) (t : Term) : Term :=
  {t with highWidth := (corrected b k).1, lowWidth := (corrected b k).2}
def branchFits (b : Nat) (k : Branch) (t : Term) : Prop :=
  (t.highWidth,t.lowWidth) = corrected b k
def branchHistogram (b : Nat) (ks : List Branch) (counts : Vec) : Nat × Nat :=
  (ks.zip counts).foldl (fun (h,l) (k,n) =>
    (h+n*(corrected b k).1,l+n*(corrected b k).2)) (0,0)
theorem high_corrected (b : Nat) (t : Term) :
    (withCorrected b .high t).highWidth = b ∧
    (withCorrected b .high t).lowWidth = 0 ∧
    (withCorrected b .high t).high = t.high := ⟨rfl,rfl,rfl⟩
theorem low_corrected (b : Nat) (t : Term) :
    (withCorrected b .low t).lowWidth = b ∧
    (withCorrected b .low t).highWidth = 0 ∧
    (withCorrected b .low t).low = t.low := ⟨rfl,rfl,rfl⟩

-- Native test addresses are extracted from the actual pre-transition RAM
-- state. Terminal/cutoff states issue no test. Identical keys may not appear
-- twice (the native lookup otherwise has hidden first-match choice).
structure Query where
  probe : Nat
  mesh : Nat
  parameter : Rat
  rounded : List Rat
  deriving DecidableEq, Repr
def issuedQuery (P : Parameters) (m : Machine) : Option Query := do
  let q := m.pc
  let A := P.advice
  let v := m.memory.control
  match q.phase with
  | .outer =>
    if strictStop P q then none else
      let s ← A.parameters[q.outerMesh]?
      pure ⟨0,q.outerMesh,s,roundedMax A s v⟩
  | .inner =>
    if q.innerMesh == A.innerSteps || q.innerReductions == A.innerLimit then none else
      let s ← A.parameters[q.outerMesh]?
      let p := s/2+(q.innerMesh : Rat)*s/(2*A.innerSteps)
      pure ⟨q.probeKey+1,q.innerMesh,p,roundedMax A p v⟩
  | _ => none
def queryKey (e : TestEntry) := (e.probe,e.mesh,e.rounded)
def lookupQuery (A : Advice) (q : Query) : Option TestEntry :=
  if (A.test.map queryKey).Nodup then
    A.test.find? fun e => queryKey e == (q.probe,q.mesh,q.rounded)
  else none
-- A single fixed table is used for every retained history at a given
-- address input. The source relation on selected formats/records belongs
-- to the separate shared geometry relation; this predicate does not give
-- a circular existence proof for those records.
def queryTableBinding (P : Parameters) (rows : List Machine) : Prop :=
  (P.advice.test.map queryKey).Nodup ∧
  ∀ m ∈ rows, ∀ q, issuedQuery P m = some q →
    ∃ e, lookupQuery P.advice q = some e ∧
      (e.discrepancy > P.advice.tolerance/2 → e.menu < P.advice.menus.length) ∧
      (q.probe = 0 ∧ e.discrepancy ≤ P.advice.tolerance/2 ∧
        excess P.advice q.parameter q.rounded = true → e.purchase < P.advice.probes.length)

-- Transport payload references in the frozen interface omit the channel.
-- Recover the exact channel from BOTH slot endpoints and their installed
-- round. No search over arbitrary per-child payload assignments.
def transportChannel (A : Advice) (t : Transport) : Option (Nat × C) := do
  let s ← A.sourceSlots.find? fun p => p.index == t.sourceSlot
  let d ← A.targetSlots.find? fun p => p.index == t.targetSlot
  if s.round != d.round then none else
    let cs := A.channels.filter fun c => c.1 == s.point && c.2.1 == d.point &&
      (if s.round == 0 then c.2.2 == tileKind else c.2.2 == probeKind)
    match cs with
    | [c] => some (s.round,c)
    | _ => none
structure BufferKey where
  target : Bool
  channel : C
  ref : BitRef
  deriving DecidableEq, Repr
def activeKeys (A : Advice) (v : Control) : List BufferKey :=
  (historyBundles A.channels v.history).flatMap fun b =>
    [false,true].flatMap fun side => (bundleBits b).map fun ref =>
      ⟨side,b.channel,ref⟩
-- A fixed physical layout of candidate buffer cells; active keys depend
-- on the retained history. Both ends are attached to their own actual
-- Block socket. Extra cells are pinned to zero, even when calls are cut.
structure BufferLayout {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂) where
  cells : List (BufferKey × Port B)
def readBuffer {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (L : BufferLayout B) (x : CellPin m g w N → Bool)
    (setting : BitsOf B.2.2.2.1) (internal : BitsOf B.2.2.1)
    (k : BufferKey) : Option Bool :=
  (L.cells.find? fun p => p.1 == k).map fun p => portValue B x setting internal p.2
-- Constants and fixed settings are not independent data storage. In
-- particular wire polarity is incidence metadata, NOT a second bit.
abbrev Storage (B : Block m g w N a b g₁ w₁ g₂ w₂) :=
  CellPin m g w N ⊕ Fin B.2.2.1

def writableStorage (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (p : Port B) : Option (Storage B) :=
  match B.2.2.2.2.1 p with
  | .inl q => some (.inl q)
  | .inr (.inr (j,_)) => some (.inr j)
  | .inr (.inl _) => none

def storageValue (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (u : BitsOf B.2.2.1) : Storage B → Bool
  | .inl q => x q
  | .inr j => u j

theorem storage_read (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (p : Port B) (r : Storage B) (x : CellPin m g w N → Bool)
    (setting : BitsOf B.2.2.2.1) (u : BitsOf B.2.2.1)
    (h : writableStorage B p = some r) :
    portValue B x setting u p = storageValue B x u r := by
  unfold writableStorage at h
  unfold portValue
  split at h <;> simp_all
  all_goals subst r; rfl

-- Owner of the local buffer endpoint, not the owner of the entire link.
def endpointOwner (k : BufferKey) : Bool × Nat :=
  (k.target, if k.target then k.channel.2.1 else k.channel.1)

def gateOwnerCompatible (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (k l : BufferKey) (p q : Port B) : Prop :=
  ∀ gp gq, p = .inl gp → q = .inl gq →
    gp.1 = gq.1 → endpointOwner k = endpointOwner l

def storageParent {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (parent : Nat) : Storage B → Prop
  | .inl (.inl (i,_)) => i.val = parent
  | .inl (.inr ((i,_),_)) => i.val = parent
  | .inr _ => True

-- Every buffer is a local ordinary-gate socket with writable storage.
-- Distinct keys cannot use a single signal even if sockets or wire ends differ.
def endpointStorageBinding {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (L : BufferLayout B) : Prop :=
  (∀ k p, (k,p) ∈ L.cells →
    ∃ gp r, p = .inl gp ∧ writableStorage B p = some r) ∧
  ∀ k p l q, (k,p) ∈ L.cells → (l,q) ∈ L.cells →
    (writableStorage B p = writableStorage B q → k = l) ∧
    gateOwnerCompatible B k l p q

-- The storage-level assertion is meaningful: two distinct resources can
-- receive any pair of bits in the unconstrained cut assignment space.
theorem twoStorageBits (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (r s : Storage B) (hne : r ≠ s) (v w : Bool) :
    ∃ x u, storageValue B x u r = v ∧ storageValue B x u s = w := by
  classical
  let f : Storage B → Bool := fun q => if q = r then v else w
  refine ⟨fun p => f (.inl p), fun j => f (.inr j), ?_, ?_⟩
  · cases r <;> simp [storageValue, f]
  · cases s <;> simp [storageValue, f, Ne.symm hne]

def parentBufferStorage {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (parent : Nat) (L : BufferLayout B) : Prop :=
  ∀ k p r, (k,p) ∈ L.cells → writableStorage B p = some r →
    storageParent (B := B) parent r

def bufferBinding {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (L : BufferLayout B) (x : CellPin m g w N → Bool)
    (setting : BitsOf B.2.2.2.1) (internal : BitsOf B.2.2.1)
    (A : Advice) (v : Control) : Prop :=
  (L.cells.map Prod.fst).Nodup ∧ (L.cells.map Prod.snd).Nodup ∧
  endpointStorageBinding L ∧
  (activeKeys A v).Nodup ∧
  (∀ k ∈ activeKeys A v, ∃ p, (k,p) ∈ L.cells) ∧
  ∀ p ∈ L.cells, p.1 ∉ activeKeys A v → portValue B x setting internal p.2 = false

-- Reject missing source or target buffer cells rather than substituting
-- arbitrary zero. Only explicit padding none and unused slots mean zero.
def transportBit (A : Advice) (read : BufferKey → Option Bool)
    (side : Bool) (t : Transport) (i : Nat) : Option Bool := do
  let (_,c) ← transportChannel A t
  let ref ← t.payload[i]?
  match ref with
  | none => some false
  | some k => read ⟨side,c,k⟩
def sideWord (A : Advice) (read : BufferKey → Option Bool)
    (side : Bool) (ts : List Transport) (s : CompactionState)
    (i j : Nat) : Option Bool :=
  match s.owners i with
  | none => some false
  | some k => do
    let t ← ts.find? fun t => (if side then t.targetSlot else t.sourceSlot) == k
    transportBit A read side t j
def independentPins (A : Advice) (read : BufferKey → Option Bool)
    (g w : Nat) (c : Child) : TagPins g w ⊕ Unit → Option Bool
  | .inr () => some (enabled c.transports)
  | .inl p =>
    if enabled c.transports then
      match p with
      | .inl (i,j) => sideWord A read false c.transports c.src i.val j.val
      | .inr (.inl (i,j)) => sideWord A read true c.transports c.dst i.val j.val
      | .inr (.inr (i,j)) =>
        (compactedAddress (2^g) c.transports c.src c.dst i.val).map fun k => k.testBit j.val
    else some (childPins g w (fun _ _ => false) [] p)

-- Identify the exact endpoint key of an active physical child data pin,
-- by the same owner/transport/channel lookup used in independentPins.
def sideWordKey (A : Advice) (side : Bool) (ts : List Transport)
    (st : CompactionState) (i j : Nat) : Option BufferKey := do
  let owner ← st.owners i
  let t ← ts.find? fun t => (if side then t.targetSlot else t.sourceSlot) == owner
  let (_,channel) ← transportChannel A t
  let ref ← t.payload[j]?
  let ref ← ref
  pure ⟨side,channel,ref⟩

theorem sideWordKey_read (A : Advice) (read : BufferKey → Option Bool)
    (side : Bool) (ts : List Transport) (st : CompactionState) (i j : Nat)
    (k : BufferKey) (h : sideWordKey A side ts st i j = some k) :
    sideWord A read side ts st i j = read k := by
  cases ho : st.owners i with
  | none => simp [sideWordKey, ho] at h
  | some owner =>
    cases ht : ts.find? (fun t => (if side then t.targetSlot else t.sourceSlot) == owner) with
    | none => simp [sideWordKey, ho, ht] at h
    | some t =>
      cases hc : transportChannel A t with
      | none => simp [sideWordKey, ho, ht, hc] at h
      | some rc =>
        rcases rc with ⟨r,c⟩
        cases hr : t.payload[j]? with
        | none => simp [sideWordKey, ho, ht, hc, hr] at h
        | some ref =>
          cases ref with
          | none => simp [sideWordKey, ho, ht, hc, hr] at h
          | some ref =>
            simp [sideWordKey, ho, ht, hc, hr] at h
            subst k
            simp [sideWord, transportBit, ho, ht, hc, hr]

def childDataKey (A : Advice) (c : Child) {g w : Nat} :
    TagPins g w ⊕ Unit → Option BufferKey
  | .inl (.inl (i,j)) => sideWordKey A false c.transports c.src i.val j.val
  | .inl (.inr (.inl (i,j))) => sideWordKey A true c.transports c.dst i.val j.val
  | _ => none

-- Check resource separation of the candidate buffer and every real,
-- nonpadding child pin. Equality of observed values is not sufficient.
-- No direct-wire assumption: the compaction switches may copy each key.
def childStorageBinding {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (L : BufferLayout B) (parent : Nat) (A : Advice) (cs : List Child)
    (slot : Fin cs.length → Fin a) : Prop :=
  ∀ j : Fin cs.length, ∀ p k, childDataKey A cs[j] p = some k →
    ∃ r, writableStorage B (firstSocket B (slot j) p) = some r ∧
      storageParent (B := B) parent r ∧
      (∃ q, (k,q) ∈ L.cells) ∧
      (∀ l q, (l,q) ∈ L.cells → writableStorage B q = some r → l = k) ∧
      ∀ j' : Fin cs.length, ∀ p' l, childDataKey A cs[j'] p' = some l →
        writableStorage B (firstSocket B (slot j') p') = some r → l = k

-- Check each child word's exact ordered BitRefs, as opposed to validating
-- only its total width. Compare the batch list with the native allocation.
def transportImage (t : Transport) := (t.sourceSlot,t.targetSlot,t.payload)
def ownBijection (g : Nat) (side : Transport → Nat)
    (ts : List Transport) (st : CompactionState) : Prop :=
  ∀ k, ((List.range (2^g)).filter fun i => st.owners i == some k).length =
    (ts.filter fun t => side t == k).length
def exactBatchBinding (P : Parameters) (v : Control) (cs : List Child) : Prop :=
  ∃ batches, RoutingControlCompiler.children P.advice P.childWidth P.childHeight
    P.capacity P.reserved P.bins v P.advice.channels = some batches ∧
    cs.map (fun c => c.transports.map transportImage) = batches.map (List.map transportImage) ∧
    ∀ c ∈ cs,
      ownBijection P.childHeight Transport.sourceSlot c.transports c.src ∧
      ownBijection P.childHeight Transport.targetSlot c.transports c.dst ∧
      ∀ t ∈ c.transports, t.payload.length = P.childWidth ∧
        ∃ r k, transportChannel P.advice t = some (r,k) ∧
          installed P.advice v r k = true ∧
          ∀ ref, some ref ∈ t.payload →
            ⟨false,k,ref⟩ ∈ activeKeys P.advice v ∧
            ⟨true,k,ref⟩ ∈ activeKeys P.advice v

def physicalChildBinding {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂) (L : BufferLayout B)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (P : Parameters) (v : Control)
    (cs : List Child) : Prop :=
  P.childHeight = g₁ ∧ P.childWidth = w₁ ∧
  (∃ h : cs.length = a, childStorageBinding L 0 P.advice cs
      (fun j => Fin.cast h j)) ∧
  parentBufferStorage 0 L ∧
  bufferBinding L x setting internal P.advice v ∧ exactBatchBinding P v cs ∧
  ∀ i : Fin a, ∀ p, ∃ c, cs[i.val]? = some c ∧
    some (firstBit B x setting internal i p) =
      independentPins P.advice (readBuffer L x setting internal) g₁ w₁ c p

-- Source's fixed D₁ substitutions are padded by empty records; retain the
-- signed increment, width on one demanded edge by branch, weighted length,
-- crossing length, tile/probe length including installed padding, enabled
-- children. Exact actual paid length is checked separately from charge.
def paddedRecord (D₁ : Nat) (A : Advice) (v : Control) (cs : List Child) : Option Descriptor :=
  if v.exponents.length > D₁ || v.highs.length != v.exponents.length ||
     v.lows.length != v.exponents.length then none else
    let d := descriptor A v 0 (cs.map Child.transports)
    some {d with
      exponentIncrements := v.exponents ++ List.replicate (D₁-v.exponents.length) 0
      highWidths := v.highs ++ List.replicate (D₁-v.highs.length) 0
      lowWidths := v.lows ++ List.replicate (D₁-v.lows.length) 0}
def descriptorBinding (D₁ : Nat) (P : Parameters) (v : Control)
    (cs : List Child) (d : Descriptor) : Prop :=
  ∃ r, paddedRecord D₁ P.advice v cs = some r ∧ sameDescriptor r d = true ∧
    (cs.map (fun c => c.transports.length * P.childWidth)).sum ≤ d.tileProbeLength
theorem independent_flag (A : Advice) (read : BufferKey → Option Bool)
    (g w : Nat) (c : Child) :
    independentPins A read g w c (.inr ()) = some (enabled c.transports) := rfl
#eval corrected 12 .high
#eval branchHistogram 12 (branchOrder 2 1 2) [3,4,5,6,7]
#print axioms high_corrected
#print axioms low_corrected
#print axioms independent_flag
#print axioms physicalChildBinding
#print axioms descriptorBinding

-- Local table construction: the ball is generated from the actual tiling
-- and joins, excluding probes from the neighborhood expansion; installed
-- probes become tested edges *inside* that ball. Canonical labels are local
-- indices, not global point numbers. This is a finite format representation
-- for matching the shared spectral tables, not a certificate of their values.
abbrev KindCode := Sum Bool (Sum Unit LinkKind)
abbrev EdgeCode := Nat × Nat × KindCode
structure BallFormat where
  sites : Nat
  edges : List EdgeCode
  deriving DecidableEq, Repr
structure Ball where
  origin : Nat
  points : Vec
  format : BallFormat
  demands : Vec
  deriving Repr
def neighbors (cs : List C) (i : Nat) : Vec :=
  cs.flatMap fun (x,y,k) =>
    if k == probeKind then [] else
    if i == x then [y] else if i == y then [x] else []
def expandBall (adj : Nat → Vec) (origin : Nat) : Nat → Vec
  | 0 => [origin]
  | k+1 =>
    let seen := expandBall adj origin k
    (seen ++ seen.flatMap adj).eraseDups
def ballPoints (cs : List C) (origin : Nat) (radius : Nat) : Vec :=
  (expandBall (neighbors cs) origin radius).mergeSort (· ≤ ·)
def H (S : RoutingGeometryDomain.Shape) : Nat := 32 * (RoutingGeometryDomain.d S)^2
def ballRadius (S : RoutingGeometryDomain.Shape) : Nat :=
  4*(RoutingGeometryDomain.stages S + H S + 2)
def suppliedEdge (pts : Vec) (u v : Nat) (k : KindCode) : Option EdgeCode :=
  if pts.contains u && pts.contains v then some (pts.idxOf u,pts.idxOf v,k) else none
def makeBall (A : Advice) (activeProbe : Vec) (demandEnds : List (Nat × Nat))
    (radius origin : Nat) : Option Ball := do
  if A.channels.length != activeProbe.length || demandEnds.length != A.signed.length then none else
    let pts := ballPoints A.channels origin radius
    let ds := (demandEnds.zipIdx).filter fun ((u,v),_) => pts.contains u && pts.contains v
    let demandEdges ← ds.mapM fun ((u,v),i) => do
      let sg ← A.signed[i]?
      suppliedEdge pts u v (.inl sg)
    -- Point indices are consecutive triples in RoutingGeometryDomain.points:
    -- center, outer false, outer true.
    let reserveEdges := pts.filterMap fun i =>
      if i%3 == 1 then suppliedEdge pts i (i+1) (.inr (.inl ())) else none
    let channelEdges := (A.channels.zip activeProbe).filterMap fun ((u,v,k),paid) =>
      if k != probeKind || paid > 0 then suppliedEdge pts u v (.inr (.inr k)) else none
    let all := demandEdges ++ reserveEdges ++ channelEdges
    if !all.Nodup then none else
      pure ⟨origin,pts,⟨pts.length,all⟩,ds.map Prod.snd⟩

-- Actual demand endpoints are taken from the constructed paths in the
-- source order: data followed by each (stage, word, sign).
def demandEndpoints (S : RoutingGeometryDomain.Shape) (scan : RoutingGeometryDomain.Scan)
    (I : Input) : Option (List (Nat × Nat)) := do
  let ts ← RoutingGeometryDomain.tiles S scan I
  let ps ← RoutingGeometryDomain.orderedPaths S ts I.addresses
  let points := RoutingGeometryDomain.points S
  ps.mapM fun p => do
    let f ← p.head?
    let l ← p.getLast?
    pure (points.idxOf f.1,points.idxOf l.2.1)

structure LocalKey where
  format : BallFormat
  grid : Vec
  deriving DecidableEq, Repr
structure LocalRow where
  key : LocalKey
  discrepancy : Rat
  -- Ordered eligible local seed/menu indices for this profile grid.
  -- Exact near and menuEntry conditions are supplied by shared spectral data.
  menu : List Nat
  deriving Repr
def gridIndex (Q bound : Nat) (x : Rat) : Option Nat :=
  if x < 0 || x > (bound : Rat) || Q == 0 then none else
    let u := (x.num * (Q : Int) / (x.den : Int)).toNat
    if u ≤ Q*bound then some u else none
def localKey (A : Advice) (Q : Nat) (v : Vec) (s : Rat) (b : Ball) : Option LocalKey := do
  let coords ← b.demands.mapM fun i => do
    let sg ← A.signed[i]?
    let d ← A.distances[i]?
    let z ← v[i]?
    gridIndex Q (max A.stages (A.M+1))
      (roundCoord A.parentHeight (maximizeCoordinate A s sg d z))
  pure ⟨b.format,coords⟩
def localRead (table : List LocalRow) (k : LocalKey) : Option LocalRow :=
  match table.filter (fun row => row.key == k) with
  | [r] => some r
  | _ => none
structure LocalHit where
  ball : Ball
  row : LocalRow
  deriving Repr
def profileHits (A : Advice) (Q : Nat) (table : List LocalRow) (v : Control)
    (s : Rat) (balls : List Ball) : Option (List LocalHit) :=
  balls.mapM fun b => do
    let k ← localKey A Q v.z s b
    let r ← localRead table k
    pure ⟨b,r⟩
def meanDiscrepancy (n : Nat) (hits : List LocalHit) : Rat :=
  (hits.map fun h => h.row.discrepancy).sum / n
def disjointFrom (p : Vec) (used : Vec) : Bool :=
  p.all fun i => !used.contains i
-- First candidate in fixed scan order, then first eligible local menu.
-- A failing local row with no eligible seed is rejected (not skipped).
def chooseBatch (localTolerance : Rat) (hits : List LocalHit) : Option (List (Ball × Nat)) := do
  let (_,out) ← hits.foldlM (fun (used,out) hit => do
    if hit.row.discrepancy > 2*localTolerance && disjointFrom hit.ball.points used then
      let j ← hit.row.menu.head?
      pure (used ++ hit.ball.points,out ++ [(hit.ball,j)])
    else pure (used,out)) ([],[])
  pure out
structure LocalDecision where
  mean : Rat
  batch : List (Ball × Nat)
  reads : List LocalKey
  deriving Repr
def localDecision (S : RoutingGeometryDomain.Shape) (A : Advice)
    (scan : RoutingGeometryDomain.Scan) (I : Input) (Q pointBound : Nat)
    (table : List LocalRow) (v : Control) (s : Rat) (probe : Nat) : Option LocalDecision := do
  if Q == 0 || pointBound == 0 || s ≤ 0 || A.width == 0 then none else
    let ends ← demandEndpoints S scan I
    let active ← if probe == 0 then some (zeroes A.channels.length) else A.probes[probe-1]?
    let balls ← (List.range (RoutingGeometryDomain.points S).length).mapM
      (makeBall A active ends (ballRadius S))
    let hits ← profileHits A Q table v s balls
    let mean := meanDiscrepancy (RoutingGeometryDomain.n S) hits
    let batch ← if mean > A.tolerance/2 then
      chooseBatch (A.tolerance/(16*(pointBound : Rat))) hits else some []
    pure ⟨mean,batch,hits.map fun h => h.row.key⟩

-- Actual eligible chains: fixed stage/word order, first eligible sign,
-- follow fixed joins to next unused word, bounded depth H. Greedy scan of
-- possible starts with backtracking over bounded neighbors gives maximal
-- disjoint chains; no precomputed whole-vector probe table.
open RoutingGeometryDomain (Shape Scan Tile)
def markTile (S : Shape) (A : Advice) (q : Query) (t : Tile) : Option Bool :=
  let i := RoutingGeometryDomain.n S + 2*(t.stage*RoutingGeometryDomain.n S+t.word)
  let t0 := A.t^2
  let ok := fun (s : Bool) => ((q.rounded[i+(if s then 1 else 0)]?).map fun (x : Rat) =>
    decide ((1:Rat)/4 ≤ q.parameter*(max 0 (x-(A.M : Rat))/t0)^2)).getD false
  if ok false then some false else if ok true then some true else none
def extendChain (S : Shape) (A : Advice) (q : Query)
    (joins : Nat → List (RoutingGeometryDomain.Pos × RoutingGeometryDomain.Pos))
    (ts : List Tile) (sg : Bool) (used : List (Nat × Nat)) :
    Nat → List Tile → Option (List Tile)
  | 0, chain => some chain
  | k+1, chain => do
    let t ← chain.getLast?
    let next := ts.filter fun u => u.stage == t.stage &&
      (joins t.stage).contains (t.dst,u.src) &&
      markTile S A q u == some sg &&
      !used.contains (u.stage,u.word) &&
      !(chain.any fun a => a.word == u.word)
    (next.filterMap fun u => extendChain S A q joins ts sg used k (chain ++ [u])).head?
def greedyChains (S : Shape) (A : Advice) (q : Query)
    (joins : Nat → List (RoutingGeometryDomain.Pos × RoutingGeometryDomain.Pos))
    (ts : List Tile) : List (List Tile) :=
  ((ts.mergeSort fun a b => a.stage < b.stage || (a.stage == b.stage && a.word ≤ b.word)).foldl
    (fun (used,chains) t =>
      if used.contains (t.stage,t.word) then (used,chains) else
        match markTile S A q t with
        | none => (used,chains)
        | some sg =>
          match extendChain S A q joins ts sg used (H S-1) [t] with
          | none => (used,chains)
          | some chain => (used ++ chain.map (fun a => (a.stage,a.word)),chains ++ [chain]))
    ([],[])).2
def greedyProbe (S : Shape) (scan : Scan) (I : Input) (A : Advice) (q : Query)
    (joins : Nat → List (RoutingGeometryDomain.Pos × RoutingGeometryDomain.Pos)) :
    Option (Nat → List (RoutingGeometryDomain.Pos × RoutingGeometryDomain.Pos)) := do
  let ts ← RoutingGeometryDomain.tiles S scan I
  let chains := greedyChains S A q joins ts
  pure fun s => chains.filterMap fun c => do
    let first ← c.head?
    let last ← c.getLast?
    if first.stage == s then some (first.src,last.dst) else none

#eval ballPoints [(0,1,columnKind),(1,2,fixedKind),(2,3,probeKind)] 0 4
#eval gridIndex 4 8 (5/8)
#eval disjointFrom [1,2,3] [4,5]
#print axioms localDecision
#print axioms greedyProbe

-- Ordered disjoint parent banks in a single registered Block. No parent
-- reuses the other parent's child/delayed sockets. Idle delayed slots are
-- canonical zero identity calls; empty first batches use disabled flags.
def parentSlot {m per : Nat} (i : Fin m) (j : Fin per) : Fin (m*per) :=
  ⟨i.val*per+j.val, by
    have h₁ : i.val+1 ≤ m := i.isLt
    have h₂ : (i.val+1)*per ≤ m*per := Nat.mul_le_mul_right per h₁
    rw [Nat.add_mul, Nat.one_mul] at h₂
    omega⟩
theorem parentSlot_disjoint {m per : Nat} (i k : Fin m) (j l : Fin per)
    (h : i.val < k.val) : (parentSlot i j).val < (parentSlot k l).val := by
  have h₁ : i.val+1 ≤ k.val := h
  have h₂ := Nat.mul_le_mul_right per h₁
  rw [Nat.add_mul,Nat.one_mul] at h₂
  simp only [parentSlot]
  omega
def shiftPass (base : Nat) (p : DelayedLiftCompiler.PassLayout) :
    DelayedLiftCompiler.PassLayout := {p with offset := base+p.offset}
def parentPasses (per parent : Nat) (ls : List DelayedLiftCompiler.PassLayout) :
    Option (List DelayedLiftCompiler.PassLayout) :=
  if ls.all (fun l => l.nextOffset ≤ per) then
    some (ls.map (shiftPass (parent*per))) else none
def parentDelayedBinding {m g w N per a g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a (m*per) g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (parent : Fin m) (stages : Nat)
    (bank : List (DelayedLiftCompiler.BankEntry w₂)) : Prop :=
  ∃ padded, DelayedLiftCompiler.padBank g₂ w₂ stages per bank = some padded ∧
    ∀ j : Fin per, ∃ entry, padded[j.val]? = some entry ∧
      entry.call.check g₂ = true ∧
      ∀ p, portValue B x setting internal
        (DelayedRadixVerifier.delayedSocket B (parentSlot parent j) p) = entry.call.pin p
def parentFirstBinding {m g w N per b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N (m*per) b g₁ w₁ g₂ w₂) (L : BufferLayout B)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (parent : Fin m) (P : Parameters) (v : Control)
    (cs : List Child) : Prop :=
  P.childHeight = g₁ ∧ P.childWidth = w₁ ∧
  (∃ h : cs.length = per, childStorageBinding L parent.val P.advice cs
      (fun j => parentSlot parent (Fin.cast h j))) ∧
  parentBufferStorage parent.val L ∧
  bufferBinding L x setting internal P.advice v ∧ exactBatchBinding P v cs ∧
  ∀ j : Fin per, ∀ p, ∃ c, cs[j.val]? = some c ∧
    some (firstBit B x setting internal (parentSlot parent j) p) =
      independentPins P.advice (readBuffer L x setting internal) g₁ w₁ c p
#eval (parentSlot (m:=3) (per:=7) 2 3).val
#print axioms parentSlot_disjoint
#print axioms parentDelayedBinding
#print axioms parentFirstBinding

def parentChainIncidence {m g w N a per g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a (m*per) g₁ w₁ g₂ w₂)
    (parent : Fin m) (ls : List DelayedLiftCompiler.PassLayout)
    (pack enlarged accessWidth : Nat) : Prop :=
  ∃ shifted, parentPasses per parent.val ls = some shifted ∧
    DelayedLiftCompiler.fixedChainIncidence B shifted pack enlarged accessWidth
-- Multi-parent layouts must not accidentally reuse the same physical
-- buffer socket. The global choice of each layout precedes the input.
def distinctParentBuffers {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    {B : Block m g w N a b g₁ w₁ g₂ w₂} (Ls : Fin m → BufferLayout B) : Prop :=
  ∀ i j, i ≠ j → ∀ k p l q, (k,p) ∈ (Ls i).cells → (l,q) ∈ (Ls j).cells →
    p ≠ q ∧ writableStorage B p ≠ writableStorage B q ∧
    (∀ gp gq, p = .inl gp → q = .inl gq → gp.1 ≠ gq.1)
-- Global cross-parent storage check using the same bank offsets as the
-- actual first call pins. It also separates child data from other parents'
-- buffers, which cannot be checked by disjoint parentSlot indices alone.
def globalFirstStorage {m g w N per b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N (m*per) b g₁ w₁ g₂ w₂)
    (Ls : Fin m → BufferLayout B) (As : Fin m → Advice)
    (cs : Fin m → List Child) (h : ∀ i, (cs i).length = per) : Prop :=
  distinctParentBuffers Ls ∧
  (∀ i, parentBufferStorage i.val (Ls i) ∧ endpointStorageBinding (Ls i) ∧
    childStorageBinding (Ls i) i.val (As i) (cs i)
      (fun j => parentSlot i (Fin.cast (h i) j))) ∧
  ∀ i l, i ≠ l → ∀ j : Fin (cs i).length, ∀ p k,
    childDataKey (As i) (cs i)[j] p = some k →
    let s := writableStorage B (firstSocket B (parentSlot i (Fin.cast (h i) j)) p)
    (∀ key q, (key,q) ∈ (Ls l).cells → writableStorage B q ≠ s) ∧
    ∀ j' : Fin (cs l).length, ∀ p' k',
      childDataKey (As l) (cs l)[j'] p' = some k' →
      writableStorage B (firstSocket B (parentSlot l (Fin.cast (h l) j')) p') ≠ s

-- Single family of physical parent allocations rather than independent
-- existential layouts for each parent. The storage predicate is mandatory.
def allParentFirstBinding {m g w N per b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N (m*per) b g₁ w₁ g₂ w₂)
    (Ls : Fin m → BufferLayout B)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (u : BitsOf B.2.2.1) (Ps : Fin m → Parameters)
    (vs : Fin m → Control) (cs : Fin m → List Child) : Prop :=
  (∃ h : ∀ i, (cs i).length = per,
    globalFirstStorage B Ls (fun i => (Ps i).advice) cs h) ∧
  ∀ i, parentFirstBinding B (Ls i) x setting u i (Ps i) (vs i) (cs i)

#print axioms allParentFirstBinding
#print axioms sideWordKey_read
#print axioms storage_read
#print axioms twoStorageBits
#print axioms endpointStorageBinding
#print axioms globalFirstStorage
#print axioms parentChainIncidence
#print axioms distinctParentBuffers

-- Executable projection of the registered BlockCharge representation:
-- widths are indexed by the ordered finite local edge list, not by global
-- rounded vectors or an oracle returning a whole parent menu.
structure LocalCharge where
  ordinary : Vec
  common : Vec
  scalar : Int
  high : Vec
  low : Vec
  branch : Branch
  deriving Repr
structure LocalTemplate where
  format : BallFormat
  menu : Nat
  blockWidth : Nat
  selected : Vec
  charges : List LocalCharge
  deriving Repr
def localTemplateRead (table : List LocalTemplate) (b : Ball) (j : Nat) : Option LocalTemplate :=
  match table.filter (fun t => t.format == b.format && t.menu == j) with
  | [t] => some t
  | _ => none
def validLocalCharge (b : Ball) (c : LocalCharge) : Bool :=
  [c.ordinary,c.common,c.high,c.low].all fun ws => ws.length == b.format.edges.length
def localReturn (b : Ball) (ws : Vec) (i : Nat) : Nat :=
  (b.demands.zipIdx |>.map fun (j,k) => if j == i then valueAt ws k else 0).sum
def localRoute (b : Ball) (e : EdgeCode) (c : C) : Nat :=
  match e.2.2 with
  | .inl _ => 0
  | .inr k =>
    let u := valueAt b.points e.1
    let v := valueAt b.points e.2.1
    match k with
    | .inl _ => if c == (u-u%3,u,columnKind) || c == (u-u%3,v,columnKind) then 1 else 0
    | .inr k => if c == (u,v,k) then 1 else 0
def localSend (A : Advice) (b : Ball) (ws : Vec) : Vec :=
  A.channels.map fun c =>
    ((b.format.edges.zip ws).map fun (e,w) => w*localRoute b e c).sum
def nativeTerm (A : Advice) (b : Ball) (width : Nat) (c : LocalCharge) : Option Term :=
  if validLocalCharge b c then
    some (withCorrected width c.branch
      ⟨(List.range A.caps.length).map (localReturn b c.ordinary),
       localSend A b (plus c.ordinary c.common),localSend A b c.high,
       localSend A b c.low,c.scalar,0,0⟩)
  else none
def selectedDemand (b : Ball) (t : LocalTemplate) (i : Nat) : Nat :=
  (b.demands.zipIdx |>.filter fun (j,k) => j == i && t.selected.contains k).length
def selectedReserve (b : Ball) (t : LocalTemplate) (col : Nat) : Nat :=
  ((b.format.edges.zipIdx).filter fun ((u,_,k),j) =>
    k == .inr (.inl ()) && t.selected.contains j && (valueAt b.points u)/3 == col).length
def nativeMenu (A : Advice) (B : Nat) (blockCount : Nat)
    (templates : List LocalTemplate) (batch : List (Ball × Nat)) : Option Menu := do
  if B == 0 || blockCount == 0 || batch.isEmpty then none else
    let pairs ← batch.mapM fun (b,j) => do
      let t ← localTemplateRead templates b j
      if t.blockWidth != B || !t.selected.Nodup ||
          !t.selected.all (fun k => k < b.format.edges.length) then none else some (b,t)
    let terms ← pairs.flatMapM fun (b,t) => t.charges.mapM (nativeTerm A b B)
    let removed := (List.range A.caps.length).map fun i =>
      (pairs.map fun (b,t) => blockCount*B*selectedDemand b t i).sum
    let debited := (List.range A.initialReserve.length).map fun i =>
      (pairs.map fun (b,t) => blockCount*B*selectedReserve b t i).sum
    pure ⟨removed,debited,batch.length*blockCount,terms⟩
-- Scope: local arrays are projections of the shared typed BlockAccounting
-- and BlockTerms; this module does not certify these projections or latent
-- spectral table values. The exact equality with native test/menu lookup is
-- an explicit compatibility conclusion, not an assumed realization.
def menuMatches (a b : Menu) : Prop :=
  a.removed = b.removed ∧ a.debited = b.debited ∧
  a.multiplicity = b.multiplicity ∧ a.terms = b.terms
def localLookupBinding (A : Advice) (B blockCount : Nat)
    (templates : List LocalTemplate) (decision : LocalDecision) (entry : TestEntry) : Prop :=
  decision.mean = entry.discrepancy ∧
  (decision.mean > A.tolerance/2 →
    ∃ generated native, nativeMenu A B blockCount templates decision.batch = some generated ∧
      A.menus[entry.menu]? = some native ∧ menuMatches generated native)
#print axioms nativeMenu
#print axioms localLookupBinding

def sampleAdvice : Advice :=
  {sampleP.advice with
    channels := [(0,3,tileKind)]
    sourceSlots := [⟨0,0,11⟩]
    targetSlots := [⟨0,3,22⟩]
    caps := [100]
    signed := [false]
    initialReserve := [50,50]}
def sampleTransport : Transport := ⟨11,22,[some (2,1,0),none]⟩
def sampleBall : Ball :=
  ⟨0,[0,3],⟨2,[(0,1,.inl false),(0,1,.inr (.inr tileKind))]⟩,[0]⟩
def sampleTemplate : LocalTemplate :=
  ⟨sampleBall.format,0,12,[0],[
    ⟨[0,0],[0,2],4,[0,5],[0,0],.high⟩,
    ⟨[0,0],[0,1],-4,[0,0],[0,7],.low⟩]⟩
#guard (transportBit sampleAdvice (fun k => some k.target) false sampleTransport 0) = some false
#guard (transportBit sampleAdvice (fun k => some k.target) true sampleTransport 0) = some true
#guard (transportBit sampleAdvice (fun _ => none) true sampleTransport 0) = none
#guard (transportBit sampleAdvice (fun _ => none) true sampleTransport 1) = some false
#guard (nativeMenu sampleAdvice 12 3 [sampleTemplate] [(sampleBall,0)]).map
  (fun m => (m.removed,m.multiplicity,m.terms.map fun t => (t.highWidth,t.lowWidth,t.high,t.low))) ==
  some ([36],3,[(12,0,[5],[0]),(0,12,[0],[7])])
#guard (nativeMenu sampleAdvice 12 3 [] [(sampleBall,0)]).isNone
-- Exact rejected frozen counterexample: distinct gate sockets, same wire
-- and end. Also reject opposite wire ends, since they carry the same bit.
def aliasBlock : Block 1 1 1 0 0 0 1 1 1 1 :=
  ⟨2,fun _ => 1,1,0,fun _ => .inr (.inr (0,false)),fun _ _ => 1⟩
def aliasV : Control := ⟨[],[],0,[.inr (.inr (traffic sampleAdvice.channels [1]))],[],[],[],0,[]⟩
def sourceKey : BufferKey := ⟨false,(0,3,tileKind),(0,0,0)⟩
def destKey : BufferKey := ⟨true,(0,3,tileKind),(0,0,0)⟩
def aliasL : BufferLayout aliasBlock :=
  ⟨[(sourceKey,.inl ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩),
    (destKey,.inl ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩)]⟩
theorem alias_rejected (x : CellPin 1 1 1 0 → Bool) (c : BitsOf 0) (u : BitsOf 1) :
  ¬ bufferBinding aliasL x c u sampleAdvice aliasV := by
  intro h
  have hsep := h.2.2.1.2 sourceKey
    (.inl ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩) destKey
    (.inl ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩)
    (by simp [aliasL]) (by simp [aliasL])
  have hk := hsep.1 rfl
  exact (by decide : sourceKey ≠ destKey) hk
def separateBlock : Block 1 1 1 0 0 0 1 1 1 1 :=
  ⟨2,fun _ => 1,2,0,fun p => match p with
    | .inl gp => .inr (.inr (gp.1,false))
    | .inr (.inl (i,_)) => Fin.elim0 i
    | .inr (.inr (i,_)) => Fin.elim0 i,
    fun _ _ => 1⟩
def separateL : BufferLayout separateBlock :=
  ⟨[(sourceKey,.inl ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩),
    (destKey,.inl ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩)]⟩
#guard readBuffer separateL (fun _ => false) (fun _ => false)
  (fun j => j.val == 1) sourceKey == some false
#guard readBuffer separateL (fun _ => false) (fun _ => false)
  (fun j => j.val == 1) destKey == some true
#guard writableStorage separateBlock (.inl ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩) !=
  writableStorage separateBlock (.inl ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩)
def testChild : Child :=
  ⟨[sampleTransport],⟨fun i => if i = 0 then some 11 else none,fun _ => 0,[]⟩,
    ⟨fun i => if i = 1 then some 22 else none,fun _ => 0,[]⟩⟩
#guard childDataKey sampleAdvice testChild (g:=1) (w:=2) (.inl (.inl (0,0))) ==
  some ⟨false,(0,3,tileKind),(2,1,0)⟩
#guard childDataKey sampleAdvice testChild (g:=1) (w:=2) (.inl (.inr (.inl (1,0)))) ==
  some ⟨true,(0,3,tileKind),(2,1,0)⟩
#guard (childDataKey sampleAdvice testChild (g:=1) (w:=2) (.inl (.inl (0,1)))).isNone
#print axioms alias_rejected
end EnePaper.RoutingGeometryGlobalBinding
