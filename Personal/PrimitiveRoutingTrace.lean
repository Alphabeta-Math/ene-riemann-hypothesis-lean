import Personal.ParentBlockDomain

/- Antoine-Auguste Le Blanc, The eñe product and RH, CC BY 4.0, §A.7.
   Finite reference expansion of successful compound SourceRows. This is
   not a native instruction compiler or a resource theorem.
   OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
   Apache-2.0 (pinned reference license); source files inspected:
   VPVNP/RAMTranscript.lean a1a07cdde3d589f9b45ac200b695fdfeaa2c416e
   localRecords/Validator: initialize and separate chronological/memory checks;
   RAMSuccessor.lean bcde56cb0b057f0c3583e854779a2b7959734334
   Cut.advance/SiteCheck: preserve adjacent state;
   RAMMemoryMessages.lean 92d8db82ad54b3eb0fbe343d536f6b83273d6b82
   MemoryAt: compare predecessor values after sorting;
   RAMTapeSortReplaySlot.lean ca09fa59d1c90a2d7f00f8800c2f4d51bb04807b
   Canonical/fieldWords: checked record codec and zero dummy;
   RAMTapeSortReplayRow.lean 3f4b65da73e83840499d85c80a913aaed6e90778
   pick/cross_value/local_value and RAMTapeSortReplay.lean
   890798764dc6c405bb2737f6ae69054c9f70fb4c fold_spec/fold_messages_output:
   local checks and exact replay of physical sorting fields;
   Hierarchy/TaggedRadixChainCalls.lean eae4aacdca174b2a7a06ee4c79cc73c8a0d1f8b4
   install_chain: preserve calls on one linked domain. No source or proof
   imported; existing native radix codec is used literally. -/
namespace EnePaper.PrimitiveRoutingTrace
open RoutingControlInterface RoutingControlCompiler RoutingTraceWireBinding
open RoutingProcessorSemantics DelayedRadixVerifier ParentBlockDomain

-- Ordered typed addresses, determined from the actual input shape and
-- public parameters, not from chronological rows or guessed RAM records.
def banks (P : Parameters) (I : Input) : List Address :=
  [.inputHeader] ++
  (List.range I.addresses.length).map Address.address ++
  (List.range (2^P.advice.parentHeight)).map Address.mark ++
  (List.range I.histograms.length).map Address.histogram ++
  controlBanks ++ [.held,.output] ++
  (List.range P.advice.parameters.length).map Address.parameter ++
  P.advice.test.map (fun e => Address.testTable e.probe e.mesh e.rounded) ++
  (List.range P.advice.menus.length).map Address.menu ++
  (List.range P.advice.probes.length).map Address.purchasedProbe

-- Uniform segment extent includes a length header; surplus words are
-- always zero. For a fixed trace shape width and extent never change.
def image (word extent : Nat) (xs : Vec) : Option (List (BitVec word)) :=
  if xs.length < extent && (xs.length :: xs).all (· < 2^word) then
    some ((pad 0 extent (xs.length :: xs)).map (BitVec.ofNat word))
  else none

-- Table key cells include the actual rounded vector, not merely an
-- externally supplied row number. All key fields are read explicitly in
-- a table access, alongside its discrepancy, selected menu and probe.
def valueImage (a : Address) (xs : Vec) : Vec :=
  match a with
  | .testTable _ _ _ => vecImage (addressImage a) ++ xs
  | _ => xs

def base (extent : Nat) (bs : List Address) (a : Address) : Option Nat :=
  (bs.zipIdx.find? (fun (b,_) => b == a)).map (fun (_,i) => i*extent)

theorem segmentDisjoint (extent i j u v : Nat) (h : i < j)
    (hu : u < extent) (_hv : v < extent) :
    i*extent+u < j*extent+v := by
  have h' := Nat.mul_le_mul_right extent (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at h'
  omega

-- Ordered wordwise expansion. For reads old=new; write events retain
-- both values including length and cleared trailing cells.
def micro (word extent : Nat) (bs : List Address) (a : SourceAccess) :
    Option (List (RAMEvent word)) := do
  let start ← base extent bs a.address
  if start+extent > 2^word then none else
    let old ← image word extent (valueImage a.address a.before)
    let new ← match a.after with
      | none => some old
      | some v => image word extent (valueImage a.address v)
    pure ((old.zip new).zipIdx.map fun ((o,n),j) =>
      (BitVec.ofNat word (start+j),o,if a.after.isSome then some n else none))

def initialEvents (word extent : Nat) (P : Parameters) (I : Input) :
    Option (List (RAMEvent word)) := do
  let bs := banks P I
  if extent == 0 || !bs.Nodup || bs.length*extent > 2^word then none else
    let parts ← bs.zipIdx.mapM fun (a,i) => do
      let v ← readBank P (initial P I) a
      let cells ← image word extent (valueImage a v)
      pure (cells.zipIdx.map fun (n,j) =>
        (BitVec.ofNat word (i*extent+j),0,some n))
    pure parts.flatten

def rowEvents (word extent : Nat) (P : Parameters) (I : Input) (r : SourceRow) :
    Option (List (RAMEvent word)) :=
  (r.accesses.mapM (micro word extent (banks P I))).map List.flatten

def tile (word tw time : Nat) (e : RAMEvent word) : Option (Access word tw) :=
  if time < 2^tw then
    some (record e.2.2.isSome e.1 (BitVec.ofNat tw time) e.2.1 (e.2.2.getD e.2.1))
  else none

-- State registers here contain the eight entry/exit PC words. Branch
-- outcomes are determined by the actual SourceRow.exit; the source has
-- no guesses. The Boolean configuration bits record terminal phase.
def stateImage (word : Nat) (p : PC) : Option (BitVec (8*word)) :=
  let xs := pcImage p
  if xs.all (· < 2^word) then
    some (BitVec.ofNat (8*word) ((xs.zipIdx.map fun (x,j) => x*2^(word*j)).sum))
  else none

abbrev Row (word tw slots : Nat) :=
  BitVec (4+word+2*(8*word)+slots*(2+3*word+tw))

def rowImage (word tw extent slots initCount i : Nat)
    (P : Parameters) (I : Input) (r : SourceRow) : Option (Row word tw slots) := do
  let es ← rowEvents word extent P I r
  let entry ← stateImage word r.entry
  let exit ← stateImage word r.exit
  if es.length > slots then none else
    let tiles ← es.zipIdx.mapM (fun (e,j) => tile word tw (serial initCount slots i j) e)
    pure (BitVec.ofNat _ (1 +
      (if r.entry.phase == .halt then 2^(2+word) else 0) +
      (if r.exit.phase == .halt then 2^(3+word) else 0) +
      entry.toNat*2^(4+word) + exit.toNat*2^(4+word+8*word) +
      (tiles.zipIdx.map (fun (a,j) =>
        a.toNat*2^(4+word+2*(8*word)+j*(2+3*word+tw)))).sum))

-- Re-execute rather than accepting arbitrary SourceRows. A malformed,
-- omitted, reordered, or post-halt row is rejected.
def sourceReplay (P : Parameters) (m : Machine) : List SourceRow → Option Machine
  | [] => some m
  | r::rs => do
    let (n,s) ← executeRow P m
    if s == r then sourceReplay P n rs else none

theorem replayRecorded (P : Parameters) (m f : Machine) (rs : List SourceRow)
    (h : sourceReplay P m rs = some f) : recordedExecution P m rs f := by
  induction rs generalizing m with
  | nil =>
    simp [sourceReplay] at h
    subst f
    exact .nil m
  | cons r rs ih =>
    cases he : executeRow P m with
    | none => simp [sourceReplay,he] at h
    | some pair =>
      obtain ⟨n,s⟩ := pair
      by_cases hs : s = r
      · subst s
        simp [sourceReplay,he] at h
        exact .cons he (ih n h)
      · simp [sourceReplay,he,hs] at h

def trace (word tw extent initCount cap slots : Nat)
    (P : Parameters) (I : Input) (rs : List SourceRow) :
    Option ((Fin initCount → Access word tw) × (Fin cap → Row word tw slots)) := do
  let f ← sourceReplay P (initial P I) rs
  if f.pc.phase != .halt || rs.length > cap || initCount+cap*slots > 2^tw then none else
    let es ← initialEvents word extent P I
    if es.length != initCount then none else
      let writes ← es.zipIdx.mapM (fun (e,i) => tile word tw i e)
      let rows ← rs.zipIdx.mapM (fun (r,i) => rowImage word tw extent slots initCount i P I r)
      pure (fun i => writes[i.val]?.getD 0,fun i => rows[i.val]?.getD 0)

-- Decoded tiles are the exact input domain of parentChain, not a second
-- trace. Parent index is also used to bind actual retained input pins.
def parentTraceCheck {m g w N a b g₁ w₁ g₂ w₂ word tw initCount cap slots : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (p : Fin m) (x : CellPin m g w N → Bool) (internal : BitsOf B.2.2.1)
    (P : Parameters) (I : Input) (extent : Nat) (rs : List SourceRow)
    (L : TraceLayout B initCount cap (2+3*word+tw)
      (4+word+2*(8*word)+slots*(2+3*word+tw))) : Prop :=
  I.addresses = parentAddresses x p ∧ P.advice.parentHeight = g ∧
  trace word tw extent initCount cap slots P I rs = some (readTrace L internal)

def checkedParentChain {m g w N a b g₁ w₁ g₂ w₂ word tw initCount cap slots : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : b = m*per) (p : Fin m)
    (L : TraceLayout B initCount cap (2+3*word+tw)
      (4+word+2*(8*word)+slots*(2+3*word+tw)))
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1)
    (P : Parameters) (I : Input) (extent : Nat) (rs : List SourceRow)
    (bits pack enlarged fuel : Nat) (ls : List DelayedLiftCompiler.PassLayout) : Prop :=
  parentTraceCheck B p x internal P I extent rs L ∧
  parentChain B per h p L x setting internal bits pack enlarged fuel ls

#guard image 3 3 [2] == some [1,2,0]
#guard (image 3 3 [8]).isNone
#guard (image 3 2 [1,2]).isNone
#guard micro 4 3 [.demand,.held] ⟨.held,[1],some []⟩ ==
  some [(3,1,some 0),(4,1,some 0),(5,0,some 0)]
#guard micro 4 3 [.demand,.held] ⟨.held,[1],none⟩ ==
  some [(3,1,none),(4,1,none),(5,0,none)]
#guard (micro 4 3 [.demand] ⟨.held,[1],none⟩).isNone
#guard (tile 4 2 4 (1,2,some 3)).isNone
#guard ((executeRow sampleP (initial sampleP ⟨[0],[]⟩)).bind
  (fun (_,r) => rowEvents 8 4 sampleP ⟨[0],[]⟩ r)).any (fun es => es.length == 16)
#guard (sourceReplay sampleP (initial sampleP ⟨[0],[]⟩)
  [⟨⟨.halt,0,0,0,0,0,0,0⟩,⟨.halt,0,0,0,0,0,0,0⟩,[]⟩]).isNone
-- A complete actual source run, built from executeRow rather than
-- supplied row values, and rejected when any bank/slot limit is too small.
def collect (P : Parameters) : Nat → Machine → Option (List SourceRow)
  | 0,m => if m.pc.phase == .halt then some [] else none
  | k+1,m => if m.pc.phase == .halt then some [] else do
    let (n,r) ← executeRow P m
    let tail ← collect P k n
    pure (r::tail)

def ordinaryInput : Input := ⟨[0],[]⟩
def ordinaryRows := collect ordinaryP 10 (initial ordinaryP ordinaryInput)
#guard ordinaryRows.any (fun rs => rs.length == 6)
def ordinaryTrace :=
  ordinaryRows.bind (fun rs => trace 10 14 32 512 8 480 ordinaryP ordinaryInput rs)
#guard ordinaryTrace.isSome
#guard ordinaryTrace.any (fun (ins,rs) => live (ins 0) && (rs 7) == 0)
#guard (ordinaryRows.bind (fun rs => trace 10 14 32 512 8 1 ordinaryP ordinaryInput rs)).isNone
#guard (ordinaryRows.bind (fun rs => trace 10 14 32 512 8 480 ordinaryP ordinaryInput rs.reverse)).isNone

-- Exact record domain extracted from the same row bit fields as tiles.
def recordDomain {word tw initCount cap slots : Nat}
    (t : (Fin initCount → Access word tw) × (Fin cap → Row word tw slots)) :
    List (Access word tw) :=
  List.ofFn t.1 ++ (List.ofFn t.2).flatMap (fun row =>
    List.ofFn fun j : Fin slots =>
      BitVec.extractLsb' (4+word+2*(8*word)+j.val*(2+3*word+tw))
        (2+3*word+tw) row)

theorem sameTiles {m g w N a b g₁ w₁ g₂ w₂ word tw initCount cap slots : Nat}
    {B : Block m g w N a b g₁ w₁ g₂ w₂}
    (L : TraceLayout B initCount cap (2+3*word+tw)
      (4+word+2*(8*word)+slots*(2+3*word+tw)))
    (internal : BitsOf B.2.2.1) :
    recordDomain (readTrace L internal) = tiles L internal := rfl

#guard ordinaryTrace.any (fun t =>
  let xs := recordDomain t
  chronologicalCheck 512 xs &&
    scan none ((stableOrder key (xs.filter live)).map Prod.fst))

#print axioms replayRecorded
#print axioms collect
#print axioms segmentDisjoint
#print axioms sameTiles
#print axioms trace
#print axioms checkedParentChain
end EnePaper.PrimitiveRoutingTrace
