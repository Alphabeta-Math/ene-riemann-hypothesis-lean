import Personal.RoutingTraceWireBinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Antoine-Auguste Le Blanc, CC BY 4.0, paper.tex §A.7, 7940–8642.
   Finite executable control kernel for given structural advice. No article
   estimates, existence of good advice, or equality to analytic maximizers
   are asserted here. This is a partial generic kernel, not the complete
   registered source-history machine or gate generator. The ordered decisions below consume histogram counts,
   not payload strings.
   Strategy reference consulted: OpenAI math, Apache-2.0, pinned revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, actual file
   lean/OAI/Computability/VPVNP/CompressorRecordsBundleRAM.lean:
   readColumn, visit, readAddress, update, events, visit_trace.
   The circuit's own source-port index drives dependent memory-address
   reads, then the computed writes determine emitted events. Inspired the
   explicit input-dependent address-marking reads here; no code/theorem is
   imported or copied and the referenced compressor is not this layout. -/
namespace EnePaper.RoutingControlCompiler
open RoutingControlInterface RoutingTraceWireBinding
abbrev Vec := List Nat
abbrev C := Channel Nat
def valueAt (v : Vec) (i : Nat) := v[i]?.getD 0
def plus (a b : Vec) := (a.zip b).map fun (x,y) => x+y
def minus (a b : Vec) := (a.zip b).map fun (x,y) => x-y
def leVec (a b : Vec) := a.length == b.length && (a.zip b).all fun (x,y) => x ≤ y
def clip (caps a : Vec) := (caps.zip a).map fun (x,y) => min x y
def smul (n : Nat) (v : Vec) := v.map (n * ·)
def traffic (cs : List C) (v : Vec) : Traffic Nat :=
  fun c => (cs.zip v |>.filter (fun (d,_) => c == d) |>.map Prod.snd).sum

-- Address validation marks both the range and repeated positions.
def mark (n : Nat) (seen : Vec) (i : Nat) : Option Vec :=
  if i < n && !seen.contains i then some (seen ++ [i]) else none
def permutation (n : Nat) (addresses : Vec) : Bool :=
  addresses.length == n && (addresses.foldlM (mark n) ([] : Vec)).isSome

-- One initial split kernel of the article's advised layout. Not the full recursive
-- layout construction or registered scan order. Addresses contain π(output). The greedy color
-- scan uses an exhaustive candidate list; this defines positions, not the
-- article's accelerated test-string search complexity.
structure Colored where
  color : Nat
  input : Nat
  output : Nat
  deriving DecidableEq, Repr
def usedColor (D block color : Nat) (side : Colored → Nat) (seen : List Colored) :=
  (seen.filter fun e => e.color == color && side e / (D^6) == block).length
def colorEdge (D : Nat) (seen : List Colored) (e : Nat × Nat) : Option (List Colored) := do
  let c ← (List.range D).find? fun c =>
    usedColor D (e.1 / D^6) c Colored.input seen < 4*D^5 &&
    usedColor D (e.2 / D^6) c Colored.output seen < 4*D^5
  pure (seen ++ [⟨c,e.1,e.2⟩])
def splitMatching (D n : Nat) (pi : Vec) : Option (List Colored) :=
  if D > 0 && permutation n pi then
    (pi.zipIdx.map fun (i,o) => (i,o)).foldlM (colorEdge D) []
  else none

-- Per-menu term data is finite structural advice; all histogram arithmetic
-- is generated from the counts, not supplied as a state transition.
structure Term where
  returned : Vec
  sent : Vec
  high : Vec
  low : Vec
  exponent : Int
  highWidth : Nat
  lowWidth : Nat
  deriving DecidableEq, Repr
structure Menu where
  removed : Vec
  debited : Vec
  multiplicity : Nat
  terms : List Term
  deriving Repr
structure TestEntry where
  probe : Nat
  mesh : Nat
  rounded : List Rat
  discrepancy : Rat
  menu : Nat
  purchase : Nat
  deriving Repr
structure WordSlot where
  round : Nat
  point : Nat
  index : Nat
  deriving DecidableEq, Repr
structure Advice where
  parentHeight : Nat
  width : Nat
  c0 : Rat
  c1 : Rat
  W : Nat
  t : Rat
  stages : Nat
  tolerance : Rat
  distances : List Rat
  parameters : List Rat
  initialReserve : Vec
  caps : Vec
  signed : List Bool
  channels : List C
  corePaths : List Vec -- one incidence vector per demand
  menus : List Menu
  test : List TestEntry
  probes : List Vec
  tiles : Vec
  insertSteps : Nat
  outerEnd : Nat
  outerLimit : Nat
  innerSteps : Nat
  innerLimit : Nat
  M : Nat
  paddingPerLink : Nat
  sourceSlots : List WordSlot
  targetSlots : List WordSlot
  deriving Repr
structure Input where
  addresses : Vec
  histograms : List Vec
  deriving Repr
structure Counts where
  exponent : Int := 0
  highWidth : Nat := 0
  lowWidth : Nat := 0
  returned : Vec
  sent : Vec
  high : Vec
  low : Vec
  deriving Repr
structure Operation where
  opcode : Nat
  branch : Bool
  demand : Vec
  reserve : Vec
  exponent : Int
  transmitted : Vec
  deriving Repr
structure Control where
  z : Vec
  reserve : Vec
  exponent : Int
  history : List (Event Nat)
  exponents : List Int
  highs : Vec
  lows : Vec
  nextHist : Nat
  operations : List Operation
def asRegisteredState (v : Control) : RoutingControlInterface.State Nat Nat Nat :=
  (valueAt v.z,valueAt v.reserve,v.exponent,v.history)
theorem asState_history (v : Control) :
    historyOf (asRegisteredState v) = v.history := rfl
theorem asState_exponent (v : Control) :
    scalarOf (asRegisteredState v) = v.exponent := rfl
def logOp (v : Control) (opcode : Nat) (branch : Bool) (sent : Vec := []) : Control :=
  {v with operations := v.operations ++ [⟨opcode,branch,v.z,v.reserve,v.exponent,sent⟩]}
def zeroes (n : Nat) := List.replicate n 0
def addTerm (a : Counts) (t : Term × Nat) : Counts :=
  let (u,k) := t
  ⟨a.exponent + k*u.exponent, a.highWidth+k*u.highWidth,
    a.lowWidth+k*u.lowWidth, plus a.returned (smul k u.returned),
    plus a.sent (smul k u.sent), plus a.high (smul k u.high),
    plus a.low (smul k u.low)⟩
def histogram (A : Advice) (menu : Menu) (hs : Vec) : Option Counts :=
  let d := A.caps.length
  let c := A.channels.length
  if hs.length == menu.terms.length && hs.sum == menu.multiplicity &&
    menu.terms.all (fun t => t.returned.length == d && t.sent.length == c &&
      t.high.length == c && t.low.length == c) then
    some ((menu.terms.zip hs).foldl addTerm ⟨0,0,0,zeroes d,zeroes c,zeroes c,zeroes c⟩)
  else none
def direct (A : Advice) (v : Vec) : Vec :=
  (v.zip A.corePaths).foldl (fun a (k,path) => plus a (smul k path)) (zeroes A.channels.length)
def addDemand (A : Advice) (v : Control) (b : Vec) : Control :=
  let n := plus v.z b
  let k := clip A.caps n
  logOp {v with z := k, history := v.history ++ [.inr (.inr (traffic A.channels (direct A (minus n k))))]} 1 true (direct A (minus n k))
def substitute (A : Advice) (I : Input) (v : Control) (j : Nat) : Option Control := do
  let menu ← A.menus[j]?
  let hs ← I.histograms[v.nextHist]?
  if !(leVec menu.removed v.z && leVec menu.debited v.reserve) then none else
  let h ← histogram A menu hs
  let n := plus (minus v.z menu.removed) h.returned
  let k := clip A.caps n
  let ordinary := plus h.sent (direct A (minus n k))
  pure (logOp ⟨k, minus v.reserve menu.debited, v.exponent+h.exponent,
    v.history ++ [.inl (traffic A.channels ordinary,
      traffic A.channels h.high, traffic A.channels h.low)],
    v.exponents ++ [h.exponent],v.highs ++ [h.highWidth],v.lows ++ [h.lowWidth],v.nextHist+1,v.operations⟩ 2 true (ordinary ++ h.high ++ h.low))
-- The article's separable boxed quadratic objective. Coefficient c1 is
-- the rational 1/(W^4*N*T0^2), before normalizing by parent size.
-- Finite table keys use the maximizer rounded to nearest on the g^-2 mesh (ties upward).
-- The max 1 convention only extends the generic kernel to g=0.
def maximizeCoordinate (A : Advice) (s : Rat) (signed : Bool) (a : Rat) (z : Nat) : Rat :=
  let demand : Rat := (z : Rat) / (A.width : Rat)
  let ordinary := demand / (2*A.c0*s)
  let adjusted := if signed && ordinary > (A.M : Rat) then
    (demand/s+2*A.c1*(A.M : Rat))/(2*(A.c0+A.c1)) else ordinary
  max 0 (min a adjusted)
def roundCoord (g : Nat) (q : Rat) : Rat :=
  let scaled := q * ((max 1 (g*g) : Nat) : Rat) + 1/2
  (scaled.num / (scaled.den : Int) : Int) / ((max 1 (g*g) : Nat) : Rat)
def roundedMax (A : Advice) (s : Rat) (v : Control) : List Rat :=
  ((A.signed.zip A.distances).zip v.z).map fun ((sg,a),z) =>
    roundCoord A.parentHeight (maximizeCoordinate A s sg a z)
def excess (A : Advice) (s : Rat) (x : List Rat) : Bool :=
  let n : Rat := (2^A.parentHeight : Nat)
  let q := ((x.zip A.signed).map fun (u,sg) =>
    A.c0*u*u + if sg then A.c1*(max 0 (u-A.M))^2 else 0).sum / n
  let j := (1 : Rat)/(A.W^2 : Nat) * min (1/s) ((1/A.t)^8)
  let dataMean := ((x.zip A.signed).filter (fun p => !p.2) |>.map Prod.fst).sum / n
  q-j > 3/8 || (s == 1 && dataMean-1 > 3/8)
structure Decision where
  passes : Bool
  excessive : Bool
  menu : Nat
  purchase : Nat
def test (A : Advice) (probe mesh : Nat) (s : Rat) (v : Control) : Option Decision := do
  let r := roundedMax A s v
  let e ← A.test.find? fun e => e.probe == probe && e.mesh == mesh && e.rounded == r
  pure ⟨e.discrepancy ≤ A.tolerance/2,excess A s r,e.menu,e.purchase⟩
def inserted (A : Advice) (j : Nat) : Vec :=
  A.signed.map fun s => if s then 0 else A.width * min j A.insertSteps / A.insertSteps
def cumulative (A : Advice) (original : Vec) (j : Nat) : Vec :=
  original.map fun k => k * (A.innerSteps+j) / (2*A.innerSteps)
def inner (A : Advice) (I : Input) (probe : Nat) (s : Rat) (original : Vec) :
    Nat → Nat → Nat → Control → Option Control
  | 0,j,k,v => if j == A.innerSteps || k == A.innerLimit then
      some (addDemand A v (minus original (cumulative A original j))) else none
  | fuel+1,j,k,v => do
      if j == A.innerSteps || k == A.innerLimit then
        pure (addDemand A v (minus original (cumulative A original j)))
      else
        let e ← test A probe j (s/2+(j : Rat)*s/(2*A.innerSteps)) v
        let v := logOp v 5 e.passes
        if e.passes then
          inner A I probe s original fuel (j+1) k
            (addDemand A v (minus (cumulative A original (j+1)) (cumulative A original j)))
        else
          let next ← substitute A I v e.menu
          inner A I probe s original fuel j (k+1) next
def runProbe (A : Advice) (I : Input) (v : Control) (s : Rat) (p : Nat) : Option Control := do
  let links ← A.probes[p]?
  if links.length != A.channels.length then none else
  inner A I (p+1) s v.z (A.innerSteps+A.innerLimit) 0 0
    (logOp {v with z := v.z.map (fun x => x / 2), history := v.history ++ [.inr (.inl (traffic A.channels links))]} 3 true links)
def finish (A : Advice) (v : Control) (j : Nat) : Control :=
  let sent := direct A (plus v.z (minus (inserted A A.insertSteps) (inserted A j)))
  logOp {v with z := zeroes v.z.length, history := v.history ++ [.inr (.inr (traffic A.channels sent))]} 4 true sent
-- Generic finite kernel: k counts outer reductions only; l counts probes only.
-- Inner reductions are bounded separately and do not increment k. The
-- prescribed count limit is sound as a source cutoff only with the savings
-- inequalities below; this kernel alone accepts arbitrary advice.
def outer (A : Advice) (I : Input) : Nat → Nat → Nat → Nat → Control → Option Control
  | 0,j,k,l,v => if j == A.outerEnd || k+l == A.outerLimit then some (finish A v j) else none
  | fuel+1,j,k,l,v => do
    if j == A.outerEnd || k+l == A.outerLimit then pure (finish A v j)
    else
      let s ← A.parameters[j]?
      let e ← test A 0 j s v
      let v := logOp v 6 e.passes
      if !e.passes then
        let next ← substitute A I v e.menu
        outer A I fuel j (k+1) l next
      else if e.excessive then
        let next ← runProbe A I v s e.purchase
        outer A I fuel j k (l+1) next
      else
        outer A I fuel (j+1) k l
          (addDemand A v (minus (inserted A (j+1)) (inserted A j)))
def run (A : Advice) (I : Input) : Option Control := do
  if !(permutation (2^A.parentHeight) I.addresses &&
      A.insertSteps > 0 && A.innerSteps > 0 && A.width > 0 && A.c0 > 0 &&
      A.c1 ≥ 0 && A.W > 0 && A.t > 0 && A.parameters.length > A.outerEnd &&
      A.parameters.all (fun s => s > 0 && s ≤ 1) && A.distances.length == A.caps.length &&
      A.caps.length == A.signed.length && A.corePaths.length == A.caps.length &&
      A.corePaths.all (fun p => p.length == A.channels.length) &&
      A.tiles.length == A.channels.length && A.channels.Nodup &&
      (A.sourceSlots.map WordSlot.index).Nodup && (A.targetSlots.map WordSlot.index).Nodup) then none else
  let result ← outer A I (A.outerEnd+A.outerLimit) 0 0 0
    ⟨zeroes A.caps.length,A.initialReserve,0,[],[],[],[],0,[]⟩
  if result.nextHist == I.histograms.length then some result else none

-- A separate check for rational structural schedule/cutoff advice. The
-- source's real-valued bounds are not established by evaluating this check.
-- In particular the supplied work/initialPad/gamma/xi0 must independently
-- satisfy the source analytic estimates. The generic run does NOT impose
-- this check, so its result alone is not a registered reachable history.
structure SourceSchedule where
  s0 : Rat
  decreaseSteps : Nat
  cutoffWork : Rat
  initialPad : Rat
  gamma : Rat
  xi0 : Rat
  deriving Repr
def sourceParameter (A : Advice) (S : SourceSchedule) (j : Nat) : Rat :=
  1 - (1-S.s0) * ((j-A.insertSteps : Nat) : Rat)/S.decreaseSteps
def cutoffCost (S : SourceSchedule) : Rat := S.cutoffWork + S.initialPad + 2
def savings (S : SourceSchedule) (reductions probes : Nat) : Rat :=
  reductions*S.gamma + probes*S.xi0/2
def scheduleCheck (A : Advice) (S : SourceSchedule) : Bool :=
  S.s0 > 0 && S.s0 < 1 && S.decreaseSteps > 0 && A.insertSteps > 0 &&
  A.outerEnd == A.insertSteps + S.decreaseSteps &&
  A.parameters == (List.range (A.outerEnd+1)).map (sourceParameter A S) &&
  S.cutoffWork ≥ 0 && S.initialPad ≥ 0 && S.gamma > 0 && S.xi0 > 0 &&
  cutoffCost S < savings S A.outerLimit 0 &&
  cutoffCost S < savings S 0 A.outerLimit
-- The two extreme cases of the linear savings inequality suffice at the
-- count limit (and above). This is only the arithmetic implication, not
-- a proof that the proposed savings hold for the source substitutions.
theorem cutoffArithmetic (S : SourceSchedule) (limit k l : Nat)
    (hg : 0 < S.gamma) (hx : 0 < S.xi0)
    (hr : cutoffCost S < savings S limit 0)
    (hp : cutoffCost S < savings S 0 limit)
    (hn : limit ≤ k+l) : cutoffCost S < savings S k l := by
  unfold savings at *
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add] at hr hp
  have hn' : (limit : Rat) ≤ (k : Rat) + (l : Rat) := by exact_mod_cast hn
  by_cases h : S.gamma ≤ S.xi0/2
  · have hk : 0 ≤ (k : Rat) := by positivity
    have hl : 0 ≤ (l : Rat) := by positivity
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr hn') hg.le]
  · have h' : S.xi0/2 ≤ S.gamma := le_of_lt (lt_of_not_ge h)
    have hk : 0 ≤ (k : Rat) := by positivity
    nlinarith [mul_nonneg hk (sub_nonneg.mpr h'), mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ S.xi0/2 by positivity)]
def runWithScheduleCheck (A : Advice) (S : SourceSchedule) (I : Input) : Option Control :=
  if scheduleCheck A S then run A I else none

-- Generate the actual per-link word allocation from ordered structural
-- candidate lists (one side at each endpoint; round zero for tiles).
def installed (A : Advice) (v : Control) (r : Nat) (c : C) : Bool :=
  if r == 0 then c.2.2 == tileKind && traffic A.channels A.tiles c > 0
  else c.2.2 == probeKind &&
    ((v.history.filterMap purchaseOf)[r-1]?.map (fun p => decide (p c > 0))).getD false
def allocate (A : Advice) (w r : Nat) (c : C) (bs : List (Bundle Nat))
    (usedSrc usedDst : Vec) : Option SlotList := do
  let words := slotWords w (concatBits bs)
  let ss := A.sourceSlots.filter fun x =>
    x.round == r && x.point == c.1 && !usedSrc.contains x.index
  let ds := A.targetSlots.filter fun x =>
    x.round == r && x.point == c.2.1 && !usedDst.contains x.index
  if words.length > ss.length || words.length > ds.length then none else
  let src := (ss.take words.length).map WordSlot.index
  let dst := (ds.take words.length).map WordSlot.index
  pure ⟨src,dst,(src.zip (dst.zip words)).map (fun (a,b,z) => ⟨a,b,z⟩)⟩
def allocateLinks (A : Advice) (w : Nat) (v : Control) (cs : List C) : Option (List SlotList) := do
  let bs := historyBundles cs v.history
  let rs := (List.range ((v.history.filterMap purchaseOf).length+1))
  let keys := rs.flatMap fun r => cs.map fun c => (r,c)
  let (_,_,out) ← keys.foldlM (fun (ss,ds,out) (r,c) => do
    let here := linkBundles v.history bs r c
    if (concatBits here).isEmpty then pure (ss,ds,out)
    else if !installed A v r c then none else
      let s ← allocate A w r c here ss ds
      pure (ss ++ s.sourceSlots,ds ++ s.targetSlots,out ++ [s])) ([],[],[])
  pure out
def children (A : Advice) (w g capacity reserved bins : Nat) (v : Control) (cs : List C) :
    Option (List (List Transport)) := do
  if w == 0 || g == 0 then none else
  let ss ← allocateLinks A w v cs
  if !ss.all (fun s => largerSide s * 2 ≤ capacity) then none else
  let bs ← fixedBins capacity bins ss
  if !bs.all (fun b => (actualTransports b).length ≤ reserved * batchSize g) then none else
  pure (bs.flatMap (batches g reserved))
def descriptor (A : Advice) (v : Control) (w : Nat) (cs : List (List Transport)) : Descriptor :=
  let cross := 2*A.M*v.reserve.sum + ((A.channels.filter (fun c => c.2.2 == columnKind)).map
      (fun c => A.M * channelLoad v.history c) |>.sum)
  let purchased := (v.history.filterMap purchaseOf).map (fun p => (A.channels.map p).sum) |>.sum
  let raw := (A.channels.filter (fun c => c.2.2 == tileKind || c.2.2 == probeKind)).map
      (channelLoad v.history) |>.sum
  let bits := raw + A.paddingPerLink*(A.tiles.sum+purchased)
  let _actualPaid := (cs.map fun ts => ts.length*w).sum
  ⟨v.exponents,v.highs,v.lows,cross+bits,cross,bits,enabledCount cs⟩
def sameDescriptor (a b : Descriptor) : Bool :=
  a.exponentIncrements == b.exponentIncrements && a.highWidths == b.highWidths &&
  a.lowWidths == b.lowWidths && a.totalWeightedLength == b.totalWeightedLength &&
  a.crossLength == b.crossLength && a.tileProbeLength == b.tileProbeLength &&
  a.enabledChildren == b.enabledChildren

-- Concrete sparse allocations using source's price/displacement rule.
-- Advice specifies neighbor lists, not assigned owners or tags.
structure Child where
  transports : List Transport
  src : CompactionState
  dst : CompactionState
def compactChild (g fuel : Nat) (adj : Bool → Nat → List Nat)
    (ts : List Transport) : Option Child := do
  let s ← compact (adj false) fuel (sourceOrder ts)
  let d ← compact (adj true) fuel (targetOrder ts)
  if !(sourceOrder ts).Nodup || !(targetOrder ts).Nodup then none else
  if !(ts.all fun t => (List.range (2^g)).any (fun i => s.owners i == some t.sourceSlot) &&
                       (List.range (2^g)).any (fun i => d.owners i == some t.targetSlot)) then none else
  pure ⟨ts,s,d⟩

-- Chronological encoding of the generic kernel operation images. Only
-- the address marking actually computes from RAM; the following writes
-- serialize precomputed operations, not a source processor implementation.
-- Register vector contains program phase, operation, branch and heap index.
-- Each micro-step performs one generated read/write (with old value obtained
-- from the evolving memory), not an externally provided request list.
structure Machine (w : Nat) where
  memory : BitVec w → BitVec w
  pc : Nat
  opcode : Nat
  branch : Bool
  heapIndex : Nat
  data : Nat
  halted : Bool
structure Micro (w : Nat) where
  entry : Machine w
  exit : Machine w
  access : RAMEvent w
def machineRegisters (w : Nat) (m : Machine w) : BitVec (6*w) :=
  BitVec.ofNat (6*w) (m.pc + m.opcode*2^w + (if m.branch then 1 else 0)*2^(2*w) +
      m.heapIndex*2^(3*w) + m.data*2^(4*w) + (if m.halted then 1 else 0)*2^(5*w))
def zigzag (x : Int) : Nat := if x < 0 then 2*x.natAbs-1 else 2*x.natAbs
def imageOf (o : Operation) : Vec :=
  [o.opcode,if o.branch then 1 else 0,zigzag o.exponent,
   o.demand.length,o.reserve.length,o.transmitted.length] ++
   o.demand ++ o.reserve ++ o.transmitted
def initialWords (I : Input) : Vec :=
  [I.addresses.length,I.histograms.length] ++ I.addresses ++
  I.histograms.flatMap (fun hs => hs.length :: hs)
def initRequests (w : Nat) (I : Input) : List (Request w) :=
  (initialWords I).zipIdx.map fun (v,i) => (BitVec.ofNat w i,some (BitVec.ofNat w v))
def microWrite (w : Nat) (o : Operation) (m : Machine w) (v : Nat) : Micro w :=
  let a := BitVec.ofNat w m.heapIndex
  let z := BitVec.ofNat w v
  let (mem,e) := accessStep m.memory (a,some z)
  ⟨m,⟨mem,m.pc+1,o.opcode,o.branch,m.heapIndex+1,v,false⟩,e⟩
def microOperation (w : Nat) (acc : Machine w × List (Micro w)) (o : Operation) :
    Machine w × List (Micro w) :=
  (imageOf o).foldl (fun (m,ms) v =>
    let u := microWrite w o m v
    (u.exit,ms ++ [u])) acc
def nativeRead (w : Nat) (m : Machine w) (opcode address : Nat) : Micro w :=
  let a := BitVec.ofNat w address
  let value := m.memory a
  ⟨m,{m with pc := m.pc+1, opcode := opcode, data := value.toNat},(a,value,none)⟩
def nativeMark (w : Nat) (m : Machine w) (address : Nat) : Micro w :=
  let a := BitVec.ofNat w address
  let (mem,e) := accessStep m.memory (a,some 1)
  ⟨m,{m with memory := mem, pc := m.pc+1, opcode := 8, data := 1},e⟩
def markVisit (w n base : Nat) (acc : Machine w × List (Micro w)) (i : Nat) :
    Option (Machine w × List (Micro w)) := do
  let a := nativeRead w acc.1 7 (2+i)
  if a.exit.data ≥ n then none else
  let address := base+a.exit.data
  let b := nativeRead w a.exit 7 address
  if b.exit.data != 0 then none else
  let c := nativeMark w b.exit address
  pure (c.exit,acc.2 ++ [a,b,c])
def markRAM (w n base : Nat) (m : Machine w) : Option (Machine w × List (Micro w)) :=
  (List.range n).foldlM (markVisit w n base) (m,[])
theorem nativeRead_value (w : Nat) (m : Machine w) (opcode address : Nat) :
    (nativeRead w m opcode address).exit.data = (m.memory (BitVec.ofNat w address)).toNat := rfl
theorem nativeMark_write (w : Nat) (m : Machine w) (address : Nat) :
    (nativeMark w m address).access.2.2 = some 1 := rfl
def haltMicro (w : Nat) (m : Machine w) : Micro w :=
  let a := BitVec.ofNat w m.heapIndex
  ⟨m,{m with pc := m.pc+1,halted := true},(a,m.memory a,none)⟩
def machineRun (w : Nat) (I : Input) (v : Control) :
    Option (List (RAMEvent w) × List (Micro w)) :=
  let init := accesses (fun _ => 0) (initRequests w I)
  let orig := initialWords I
  let all := v.operations.flatMap imageOf
  if !(orig ++ all).all (· < 2^w) ||
     orig.length+I.addresses.length+all.length+1 ≥ 2^w ||
     3*I.addresses.length+all.length+1 ≥ 2^w then none else do
  let m : Machine w := ⟨init.1,0,0,false,orig.length+I.addresses.length,0,false⟩
  let marked ← markRAM w I.addresses.length orig.length m
  let (fin,ms) := v.operations.foldl (microOperation w) marked
  pure (init.2,ms ++ [haltMicro w fin])
def accessRecord {w : Nat} (timeWidth serial : Nat) (e : RAMEvent w) :
    BitVec (2+3*w+timeWidth) :=
  BitVec.ofNat _ (1 + (if e.2.2.isSome then 2 else 0) + e.1.toNat*2^2 +
    serial*2^(2+w) + e.2.1.toNat*2^(2+w+timeWidth) +
    (e.2.2.getD e.2.1).toNat*2^(2+2*w+timeWidth))
def rowRecord {w : Nat} (timeWidth initCount idx : Nat) (m : Micro w) :
    BitVec (4+w+2*(6*w)+(2+3*w+timeWidth)) :=
  BitVec.ofNat _ (1 + (machineRegisters w m.entry).toNat*2^(4+w) +
    (machineRegisters w m.exit).toNat*2^(4+w+6*w) +
    (accessRecord timeWidth (initCount+idx) m.access).toNat*2^(4+w+2*(6*w)))
def traceWords (w timeWidth initCount cap : Nat) (I : Input) (v : Control) :
    Option ((Fin initCount → BitVec (2+3*w+timeWidth)) ×
      (Fin cap → BitVec (4+w+2*(6*w)+(2+3*w+timeWidth)))) := do
  let (is,ms) ← machineRun w I v
  if is.length != initCount || ms.length > cap || initCount+cap ≥ 2^timeWidth then none else
  pure (fun i => (is[i.val]?.map (accessRecord timeWidth i.val)).getD 0,
        fun i => (ms[i.val]?.map (rowRecord timeWidth initCount i.val)).getD 0)

-- Same retained Block trace and flag sockets, not a second independent
-- incidence type. These are checks; no gate realization is claimed.
def verifyBlock {m g w N a b g₁ w₁ g₂ w₂ wordWidth timeWidth initCount cap : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (L : TraceLayout B initCount cap (2+3*wordWidth+timeWidth)
      (4+wordWidth+2*(6*wordWidth)+(2+3*wordWidth+timeWidth)))
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1)
    (A : Advice) (I : Input) (d : Descriptor)
    (capacity reserve bins fuel : Nat) (adj : Bool → Nat → List Nat)
    (payload : Fin a → Transport → BitRef → Bool) : Prop :=
  match run A I with
  | none => False
  | some v =>
    match traceWords wordWidth timeWidth initCount cap I v,
      children A w₁ g₁ capacity reserve bins v A.channels with
    | some tr, some ts =>
      match ts.mapM (compactChild g₁ fuel adj) with
      | none => False
      | some cs =>
        readTrace L internal = tr ∧ cs.length = a ∧ sameDescriptor (descriptor A v w₁ ts) d = true ∧
        (ts.map fun batch => batch.length*w₁).sum ≤ d.tileProbeLength ∧
        countEnabled B x setting internal = d.enabledChildren ∧
        ∀ i : Fin a, match cs[i.val]? with
        | none => False
        | some c => ∀ p, some (firstBit B x setting internal i p) =
          childCall g₁ w₁ (payload i) c.transports c.src c.dst p
    | _,_ => False

-- Distinguish explicit gate semantics from mere attachment. A unary flag
-- test requires the actual table to be zero on the wrong Boolean.
def unaryFlagTable (expected : Bool) (x : Fin 1 → Bool) : Fin 3 :=
  if x 0 == expected then 1 else 0
def attachedFlagTable {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂) (i : Fin a) (expected : Bool) : Prop :=
  ∃ gate : Fin B.1, ∃ h : (B.2.1 gate).val = 1,
    attachedFlag B i ⟨gate,⟨0,by omega⟩⟩ ∧
    ∀ bits, B.2.2.2.2.2 gate bits =
      unaryFlagTable expected (fun j => bits ⟨j.val,by omega⟩)
theorem unaryFlagReject : unaryFlagTable true (fun _ => false) = 0 := rfl
theorem unaryFlagAccept : unaryFlagTable true (fun _ => true) = 1 := rfl

theorem sampleRecord : (accessRecord 4 3
    (w := 4) (1,2,some 5)).toNat = 5*2^14 + 2*2^10 + 3*2^6 + 4+3 := by decide
theorem sampleRegister : (machineRegisters 4 ⟨fun _ => 0,1,2,true,3,0,false⟩).toNat =
  1+2*16+256+3*4096 := by decide
#print axioms verifyBlock
#print axioms traceWords
#print axioms compactChild
def smallAdvice : Advice :=
  { parentHeight := 0, width := 2, c0 := 1, c1 := 1, W := 1, t := 1/2,
    stages := 1, tolerance := 1, distances := [1], parameters := [1,1], initialReserve := [3], caps := [2],
    signed := [false], channels := [(0,1,tileKind)], corePaths := [[1]],
    menus := [], test := [⟨0,0,[0],0,0,0⟩], probes := [], tiles := [1],
    insertSteps := 1, outerEnd := 1, outerLimit := 2, innerSteps := 1, innerLimit := 1,
    M := 2, paddingPerLink := 1, sourceSlots := [⟨0,0,0⟩], targetSlots := [⟨0,1,0⟩] }
def smallInput : Input := ⟨[0],[]⟩
#guard ((run smallAdvice smallInput).map (fun v => (v.z,v.reserve,v.operations.length))) == some ([0],[3],3)
#eval (run smallAdvice smallInput).map (fun v => (v.z,v.reserve,v.operations.length))
#guard (run smallAdvice ⟨[0],[[1]]⟩).isNone
#eval (run smallAdvice ⟨[0],[[1]]⟩).isNone
#guard ((run smallAdvice smallInput).bind
  (fun v => (children smallAdvice 2 1 2 1 1 v smallAdvice.channels).map enabledCount)) == some 1
#eval ((run smallAdvice smallInput).bind
  (fun v => (children smallAdvice 2 1 2 1 1 v smallAdvice.channels).map enabledCount))
#guard ((run smallAdvice smallInput).bind (fun v =>
  (machineRun 8 smallInput v).map (fun (is,ms) => (is.length,ms.length)))) == some (3,30)
#eval ((run smallAdvice smallInput).bind (fun v =>
  (machineRun 8 smallInput v).map (fun (is,ms) => (is.length,ms.length))))
theorem malformed_address : permutation 4 [0,1,1,3] = false := by decide
theorem valid_address : permutation 4 [3,1,0,2] = true := by decide
theorem term_count_test : (addTerm ⟨0,0,0,[0],[0],[0],[0]⟩
    (⟨[1],[2],[3],[4],-1,5,6⟩,2)).exponent = -2 := by decide
-- Independent regressions for prior non-involutive reversal, nearest rounding,
-- clipped overflow traffic, and source schedule/cutoff rejection.
#guard ((splitMatching 2 4 [1,2,0,3]).map (fun es => es.map (fun e => (e.input,e.output)))) ==
  some [(1,0),(2,1),(0,2),(3,3)]
#guard roundCoord 2 (3/16) == 1/4
#guard roundCoord 2 (1/5) == 1/4
#guard roundCoord 2 (1/8) == 1/4
def overflowAdvice : Advice := {smallAdvice with menus :=
  [⟨[0],[0],1,[⟨[3],[0],[0],[0],0,0,0⟩]⟩]}
def overflowStart : Control := ⟨[2],[3],0,[],[],[],[],0,[]⟩
#guard ((substitute overflowAdvice ⟨[0],[[1]]⟩ overflowStart 0).map
  (fun v => (channelLoad v.history (0,1,tileKind), (v.operations.head?.map Operation.transmitted).getD []))) ==
  some (3,[3,0,0])
#guard ((substitute overflowAdvice ⟨[0],[[1]]⟩ overflowStart 0).map
  (fun v => ((v.operations.head?.map imageOf).getD []).reverse.take 3)) == some [0,0,3]
def sampleSchedule : SourceSchedule := ⟨1/2,1,3,1,4,8⟩
def scheduleAdvice : Advice := {smallAdvice with outerEnd := 2, parameters := [1,1,1/2]}
#guard scheduleCheck scheduleAdvice sampleSchedule
#guard !(scheduleCheck {scheduleAdvice with parameters := [1,3/4,1/2]} sampleSchedule)
#guard !(scheduleCheck scheduleAdvice {sampleSchedule with xi0 := 2})
#guard !(scheduleCheck scheduleAdvice {sampleSchedule with gamma := 2})
#guard ((outer scheduleAdvice smallInput 0 0 1 1 overflowStart).map
  (fun v => v.operations.map Operation.opcode)) == some [4]
#guard ((outer scheduleAdvice smallInput 0 0 1 0 overflowStart).isNone)
#guard ((outer scheduleAdvice smallInput 0 0 0 2 overflowStart).map
  (fun v => v.operations.map Operation.opcode)) == some [4]
#guard !(permutation 4 [0,1,2,4])
#guard !(permutation 4 [0,1,2])
#print axioms term_count_test
#print axioms asState_exponent
#print axioms unaryFlagReject
#print axioms unaryFlagAccept
#print axioms runWithScheduleCheck
#print axioms cutoffArithmetic
#print axioms nativeRead_value
#print axioms nativeMark_write
#print axioms asState_history
#print axioms sampleRecord
#print axioms sampleRegister
#print axioms run
#print axioms children
#print axioms descriptor
#print axioms valid_address
#print axioms malformed_address
end EnePaper.RoutingControlCompiler
