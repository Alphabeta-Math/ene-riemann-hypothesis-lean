import Personal.RoutingControlCompiler
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin

/- Antoine-Auguste Le Blanc, CC BY 4.0, §A.7, paper.tex 7973ff.
This module defines the finite layout from original addresses; no existence or
asymptotic theorem is claimed. Fixed-order slot keys and occurrence preservation
are design inspiration from OpenAI math (Apache-2.0, revision
25d68c071b4859f800ddbe07a3d51f37830104d2), VPVNP/SlotGraph.lean (actualTarget,
actualGraph) and Hierarchy/ProbeRouteOccurrences.lean, listed in INSPIRATION.md.
Actual sources inspected: SlotGraph.lean, blob
83249abceb571b7792fe0f9d1fcd84db95add586, lines 17–63 (independent slot
bijections); ProbeRouteOccurrences.lean, blob
1e7266d029f69a7f6d5b47e5034ebaff440c1052, lines 11–43 (ordered path
occurrences and counts); Hierarchy/TaggedAlign.lean, blob
b2022cd4fc7ffa9922b8d9b91a0f04554b148c93, lines 16–61 (successive
allocation and uniqueness). The recursive arithmetic here is the article's
color/block relabeling, not the independent OpenAI graph theorem.
No source code or proof is imported/adapted. -/
namespace EnePaper.RoutingGeometryDomain
open RoutingControlInterface RoutingControlCompiler

structure Shape where
  W : Nat
  g : Nat
  deriving Repr
def d (S : Shape) := 2^S.W
def splits (S : Shape) := 6*(d S-1)
def hops (S : Shape) := 2*splits S
def stages (S : Shape) := hops S+1
def radix (S : Shape) := 2^(S.g/(6*d S))
def n (S : Shape) := 2^S.g
def block (S : Shape) := radix S ^ 6
def allot (S : Shape) := 4*radix S^5
def blocks (S : Shape) (len : Nat) := (len+block S-1)/block S
def lengthAt (S : Shape) : Nat → Nat
  | 0 => n S
  | j+1 => allot S * blocks S (lengthAt S j)
def depth (S : Shape) (s : Nat) := if s ≤ splits S then s else hops S-s
def groupBlocks (S : Shape) (j : Nat) := if j == splits S then 1 else blocks S (lengthAt S j)
def groupLength (S : Shape) (s : Nat) := if s == splits S then lengthAt S (splits S) else 4*block S
def groupCount (S : Shape) (s : Nat) := radix S ^ depth S s * groupBlocks S (depth S s)
abbrev Pos := Nat × Nat
def position (S : Shape) (j list index : Nat) : Pos :=
  (list*groupBlocks S j + (if j == splits S then 0 else index / block S),
   if j == splits S then index else index%block S)
def relabel (S : Shape) (j : Nat) (p : Pos) : Pos :=
  position S (j+1) (p.1 / groupBlocks S j * radix S + p.2 / allot S)
    (p.1 % groupBlocks S j * allot S + p.2 % allot S)
structure Edge where
  word : Nat
  list : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr
structure Packed where
  before : Edge
  color : Nat
  after : Edge
  deriving DecidableEq, Repr
structure Scan where
  key : Nat → Nat → Pos → Nat
  strings : List (List Nat)
  fallbackRank : Nat → Nat

def preceding (S : Shape) (e : Edge) (c : Nat) (side : Edge → Nat)
    (seen : List Packed) :=
  (seen.filter fun x => x.before.list == e.list &&
    side x.before / block S == side e / block S && x.color == c).length
def place (S : Shape) (A : Scan) (seen : List Packed) (e : Edge) : Option (List Packed) := do
  let free := fun c => c < radix S &&
    preceding S e c Edge.left seen < allot S && preceding S e c Edge.right seen < allot S
  let k := e.left % radix S^2 * radix S^2 + e.right % radix S^2
  let str ← A.strings[k]?
  let choices := str ++ (List.range (radix S)).mergeSort (fun a b => A.fallbackRank a ≤ A.fallbackRank b)
  let c ← choices.find? free
  let next : Edge := ⟨e.word,e.list*radix S+c,
    e.left/block S*allot S+preceding S e c Edge.left seen,
    e.right/block S*allot S+preceding S e c Edge.right seen⟩
  pure (seen ++ [⟨e,c,next⟩])
def pack (S : Shape) (A : Scan) (j : Nat) (es : List Edge) : Option (List Packed) :=
  (es.mergeSort fun a b => (a.list < b.list) ||
    (a.list == b.list && A.key j a.list (a.left,a.right) ≤ A.key j b.list (b.left,b.right)))
    |>.foldlM (place S A) []
def recursive (S : Shape) (A : Scan) (j : Nat) : Nat → List Edge →
    Option (List (List Packed) × List Edge)
  | 0, es => some ([],es)
  | k+1, es => do
    let layer ← pack S A j es
    let (later,last) ← recursive S A (j+1) k (layer.map Packed.after)
    pure (layer::later,last)
def start (pi : Vec) : List Edge := pi.zipIdx |>.map fun (x,y) => ⟨y,0,x,y⟩
def trace (S : Shape) (A : Scan) (I : Input) :=
  if permutation (n S) I.addresses then recursive S A 0 (splits S) (start I.addresses) else none

structure Tile where
  stage : Nat
  word : Nat
  src : Pos
  dst : Pos
  deriving DecidableEq, Repr
def entering (S : Shape) (j : Nat) (p : Packed) : Tile :=
  let e := p.before
  let q := position S j e.list e.left
  ⟨j,e.word,q,(q.1,p.color*allot S+p.after.left%allot S)⟩
def leaving (S : Shape) (j : Nat) (p : Packed) : Tile :=
  let e := p.before
  let q := position S j e.list e.right
  ⟨hops S-j,e.word,(q.1,p.color*allot S+p.after.right%allot S),q⟩
def middle (S : Shape) (e : Edge) : Tile :=
  ⟨splits S,e.word,position S (splits S) e.list e.left,position S (splits S) e.list e.right⟩
def tiles (S : Shape) (A : Scan) (I : Input) : Option (List Tile) := do
  let (layers,last) ← trace S A I
  pure (((layers.zipIdx).flatMap fun (ls,j) => ls.map (entering S j)) ++
    last.map (middle S) ++ ((layers.zipIdx).reverse.flatMap fun (ls,j) => ls.map (leaving S j)))

abbrev ColumnCode := Sum (Nat × Bool × Pos) (Bool × Nat)
abbrev PointCode := ColumnCode × Option Bool
abbrev Link := Channel PointCode
def ins (s : Nat) (o : Bool) (p : Pos) : ColumnCode := .inl (s,o,p)
def ext (o : Bool) (i : Nat) : ColumnCode := .inr (o,i)
def ctr (c : ColumnCode) : PointCode := (c,none)
def columns (S : Shape) : List ColumnCode :=
  (List.range (stages S)).flatMap (fun s =>
    [false,true].flatMap fun o => (List.range (groupCount S s)).flatMap fun a =>
      (List.range (groupLength S s)).map fun b => ins s o (a,b)) ++
  [false,true].flatMap (fun o => (List.range (n S)).map (ext o))
def levels : List (Option Bool) := [none,some false,some true]
def points (S : Shape) := (columns S).flatMap fun c => levels.map (fun l => (c,l))
def allPositions (S : Shape) (s : Nat) : List Pos :=
  (List.range (groupCount S s)).flatMap fun i => (List.range (groupLength S s)).map fun j => (i,j)
def fixedConnections (S : Shape) (joins : Nat → List (Pos × Pos)) : List (ColumnCode × ColumnCode) :=
  ((List.range (hops S)).flatMap fun s =>
    if s < splits S then (allPositions S s).map fun p => (ins s true p,ins (s+1) false (relabel S s p))
    else (allPositions S (s+1)).map fun q => (ins s true (relabel S (hops S-(s+1)) q),ins (s+1) false q)) ++
  ((List.range (n S)).flatMap fun i => [(ext false i,ins 0 false (position S 0 0 i)),
    (ins (hops S) true (position S 0 0 i),ext true i)]) ++
  ((List.range (stages S)).flatMap fun s => (joins s).map fun (p,q) => (ins s true p,ins s false q))
def leveled (kind : LinkKind) (es : List (ColumnCode × ColumnCode)) : List Link :=
  es.flatMap fun (a,b) => levels.map fun l => ((a,l),(b,l),kind)
def tileConnections (ts : List Tile) : List (ColumnCode × ColumnCode) :=
  ts.map fun t => (ins t.stage false t.src,ins t.stage true t.dst)
def core (S : Shape) (ts : List Tile) (joins : Nat → List (Pos × Pos)) : List Link :=
  ((columns S).flatMap fun c => [((c,none),(c,some false),columnKind),
    ((c,none),(c,some true),columnKind)]) ++
  leveled fixedKind (fixedConnections S joins) ++ leveled tileKind (tileConnections ts)
def probeLinks (S : Shape) (probes : Nat → List (Pos × Pos)) : List Link :=
  (List.range (stages S)).flatMap fun s => (probes s).map fun (a,b) =>
    (ctr (ins s false a),ctr (ins s true b),probeKind)
def dataPath (S : Shape) (ts : List Tile) (pi : Vec) (i : Nat) : Option (List Link) := do
  let route ← (List.range (stages S)).mapM fun s => ts.find? fun t => t.stage == s && t.word == i
  let first ← route.head?
  let start := (ctr (ext false (valueAt pi i)),ctr (ins 0 false first.src),fixedKind)
  let chain := route.zipIdx |>.flatMap fun (t,j) =>
    let dest := ctr (ins t.stage true t.dst)
    [(ctr (ins t.stage false t.src),dest,tileKind),
      (dest,(route[j+1]?.map fun u => ctr (ins u.stage false u.src)).getD (ctr (ext true i)),fixedKind)]
  pure (start::chain)
def signedPath (t : Tile) (sign : Bool) : List Link :=
  let c := ins t.stage true t.dst
  [(ctr (ins t.stage false t.src),ctr c,tileKind),(ctr c,(c,some sign),columnKind)]
def orderedPaths (S : Shape) (ts : List Tile) (pi : Vec) : Option (List (List Link)) := do
  let data ← (List.range (n S)).mapM (dataPath S ts pi)
  let t ← ((List.range (stages S)).flatMap fun s => (List.range (n S)).map (fun i => (s,i))).mapM
    fun (s,i) => ts.find? fun t => t.stage == s && t.word == i
  pure (data ++ t.flatMap fun e => [signedPath e false,signedPath e true])
def incidence (cs path : List Link) : Vec := cs.map fun c => path.count c
def channelCode (ps : List PointCode) (c : Link) : C := (ps.idxOf c.1,ps.idxOf c.2.1,c.2.2)
def finiteBinding (S : Shape) (scan : Scan) (joins : Nat → List (Pos × Pos))
    (probes : List (Nat → List (Pos × Pos))) (A : Advice) (I : Input) : Prop :=
  ∃ ts paths, tiles S scan I = some ts ∧ orderedPaths S ts I.addresses = some paths ∧
    let cs := (core S ts joins ++ probes.flatMap (probeLinks S)).eraseDups
    A.W = S.W ∧ A.parentHeight = S.g ∧ A.stages = stages S ∧
    A.t = 1/(d S : Rat) ∧ A.channels = cs.map (channelCode (points S)) ∧
    A.corePaths = paths.map (incidence cs) ∧
    A.signed = List.replicate (n S) false ++ List.replicate (2*n S*stages S) true ∧
    A.distances = List.replicate (n S) (stages S : Rat) ++
      List.replicate (2*n S*stages S) (A.M+1 : Rat) ∧
    A.tiles = incidence cs (leveled tileKind (tileConnections ts)) ∧
    A.probes = probes.map (fun pr => incidence cs (probeLinks S pr))
#print axioms tiles
#print axioms finiteBinding


/- The following local let definitions (including modular spectral point, ball
discrepancy, constructedTiles, fixedLink, demandEndpoints, corePath, and
chooseFromRounded) are verbatim extracts of the registered theorem in
translations/BoundedRoutingRoundsAndCost.json. The external choices are scoped
to a single height. Admissibility is a proposition, not an oracle or a proof.
The bridge currently uses the executable geometry plus typed witnesses tied
by codes. -/
noncomputable def registeredGeometry (S : Shape) (scan : Scan)
    (joins : Nat → List (Pos × Pos)) (probeLists : List (Nat → List (Pos × Pos)))
    (A : Advice) (I : Input) (entry : TestEntry) (sParam : Rat)
    (v : Control) (α : Real) : Prop :=
  let W := S.W
  let M := A.M
  let g := S.g
  let SiteType := Type
  letI (p : Prop) : _root_.Decidable p := _root_.Classical.propDecidable p
  letI (I : SiteType) : _root_.DecidableEq I := _root_.Classical.decEq I
  let Coordinates {I : SiteType} (dims : I → _root_.Nat) :=
    ∀ i : I, _root_.Fin (dims i)
  let Tensor (I : SiteType) := Σ dims : I → _root_.Nat, Coordinates dims → _root_.Rat
  let applyMaps {I : SiteType} [_root_.Fintype I] {source target : I → _root_.Nat}
      (entries : Coordinates source → _root_.Rat)
      (maps : ∀ i : I, _root_.Matrix (_root_.Fin (target i)) (_root_.Fin (source i)) _root_.Rat)
      (y : Coordinates target) :=
    _root_.Finset.sum _root_.Finset.univ (fun x : Coordinates source =>
      entries x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let restricts {I : SiteType} [_root_.Fintype I] (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) _root_.Rat,
      ∀ y : Coordinates V.1, V.2 y = applyMaps U.2 maps y
  let equivalent {I : SiteType} [_root_.Fintype I] (U V : Tensor I) :=
    restricts U V ∧ restricts V U
  let tensorClass (I : SiteType) [_root_.Fintype I] :=
    _root_.Quot.mk (equivalent (I := I))
  let zero (I : SiteType) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : SiteType) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum {I : SiteType} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct {I : SiteType} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower {I : SiteType} (U : Tensor I) (n : _root_.Nat) :=
    _root_.Nat.rec (one I) (fun _ power => tensorProduct power U) n
  let copies {I : SiteType} (r : _root_.Nat) (U : Tensor I) : Tensor I :=
    ⟨fun i => r * U.1 i, fun x =>
      let labels : ∀ i : I, _root_.Fin r × _root_.Fin (U.1 i) :=
        fun i => _root_.Equiv.symm _root_.finProdFinEquiv (x i)
      if ∀ i j : I, (labels i).1 = (labels j).1 then
        U.2 (fun i => (labels i).2)
      else 0⟩
  let scale {I : SiteType} (a : _root_.Rat) (U : Tensor I) : Tensor I :=
    ⟨U.1, fun x => a * U.2 x⟩
  let integral {I : SiteType} (U : Tensor I) : Prop :=
    ∀ x : Coordinates U.1, ∃ z : _root_.Int, U.2 x = (z : _root_.Rat)
  let dyadicHeight (height : _root_.Nat) (q : _root_.Rat) : Prop :=
    (∃ d : _root_.Nat, _root_.Rat.den q = 2 ^ d) ∧
      _root_.Rat.den q ≤ 2 ^ height ∧ _root_.abs q ≤ (2 : _root_.Rat) ^ height
  let test {I : SiteType} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
    ∀ (ε : _root_.Real), 0 < ε → ∀ c : _root_.Nat, 0 < c →
      ∃ C N : _root_.Nat, ∀ n : _root_.Nat, N ≤ n →
        let Xn := tensorPower X n
        ∃ r : _root_.Nat, (r : _root_.Real) ≤ _root_.Real.rpow 2 (ε * (n : _root_.Real)) ∧
          let supply := copies r (tensorPower Y n)
          ∃ A : ∀ i : I, _root_.Matrix (_root_.Fin (Xn.1 i))
              (_root_.Fin (supply.1 i)) _root_.Rat,
            (∀ i row col, dyadicHeight (C * n) (A i row col)) ∧
            ∃ G L : Coordinates Xn.1 → _root_.Rat,
              (∀ x, ∃ z : _root_.Int, G x = (2 : _root_.Rat) ^ (c * n) * (z : _root_.Rat)) ∧
              (∀ x, _root_.abs (L x) ≤ ((2 : _root_.Rat) ^ (c * n))⁻¹) ∧
              (∀ x, Xn.2 x = applyMaps supply.2 A x + G x + L x)
  let modular {I : SiteType} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
    2 ≤ _root_.Fintype.card I ∧
    ∃ a b : _root_.Rat, a ≠ 0 ∧ b ≠ 0 ∧ integral (scale a X) ∧
      integral (scale b Y) ∧ test (scale a X) (scale b Y)
  let isModularSpectralPoint (I : SiteType) [_root_.Fintype I]
      (F : _root_.Quot (equivalent (I := I)) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I,
      F (tensorClass I (directSum U V)) = F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I,
      F (tensorClass I (tensorProduct U V)) = F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts U V → F (tensorClass I V) ≤ F (tensorClass I U)) ∧
    (∀ U V : Tensor I, modular U V → F (tensorClass I U) ≤ F (tensorClass I V))
  let SpectralFunction (I : SiteType) [_root_.Fintype I] :=
    _root_.Quot (equivalent (I := I)) → _root_.NNReal
  let wire {I : SiteType} (p : I × I) : Tensor I :=
    if p.1 = p.2 then one I else
      ⟨fun i => if i = p.1 ∨ i = p.2 then 2 else 1,
        fun x => if (x p.1).val = (x p.2).val then 1 else 0⟩
  let wireDistance {I : SiteType} [_root_.Fintype I]
      (F : SpectralFunction I) (p : I × I) : _root_.Real :=
    _root_.Real.logb 2 (F (tensorClass I (wire p)) : _root_.Real)
  let Values (S : SiteType) := (B : _root_.Finset S) → Tensor ↥B → _root_.Real
  let adjoinTrivial (I S : SiteType) (X : Tensor I)
      (pick : S → _root_.Option I) (site : I → S)
      (h : ∀ i, pick (site i) = _root_.Option.some i) : Tensor S :=
    let dim (s : S) : _root_.Nat := _root_.Option.elim (pick s) 1 X.1
    ⟨dim, fun a =>
      X.2 (fun i => _root_.Fin.cast
        (_root_.congrArg (fun o => _root_.Option.elim o 1 X.1) (h i)) (a (site i)))⟩
  let includeSubset (S : SiteType) (B C : _root_.Finset S) (hBC : B ⊆ C)
      (X : Tensor ↥B) : Tensor ↥C :=
    adjoinTrivial ↥B ↥C X
      (fun j => if h : j.val ∈ B then _root_.Option.some ⟨j.val, h⟩ else _root_.Option.none)
      (fun j => ⟨j.val, hBC j.property⟩)
      (fun j => _root_.dite_eq_left j.property)
  let diagonal (I : SiteType) : Tensor I :=
    ⟨fun _ => 2, fun a => if ∀ i j : I, (a i).val = (a j).val then 1 else 0⟩
  let width (S : SiteType) (H : Values S) (B : _root_.Finset S) : _root_.Real :=
    H B (diagonal ↥B)
  let pair (S : SiteType) (x y : S) : _root_.Finset S :=
    _root_.Insert.insert x (_root_.Insert.insert y ∅)
  let isModularSpace (S : SiteType) (m : _root_.MetricSpace S) (H : Values S) : Prop :=
    letI : _root_.MetricSpace S := m
    (∀ (B C : _root_.Finset S) (hBC : B ⊆ C) (T : Tensor ↥B), T.2 ≠ 0 →
      H C (includeSubset S B C hBC T) = H B T) ∧
    (∀ B : _root_.Finset S, 0 < _root_.Metric.diam (↑B : _root_.Set S) →
      0 < width S H B ∧
        ∃ F : _root_.Quot (equivalent (I := ↥B)) → _root_.NNReal,
          isModularSpectralPoint ↥B F ∧
          ∀ T : Tensor ↥B, T.2 ≠ 0 →
            H B T = width S H B * _root_.Real.logb 2 (F (tensorClass ↥B T) : _root_.Real)) ∧
    (∀ x y : S, _root_.Dist.dist x y = width S H (pair S x y)) ∧
    (∀ (x : S) (T : Tensor ↥({x} : _root_.Finset S)), T.2 ≠ 0 → H {x} T = 0) ∧
    (∀ (B : _root_.Finset S) (T : Tensor ↥B), B.Nonempty →
      width S H B = 0 → T.2 ≠ 0 → H B T = 0)
  let hasModularMetric (A : Type) (mA : _root_.MetricSpace A) : Prop :=
    letI : _root_.MetricSpace A := mA
    ∃ (S : SiteType) (mS : _root_.MetricSpace S),
      letI : _root_.MetricSpace S := mS
      _root_.Nonempty (_root_.IsometryEquiv A S) ∧
        ∃ H : Values S, isModularSpace S mS H
  let d : _root_.Nat := 2 ^ W
  let t : _root_.Real := 1 / (d : _root_.Real)
  let splitRounds := 6 * (d - 1)
  let hops := 12 * (d - 1)
  let N := hops + 1
  let Stage := _root_.Fin N
  let Hop := _root_.Fin hops
  let T₀ := t ^ 2
  let H₀ := _root_.Int.toNat (_root_.Int.ceil (32 / T₀))
  let size (g : _root_.Nat) : _root_.Nat := 2 ^ g
  let Word (g : _root_.Nat) := _root_.Fin (size g)
  let D (g : _root_.Nat) : _root_.Nat := 2 ^ (g / (6 * d))
  let blockSize (g : _root_.Nat) := D g ^ 6
  let allotment (g : _root_.Nat) := 4 * D g ^ 5
  let blocks (g length : _root_.Nat) :=
    (length + blockSize g - 1) / blockSize g
  let listLength (g : _root_.Nat) : _root_.Nat → _root_.Nat :=
    _root_.Nat.rec (size g) (fun _ len => allotment g * blocks g len)
  let depth (s : Stage) :=
    if s.val ≤ splitRounds then s.val else hops - s.val
  let groupBlocks (g j : _root_.Nat) :=
    if j = splitRounds then 1 else blocks g (listLength g j)
  let groupLength (g : _root_.Nat) (s : Stage) :=
    if s.val = splitRounds then listLength g splitRounds else 4 * blockSize g
  let groupCount (g : _root_.Nat) (s : Stage) :=
    D g ^ depth s * groupBlocks g (depth s)
  let Position (g : _root_.Nat) (s : Stage) :=
    _root_.Fin (groupCount g s) × _root_.Fin (groupLength g s)
  let groupOf (g j list index : _root_.Nat) :=
    list * groupBlocks g j + (if j = splitRounds then 0 else index / blockSize g)
  let localOf (g j index : _root_.Nat) :=
    if j = splitRounds then index else index % blockSize g
  let splitLink (g j : _root_.Nat) (outer inner : _root_.Nat × _root_.Nat) : Prop :=
    let list := outer.1 / groupBlocks g j
    let block := outer.1 % groupBlocks g j
    let color := outer.2 / allotment g
    let slot := outer.2 % allotment g
    let newList := list * D g + color
    let newIndex := block * allotment g + slot
    inner = (groupOf g (j + 1) newList newIndex, localOf g (j + 1) newIndex)
  let positionCode {g : _root_.Nat} {s : Stage} (p : Position g s) :
      _root_.Nat × _root_.Nat := (p.1.val, p.2.val)
  let atHop (g : _root_.Nat) (s : Hop)
      (p : Position g (_root_.Fin.castSucc s)) (q : Position g (_root_.Fin.succ s)) : Prop :=
    if s.val < splitRounds then splitLink g s.val (positionCode p) (positionCode q)
    else splitLink g (hops - (s.val + 1)) (positionCode q) (positionCode p)
  let Tiles (g : _root_.Nat) :=
    (s : Stage) → _root_.Function.Embedding (Word g) (Position g s)
  let Color (g : _root_.Nat) := _root_.Fin (D g)
  let StringIndex (g : _root_.Nat) := _root_.Fin (D g ^ 4)
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  ∃ stringFactor : Real, 0 < stringFactor ∧
  let stringLength (g : _root_.Nat) := _root_.Int.toNat
    (_root_.Int.ceil (stringFactor * (g : _root_.Real)))
  ∃ (testString : (g : Nat) → StringIndex g → Fin (stringLength g) → Color g)
    (scanKey : Nat → Nat → Nat → (Nat × Nat) → Nat)
    (fallbackOrder : (g : Nat) → Equiv (Color g) (Color g)),
    (∀ j l, Function.Injective (scanKey g j l)) ∧
    (∀ j l p, scan.key j l p = scanKey g j l p) ∧
    (∀ k : StringIndex g, scan.strings[k.val]? = some (List.ofFn (fun a => (testString g k a).val))) ∧
    (∀ c : Color g, scan.fallbackRank c.val = (fallbackOrder g c).val) ∧
    (∀ forbidden : Finset (Color g), 4 * forbidden.card ≤ D g →
      (Finset.filter (fun k : StringIndex g =>
        stringLength g ≤ 2 * (Finset.filter
          (fun a : Fin (stringLength g) => testString g k a ∈ forbidden)
          Finset.univ).card) Finset.univ).card < D g) ∧
  let constructedTiles (g : _root_.Nat) (π : _root_.Equiv (Word g) (Word g))
      (tileIn tileOut : Tiles g) : Prop :=
    ∃ (list left right : _root_.Nat → Word g → _root_.Nat)
      (color : _root_.Nat → Word g → Color g),
      (∀ i, list 0 i = 0 ∧ left 0 i = (π i).val ∧ right 0 i = i.val) ∧
      (∀ (j : _root_.Nat), j ≤ splitRounds → ∀ i,
        list j i < D g ^ j ∧ left j i < listLength g j ∧ right j i < listLength g j) ∧
      (∀ (j : _root_.Nat), j < splitRounds → ∀ i,
        let key (k : Word g) := scanKey g j (list j i) (left j k, right j k)
        let earlier (k : Word g) := list j k = list j i ∧ key k < key i
        let used (side : _root_.Nat → Word g → _root_.Nat) (c : Color g) :=
          (_root_.Finset.filter (fun k : Word g =>
            earlier k ∧ side j k / blockSize g = side j i / blockSize g ∧ color j k = c)
            _root_.Finset.univ).card
        let free (c : Color g) := used left c < allotment g ∧ used right c < allotment g
        let which := ((left j i % (D g ^ 2)) * (D g ^ 2) + right j i % (D g ^ 2))
        (∃ k : StringIndex g, k.val = which ∧
          ((∃ a : _root_.Fin (stringLength g),
            color j i = testString g k a ∧ free (color j i) ∧
              ∀ b : _root_.Fin (stringLength g), b < a → ¬ free (testString g k b)) ∨
          ((∀ a : _root_.Fin (stringLength g), ¬ free (testString g k a)) ∧
            free (color j i) ∧
              ∀ c : Color g, fallbackOrder g c < fallbackOrder g (color j i) → ¬ free c))) ∧
        list (j + 1) i = list j i * D g + (color j i).val ∧
        left (j + 1) i = left j i / blockSize g * allotment g + used left (color j i) ∧
        right (j + 1) i = right j i / blockSize g * allotment g + used right (color j i)) ∧
      ∀ (s : Stage) i,
        let j := depth s
        let leftGroup := groupOf g j (list j i) (left j i)
        let rightGroup := groupOf g j (list j i) (right j i)
        let packed (side : _root_.Nat → Word g → _root_.Nat) :=
          (color j i).val * allotment g + side (j + 1) i % allotment g
        if s.val < splitRounds then
          positionCode (tileIn s i) = (leftGroup, localOf g j (left j i)) ∧
          positionCode (tileOut s i) = (leftGroup, packed left)
        else if s.val = splitRounds then
          positionCode (tileIn s i) = (leftGroup, localOf g j (left j i)) ∧
          positionCode (tileOut s i) = (rightGroup, localOf g j (right j i))
        else
          positionCode (tileIn s i) = (rightGroup, packed right) ∧
          positionCode (tileOut s i) = (rightGroup, localOf g j (right j i))
  ∃ (δ : Real) (joinDegree C_W : Nat)
    (joinsAtSize : (g : Nat) → (s : Stage) → Finset (Position g s × Position g s)),
    0 < δ ∧ 4*(H₀ : Real)*δ*(C_W : Real) < T₀^2/8 ∧
    (∀ s, groupCount g s * groupLength g s ≤ C_W * size g) ∧
    (∀ s, (joins s.val).Nodup ∧ ∀ e ∈ joins s.val,
      ∃ a b : Position g s, e = (positionCode a,positionCode b)) ∧
    (∀ s (a b : Position g s), (a,b) ∈ joinsAtSize g s → a.1 = b.1) ∧
    (∀ s (a : Position g s),
      (Finset.filter (fun e => e.1 = a) (joinsAtSize g s)).card ≤ joinDegree ∧
      (Finset.filter (fun e => e.2 = a) (joinsAtSize g s)).card ≤ joinDegree) ∧
    (∀ (s : Stage) (a : Fin (groupCount g s))
      (B C : Finset (Fin (groupLength g s))),
      δ*(groupLength g s : Real) ≤ (B.card : Real) →
      δ*(groupLength g s : Real) ≤ (C.card : Real) →
      ∃ i ∈ B, ∃ j ∈ C, ((a,i),(a,j)) ∈ joinsAtSize g s) ∧
    (∀ s (a b : Position g s), (a,b) ∈ joinsAtSize g s ↔
      (positionCode a,positionCode b) ∈ joins s.val) ∧
  let Signed (g : _root_.Nat) := Stage × Word g × _root_.Bool
  let Demand (g : _root_.Nat) := _root_.Sum (Word g) (Signed g)
  let ArrayAt (g : _root_.Nat) := Demand g → _root_.Real
  let ProbesAt (g : _root_.Nat) :=
    (s : Stage) → _root_.Finset (Position g s × Position g s)
  let isProbeMatching (g : _root_.Nat) (probes : ProbesAt g) : Prop :=
    (∀ s a b, (a, b) ∈ probes s → a.1 = b.1) ∧
    (∀ (s : Stage) (a : Position g s),
      (_root_.Finset.filter (fun e => e.1 = a) (probes s)).card ≤ 1 ∧
      (_root_.Finset.filter (fun e => e.2 = a) (probes s)).card ≤ 1)
  let Layout (g : _root_.Nat) := Tiles g × Tiles g × ProbesAt g
  let Column (g : _root_.Nat) :=
    _root_.Sum (_root_.Sigma (fun s : Stage => _root_.Bool × Position g s))
      (_root_.Bool × Word g)
  let inside {g : _root_.Nat} (s : Stage) (out : _root_.Bool) (p : Position g s) :
      Column g := _root_.Sum.inl ⟨s, out, p⟩
  let outside {g : _root_.Nat} (out : _root_.Bool) (i : Word g) : Column g :=
    _root_.Sum.inr (out, i)
  let input {g : _root_.Nat} (layout : Layout g) (s : Stage) (i : Word g) :=
    inside s false (layout.1 s i)
  let output {g : _root_.Nat} (layout : Layout g) (s : Stage) (i : Word g) :=
    inside s true (layout.2.1 s i)
  let Level := _root_.Option _root_.Bool
  let Point (g : _root_.Nat) := Column g × Level
  let center {g : _root_.Nat} (col : Column g) : Point g :=
    (col, _root_.Option.none)
  let outer {g : _root_.Nat} (col : Column g) (plus : _root_.Bool) : Point g :=
    (col, _root_.Option.some plus)
  let fixedLink {g : _root_.Nat} (a b : Column g) : Prop :=
    (∃ (s : Hop) (p : Position g (_root_.Fin.castSucc s))
        (q : Position g (_root_.Fin.succ s)), atHop g s p q ∧
      a = inside (_root_.Fin.castSucc s) true p ∧
      b = inside (_root_.Fin.succ s) false q) ∨
    (∃ (i : Word g) (p : Position g 0),
      positionCode p = (groupOf g 0 0 i.val, localOf g 0 i.val) ∧
      a = outside false i ∧ b = inside 0 false p) ∨
    (∃ (i : Word g) (p : Position g (_root_.Fin.last hops)),
      positionCode p = (groupOf g 0 0 i.val, localOf g 0 i.val) ∧
      a = inside (_root_.Fin.last hops) true p ∧ b = outside true i) ∨
    (∃ s p q, (p, q) ∈ joinsAtSize g s ∧ a = inside s true p ∧ b = inside s false q)
  let tileLink {g : _root_.Nat} (layout : Layout g) (a b : Column g) : Prop :=
    ∃ s i, a = input layout s i ∧ b = output layout s i
  let probeLink {g : _root_.Nat} (layout : Layout g) (a b : Column g) : Prop :=
    ∃ s p q, (p, q) ∈ layout.2.2 s ∧ a = inside s false p ∧ b = inside s true q
  let columnLink {g : _root_.Nat} (a b : Point g) : Prop :=
    ∃ col plus, a = center col ∧ b = outer col plus
  let atLevel {g : _root_.Nat} (link : Column g → Column g → Prop) (a b : Point g) : Prop :=
    a.2 = b.2 ∧ link a.1 b.1
  let inCore {g : _root_.Nat} (layout : Layout g) (a b : Point g) : Prop :=
    columnLink a b ∨ atLevel fixedLink a b ∨ atLevel (tileLink layout) a b
  let inBall {g : _root_.Nat} (layout : Layout g) (origin : Point g) : Point g → Prop :=
    _root_.Nat.rec (fun b => origin = b)
      (fun _ reached b => reached b ∨ ∃ a, reached a ∧ (inCore layout a b ∨ inCore layout b a))
      (4 * (N + H₀ + 2))
  let demandEndpoints {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (i : Demand g) : Point g × Point g :=
    match i with
    | _root_.Sum.inl word => (center (outside false (π word)), center (outside true word))
    | _root_.Sum.inr (s, word, plus) => (center (input layout s word), outer (output layout s word) plus)
  let signedDemand {g : _root_.Nat} (i : Demand g) : _root_.Bool :=
    match i with
    | _root_.Sum.inl _ => false
    | _root_.Sum.inr _ => true
  let LinkKind := _root_.Sum _root_.Bool _root_.Bool
  let columnKind : LinkKind := _root_.Sum.inl false
  let fixedKind : LinkKind := _root_.Sum.inl true
  let tileKind : LinkKind := _root_.Sum.inr false
  let probeKind : LinkKind := _root_.Sum.inr true
  let Kind := _root_.Sum _root_.Bool (_root_.Sum _root_.Unit LinkKind)
  let reserveKind : Kind := _root_.Sum.inr (_root_.Sum.inl ())
  let isSupply {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (a b : Point g) (kind : Kind) : Prop :=
    match kind with
    | _root_.Sum.inl signed =>
      ∃ i : Demand g, signedDemand i = signed ∧ demandEndpoints π layout i = (a, b)
    | _root_.Sum.inr (_root_.Sum.inl _) =>
      ∃ col, a = outer col false ∧ b = outer col true
    | _root_.Sum.inr (_root_.Sum.inr link) =>
      (link = columnKind ∧ columnLink a b) ∨
      (link = fixedKind ∧ atLevel fixedLink a b) ∨
      (link = tileKind ∧ atLevel (tileLink layout) a b) ∨
      (link = probeKind ∧ a.2 = _root_.Option.none ∧ b.2 = _root_.Option.none ∧
        probeLink layout a.1 b.1)
  let corePath {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g)) (layout : Layout g) (i : Demand g) : _root_.List (Point g × Point g) :=
    match i with
    | _root_.Sum.inl j =>
      (center (outside false (π j)), center (input layout 0 j)) ::
        _root_.List.flatMap (fun s : Stage =>
          let tile : Point g × Point g := (center (input layout s j), center (output layout s j))
          if hs : s.val < hops then
            [tile, (tile.2, center (input layout (_root_.Fin.succ (⟨s.val, hs⟩ : Hop)) j))]
          else [tile, (tile.2, center (outside true j))]) (_root_.List.ofFn (fun s : Stage => s))
    | _root_.Sum.inr (s, j, sign) =>
      [(center (input layout s j), center (output layout s j)),
        (center (output layout s j), outer (output layout s j) sign)]
  let followsCore {g : _root_.Nat} (layout : Layout g) (target : Point g) :
      _root_.List (Point g × Point g) → Point g → Prop :=
    _root_.List.rec (fun p => p = target) (fun e _ rest p =>
      e.1 = p ∧ inCore layout e.1 e.2 ∧ rest e.2)
  let pathLengthAt (M : _root_.Nat) {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g)) (layout : Layout g) (i : Demand g) : _root_.Nat :=
    _root_.List.sum (_root_.List.map
      (fun e => if columnLink e.1 e.2 then M else if atLevel (tileLink layout) e.1 e.2 then 1 else 0) (corePath π layout i))
  let ballDiscrepancy {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (M : _root_.Nat) (x : ArrayAt g) (origin : Point g) : _root_.Real :=
    _root_.InfSet.sInf { ε : _root_.Real | 0 ≤ ε ∧
      ∃ (S : SiteType) (m : _root_.MetricSpace S) (H : Values S) (place : Point g → S),
        letI : _root_.MetricSpace S := m
        let ball := inBall layout origin
        isModularSpace S m H ∧
        ∀ (a b : Point g) (kind : Kind), ball a → ball b → isSupply π layout a b kind →
          let distance := _root_.Dist.dist (place a) (place b)
          match kind with
          | _root_.Sum.inl signed =>
            ∀ i : Demand g, signedDemand i = signed → demandEndpoints π layout i = (a, b) →
              _root_.abs (distance - x i) ≤ ε
          | _root_.Sum.inr (_root_.Sum.inl _) => _root_.abs (distance - 2 * (M : _root_.Real)) ≤ ε
          | _root_.Sum.inr (_root_.Sum.inr link) =>
            distance ≤ (if link = columnKind then (M : _root_.Real)
              else if link = fixedKind then 0 else 1) + ε }
  let a (g : _root_.Nat) : ArrayAt g :=
    fun i => match i with
      | _root_.Sum.inl _ => (N : _root_.Real)
      | _root_.Sum.inr _ => (M : _root_.Real) + 1
  let inBox (g : _root_.Nat) (x : ArrayAt g) : Prop :=
    ∀ i, 0 ≤ x i ∧ x i ≤ a g i
  let c₀ := A.c0
  let inner (g : _root_.Nat) (x y : ArrayAt g) : _root_.Real :=
    _root_.Finset.sum _root_.Finset.univ (fun i => x i * y i) /
      (size g : _root_.Real)
  let signedExcess (g : _root_.Nat) (x : ArrayAt g) (i : Signed g) :=
    positivePart (x (_root_.Sum.inr i) - (M : _root_.Real))
  let f (g : _root_.Nat) (x : ArrayAt g) : _root_.Real :=
    (c₀ : _root_.Real) * inner g x x +
      (_root_.Finset.sum _root_.Finset.univ
        (fun i => (signedExcess g x i / T₀) ^ 2)) /
        ((W : _root_.Real) ^ 4 * (size g : _root_.Real) * (N : _root_.Real))
  let jBound (s : _root_.Rat) : _root_.Real :=
    ((W : _root_.Real) ^ 2)⁻¹ * _root_.Min.min ((s : _root_.Real)⁻¹) ((t ^ 8)⁻¹)
  let excess (g : _root_.Nat) (s : _root_.Rat) (x : ArrayAt g) : _root_.Real :=
    if s = 1 then
      _root_.Max.max (f g x - jBound s)
        (_root_.Finset.sum _root_.Finset.univ
          (fun i : Word g => x (_root_.Sum.inl i)) / (size g : _root_.Real) - 1)
    else f g x - jBound s
  let gradient (g : _root_.Nat) (x : ArrayAt g) : ArrayAt g :=
    fun i => 2 * (c₀ : _root_.Real) * x i +
      match i with
      | _root_.Sum.inl _ => 0
      | _root_.Sum.inr k =>
        2 * signedExcess g x k / ((W : _root_.Real) ^ 4 * (N : _root_.Real) * T₀ ^ 2)
  let noProbes (g : _root_.Nat) : ProbesAt g := fun _ => ∅
  let chooseFromRounded (g : _root_.Nat) (tileIn tileOut : Tiles g)
      (s : _root_.Rat) (r : ArrayAt g) (probes : ProbesAt g) : Prop :=
    isProbeMatching g probes ∧
    ∃ hH : 0 < H₀,
      ∀ stage : Stage,
        let Chain := _root_.Fin H₀ → Word g
        let qualifies (i : Word g) (sign : _root_.Bool) :=
          (1 : _root_.Real) / 4 ≤
            (s : _root_.Real) * (signedExcess g r (stage, i, sign) / T₀) ^ 2
        let marked (i : Word g) (sign : _root_.Bool) :=
          qualifies i sign ∧ (sign = false ∨ ¬ qualifies i false)
        let good (chain : Chain) : Prop :=
          _root_.Function.Injective chain ∧
          (∃ sign : _root_.Bool, ∀ k, marked (chain k) sign) ∧
          ∀ (k : _root_.Nat) (hk : k + 1 < H₀),
            (tileOut stage (chain ⟨k, _root_.Nat.lt_of_succ_lt hk⟩),
              tileIn stage (chain ⟨k + 1, hk⟩)) ∈ joinsAtSize g stage
        let first : _root_.Fin H₀ := ⟨0, hH⟩
        let last : _root_.Fin H₀ := ⟨H₀ - 1, _root_.Nat.sub_lt hH (_root_.Nat.zero_lt_succ 0)⟩
        ∃ chains : _root_.Finset Chain,
          (∀ c ∈ chains, good c) ∧
          (∀ c ∈ chains, ∀ c' ∈ chains, c ≠ c' → ∀ k l, c k ≠ c' l) ∧
          (∀ c : Chain, good c → ∃ c' ∈ chains, ∃ k l, c k = c' l) ∧
          ∀ e, e ∈ probes stage ↔
            ∃ c ∈ chains, e = (tileIn stage (c first), tileOut stage (c last))

  let coordinatePenalty : _root_.Real := ((W : _root_.Real) ^ 4 * (N : _root_.Real) * T₀ ^ 2)⁻¹
  let maximizer (g : _root_.Nat) (s : _root_.Real) (z : ArrayAt g) : ArrayAt g :=
    fun i =>
      let u :=
        match i with
        | _root_.Sum.inl _ => z i / (2 * s * (c₀ : _root_.Real))
        | _root_.Sum.inr _ =>
          if z i ≤ 2 * s * (c₀ : _root_.Real) * (M : _root_.Real) then
            z i / (2 * s * (c₀ : _root_.Real))
          else
            (z i + 2 * s * coordinatePenalty * (M : _root_.Real)) /
              (2 * s * ((c₀ : _root_.Real) + coordinatePenalty))
      _root_.Max.max 0 (_root_.Min.min (a g i) u)
  ∃ (vertexBound pointBound : Nat), 0 < vertexBound ∧ 0 < pointBound ∧
  let Format :=
    Σ sites : _root_.Finset (_root_.Fin vertexBound),
      _root_.Finset (↥sites × ↥sites × Kind)
  let Site (k : Format) := ↥k.1
  let Pair (k : Format) := Site k × Site k
  let Supply (k : Format) := ↥k.2
  let endpoints (k : Format) (e : Supply k) : Pair k := (e.val.1, e.val.2.1)
  let kindOf (k : Format) (e : Supply k) : Kind := e.val.2.2
  let isDemand (kind : Kind) : Prop :=
    match kind with
    | _root_.Sum.inl _ => _root_.True
    | _root_.Sum.inr _ => _root_.False
  let InternalDemand (k : Format) := {e : Supply k // isDemand (kindOf k e)}
  let Profile (k : Format) := InternalDemand k → _root_.Real
  let profileInBox (k : Format) (x : Profile k) : Prop :=
    ∀ e, 0 ≤ x e ∧ x e ≤
      if kindOf k e.val = _root_.Sum.inl true then (M : _root_.Real) + 1 else (N : _root_.Real)
  let edgeCap (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if h : isDemand (kindOf k e) then x ⟨e, h⟩
    else if kindOf k e = reserveKind then 2 * (M : _root_.Real)
    else if kindOf k e = _root_.Sum.inr (_root_.Sum.inr columnKind) then (M : _root_.Real)
    else if kindOf k e = _root_.Sum.inr (_root_.Sum.inr fixedKind) then 0
    else 1
  let selected (k : Format) (x : Profile k) : _root_.Finset (Supply k) :=
    _root_.Finset.filter (fun e =>
      (isDemand (kindOf k e) ∧ 0 < edgeCap k x e) ∨ kindOf k e = reserveKind)
      _root_.Finset.univ
  let hasExactTarget (k : Format) (e : Supply k) : Prop :=
    isDemand (kindOf k e) ∨ kindOf k e = reserveKind
  let feasible (k : Format) (x : Profile k) (tolerance : _root_.Real) : Prop :=
    ∃ d : Pair k → _root_.Real,
      (d = (fun _ => 0) ∨
        (2 ≤ k.1.card ∧
          ∃ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F ∧
            ∃ scale : _root_.Real, 0 < scale ∧
              ∀ p, d p = scale * wireDistance F p)) ∧
      ∀ e : Supply k, if hasExactTarget k e then
        _root_.abs (d (endpoints k e) - edgeCap k x e) ≤ tolerance
      else d (endpoints k e) ≤ edgeCap k x e + tolerance
  let profileDiscrepancy (k : Format) (x : Profile k) : _root_.Real :=
    _root_.InfSet.sInf { t : _root_.Real | 0 ≤ t ∧ feasible k x t }
  let sumCap (k : Format) (s : _root_.Finset (Supply k)) (x : Profile k) :=
    _root_.Finset.sum s (edgeCap k x)
  let returnedDemandLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if isDemand (kindOf k e) then edgeCap k x e else 0
  let installedLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if isDemand (kindOf k e) then 0
    else if kindOf k e = reserveKind then (M : _root_.Real) + (M : _root_.Real)
    else edgeCap k x e
  let chargedLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    returnedDemandLength k x e + installedLength k x e
  let Reserve (k : Format) := {e : Supply k // kindOf k e = reserveKind}
  let ReserveRoutes (k : Format) := Reserve k → Site k × Supply k × Supply k
  let routesThroughCenter (k : Format) (route : ReserveRoutes k) : Prop :=
    ∀ e : Reserve k,
      let (mid, first, second) := route e
      kindOf k first = _root_.Sum.inr (_root_.Sum.inr columnKind) ∧
      kindOf k second = _root_.Sum.inr (_root_.Sum.inr columnKind) ∧
      endpoints k first = (mid, (endpoints k e.val).1) ∧
      endpoints k second = (mid, (endpoints k e.val).2)
  let routedLength (k : Format) (route : ReserveRoutes k) (x : Profile k)
      (e : Supply k) : _root_.Real :=
    if h : kindOf k e = reserveKind then
      let (_, first, second) := route ⟨e, h⟩
      chargedLength k x first + chargedLength k x second
    else chargedLength k x e
  let alternativeBits (k : Format) (l : Supply k → _root_.Rat)
      (L : _root_.Rat) (q : _root_.Nat) (e : Supply k) : _root_.Nat :=
    _root_.Nat.floor ((q : _root_.Rat) * L / l e)
  let separates (k : Format) (x : Profile k) (l : Supply k → _root_.Rat)
      (L : _root_.Rat) : Prop :=
    let s := selected k x
    0 < L ∧ (L : _root_.Real) < sumCap k s x ∧
    (∀ e, 0 < l e ∧ edgeCap k x e < (l e : _root_.Real)) ∧
    (∀ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F →
      ∃ e : Supply k,
        _root_.Finset.sum s (fun i => wireDistance F (endpoints k i)) <
          (L : _root_.Real) * (wireDistance F (endpoints k e) / (l e : _root_.Real)))
  let roundedComparison (k : Format) (s : _root_.Finset (Supply k))
      (l : Supply k → _root_.Rat) (L : _root_.Rat) (q : _root_.Nat) : Prop :=
    let demandProduct := _root_.List.foldl
      (fun U e => tensorProduct U (wire (endpoints k e)))
      (one (Site k)) (_root_.Finset.toList s)
    let X := tensorPower demandProduct q
    let Y (e : Supply k) := tensorPower (wire (endpoints k e)) (alternativeBits k l L q e)
    ∀ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F →
      ∃ e : Supply k, F (tensorClass (Site k) X) < F (tensorClass (Site k) (Y e))
  let saving (k : Format) (s : _root_.Finset (Supply k))
      (l : Supply k → _root_.Rat) (L : _root_.Rat) (q : _root_.Nat)
      (x : Profile k) (e : Supply k) : _root_.Real :=
    (q : _root_.Real) * sumCap k s x -
      (alternativeBits k l L q e : _root_.Real) * chargedLength k x e
  let near (k : Format) (x y : Profile k) (r : _root_.Real) : Prop :=
    ∀ i, _root_.abs (x i - y i) < r
  let Histogram (k : Format) :=
    (Supply k → _root_.Nat) × (Supply k → _root_.Nat) × _root_.Int ×
      (Supply k → _root_.Nat) × (Supply k → _root_.Nat) ×
      (_root_.List _root_.Nat × _root_.List _root_.Nat × _root_.List _root_.Nat)
  let ChoiceCounts := _root_.Nat × _root_.Nat × _root_.Nat
  let BlockChoice (counts : ChoiceCounts) :=
    _root_.Sum (_root_.Fin counts.1) (_root_.Sum (_root_.Fin counts.2.1) (_root_.Fin counts.2.2))
  let BlockCharge (k : Format) :=
    (Supply k → _root_.Nat) × (Supply k → _root_.Nat) × _root_.Int ×
      (Supply k → _root_.Nat) × (Supply k → _root_.Nat)
  let BlockAccounting (k : Format) := Σ counts : ChoiceCounts, BlockChoice counts → BlockCharge k
  let wireBundle (k : Format) (widths : Supply k → _root_.Nat) : Tensor (Site k) :=
    _root_.List.foldl
      (fun U e => tensorProduct U (tensorPower (wire (endpoints k e)) (widths e)))
      (one (Site k)) (_root_.Finset.toList (_root_.Finset.univ : _root_.Finset (Supply k)))
  let targetBundle (k : Format) (s : _root_.Finset (Supply k)) (b : _root_.Nat) :=
    wireBundle k (fun e => if e ∈ s then b else 0)
  let ordinarySupply (k : Format) (account : BlockAccounting k) (j : _root_.Fin account.1.1) :=
    wireBundle k (account.2 (_root_.Sum.inl j)).1
  let BlockTerms (k : Format) (s : _root_.Finset (Supply k)) (b : _root_.Nat)
      (account : BlockAccounting k) :=
    let X := targetBundle k s b
    ((j : _root_.Fin account.1.1) → (i : Site k) →
      _root_.Matrix (_root_.Fin (X.1 i))
        (_root_.Fin ((ordinarySupply k account j).1 i)) _root_.Rat) ×
    (_root_.Fin account.1.2.1 → (i : Site k) → _root_.Fin (X.1 i) → _root_.Rat) ×
    (_root_.Fin account.1.2.2 → (i : Site k) → _root_.Fin (X.1 i) → _root_.Rat)
  let signedEntry (x : _root_.Rat) : Prop := x = 0 ∨ x = 1 ∨ x = -1
  let realizesBlock (k : Format) (s : _root_.Finset (Supply k))
      (b cL cH : _root_.Nat) (account : BlockAccounting k)
      (terms : BlockTerms k s b account) : Prop :=
    let X := targetBundle k s b
    let scalar (c : BlockChoice account.1) : _root_.Rat :=
      (2 : _root_.Rat) ^ (account.2 c).2.2.1
    let Z (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.1 =>
        scalar (_root_.Sum.inl j) * applyMaps (ordinarySupply k account j).2 (terms.1 j) y)
    let G (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.2.1 =>
        scalar (_root_.Sum.inr (_root_.Sum.inl j)) *
          _root_.Finset.prod _root_.Finset.univ (fun i : Site k => terms.2.1 j i (y i)))
    let L (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.2.2 =>
        scalar (_root_.Sum.inr (_root_.Sum.inr j)) *
          _root_.Finset.prod _root_.Finset.univ (fun i : Site k => terms.2.2 j i (y i)))
    (∀ j i row col, signedEntry (terms.1 j i row col)) ∧
    (∀ j i row, signedEntry (terms.2.1 j i row)) ∧
    (∀ j i row, signedEntry (terms.2.2 j i row)) ∧
    ∀ y : Coordinates X.1,
      X.2 y = Z y + G y + L y ∧
      (∃ z : _root_.Int, G y = (2 : _root_.Rat) ^ (cH * b) * (z : _root_.Rat)) ∧
      _root_.abs (L y) ≤ ((2 : _root_.Rat) ^ (cL * b))⁻¹
  let recordsOf (k : Format) (account : BlockAccounting k) (n : _root_.Nat) :
      _root_.Set (Histogram k) :=
    let Choice := BlockChoice account.1
    { record : Histogram k | ∃ ordered : _root_.Fin n → Choice,
      let count (c : Choice) :=
        (_root_.Finset.filter (fun i => ordered i = c) _root_.Finset.univ).card
      let total (width : BlockCharge k → Supply k → _root_.Nat) (e : Supply k) :=
        _root_.Finset.sum _root_.Finset.univ (fun a : Choice => count a * width (account.2 a) e)
      let scalar := _root_.Finset.sum _root_.Finset.univ
        (fun a : Choice => (count a : _root_.Int) * (account.2 a).2.2.1)
      record = (total (fun a => a.1), total (fun a => a.2.1), scalar,
        total (fun a => a.2.2.2.1), total (fun a => a.2.2.2.2),
        (_root_.List.ofFn (fun j : _root_.Fin account.1.1 => count (_root_.Sum.inl j)),
          _root_.List.ofFn (fun j : _root_.Fin account.1.2.1 => count (_root_.Sum.inr (_root_.Sum.inl j))),
          _root_.List.ofFn (fun j : _root_.Fin account.1.2.2 => count (_root_.Sum.inr (_root_.Sum.inr j))))) }
  let isCoreKind (kind : Kind) : Prop :=
    kind = _root_.Sum.inr (_root_.Sum.inr columnKind) ∨
    kind = _root_.Sum.inr (_root_.Sum.inr fixedKind) ∨
    kind = _root_.Sum.inr (_root_.Sum.inr tileKind)
  let isCoreTree (k : Format) (root : Site k) (parent : Site k → Site k)
      (depth : Site k → _root_.Nat) (edge : Site k → Supply k) : Prop :=
    depth root = 0 ∧
    ∀ i, i ≠ root → depth (parent i) < depth i ∧
      isCoreKind (kindOf k (edge i)) ∧
      (endpoints k (edge i) = (i, parent i) ∨ endpoints k (edge i) = (parent i, i))
  let accountsForBlock
      (k : Format) (seed : Profile k) (radius : _root_.Real)
      (l : Supply k → _root_.Rat) (L : _root_.Rat)
      (q m b margin cL cH : _root_.Nat)
      (ρ minSaving correctionCost : _root_.Real)
      (account : BlockAccounting k)
      (terms : BlockTerms k (selected k seed) b account) : Prop :=
    let s := selected k seed
    realizesBlock k s b cL cH account terms ∧
    let ordinaryCount := account.1.1
    let highCount := account.1.2.1
    let lowCount := account.1.2.2
    let low : _root_.Int := -((cL : _root_.Int) * (b : _root_.Int))
    let high : _root_.Int := (cH : _root_.Int) * (b : _root_.Int)
    let slack : _root_.Int := (margin : _root_.Int) * (m : _root_.Int)
    ∃ (ordinaryCode highCode lowCode : _root_.Nat)
      (route : ReserveRoutes k)
      (root : Site k) (parent : Site k → Site k) (depth : Site k → _root_.Nat)
      (edge : Site k → Supply k),
      routesThroughCenter k route ∧
      (∀ x : Profile k, ∀ e : Supply k, routedLength k route x e = chargedLength k x e) ∧
      isCoreTree k root parent depth edge ∧
      let treeEdges := _root_.Finset.filter (fun i : Site k => i ≠ root) _root_.Finset.univ
      let treeLength := _root_.Finset.sum treeEdges
        (fun i => chargedLength k seed (edge i))
      (ordinaryCount : _root_.Real) ≤ _root_.Real.rpow 2 (ρ * (b : _root_.Real)) ∧
      0 < ordinaryCount + highCount + lowCount ∧
      ordinaryCount ≤ 2 ^ ordinaryCode ∧
      (ordinaryCode : _root_.Real) ≤ ρ * (b : _root_.Real) + 1 ∧
      highCount ≤ 2 ^ (margin * m) ∧ lowCount ≤ 2 ^ (margin * m) ∧
      highCount ≤ 2 ^ highCode ∧ highCode ≤ margin * m ∧
      lowCount ≤ 2 ^ lowCode ∧ lowCode ≤ margin * m ∧
      treeLength * ((ordinaryCode : _root_.Real) + 2) <
        minSaving * (b : _root_.Real) * (s.card : _root_.Real) / 2 ∧
      treeLength * (highCode : _root_.Real) ≤ correctionCost * (b : _root_.Real) ∧
      treeLength * (lowCode : _root_.Real) ≤ correctionCost * (b : _root_.Real) ∧
      let Ordinary := _root_.Fin ordinaryCount
      let High := _root_.Fin highCount
      let Low := _root_.Fin lowCount
      let Choice := BlockChoice account.1
      ∃ choices : Ordinary → _root_.List (Supply k),
      let ordinaryWidth (j : Ordinary) (e : Supply k) :=
        _root_.List.count e (choices j) * alternativeBits k l L q e
      ∃ (exponent : Choice → _root_.Int),
        (∀ j : Ordinary,
          (choices j).length ≤ m ∧
          low - slack ≤ exponent (_root_.Sum.inl j) ∧ exponent (_root_.Sum.inl j) < high) ∧
        (∀ j : High,
          high ≤ exponent (_root_.Sum.inr (_root_.Sum.inl j)) ∧
          exponent (_root_.Sum.inr (_root_.Sum.inl j)) ≤ high + slack) ∧
        (∀ j : Low,
          low - slack ≤ exponent (_root_.Sum.inr (_root_.Sum.inr j)) ∧
          exponent (_root_.Sum.inr (_root_.Sum.inr j)) ≤ low) ∧
        let supplyWidth (a : Choice) (e : Supply k) : _root_.Nat :=
          match a with
          | _root_.Sum.inl j => ordinaryWidth j e
          | _root_.Sum.inr _ => 0
        let copiesOn (e : Supply k) := (_root_.Finset.filter (fun i => edge i = e) treeEdges).card
        ∀ choice : Choice,
          let (shared, hi, lo) :=
            match choice with
            | _root_.Sum.inl _ => (2 + ordinaryCode, 0, 0)
            | _root_.Sum.inr (_root_.Sum.inl _) => (2, highCode, 0)
            | _root_.Sum.inr (_root_.Sum.inr _) => (2, 0, lowCode)
          account.2 choice = (supplyWidth choice, (fun e => copiesOn e * shared),
            exponent choice, (fun e => copiesOn e * hi), (fun e => copiesOn e * lo)) ∧
          ∀ x : Profile k, profileInBox k x → near k x seed radius →
            (minSaving / 2) * (b * s.card : _root_.Nat) ≤
              (b : _root_.Real) * sumCap k s x -
                _root_.Finset.sum _root_.Finset.univ
                  (fun e => (supplyWidth choice e : _root_.Real) * routedLength k route x e) -
                treeLength * (shared : _root_.Real)
  ∃ (π : Equiv (Word g) (Word g)) (tileIn tileOut : Tiles g)
      (probeSets : List (ProbesAt g)) (x : ArrayAt g)
      (ts : List Tile),
    I.addresses = List.ofFn (fun i : Word g => (π i).val) ∧
    constructedTiles g π tileIn tileOut ∧
    tiles S scan I = some ts ∧
    (∀ st i, ⟨st.val,i.val,positionCode (tileIn st i),positionCode (tileOut st i)⟩ ∈ ts) ∧
    ts.length = size g * N ∧
    probeLists.length = probeSets.length ∧
    (∀ (p : Nat → List (Pos × Pos)), p ∈ probeLists →
      ∀ s : Stage, (p s.val).Nodup ∧ ∀ e ∈ p s.val,
        ∃ a b : Position g s, e = (positionCode a,positionCode b)) ∧
    (∀ (k : Nat) (pr : ProbesAt g), probeSets[k]? = some pr → isProbeMatching g pr ∧
      ∀ st (a b : Position g st), (a,b) ∈ pr st ↔
        ∃ p : Nat → List (Pos × Pos), probeLists[k]? = some p ∧ (positionCode a,positionCode b) ∈ p st.val) ∧
    let demandCode : Demand g → Nat := fun i =>
      match i with
      | .inl j => j.val
      | .inr (st,j,sg) => size g + 2*(st.val*size g+j.val)+(if sg then 1 else 0)
    (∀ i, x i = ((entry.rounded[demandCode i]?.getD 0 : Rat) : Real)) ∧
    let y := maximizer g (sParam : Real) (fun i => (valueAt v.z (demandCode i) : Real)/(A.width : Real))
    (∀ i, x i = (Int.floor ((g : Real)^2 * y i + 1/2) : Real)/(g : Real)^2) ∧
    inBox g x ∧
    ∃ pr : ProbesAt g,
      (if entry.probe = 0 then pr = noProbes g else probeSets[entry.probe-1]? = some pr) ∧
      let layout : Layout g := (tileIn,tileOut,pr)
      (∀ i, let e := demandEndpoints π layout i
         followsCore layout e.2 (corePath π layout i) e.1 ∧ (pathLengthAt M π layout i : Real) = a g i) ∧
      |(entry.discrepancy : Real) - (Finset.univ.sum (fun o => ballDiscrepancy π layout M x o) / (size g : Real))| ≤
          (A.tolerance : Real)/16 ∧
      (entry.probe = 0 ∧ entry.discrepancy ≤ A.tolerance/2 ∧ excess g sParam x > 3/8 →
        ∃ q, probeSets[entry.purchase]? = some q ∧ chooseFromRounded g tileIn tileOut sParam x q) ∧
      entry.rounded = roundedMax A sParam v ∧
      ∃ (Q : Nat), 0 < Q ∧
  let Grid := _root_.Fin (Q * _root_.Nat.max N (M + 1) + 1)
  let grid (x : _root_.Real) : Grid :=
    _root_.Fin.ofNat _ (_root_.Nat.floor ((Q : _root_.Real) * x))
        ∃ (table : (k : Format) → (InternalDemand k → Grid) → Rat)
          (format : Point g → Format)
          (label : (o : Point g) → Equiv (Site (format o)) {u : Point g // inBall layout o u})
          (demandAt : (o : Point g) → InternalDemand (format o) → Demand g)
          (reserveAt : (o : Point g) → Reserve (format o) → Column g),
        let profile (o : Point g) : Profile (format o) := fun e => x (demandAt o e)
        let estimate (o : Point g) : Rat := table (format o) (fun e => grid (profile o e))
        let localTolerance : Real := (A.tolerance : Real) / (16 * (pointBound : Real))
        (Fintype.card (Point g) ≤ pointBound * size g) ∧
        (∀ o,
          let k := format o
          (∀ (u v : Site k) (kind : Kind), (u,v,kind) ∈ k.2 ↔
            isSupply π layout (label o u).val (label o v).val kind) ∧
          (∀ e : InternalDemand k,
            let (u,v) := endpoints k e.val
            let i := demandAt o e
            kindOf k e.val = .inl (signedDemand i) ∧
            demandEndpoints π layout i = ((label o u).val,(label o v).val)) ∧
          (∀ e : Reserve k, let (u,v) := endpoints k e.val
            (label o u).val = outer (reserveAt o e) false ∧
            (label o v).val = outer (reserveAt o e) true) ∧
          (∀ y : Profile k, profileInBox k y →
            |(table k (fun e => grid (y e)) : Real) - profileDiscrepancy k y| ≤ localTolerance) ∧
          profileDiscrepancy k (profile o) = ballDiscrepancy π layout M x o) ∧
        entry.discrepancy = (Finset.univ.sum estimate) / (size g : Rat) ∧
        (entry.discrepancy > A.tolerance/2 →
          ∃ (minimumDistance minimumSaving correctionCost β ρ : Real)
            (menuSize : Format → Nat)
            (seed : (k : Format) → Fin (menuSize k) → Profile k)
            (radius : (k : Format) → Fin (menuSize k) → Real)
            (lengths : (k : Format) → Fin (menuSize k) → Supply k → Rat)
            (budget : (k : Format) → Fin (menuSize k) → Rat)
            (power margin : (k : Format) → Fin (menuSize k) → Nat)
            (commonMultiple b cL cH : Nat),
            0 < minimumDistance ∧ 0 < minimumSaving ∧ 0 ≤ correctionCost ∧
            0 < α ∧ 0 < β ∧ 0 < ρ ∧ ρ ≤ 1 ∧
            0 < commonMultiple ∧ 0 < b ∧ 0 < cL ∧ 0 < cH ∧ commonMultiple ∣ b ∧
  let menuEntry (k : Format) (j : _root_.Fin (menuSize k)) :=
    let picked := selected k (seed k j)
    profileInBox k (seed k j) ∧ ¬ feasible k (seed k j) 0 ∧ picked.Nonempty ∧
    0 < radius k j ∧ 0 < power k j ∧ power k j ∣ commonMultiple ∧
    separates k (seed k j) (lengths k j) (budget k j) ∧
    roundedComparison k picked (lengths k j) (budget k j) (power k j) ∧
    ∀ x : Profile k, profileInBox k x → near k x (seed k j) (radius k j) →
      (∀ e ∈ picked, minimumDistance ≤ edgeCap k x e) ∧
      ∀ e : Supply k,
        minimumSaving * ((power k j : _root_.Real) * (picked.card : _root_.Real)) ≤
          saving k picked (lengths k j) (budget k j) (power k j) x e

        let Records (block : Nat) :=
          (k : Format) → (j : Fin (menuSize k)) →
            Σ account : BlockAccounting k, BlockTerms k (selected k (seed k j)) block account
        ∃ (records : Records b),
        let blockCount := Nat.floor (α * (A.width : Real)/(b : Real))
        let widthUsed := blockCount * b
        0 < blockCount ∧
        ∃ (batch : Finset (Point g)) (choice : (o : ↥batch) → Fin (menuSize (format o.val)))
          (hist : (o : ↥batch) → Histogram (format o.val)),
        β * (size g : Real) ≤ (batch.card : Real) ∧
        (∀ o o' : ↥batch, o ≠ o' → ∀ u : Point g,
          inBall layout o.val u → ¬ inBall layout o'.val u) ∧
        (∀ o : ↥batch,
          let k := format o.val
          let j := choice o
          let template := records k j
          2 * localTolerance < (estimate o.val : Real) ∧
          menuEntry k j ∧
          near k (profile o.val) (seed k j) (radius k j / 2) ∧
          near k (fun e => y (demandAt o.val e)) (seed k j) (radius k j) ∧
          (∃ repetitions : Nat, 0 < repetitions ∧ b = power k j * repetitions ∧
            accountsForBlock k (seed k j) (radius k j) (lengths k j) (budget k j)
              (power k j) repetitions b (margin k j) cL cH ρ minimumSaving correctionCost template.1 template.2) ∧
          hist o ∈ recordsOf k template.1 blockCount) ∧
        let colCode : Column g → ColumnCode := fun c =>
          match c with
          | .inl ⟨st,out,p⟩ => ins st.val out (positionCode p)
          | .inr (out,i) => ext out i.val
        let ptCode (p : Point g) : PointCode := (colCode p.1,p.2)
        let channelCodeAt (u v : Point g) (kind : LinkKind) :=
          channelCode (points S) (ptCode u,ptCode v,kind)
        let routeOn (o : Point g) (e : Supply (format o)) (c : C) : Nat :=
          let k := format o
          let u := (label o (endpoints k e).1).val
          let v := (label o (endpoints k e).2).val
          match kindOf k e with
          | .inl _ => 0
          | .inr (.inl _) =>
            if c = channelCodeAt (center u.1) u columnKind ∨ c = channelCodeAt (center u.1) v columnKind then 1 else 0
          | .inr (.inr kind) => if c = channelCodeAt u v kind then 1 else 0
        let demandVec (f : Demand g → Nat) := (List.range A.caps.length).map fun j =>
          Finset.univ.sum (fun i : Demand g => if demandCode i = j then f i else 0)
        let reserveVec (f : Column g → Nat) := (List.range A.initialReserve.length).map fun j =>
          Finset.univ.sum (fun col : Column g => if (columns S).idxOf (colCode col) = j then f col else 0)
        let removed (i : Demand g) :=
          Finset.univ.sum (fun o : ↥batch => widthUsed *
            (Finset.filter (fun e : InternalDemand (format o.val) =>
              e.val ∈ selected (format o.val) (seed (format o.val) (choice o)) ∧ demandAt o.val e = i) Finset.univ).card)
        let debited (col : Column g) :=
          Finset.univ.sum (fun o : ↥batch => widthUsed *
            (Finset.filter (fun e : Reserve (format o.val) =>
              e.val ∈ selected (format o.val) (seed (format o.val) (choice o)) ∧ reserveAt o.val e = col) Finset.univ).card)
        let term (o : ↥batch) (charge : BlockCharge (format o.val)) : Vec × Vec × Vec × Vec × Int :=
          let k := format o.val
          let ret := demandVec (fun i => Finset.univ.sum (fun e : InternalDemand k =>
            if demandAt o.val e = i then charge.1 e.val else 0))
          let send (width : Supply k → Nat) := A.channels.map fun c =>
            Finset.univ.sum (fun e => width e * routeOn o.val e c)
          (ret,send (fun e => charge.1 e + charge.2.1 e),send charge.2.2.2.1,
            send charge.2.2.2.2,charge.2.2.1)
        let counts (o : ↥batch) : Vec := (hist o).2.2.2.2.2.1 ++
          (hist o).2.2.2.2.2.2.1 ++ (hist o).2.2.2.2.2.2.2
        let ballTerms (o : ↥batch) :=
          let acc := (records (format o.val) (choice o)).1
          (List.ofFn (fun j : Fin acc.1.1 => term o (acc.2 (.inl j)))) ++
          (List.ofFn (fun j : Fin acc.1.2.1 => term o (acc.2 (.inr (.inl j))))) ++
          (List.ofFn (fun j : Fin acc.1.2.2 => term o (acc.2 (.inr (.inr j)))))
        ∃ (menu : Menu) (ballOrder : List ↥batch),
          ballOrder.Nodup ∧ (∀ o : ↥batch, o ∈ ballOrder) ∧
          A.menus[entry.menu]? = some menu ∧
          menu.removed = demandVec removed ∧ menu.debited = reserveVec debited ∧
          menu.multiplicity = batch.card * blockCount ∧
          -- Match the exact traffic and scalar fields. Corrected code widths
          -- still need a separate source bridge; do not pretend zero is correct.
          menu.terms.map (fun t => (t.returned,t.sent,t.high,t.low,t.exponent)) =
            ballOrder.flatMap ballTerms ∧
          I.histograms[v.nextHist]? = some (ballOrder.flatMap counts))


#print axioms registeredGeometry


-- Literal schedule constants and slot-coordinate ordering. Proofs of the
-- resource bounds and code-width realization are not part of this relation.
def slotCodes (S : Shape) (rounds : Nat) (out : Bool) : List (Nat × PointCode) :=
  (List.range (rounds+1)).flatMap fun r =>
    (List.range (stages S)).flatMap fun s =>
      levels.flatMap fun l => (allPositions S s).map fun p => (r,(ins s out p,l))
def slotRows (S : Shape) (rounds : Nat) (out : Bool) : List WordSlot :=
  (slotCodes S rounds out).zipIdx |>.map fun ((r,p),j) => ⟨r,(points S).idxOf p,j⟩

noncomputable def sourceScheduleBinding (S : Shape) (A : Advice) (schedule : SourceSchedule)
    (κ : Real) (p₀ : Rat) (α : Real) (D₁ cap : Nat) : Prop :=
  0 < κ ∧ κ < 1 ∧ 1 < p₀ ∧ (p₀ : Real) < 1 + κ/2 ∧
  (∃ a : Int, (S.W : Rat)*p₀ = (a : Rat)) ∧
  0 < α ∧ 0 < D₁ ∧ 0 < cap ∧
  A.width = (Int.ceil (Real.rpow (S.g : Real) (1+κ))).toNat ∧
  A.c1 = 1/((S.W : Rat)^4 * (stages S : Rat) * A.t^4) ∧
  A.caps = List.replicate (n S + 2*n S*stages S) (cap*A.width) ∧
  A.initialReserve = List.replicate (columns S).length (D₁*Nat.ceil (α*(A.width : Real))) ∧
  A.outerLimit*(A.innerLimit+1) ≤ D₁ ∧
  scheduleCheck A schedule = true ∧
  (schedule.initialPad : Real) = 3*(stages S : Real)*Real.rpow (A.t : Real) (p₀ : Real) ∧
  let fBox : Rat := A.c0 * ((stages S : Rat)^2+2*(stages S : Rat)*((A.M : Rat)+1)^2)
    + 2*(stages S : Rat)*A.c1
  let Bcap : Rat := (cap : Rat)*((stages S : Rat) + 2*(stages S : Rat)*((A.M : Rat)+1))
  schedule.cutoffWork = (stages S : Rat)+fBox+Bcap+1 ∧
  0 < A.c0 ∧ A.tolerance > 0 ∧ 0 < A.width ∧
  A.c0 * ((stages S : Rat)^2+2*(stages S : Rat)*((A.M : Rat)+1)^2) ≤ 1/(S.W : Rat)^4 ∧
  schedule.s0 * fBox < 1 ∧
  2*A.c0*(stages S : Rat) < (cap : Rat) ∧
  2*A.c0*((A.M : Rat)+1)+2*A.c1 < (cap : Rat)

theorem start_word (pi : Vec) : (start pi).length = pi.length := by
  simp [start]
theorem entering_endpoints (S : Shape) (j : Nat) (e : Packed) :
    (entering S j e).word = e.before.word ∧ (entering S j e).stage = j := ⟨rfl,rfl⟩
theorem leaving_endpoints (S : Shape) (j : Nat) (e : Packed) :
    (leaving S j e).word = e.before.word ∧ (leaving S j e).stage = hops S-j := ⟨rfl,rfl⟩
theorem signedPath_length (t : Tile) (sg : Bool) : (signedPath t sg).length = 2 := rfl
theorem geometry_stages (S : Shape) : stages S = 12*(d S-1)+1 := by
  simp [stages,hops,splits]
  omega

def tinyScan : Scan := ⟨fun _ _ (x,y) => x*100+y, [[0]], fun c => c⟩
def tinyInput : Input := ⟨[1,0],[]⟩
-- W=0 tests central stage geometry. W=1 exercises six actual split rounds.
#eval (tiles ⟨0,1⟩ tinyScan tinyInput).map (List.map fun t => (t.stage,t.word,t.src,t.dst))
#eval (trace ⟨1,1⟩ tinyScan tinyInput).map fun (ls,last) => (ls.length,last.map Edge.word)
#eval (tiles ⟨1,1⟩ tinyScan tinyInput).map List.length
#eval (tiles ⟨0,1⟩ tinyScan ⟨[0,0],[]⟩).isNone
#eval (do let ts ← tiles ⟨0,1⟩ tinyScan tinyInput
          let ps ← orderedPaths ⟨0,1⟩ ts tinyInput.addresses
          pure (ps.map List.length))
#print axioms sourceScheduleBinding
#print axioms start_word
#print axioms geometry_stages
#print axioms signedPath_length


noncomputable def queryBinding (S : Shape) (scan : Scan) (joins : Nat → List (Pos × Pos))
    (probes : List (Nat → List (Pos × Pos))) (A : Advice) (I : Input)
    (schedule : SourceSchedule) (κ : Real) (p₀ : Rat) (α : Real) (D₁ cap : Nat)
    (e : TestEntry) (s : Rat) (v : Control) : Prop :=
  finiteBinding S scan joins probes A I ∧
  sourceScheduleBinding S A schedule κ p₀ α D₁ cap ∧
  A.test.find? (fun t => t.probe == e.probe && t.mesh == e.mesh && t.rounded == roundedMax A s v) = some e ∧
  registeredGeometry S scan joins probes A I e s v α

#print axioms queryBinding


-- Local definitional comparison to the anonymous registered constants
-- (the recursive definition uses Nat.rec rather than an equation compiler).
theorem lengthAt_registered (S : Shape) (j : Nat) :
    lengthAt S j = Nat.rec (n S) (fun _ len => allot S * blocks S len) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [lengthAt,ih]
theorem relabel_registered (S : Shape) (j : Nat) (outer inner : Pos) :
    inner = relabel S j outer ↔
      let list := outer.1 / groupBlocks S j
      let blockIdx := outer.1 % groupBlocks S j
      let color := outer.2 / allot S
      let slot := outer.2 % allot S
      let newList := list * radix S + color
      let newIndex := blockIdx * allot S + slot
      inner = position S (j+1) newList newIndex := Iff.rfl

#print axioms lengthAt_registered
#print axioms relabel_registered
#check queryBinding

end EnePaper.RoutingGeometryDomain
