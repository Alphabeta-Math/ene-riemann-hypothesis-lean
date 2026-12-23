import Personal.PackedSourceInterface

/- §A.5 Reports and tasks, Antoine-Auguste Le Blanc, paper.tex lines 7530–7615,
and lines 7080–7103 (selectors), 7370–7390 (groups), 7467–7479 (signed digits).
The concrete finite grammar below is a local representation choice, not the
author's specified bit codec. No OpenAI code consulted. No generation, width,
cost, path uniqueness or source theorem asserted. -/
namespace PackedKeyDictionaryDefinitions
set_option autoImplicit false

abbrev Bits := List Bool

-- Little-endian field values and local XOR displacement of lane indices.
def fromBits (b : Bits) : Nat := b.foldr (fun bit n => 2*n + if bit then 1 else 0) 0
def toBits (w n : Nat) : Bits := List.ofFn (fun i : Fin w => n.testBit i.val)
def enc (n : Nat) : Bits :=
  let w := n.log2 + 1
  List.replicate w true ++ [false] ++ toBits w n

def readNat (b : Bits) : Option (Nat × Bits) := do
  let w := (b.takeWhile id).length
  if w = 0 || w + 1 + w > b.length then none else
    let rest := b.drop (w+1)
    let n := fromBits (rest.take w)
    if enc n = b.take (2*w+1) then some (n, rest.drop w) else none

abbrev Reader (α : Type) := Bits → Option (α × Bits)
def readMany {α : Type} (p : Reader α) : Nat → Reader (List α)
  | 0 => fun b => some ([], b)
  | n+1 => fun b => do
    let (x, b) ← p b
    let (xs, b) ← readMany p n b
    pure (x::xs, b)
def readList {α : Type} (p : Reader α) : Reader (List α) := fun b => do
  let (n, b) ← readNat b
  if n > b.length then none else readMany p n b

def encList {α : Type} (p : α → Bits) (xs : List α) : Bits :=
  enc xs.length ++ xs.flatMap p

-- Field role codes: 0 active, 1 cut, 2 open, 3 internal.
-- For cut fields width is the exposed width; bits after width are zero.
structure Field where
  role : Nat
  width : Nat
  padded : Nat
  value : Nat
  deriving DecidableEq, Repr, Inhabited

def readField : Reader Field := fun b => do
  let (r,b) ← readNat b
  let (w,b) ← readNat b
  let (p,b) ← readNat b
  let (v,b) ← readNat b
  pure (⟨r,w,p,v⟩,b)
def encField (f : Field) : Bits := enc f.role ++ enc f.width ++ enc f.padded ++ enc f.value
def goodField (f : Field) : Bool :=
  f.role < 4 && f.width ≤ f.padded && f.value < 2^f.width &&
    (f.role == 1 || f.width == f.padded) && (f.role != 3 || f.value == 0)

structure Slice where
  field : Nat
  start : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited
def readSlice : Reader Slice := fun b => do
  let (f,b) ← readNat b
  let (s,b) ← readNat b
  let (w,b) ← readNat b
  pure (⟨f,s,w⟩,b)
def encSlice (s : Slice) : Bits := enc s.field ++ enc s.start ++ enc s.width
def goodSlice (fs : List Field) (s : Slice) : Bool :=
  match fs[s.field]? with
  | none => false
  | some f => s.start + s.width ≤ f.padded
abbrev Assignment := Nat → Nat
def sliceValue (a : Assignment) (s : Slice) : Nat :=
  (a s.field / 2^s.start) % 2^s.width
def rowIndex (a : Assignment) (ss : List Slice) : Nat :=
  ss.foldr (fun s v => sliceValue a s + 2^s.width * v) 0
def rowCount (ss : List Slice) : Nat := 2^(ss.map Slice.width).sum

-- A tie enforces equality between two equally wide slices.
structure Tie where
  first : Slice
  second : Slice
  deriving DecidableEq, Repr, Inhabited
def readTie : Reader Tie := fun b => do
  let (x,b) ← readSlice b
  let (y,b) ← readSlice b
  pure (⟨x,y⟩,b)
def encTie (t : Tie) : Bits := encSlice t.first ++ encSlice t.second
def goodTie (fs : List Field) (t : Tie) : Bool :=
  goodSlice fs t.first && goodSlice fs t.second && t.first.width == t.second.width

-- Ordered selector record and announced counts of its individual choice IDs.
structure Histogram where
  selectors : List Slice
  counts : List Nat
  deriving DecidableEq, Repr, Inhabited
def readHistogram : Reader Histogram := fun b => do
  let (s,b) ← readList readSlice b
  let (c,b) ← readList readNat b
  pure (⟨s,c⟩,b)
def encHistogram (h : Histogram) : Bits :=
  encList encSlice h.selectors ++ encList enc h.counts
def histOK (a : Assignment) (h : Histogram) : Bool :=
  let xs := h.selectors.map (sliceValue a)
  xs.all (· < h.counts.length) &&
    (List.range h.counts.length).all (fun j => (xs.filter (· == j)).length == h.counts[j]!)

-- A leaf is an ordered w-bundle of ternary tables. Each lane uses its
-- local slice layout (in original argument order). XOR selects the stored
-- table in displaced lane order; a repeated leaf stores one table only.
-- Template local maps and correction-coordinate terms use tabulated leaves
-- with one lane; their actual construction is not supplied here.
structure Leaf where
  -- 0 original w-bundle; 1 local template map or correction-coordinate table.
  kind : Nat
  lanes : Nat
  displacement : Nat
  repeatTable : Bool
  slices : List (List Slice)
  tables : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

def readLeaf : Reader Leaf := fun b => do
  let (k,b) ← readNat b
  let (l,b) ← readNat b
  let (d,b) ← readNat b
  let (r,b) ← readNat b
  if r > 1 then none else
    let (s,b) ← readList (readList readSlice) b
    let (t,b) ← readList (readList readNat) b
    pure (⟨k,l,d,r == 1,s,t⟩,b)
def encLeaf (l : Leaf) : Bits :=
  enc l.kind ++ enc l.lanes ++ enc l.displacement ++ enc (if l.repeatTable then 1 else 0) ++
    encList (encList encSlice) l.slices ++ encList (encList enc) l.tables

def goodLeaf (fs : List Field) (l : Leaf) : Bool :=
  l.kind < 2 && (l.kind == 0 || l.lanes == 1) &&
  l.lanes > 0 && l.lanes == 2^l.lanes.log2 &&
  l.displacement < l.lanes && l.slices.length == l.lanes &&
  l.tables.length == (if l.repeatTable then 1 else l.lanes) &&
  (List.range l.lanes).all (fun j =>
    let ss := l.slices[j]!
    let t := l.tables[if l.repeatTable then 0 else Nat.xor j l.displacement]!
    (if l.repeatTable then 0 else Nat.xor j l.displacement) < l.tables.length &&
    ss.all (goodSlice fs) && t.length == rowCount ss && t.all (· < 3))

def evalLeaf (a : Assignment) (l : Leaf) : Int :=
  ((List.range l.lanes).map fun j =>
    let ss := l.slices[j]!
    let t := l.tables[if l.repeatTable then 0 else Nat.xor j l.displacement]!
    PackedSourceInterface.sign (t[rowIndex a ss]!)).foldl (· * ·) 1

-- Postorder stack grammar. Nodes explicitly record their ordered input
-- count, operation, local role, widths/layout, ties, internal sum fields,
-- selector histograms, optional digit level. Operation 0 creates a leaf;
-- operation 1 multiplies its ordered child tables (including empty product,
-- e.g. padded empty arc). Sum over the listed local internal fields, after
-- imposing ties/histograms, then select its signed digit if present.
-- Role codes on nodes: 0 ordinary, 1 A, 2 B, 3 C, 4 D, 5 D*.
-- The node's widths/layout are its explicit exposed slices, not a claim that
-- the global source's slot procedure supplies them. Node role affects source
-- routing, not arithmetic after layout and children are fixed.
structure Node where
  op : Nat
  arity : Nat
  role : Nat
  layout : List Slice
  ties : List Tie
  sums : List Nat
  histograms : List Histogram
  hasDigit : Bool
  digit : Nat
  leaf : Leaf
  deriving DecidableEq, Repr, Inhabited

def emptyLeaf : Leaf := ⟨0,0,0,false,[],[]⟩
def readNode : Reader Node := fun b => do
  let (o,b) ← readNat b
  let (a,b) ← readNat b
  let (r,b) ← readNat b
  let (l,b) ← readList readSlice b
  let (t,b) ← readList readTie b
  let (s,b) ← readList readNat b
  let (h,b) ← readList readHistogram b
  let (d,b) ← readNat b
  let (n,b) ← readNat b
  if d > 1 then none else
    let (leaf,b) ← readLeaf b
    pure (⟨o,a,r,l,t,s,h,d == 1,n,leaf⟩,b)
def encNode (n : Node) : Bits :=
  enc n.op ++ enc n.arity ++ enc n.role ++ encList encSlice n.layout ++
  encList encTie n.ties ++ encList enc n.sums ++ encList encHistogram n.histograms ++
  enc (if n.hasDigit then 1 else 0) ++ enc n.digit ++ encLeaf n.leaf

structure Key where
  fields : List Field
  nodes : List Node
  digit : Nat
  deriving DecidableEq, Repr, Inhabited

def serialize (k : Key) : Bits :=
  encList encField k.fields ++ encList encNode k.nodes ++ enc k.digit

-- Explicit syntactic and scope validation. Each stack table carries its
-- actual free field IDs. Internal fields must be bound exactly where used
-- (by a node sum), thus cannot silently default to the initial assignment.
def ids (ss : List Slice) : List Nat := ss.map Slice.field
def nodeIds (n : Node) : List Nat :=
  ids n.layout ++ n.ties.flatMap (fun t => [t.first.field,t.second.field]) ++
     n.histograms.flatMap (fun h => ids h.selectors) ++ n.leaf.slices.flatMap ids

def goodNode (fs : List Field) (n : Node) : Bool :=
  n.role < 6 && (n.hasDigit || n.digit == 0) &&
  n.layout.all (goodSlice fs) && n.ties.all (goodTie fs) &&
  n.histograms.all (fun h => h.selectors.all (goodSlice fs) &&
    h.counts.sum == h.selectors.length) &&
  n.sums.Nodup &&
  n.sums.all (fun i => match fs[i]? with | some f => f.role == 3 | none => false) &&
  ((n.op == 0 && n.arity == 0 && goodLeaf fs n.leaf) ||
   (n.op == 1 && n.leaf == emptyLeaf))

def scopeStep (fs : List Field) (st : List (List Nat)) (n : Node) :
    Option (List (List Nat)) :=
  if !goodNode fs n || n.arity > st.length then none else
    let used := (st.take n.arity).flatten ++ nodeIds n
    let free := used.filter (fun i => !(n.sums.contains i))
    if n.sums.all (used.contains ·) &&
       free.all ((ids n.layout).contains ·) &&
       (ids n.layout).all (free.contains ·) then
      some (free :: st.drop n.arity)
    else none

def admissible (k : Key) : Bool :=
  k.fields.all goodField &&
  -- The final level is stored in Key.digit, not also in its root node.
  (match k.nodes.getLast? with | some root => !root.hasDigit | none => false) &&
  match k.nodes.foldlM (scopeStep k.fields) [] with
  | some [free] => free.all (fun i => (k.fields[i]!).role != 3)
  | _ => false

def parse (b : Bits) : Option Key := do
  let (f,b1) ← readList readField b
  let (n,b2) ← readList readNode b1
  let (d,rest) ← readNat b2
  let k : Key := ⟨f,n,d⟩
  if rest.isEmpty && serialize k == b && admissible k then some k else none

def sumFields (fs : List Field) (indices : List Nat)
    (f : Assignment → Int) (a : Assignment) : Int :=
  match indices with
  | [] => f a
  | i::is => ((List.range (2^fs[i]!.width)).map fun v =>
       sumFields fs is f (fun j => if j == i then v else a j)).foldl (· + ·) 0

def tableStep (fs : List Field) (st : List (Assignment → Int)) (n : Node) :
    List (Assignment → Int) :=
  let children := (st.take n.arity).reverse
  let t : Assignment → Int := fun a =>
    if n.ties.all (fun t => sliceValue a t.first == sliceValue a t.second) &&
       n.histograms.all (histOK a ·) then
      if n.op == 0 then evalLeaf a n.leaf else (children.map (· a)).foldl (· * ·) 1
    else 0
  let contracted := sumFields fs n.sums t
  let result : Assignment → Int := fun a =>
    if n.hasDigit then
      PackedSourceInterface.sign (PackedSourceInterface.signedDigitCode (contracted a) n.digit).val
    else contracted a
  result :: st.drop n.arity

def contraction (k : Key) : Int :=
  match k.nodes.foldl (tableStep k.fields) [] with
  | [t] => t (fun i => k.fields[i]!.value)
  | _ => 0

def dictionary : PackedSourceInterface.Dictionary := fun b =>
  match parse b with
  | none => 0
  | some k => PackedSourceInterface.signedDigitCode (contraction k) k.digit

theorem malformed_zero (b : Bits) (h : parse b = none) : dictionary b = 0 := by
  simp [dictionary, h]

theorem valid_signedDigit (b : Bits) (k : Key) (h : parse b = some k) :
    PackedSourceInterface.sign (dictionary b).val =
      if (contraction k).natAbs.testBit k.digit then
        if contraction k < 0 then -1 else 1
      else 0 := by
  simp only [dictionary, h]
  exact PackedSourceInterface.signedDigit_value _ _

theorem malformed_reject (b : Bits) (h : parse b = none) (acc : Int) :
    PackedSourceInterface.accumulate acc (dictionary b) = none := by
  rw [malformed_zero b h]
  exact PackedSourceInterface.accumulate_zero acc

theorem nonzero_accumulate (b : Bits) (acc : Int) (h : dictionary b ≠ 0) :
    PackedSourceInterface.accumulate acc (dictionary b) =
      some (acc * PackedSourceInterface.sign (dictionary b).val) :=
  PackedSourceInterface.accumulate_nonzero acc _ h

-- Small exact, executable example: one zero-width leaf with value -1.
def negativeKey : Key :=
  ⟨[], [⟨0,0,0,[],[],[],[],false,0,⟨0,1,0,true,[[]],[[2]]⟩⟩], 0⟩

theorem negative_parse : parse (serialize negativeKey) = some negativeKey := by decide
theorem negative_value : dictionary (serialize negativeKey) = 2 := by decide

-- Two negative entries summed over one internal bit give -2; level 1 is -1.
def sumKey : Key :=
  ⟨[⟨3,1,1,0⟩], [⟨0,0,0,[⟨0,0,1⟩],[],[],[],false,0,
      ⟨0,1,0,true,[[⟨0,0,1⟩]],[[2,2]]⟩⟩,
    ⟨1,1,0,[],[],[0],[],false,0,emptyLeaf⟩], 1⟩
set_option maxRecDepth 4096 in
theorem sum_parse : parse (serialize sumKey) = some sumKey := by decide
theorem sum_value : contraction sumKey = -2 := by decide
set_option maxRecDepth 4096 in
theorem sum_digit : dictionary (serialize sumKey) = 2 := by decide

#print axioms negative_parse
#print axioms negative_value
#print axioms sum_parse
#print axioms sum_value
#print axioms sum_digit

#print axioms malformed_zero
#print axioms valid_signedDigit
#print axioms malformed_reject
#print axioms nonzero_accumulate
end PackedKeyDictionaryDefinitions
