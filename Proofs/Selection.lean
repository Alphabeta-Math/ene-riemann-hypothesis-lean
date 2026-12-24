import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Proofs.StrictComparison
import Proofs.EneExactValueAndDistanceTest

set_option maxHeartbeats 2000000

/- Source: Lemma 4.5 (Selection), pp.16–17, paper.tex lines 1187–1239 (https://hexagonmath.org/pdf/2612.02867v1#page=16). Exact corrected reviewed endpoint SHA 0cc94fcebc1d267b0a582d5a75a95d16c3ff3b86df66250e768642d8fc989093. The TE-002 prior translation error (not a paper defect) was independently formally refuted and corrected: the source explicitly specifies H/w is a log spectral point on B, and its proof evaluates the absolute trick at H. The original translation had instead claimed existence of G as a generated conclusion from arbitrary numerical prescriptions; the counterexample has all allowed evaluations 1 but H(unit)=1, w=1/log 2, contradicting log G(unit)=0. See audit/counterexamples/SelectionTranslationCounterexample.lean and SelectionSingletonCounterexample.lean; source correction accepted by two new Step 3 reviewers. Here precisely the reviewed normalized spectral point premise is used, not a new assumption.
The proof follows the source: a positive lower bound allows a small negative prescribed gap, rational approximation is implemented by finite floor-repeated lists (uniform compactness controls both rounding errors); exclude positive tests via the original strict product alternative or verified StrictComparison uniform diagonal-power alternative. Uniform approximation by real tests and compact finite intersection give the simultaneous point; the exact prescribed-width expression is a uniform limit of absolute-trick tests verified from EneExactValueAndDistanceTest, using normalized spectral H/w, subfield tensor extension, nonnegative width bounded by one, and the prescribed center at the diagonal. Actual checked local hypotheses are supplied, including zero-width points and every nonzero tensor. No additional source defect inferred.
Author-cited actual OpenAI sources, revision 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0), Price/Defs.lean (blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc), Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b) and Price/Joint/Convex.lean (blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa), https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis. The explicit local interfaces, soft valuation and convex-combination operations inform the design only. No OAI proof copied, imported or assumed. Actual proof suppliers only pinned Mathlib 6174942a3eb82a0cae809731eeda21bf09eece8c and registered StrictComparison, EneExactValueAndDistanceTest with their checked local imports. The independent native support and exact endpoint replays succeeded; SelFinish.finish depends only on [propext, Classical.choice, Quot.sound]. -/
noncomputable section
open SpectralWidthBase
namespace SelBridge
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
variable (B : Finset J) (S : Subfield k)
def coeT (X : Tensor (k:=↥S) ↥B) : Tensor (k:=k) ↥B := ⟨X.1,fun x => (X.2 x:k)⟩
def extT (X : Tensor (k:=↥S) ↥B) : Tensor (k:=k) J := embed B (coeT B S X)
def diag (r : Nat) : Tensor (k:=↥S) ↥B :=
  ⟨fun _=>r,fun x=>@ite (↥S) (∀ i j : ↥B,x i=x j) (Classical.propDecidable _) 1 0⟩
def power (X : Tensor (k:=↥S) ↥B) (n : Nat) := EVDAssembly.power B X n
lemma coe_nz [Nonempty ↥B] (X : Tensor (k:=↥S) ↥B)
    (h : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) :
    tensorClass ↥B (coeT B S X) ≠ tensorClass ↥B (zero ↥B) := by
  intro hc
  apply h
  apply (SWDiagonal.zero_iff X).2
  have he := (SWDiagonal.zero_iff _).1 hc
  funext x
  apply Subtype.ext
  exact congrFun he x
lemma coe_one : coeT B S (one ↥B) = one ↥B := rfl
lemma coe_mul (U V : Tensor (k:=↥S) ↥B) :
    coeT B S (tensorProduct ↥B U V) = tensorProduct ↥B (coeT B S U) (coeT B S V) := by
  rfl
lemma coe_power (X : Tensor (k:=↥S) ↥B) (n : Nat) :
    coeT B S (power B S X n) = EVDAssembly.power B (coeT B S X) n := by
  induction n with
  | zero => exact coe_one B S
  | succ n ih =>
    change coeT B S (tensorProduct ↥B (power B S X n) X) = tensorProduct ↥B (EVDAssembly.power B (coeT B S X) n) (coeT B S X)
    rw [coe_mul,ih]
lemma coe_sum (U V : Tensor (k:=↥S) ↥B) :
    coeT B S (directSum ↥B U V) = directSum ↥B (coeT B S U) (coeT B S V) := by
  unfold coeT directSum
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext x
  dsimp only
  split <;> try rfl
  split <;> rfl
lemma diag_nz [Nonempty ↥B] (r : Nat) (hr : 0<r) :
    tensorClass ↥B (diag B S r) ≠ tensorClass ↥B (zero ↥B) := by
  intro h
  have hh := (SWDiagonal.zero_iff _).1 h
  have h' := congrFun hh (fun _ => (⟨0,hr⟩ : Fin r))
  simp [diag] at h'
  exact one_ne_zero (show (1 : ↥S)=0 from h')
lemma ext_diag (r : Nat) : extT B S (diag B S r) = SpectralWidthBase.diagonal (k:=k) B r := by
  unfold extT embed coeT diag SpectralWidthBase.diagonal
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext x
  dsimp only
  by_cases h : ∀ i j : ↥B, (x i.val).val = (x j.val).val
  · have h' : ∀ i j : ↥B, Fin.cast (dite_eq_left i.property) (x i.val) =
        Fin.cast (dite_eq_left j.property) (x j.val) := by
      intro i j; apply Fin.ext; exact h i j
    rw [if_pos h',if_pos h]
    rfl
  · have h' : ¬ ∀ i j : ↥B, Fin.cast (dite_eq_left i.property) (x i.val) =
        Fin.cast (dite_eq_left j.property) (x j.val) := by
      intro hh; apply h; intro i j; exact congrArg Fin.val (hh i j)
    rw [if_neg h',if_neg h]
    rfl
lemma width_le_one (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hB : B.Nonempty) : width F B ≤ 1 := by
  haveI : Nonempty J := ⟨hB.choose⟩
  have hmono := SWDiagonal.diag_F_subset F hF B Finset.univ hB (Finset.subset_univ _) 2
  have he : SpectralWidthBase.diagonal (k:=k) (Finset.univ : Finset J) 2 = SpectralCompact.D 2 := by
    classical
    unfold SpectralWidthBase.diagonal SpectralCompact.D
    have hd : (fun j : J => if j ∈ (Finset.univ : Finset J) then 2 else 1) = (fun _ => 2) := by funext j; simp
    generalize hdd : (fun j : J => if j ∈ (Finset.univ : Finset J) then 2 else 1) = d
    rw [hd] at hdd
    subst d
    congr 1
    funext a
    congr 1
    apply propext
    constructor
    · intro h i j
      apply Fin.ext
      exact h ⟨i,Finset.mem_univ _⟩ ⟨j,Finset.mem_univ _⟩
    · intro h i j
      exact congrArg Fin.val (h i.val j.val)
  have hu : F (tensorClass J (SpectralWidthBase.diagonal (k:=k) Finset.univ 2)) = 2 := by
    rw [he]
    exact SpectralCompact.D_eval hF 2
  rw [hu] at hmono
  have hp := SWTree.diag_ge_one F hF B
  unfold width logValue
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  simpa using Real.log_le_log (by exact_mod_cast zero_lt_one.trans_le hp) (by exact_mod_cast hmono)

end SelBridge
noncomputable section
namespace SelScalar
open Real
def L : ℝ := Real.log 2
lemma Lpos : 0 < L := Real.log_pos (by norm_num)
def b (w h : ℝ) (a : ℕ) : ℕ := ⌊(a:ℝ)*h/(w*L)⌋₊
lemma floor_error {w h : ℝ} (hw : 0<w) (hh : 0≤h) (a : ℕ) :
    0 ≤ (a:ℝ)*h-(b w h a:ℝ)*(w*L) ∧
      (a:ℝ)*h-(b w h a:ℝ)*(w*L) ≤ w*L := by
  have hWL : 0<w*L := mul_pos hw Lpos
  have h₁ := Nat.floor_le (show 0≤(a:ℝ)*h/(w*L) by positivity)
  have h₂ := Nat.lt_floor_add_one ((a:ℝ)*h/(w*L))
  change (b w h a:ℝ) ≤ _ at h₁
  change _ < (b w h a:ℝ)+1 at h₂
  have h1 := (le_div_iff₀ hWL).1 h₁
  have h2 := (div_lt_iff₀ hWL).1 h₂
  constructor <;> nlinarith

-- Only this scalar property is used for H; it follows from H/w being a log spectral point.
def test (w h σ x : ℝ) (a : ℕ) : ℝ :=
  2/(a:ℝ) * (EVDScalar.centered σ ((a:ℝ)*x) ((b w h a:ℝ)*(σ*L)) 1 -
    EVDScalar.centered w ((a:ℝ)*h) ((b w h a:ℝ)*(w*L)) 1 * σ/w)

lemma center_bound {s u v : ℝ} (hs : 0<s) :
    0 ≤ EVDScalar.centered s u v 1 ∧
    0 ≤ |u-v|-2*EVDScalar.centered s u v 1 ∧
    |u-v|-2*EVDScalar.centered s u v 1 ≤ 2*s*L := by
  have hn := EVDScalar.center_nonneg_eq s u v hs 1 (by norm_num)
  have he := EVDScalar.uniform_error s u v hs 1 (by norm_num)
  simpa [L] using And.intro hn.1 he

lemma triple (x y z : ℝ) : |x+y-z| ≤ |x|+|y|+|z| :=
  (abs_sub (x+y) z).trans (add_le_add (abs_add_le x y) le_rfl)

set_option maxHeartbeats 1000000 in
lemma test_error {w h σ x : ℝ} (hw : 0<w) (hh : 0≤h) (hs : 0<σ)
    (hσ : σ≤1) (a : ℕ) (ha : 0<a) :
    abs (test w h σ x a - abs (x-σ*h/w)) ≤ (4*L)/(a:ℝ) := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  let d := (a:ℝ)*h-(b w h a:ℝ)*(w*L)
  have hd : 0≤d ∧ d≤w*L := floor_error hw hh a
  have hH := center_bound (s:=w) (u:=(a:ℝ)*h) (v:=(b w h a:ℝ)*(w*L)) hw
  have hF := center_bound (s:=σ) (u:=(a:ℝ)*x) (v:=(b w h a:ℝ)*(σ*L)) hs
  let f := EVDScalar.centered σ ((a:ℝ)*x) ((b w h a:ℝ)*(σ*L)) 1
  let g := EVDScalar.centered w ((a:ℝ)*h) ((b w h a:ℝ)*(w*L)) 1
  change 0≤g ∧ 0≤|d|-2*g ∧ |d|-2*g≤2*w*L at hH
  rw [abs_of_nonneg hd.1] at hH
  have hg : 0≤2*g*σ/w ∧ 2*g*σ/w≤σ*L := by
    constructor
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.1) hs.le) hw.le
    · apply (div_le_iff₀ hw).2
      have hh' : 2*g≤w*L := by linarith [hH.2.1,hd.2]
      nlinarith [mul_le_mul_of_nonneg_right hh' hs.le]
  have hdelta : |((a:ℝ)*x-(b w h a:ℝ)*(σ*L))-((a:ℝ)*(x-σ*h/w))| ≤ σ*L := by
    have he : (a:ℝ)*x-(b w h a:ℝ)*(σ*L)-(a:ℝ)*(x-σ*h/w) = d*σ/w := by
      dsimp [d]; field_simp <;> ring
    rw [he, abs_of_nonneg (div_nonneg (mul_nonneg hd.1 hs.le) hw.le)]
    exact (div_le_iff₀ hw).2 (by nlinarith [mul_le_mul_of_nonneg_right hd.2 hs.le])
  have ht := abs_abs_sub_abs_le_abs_sub ((a:ℝ)*x-(b w h a:ℝ)*(σ*L)) ((a:ℝ)*(x-σ*h/w))
  rw [abs_mul,abs_of_pos ha'] at ht
  have hA : abs (2*f - abs ((a:ℝ)*x-(b w h a:ℝ)*(σ*L))) ≤ 2*σ*L := by
    change 0≤f ∧ 0≤|(a:ℝ)*x-(b w h a:ℝ)*(σ*L)|-2*f ∧ _ at hF
    rw [abs_of_nonpos (by linarith [hF.2.1])]
    linarith [hF.2.2]
  let u := abs ((a:ℝ)*x-(b w h a:ℝ)*(σ*L))
  let v := (a:ℝ)*abs (x-σ*h/w)
  have h1 : abs (2*f-u) ≤ 2*σ*L := hA
  have h2 : abs (u-v) ≤ σ*L := ht.trans hdelta
  have h3 : abs (2*g*σ/w) ≤ σ*L := by rw [abs_of_nonneg hg.1]; exact hg.2
  have ht' := triple (2*f-u) (u-v) (2*g*σ/w)
  have hsum' : abs (2*f-2*g*σ/w-v) ≤ 4*σ*L := by
    have he : 2*f-u+(u-v)-2*g*σ/w = 2*f-2*g*σ/w-v := by ring
    rw [he] at ht'
    linarith
  have hsum : abs (2*f-2*g*σ/w-(a:ℝ)*abs (x-σ*h/w)) ≤ 4*σ*L := hsum'
  have he : test w h σ x a - |x-σ*h/w| = (2*f-2*g*σ/w-(a:ℝ)*|x-σ*h/w|)/(a:ℝ) := by
    unfold test; dsimp only [f,g]; field_simp <;> ring
  rw [he,abs_div,abs_of_pos ha']
  exact div_le_div_of_nonneg_right (hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hσ Lpos.le])) ha'.le

end SelScalar

namespace SelScalar
lemma test_zero (w h : ℝ) (a : ℕ) : test w h 0 0 a = 0 := by
  simp [test,EVDScalar.centered]
end SelScalar
set_option maxHeartbeats 2000000
namespace SelectionCompact
open scoped BigOperators
noncomputable section
open Classical
theorem simultaneous {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (K : Set X) (hK : IsCompact K) (D : X→ℝ) (P : ι→X→ℝ)
    (hcD : ContinuousOn D K) (hcP : ∀ t, ContinuousOn (P t) K)
    (hn : ∀ t x, x∈K → 0≤P t x)
    (ha : ∀ (s : Finset ι) (j : Nat), ∃ x∈K, D x+(j:ℝ)*∑ t∈s,P t x ≤ 0) :
    ∃ x∈K, (∀ t,P t x=0) ∧ D x≤0 := by
  let T : Finset ι × Nat → Set X := fun u=>{x∈K | D x+(u.2:ℝ)*∑ t∈u.1,P t x≤0}
  have hclosed (u : Finset ι × Nat) : IsClosed (T u) := by
    exact hK.isClosed.isClosed_le (hcD.add (continuousOn_const.mul (continuousOn_finsetSum _ fun t _=>hcP t))) continuousOn_const
  have hfip (v : Finset (Finset ι × Nat)) : (K∩⋂ u∈v,T u).Nonempty := by
    let s := v.biUnion Prod.fst
    let j := v.sup Prod.snd
    obtain ⟨x,hx,hx'⟩ := ha s j
    refine ⟨x,hx,?_⟩
    simp only [Set.mem_iInter]
    intro u hu
    have hs : u.1⊆s := by
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨u,hu,ht⟩
    have hj : u.2≤j := Finset.le_sup hu
    have hsum : ∑ t∈u.1,P t x ≤ ∑ t∈s,P t x :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun t _ _=>hn t x hx)
    have hp : 0≤∑ t∈u.1,P t x := Finset.sum_nonneg fun t _=>hn t x hx
    have hmul : (u.2:ℝ)*∑ t∈u.1,P t x ≤ (j:ℝ)*∑ t∈s,P t x := by
      calc
        _ ≤ (j:ℝ)*∑ t∈u.1,P t x := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    exact ⟨hx,by linarith [hmul,hx']⟩
  obtain ⟨x,hx,hall⟩ := hK.inter_iInter_nonempty T hclosed hfip
  have hA (s : Finset ι) (j : Nat) : D x+(j:ℝ)*∑ t∈s,P t x≤0 :=
    (Set.mem_iInter.mp hall (s,j)).2
  have hD : D x≤0 := by simpa using hA ∅ 0
  refine ⟨x,hx,?_,hD⟩
  intro t
  apply le_antisymm _ (hn t x hx)
  by_contra! hp
  obtain ⟨j,hj⟩ := exists_nat_gt (-D x / P t x)
  have hj' := (div_lt_iff₀ hp).mp hj
  have hbad := hA {t} j
  simp at hbad
  linarith

namespace Literal
open SpectralCompact
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]
abbrev Points := Quot (@equivalent k J _ _ _) → NNReal
abbrev Bounds := Set (Quot (@equivalent k J _ _ _) × ℝ)
abbrev Entry := Tensor k J × ℝ
abbrev Term := Entry (k:=k) (J:=J) × ℝ
abbrev Test := List (Term (k:=k) (J:=J)) × List (Term (k:=k) (J:=J))
def allowed (terms : List (Term (k:=k) (J:=J))) (bounds : Bounds (k:=k) (J:=J)) :=
  ∀ t∈terms,(cl t.1.1,t.1.2)∈bounds ∧ 0≤t.2
def linear (terms : List (Term (k:=k) (J:=J))) (f : Entry (k:=k) (J:=J)→ℝ) :=
  (terms.map fun t=>t.2*f t.1).sum
def isTest (upper lower : Bounds (k:=k) (J:=J)) (T : Test (k:=k) (J:=J)) :=
  allowed T.1 upper ∧ allowed T.2 lower ∧ linear T.1 Prod.snd=linear T.2 Prod.snd
def logValue (F : Points (k:=k) (J:=J)) (X : Tensor k J) : ℝ :=
  Real.log (F (cl X):ℝ)
def value (T : Test (k:=k) (J:=J)) (F : Points (k:=k) (J:=J)) :=
  linear T.1 (fun e=>logValue F e.1)-linear T.2 (fun e=>logValue F e.1)
def add (A B : Test (k:=k) (J:=J)) : Test (k:=k) (J:=J) := (A.1++B.1,A.2++B.2)
def scl (r : ℝ) (T : Test (k:=k) (J:=J)) : Test (k:=k) (J:=J) :=
  (T.1.map (fun t=>(t.1,r*t.2)),T.2.map (fun t=>(t.1,r*t.2)))
theorem linear_append (l l' : List (Term (k:=k) (J:=J))) (f : Entry (k:=k) (J:=J)→ℝ) :
    linear (l++l') f=linear l f+linear l' f := by simp [linear]
theorem linear_scl (r : ℝ) (l : List (Term (k:=k) (J:=J))) (f : Entry (k:=k) (J:=J)→ℝ) :
    linear (l.map (fun t=>(t.1,r*t.2))) f=r*linear l f := by
  induction l with
  | nil => simp [linear]
  | cons a l ih =>
    simp only [List.map_cons,linear,List.sum_cons] at ih ⊢
    rw [ih]
    ring
theorem allowed_append (l l' : List (Term (k:=k) (J:=J))) (B : Bounds (k:=k) (J:=J))
    (h : allowed l B) (h' : allowed l' B) : allowed (l++l') B := by
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · exact h t ht
  · exact h' t ht
theorem allowed_scl (r : ℝ) (hr : 0≤r) (l : List (Term (k:=k) (J:=J))) (B : Bounds (k:=k) (J:=J))
    (h : allowed l B) : allowed (l.map (fun t=>(t.1,r*t.2))) B := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact ⟨(h u hu).1,mul_nonneg hr (h u hu).2⟩
theorem test_add (U L : Bounds (k:=k) (J:=J)) (A B : Test (k:=k) (J:=J))
    (ha : isTest U L A) (hb : isTest U L B) : isTest U L (add A B) := by
  exact ⟨allowed_append _ _ _ ha.1 hb.1,allowed_append _ _ _ ha.2.1 hb.2.1,by simp only [add,linear_append,ha.2.2,hb.2.2]⟩
theorem test_scl (U L : Bounds (k:=k) (J:=J)) (A : Test (k:=k) (J:=J)) (r : ℝ) (hr : 0≤r)
    (ha : isTest U L A) : isTest U L (scl r A) := by
  exact ⟨allowed_scl _ hr _ _ ha.1,allowed_scl _ hr _ _ ha.2.1,by simp only [scl,linear_scl,ha.2.2]⟩
theorem value_add (A B : Test (k:=k) (J:=J)) (F : Points (k:=k) (J:=J)) :
    value (add A B) F=value A F+value B F := by
  simp only [add,value,linear_append]; ring
theorem value_scl (r : ℝ) (A : Test (k:=k) (J:=J)) (F : Points (k:=k) (J:=J)) :
    value (scl r A) F=r*value A F := by
  simp only [scl,value,linear_scl]; ring
theorem sum_test (U L : Bounds (k:=k) (J:=J)) (tests : Set (Test (k:=k) (J:=J)))
    (ht : ∀ T∈tests,isTest U L T) (s : Finset tests) :
    ∃ P, isTest U L P ∧ ∀ F : Points (k:=k) (J:=J), value P F=∑ t∈s,value t.val F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨([],[]),by simp [isTest,allowed,linear],by simp [value,linear]⟩
  | @insert t s hts ih =>
    obtain ⟨P,hP,hv⟩ := ih
    exact ⟨add t.val P,test_add _ _ _ _ (ht t.val t.property) hP,by intro F; rw [value_add,hv,Finset.sum_insert hts]⟩
theorem log_cont (K : Set (Points (k:=k) (J:=J))) (hK : K⊆spectrum)
    (X : Tensor k J) (hX : cl X≠cl (zero : Tensor k J)) : ContinuousOn (fun F=>logValue F X) K := by
  have hc : Continuous (fun F : Points (k:=k) (J:=J)=>(F (cl X):ℝ)) := NNReal.continuous_coe.comp (continuous_apply _)
  exact hc.continuousOn.log (fun F hF=>ne_of_gt (by exact_mod_cast zero_lt_one.trans_le (SeparationCone.spectral_pos F (hK hF) ⟨X,hX⟩)))
theorem linear_cont (K : Set (Points (k:=k) (J:=J))) (hK : K⊆spectrum)
    (l : List (Term (k:=k) (J:=J))) (hn : ∀ t∈l,cl t.1.1≠cl (zero : Tensor k J)) :
    ContinuousOn (fun F=>linear l (fun e=>logValue F e.1)) K := by
  induction l with
  | nil => simpa [linear] using (continuousOn_const : ContinuousOn (fun _ : Points (k:=k) (J:=J)=> (0:ℝ)) K)
  | cons t l ih =>
    change ContinuousOn (fun F=>t.2*logValue F t.1.1+linear l (fun e=>logValue F e.1)) K
    exact (continuousOn_const.mul (log_cont K hK _ (hn t (by simp)))).add (ih (fun t ht=>hn t (by simp [ht])))
theorem test_cont (K : Set (Points (k:=k) (J:=J))) (hK : K⊆spectrum)
    (U L : Bounds (k:=k) (J:=J)) (hn : ∀ e∈U∪L,e.1≠cl (zero : Tensor k J))
    (T : Test (k:=k) (J:=J)) (ht : isTest U L T) : ContinuousOn (value T) K :=
  (linear_cont K hK T.1 (fun t hm=>hn _ (Or.inl (ht.1 t hm).1))).sub
    (linear_cont K hK T.2 (fun t hm=>hn _ (Or.inr (ht.2.1 t hm).1)))
theorem select (K : Set (Points (k:=k) (J:=J))) (hK : IsCompact K) (hspec : K⊆spectrum)
    (U L : Bounds (k:=k) (J:=J)) (hn : ∀ e∈U∪L,e.1≠cl (zero : Tensor k J))
    (hnot : ∀ T, isTest U L T → ∃ F∈K,value T F≤0)
    (tests : Set (Test (k:=k) (J:=J))) (D : Test (k:=k) (J:=J)) (hD : isTest U L D)
    (ht : ∀ T∈tests,isTest U L T ∧ ∀ F∈K,0≤value T F) :
    ∃ F∈K,(∀ T∈tests,value T F=0) ∧ value D F≤0 := by
  have ha (s : Finset tests) (j : Nat) : ∃ F∈K,value D F+(j:ℝ)*∑ t∈s,value t.val F≤0 := by
    obtain ⟨P,hP,hv⟩ := sum_test U L tests (fun t hm=>(ht t hm).1) s
    obtain ⟨F,hF,hb⟩ := hnot _ (test_add _ _ D _ hD (test_scl _ _ P j (by positivity) hP))
    rw [value_add,value_scl,hv] at hb
    exact ⟨F,hF,hb⟩
  obtain ⟨F,hF,hzero,hD'⟩ := simultaneous K hK (value D) (fun t : tests=>value t.val)
    (test_cont K hspec U L hn D hD) (fun t=>test_cont K hspec U L hn t.val (ht t.val t.property).1)
    (fun t F hF=>(ht t.val t.property).2 F hF) ha
  exact ⟨F,hF,fun t hm=>hzero ⟨t,hm⟩,hD'⟩
def Approx (K : Set (Points (k:=k) (J:=J))) (U L : Bounds (k:=k) (J:=J))
    (f : Points (k:=k) (J:=J)→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ T, isTest U L T ∧ ∀ F∈K, |value T F-f F|≤ε
theorem approx_test (K : Set (Points (k:=k) (J:=J))) (U L : Bounds (k:=k) (J:=J))
    (T : Test (k:=k) (J:=J)) (hT : isTest U L T) : Approx K U L (value T) := by
  intro ε hε
  exact ⟨T,hT,by intro F hF; simp [hε.le]⟩
theorem approx_add {K : Set (Points (k:=k) (J:=J))} {U L : Bounds (k:=k) (J:=J)}
    {f g : Points (k:=k) (J:=J)→ℝ} (hf : Approx K U L f) (hg : Approx K U L g) :
    Approx K U L (fun F=>f F+g F) := by
  intro ε hε
  obtain ⟨A,hA,hfa⟩ := hf (ε/2) (by positivity)
  obtain ⟨B,hB,hgb⟩ := hg (ε/2) (by positivity)
  refine ⟨add A B,test_add _ _ _ _ hA hB,?_⟩
  intro F hF
  rw [value_add]
  calc
    |value A F+value B F-(f F+g F)| = |(value A F-f F)+(value B F-g F)| := by ring_nf
    _ ≤ |value A F-f F|+|value B F-g F| := abs_add_le _ _
    _ ≤ ε := by linarith [hfa F hF,hgb F hF]
theorem approx_scl {K : Set (Points (k:=k) (J:=J))} {U L : Bounds (k:=k) (J:=J)}
    {f : Points (k:=k) (J:=J)→ℝ} (hf : Approx K U L f) (r : ℝ) (hr : 0≤r) :
    Approx K U L (fun F=>r*f F) := by
  intro ε hε
  obtain ⟨T,hT,hft⟩ := hf (ε/(r+1)) (by positivity)
  refine ⟨scl r T,test_scl _ _ _ _ hr hT,?_⟩
  intro F hF
  rw [value_scl,← mul_sub,abs_mul,abs_of_nonneg hr]
  calc
    r*|value T F-f F| ≤ r*(ε/(r+1)) := mul_le_mul_of_nonneg_left (hft F hF) hr
    _ ≤ ε := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<r+1 by linarith)).mpr
      nlinarith
theorem approx_nonpos {K : Set (Points (k:=k) (J:=J))} {U L : Bounds (k:=k) (J:=J)}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hnot : ∀ T, isTest U L T → ∃F∈K,value T F≤0)
    {f : Points (k:=k) (J:=J)→ℝ} (hf : Approx K U L f) (hc : ContinuousOn f K) :
    ∃ F∈K,f F≤0 := by
  obtain ⟨F,hF,hmin⟩ := hK.exists_isMinOn hne hc
  refine ⟨F,hF,?_⟩
  by_contra! hpos
  obtain ⟨T,hT,he⟩ := hf (f F/2) (by positivity)
  obtain ⟨G,hG,hGv⟩ := hnot T hT
  have hm : f F≤f G := hmin hG
  have hh := (abs_le.mp (he G hG)).1
  linarith
theorem approx_sum {K : Set (Points (k:=k) (J:=J))} {U L : Bounds (k:=k) (J:=J)}
    {ι : Type*} (P : ι→Points (k:=k) (J:=J)→ℝ)
    (ha : ∀ t,Approx K U L (P t)) (s : Finset ι) :
    Approx K U L (fun F=>∑ t∈s,P t F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨([],[]),by simp [isTest,allowed,linear],by intro F hF; simp [value,linear,he.le]⟩
  | @insert t s ht ih =>
    simpa only [Finset.sum_insert ht] using approx_add (ha t) ih
theorem select_approx (K : Set (Points (k:=k) (J:=J))) (hK : IsCompact K) (hne : K.Nonempty)
    (U L : Bounds (k:=k) (J:=J))
    (hnot : ∀ T, isTest U L T → ∃F∈K,value T F≤0)
    {ι : Type*} (P : ι→Points (k:=k) (J:=J)→ℝ)
    (D : Points (k:=k) (J:=J)→ℝ)
    (hD : Approx K U L D) (hcD : ContinuousOn D K)
    (hP : ∀ t,Approx K U L (P t)) (hcP : ∀ t,ContinuousOn (P t) K)
    (hn : ∀ t F,F∈K → 0≤P t F) :
    ∃ F∈K,(∀ t,P t F=0) ∧ D F≤0 := by
  apply simultaneous K hK D P hcD hcP hn
  intro s j
  exact approx_nonpos hK hne hnot (approx_add hD (approx_scl (approx_sum P hP s) j (by positivity)))
    (hcD.add (continuousOn_const.mul (continuousOn_finsetSum _ fun t _=>hcP t)))

end Literal
end
end SelectionCompact
namespace SelectionApprox
open scoped BigOperators
noncomputable section
variable {E F : Type*}
def sumVals (l : List E) (f : E→ℝ) : ℝ := (l.map f).sum
def weighted (l : List (E×ℝ)) (f : E→ℝ) : ℝ := (l.map fun p=>p.2*f p.1).sum
def rounded (n : ℕ) (l : List (E×ℝ)) : List E :=
  l.flatMap fun p=>List.replicate ⌊(n:ℝ)*p.2⌋₊ p.1

theorem rounded_allowed (n : ℕ) (l : List (E×ℝ)) (A : Set E)
    (h : ∀ t∈l, t.1∈A) : ∀ e∈rounded n l, e∈A := by
  intro e he
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
  have he' := List.eq_of_mem_replicate he
  rw [he']
  exact h t ht

theorem sumVals_rounded_cons (n : ℕ) (a : E×ℝ) (l : List (E×ℝ)) (f : E→ℝ) :
    sumVals (rounded n (a::l)) f = (⌊(n:ℝ)*a.2⌋₊:ℝ)*f a.1 + sumVals (rounded n l) f := by
  simp [sumVals,rounded,List.sum_replicate,nsmul_eq_mul]

theorem rounded_error (n : ℕ) (l : List (E×ℝ)) (f : E→ℝ)
    (h : ∀ t∈l, 0 ≤ t.2) :
    |(n:ℝ)*weighted l f-sumVals (rounded n l) f| ≤ sumVals (l.map Prod.fst) (fun e=>|f e|) := by
  induction l with
  | nil => simp [weighted,rounded,sumVals]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun t ht=>h t (by simp [ht]))
    rw [sumVals_rounded_cons]
    change |(n:ℝ)*(a.2*f a.1+weighted l f)-
      ((⌊(n:ℝ)*a.2⌋₊:ℝ)*f a.1+sumVals (rounded n l) f)| ≤ |f a.1|+sumVals (l.map Prod.fst) (fun e=>|f e|)
    rw [show (n:ℝ)*(a.2*f a.1+weighted l f)-
      ((⌊(n:ℝ)*a.2⌋₊:ℝ)*f a.1+sumVals (rounded n l) f) =
      ((n:ℝ)*a.2-(⌊(n:ℝ)*a.2⌋₊:ℝ))*f a.1+
        ((n:ℝ)*weighted l f-sumVals (rounded n l) f) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have he := Nat.abs_sub_floor_le (a:=(n:ℝ)*a.2) (by positivity)
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right he (abs_nonneg (f a.1))) hl

theorem rounded_diff_error (n : ℕ) (u l : List (E×ℝ)) (f : E→ℝ)
    (hu : ∀ t∈u, 0 ≤ t.2) (hl : ∀ t∈l, 0 ≤ t.2) :
    |(n:ℝ)*(weighted u f-weighted l f)-
      (sumVals (rounded n u) f-sumVals (rounded n l) f)| ≤
      sumVals (u.map Prod.fst ++ l.map Prod.fst) (fun e=>|f e|) := by
  have hU := rounded_error n u f hu
  have hL := rounded_error n l f hl
  rw [show (n:ℝ)*(weighted u f-weighted l f)-
      (sumVals (rounded n u) f-sumVals (rounded n l) f)=
      ((n:ℝ)*weighted u f-sumVals (rounded n u) f)-
      ((n:ℝ)*weighted l f-sumVals (rounded n l) f) by ring]
  have hh : |(n:ℝ)*weighted u f-sumVals (rounded n u) f - ((n:ℝ)*weighted l f-sumVals (rounded n l) f)| ≤ |(n:ℝ)*weighted u f-sumVals (rounded n u) f|+|(n:ℝ)*weighted l f-sumVals (rounded n l) f| := by
    rw [sub_eq_add_neg ((n:ℝ)*weighted u f-sumVals (rounded n u) f)]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  exact hh.trans (by simpa [sumVals] using add_le_add hU hL)

variable [TopologicalSpace F]
theorem continuous_weighted (K : Set F) (v : F→E→ℝ) (l : List (E×ℝ))
    (h : ∀ t∈l, ContinuousOn (fun x=>v x t.1) K) :
    ContinuousOn (fun x=>weighted l (v x)) K := by
  induction l with
  | nil => exact continuousOn_const
  | cons t l ih =>
    exact (continuousOn_const.mul (h t (by simp))).add (ih fun p hp=>h p (by simp [hp]))

theorem continuous_abs_sum (K : Set F) (v : F→E→ℝ) (l : List E)
    (h : ∀ t∈l, ContinuousOn (fun x=>v x t) K) :
    ContinuousOn (fun x=>sumVals l (fun e=>|v x e|)) K := by
  induction l with
  | nil => exact continuousOn_const
  | cons t l ih =>
    exact (h t (by simp)).abs.add (ih fun p hp=>h p (by simp [hp]))

theorem strict_to_lists (K : Set F) (hK : IsCompact K) (hne : K.Nonempty)
    (v : F→E→ℝ) (β : E→ℝ) (U L : Set E)
    (u l : List (E×ℝ))
    (hU : ∀ t∈u, t.1∈U ∧ 0 ≤ t.2) (hL : ∀ t∈l, t.1∈L ∧ 0 ≤ t.2)
    (hc : ∀ e∈U∪L, ContinuousOn (fun x=>v x e) K)
    (hpos : ∀ x∈K, 0 < weighted u (v x)-weighted l (v x))
    (hneg : weighted u β-weighted l β < 0) :
    ∃ up low : List E, (∀ e∈up, e∈U) ∧ (∀ e∈low, e∈L) ∧
       (∀ x∈K, sumVals low (v x)<sumVals up (v x)) ∧ sumVals up β<sumVals low β := by
  let entries := u.map Prod.fst ++ l.map Prod.fst
  let δf (x : F) := weighted u (v x)-weighted l (v x)
  have hδc : ContinuousOn δf K := (continuous_weighted K v u (fun t ht=>hc _ (Or.inl (hU t ht).1))).sub
    (continuous_weighted K v l (fun t ht=>hc _ (Or.inr (hL t ht).1)))
  obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn hne hδc
  let δ := δf x₀
  have hδ : 0<δ := hpos x₀ hx₀
  have hentry (e : E) (he : e∈entries) : e∈U∪L := by
    simp only [entries,List.mem_append,List.mem_map] at he
    rcases he with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact Or.inl (hU t ht).1
    · exact Or.inr (hL t ht).1
  obtain ⟨y₀,hy₀,hmax⟩ := hK.exists_isMaxOn hne
    (continuous_abs_sum K v entries (fun e he=>hc e (hentry e he)))
  let H := sumVals entries (fun e=>|v y₀ e|)
  let Hβ := sumVals entries (fun e=>|β e|)
  let ε := -(weighted u β-weighted l β)
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (H/δ) (Hβ/ε))
  have hnδ : H < (n:ℝ)*δ := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hn)
  have hnε : Hβ < (n:ℝ)*ε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨rounded n u,rounded n l,rounded_allowed n u U (fun t ht=>(hU t ht).1),
    rounded_allowed n l L (fun t ht=>(hL t ht).1),?_,?_⟩
  · intro x hx
    have hδx : δ ≤ δf x := hmin hx
    have hh := rounded_diff_error n u l (v x) (fun t ht=>(hU t ht).2) (fun t ht=>(hL t ht).2)
    have hh' := hh.trans (hmax hx)
    have hm := mul_le_mul_of_nonneg_left hδx (Nat.cast_nonneg n)
    dsimp [δf] at hm
    have hx' := le_abs_self ((n:ℝ)*(weighted u (v x)-weighted l (v x))-
      (sumVals (rounded n u) (v x)-sumVals (rounded n l) (v x)))
    linarith
  · have hh := rounded_diff_error n u l β (fun t ht=>(hU t ht).2) (fun t ht=>(hL t ht).2)
    have hx' := neg_le_abs ((n:ℝ)*(weighted u β-weighted l β)-
      (sumVals (rounded n u) β-sumVals (rounded n l) β))
    dsimp [ε,Hβ] at hnε
    linarith

end
end SelectionApprox
namespace SelectionApprox
open scoped BigOperators
noncomputable section
variable {E F : Type*} [TopologicalSpace F]
theorem balanced_to_lists (K : Set F) (hK : IsCompact K) (hne : K.Nonempty)
    (v : F→E→ℝ) (β : E→ℝ) (U L : Set E)
    (u l : List (E×ℝ))
    (hU : ∀ t∈u, t.1∈U ∧ 0 ≤ t.2) (hL : ∀ t∈l, t.1∈L ∧ 0 ≤ t.2)
    (hc : ∀ e∈U∪L, ContinuousOn (fun x=>v x e) K)
    (hpos : ∀ x∈K, 0 < weighted u (v x)-weighted l (v x))
    (hbal : weighted u β=weighted l β) (hanchor : ∃ e∈L, 0<β e) :
    ∃ up low : List E, (∀ e∈up, e∈U) ∧ (∀ e∈low, e∈L) ∧
       (∀ x∈K, sumVals low (v x)<sumVals up (v x)) ∧ sumVals up β<sumVals low β := by
  obtain ⟨e,he,hβe⟩ := hanchor
  let δf (x : F) := weighted u (v x)-weighted l (v x)
  have hδc : ContinuousOn δf K := (continuous_weighted K v u (fun t ht=>hc _ (Or.inl (hU t ht).1))).sub
    (continuous_weighted K v l (fun t ht=>hc _ (Or.inr (hL t ht).1)))
  obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn hne hδc
  let δ := δf x₀
  have hδ : 0<δ := hpos x₀ hx₀
  obtain ⟨y₀,hy₀,hmax⟩ := hK.exists_isMaxOn hne (hc e (Or.inr he)).abs
  let M := |v y₀ e|
  let τ := δ/(2*(M+1))
  have hτ : 0<τ := by dsimp [τ,M]; positivity
  have hM : 0≤M := abs_nonneg _
  have hsmall : τ*M<δ := by
    dsimp [τ]
    have hden : 0<2*(M+1) := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hL' : ∀ t∈((e,τ)::l), t.1∈L ∧ 0 ≤ t.2 := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact ⟨he,hτ.le⟩
    · exact hL t ht
  refine strict_to_lists K hK hne v β U L u ((e,τ)::l) hU hL' hc ?_ ?_
  · intro x hx
    have hδx : δ ≤ δf x := hmin hx
    have hbound : v x e≤M := (le_abs_self _).trans (hmax hx)
    have hm := mul_le_mul_of_nonneg_left hbound hτ.le
    simp only [weighted,List.map_cons,List.sum_cons]
    dsimp [δf,weighted] at hδx
    linarith
  · simp only [weighted,List.map_cons,List.sum_cons]
    have hbal' := hbal
    unfold weighted at hbal'
    nlinarith [mul_pos hτ hβe]

end
end SelectionApprox
namespace SelectionSpectral
open SpectralCompact SelectionApprox
noncomputable section
variable {k J : Type*} [Field k] [Fintype J]
local instance : DecidableEq J := Classical.decEq J
abbrev Points := Quot (@equivalent k J _ _ _)→NNReal
abbrev Entry := Tensor k J×ℝ
abbrev Bounds := Set (Quot (@equivalent k J _ _ _)×ℝ)
def allowed (B : Bounds (k:=k) (J:=J)) : Set (Entry (k:=k) (J:=J)) := {e|(cl e.1,e.2)∈B}
def prodEntries (l : List (Entry (k:=k) (J:=J))) : Tensor k J :=
  l.foldr (fun e acc=>tensorProduct e.1 acc) one
def logValue (F : Points (k:=k) (J:=J)) (e : Entry (k:=k) (J:=J)) : ℝ :=
  Real.log (F (cl e.1):ℝ)

theorem Fpos [Nonempty J] (F : Points (k:=k) (J:=J)) (hF : F∈SpectralCompact.spectrum)
    (U : Tensor k J) (hU : cl U ≠ cl (zero : Tensor k J)) : 0 < (F (cl U):ℝ) := by
  have hU' : U.2≠0 := fun h=>hU ((SeparationTensorBridge.zero_iff U).mpr h)
  have hh := hF.2.2.2.2 U one (SeparationTensorBridge.restrict_one U hU')
  rw [hF.2.1] at hh
  exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast hh)

theorem product_log [Nonempty J] (F : Points (k:=k) (J:=J)) (hF : F∈SpectralCompact.spectrum)
    (l : List (Entry (k:=k) (J:=J))) (hNZ : ∀ e∈l, cl e.1≠cl (zero : Tensor k J)) :
    0 < (F (cl (prodEntries l)):ℝ) ∧
    Real.log (F (cl (prodEntries l)):ℝ)=sumVals l (logValue F) := by
  induction l with
  | nil => simp [prodEntries,hF.2.1,sumVals]
  | cons e l ih =>
    have hp := Fpos F hF e.1 (hNZ e (by simp))
    have ⟨ht,hh⟩ := ih (fun d hd=>hNZ d (by simp [hd]))
    change 0 < (F (cl (tensorProduct e.1 (prodEntries l))):ℝ) ∧
      Real.log (F (cl (tensorProduct e.1 (prodEntries l))):ℝ)=logValue F e+sumVals l (logValue F)
    rw [hF.2.2.2.1,NNReal.coe_mul,Real.log_mul hp.ne' ht.ne',hh]
    exact ⟨mul_pos hp ht,rfl⟩

theorem log_continuous [Nonempty J] (K : Set (Points (k:=k) (J:=J))) (hK : K⊆SpectralCompact.spectrum)
    (e : Entry (k:=k) (J:=J)) (hNZ : cl e.1≠cl (zero : Tensor k J)) :
    ContinuousOn (fun F=>logValue F e) K := by
  have h : Continuous (fun F : Points (k:=k) (J:=J)=>(F (cl e.1):ℝ)) :=
    NNReal.continuous_coe.comp (continuous_apply _)
  exact h.continuousOn.log (fun F hF=>(Fpos F (hK hF) e.1 hNZ).ne')

theorem eliminate_balanced (hJ : 2 ≤ Fintype.card J)
    (K : Set (Points (k:=k) (J:=J))) (hK : IsCompact K) (hne : K.Nonempty) (hSpec : K⊆SpectralCompact.spectrum)
    (upper lower : Bounds (k:=k) (J:=J))
    (hNZ : ∀ e∈upper∪lower, e.1≠cl (zero : Tensor k J))
    (ha : ∃ e∈lower, 0 < e.2)
    (hcompare :
      (∀ U L : List (Entry (k:=k) (J:=J)), (∀ e∈U, e∈allowed upper) → (∀ e∈L,e∈allowed lower) →
        (∀ F∈K, F (cl (prodEntries L)) < F (cl (prodEntries U))) →
        sumVals L Prod.snd ≤ sumVals U Prod.snd) ∨
      (K=SpectralCompact.spectrum ∧ ∀ U L : List (Entry (k:=k) (J:=J)), (∀ e∈U,e∈allowed upper) → (∀ e∈L,e∈allowed lower) →
        (∃ C : Nat, 1 ≤ C ∧ ∀ j : Nat, 1 ≤ j →
          restricts (tensorProduct (D C) (StrictTensor.power (prodEntries U) j)) (StrictTensor.power (prodEntries L) j)) →
        sumVals L Prod.snd ≤ sumVals U Prod.snd))
    (u l : List (Entry (k:=k) (J:=J)×ℝ))
    (hU : ∀ t∈u, t.1∈allowed upper ∧ 0 ≤ t.2)
    (hL : ∀ t∈l, t.1∈allowed lower ∧ 0 ≤ t.2)
    (hbal : weighted u Prod.snd=weighted l Prod.snd) :
    ¬∀ F∈K, 0 < weighted u (logValue F)-weighted l (logValue F) := by
  classical
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  intro hpos
  have hc : ∀ e∈allowed upper∪allowed lower, ContinuousOn (fun F=>logValue F e) K := by
    intro e he
    apply log_continuous K hSpec e
    exact hNZ _ he
  have hanchor : ∃ e∈allowed lower, 0 < e.2 := by
    obtain ⟨⟨c,b⟩,hcl,hb⟩ := ha
    induction c using Quot.inductionOn with
    | _ X => exact ⟨(X,b),hcl,hb⟩
  obtain ⟨up,low,hu,hl,hlog,hb⟩ := balanced_to_lists K hK hne logValue Prod.snd
    (allowed upper) (allowed lower) u l hU hL hc hpos hbal hanchor
  have huNZ : ∀ e∈up, cl e.1≠cl (zero : Tensor k J) := fun e he=>hNZ _ (Or.inl (hu e he))
  have hlNZ : ∀ e∈low, cl e.1≠cl (zero : Tensor k J) := fun e he=>hNZ _ (Or.inr (hl e he))
  have hstrict (F : Points (k:=k) (J:=J)) (hF : F∈K) :
      F (cl (prodEntries low)) < F (cl (prodEntries up)) := by
    obtain ⟨hpL,hlogL⟩ := product_log F (hSpec hF) low hlNZ
    obtain ⟨hpU,hlogU⟩ := product_log F (hSpec hF) up huNZ
    have hh := hlog F hF
    rw [← hlogL,← hlogU] at hh
    exact_mod_cast (Real.log_lt_log_iff hpL hpU).mp hh
  rcases hcompare with hcmp|⟨hKe,hcmp⟩
  · exact (not_lt_of_ge (hcmp up low hu hl hstrict)) hb
  · obtain ⟨F,hF⟩ := hne
    have hU0 : cl (prodEntries up)≠cl (zero : Tensor k J) := by
      intro h
      have hp := (product_log F (hSpec hF) up huNZ).1
      rw [h,(hSpec hF).1,NNReal.coe_zero] at hp
      exact (lt_irrefl _ hp)
    have hL0 : cl (prodEntries low)≠cl (zero : Tensor k J) := by
      intro h
      have hp := (product_log F (hSpec hF) low hlNZ).1
      rw [h,(hSpec hF).1,NNReal.coe_zero] at hp
      exact (lt_irrefl _ hp)
    have hcmp' := StrictComparison k J hJ (prodEntries up) (prodEntries low) hU0 hL0
      (fun F hF=>hstrict F (hKe.symm ▸ hF))
    exact (not_lt_of_ge (hcmp up low hu hl hcmp')) hb
end
end SelectionSpectral

namespace SelBridge
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
variable (B : Finset J) (S : Subfield k)
abbrev QS := Quot (equivalent (k:=↥S) ↥B)
abbrev T := Tensor (k:=↥S) ↥B
variable [Nonempty ↥B]
def nz (X : T B S) := tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)
def hv (H : QS B S → ℝ) (X : T B S) := H (tensorClass ↥B X)
def w (H : QS B S → ℝ) := hv B S H (diag B S 2)/Real.log 2
lemma Hdiag (H : QS B S → ℝ) : hv B S H (diag B S 2) = w B S H * Real.log 2 := by
  unfold w
  exact (div_mul_cancel₀ _ SelScalar.Lpos.ne').symm
lemma power_G (G : QS B S → NNReal) (hG : isSpectral ↥B G) (X : T B S) (a : Nat) :
    G (tensorClass ↥B (power B S X a)) = G (tensorClass ↥B X)^a := by
  induction a with
  | zero => exact hG.2.1
  | succ a ih =>
    change G (tensorClass ↥B (tensorProduct ↥B (power B S X a) X)) = _
    rw [hG.2.2.2.1,ih,pow_succ]
lemma G_pos (G : QS B S → NNReal) (hG : isSpectral ↥B G) (X : T B S) (hX : nz B S X) :
    0 < (G (tensorClass ↥B X):ℝ) := by
  have h := SWDiagonal.positive_nonzero G hG X (fun hz => hX ((SWDiagonal.zero_iff _).2 hz))
  exact_mod_cast zero_lt_one.trans_le h
lemma power_nz (G : QS B S → NNReal) (hG : isSpectral ↥B G) (X : T B S) (hX : nz B S X) (a : Nat) :
    nz B S (power B S X a) := by
  intro hz
  have h := power_G B S G hG X a
  rw [hz,hG.1] at h
  exact (pow_ne_zero _ (by exact_mod_cast (G_pos B S G hG X hX).ne') h.symm)
lemma Hnonneg (H : QS B S → ℝ) (hw : 0<w B S H) (G : QS B S → NNReal) (hG : isSpectral ↥B G)
    (hn : ∀ X, nz B S X → Real.log (G (tensorClass ↥B X):ℝ) = hv B S H X / w B S H)
    (X : T B S) (hX : nz B S X) : 0≤hv B S H X := by
  have h := SWDiagonal.positive_nonzero G hG X (fun hz => hX ((SWDiagonal.zero_iff _).2 hz))
  have hl : 0 ≤ Real.log (G (tensorClass ↥B X):ℝ) := Real.log_nonneg (by exact_mod_cast h)
  rw [hn X hX] at hl
  exact (div_nonneg_iff.mp hl).elim And.left (fun h => (False.elim (hw.not_ge h.2)))
lemma Hpow (H : QS B S → ℝ) (hw : 0<w B S H) (G : QS B S → NNReal) (hG : isSpectral ↥B G)
    (hn : ∀ X, nz B S X → Real.log (G (tensorClass ↥B X):ℝ) = hv B S H X / w B S H)
    (X : T B S) (hX : nz B S X) (a : Nat) : hv B S H (power B S X a) = (a:ℝ)*hv B S H X := by
  have h := hn (power B S X a) (power_nz B S G hG X hX a)
  rw [power_G B S G hG,NNReal.coe_pow,Real.log_pow,hn X hX] at h
  field_simp [hw.ne'] at h
  nlinarith
lemma Hsum (H : QS B S → ℝ) (hw : 0<w B S H) (G : QS B S → NNReal) (hG : isSpectral ↥B G)
    (hn : ∀ X, nz B S X → Real.log (G (tensorClass ↥B X):ℝ) = hv B S H X / w B S H)
    (X Y : T B S) (hX : nz B S X) (hY : nz B S Y) :
    hv B S H (directSum ↥B X Y) =
      w B S H * Real.log (Real.exp (hv B S H X/w B S H)+Real.exp (hv B S H Y/w B S H)) := by
  have h := hn (directSum ↥B X Y) (EVDTensor.sum_nonzero _ _ hX)
  rw [hG.2.2.1,NNReal.coe_add] at h
  have he (Z : T B S) (hZ : nz B S Z) : (G (tensorClass ↥B Z):ℝ) = Real.exp (hv B S H Z/w B S H) := by
    rw [← hn Z hZ,Real.exp_log (G_pos B S G hG Z hZ)]
  rw [he X hX,he Y hY] at h
  field_simp [hw.ne'] at h
  linarith
def HA (H : QS B S → ℝ) (X Y : T B S) :=
  hv B S H (directSum ↥B X Y)-hv B S H (diag B S 2)-(1/2:ℝ)*(hv B S H X+hv B S H Y)
lemma HA_center (H : QS B S → ℝ) (hw : 0<w B S H) (G : QS B S → NNReal) (hG : isSpectral ↥B G)
    (hn : ∀ X, nz B S X → Real.log (G (tensorClass ↥B X):ℝ) = hv B S H X / w B S H)
    (X Y : T B S) (hX : nz B S X) (hY : nz B S Y) :
    HA B S H X Y = EVDScalar.centered (w B S H) (hv B S H X) (hv B S H Y) 1 := by
  rw [HA,Hsum B S H hw G hG hn X Y hX hY,Hdiag]
  unfold EVDScalar.centered
  simp only [Nat.cast_one,one_mul]
  rw [Real.log_div (by positivity : (Real.exp (hv B S H X / w B S H) + Real.exp (hv B S H Y / w B S H)) ≠ 0) (by norm_num)]
  ring
end SelBridge

namespace SelBridge
open SpectralWidthBase
open SelectionCompact.Literal
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J] [Nonempty J]
variable (B : Finset J) (S : Subfield k) [Nonempty ↥B]
def lF (F : Points (k:=k) (J:=J)) (X : T B S) := SpectralWidthBase.logValue F (extT B S X)
def dev (H : QS B S → ℝ) (X : T B S) (F : Points (k:=k) (J:=J)) :=
  abs (lF B S F X - width F B * hv B S H X / w B S H)
def Atest (H : QS B S → ℝ) (X Y : T B S) : Test (k:=k) (J:=J) :=
  ([((extT B S (directSum ↥B X Y),hv B S H (directSum ↥B X Y)),1)],
    [((extT B S (diag B S 2),hv B S H (diag B S 2)),1+HA B S H X Y/(w B S H*Real.log 2)),
    ((extT B S X,hv B S H X),1/2),((extT B S Y,hv B S H Y),1/2)])
lemma Atest_valid (H : QS B S → ℝ) (hw : 0<w B S H) (X Y : T B S)
    (hHA : 0≤HA B S H X Y) (hX : nz B S X) (hY : nz B S Y)
    (upper lower : Bounds (k:=k) (J:=J))
    (hb : ∀ Z, nz B S Z → (tensorClass J (extT B S Z),hv B S H Z)∈upper ∧
      (tensorClass J (extT B S Z),hv B S H Z)∈lower) :
    isTest upper lower (Atest B S H X Y) := by
  have hS := hb (directSum ↥B X Y) (EVDTensor.sum_nonzero _ _ hX)
  have hD := hb (diag B S 2) (diag_nz B S 2 (by decide))
  have hx := hb X hX
  have hy := hb Y hY
  have hden : 0<w B S H*Real.log 2 := mul_pos hw SelScalar.Lpos
  have hcoef : 0≤1+HA B S H X Y/(w B S H*Real.log 2) := by positivity
  unfold isTest
  refine ⟨?_,?_,?_⟩
  · simp [Atest,allowed]
    exact hS.1
  · simp [Atest,allowed,hcoef]
    exact ⟨hD.2,hx.2,hy.2⟩
  · simp [Atest,linear]
    rw [Hdiag]
    unfold HA
    rw [Hdiag]
    field_simp [hw.ne',SelScalar.Lpos.ne'] <;> ring

lemma Atest_value (H : QS B S → ℝ) (hw : 0<w B S H) (X Y : T B S) (F : Points (k:=k) (J:=J)) :
    value (Atest B S H X Y) F =
      EVDAssembly.A F B (coeT B S X) (coeT B S Y) - HA B S H X Y*width F B/w B S H := by
  unfold value Atest linear
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul]
  change lF B S F (directSum ↥B X Y) - ((1+HA B S H X Y/(w B S H*Real.log 2))*lF B S F (diag B S 2) +
    ((1/2:ℝ)*lF B S F X+(1/2:ℝ)*lF B S F Y)) = _
  unfold lF extT EVDAssembly.A
  rw [coe_sum]
  change _ = _
  have he : embed B (coeT B S (diag B S 2)) = SpectralWidthBase.diagonal B 2 := ext_diag B S 2
  rw [he]
  have hd : SpectralWidthBase.logValue F (SpectralWidthBase.diagonal B 2) = width F B * Real.log 2 := EVDAssembly.log_diag F B
  rw [hd]
  field_simp [hw.ne',SelScalar.Lpos.ne'] <;> ring

lemma Fpow (F : Points (k:=k) (J:=J)) (hF : isSpectral J F)
    (X : T B S) (a : Nat) : lF B S F (power B S X a) = (a:ℝ)*lF B S F X := by
  unfold lF extT
  rw [coe_power,EVDAssembly.log_power F B hF]
lemma Fdiag (F : Points (k:=k) (J:=J)) :
    lF B S F (diag B S 2) = width F B*Real.log 2 := by
  unfold lF
  rw [ext_diag]
  exact EVDAssembly.log_diag F B

lemma Acenter_F (hJ : 2≤Fintype.card J) (F : Points (k:=k) (J:=J)) (hF : isSpectral J F)
    (hB : B.Nonempty) (hs : 0<width F B) (X Y : T B S) (hX : nz B S X) (hY : nz B S Y) :
    EVDAssembly.A F B (coeT B S X) (coeT B S Y) =
      EVDScalar.centered (width F B) (lF B S F X) (lF B S F Y) 1 := by
  rw [EVDAssembly.A_formula F B hJ hF hB hs _ _ (coe_nz B S X hX) (coe_nz B S Y hY)]
  unfold EVDScalar.centered lF extT
  simp only [Nat.cast_one,one_mul]
  rw [Real.log_div (by positivity : Real.exp _+Real.exp _ ≠ 0) (by norm_num)]
  ring

lemma dev_approx (hJ : 2≤Fintype.card J) (K : Set (Points (k:=k) (J:=J)))
    (hSpec : K⊆SpectralCompact.spectrum)
    (upper lower : Bounds (k:=k) (J:=J)) (hB : B.Nonempty)
    (H : QS B S → ℝ) (hw : 0<w B S H) (G : QS B S → NNReal) (hG : isSpectral ↥B G)
    (hn : ∀ X, nz B S X → Real.log (G (tensorClass ↥B X):ℝ)=hv B S H X/w B S H)
    (hb : ∀ Z, nz B S Z → (tensorClass J (extT B S Z),hv B S H Z)∈upper ∧
      (tensorClass J (extT B S Z),hv B S H Z)∈lower)
    (X : T B S) (hX : nz B S X) : Approx K upper lower (dev B S H X) := by
  intro ε hε
  obtain ⟨a,ha⟩ := exists_nat_gt (max 1 (4*SelScalar.L/ε))
  have ha' : 0<a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans ha.le))
  have haR : 0<(a:ℝ) := by exact_mod_cast ha'
  let b := SelScalar.b (w B S H) (hv B S H X) a
  let U := power B S X a
  let V := power B S (diag B S 2) b
  have hUn : nz B S U := power_nz B S G hG X hX a
  have hVn : nz B S V := power_nz B S G hG _ (diag_nz B S 2 (by decide)) b
  have hHA := HA_center B S H hw G hG hn U V hUn hVn
  have hHU := Hpow B S H hw G hG hn X hX a
  have hHV := Hpow B S H hw G hG hn (diag B S 2) (diag_nz B S 2 (by decide)) b
  rw [Hdiag] at hHV
  have hnon : 0≤HA B S H U V := by
    rw [hHA]
    exact (SelScalar.center_bound hw).1
  let T := scl (2/(a:ℝ)) (Atest B S H U V)
  refine ⟨T,test_scl _ _ _ _ (by positivity) (Atest_valid B S H hw U V hnon hUn hVn upper lower hb),?_⟩
  intro F hFK
  have hF : isSpectral J F := hSpec hFK
  have hσ := EVDAssembly.width_nonneg F B hF
  have hmax := width_le_one B F hF hB
  change abs (value T F-dev B S H X F) ≤ ε
  rw [value_scl,Atest_value B S H hw U V]
  rcases eq_or_lt_of_le hσ with hzero|hpos
  · have hz := ((SWEndpoint.finish hJ F hF).1 B hB).2.1 hzero.symm
    have hx0 : lF B S F X = 0 := hz _ (coe_nz B S X hX)
    rw [EVDAssembly.A_zero_width F B hJ hF hB hzero.symm _ _ (coe_nz B S U hUn) (coe_nz B S V hVn)]
    simp [dev,hzero.symm,hx0,hε.le]
  · rw [Acenter_F B S hJ F hF hB hpos U V hUn hVn,hHA]
    have hFU := Fpow B S F hF X a
    have hFV := Fpow B S F hF (diag B S 2) b
    rw [Fdiag] at hFV
    change lF B S F U = _ at hFU
    change lF B S F V = _ at hFV
    change hv B S H U = _ at hHU
    change hv B S H V = _ at hHV
    rw [hFU,hFV,hHU,hHV]
    change abs (SelScalar.test (w B S H) (hv B S H X) (width F B) (lF B S F X) a-dev B S H X F) ≤ ε
    have he := SelScalar.test_error (x:=lF B S F X) hw (Hnonneg B S H hw G hG hn X hX) hpos hmax a ha'
    apply he.trans
    apply (div_le_iff₀ haR).2
    have h := lt_of_le_of_lt (le_max_right 1 (4*SelScalar.L/ε)) ha
    exact ((div_lt_iff₀ hε).1 h).le.trans_eq (mul_comm _ _)
end SelBridge


end
end
set_option maxHeartbeats 2000000
noncomputable section

namespace SelFinish
open SelectionCompact.Literal SpectralCompact
open scoped BigOperators
theorem finish : 
∀ (k : Type*) (J : Type*) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (R : Type _) (I : Type _) :=
    Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → R
  let restricts (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) R,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) :=
    restricts R I U V ∧ restricts R I V U
  let tensorClass (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] := _root_.Quot.mk (equivalent R I)
  let zero (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 0, fun _ => 0⟩
  let one (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 1, fun _ => 1⟩
  let directSum (R : Type _) (I : Type _) [_root_.Field R] [_root_.Fintype I]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (R : Type _) (I : Type _) [_root_.Field R]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower (X : Tensor k J) (j : _root_.Nat) : Tensor k J :=
    _root_.Nat.rec (one k J) (fun _ power => tensorProduct k J power X) j
  let diagonal (R : Type _) (I : Type _) [_root_.Field R]
      (r : _root_.Nat) : Tensor R I :=
    ⟨fun _ => r, fun x =>
      @_root_.ite R (∀ i j : I, x i = x j) (_root_.Classical.propDecidable _) 1 0⟩
  let extendTensor (B : _root_.Finset J) (S : _root_.Subfield k)
      (X : Tensor ↥S ↥B) : Tensor k J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x =>
      (X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val)) : k)⟩
  let isSpectral (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent R I) → _root_.NNReal) : Prop :=
    F (tensorClass R I (zero R I)) = 0 ∧
    F (tensorClass R I (one R I)) = 1 ∧
    (∀ U V : Tensor R I, F (tensorClass R I (directSum R I U V)) =
      F (tensorClass R I U) + F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, F (tensorClass R I (tensorProduct R I U V)) =
      F (tensorClass R I U) * F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, restricts R I U V → F (tensorClass R I V) ≤ F (tensorClass R I U))
  let Points := _root_.Quot (equivalent k J) → _root_.NNReal
  let spectrum : _root_.Set Points := {F | isSpectral k J F}
  let logValue (F : Points) (X : Tensor k J) : _root_.Real :=
    _root_.Real.log (F (tensorClass k J X) : _root_.Real)
  let nonzero (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (X : Tensor R I) : Prop :=
    tensorClass R I X ≠ tensorClass R I (zero R I)
  let Bounds := _root_.Set (_root_.Quot (equivalent k J) × _root_.Real)
  let Entry := Tensor k J × _root_.Real
  let followsBounds (entries : _root_.List Entry) (bounds : Bounds) : Prop :=
    ∀ e ∈ entries, (tensorClass k J e.1, e.2) ∈ bounds
  let product (entries : _root_.List Entry) : Tensor k J :=
    _root_.List.foldr (fun e acc => tensorProduct k J e.1 acc) (one k J) entries
  let boundSum (entries : _root_.List Entry) : _root_.Real :=
    _root_.List.sum (_root_.List.map (fun e => e.2) entries)
  let Term := Entry × _root_.Real
  let hasAllowedTerms (terms : _root_.List Term) (bounds : Bounds) : Prop :=
    ∀ t ∈ terms, (tensorClass k J t.1.1, t.1.2) ∈ bounds ∧ 0 ≤ t.2
  let linearCombination (terms : _root_.List Term) (f : Entry → _root_.Real) :
      _root_.Real :=
    _root_.List.sum (_root_.List.map (fun t => t.2 * f t.1) terms)
  let Test := _root_.List Term × _root_.List Term
  let isTest (upper lower : Bounds) (T : Test) : Prop :=
    hasAllowedTerms T.1 upper ∧ hasAllowedTerms T.2 lower ∧
    linearCombination T.1 (fun e => e.2) = linearCombination T.2 (fun e => e.2)
  let testValue (T : Test) (F : Points) : _root_.Real :=
    linearCombination T.1 (fun e => logValue F e.1) -
      linearCombination T.2 (fun e => logValue F e.1)
  ∀ (K : _root_.Set Points) (upper lower : Bounds),
    _root_.Set.Nonempty K → _root_.IsCompact K → K ⊆ spectrum →
    (∀ e ∈ upper ∪ lower, e.1 ≠ tensorClass k J (zero k J)) →
    (∃ e ∈ lower, 0 < e.2) →
    ((∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
        (∀ F ∈ K, F (tensorClass k J (product L)) < F (tensorClass k J (product U))) →
        boundSum L ≤ boundSum U) ∨
      (K = spectrum ∧
        ∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
          (∃ C : _root_.Nat, 1 ≤ C ∧ ∀ j : _root_.Nat, 1 ≤ j →
            restricts k J
              (tensorProduct k J (diagonal k J C) (tensorPower (product U) j))
              (tensorPower (product L) j)) →
          boundSum L ≤ boundSum U)) →
    ∀ (tests : _root_.Set Test) (D : Test), isTest upper lower D →
      (∀ T ∈ tests, isTest upper lower T ∧ ∀ F ∈ K, 0 ≤ testValue T F) →
      ∃ F ∈ K, (∀ T ∈ tests, testValue T F = 0) ∧ testValue D F ≤ 0 ∧
        ∀ (B : _root_.Finset J) (S : _root_.Subfield k)
          (H : _root_.Quot (equivalent ↥S ↥B) → _root_.Real),
          _root_.Finset.Nonempty B →
          let w := H (tensorClass ↥S ↥B (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          let widthF := logValue F (extendTensor B S (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          0 < w →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            let e := (tensorClass k J (extendTensor B S X), H (tensorClass ↥S ↥B X))
            e ∈ upper ∧ e ∈ lower) →
          (∃ G : _root_.Quot (equivalent ↥S ↥B) → _root_.NNReal, isSpectral ↥S ↥B G ∧
            ∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
              _root_.Real.log (G (tensorClass ↥S ↥B X) : _root_.Real) =
                H (tensorClass ↥S ↥B X) / w) →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            logValue F (extendTensor B S X) = widthF * H (tensorClass ↥S ↥B X) / w) := by
  intro k J _ _ hJ
  letI : DecidableEq J := Classical.decEq J
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  intro K U L hne hK hspec hnz hAnchor hcmp tests D hD htests
  have hnot : ∀ T : Test (k:=k) (J:=J), isTest U L T → ∃ F∈K, value T F≤0 := by
    intro T hT
    have hcmp' :
      (∀ up low : List (SelectionSpectral.Entry (k:=k) (J:=J)), (∀ e∈up,e∈SelectionSpectral.allowed U) →
        (∀ e∈low,e∈SelectionSpectral.allowed L) →
        (∀ F∈K,F (cl (SelectionSpectral.prodEntries low)) < F (cl (SelectionSpectral.prodEntries up))) →
        SelectionApprox.sumVals low Prod.snd ≤ SelectionApprox.sumVals up Prod.snd) ∨
      (K=SpectralCompact.spectrum ∧ ∀ up low : List (SelectionSpectral.Entry (k:=k) (J:=J)),
        (∀ e∈up,e∈SelectionSpectral.allowed U) → (∀ e∈low,e∈SelectionSpectral.allowed L) →
        (∃ C : Nat, 1≤C ∧ ∀ j : Nat,1≤j →
          SpectralCompact.restricts (SpectralCompact.tensorProduct (SpectralCompact.D C)
            (StrictTensor.power (SelectionSpectral.prodEntries up) j))
            (StrictTensor.power (SelectionSpectral.prodEntries low) j)) →
        SelectionApprox.sumVals low Prod.snd ≤ SelectionApprox.sumVals up Prod.snd) := by
      rcases hcmp with ha|⟨hKe,hb⟩
      · exact Or.inl ha
      · refine Or.inr ⟨hKe,?_⟩
        intro up low hu hl hC
        apply hb up low hu hl
        obtain ⟨C,hC,hp⟩ := hC
        refine ⟨C,hC,?_⟩
        intro j hj
        have hd : (⟨fun _=>C,fun x=>@ite k (∀ i j:J,x i=x j) (Classical.propDecidable _) 1 0⟩ : Tensor k J) = SpectralCompact.D C := by
          unfold SpectralCompact.D
          congr 1
          funext x
          by_cases hx : ∀ i j:J,x i=x j <;> simp [hx]
        change SpectralCompact.restricts (SpectralCompact.tensorProduct
          (⟨fun _=>C,fun x=>@ite k (∀ i j:J,x i=x j) (Classical.propDecidable _) 1 0⟩ : Tensor k J)
          (StrictTensor.power (SelectionSpectral.prodEntries up) j))
          (StrictTensor.power (SelectionSpectral.prodEntries low) j)
        rw [hd]
        exact hp j hj
    have hn := SelectionSpectral.eliminate_balanced hJ K hK hne hspec U L hnz hAnchor hcmp' T.1 T.2 hT.1 hT.2.1 hT.2.2
    push_neg at hn
    exact hn
  let I := {f : Points (k:=k) (J:=J) → ℝ // Approx K U L f ∧ ContinuousOn f K ∧ ∀ F∈K,0≤f F}
  have hDc : ContinuousOn (value D) K := test_cont K hspec U L hnz D hD
  obtain ⟨F,hF,hzero,hDv⟩ := select_approx K hK hne U L hnot (fun t:I=>t.val) (value D)
    (approx_test K U L D hD) hDc (fun t=>t.property.1) (fun t=>t.property.2.1) (fun t=>t.property.2.2)
  refine ⟨F,hF,?_,hDv,?_⟩
  · intro T hT
    have hh := htests T hT
    exact hzero ⟨value T,approx_test K U L T hh.1,test_cont K hspec U L hnz T hh.1,hh.2⟩
  · intro B S H hB hw hb hG X hX
    letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
    obtain ⟨G,hG,hn⟩ := hG
    have hwb : 0 < SelBridge.w B S H := hw
    have hb' (Z : SelBridge.T B S) (hZ : SelBridge.nz B S Z) :
        (SpectralWidthBase.tensorClass J (SelBridge.extT B S Z),SelBridge.hv B S H Z)∈U ∧
        (SpectralWidthBase.tensorClass J (SelBridge.extT B S Z),SelBridge.hv B S H Z)∈L := hb Z hZ
    have hn' (Z : SelBridge.T B S) (hZ : SelBridge.nz B S Z) :
        Real.log (G (SpectralWidthBase.tensorClass ↥B Z):ℝ) =
        SelBridge.hv B S H Z/SelBridge.w B S H := hn Z hZ
    have ha := SelBridge.dev_approx B S hJ K hspec U L hB H hwb G hG hn' hb' X hX
    have hcX := log_cont K hspec (SelBridge.extT B S X) (hnz _ (Or.inl (hb' X hX).1))
    have hdNZ := SelBridge.diag_nz B S 2 (by decide)
    have hcD := log_cont K hspec (SelBridge.extT B S (SelBridge.diag B S 2)) (hnz _ (Or.inl (hb' _ hdNZ).1))
    have hcW : ContinuousOn (fun F : Points (k:=k) (J:=J) => SpectralWidthBase.width F B) K := by
      have hW (F : Points (k:=k) (J:=J)) : SpectralWidthBase.width F B =
          SelectionCompact.Literal.logValue F (SelBridge.extT B S (SelBridge.diag B S 2))/Real.log 2 := by
        unfold SpectralWidthBase.width
        rw [SelBridge.ext_diag]
        rfl
      simp_rw [hW]
      exact hcD.div_const _
    have hc : ContinuousOn (SelBridge.dev B S H X) K :=
      (hcX.sub ((hcW.mul continuousOn_const).div_const _)).abs
    have he := hzero ⟨SelBridge.dev B S H X,ha,hc,fun F hF=>abs_nonneg _⟩
    have hEq := sub_eq_zero.mp (abs_eq_zero.mp he)
    have hwF : SpectralWidthBase.logValue F (SelBridge.extT B S (SelBridge.diag B S 2))/Real.log 2 = SpectralWidthBase.width F B := by
      rw [SelBridge.ext_diag]
      rfl
    change SelBridge.lF B S F X = (SpectralWidthBase.logValue F (SelBridge.extT B S (SelBridge.diag B S 2))/Real.log 2) * SelBridge.hv B S H X / SelBridge.w B S H
    rw [hwF]
    exact hEq
end SelFinish


theorem Selection : (
∀ (k : Type*) (J : Type*) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (R : Type _) (I : Type _) :=
    Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → R
  let restricts (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) R,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) :=
    restricts R I U V ∧ restricts R I V U
  let tensorClass (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] := _root_.Quot.mk (equivalent R I)
  let zero (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 0, fun _ => 0⟩
  let one (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 1, fun _ => 1⟩
  let directSum (R : Type _) (I : Type _) [_root_.Field R] [_root_.Fintype I]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (R : Type _) (I : Type _) [_root_.Field R]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower (X : Tensor k J) (j : _root_.Nat) : Tensor k J :=
    _root_.Nat.rec (one k J) (fun _ power => tensorProduct k J power X) j
  let diagonal (R : Type _) (I : Type _) [_root_.Field R]
      (r : _root_.Nat) : Tensor R I :=
    ⟨fun _ => r, fun x =>
      @_root_.ite R (∀ i j : I, x i = x j) (_root_.Classical.propDecidable _) 1 0⟩
  let extendTensor (B : _root_.Finset J) (S : _root_.Subfield k)
      (X : Tensor ↥S ↥B) : Tensor k J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x =>
      (X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val)) : k)⟩
  let isSpectral (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent R I) → _root_.NNReal) : Prop :=
    F (tensorClass R I (zero R I)) = 0 ∧
    F (tensorClass R I (one R I)) = 1 ∧
    (∀ U V : Tensor R I, F (tensorClass R I (directSum R I U V)) =
      F (tensorClass R I U) + F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, F (tensorClass R I (tensorProduct R I U V)) =
      F (tensorClass R I U) * F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, restricts R I U V → F (tensorClass R I V) ≤ F (tensorClass R I U))
  let Points := _root_.Quot (equivalent k J) → _root_.NNReal
  let spectrum : _root_.Set Points := {F | isSpectral k J F}
  let logValue (F : Points) (X : Tensor k J) : _root_.Real :=
    _root_.Real.log (F (tensorClass k J X) : _root_.Real)
  let nonzero (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (X : Tensor R I) : Prop :=
    tensorClass R I X ≠ tensorClass R I (zero R I)
  let Bounds := _root_.Set (_root_.Quot (equivalent k J) × _root_.Real)
  let Entry := Tensor k J × _root_.Real
  let followsBounds (entries : _root_.List Entry) (bounds : Bounds) : Prop :=
    ∀ e ∈ entries, (tensorClass k J e.1, e.2) ∈ bounds
  let product (entries : _root_.List Entry) : Tensor k J :=
    _root_.List.foldr (fun e acc => tensorProduct k J e.1 acc) (one k J) entries
  let boundSum (entries : _root_.List Entry) : _root_.Real :=
    _root_.List.sum (_root_.List.map (fun e => e.2) entries)
  let Term := Entry × _root_.Real
  let hasAllowedTerms (terms : _root_.List Term) (bounds : Bounds) : Prop :=
    ∀ t ∈ terms, (tensorClass k J t.1.1, t.1.2) ∈ bounds ∧ 0 ≤ t.2
  let linearCombination (terms : _root_.List Term) (f : Entry → _root_.Real) :
      _root_.Real :=
    _root_.List.sum (_root_.List.map (fun t => t.2 * f t.1) terms)
  let Test := _root_.List Term × _root_.List Term
  let isTest (upper lower : Bounds) (T : Test) : Prop :=
    hasAllowedTerms T.1 upper ∧ hasAllowedTerms T.2 lower ∧
    linearCombination T.1 (fun e => e.2) = linearCombination T.2 (fun e => e.2)
  let testValue (T : Test) (F : Points) : _root_.Real :=
    linearCombination T.1 (fun e => logValue F e.1) -
      linearCombination T.2 (fun e => logValue F e.1)
  ∀ (K : _root_.Set Points) (upper lower : Bounds),
    _root_.Set.Nonempty K → _root_.IsCompact K → K ⊆ spectrum →
    (∀ e ∈ upper ∪ lower, e.1 ≠ tensorClass k J (zero k J)) →
    (∃ e ∈ lower, 0 < e.2) →
    ((∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
        (∀ F ∈ K, F (tensorClass k J (product L)) < F (tensorClass k J (product U))) →
        boundSum L ≤ boundSum U) ∨
      (K = spectrum ∧
        ∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
          (∃ C : _root_.Nat, 1 ≤ C ∧ ∀ j : _root_.Nat, 1 ≤ j →
            restricts k J
              (tensorProduct k J (diagonal k J C) (tensorPower (product U) j))
              (tensorPower (product L) j)) →
          boundSum L ≤ boundSum U)) →
    ∀ (tests : _root_.Set Test) (D : Test), isTest upper lower D →
      (∀ T ∈ tests, isTest upper lower T ∧ ∀ F ∈ K, 0 ≤ testValue T F) →
      ∃ F ∈ K, (∀ T ∈ tests, testValue T F = 0) ∧ testValue D F ≤ 0 ∧
        ∀ (B : _root_.Finset J) (S : _root_.Subfield k)
          (H : _root_.Quot (equivalent ↥S ↥B) → _root_.Real),
          _root_.Finset.Nonempty B →
          let w := H (tensorClass ↥S ↥B (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          let widthF := logValue F (extendTensor B S (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          0 < w →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            let e := (tensorClass k J (extendTensor B S X), H (tensorClass ↥S ↥B X))
            e ∈ upper ∧ e ∈ lower) →
          (∃ G : _root_.Quot (equivalent ↥S ↥B) → _root_.NNReal, isSpectral ↥S ↥B G ∧
            ∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
              _root_.Real.log (G (tensorClass ↥S ↥B X) : _root_.Real) =
                H (tensorClass ↥S ↥B X) / w) →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            logValue F (extendTensor B S X) = widthF * H (tensorClass ↥S ↥B X) / w)
) :=
(by
  exact SelFinish.finish)
