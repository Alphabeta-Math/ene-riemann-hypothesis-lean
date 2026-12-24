import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Monotone
import Proofs.SectorComparison

set_option maxHeartbeats 2000000

/- Lemma 6.2, paper.tex 1868–1936. The proof implements actual per-copy local degree pullbacks, shared marker coefficient extraction, finite sector comparisons, one-leg exterior-binomial midpoint and Jensen, finite contextual availability closure, and Fourier–Motzkin finite convex max/min representations. The reviewed single C variable annotation preserves the existing polynomial ring. Selected finite-place integral convention is preserved by Mode rather than requiring all p-adic norms: no additional endpoint hypothesis. Source-inspired geometry uses the author's cited OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0 LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64); actual Price/Defs.lean (blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, FlexPrice.mono_kernel, val_smul), Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, via_wire, move_leg), Price/Joint/Exterior.lean (blob c1685cbe3df0dd142c2e2c57dd8ef6f3f9a8ac29), Cut.lean (9a2134fe509db5c0f11008ba89eb6fd57ab937e0), Split.lean (fdc09d2a25e43d69ca6fe2f2cd606f10f0278105), Convex.lean (bf03c23f0bbf9fe9718256afbefc1f4dc73319fa), Price/Sum.lean (79ba1a013461946ce0d7d03dd96eb075600ef01d) consulted for integral local pull, exterior cut, amplification and finite sum folding strategies. These are not imported suppliers or assumed theorems. Source proofs independently implemented and checked with Mathlib plus native SectorComparison. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators Pointwise
set_option maxHeartbeats 2000000

namespace TapProfile
open Set

abbrev Point := ℝ × ℝ
abbrev Pair := Point × ℝ
def affine (a : Pair) (P : Point) : ℝ := a.1.1*P.1+a.1.2*P.2+a.2
abbrev maximum (n : ℕ) (A : Fin (n+1) → Pair) (P : Point) : ℝ := ⨆ j, affine (A j) P
abbrev minimum (n : ℕ) (A : Fin (n+1) → Pair) (P : Point) : ℝ := ⨅ j, affine (A j) P
def profile (f : Point → ℝ) : Prop :=
  Continuous f ∧ ∃ (n : ℕ) (halfspaces : Fin (n+1) → List Pair) (pieces : Fin (n+1) → Pair),
    (∀ P, ∃ j, ∀ a ∈ halfspaces j, affine a P ≤ 0) ∧
    ∀ j P, (∀ a ∈ halfspaces j, affine a P ≤ 0) → f P = affine (pieces j) P

theorem affine_cont (a : Pair) : Continuous (affine a) := by
  unfold affine
  fun_prop
theorem affine_conv (a : Pair) : ConvexOn ℝ Set.univ (affine a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ b c hb hc hbc
  change a.1.1*(b*x.1+c*y.1)+a.1.2*(b*x.2+c*y.2)+a.2 ≤
    b*(a.1.1*x.1+a.1.2*x.2+a.2)+c*(a.1.1*y.1+a.1.2*y.2+a.2)
  nlinarith [congrArg (fun r : ℝ => r*a.2) hbc]

theorem eventually_active {I : Type*} [Finite I] (f : ℝ → ℝ) (g : I → ℝ → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ i, f s = g i s → f t = g i t := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : f t = g i t
  · exact Filter.Eventually.of_forall fun _ _ => hi
  · have he : ∀ᶠ s in 𝓝 t, f s ≠ g i s :=
      (isOpen_ne_fun hf (hg i)).mem_nhds hi
    exact he.mono fun _ h h' => (h h').elim

theorem zeroSlope {I : Type*} (a b : I → ℝ)
    (hn : ∀ i, ¬ (0 ≤ b i ∧ a i+b i ≤ 0))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : I)
    (hz : a i*t+b i=0) : 0<a i := by
  by_contra h
  have ha : a i≤0 := le_of_not_gt h
  apply hn i
  constructor
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha ht.1]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr ht.2)]

theorem zero_local {I : Type*} [Finite I] (a b : I → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hsel : ∀ t, ∃ i, f t=a i*t+b i)
    (hn : ∀ i, ¬ (0 ≤ b i ∧ a i+b i ≤ 0))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (hz : f t=0) :
    ∃ δ>0, ∀ s, |s-t|<δ → (s<t → f s<0) ∧ (t<s → 0<f s) := by
  have he := eventually_active f (fun i s => a i*s+b i) hf (fun i => by fun_prop) t
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := hsel s
  have ht' := hδ' (show dist s t < δ from by simpa [Real.dist_eq] using hs) i hi
  have ha := zeroSlope a b hn t ht i (ht'.symm.trans hz)
  constructor <;> intro h
  · rw [hi]
    nlinarith [mul_pos ha (sub_pos.mpr h)]
  · rw [hi]
    nlinarith [mul_pos ha (sub_pos.mpr h)]

theorem two_endpoints {I : Type*} [Finite I] (a b : I → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hsel : ∀ t, ∃ i, f t=a i*t+b i)
    (h0 : f 0=0) (h1 : f 1=0) : ∃ i, 0≤b i ∧ a i+b i≤0 := by
  classical
  by_contra h
  push_neg at h
  have hn : ∀ i, ¬ (0≤b i ∧ a i+b i≤0) := by
    intro i hi
    exact (not_le_of_gt (h i hi.1)) hi.2
  obtain ⟨δ,hδ,hL⟩ := zero_local a b f hf hsel hn 0 (by simp) h0
  obtain ⟨ε,hε,hR⟩ := zero_local a b f hf hsel hn 1 (by simp) h1
  let s : Set ℝ := {t | t∈Icc (0:ℝ) 1 ∧ 0<f t}
  let l := min (δ/2) (1/2)
  have hl : 0<l := lt_min (by positivity) (by norm_num)
  have hl1 : l≤1/2 := min_le_right _ _
  have hld : l<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hls : l∈s := ⟨⟨hl.le,by linarith⟩,(hL l (by rw [sub_zero,abs_of_pos hl]; exact hld)).2 hl⟩
  have hs : s.Nonempty := ⟨l,hls⟩
  have hb : BddAbove s := ⟨1,fun t ht => ht.1.2⟩
  let u := sSup s
  have hu0 : 0<u := hl.trans_le (le_csSup hb hls)
  have hu1 : u≤1 := csSup_le hs fun t ht => ht.1.2
  have hcl : u∈closure s := csSup_mem_closure hs hb
  have hfpos : 0≤f u := by
    apply (closure_minimal (show s ⊆ {t | 0≤f t} from fun t ht => ht.2.le)
      (isClosed_le continuous_const hf)) hcl
  have hu_lt : u<1 := by
    by_contra hh
    have hu_eq : u=1 := le_antisymm hu1 (le_of_not_gt hh)
    have hb' : ∀ t∈s, t≤1-min (ε/2) (1/2) := by
      intro t ht
      by_contra ht'
      have hlt : t<1 := lt_of_le_of_ne ht.1.2 (by intro he; have htpos := ht.2; rw [he,h1] at htpos; exact (lt_irrefl 0) htpos)
      have hd : |t-1|<ε := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        have hm := min_le_left (ε/2) (1/2)
        linarith
      exact (not_lt_of_ge ht.2.le) ((hR t hd).1 hlt)
    have := csSup_le hs hb'
    have hm : 0<min (ε/2) (1/2) := lt_min (by positivity) (by norm_num)
    linarith
  have hz : f u=0 := by
    by_contra hne
    have hpos : 0<f u := lt_of_le_of_ne hfpos (Ne.symm hne)
    have he : ∀ᶠ t in 𝓝 u, 0<f t := (isOpen_lt continuous_const hf).mem_nhds hpos
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
    let v := u+min (r/2) ((1-u)/2)
    have hm : 0<min (r/2) ((1-u)/2) := lt_min (by positivity) (by linarith)
    have huv : u<v := by dsimp [v]; linarith
    have hv1 : v≤1 := by dsimp [v]; have := min_le_right (r/2) ((1-u)/2); linarith
    have hd : dist v u<r := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr huv)]; dsimp [v]; have := min_le_left (r/2) ((1-u)/2); linarith
    have hvs : v∈s := ⟨⟨hu0.le.trans huv.le,hv1⟩,hr' hd⟩
    exact (not_lt_of_ge (le_csSup hb hvs)) huv
  obtain ⟨r,hr,hr'⟩ := zero_local a b f hf hsel hn u ⟨hu0.le,hu1⟩ hz
  let v := u+min (r/2) ((1-u)/2)
  have hm : 0<min (r/2) ((1-u)/2) := lt_min (by positivity) (by linarith)
  have huv : u<v := by dsimp [v]; linarith
  have hv1 : v≤1 := by dsimp [v]; have := min_le_right (r/2) ((1-u)/2); linarith
  have hd : |v-u|<r := by rw [abs_of_pos (sub_pos.mpr huv)]; dsimp [v]; have := min_le_left (r/2) ((1-u)/2); linarith
  have hvs : v∈s := ⟨⟨hu0.le.trans huv.le,hv1⟩,(hr' v hd).2 huv⟩
  exact (not_lt_of_ge (le_csSup hb hvs)) huv


theorem profile_selected (f : Point → ℝ) (hf : profile f) :
    ∃ (n : ℕ) (A : Fin (n+1) → Pair), ∀ P, ∃ i, f P=affine (A i) P := by
  obtain ⟨n,H,A,hcover,hpiece⟩ := hf.2
  refine ⟨n,A,?_⟩
  intro P
  obtain ⟨i,hi⟩ := hcover P
  exact ⟨i,hpiece i P hi⟩

theorem pairWitness {I : Type*} [Finite I] (f : Point → ℝ) (A : I → Pair)
    (hf : Continuous f) (hsel : ∀ P, ∃ i, f P=affine (A i) P)
    (P Q : Point) : ∃ i, f P≤affine (A i) P ∧ affine (A i) Q≤f Q := by
  let line : ℝ → Point := fun t => ((1-t)*P.1+t*Q.1,(1-t)*P.2+t*Q.2)
  let chord : ℝ → ℝ := fun t => (1-t)*f P+t*f Q
  let a (i : I) := (affine (A i) Q-f Q)-(affine (A i) P-f P)
  let b (i : I) := affine (A i) P-f P
  let g (t : ℝ) := f (line t)-chord t
  have hg : Continuous g := by
    unfold g line chord
    fun_prop
  have hs (t : ℝ) : ∃ i, g t=a i*t+b i := by
    obtain ⟨i,hi⟩ := hsel (line t)
    refine ⟨i,?_⟩
    unfold g
    rw [hi]
    simp only [line,chord,a,b,affine]
    ring
  have h0 : g 0=0 := by simp [g,line,chord]
  have h1 : g 1=0 := by simp [g,line,chord]
  obtain ⟨i,hi,hj⟩ := two_endpoints a b g hg hs h0 h1
  refine ⟨i,?_,?_⟩
  · dsimp [b] at hi
    linarith
  · dsimp [a,b] at hj
    linarith

abbrev Lower {I : Type*} (f : Point → ℝ) (A : I → Pair) :=
  {s : Set I // ∃ P, ∀ j, j∈s ↔ affine (A j) P≤f P}
abbrev Upper {I : Type*} (f : Point → ℝ) (A : I → Pair) :=
  {s : Set I // ∃ P, ∀ j, j∈s ↔ f P≤affine (A j) P}
instance instFiniteLower {I : Type*} [Finite I] (f : Point → ℝ) (A : I → Pair) :
    Finite (Lower f A) := by unfold Lower; infer_instance
instance instFiniteUpper {I : Type*} [Finite I] (f : Point → ℝ) (A : I → Pair) :
    Finite (Upper f A) := by unfold Upper; infer_instance
def lowerAt {I : Type*} (f : Point → ℝ) (A : I → Pair) (P : Point) : Lower f A :=
  ⟨{j | affine (A j) P≤f P},⟨P,fun _ => Iff.rfl⟩⟩
def upperAt {I : Type*} (f : Point → ℝ) (A : I → Pair) (P : Point) : Upper f A :=
  ⟨{j | f P≤affine (A j) P},⟨P,fun _ => Iff.rfl⟩⟩
instance {I : Type*} (f : Point → ℝ) (A : I → Pair) : Nonempty (Lower f A) := ⟨lowerAt f A (0,0)⟩
instance {I : Type*} (f : Point → ℝ) (A : I → Pair) : Nonempty (Upper f A) := ⟨upperAt f A (0,0)⟩

theorem lower_nonempty {I : Type*} (f : Point → ℝ) (A : I → Pair)
    (hs : ∀ P, ∃ i, f P=affine (A i) P) (s : Lower f A) : Nonempty ↥s.val := by
  obtain ⟨P,hP⟩ := s.property
  obtain ⟨i,hi⟩ := hs P
  exact ⟨⟨i,(hP i).2 hi.ge⟩⟩
theorem upper_nonempty {I : Type*} (f : Point → ℝ) (A : I → Pair)
    (hs : ∀ P, ∃ i, f P=affine (A i) P) (s : Upper f A) : Nonempty ↥s.val := by
  obtain ⟨P,hP⟩ := s.property
  obtain ⟨i,hi⟩ := hs P
  exact ⟨⟨i,(hP i).2 hi.le⟩⟩

theorem lower_lattice {I : Type*} [Finite I] (f : Point → ℝ) (A : I → Pair)
    (hf : Continuous f) (hs : ∀ P, ∃ i, f P=affine (A i) P) (P : Point) :
    f P = ⨅ s : Lower f A, ⨆ j : ↥s.val, affine (A j.val) P := by
  apply le_antisymm
  · apply le_ciInf
    intro s
    obtain ⟨Q,hQ⟩ := s.property
    obtain ⟨i,hi,hj⟩ := pairWitness f A hf hs P Q
    exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i,(hQ i).2 hj⟩ hi
  · apply ciInf_le_of_le (Set.finite_range _).bddBelow (lowerAt f A P)
    letI := lower_nonempty f A hs (lowerAt f A P)
    exact ciSup_le fun j => j.property

theorem upper_lattice {I : Type*} [Finite I] (f : Point → ℝ) (A : I → Pair)
    (hf : Continuous f) (hs : ∀ P, ∃ i, f P=affine (A i) P) (P : Point) :
    f P = ⨆ s : Upper f A, ⨅ j : ↥s.val, affine (A j.val) P := by
  apply le_antisymm
  · apply le_ciSup_of_le (Set.finite_range _).bddAbove (upperAt f A P)
    letI := upper_nonempty f A hs (upperAt f A P)
    exact le_ciInf fun j => j.property
  · apply ciSup_le
    intro s
    obtain ⟨Q,hQ⟩ := s.property
    obtain ⟨i,hi,hj⟩ := pairWitness f A hf hs Q P
    exact ciInf_le_of_le (Set.finite_range _).bddBelow ⟨i,(hQ i).2 hi⟩ hj


theorem enum_exists (I : Type*) [Finite I] [Nonempty I] :
    ∃ n : ℕ, Nonempty (Fin (n+1) ≃ I) := by
  letI := Fintype.ofFinite I
  have hp : 0<Fintype.card I := Fintype.card_pos
  refine ⟨Fintype.card I-1,⟨(finCongr (by omega : Fintype.card I-1+1=Fintype.card I)).trans
    (Fintype.equivFin I).symm⟩⟩

theorem reindex_sup {I J : Type*} (e : I ≃ J) (f : J → ℝ) :
    (⨆ i, f (e i)) = ⨆ j, f j := by
  unfold iSup
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e.symm j,by simp⟩
theorem reindex_inf {I J : Type*} (e : I ≃ J) (f : J → ℝ) :
    (⨅ i, f (e i)) = ⨅ j, f j := by
  unfold iInf
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e.symm j,by simp⟩

def subPair (a b : Pair) : Pair := ((a.1.1-b.1.1,a.1.2-b.1.2),a.2-b.2)
theorem affine_sub (a b : Pair) (P : Point) :
    affine (subPair a b) P = affine a P-affine b P := by
  unfold affine subPair
  dsimp
  ring

theorem max_profile (n : ℕ) (A : Fin (n+1) → Pair) :
    profile (maximum n A) ∧ ConvexOn ℝ Set.univ (maximum n A) := by
  classical
  have hfin : ∀ P, maximum n A P = Finset.univ.sup' Finset.univ_nonempty (fun i => affine (A i) P) := by
    intro P
    exact (Finset.sup'_univ_eq_ciSup _).symm
  constructor
  · refine ⟨?_,n,(fun i => (List.ofFn fun j : Fin (n+1) => subPair (A j) (A i))),A,?_,?_⟩
    · change Continuous (fun P => maximum n A P)
      simp_rw [hfin]
      exact Continuous.finset_sup'_apply _ (fun i _ => affine_cont (A i))
    · intro P
      obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => affine (A i) P)
      refine ⟨i,?_⟩
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      rw [affine_sub]
      have hle : affine (A j) P ≤ maximum n A P := le_ciSup (f:=fun i => affine (A i) P) (Set.finite_range _).bddAbove j
      exact sub_nonpos.mpr (hle.trans_eq hi.symm)
    · intro i P h
      apply le_antisymm
      · apply ciSup_le
        intro j
        have hj := h (subPair (A j) (A i)) (List.mem_ofFn.mpr ⟨j,rfl⟩)
        rw [affine_sub] at hj
        linarith
      · exact le_ciSup (f:=fun j => affine (A j) P) (Set.finite_range _).bddAbove i
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    apply ciSup_le
    intro i
    refine ((affine_conv (A i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (f:=fun j => affine (A j) x) (Set.finite_range _).bddAbove i) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (f:=fun j => affine (A j) y) (Set.finite_range _).bddAbove i) hb)

theorem representation (f : Point → ℝ) (hf : profile f) :
    (∃ (n : ℕ) (G : Fin (n+1) → Point → ℝ),
      (∀ i, profile (G i) ∧ ConvexOn ℝ Set.univ (G i)) ∧
      ∀ P, f P=⨅ i,G i P) ∧
    (∃ (n : ℕ) (m : Fin (n+1) → ℕ)
      (A : (i : Fin (n+1)) → Fin (m i+1) → Pair),
      ∀ P, f P=⨆ i, minimum (m i) (A i) P) := by
  obtain ⟨k,A,hsel⟩ := profile_selected f hf
  constructor
  · obtain ⟨n,⟨e⟩⟩ := enum_exists (Lower f A)
    refine ⟨n,fun i P => ⨆ j : ↥(e i).val, affine (A j.val) P, ?_,?_⟩
    · intro i
      letI := lower_nonempty f A hsel (e i)
      obtain ⟨m,⟨d⟩⟩ := enum_exists ↥(e i).val
      have hfun : (fun P => ⨆ j : ↥(e i).val, affine (A j.val) P) =
          maximum m (fun j => A (d j).val) := by
        funext P
        exact (reindex_sup d (fun j => affine (A j.val) P)).symm
      change profile (fun P => ⨆ j : ↥(e i).val, affine (A j.val) P) ∧ ConvexOn ℝ Set.univ (fun P => ⨆ j : ↥(e i).val, affine (A j.val) P)
      rw [hfun]
      exact max_profile m _
    · intro P
      exact (lower_lattice f A hf.1 hsel P).trans (reindex_inf e (fun s => ⨆ j : ↥s.val, affine (A j.val) P)).symm
  · obtain ⟨n,⟨e⟩⟩ := enum_exists (Upper f A)
    have hex (i : Fin (n+1)) : ∃ m : ℕ, Nonempty (Fin (m+1) ≃ ↥(e i).val) := by
      letI := upper_nonempty f A hsel (e i)
      exact enum_exists _
    choose m hd using hex
    let d (i : Fin (n+1)) := (hd i).some
    refine ⟨n,m,fun i j => A (d i j).val,?_⟩
    intro P
    have hfun : ∀ i, minimum (m i) (fun j => A (d i j).val) P =
        ⨅ j : ↥(e i).val, affine (A j.val) P := fun i => reindex_inf (d i) (fun j => affine (A j.val) P)
    simp_rw [hfun]
    exact (upper_lattice f A hf.1 hsel P).trans (reindex_sup e (fun s => ⨅ j : ↥s.val, affine (A j.val) P)).symm





end TapProfile

namespace TapConvolution
abbrev Point := Real × Real
abbrev Pair := Point × Real
def affine (a : Pair) (P : Point) : Real := a.1.1 * P.1 + a.1.2 * P.2 + a.2
def maximum (n : Nat) (A : Fin (n+1) → Pair) (P : Point) : Real := ⨆ j, affine (A j) P
def convolution (f g : Point → Real) (P : Point) : EReal := ⨅ X : Point, ((f X + g (P-X) : Real) : EReal)
abbrev Elim {ι : Type*} (a : ι → Real) :=
  {i : ι // a i = 0} ⊕ ({i : ι // a i < 0} × {j : ι // 0 < a j})

def mix {ι : Type*} (a b : ι → Real) : Elim a → Real
  | .inl i => b i.val
  | .inr (i,j) => (a j.val * b i.val - a i.val * b j.val) / (a j.val - a i.val)

theorem pair_constraint {a b c d t : Real} (ha : a < 0) (hc : 0 < c) :
    (c*b-a*d)/(c-a) ≤ t ↔ (t-b)/a ≤ (t-d)/c := by
  rw [div_le_iff₀ (by linarith : 0 < c-a),div_le_iff_of_neg ha]
  constructor <;> intro h
  · have hh : (t-d)/c*a*c = (t-d)*a := by field_simp
    exact le_of_mul_le_mul_right (show ((t-d)/c*a)*c ≤ (t-b)*c by rw [hh]; nlinarith) hc
  · have hh : (t-d)/c*a*c = (t-d)*a := by field_simp
    have h2 := mul_le_mul_of_nonneg_right h hc.le
    rw [hh] at h2
    nlinarith

theorem elimination {ι : Type*} [Finite ι] (a b : ι → Real) (t : Real) :
    (∃ x : Real, ∀ i, a i*x+b i ≤ t) ↔ ∀ j : Elim a, mix a b j ≤ t := by
  constructor
  · rintro ⟨x,h⟩ (i|⟨i,j⟩)
    · simpa [mix,i.property] using h i.val
    · change (a j.val*b i.val-a i.val*b j.val)/(a j.val-a i.val) ≤ t
      apply (pair_constraint i.property j.property).2
      have h1 : (t-b i.val)/a i.val ≤ x :=
        (div_le_iff_of_neg i.property).2 (by linarith [h i.val])
      have h2 : x ≤ (t-b j.val)/a j.val :=
        (le_div_iff₀ j.property).2 (by linarith [h j.val])
      exact h1.trans h2
  · intro h
    have hz (i : ι) (hi : a i=0) : b i ≤ t := h (.inl ⟨i,hi⟩)
    have hp (i j : ι) (hi : a i<0) (hj : 0<a j) :
        (t-b i)/a i ≤ (t-b j)/a j :=
      (pair_constraint hi hj).1 (h (.inr (⟨i,hi⟩,⟨j,hj⟩)))
    by_cases hn : Nonempty {i : ι // a i<0}
    · letI := hn
      obtain ⟨i,hi⟩ := Finite.exists_max (fun i : {i : ι // a i<0} => (t-b i.val)/a i.val)
      refine ⟨(t-b i.val)/a i.val,fun j => ?_⟩
      rcases lt_trichotomy (a j) 0 with hj|hj|hj
      · have hh := (div_le_iff_of_neg hj).1 (hi ⟨j,hj⟩)
        linarith
      · simpa [hj] using hz j hj
      · have hh := (le_div_iff₀ hj).1 (hp i.val j i.property hj)
        linarith
    · by_cases hp' : Nonempty {i : ι // 0<a i}
      · letI := hp'
        obtain ⟨i,hi⟩ := Finite.exists_min (fun i : {i : ι // 0<a i} => (t-b i.val)/a i.val)
        refine ⟨(t-b i.val)/a i.val,fun j => ?_⟩
        rcases lt_trichotomy (a j) 0 with hj|hj|hj
        · exact (hn ⟨⟨j,hj⟩⟩).elim
        · simpa [hj] using hz j hj
        · have hh := (le_div_iff₀ hj).1 (hi ⟨j,hj⟩)
          linarith
      · refine ⟨0,fun j => ?_⟩
        rcases lt_trichotomy (a j) 0 with hj|hj|hj
        · exact (hn ⟨⟨j,hj⟩⟩).elim
        · simpa using hz j hj
        · exact (hp' ⟨⟨j,hj⟩⟩).elim

theorem mix_add {ι : Type*} (a b c : ι → Real) (i : Elim a) :
    mix a (fun j => b j+c j) i = mix a b i + mix a c i := by
  cases i with
  | inl => rfl
  | inr ij => simp [mix]; ring
theorem mix_mul {ι : Type*} (a b : ι → Real) (r : Real) (i : Elim a) :
    mix a (fun j => b j*r) i = mix a b i * r := by
  cases i with
  | inl => rfl
  | inr ij => simp [mix]; ring
theorem mix_self {ι : Type*} (a : ι → Real) (i : Elim a) : mix a a i = 0 := by
  cases i with
  | inl i => exact i.property
  | inr ij => simp [mix,mul_comm]
theorem mix_sub {ι : Type*} (a b c : ι → Real) (i : Elim a) :
    mix a (fun j => b j-c j) i = mix a b i - mix a c i := by
  cases i with
  | inl => rfl
  | inr ij => simp [mix]; ring
theorem mix_le {ι : Type*} (a b : ι → Real) (i : Elim a) (r : Real)
    (h : ∀ j, b j ≤ r) : mix a b i ≤ r := by
  cases i with
  | inl i => exact h i.val
  | inr ij =>
    obtain ⟨i,j⟩ := ij
    change (a j.val*b i.val-a i.val*b j.val)/(a j.val-a i.val) ≤ r
    rw [div_le_iff₀ (by linarith [i.property,j.property] : 0 < a j.val-a i.val)]
    have h1 := mul_le_mul_of_nonneg_left (h i.val) j.property.le
    have h2 := mul_le_mul_of_nonpos_left (h j.val) i.property.le
    linarith

theorem eliminate_two {ι : Type*} [Finite ι] (a b d : ι → Real) (t : Real) :
    (∃ x y : Real, ∀ i, a i*x+b i*y+d i ≤ t) ↔
      ∀ j : Elim (mix a b), mix (mix a b) (mix a d) j ≤ t := by
  constructor
  · rintro ⟨x,y,h⟩
    apply (elimination (mix a b) (mix a d) t).1
    refine ⟨y,fun j => ?_⟩
    have hh := (elimination a (fun i => b i*y+d i) t).1
      ⟨x,fun i => by linarith [h i]⟩ j
    rwa [mix_add,mix_mul] at hh
  · intro h
    obtain ⟨y,hy⟩ := (elimination (mix a b) (mix a d) t).2 h
    obtain ⟨x,hx⟩ := (elimination a (fun i => b i*y+d i) t).2
      (fun j => by rw [mix_add,mix_mul]; exact hy j)
    exact ⟨x,y,fun i => by linarith [hx i]⟩
def mixPair {ι : Type*} (a : ι → Real) (A : ι → Pair) (i : Elim a) : Pair :=
  ((mix a (fun j => (A j).1.1) i,mix a (fun j => (A j).1.2) i),mix a (fun j => (A j).2) i)

theorem affine_mix {ι : Type*} (a : ι → Real) (A : ι → Pair) (i : Elim a) (P : Point) :
    affine (mixPair a A i) P = mix a (fun j => affine (A j) P) i := by
  unfold affine mixPair
  rw [mix_add,mix_add,mix_mul,mix_mul]

theorem max_bound {n : Nat} (A : Fin (n+1) → Pair) (P : Point) (i : Fin (n+1)) :
    affine (A i) P ≤ maximum n A P :=
  le_ciSup (Set.finite_range (fun j => affine (A j) P)).bddAbove i

theorem max_attain {n : Nat} (A : Fin (n+1) → Pair) (P : Point) :
    ∃ i, affine (A i) P = maximum n A P := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => affine (A i) P)
  exact ⟨i,le_antisymm (max_bound A P i) (ciSup_le hi)⟩

theorem matched_repr {n m : Nat} (A : Fin (n+1) → Pair) (B : Fin (m+1) → Pair)
    (hfin : ∃ (P : Point) (r : Real), convolution (maximum n A) (maximum m B) P = (r : EReal)) :
    ∃ (r : Nat) (U V : Fin (r+1) → Pair),
      (∀ i, (U i).1 = (V i).1) ∧
      (∀ i P, affine (U i) P ≤ maximum n A P ∧ affine (V i) P ≤ maximum m B P) ∧
      ∀ P, convolution (maximum n A) (maximum m B) P =
        (maximum r (fun i => ((U i).1, (U i).2+(V i).2)) P : EReal) := by
  classical
  let I := Fin (n+1) × Fin (m+1)
  let a (i : I) := (A i.1).1.1-(B i.2).1.1
  let b (i : I) := (A i.1).1.2-(B i.2).1.2
  let d (P : Point) (i : I) := (A i.1).2+affine (B i.2) P
  let J := Elim (mix a b)
  let U : J → Pair := mixPair (mix a b) (mixPair a (fun i : I => A i.1))
  let V : J → Pair := mixPair (mix a b) (mixPair a (fun i : I => B i.2))
  let out (j : J) : Pair := ((U j).1,(U j).2+(V j).2)
  have hmatch (j : J) : (U j).1 = (V j).1 := by
    apply Prod.ext
    · change mix (mix a b) (mix a (fun i : I => (A i.1).1.1)) j =
        mix (mix a b) (mix a (fun i : I => (B i.2).1.1)) j
      apply sub_eq_zero.mp
      rw [← mix_sub]
      have he : (fun i : Elim a => mix a (fun i : I => (A i.1).1.1) i -
          mix a (fun i : I => (B i.2).1.1) i) = fun _ => 0 := by
        funext i
        rw [← mix_sub]
        exact mix_self a i
      rw [he]
      exact le_antisymm (mix_le _ _ _ _ (fun _ => le_rfl)) (by
        cases j with
        | inl => rfl
        | inr ij => simp [mix])
    · change mix (mix a b) (mix a (fun i : I => (A i.1).1.2)) j =
        mix (mix a b) (mix a (fun i : I => (B i.2).1.2)) j
      apply sub_eq_zero.mp
      rw [← mix_sub]
      have he : (fun i : Elim a => mix a (fun i : I => (A i.1).1.2) i -
          mix a (fun i : I => (B i.2).1.2) i) = mix a b := by
        funext i
        rw [← mix_sub]
      rw [he,mix_self]
  have hminor (j : J) (P : Point) : affine (U j) P ≤ maximum n A P ∧
      affine (V j) P ≤ maximum m B P := by
    constructor
    · unfold U
      rw [affine_mix]
      apply mix_le
      intro i
      rw [affine_mix]
      exact mix_le _ _ _ _ (fun i => max_bound A P i.1)
    · unfold V
      rw [affine_mix]
      apply mix_le
      intro i
      rw [affine_mix]
      exact mix_le _ _ _ _ (fun i => max_bound B P i.2)
  have hd (j : J) (P : Point) :
      mix (mix a b) (mix a (d P)) j = affine (out j) P := by
    unfold d
    rw [show (fun i : I => (A i.1).2+affine (B i.2) P) =
       fun i => (A i.1).2+affine (B i.2) P from rfl]
    have he : (fun i : Elim a => mix a (fun i : I => (A i.1).2+affine (B i.2) P) i) =
      fun i => mix a (fun i : I => (A i.1).2) i + affine (mixPair a (fun i : I => B i.2) i) P := by
        funext i
        rw [mix_add,affine_mix]
    change mix (mix a b) (fun i => mix a (fun i : I => (A i.1).2+affine (B i.2) P) i) j = _
    rw [he,mix_add,← affine_mix]
    change (U j).2 + affine (V j) P = _
    have hm := hmatch j
    unfold out affine
    rw [← hm]
    ring
  have hfeas (P : Point) (t : Real) :
      (∃ X : Point, maximum n A X+maximum m B (P-X) ≤ t) ↔
        ∀ j : J, affine (out j) P ≤ t := by
    have hx (X : Point) : maximum n A X+maximum m B (P-X) ≤ t ↔
        ∀ i : I, a i*X.1+b i*X.2+d P i ≤ t := by
      have he (i : I) : a i*X.1+b i*X.2+d P i =
          affine (A i.1) X+affine (B i.2) (P-X) := by
        simp [a,b,d,affine]; ring
      constructor
      · intro ht i
        rw [he]
        exact (add_le_add (max_bound A X i.1) (max_bound B (P-X) i.2)).trans ht
      · intro hh
        obtain ⟨i,hi⟩ := max_attain A X
        obtain ⟨j,hj⟩ := max_attain B (P-X)
        have h := hh (i,j)
        rw [he,hi,hj] at h
        exact h
    constructor
    · rintro ⟨X,hX⟩ j
      rw [← hd]
      exact (eliminate_two a b (d P) t).1 ⟨X.1,X.2,(hx X).1 hX⟩ j
    · intro h
      obtain ⟨x,y,hxy⟩ := (eliminate_two a b (d P) t).2 (fun j => hd j P ▸ h j)
      exact ⟨(x,y),(hx (x,y)).2 hxy⟩
  have hne : Nonempty J := by
    by_contra hn
    obtain ⟨P,r,hr⟩ := hfin
    obtain ⟨X,hX⟩ := (hfeas P (r-1)).2 (fun j => (hn ⟨j⟩).elim)
    have hh : (r : EReal) ≤ ((r-1 : Real) : EReal) := by
      rw [← hr]
      exact (iInf_le _ X).trans (by exact_mod_cast hX)
    have hreal : r ≤ r-1 := by exact_mod_cast hh
    linarith
  letI : Nonempty J := hne
  letI : Fintype J := Fintype.ofFinite J
  have hcard : 0 < Fintype.card J := Fintype.card_pos
  let r := Fintype.card J - 1
  let e : J ≃ Fin (r+1) := (Fintype.equivFin J).trans (finCongr (by omega))
  refine ⟨r,U ∘ e.symm,V ∘ e.symm,fun i => hmatch _,fun i P => hminor _ _,?_⟩
  intro P
  let M := maximum r (fun i => out (e.symm i)) P
  have hM : ∀ j : J, affine (out j) P ≤ M := by
    intro j
    have h := max_bound (fun i => out (e.symm i)) P (e j)
    simpa [M] using h
  obtain ⟨X,hX⟩ := (hfeas P M).2 hM
  have hlo : ∀ X : Point, M ≤ maximum n A X+maximum m B (P-X) := by
    intro X
    obtain ⟨i,hi⟩ := max_attain (fun i => out (e.symm i)) P
    change maximum r (fun i => out (e.symm i)) P ≤ _
    rw [← hi]
    exact (hfeas P _).1 ⟨X,le_rfl⟩ (e.symm i)
  change convolution (maximum n A) (maximum m B) P = (M : EReal)
  apply le_antisymm
  · exact (iInf_le _ X).trans (by exact_mod_cast hX)
  · exact le_iInf (fun X => by exact_mod_cast hlo X)
end TapConvolution

namespace TapConvolution
def minFamily {ι : Type*} (f : ι → Point → Real) (P : Point) : Real := ⨅ i, f i P

theorem minFamily_le {ι : Type*} [Finite ι] (f : ι → Point → Real) (P : Point) (i : ι) :
    minFamily f P ≤ f i P := ciInf_le (Set.finite_range (fun j => f j P)).bddBelow i

theorem minFamily_attain {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → Point → Real) (P : Point) :
    ∃ i, f i P = minFamily f P := by
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i => f i P)
  exact ⟨i,le_antisymm (le_ciInf hi) (minFamily_le f P i)⟩

theorem conv_distrib_min {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (f : ι → Point → Real) (g : κ → Point → Real) (P : Point) :
    convolution (minFamily f) (minFamily g) P =
      ⨅ ij : ι × κ, convolution (f ij.1) (g ij.2) P := by
  apply le_antisymm
  · apply le_iInf
    intro ij
    apply le_iInf
    intro X
    apply (iInf_le _ X).trans
    exact_mod_cast add_le_add (minFamily_le f X ij.1) (minFamily_le g (P-X) ij.2)
  · apply le_iInf
    intro X
    obtain ⟨i,hi⟩ := minFamily_attain f X
    obtain ⟨j,hj⟩ := minFamily_attain g (P-X)
    rw [← hi, ← hj]
    exact (iInf_le (fun ij : ι×κ => convolution (f ij.1) (g ij.2) P) (i,j)).trans (iInf_le _ X)

theorem convolution_min_repr {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (n : ι → Nat) (m : κ → Nat) (A : ∀ i, Fin (n i + 1) → Pair)
    (B : ∀ j, Fin (m j + 1) → Pair)
    (hfin : ∃ (P : Point) (r : Real),
      convolution (minFamily (fun i => maximum (n i) (A i)))
        (minFamily (fun j => maximum (m j) (B j))) P = (r : EReal)) :
    ∃ (s : ι × κ → Nat) (C : ∀ ij, Fin (s ij+1) → Pair),
      ∀ P, convolution (minFamily (fun i => maximum (n i) (A i)))
        (minFamily (fun j => maximum (m j) (B j))) P =
          (minFamily (fun ij => maximum (s ij) (C ij)) P : EReal) := by
  classical
  obtain ⟨P,r,hr⟩ := hfin
  let f (i : ι) := maximum (n i) (A i)
  let g (j : κ) := maximum (m j) (B j)
  change convolution (minFamily f) (minFamily g) P = _ at hr
  rw [conv_distrib_min] at hr
  have hpair (ij : ι×κ) : ∃ q : Real, convolution (f ij.1) (g ij.2) P = (q : EReal) := by
    have hlo : (r : EReal) ≤ convolution (f ij.1) (g ij.2) P := by
      rw [← hr]
      exact iInf_le _ ij
    have hup : convolution (f ij.1) (g ij.2) P ≤ ((f ij.1 0 + g ij.2 P : Real) : EReal) := by
      simpa [convolution] using (iInf_le (fun X : Point => ((f ij.1 X + g ij.2 (P-X) : Real) : EReal)) (0 : Point))
    have h1 : convolution (f ij.1) (g ij.2) P ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hup
    have h2 : convolution (f ij.1) (g ij.2) P ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
    exact ⟨_,(EReal.coe_toReal h1 h2).symm⟩
  have hrepr (ij : ι×κ) : ∃ (s : Nat) (C : Fin (s+1) → Pair),
      ∀ X, convolution (f ij.1) (g ij.2) X = (maximum s C X : EReal) := by
    obtain ⟨s,U,V,hm,hl,h⟩ := matched_repr (A ij.1) (B ij.2)
      ⟨P,hpair ij⟩
    exact ⟨s,_,h⟩
  choose s C hc using hrepr
  refine ⟨s,C,fun X => ?_⟩
  change convolution (minFamily f) (minFamily g) X = _
  rw [conv_distrib_min]
  simp only [hc]
  apply le_antisymm
  · obtain ⟨ij,hij⟩ := minFamily_attain (fun ij => maximum (s ij) (C ij)) X
    rw [← hij]
    exact iInf_le _ ij
  · apply le_iInf
    intro ij
    exact_mod_cast minFamily_le (fun ij => maximum (s ij) (C ij)) X ij
end TapConvolution

namespace TapProfileFinish
open TapProfile
theorem min_max_profile {I : Type*} [Finite I] [Nonempty I]
    (n : I → ℕ) (A : ∀ i, Fin (n i+1) → Pair) :
    profile (fun P => ⨅ i, maximum (n i) (A i) P) := by
  classical
  letI := Fintype.ofFinite I
  let F (i : I) := maximum (n i) (A i)
  let J := (∀ i, Fin (n i+1)) × I
  obtain ⟨N,⟨e⟩⟩ := enum_exists J
  let hs (j : J) : List Pair :=
    (Finset.univ.toList.flatMap fun i : I =>
      List.ofFn fun k : Fin (n i+1) => subPair (A i k) (A i (j.1 i))) ++
    (Finset.univ.toList.map fun i : I => subPair (A j.2 (j.1 j.2)) (A i (j.1 i)))
  refine ⟨?_,N,fun l => hs (e l),fun l => A (e l).2 ((e l).1 (e l).2),?_,?_⟩
  · have heq : ∀ P, (⨅ i, F i P) = Finset.univ.inf' Finset.univ_nonempty (fun i => F i P) :=
      fun P => (Finset.inf'_univ_eq_ciInf _).symm
    change Continuous (fun P => ⨅ i, F i P)
    simp_rw [heq]
    exact Continuous.finset_inf'_apply _ (fun i _ => (max_profile (n i) (A i)).1.1)
  · intro P
    have hex (i : I) : ∃ k, affine (A i k) P = F i P :=
      exists_eq_ciSup_of_finite (f := fun k => affine (A i k) P)
    choose k hk using hex
    obtain ⟨i,hi⟩ := TapConvolution.minFamily_attain F P
    refine ⟨e.symm (k,i),?_⟩
    change ∀ a ∈ hs (e (e.symm (k,i))), affine a P ≤ 0
    rw [Equiv.apply_symm_apply]
    intro a ha
    simp only [hs,List.mem_append,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,
      List.mem_ofFn,List.mem_map] at ha
    rcases ha with ⟨j,l,rfl⟩ | ⟨j,rfl⟩
    · rw [affine_sub,hk]
      exact sub_nonpos.mpr (le_ciSup (f := fun k => affine (A j k) P) (Set.finite_range _).bddAbove l)
    · rw [affine_sub,hk,hk]
      exact sub_nonpos.mpr (hi.le.trans (TapConvolution.minFamily_le F P j))
  · intro l P h
    let j := e l
    have hmax (i : I) : F i P = affine (A i (j.1 i)) P := by
      apply le_antisymm
      · apply ciSup_le
        intro k
        have hh := h (subPair (A i k) (A i (j.1 i))) (by
          apply List.mem_append_left
          apply List.mem_flatMap.mpr
          exact ⟨i,by simp,List.mem_ofFn.mpr ⟨k,rfl⟩⟩)
        exact sub_nonpos.mp ((affine_sub _ _ _).symm ▸ hh)
      · exact le_ciSup (f := fun k => affine (A i k) P) (Set.finite_range _).bddAbove _
    change (⨅ i,F i P) = affine (A j.2 (j.1 j.2)) P
    rw [← hmax j.2]
    apply le_antisymm (TapConvolution.minFamily_le F P j.2)
    apply le_ciInf
    intro i
    have hh := h (subPair (A j.2 (j.1 j.2)) (A i (j.1 i))) (by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩)
    rw [hmax j.2,hmax i]
    rw [affine_sub] at hh
    exact sub_nonpos.mp hh

theorem max_min_repr (f : Point → ℝ) (hf : profile f) :
    ∃ (n : ℕ) (m : Fin (n+1) → ℕ) (A : ∀ i, Fin (m i+1) → Pair),
      ∀ P, f P = ⨅ i, maximum (m i) (A i) P := by
  obtain ⟨k,A,hsel⟩ := profile_selected f hf
  obtain ⟨n,⟨e⟩⟩ := enum_exists (Lower f A)
  have hex (i : Fin (n+1)) : ∃ m : ℕ, Nonempty (Fin (m+1) ≃ ↥(e i).val) := by
    letI := lower_nonempty f A hsel (e i)
    exact enum_exists _
  choose m hd using hex
  let d (i : Fin (n+1)) := (hd i).some
  refine ⟨n,m,fun i j => A (d i j).val,?_⟩
  intro P
  have hfun : ∀ i, maximum (m i) (fun j => A (d i j).val) P =
      ⨆ j : ↥(e i).val, affine (A j.val) P := fun i => reindex_sup (d i) (fun j => affine (A j.val) P)
  simp_rw [hfun]
  exact (lower_lattice f A hf.1 hsel P).trans
    (reindex_inf e (fun s => ⨆ j : ↥s.val, affine (A j.val) P)).symm

theorem convolution_profile (f g : Point → ℝ) (hf : profile f) (hg : profile g)
    (hfin : ∃ (P : Point) (r : ℝ), TapConvolution.convolution f g P = (r : EReal)) :
    ∃ h, profile h ∧ ∀ P, TapConvolution.convolution f g P = (h P : EReal) := by
  obtain ⟨n,m,A,ha⟩ := max_min_repr f hf
  obtain ⟨k,l,B,hb⟩ := max_min_repr g hg
  have hf' : f = TapConvolution.minFamily (fun i => TapConvolution.maximum (m i) (A i)) := funext ha
  have hg' : g = TapConvolution.minFamily (fun i => TapConvolution.maximum (l i) (B i)) := funext hb
  rw [hf',hg'] at hfin ⊢
  obtain ⟨s,C,hc⟩ := TapConvolution.convolution_min_repr m l A B hfin
  exact ⟨_, min_max_profile s C, hc⟩




end TapProfileFinish


namespace TapSectors
open Sect
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F : Type} [Fintype R] [Fintype M] [Fintype F]
local instance (I : Type) : DecidableEq I := Classical.decEq I
abbrev Pair := Point × Real
abbrev Signal (L : Type) := L → MvPolynomial (Sum R M) K
abbrev SeriesRM := MvPowerSeries (Sum R M) K

structure TapData (J R M F : Type) (K : Type u) [Field K] where
  dim : J → Nat
  center : J
  place : J → Point
  labels : Fin (dim center) → (j : J) → Fin (dim j)
  rows : R → Pair
  pair : F → Pair
  signal : F → Fin (dim center) → MvPolynomial (Sum R M) K
  weight : Fin (dim center) → MvPowerSeries (Sum R M) K
  t : Real
  χ : M → Real

def TapData.series (D : TapData J R M F K) (l : Fin (D.dim D.center)) (d : F → Nat) :
    MvPowerSeries (Sum R M) K :=
  D.weight l * ∏ f : F, (D.signal f l).toMvPowerSeries ^ d f

def rowExp (d : R → Nat) (k : M →₀ Nat) : Sum R M →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (Sum.elim d k)

@[simp] theorem rowExp_inl (d : R → Nat) (k : M →₀ Nat) (r : R) :
    rowExp d k (Sum.inl r) = d r := rfl

@[simp] theorem rowExp_inr (d : R → Nat) (k : M →₀ Nat) (m : M) :
    rowExp d k (Sum.inr m) = k m := rfl

def TapData.dim' (D : TapData J R M F K) : Sum J (Sum R F) → Nat :=
  Sum.elim D.dim (fun _ => 1)

def TapData.position (D : TapData J R M F K) : Sum J (Sum R F) → Point :=
  Sum.elim D.place (Sum.elim (fun r => (D.rows r).1) (fun f => (D.pair f).1))

def TapData.coefficient (D : TapData J R M F K)
    (x : (j : Sum J (Sum R F)) → Fin (D.dim' j)) (degrees : Sum R F → Nat) :
    MvPowerSeries M K :=
  let l : Fin (D.dim D.center) := x (Sum.inl D.center)
  let compatible : Prop := ∀ j : J, x (Sum.inl j) = D.labels l j
  letI : Decidable compatible := Classical.propDecidable compatible
  if compatible then
    fun k => MvPowerSeries.coeff
      (rowExp (fun r => degrees (Sum.inl r)) k)
      (D.series l (fun f => degrees (Sum.inr f)))
  else 0

def TapData.input (D : TapData J R M F K) :
    Sect.Input (K:=K) (Marker:=M) (Sum J (Sum R F)) (Sum R F) := ⟨D.dim', D.coefficient⟩

def TapData.sector (D : TapData J R M F K) (N : Nat) (tot : Sum R F → Nat) (k : M →₀ Nat) :
    Sect.Tensor (Sum J (Sum R F)) K :=
  Sect.extract _ (Sect.pre _ _ Sum.inr D.input N tot) k

def TapData.score (D : TapData J R M F K) (tot : Sum R F → Nat) (k : M →₀ Nat) : Real :=
  ((∑ f : F, (D.pair f).2 * (tot (Sum.inr f) : Real)) -
    ∑ r : R, (D.rows r).2 * (tot (Sum.inl r) : Real)) / D.t + ∑ m : M, D.χ m * (k m : Real)

abbrev TapData.append (D : TapData J R M F K) (p : Pair) (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) :
    TapData J R M (Sum F Unit) K :=
  { dim := D.dim, center := D.center, place := D.place, labels := D.labels,
    rows := D.rows, pair := Sum.elim D.pair (fun _ => p),
    signal := Sum.elim D.signal (fun _ => u),
    weight := D.weight, t := D.t, χ := D.χ }

theorem append_series (D : TapData J R M F K) (p : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (l : Fin (D.dim D.center)) (d : F → Nat) (n : Nat) :
    (D.append p u).series l (Sum.elim d (fun _ => n)) =
      D.series l d * (u l).toMvPowerSeries ^ n := by
  simp [TapData.series, TapData.append, Fintype.prod_sum_type, mul_assoc]

theorem append_delete (D : TapData J R M F K) (p : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (l : Fin (D.dim D.center)) (d : F → Nat) :
    (D.append p u).series l (Sum.elim d (fun _ => 0)) = D.series l d := by
  rw [append_series, pow_zero, mul_one]

theorem append_duplicate (D : TapData J R M F K) (f : F)
    (l : Fin (D.dim D.center)) (d : F → Nat) (n : Nat) :
    (D.append (D.pair f) (D.signal f)).series l (Sum.elim d (fun _ => n)) =
      D.series l (Function.update d f (d f+n)) := by
  rw [append_series]
  unfold TapData.series
  rw [← Finset.prod_erase_mul _ (fun x => (D.signal x l).toMvPowerSeries ^ d x) (Finset.mem_univ f),
      ← Finset.prod_erase_mul _ (fun x => (D.signal x l).toMvPowerSeries ^ Function.update d f (d f+n) x) (Finset.mem_univ f)]
  rw [Function.update_self, pow_add]
  have h : (∏ x ∈ (Finset.univ : Finset F).erase f,
      (D.signal x l).toMvPowerSeries ^ Function.update d f (d f+n) x) =
      ∏ x ∈ (Finset.univ : Finset F).erase f, (D.signal x l).toMvPowerSeries ^ d x := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h]
  ring

theorem rowExp_sub (d : R → Nat) (k : M →₀ Nat) (r : R) (n : Nat) :
    rowExp d k - Finsupp.single (Sum.inl r) n =
      rowExp (Function.update d r (d r - n)) k := by
  ext x
  cases x with
  | inl s =>
    by_cases h : s = r
    · subst s; simp
    · simp [Finsupp.single_apply, h, Function.update_of_ne h]
  | inr m => simp [Finsupp.single_apply]

theorem rowExp_le (d : R → Nat) (k : M →₀ Nat) (r : R) (n : Nat) :
    Finsupp.single (Sum.inl r) n ≤ rowExp d k ↔ n ≤ d r := by
  constructor
  · intro h
    simpa using h (Sum.inl r)
  · intro h
    intro x
    by_cases hx : x = Sum.inl r
    · subst x; simpa
    · simp [Finsupp.single_apply, hx]

theorem row_coeff (D : TapData J R M F K) (r : R)
    (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (k : M →₀ Nat) (n : Nat) :
    MvPowerSeries.coeff (rowExp e k)
      ((D.append (D.rows r) (fun _ => MvPolynomial.X (Sum.inl r))).series l (Sum.elim d (fun _ => n))) =
      if n ≤ e r then MvPowerSeries.coeff (rowExp (Function.update e r (e r-n)) k) (D.series l d)
      else 0 := by
  rw [append_series, MvPolynomial.coe_X, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial,
    rowExp_sub]
  by_cases h : n ≤ e r
  · rw [if_pos ((rowExp_le e k r n).mpr h), if_pos h, mul_one]
  · rw [if_neg (fun hh => h ((rowExp_le e k r n).mp hh)), if_neg h]

theorem held_series (D : TapData J R M F K) (p : Pair)
    (c : Fin (D.dim D.center) → K) (l : Fin (D.dim D.center)) (d : F → Nat) (n : Nat) :
    (D.append p (fun l => MvPolynomial.C (c l))).series l (Sum.elim d (fun _ => n)) =
      D.series l d * MvPowerSeries.C (c l ^ n) := by
  rw [append_series, MvPolynomial.coe_C, map_pow]

theorem held_coeff (D : TapData J R M F K) (p : Pair)
    (c : Fin (D.dim D.center) → K) (l : Fin (D.dim D.center)) (d : F → Nat)
    (e : R → Nat) (k : M →₀ Nat) (n : Nat) :
    MvPowerSeries.coeff (rowExp e k)
      ((D.append p (fun l => MvPolynomial.C (c l))).series l (Sum.elim d (fun _ => n))) =
      MvPowerSeries.coeff (rowExp e k) (D.series l d) * c l ^ n := by
  rw [held_series, MvPowerSeries.coeff_mul_C]

theorem product_series (D : TapData J R M F K) (p q : Pair)
    (u v : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (l : Fin (D.dim D.center)) (d : F → Nat) (n : Nat) :
    (D.append p (fun l => u l*v l)).series l (Sum.elim d (fun _ => n)) =
      ((D.append p u).append q v).series l (Sum.elim (Sum.elim d (fun _ => n)) (fun _ => n)) := by
  simp [TapData.series, TapData.append, Fintype.prod_sum_type, map_mul, mul_pow, mul_assoc]

theorem duplicate_total {N : Nat} (u v : Fin N → Nat) :
    (∑ i, (u i + v i)) = (∑ i, u i) + ∑ i, v i := Finset.sum_add_distrib

theorem row_total {N : Nat} (e d : Fin N → Nat) (h : ∀ i, d i ≤ e i) :
    (∑ i, (e i - d i)) + ∑ i, d i = ∑ i, e i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (h i)

theorem degree_bound {N C a : Nat} (d : Fin N → Nat) (hd : ∑ i, d i = a) (ha : a ≤ C*N)
    (i : Fin N) : d i ≤ C*N := by
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hd ▸ ha)

theorem held_integral_pow (v : AbsoluteValue K Real) (c : K) (hc : v c ≤ 1) (n : Nat) :
    v (c ^ n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ (v.nonneg _) hc

theorem diagonal_integral (v : AbsoluteValue K Real) {A B : Type}
    (select : B → A) (c : B → K) (hc : ∀ b, v (c b) ≤ 1) :
    ∀ b a, v (if a = select b then c b else 0) ≤ 1 := by
  classical
  intro b a
  split_ifs <;> simp [hc]

-- Work with decoded per-copy degree arrays, then apply the actual marker extraction.
def decodedCoeff (D : TapData J R M F K) (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) :
    MvPowerSeries M K := fun k => MvPowerSeries.coeff (rowExp e k) (D.series l d)

@[simp] theorem decodedCoeff_coeff (D : TapData J R M F K) (l : Fin (D.dim D.center))
    (d : F → Nat) (e : R → Nat) (k : M →₀ Nat) :
    MvPowerSeries.coeff k (decodedCoeff D l d e) = MvPowerSeries.coeff (rowExp e k) (D.series l d) := rfl

theorem decoded_delete (D : TapData J R M F K) (p : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (l : Fin (D.dim D.center))
    (d : F → Nat) (e : R → Nat) :
    decodedCoeff (D.append p u) l (Sum.elim d (fun _ => 0)) e = decodedCoeff D l d e := by
  ext k
  simp only [decodedCoeff_coeff, append_delete]

theorem decoded_duplicate (D : TapData J R M F K) (f : F)
    (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (n : Nat) :
    decodedCoeff (D.append (D.pair f) (D.signal f)) l (Sum.elim d (fun _ => n)) e =
      decodedCoeff D l (Function.update d f (d f+n)) e := by
  ext k
  simp only [decodedCoeff_coeff, append_duplicate]

theorem decoded_row (D : TapData J R M F K) (r : R)
    (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (n : Nat) :
    decodedCoeff (D.append (D.rows r) (fun _ => MvPolynomial.X (Sum.inl r))) l (Sum.elim d (fun _ => n)) e =
      if n ≤ e r then decodedCoeff D l d (Function.update e r (e r-n)) else 0 := by
  ext k
  by_cases hn : n ≤ e r
  · rw [if_pos hn]
    simp only [decodedCoeff_coeff, row_coeff, if_pos hn]
  · rw [if_neg hn, map_zero]
    simp only [decodedCoeff_coeff, row_coeff, if_neg hn]

theorem decoded_held (D : TapData J R M F K) (p : Pair)
    (c : Fin (D.dim D.center) → K) (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (n : Nat) :
    decodedCoeff (D.append p (fun l => MvPolynomial.C (c l))) l (Sum.elim d (fun _ => n)) e =
      decodedCoeff D l d e * MvPowerSeries.C (c l ^ n) := by
  ext k
  rw [MvPowerSeries.coeff_mul_C]
  simp only [decodedCoeff_coeff, held_coeff]

theorem decoded_product (D : TapData J R M F K) (p q : Pair)
    (u v : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (n : Nat) :
    decodedCoeff (D.append p (fun l => u l*v l)) l (Sum.elim d (fun _ => n)) e =
      decodedCoeff ((D.append p u).append q v) l (Sum.elim (Sum.elim d (fun _ => n)) (fun _ => n)) e := by
  ext k
  simp only [decodedCoeff_coeff]
  exact congrArg (MvPowerSeries.coeff (rowExp e k)) (product_series D p q u v l d n)

-- This is the actual marker coefficient of the N-copy products, not a power of a
-- one-copy coefficient. A single invalid row-copy makes the whole product zero.
theorem marker_row {N : Nat} (D : TapData J R M F K) (r : R)
    (l : Fin N → Fin (D.dim D.center)) (d : Fin N → F → Nat) (e : Fin N → R → Nat)
    (n : Fin N → Nat) (k : M →₀ Nat) :
    MvPowerSeries.coeff k (∏ i, decodedCoeff
      (D.append (D.rows r) (fun _ => MvPolynomial.X (Sum.inl r))) (l i)
      (Sum.elim (d i) (fun _ => n i)) (e i)) =
      if ∀ i, n i ≤ e i r then MvPowerSeries.coeff k
        (∏ i, decodedCoeff D (l i) (d i) (Function.update (e i) r (e i r-n i))) else 0 := by
  simp only [decoded_row]
  by_cases h : ∀ i, n i ≤ e i r
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hp : (∏ i, if n i ≤ e i r then
      decodedCoeff D (l i) (d i) (Function.update (e i) r (e i r-n i)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp, if_neg h, map_zero]

theorem marker_held {N : Nat} (D : TapData J R M F K) (p : Pair)
    (c : Fin (D.dim D.center) → K) (l : Fin N → Fin (D.dim D.center))
    (d : Fin N → F → Nat) (e : Fin N → R → Nat) (n : Fin N → Nat) (k : M →₀ Nat) :
    MvPowerSeries.coeff k (∏ i, decodedCoeff (D.append p (fun l => MvPolynomial.C (c l)))
      (l i) (Sum.elim (d i) (fun _ => n i)) (e i)) =
    MvPowerSeries.coeff k (∏ i, decodedCoeff D (l i) (d i) (e i)) * ∏ i, c (l i) ^ n i := by
  simp only [decoded_held, Finset.prod_mul_distrib, ← map_prod, MvPowerSeries.coeff_mul_C]

theorem binary_expansion {A : Type*} [CommSemiring A] (u v : A) (n : Nat) :
    (u+v)^n = ∑ j : Fin (n+1), u^ (n-j.val) * v^j.val * (n.choose j.val : A) := by
  rw [add_comm u v, add_pow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- The local binomial matrix entries are p-integral solely by the nonarchimedean inequality.
theorem nat_integral (v : AbsoluteValue K Real) (hn : IsNonarchimedean v) (n : Nat) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hn _ _).trans (max_le ih (by simp))

theorem binomial_integral (v : AbsoluteValue K Real) (hn : IsNonarchimedean v)
    (n j : Nat) : v (n.choose j : K) ≤ 1 := nat_integral v hn _

-- General local pull/diagonal matrices: duplication is not an injective
-- subsample, but each output tuple selects exactly one old tuple.
def pullMap {I : Type} (T U : Sect.Tensor I K) (e : ∀ j, Fin (U.1 j) → Fin (T.1 j))
    (c : ∀ j, Fin (U.1 j) → K) : Sect.LocalMaps I T U :=
  fun j y x => if x = e j y then c j y else 0

theorem pull_integral {I : Type} (v : AbsoluteValue K Real) (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Fin (T.1 j)) (c : ∀ j, Fin (U.1 j) → K)
    (hc : ∀ j y, v (c j y) ≤ 1) :
    Sect.integralMaps I v T U (pullMap T U e c) := by
  intro j y x
  unfold pullMap
  split <;> simp [hc]

theorem pull_takesTo {I : Type} [Fintype I] (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Fin (T.1 j)) (c : ∀ j, Fin (U.1 j) → K)
    (h : ∀ y, U.2 y = T.2 (fun j => e j (y j)) * ∏ j, c j (y j)) :
    Sect.takesTo I T U (pullMap T U e c) := by
  intro y
  rw [h y]
  symm
  refine (Finset.sum_eq_single_of_mem (fun j => e j (y j)) (Finset.mem_univ _) ?_).trans ?_
  · intro x _ hx
    have he : ∃ j, x j ≠ e j (y j) := by
      by_contra! he
      exact hx (funext he)
    obtain ⟨j,hj⟩ := he
    have hz : ∏ j', pullMap T U e c j' (y j') (x j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pullMap,hj])
    simp [hz]
  · simp [pullMap]

theorem pull_source_nonzero {I : Type} [Fintype I] (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Fin (T.1 j)) (c : ∀ j, Fin (U.1 j) → K)
    (h : ∀ y, U.2 y = T.2 (fun j => e j (y j)) * ∏ j, c j (y j))
    (hn : Sect.nonzero I U) : Sect.nonzero I T := by
  obtain ⟨y,hy⟩ := hn
  exact ⟨fun j => e j (y j), fun hz => hy (by rw [h y,hz,zero_mul])⟩

theorem score_append (D : TapData J R M F K) (p : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (e : R → Nat) (d : F → Nat) (n : Nat) (k : M →₀ Nat) :
    (D.append p u).score (Sum.elim e (Sum.elim d (fun _ => n))) k =
      D.score (Sum.elim e d) k + p.2 * (n : Real) / D.t := by
  simp [TapData.score,Fintype.sum_sum_type]
  ring

theorem sum_update_real {I : Type} [Fintype I] (b : I → Real) (d : I → Nat) (i : I) (n : Nat) :
    ∑ j : I, b j * (Function.update d i n j : Real) =
      (∑ j : I, b j * (d j : Real)) + b i*((n : Real)-d i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have h : (∑ j ∈ (Finset.univ : Finset I).erase i, b j * (Function.update d i n j : Real)) =
      ∑ j ∈ (Finset.univ : Finset I).erase i, b j * (d j : Real) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  ring

theorem score_duplicate (D : TapData J R M F K) (f : F) (e : R → Nat)
    (d : F → Nat) (n : Nat) (k : M →₀ Nat) :
    (D.append (D.pair f) (D.signal f)).score (Sum.elim e (Sum.elim d (fun _ => n))) k =
      D.score (Sum.elim e (Function.update d f (d f+n))) k := by
  rw [score_append]
  unfold TapData.score
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_update_real, Nat.cast_add]
  ring

theorem score_row (D : TapData J R M F K) (r : R) (e : R → Nat)
    (d : F → Nat) (n : Nat) (hn : n ≤ e r) (k : M →₀ Nat) :
    (D.append (D.rows r) (fun _ => MvPolynomial.X (Sum.inl r))).score
        (Sum.elim e (Sum.elim d (fun _ => n))) k =
      D.score (Sum.elim (Function.update e r (e r-n)) d) k := by
  rw [score_append]
  unfold TapData.score
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_update_real, Nat.cast_sub hn]
  ring

theorem binary_block {A : Type*} [CommSemiring A] {N : Nat}
    (u v : Fin N → A) (n : Fin N → Nat) :
    (∏ i, (u i+v i)^n i) =
      ∑ j : (∀ i, Fin (n i+1)), ∏ i,
        u i^(n i-(j i).val) * v i^(j i).val * ((n i).choose (j i).val : A) := by
  simp only [binary_expansion]
  exact Fintype.prod_sum _

theorem split_total_bound {N C : Nat} (n : Fin N → Nat)
    (j : ∀ i, Fin (n i+1)) (hn : ∑ i, n i ≤ C*N) :
    (∑ i, (j i).val) ≤ C*N ∧ (∑ i, (n i-(j i).val)) ≤ C*N ∧
    (∑ i, (n i-(j i).val)) + ∑ i, (j i).val = ∑ i, n i := by
  have h : ∀ i, (j i).val ≤ n i := fun i => Nat.lt_succ_iff.mp (j i).isLt
  exact ⟨(Finset.sum_le_sum (fun i _ => h i)).trans hn,
    (Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)).trans hn, row_total _ _ h⟩

end TapSectors




namespace TapPrimitivePull
open Sect TapSectors SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I
abbrev OldD (R F : Type) := Sum R F
abbrev NewD (R F : Type) := Sum R (Sum F Unit)
abbrev OldLeg (J R F : Type) := Sum J (OldD R F)
abbrev NewLeg (J R F : Type) := Sum J (NewD R F)
def ld : OldD R F → NewD R F := Sum.map id Sum.inl
def ll : OldLeg J R F → NewLeg J R F := Sum.map id ld

def addDegree {N a b : Nat} (x : Degree N a) (y : Degree N b) : Degree N (a+b) :=
  ⟨fun h => ⟨(x.val h).val+(y.val h).val,by have := (x.val h).isLt; have := (y.val h).isLt; omega⟩,
    by rw [Finset.sum_add_distrib,x.property,y.property]⟩

def mkDegree {N : Nat} (x : Fin N → Nat) : Degree N (∑ h, x h) :=
  ⟨fun h => ⟨x h,Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h))⟩,rfl⟩

-- Actual coefficient of a regrouped sector written using its decoded index.
def localIndex (D : TapData J R M F K) (N : Nat) (t : Sum R F → Nat)
    (p : Sum J (Sum R F) → L) (s : L)
    (z : Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (j : {j : Sum J (Sum R F) // p j = s}) :
    Index Sum.inr D.dim' N t j.val :=
  (enc Sum.inr D.dim' N t j.val).symm
    ((blockEquiv _ L p (D.sector N t 0) s).symm z j)

-- Simplify regrouped tensor's coefficients to the exact per-copy product.
theorem regrouped_coeff (D : TapData J R M F K) (N : Nat) (t : Sum R F → Nat)
    (k : M →₀ Nat) (p : Sum J (Sum R F) → L)
    (y : ∀ s : L, Fin ((regroup _ L p (D.sector N t k)).1 s)) :
    (regroup _ L p (D.sector N t k)).2 y =
      MvPowerSeries.coeff k (∏ h : Fin N, D.coefficient
        (fun j => (localIndex D N t p (p j) (y (p j)) ⟨j,rfl⟩).1 h)
        (fun d => (((localIndex D N t p (p (Sum.inr d)) (y (p (Sum.inr d))) ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩).val h).val)) := by
  rfl

-- The coefficient-level operation is exact on arbitrary compatible original label tuples.
theorem duplicate_coefficient (D : TapData J R M F K) (f : F)
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((D.append (D.pair f) (D.signal f)).dim' j))
    (d : NewD R F → Nat) (hx : ∀ j : J, x (Sum.inl j) = y (Sum.inl j)) :
    (D.append (D.pair f) (D.signal f)).coefficient y d =
      D.coefficient x (Sum.elim (fun r => d (Sum.inl r))
        (Function.update (fun f => d (Sum.inr (Sum.inl f))) f
          (d (Sum.inr (Sum.inl f))+d (Sum.inr (Sum.inr ()))))) := by
  classical
  let D' := D.append (D.pair f) (D.signal f)
  let w : (j : J) → Fin (D.dim j) := fun j => y (Sum.inl j)
  have hxy : (fun j : J => x (Sum.inl j)) = w := funext hx
  change (@ite _ (∀ j, w j = D.labels (w D.center) j) (Classical.propDecidable _)
      (decodedCoeff D' (w D.center) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0) =
    (@ite _ (∀ j, x (Sum.inl j) = D.labels (x (Sum.inl D.center)) j) (Classical.propDecidable _)
      (decodedCoeff D (x (Sum.inl D.center))
        (Function.update (fun f => d (Sum.inr (Sum.inl f))) f
          (d (Sum.inr (Sum.inl f))+d (Sum.inr (Sum.inr ())))) (fun r => d (Sum.inl r))) 0)
  have hd : (fun f : Sum F Unit => d (Sum.inr f)) =
        Sum.elim (fun f => d (Sum.inr (Sum.inl f))) (fun _ => d (Sum.inr (Sum.inr ()))) := by
      funext x; cases x with | inl => rfl | inr u => cases u; rfl
  have hh := congrArg (fun z : (j : J) → Fin (D.dim j) =>
    @ite _ (∀ j, z j = D.labels (z D.center) j) (Classical.propDecidable _)
      (decodedCoeff D (z D.center)
        (Function.update (fun f => d (Sum.inr (Sum.inl f))) f
          (d (Sum.inr (Sum.inl f))+d (Sum.inr (Sum.inr ())))) (fun r => d (Sum.inl r))) 0) hxy
  apply Eq.trans _ hh.symm
  rw [hd]
  by_cases h : ∀ j, w j = D.labels (w D.center) j
  · simp only [if_pos h,D',decoded_duplicate]
  · simp only [if_neg h]

end TapPrimitivePull

namespace TapPrimitivePull
open Sect TapSectors
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {I : Type} [Fintype I]
noncomputable def partialPull (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Option (Fin (T.1 j))) (c : ∀ j, Fin (U.1 j) → K) :
    Sect.LocalMaps I T U := fun j y x => if e j y = some x then c j y else 0

theorem partialPull_integral (v : AbsoluteValue K Real) (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Option (Fin (T.1 j))) (c : ∀ j, Fin (U.1 j) → K)
    (hc : ∀ j y, v (c j y) ≤ 1) : Sect.integralMaps I v T U (partialPull T U e c) := by
  classical
  intro j y x
  unfold partialPull
  split <;> simp [hc]

theorem partialPull_takesTo (T U : Sect.Tensor I K)
    (e : ∀ j, Fin (U.1 j) → Option (Fin (T.1 j))) (c : ∀ j, Fin (U.1 j) → K)
    (valid : ∀ (y : ∀ j, Fin (U.1 j)) (x : ∀ j, Fin (T.1 j)),
      (∀ j, e j (y j) = some (x j)) → U.2 y = T.2 x * ∏ j, c j (y j))
    (invalid : ∀ (y : ∀ j, Fin (U.1 j)), (∃ j, e j (y j) = none) → U.2 y = 0) :
    Sect.takesTo I T U (partialPull T U e c) := by
  classical
  intro y
  by_cases h : ∃ j, e j (y j) = none
  · rw [invalid y h]
    obtain ⟨j,hj⟩ := h
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hz : partialPull T U e c j (y j) (x j) = 0 := by simp [partialPull,hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]
  · have hx (j : I) : ∃ x, e j (y j) = some x := by
      cases he : e j (y j) with
      | none => exact (h ⟨j,he⟩).elim
      | some x => exact ⟨x,rfl⟩
    let x0 (j : I) := Classical.choose (hx j)
    have hx0 (j : I) : e j (y j) = some (x0 j) := Classical.choose_spec (hx j)
    rw [valid y x0 hx0]
    symm
    rw [Finset.sum_eq_single x0]
    · simp [partialPull,hx0]
    · intro x _ hx
      have hz : ∃ j, x j ≠ x0 j := by
        by_contra! h; exact hx (funext h)
      obtain ⟨j,hj⟩ := hz
      have hzero : partialPull T U e c j (y j) (x j) = 0 := by
        simp [partialPull,hx0,Ne.symm hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero,mul_zero]
    · simp
end TapPrimitivePull

namespace TapPrimitivePull
open Sect TapSectors SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I
abbrev extra : NewD R F := Sum.inr (Sum.inr ())
def dupTot (f : F) (t : NewD R F → Nat) (d : OldD R F) : Nat :=
  if d = Sum.inr f then t (ld d)+t extra else t (ld d)

def degreeCast {N a b : Nat} (hh : a=b) (x : Degree N a) : Degree N b := hh ▸ x
@[simp] theorem degreeCast_val {N a b : Nat} (hh : a=b) (x : Degree N a) (i : Fin N) :
    ((degreeCast hh x).val i).val = (x.val i).val := by subst b; rfl

def dupLocalIndex (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j = s}) :
    Index Sum.inr D.dim' N (dupTot f t) j.val := by
  let E := D.append (D.pair f) (D.signal f)
  have hj : q (ll j.val) = s := (hp _).trans j.property
  let v := localIndex E N t q s z ⟨ll j.val,hj⟩
  have hdims (l : OldLeg J R F) : E.dim' (ll l) = D.dim' l := by cases l <;> rfl
  refine ⟨fun h => Fin.cast (hdims j.val) (v.1 h),fun d => ?_⟩
  have hleg : ll j.val = Sum.inr (ld d.val) := by
    exact (congrArg ll d.property).symm
  let a : Degree N (t (ld d.val)) := v.2 ⟨ld d.val,hleg.symm⟩
  by_cases hd : d.val = Sum.inr f
  · have hs : q (Sum.inr (extra : NewD R F)) = s := by
      exact hf.trans ((congrArg (fun d => p (Sum.inr d)) hd.symm).trans ((congrArg p d.property).trans j.property))
    let b := (localIndex E N t q s z ⟨Sum.inr extra,hs⟩).2 ⟨extra,rfl⟩
    exact degreeCast (show t (ld d.val)+t extra = dupTot f t d.val from (if_pos hd).symm) (addDegree a b)
  · exact degreeCast (show t (ld d.val) = dupTot f t d.val from (if_neg hd).symm) a

def duplicatePullCoord (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s)) :
    Fin ((regroup _ L p (D.sector N (dupTot f t) 0)).1 s) :=
  blockEquiv _ L p (D.sector N (dupTot f t) 0) s (fun j =>
    enc Sum.inr D.dim' N (dupTot f t) j.val (dupLocalIndex D f N t p q hp hf s z j))

theorem duplicate_decode (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j = s}) :
    localIndex D N (dupTot f t) p s (duplicatePullCoord D f N t p q hp hf s z) j =
      dupLocalIndex D f N t p q hp hf s z j := by
  let E := blockEquiv (OldLeg J R F) L p (D.sector N (dupTot f t) 0) s
  let z0 : Block (OldLeg J R F) L p (D.sector N (dupTot f t) 0) s := fun j =>
    enc Sum.inr D.dim' N (dupTot f t) j.val (dupLocalIndex D f N t p q hp hf s z j)
  change (enc Sum.inr D.dim' N (dupTot f t) j.val).symm ((E.symm (E z0)) j) = _
  rw [E.symm_apply_apply]
  change (enc Sum.inr D.dim' N (dupTot f t) j.val).symm ((enc Sum.inr D.dim' N (dupTot f t) j.val) _) = _
  exact Equiv.symm_apply_apply _ _

theorem localIndex_at (D : TapData J R M F K) (N : Nat) (t : Sum R F → Nat)
    (p : Sum J (Sum R F) → L)
    (y : ∀ s : L, Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (j : Sum J (Sum R F)) (s : L) (h : p j = s) :
    localIndex D N t p s (y s) ⟨j,h⟩ = localIndex D N t p (p j) (y (p j)) ⟨j,rfl⟩ := by
  subst s
  rfl

theorem dupLabel (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s))
    (j : J) (hj : p (Sum.inl j) = s) (h : Fin N) :
    (dupLocalIndex D f N t p q hp hf s z ⟨Sum.inl j,hj⟩).1 h =
      (localIndex (D.append (D.pair f) (D.signal f)) N t q s z ⟨Sum.inl j,(hp _).trans hj⟩).1 h := by
  apply Fin.ext
  rfl

theorem dupOldDeg (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s))
    (d : OldD R F) (hd : p (Sum.inr d) = s) (h : Fin N) (hne : d ≠ Sum.inr f) :
    (((dupLocalIndex D f N t p q hp hf s z ⟨Sum.inr d,hd⟩).2 ⟨d,rfl⟩).val h).val =
      (((localIndex (D.append (D.pair f) (D.signal f)) N t q s z
        ⟨Sum.inr (ld d),(hp _).trans hd⟩).2 ⟨ld d,rfl⟩).val h).val := by
  simp [dupLocalIndex,hne]
  rfl

theorem dupNewDeg (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)))
    (s : L) (z : Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s))
    (hd : p (Sum.inr (Sum.inr f)) = s) (h : Fin N) :
    (((dupLocalIndex D f N t p q hp hf s z ⟨Sum.inr (Sum.inr f),hd⟩).2 ⟨Sum.inr f,rfl⟩).val h).val =
      (((localIndex (D.append (D.pair f) (D.signal f)) N t q s z
        ⟨Sum.inr (ld (Sum.inr f)),(hp _).trans hd⟩).2 ⟨ld (Sum.inr f),rfl⟩).val h).val +
      (((localIndex (D.append (D.pair f) (D.signal f)) N t q s z
        ⟨Sum.inr extra,hf.trans hd⟩).2 ⟨extra,rfl⟩).val h).val := by
  simp [dupLocalIndex,addDegree]
  rfl
end TapPrimitivePull

namespace TapPrimitivePull
open Sect TapSectors SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem duplicate_exact (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (k : M →₀ Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f))) :
    let T := regroup _ L p (D.sector N (dupTot f t) k)
    let U := regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t k)
    ∀ y, U.2 y = T.2 (fun s => duplicatePullCoord D f N t p q hp hf s (y s)) := by
  classical
  dsimp only
  intro y
  change (∀ s : L, Fin ((regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t 0)).1 s)) at y
  rw [regrouped_coeff (D.append (D.pair f) (D.signal f)) N t k q y, regrouped_coeff D N (dupTot f t) k p (fun s => duplicatePullCoord D f N t p q hp hf s (y s))]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro h _
  let E := D.append (D.pair f) (D.signal f)
  let C (j : NewLeg J R F) := localIndex E N t q (q j) (y (q j)) ⟨j,rfl⟩
  let x (j : OldLeg J R F) := localIndex D N (dupTot f t) p (p j)
    (duplicatePullCoord D f N t p q hp hf (p j) (y (p j))) ⟨j,rfl⟩
  let e (d : NewD R F) : Nat := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  let e' (d : OldD R F) : Nat := (((x (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  have hlabels (j : J) : (x (Sum.inl j)).1 h = (C (Sum.inl j)).1 h := by
    change (localIndex D N (dupTot f t) p (p (Sum.inl j)) _ ⟨Sum.inl j,rfl⟩).1 h = _
    rw [duplicate_decode D f N t p q hp hf _ _ _,dupLabel D f N t p q hp hf _ _ j rfl h]
    have hh := localIndex_at E N t q y (Sum.inl j) (p (Sum.inl j)) (hp (Sum.inl j))
    rw [hh]
  have hdeg (d : OldD R F) (hd : d ≠ Sum.inr f) : e' d = e (ld d) := by
    change (((localIndex D N (dupTot f t) p (p (Sum.inr d)) _ ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩).val h).val = _
    rw [duplicate_decode D f N t p q hp hf _ _ _,dupOldDeg D f N t p q hp hf _ _ d rfl h hd]
    have hh := localIndex_at E N t q y (Sum.inr (ld d)) (p (Sum.inr d)) (hp (Sum.inr d))
    rw [hh]
  have hdegf : e' (Sum.inr f) = e (ld (Sum.inr f)) + e extra := by
    change (((localIndex D N (dupTot f t) p (p (Sum.inr (Sum.inr f))) _ ⟨Sum.inr (Sum.inr f),rfl⟩).2 ⟨Sum.inr f,rfl⟩).val h).val = _
    rw [duplicate_decode D f N t p q hp hf _ _ _,dupNewDeg D f N t p q hp hf _ _ rfl h]
    have hh := localIndex_at E N t q y (Sum.inr (ld (Sum.inr f))) (p (Sum.inr (Sum.inr f))) (hp (Sum.inr (Sum.inr f)))
    have hh' := localIndex_at E N t q y (Sum.inr extra) (p (Sum.inr (Sum.inr f))) hf
    rw [hh,hh']
  change E.coefficient (fun j => (C j).1 h) e = D.coefficient (fun j => (x j).1 h) e'
  rw [duplicate_coefficient D f (fun j => (x j).1 h) (fun j => (C j).1 h) e hlabels]
  congr 1
  funext d
  cases d with
  | inl r => exact (hdeg (Sum.inl r) (by simp)).symm
  | inr g =>
    by_cases he : g=f
    · subst g
      rw [Sum.elim_inr,Function.update_self]
      exact hdegf.symm
    · rw [Sum.elim_inr,Function.update_of_ne he]
      exact (hdeg (Sum.inr g) (by simpa using he)).symm

theorem duplicate_takesTo (D : TapData J R M F K) (f : F) (N : Nat) (t : NewD R F → Nat)
    (k : M →₀ Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f))) :
    let T := regroup _ L p (D.sector N (dupTot f t) k)
    let U := regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t k)
    ∃ H : LocalMaps L T U, takesTo L T U H ∧ ∀ v : AbsoluteValue K Real, integralMaps L v T U H := by
  dsimp only
  let T := regroup _ L p (D.sector N (dupTot f t) k)
  let U := regroup _ L q ((D.append (D.pair f) (D.signal f)).sector N t k)
  let e := duplicatePullCoord D f N t p q hp hf
  refine ⟨pullMap T U e (fun _ _ => 1),?_,?_⟩
  · apply pull_takesTo
    intro y
    rw [Finset.prod_const_one,mul_one]
    exact duplicate_exact D f N t k p q hp hf y
  · intro v
    exact pull_integral v T U e _ (by simp)
end TapPrimitivePull

namespace TapPrimitivePull
open Sect TapSectors
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F]
local instance (I : Type) : DecidableEq I := Classical.decEq I
theorem dupTot_bound (f : F) (t : NewD R F → Nat) (C N : Nat)
    (h : ∀ d, t d ≤ C*N) : ∀ d, dupTot f t d ≤ (2*C)*N := by
  intro d
  unfold dupTot
  rw [Nat.mul_assoc]
  split
  · have h1 := h (ld d)
    have h2 := h extra
    omega
  · have h1 := h (ld d)
    omega

theorem dupTot_score (D : TapData J R M F K) (f : F) (t : NewD R F → Nat) (k : M →₀ Nat) :
    (D.append (D.pair f) (D.signal f)).score t k = D.score (dupTot f t) k := by
  classical
  have h1 : t = Sum.elim (fun r => t (Sum.inl r))
      (Sum.elim (fun g => t (Sum.inr (Sum.inl g))) (fun _ => t extra)) := by
    funext x
    rcases x with x|x
    · rfl
    · rcases x with x|x
      · rfl
      · cases x
        rfl
  have h2 : dupTot f t = Sum.elim (fun r => t (Sum.inl r))
      (Function.update (fun g => t (Sum.inr (Sum.inl g))) f
        (t (Sum.inr (Sum.inl f))+t extra)) := by
    funext d
    cases d with
    | inl r => simp [dupTot,ld]
    | inr g =>
      by_cases hg : g=f
      · subst g; simp [dupTot,ld]
      · simp [dupTot,ld,hg,Function.update_of_ne hg]
  rw [h2, ← score_duplicate]
  exact congrArg (fun a => (D.append (D.pair f) (D.signal f)).score a k) h1
end TapPrimitivePull


namespace TapRemainingPull
open Sect TapSectors SectBlock SectRestriction TapPrimitivePull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def copyTot (t : NewD R F → Nat) : OldD R F → Nat := fun d => t (ld d)

def copyLocalIndex (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L q ((D.append a u).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j = s}) :
    Index Sum.inr D.dim' N (copyTot t) j.val := by
  let E := D.append a u
  have hj : q (ll j.val) = s := (hp _).trans j.property
  let v := localIndex E N t q s z ⟨ll j.val,hj⟩
  have hdims (l : OldLeg J R F) : E.dim' (ll l) = D.dim' l := by cases l <;> rfl
  refine ⟨fun h => Fin.cast (hdims j.val) (v.1 h),fun d => ?_⟩
  have hleg : ll j.val = Sum.inr (ld d.val) := (congrArg ll d.property).symm
  exact v.2 ⟨ld d.val,hleg.symm⟩

def copyCoord (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L q ((D.append a u).sector N t 0)).1 s)) :
    Fin ((regroup _ L p (D.sector N (copyTot t) 0)).1 s) :=
  blockEquiv _ L p (D.sector N (copyTot t) 0) s (fun j =>
    enc Sum.inr D.dim' N (copyTot t) j.val (copyLocalIndex D a u N t p q hp s z j))

theorem copy_decode (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L q ((D.append a u).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j = s}) :
    localIndex D N (copyTot t) p s (copyCoord D a u N t p q hp s z) j =
      copyLocalIndex D a u N t p q hp s z j := by
  let E := blockEquiv (OldLeg J R F) L p (D.sector N (copyTot t) 0) s
  let z0 : Block (OldLeg J R F) L p (D.sector N (copyTot t) 0) s := fun j =>
    enc Sum.inr D.dim' N (copyTot t) j.val (copyLocalIndex D a u N t p q hp s z j)
  change (enc Sum.inr D.dim' N (copyTot t) j.val).symm ((E.symm (E z0)) j) = _
  rw [E.symm_apply_apply]
  exact Equiv.symm_apply_apply _ _

theorem copyLabel (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L q ((D.append a u).sector N t 0)).1 s))
    (j : J) (hj : p (Sum.inl j) = s) (h : Fin N) :
    (copyLocalIndex D a u N t p q hp s z ⟨Sum.inl j,hj⟩).1 h =
      (localIndex (D.append a u) N t q s z ⟨Sum.inl j,(hp _).trans hj⟩).1 h := by
  apply Fin.ext
  rfl

theorem copyDeg (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : NewD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L q ((D.append a u).sector N t 0)).1 s))
    (d : OldD R F) (hd : p (Sum.inr d) = s) (h : Fin N) :
    (((copyLocalIndex D a u N t p q hp s z ⟨Sum.inr d,hd⟩).2 ⟨d,rfl⟩).val h).val =
      (((localIndex (D.append a u) N t q s z
        ⟨Sum.inr (ld d),(hp _).trans hd⟩).2 ⟨ld d,rfl⟩).val h).val := rfl

-- All underlying row/tap degrees and original tensor labels are transported
-- unchanged for the append of a held function.
theorem held_coefficient (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((D.append a (fun l => MvPolynomial.C (c l))).dim' j))
    (d : NewD R F → Nat) (hx : ∀ j : J, x (Sum.inl j) = y (Sum.inl j)) :
    (D.append a (fun l => MvPolynomial.C (c l))).coefficient y d =
      D.coefficient x (copyTot d) * MvPowerSeries.C (c (y (Sum.inl D.center)) ^ d extra) := by
  classical
  let E := D.append a (fun l => MvPolynomial.C (c l))
  let w : (j : J) → Fin (D.dim j) := fun j => y (Sum.inl j)
  have hxy : (fun j : J => x (Sum.inl j)) = w := funext hx
  change (@ite _ (∀ j, w j = D.labels (w D.center) j) (Classical.propDecidable _)
      (decodedCoeff E (w D.center) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0) =
    (@ite _ (∀ j, x (Sum.inl j) = D.labels (x (Sum.inl D.center)) j) (Classical.propDecidable _)
      (decodedCoeff D (x (Sum.inl D.center)) (fun f => d (ld (Sum.inr f))) (fun r => d (ld (Sum.inl r)))) 0) *
      MvPowerSeries.C (c (w D.center) ^ d extra)
  have hh := congrArg (fun z : (j : J) → Fin (D.dim j) =>
    @ite _ (∀ j, z j = D.labels (z D.center) j) (Classical.propDecidable _)
      (decodedCoeff D (z D.center) (fun f => d (ld (Sum.inr f))) (fun r => d (ld (Sum.inl r)))) 0) hxy
  apply Eq.trans _ (congrArg (fun z => z * MvPowerSeries.C (c (w D.center) ^ d extra)) hh).symm
  have hd : (fun f : Sum F Unit => d (Sum.inr f)) =
      Sum.elim (fun f => d (Sum.inr (Sum.inl f))) (fun _ => d extra) := by
    funext f
    cases f with | inl => rfl | inr u => cases u; rfl
  rw [hd]
  by_cases h : ∀ j, w j = D.labels (w D.center) j
  · simp only [if_pos h, E, decoded_held, ld]
    rfl
  · simp only [if_neg h, zero_mul]

-- Exact zero-degree deletion injection, built from actual old decoded legs.
def deleteTot (t : OldD R F → Nat) : NewD R F → Nat :=
  Sum.elim (fun r => t (Sum.inl r)) (Sum.elim (fun f => t (Sum.inr f)) (fun _ => 0))

def zeroDegree (N : Nat) : Degree N 0 :=
  ⟨fun _ => 0, by simp⟩

def deleteLocalIndex (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (j : {j : NewLeg J R F // q j = s}) :
    Index Sum.inr (D.append a u).dim' N (deleteTot t) j.val := by
  rcases j with ⟨j,hj⟩
  rcases j with j|d
  · let v := localIndex D N t p s z ⟨Sum.inl j, (hp (Sum.inl j)).symm.trans hj⟩
    refine ⟨v.1,fun e => ?_⟩
    exact (Sum.inr_ne_inl e.property).elim
  · rcases d with r|d
    · let v := localIndex D N t p s z ⟨Sum.inr (Sum.inl r),(hp (Sum.inr (Sum.inl r))).symm.trans hj⟩
      refine ⟨v.1,fun e => ?_⟩
      have he : e.val = Sum.inl r := Sum.inr.inj e.property
      have he' : e = ⟨Sum.inl r,rfl⟩ := Subtype.ext he
      subst e
      exact v.2 ⟨Sum.inl r,rfl⟩
    · rcases d with f|u'
      · let v := localIndex D N t p s z ⟨Sum.inr (Sum.inr f),(hp (Sum.inr (Sum.inr f))).symm.trans hj⟩
        refine ⟨v.1,fun e => ?_⟩
        have he : e.val = Sum.inr (Sum.inl f) := Sum.inr.inj e.property
        have he' : e = ⟨Sum.inr (Sum.inl f),rfl⟩ := Subtype.ext he
        subst e
        exact v.2 ⟨Sum.inr f,rfl⟩
      · cases u'
        refine ⟨fun _ => (0 : Fin 1), fun e => ?_⟩
        have he : e.val = extra := Sum.inr.inj e.property
        have he' : e = ⟨extra,rfl⟩ := Subtype.ext he
        subst e
        exact zeroDegree N

def deleteCoord (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L p (D.sector N t 0)).1 s)) :
    Fin ((regroup _ L q ((D.append a u).sector N (deleteTot t) 0)).1 s) :=
  blockEquiv _ L q ((D.append a u).sector N (deleteTot t) 0) s (fun j =>
    enc Sum.inr (D.append a u).dim' N (deleteTot t) j.val (deleteLocalIndex D a u N t p q hp s z j))

theorem delete_decode (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (j : {j : NewLeg J R F // q j = s}) :
    localIndex (D.append a u) N (deleteTot t) q s (deleteCoord D a u N t p q hp s z) j =
      deleteLocalIndex D a u N t p q hp s z j := by
  let E := blockEquiv (NewLeg J R F) L q ((D.append a u).sector N (deleteTot t) 0) s
  let z0 : Block (NewLeg J R F) L q ((D.append a u).sector N (deleteTot t) 0) s := fun j =>
    enc Sum.inr (D.append a u).dim' N (deleteTot t) j.val (deleteLocalIndex D a u N t p q hp s z j)
  change (enc Sum.inr (D.append a u).dim' N (deleteTot t) j.val).symm ((E.symm (E z0)) j) = _
  rw [E.symm_apply_apply]
  exact Equiv.symm_apply_apply _ _

theorem delete_coefficient (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((D.append a u).dim' j))
    (d : OldD R F → Nat) (hx : ∀ j : J, x (Sum.inl j) = y (Sum.inl j)) :
    (D.append a u).coefficient y (deleteTot d) = D.coefficient x d := by
  classical
  let w : (j : J) → Fin (D.dim j) := fun j => y (Sum.inl j)
  have hxy : (fun j : J => x (Sum.inl j)) = w := funext hx
  change (@ite _ (∀ j, w j = D.labels (w D.center) j) (Classical.propDecidable _)
      (decodedCoeff (D.append a u) (w D.center) (Sum.elim (fun f => d (Sum.inr f)) (fun _ => 0)) (fun r => d (Sum.inl r))) 0) =
    (@ite _ (∀ j, x (Sum.inl j) = D.labels (x (Sum.inl D.center)) j) (Classical.propDecidable _)
      (decodedCoeff D (x (Sum.inl D.center)) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0)
  have hh := congrArg (fun z : (j : J) → Fin (D.dim j) =>
    @ite _ (∀ j, z j = D.labels (z D.center) j) (Classical.propDecidable _)
      (decodedCoeff D (z D.center) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0) hxy
  apply Eq.trans _ hh.symm
  by_cases h : ∀ j, w j = D.labels (w D.center) j
  · simp only [if_pos h, decoded_delete]
  · simp only [if_neg h]

theorem deleteLabel (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (j : J) (hj : q (Sum.inl j) = s) (h : Fin N) :
    (deleteLocalIndex D a u N t p q hp s z ⟨Sum.inl j,hj⟩).1 h =
      (localIndex D N t p s z ⟨Sum.inl j,(hp _).symm.trans hj⟩).1 h := rfl

theorem deleteDeg (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (z : Fin ((regroup _ L p (D.sector N t 0)).1 s))
    (d : OldD R F) (hd : q (Sum.inr (ld d)) = s) (h : Fin N) :
    (((deleteLocalIndex D a u N t p q hp s z ⟨Sum.inr (ld d),hd⟩).2 ⟨ld d,rfl⟩).val h).val =
      (((localIndex D N t p s z ⟨Sum.inr d,(hp _).symm.trans hd⟩).2 ⟨d,rfl⟩).val h).val := by
  cases d <;> rfl

theorem delete_exact (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (k : M →₀ Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j) :
    let T := regroup _ L q ((D.append a u).sector N (deleteTot t) k)
    let U := regroup _ L p (D.sector N t k)
    ∀ y, U.2 y = T.2 (fun s => deleteCoord D a u N t p q hp s (y s)) := by
  classical
  dsimp only
  intro y
  change (∀ s : L, Fin ((regroup _ L p (D.sector N t 0)).1 s)) at y
  rw [regrouped_coeff D N t k p y, regrouped_coeff (D.append a u) N (deleteTot t) k q (fun s => deleteCoord D a u N t p q hp s (y s))]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro h _
  let E := D.append a u
  let C (j : OldLeg J R F) := localIndex D N t p (p j) (y (p j)) ⟨j,rfl⟩
  let x (j : NewLeg J R F) := localIndex E N (deleteTot t) q (q j)
    (deleteCoord D a u N t p q hp (q j) (y (q j))) ⟨j,rfl⟩
  let e (d : OldD R F) : Nat := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  let e' (d : NewD R F) : Nat := (((x (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  have hlabels (j : J) : (C (Sum.inl j)).1 h = (x (Sum.inl j)).1 h := by
    change _ = (localIndex E N (deleteTot t) q (q (Sum.inl j)) _ ⟨Sum.inl j,rfl⟩).1 h
    rw [delete_decode D a u N t p q hp _ _ _,deleteLabel D a u N t p q hp _ _ j rfl h]
    have hh := localIndex_at D N t p y (Sum.inl j) (q (Sum.inl j)) (hp (Sum.inl j)).symm
    rw [hh]
  have hdeg (d : OldD R F) : e' (ld d) = e d := by
    change (((localIndex E N (deleteTot t) q (q (Sum.inr (ld d))) _ ⟨Sum.inr (ld d),rfl⟩).2 ⟨ld d,rfl⟩).val h).val = _
    rw [delete_decode D a u N t p q hp _ _ _,deleteDeg D a u N t p q hp _ _ d rfl h]
    have hh := localIndex_at D N t p y (Sum.inr d) (q (Sum.inr (ld d))) (hp (Sum.inr d)).symm
    rw [hh]
  have hextra : e' extra = 0 := by
    have hlt := ((x (Sum.inr extra)).2 ⟨extra,rfl⟩).val h |>.isLt
    change e' extra < 1 at hlt
    omega
  have he : e' = deleteTot e := by
    funext d
    rcases d with r|d
    · exact hdeg (Sum.inl r)
    · rcases d with f|u'
      · exact hdeg (Sum.inr f)
      · cases u'; exact hextra
  change D.coefficient (fun j => (C j).1 h) e = E.coefficient (fun j => (x j).1 h) e'
  rw [he, delete_coefficient D a u (fun j => (C j).1 h) (fun j => (x j).1 h) e hlabels]

theorem delete_takesTo (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (N : Nat) (t : OldD R F → Nat)
    (k : M →₀ Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j) :
    let T := regroup _ L q ((D.append a u).sector N (deleteTot t) k)
    let U := regroup _ L p (D.sector N t k)
    ∃ H : LocalMaps L T U, takesTo L T U H ∧ ∀ v : AbsoluteValue K Real, integralMaps L v T U H := by
  dsimp only
  let T := regroup _ L q ((D.append a u).sector N (deleteTot t) k)
  let U := regroup _ L p (D.sector N t k)
  let e := deleteCoord D a u N t p q hp
  refine ⟨pullMap T U e (fun _ _ => 1),?_,?_⟩
  · apply pull_takesTo
    intro y
    rw [Finset.prod_const_one,mul_one]
    exact delete_exact D a u N t k p q hp y
  · intro v
    exact pull_integral v T U e _ (by simp)

abbrev LocalTuple (D : TapData J R M F K) (p : OldLeg J R F → L) (s : L) :=
  (j : {j : J // p (Sum.inl j) = s}) → Fin (D.dim j.val)

def heldValue (D : TapData J R M F K) (p : OldLeg J R F → L) (s : L)
    (H : LocalTuple D p s → K) (z : LocalTuple D p s) : K :=
  @ite K (∃ l, ∀ j, z j = D.labels l j.val) (Classical.propDecidable _) (H z) 0

theorem heldValue_integral (D : TapData J R M F K) (p : OldLeg J R F → L) (s : L)
    (H : LocalTuple D p s → K) (v : AbsoluteValue K Real)
    (hv : ∀ l, v (H (fun j => D.labels l j.val)) ≤ 1) (z : LocalTuple D p s) :
    v (heldValue D p s H z) ≤ 1 := by
  unfold heldValue
  split
  · rename_i h
    obtain ⟨l,hl⟩ := h
    have hh : z = (fun j : {j : J // p (Sum.inl j) = s} => D.labels l j.val) := funext hl
    rw [hh]
    exact hv l
  · simp

theorem heldValue_eq (D : TapData J R M F K) (p : OldLeg J R F → L) (s : L)
    (H : LocalTuple D p s → K) (z : LocalTuple D p s) (l : Fin (D.dim D.center))
    (hl : ∀ j, z j = D.labels l j.val) : heldValue D p s H z = H (fun j => D.labels l j.val) := by
  rw [heldValue, if_pos ⟨l,hl⟩, show z = _ from funext hl]

def heldLocalValue (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (N : Nat) (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (s : L) (H : LocalTuple D p s → K)
    (z : Fin ((regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t 0)).1 s))
    (h : Fin N) : K :=
  heldValue D p s H (fun j =>
    (localIndex (D.append a (fun l => MvPolynomial.C (c l))) N t q s z
      ⟨Sum.inl j.val,(hp (Sum.inl j.val)).trans j.property⟩).1 h)

def heldLocalWeight (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (N : Nat) (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (s : L) (hs : q (Sum.inr extra) = s)
    (H : LocalTuple D p s → K)
    (z : Fin ((regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t 0)).1 s)) : K :=
  ∏ h : Fin N, heldLocalValue D a c N t p q hp s H z h ^
    (((localIndex (D.append a (fun l => MvPolynomial.C (c l))) N t q s z
      ⟨Sum.inr extra,hs⟩).2 ⟨extra,rfl⟩).val h).val

theorem heldLocalWeight_integral (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (N : Nat) (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j) (s : L) (hs : q (Sum.inr extra) = s)
    (H : LocalTuple D p s → K) (v : AbsoluteValue K Real)
    (hv : ∀ l, v (H (fun j => D.labels l j.val)) ≤ 1)
    (z : Fin ((regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t 0)).1 s)) :
    v (heldLocalWeight D a c N t p q hp s hs H z) ≤ 1 := by
  unfold heldLocalWeight
  rw [map_prod]
  let P (h : Fin N) : K := heldLocalValue D a c N t p q hp s H z h ^
    (((localIndex (D.append a (fun l => MvPolynomial.C (c l))) N t q s z ⟨Sum.inr extra,hs⟩).2 ⟨extra,rfl⟩).val h).val
  have hP (h : Fin N) : v (P h) ≤ 1 := held_integral_pow v _ (heldValue_integral D p s H v hv _) _
  have hprod (f : Finset (Fin N)) : ∏ h ∈ f, v (P h) ≤ 1 := by
    induction f using Finset.induction_on with
    | empty => simp
    | insert h f hh ih =>
      rw [Finset.prod_insert hh]
      exact mul_le_one₀ (hP h) (Finset.prod_nonneg (fun _ _ => v.nonneg _)) ih
  exact hprod Finset.univ

theorem held_coefficient_local (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (p : OldLeg J R F → L) (s : L) (H : LocalTuple D p s → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val))
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((D.append a (fun l => MvPolynomial.C (c l))).dim' j))
    (d : NewD R F → Nat) (hx : ∀ j : J, x (Sum.inl j) = y (Sum.inl j)) :
    (D.append a (fun l => MvPolynomial.C (c l))).coefficient y d =
      D.coefficient x (copyTot d) *
        MvPowerSeries.C (heldValue D p s H (fun j => y (Sum.inl j.val)) ^ d extra) := by
  rw [held_coefficient D a c x y d hx]
  by_cases h : ∀ j : J, x (Sum.inl j) = D.labels (x (Sum.inl D.center)) j
  · have hl : ∀ j : {j : J // p (Sum.inl j) = s},
        y (Sum.inl j.val) = D.labels (y (Sum.inl D.center)) j.val := by
      intro j
      rw [← hx j.val, ← hx D.center]
      exact h j.val
    rw [heldValue_eq D p s H _ _ hl]
    exact congrArg (fun b : K => D.coefficient x (copyTot d) * MvPowerSeries.C (b ^ d extra)) (hc (y (Sum.inl D.center)))
  · have hz : D.coefficient x (copyTot d) = 0 := by
      unfold TapData.coefficient
      dsimp only
      exact if_neg h
    rw [hz,zero_mul,zero_mul]

theorem held_exact (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (N : Nat) (t : NewD R F → Nat) (k : M →₀ Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (hs : q (Sum.inr extra) = s) (H : LocalTuple D p s → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val)) :
    let T := regroup _ L p (D.sector N (copyTot t) k)
    let U := regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t k)
    ∀ y, U.2 y = T.2 (fun l => copyCoord D a (fun l => MvPolynomial.C (c l)) N t p q hp l (y l)) *
      heldLocalWeight D a c N t p q hp s hs H (y s) := by
  classical
  dsimp only
  intro y
  let u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)) := fun l => MvPolynomial.C (c l)
  let E := D.append a u
  change (∀ l : L, Fin ((regroup _ L q (E.sector N t 0)).1 l)) at y
  rw [regrouped_coeff E N t k q y, regrouped_coeff D N (copyTot t) k p
    (fun l => copyCoord D a u N t p q hp l (y l))]
  unfold heldLocalWeight
  rw [← MvPowerSeries.coeff_mul_C, map_prod (MvPowerSeries.C : K →+* MvPowerSeries M K), ← Finset.prod_mul_distrib]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro h _
  let C (j : NewLeg J R F) := localIndex E N t q (q j) (y (q j)) ⟨j,rfl⟩
  let x (j : OldLeg J R F) := localIndex D N (copyTot t) p (p j)
    (copyCoord D a u N t p q hp (p j) (y (p j))) ⟨j,rfl⟩
  let e (d : NewD R F) : Nat := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  let e' (d : OldD R F) : Nat := (((x (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  have hlabels (j : J) : (x (Sum.inl j)).1 h = (C (Sum.inl j)).1 h := by
    change (localIndex D N (copyTot t) p (p (Sum.inl j)) _ ⟨Sum.inl j,rfl⟩).1 h = _
    rw [copy_decode D a u N t p q hp _ _ _, copyLabel D a u N t p q hp _ _ j rfl h]
    have hh := localIndex_at E N t q y (Sum.inl j) (p (Sum.inl j)) (hp (Sum.inl j))
    rw [hh]
  have hdeg (d : OldD R F) : e' d = e (ld d) := by
    change (((localIndex D N (copyTot t) p (p (Sum.inr d)) _ ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩).val h).val = _
    rw [copy_decode D a u N t p q hp _ _ _, copyDeg D a u N t p q hp _ _ d rfl h]
    have hh := localIndex_at E N t q y (Sum.inr (ld d)) (p (Sum.inr d)) (hp (Sum.inr d))
    rw [hh]
  have he : e' = copyTot e := funext hdeg
  have hloc : heldLocalValue D a c N t p q hp s H (y s) h =
      heldValue D p s H (fun j => (C (Sum.inl j.val)).1 h) := by
    unfold heldLocalValue
    congr 1
    funext j
    have hh := localIndex_at E N t q y (Sum.inl j.val) s ((hp _).trans j.property)
    rw [hh]
  have hnew : (((localIndex E N t q s (y s) ⟨Sum.inr extra,hs⟩).2 ⟨extra,rfl⟩).val h).val =
      e extra := by
    rw [localIndex_at E N t q y (Sum.inr extra) s hs]
  change E.coefficient (fun j => (C j).1 h) e =
    D.coefficient (fun j => (x j).1 h) e' *
      MvPowerSeries.C (heldLocalValue D a c N t p q hp s H (y s) h ^
      (((localIndex E N t q s (y s) ⟨Sum.inr extra,hs⟩).2 ⟨extra,rfl⟩).val h).val)
  rw [he, hloc,hnew]
  exact held_coefficient_local D a c p s H hc _ _ e hlabels

theorem held_takesTo (D : TapData J R M F K) (a : Pair) (c : Fin (D.dim D.center) → K)
    (N : Nat) (t : NewD R F → Nat) (k : M →₀ Nat)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L) (hp : ∀ j, q (ll j) = p j)
    (s : L) (hs : q (Sum.inr extra) = s) (H : LocalTuple D p s → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val)) :
    let T := regroup _ L p (D.sector N (copyTot t) k)
    let U := regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t k)
    ∃ A : LocalMaps L T U, takesTo L T U A ∧ ∀ v : AbsoluteValue K Real,
      (∀ l, v (c l) ≤ 1) → integralMaps L v T U A := by
  classical
  dsimp only
  let T := regroup _ L p (D.sector N (copyTot t) k)
  let U := regroup _ L q ((D.append a (fun l => MvPolynomial.C (c l))).sector N t k)
  let e := copyCoord D a (fun l => MvPolynomial.C (c l)) N t p q hp
  let w (r : L) (z : Fin (U.1 r)) : K :=
    if h : r = s then heldLocalWeight D a c N t p q hp s hs H (cast (congrArg (fun j => Fin (U.1 j)) h) z) else 1
  refine ⟨pullMap T U e w, ?_, ?_⟩
  · apply pull_takesTo
    intro y
    have hprod : (∏ r : L, w r (y r)) = heldLocalWeight D a c N t p q hp s hs H (y s) := by
      rw [Finset.prod_eq_single s]
      · simp [w]
        rfl
      · intro r _ hr; simp [w,hr]
      · simp
    rw [hprod]
    exact held_exact D a c N t k p q hp s hs H hc y
  · intro v hv
    apply pull_integral
    intro r z
    unfold w
    split
    · apply heldLocalWeight_integral
      intro l
      rw [← hc]
      exact hv l
    · simp

theorem deleteTot_score (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (t : OldD R F → Nat) (k : M →₀ Nat) :
    (D.append a u).score (deleteTot t) k = D.score t k := by
  unfold deleteTot
  rw [score_append]
  have h : Sum.elim (fun r => t (Sum.inl r)) (fun f => t (Sum.inr f)) = t := by
    funext d; cases d <;> rfl
  rw [h]
  simp

theorem deleteTot_bound (t : OldD R F → Nat) (C N : Nat)
    (ht : ∀ d, t d ≤ C*N) : ∀ d, deleteTot t d ≤ C*N := by
  intro d
  rcases d with r|d
  · exact ht (Sum.inl r)
  · rcases d with f|u
    · exact ht (Sum.inr f)
    · exact Nat.zero_le _

theorem copyTot_score (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (t : NewD R F → Nat) (k : M →₀ Nat)
    (ha : a.2 = 0) : (D.append a u).score t k = D.score (copyTot t) k := by
  have ht : t = Sum.elim (fun r => t (Sum.inl r))
      (Sum.elim (fun f => t (Sum.inr (Sum.inl f))) (fun _ => t extra)) := by
    funext d; rcases d with r|d
    · rfl
    · rcases d with f|u
      · rfl
      · cases u; rfl
  rw [ht, score_append]
  simp only [ha, zero_mul, zero_div, add_zero]
  congr 1
  funext d
  cases d <;> rfl

end TapRemainingPull







namespace TapPressure
abbrev Point := ℝ × ℝ
abbrev Pair := Point × ℝ
def affine (a : Pair) (P : Point) : ℝ := a.1.1 * P.1 + a.1.2 * P.2 + a.2
def maximum (n : ℕ) (A : Fin (n+1) → Pair) (P : Point) : ℝ := ⨆ j, affine (A j) P
def ray : Set Pair := {x | x.1 = 0 ∧ x.2 ≤ 0}

theorem ray_convex : Convex ℝ ray := by
  intro x hx y hy a b ha hb hab
  change x.1 = 0 ∧ x.2 ≤ 0 at hx
  change y.1 = 0 ∧ y.2 ≤ 0 at hy
  change a • x.1 + b • y.1 = 0 ∧ a * x.2 + b*y.2 ≤ 0
  constructor
  · simp [hx.1,hy.1]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx.2,mul_nonpos_of_nonneg_of_nonpos hb hy.2]

theorem ray_closed : IsClosed ray := by
  exact (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)

theorem dual_eval (f : StrongDual ℝ Pair) (x : Pair) :
    f x = x.1.1 * f ((1,0),0) + x.1.2 * f ((0,1),0) + x.2 * f ((0,0),1) := by
  have hx : x = x.1.1 • (((1,0),0):Pair) + x.1.2 • (((0,1),0):Pair) + x.2 • (((0,0),1):Pair) := by
    rcases x with ⟨⟨x,y⟩,z⟩
    ext <;> simp
  calc
    f x = f (x.1.1 • (((1,0),0):Pair) + x.1.2 • (((0,1),0):Pair) + x.2 • (((0,0),1):Pair)) := congrArg f hx
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

theorem minorant_hull (n : ℕ) (A : Fin (n+1) → Pair) (b : Pair)
    (h : ∀ P, affine b P ≤ maximum n A P) :
    b ∈ convexHull ℝ (Set.range A) + ray := by
  classical
  let H := convexHull ℝ (Set.range A)
  have hc : IsCompact H := (Set.finite_range A).isCompact_convexHull ℝ
  have hclosed : IsClosed (H+ray) := ray_closed.vadd_left_of_isCompact hc
  by_contra hn
  obtain ⟨f,u,hu,hb⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull ℝ (Set.range A)).add ray_convex) hclosed hn
  have hA (i : Fin (n+1)) : f (A i) < u := by
    apply hu
    exact ⟨A i, subset_convexHull ℝ _ (Set.mem_range_self _), 0, by simp [ray], add_zero _⟩
  let c := f (((0,0),1):Pair)
  have hc0 : 0 ≤ c := by
    by_contra! hcneg
    let t : ℝ := (|u| + |f (A 0)| + 1) / (-c)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have hr : ((0,0),-t) ∈ ray := by simp [ray,ht]
    have hm := hu (A 0 + ((0,0),-t)) ⟨A 0, subset_convexHull ℝ _ (Set.mem_range_self _), _, hr, rfl⟩
    rw [map_add, dual_eval f ((0,0),-t)] at hm
    simp only [zero_mul,zero_add] at hm
    change f (A 0) + -t*c < u at hm
    have he : t * (-c) = |u| + |f (A 0)| + 1 := div_mul_cancel₀ _ (by linarith)
    linarith [le_abs_self u,neg_abs_le (f (A 0))]
  let D : ℝ := 1 + ∑ i, |(A i).2 - b.2|
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let e : ℝ := (f b - u) / D
  have he : 0 < e := div_pos (sub_pos.mpr hb) hD
  have hgap : ∀ i : Fin (n+1), f (A i) + e*(A i).2 < f b + e*b.2 := by
    intro i
    have hle : (A i).2 - b.2 ≤ D := by
      have hs : |(A i).2-b.2| ≤ ∑ j, |(A j).2-b.2| :=
        Finset.single_le_sum (f:=fun j => |(A j).2-b.2|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp [D]
      linarith [le_abs_self ((A i).2-b.2)]
    have hmul := mul_le_mul_of_nonneg_left hle he.le
    have heD : e*D = f b-u := div_mul_cancel₀ _ hD.ne'
    linarith [hA i]
  have hcpos : 0 < c+e := by linarith
  let P : Point := (f ((1,0),0)/(c+e), f ((0,1),0)/(c+e))
  have hstrict (i : Fin (n+1)) : affine (A i) P < affine b P := by
    have hg := hgap i
    rw [dual_eval f (A i), dual_eval f b] at hg
    change (A i).1.1*f ((1,0),0)+(A i).1.2*f ((0,1),0)+(A i).2*c+e*(A i).2 <
      b.1.1*f ((1,0),0)+b.1.2*f ((0,1),0)+b.2*c+e*b.2 at hg
    have hh : affine (A i) P * (c+e) < affine b P * (c+e) := by
      unfold affine
      dsimp [P]
      field_simp
      nlinarith
    exact lt_of_mul_lt_mul_right hh hcpos.le
  have hlt : maximum n A P < affine b P := by
    obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin (n+1) => affine (A i) P)
    exact (ciSup_le hi).trans_lt (hstrict i)
  exact (not_lt_of_ge (h P)) hlt

theorem minorant_barycentric (n : ℕ) (A : Fin (n+1) → Pair) (b : Pair)
    (h : ∀ P, affine b P ≤ maximum n A P) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (j : I → Fin (n+1)),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∑ i, w i • (A (j i)).1) = b.1 ∧ b.2 ≤ ∑ i, w i * (A (j i)).2 := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := minorant_hull n A b h
  obtain ⟨I, inst, w,z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  letI := inst
  choose j hj using hz
  refine ⟨I,inst,w,j,hw,hs,?_,?_⟩
  · have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.fst hxy
    change y.1 = 0 ∧ y.2 ≤ 0 at hy
    simp only [Prod.fst_add,hy.1,add_zero] at h2
    rw [← h2,← h1]
    simp only [Prod.fst_sum, Prod.smul_fst, ← hj]
  · have h1 := congrArg Prod.snd he
    have h2 := congrArg Prod.snd hxy
    change y.1 = 0 ∧ y.2 ≤ 0 at hy
    simp only [Prod.snd_add] at h2
    rw [← h2,← h1]
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← hj]
    linarith [hy.2]
end TapPressure

namespace TapPressure
variable {X : Type*}
def Stable (P : List X → EReal) (x : X) : Prop :=
  ∀ ctx, P (ctx ++ [x]) = P ctx

theorem append_stable (P : List X → EReal) (ctx additions : List X)
    (h : ∀ x ∈ additions, Stable P x) : P (ctx ++ additions) = P ctx := by
  induction additions generalizing ctx with
  | nil => simp
  | cons x xs ih =>
    rw [show ctx ++ x::xs = (ctx ++ [x]) ++ xs by simp]
    rw [ih (ctx ++ [x]) (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact h x (by simp) ctx

-- A useful contextual induction invariant, allowing prior taps as ambient context.
def Good (P : List X → EReal) (base : List X) (x : X) : Prop :=
  ∀ ctx, P (base ++ ctx ++ [x]) = P (base ++ ctx)

theorem append_good (P : List X → EReal) (base ctx additions : List X)
    (h : ∀ x ∈ additions, Good P base x) : P (base ++ ctx ++ additions) = P (base ++ ctx) := by
  induction additions generalizing ctx with
  | nil => simp
  | cons x xs ih =>
    rw [show base ++ ctx ++ x::xs = base ++ (ctx ++ [x]) ++ xs by simp [List.append_assoc]]
    rw [ih (ctx ++ [x]) (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simpa only [List.append_assoc] using h x (by simp) ctx
end TapPressure

namespace TapPressure
open Filter Sect SectCompD
universe u
variable {K : Type u} [Field K] {J J' : Type} [Fintype J] [Fintype J']
variable {D M D' M' : Type}

theorem pressure_transport (Q : Sect.QType K) (place : J → Sect.Point) (place' : J' → Sect.Point)
    (A : ℕ → Idx D M → Tensor J K) (A' : ℕ → Idx D' M' → Tensor J' K)
    (u : Idx D M → ℝ) (u' : Idx D' M' → ℝ)
    (h : ∀ n a, Admissible A n a →
      ∃ b, Admissible A' n b ∧ ∀ i,
      rate Q place A u (n i) (a i) ≤ rate Q place' A' u' (n i) (b i)) :
    pressure Q place A u ≤ pressure Q place' A' u' := by
  refine iSup_le fun n => iSup_le fun a => iSup_le fun ha => ?_
  obtain ⟨b,hb,hineq⟩ := h n a ha
  refine (limsup_le_limsup (Eventually.of_forall hineq)).trans ?_
  exact le_iSup_of_le n (le_iSup_of_le b (le_iSup
    (fun _ : Admissible A' n b => limsup (fun i => rate Q place' A' u' (n i) (b i)) atTop) hb))

theorem admissible_map (A : ℕ → Idx D M → Tensor J K) (A' : ℕ → Idx D' M' → Tensor J' K)
    (n : ℕ → ℕ) (a : ℕ → Idx D M) (b : ℕ → Idx D' M')
    (ha : Admissible A n a) (hnz : ∀ i, nonzero J' (A' (n i) (b i)))
    (hC : ∀ C : ℕ, (∀ i d, (a i).1 d ≤ C*n i) →
      (∀ i m, (a i).2 m ≤ C*n i) → ∃ C' : ℕ,
      (∀ i d, (b i).1 d ≤ C'*n i) ∧ (∀ i m, (b i).2 m ≤ C'*n i)) :
    Admissible A' n b := by
  refine ⟨ha.1,ha.2.1,hnz,?_⟩
  obtain ⟨C,h1,h2⟩ := ha.2.2.2
  exact hC C h1 h2
end TapPressure

namespace TapPressure
open Filter
open scoped Topology
theorem count_subexp (n count : ℕ → ℕ) (hn : ∀ i, 0 < n i) (hmono : StrictMono n)
    (C d : ℕ) (hcount : ∀ i, count i ≤ (C*n i+1)^d) :
    Tendsto (fun i => Real.log (count i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  let B : ℝ := (C:ℝ)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hlog : Tendsto (fun i => Real.log (n i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
  have hinv : Tendsto (fun i => (1:ℝ)/(n i : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast |>.congr (fun i => (one_div _).symm)
  have hupper : Tendsto (fun i => (d:ℝ)* (Real.log B * (1/(n i:ℝ)) + Real.log (n i:ℝ)/(n i:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinv).add hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro i
    apply div_nonneg _ (by positivity)
    by_cases h : count i = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
  · intro i
    have hi : 0 < (n i : ℝ) := by exact_mod_cast hn i
    have hN : 1 ≤ (n i : ℝ) := by exact_mod_cast hn i
    have hNb : 1 ≤ B * (n i : ℝ) := by
      dsimp [B]
      nlinarith
    have hle : (count i : ℝ) ≤ (B * (n i : ℝ))^d := by
      have hcast := (show (count i : ℝ) ≤ ((C:ℝ)*(n i:ℝ)+1)^d by exact_mod_cast hcount i)
      exact hcast.trans (pow_le_pow_left₀ (by positivity) (by dsimp [B]; nlinarith) _)
    have hh : Real.log (count i : ℝ) ≤ (d:ℝ)*Real.log (B*(n i:ℝ)) := by
      rw [← Real.log_pow]
      by_cases hzero : count i = 0
      · rw [hzero,Nat.cast_zero,Real.log_zero]; exact Real.log_nonneg (one_le_pow₀ hNb)
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero) hle
    rw [Real.log_mul hB.ne' hi.ne'] at hh
    apply (div_le_iff₀ hi).2
    calc
      Real.log (count i : ℝ) ≤ (d:ℝ)*(Real.log B+Real.log (n i:ℝ)) := hh
      _ = _ := by field_simp
end TapPressure

namespace TapIndexedTransport
open Sect SectCompD TapSectors Classical
universe u
variable {K : Type u} [Field K]
variable {J J' L : Type} [Fintype J] [Fintype J'] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem regroup_pull {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    (x : J → Point) (x' : J' → Point) (z : L → Point) (hz : Function.Injective z)
    (f : J → L) (f' : J' → L) (hf : ∀ j, z (f j)=x j)
    (hf' : ∀ j, z (f' j)=x' j)
    (T : Tensor J' K) (U : Tensor J K)
    (e : ∀ l, Fin ((regroup J L f U).1 l) → Fin ((regroup J' L f' T).1 l))
    (c : ∀ l, Fin ((regroup J L f U).1 l) → K)
    (h : ∀ y, (regroup J L f U).2 y =
        (regroup J' L f' T).2 (fun l => e l (y l)) * ∏ l, c l (y l))
    (hc : ∀ v : AbsoluteValue K ℝ, (∀ (p : ℕ) (param : ℝ), (Nat.Prime p ∧ 0<param ∧ IsNonarchimedean v ∧
      (∀ r : ℚ, v (r : K) = (padicNorm p r : ℝ))) → ∀ l a, v (c l a)≤1)) :
    Q J x U ≤ Q J' x' T := by
  rw [← hreg J L x z f hf U, ← hreg J' L x' z f' hf' T]
  have ht := pull_takesTo (regroup J' L f' T) (regroup J L f U) e c h
  rcases hops with hg | ⟨p,v,param,hp,hpar,hv,hr,hgeom⟩
  · exact (hg L z).1 hz _ _ _ ht
  · exact (hgeom L z).1 hz _ _ _
      (pull_integral v _ _ e c (hc v p param ⟨hp,hpar,hv,hr⟩)) ht

theorem regroup_pull_one {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    (x : J → Point) (x' : J' → Point) (z : L → Point) (hz : Function.Injective z)
    (f : J → L) (f' : J' → L) (hf : ∀ j, z (f j)=x j)
    (hf' : ∀ j, z (f' j)=x' j)
    (T : Tensor J' K) (U : Tensor J K)
    (e : ∀ l, Fin ((regroup J L f U).1 l) → Fin ((regroup J' L f' T).1 l))
    (h : ∀ y, (regroup J L f U).2 y = (regroup J' L f' T).2 (fun l => e l (y l))) :
    Q J x U ≤ Q J' x' T := by
  apply regroup_pull hreg hops x x' z hz f f' hf hf' T U e (fun _ _ => 1)
  · intro y
    simpa using h y
  · intro v p param _ l a
    simp

theorem pressure_pull {Q : QType K} (hprops : QProps Q)
    {D M D' M' : Type}
    (x : J → Point) (x' : J' → Point)
    (A : ℕ → Idx D M → Tensor J K) (A' : ℕ → Idx D' M' → Tensor J' K)
    (u : Idx D M → ℝ) (u' : Idx D' M' → ℝ) (B : Idx D M → Idx D' M')
    (hQ : ∀ N a, nonzero J (A N a) → Q J x (A N a) ≤ Q J' x' (A' N (B a)))
    (hu : ∀ a, u a ≤ u' (B a))
    (hC : ∀ C : ℕ, ∃ C' : ℕ, ∀ N a,
      (∀ d, a.1 d ≤ C*N) → (∀ m, a.2 m ≤ C*N) →
      (∀ d, (B a).1 d ≤ C'*N) ∧ (∀ m, (B a).2 m ≤ C'*N)) :
    SectCompD.pressure Q x A u ≤ SectCompD.pressure Q x' A' u' := by
  apply TapPressure.pressure_transport
  intro n a ha
  let b := B ∘ a
  have hn : ∀ i, nonzero J' (A' (n i) (b i)) := by
    intro i
    by_contra h
    have hb := (hprops J' x').2.1 (A' (n i) (b i)) |>.1.mpr h
    have hle := hQ (n i) (a i) (ha.2.2.1 i)
    change Q J x (A (n i) (a i)) ≤ Q J' x' (A' (n i) (b i)) at hle
    rw [hb,le_bot_iff] at hle
    exact ((hprops J x).2.1 _).1.mp hle (ha.2.2.1 i)
  refine ⟨b,TapPressure.admissible_map A A' n a b ha hn ?_,?_⟩
  · intro C h1 h2
    obtain ⟨C',hC'⟩ := hC C
    exact ⟨C',fun i d => (hC' (n i) (a i) (h1 i) (h2 i)).1 d,
      fun i m => (hC' (n i) (a i) (h1 i) (h2 i)).2 m⟩
  · intro i
    unfold SectCompD.rate
    apply EReal.div_le_div_right_of_nonneg
    · exact EReal.coe_nonneg.mpr (by positivity)
    · exact add_le_add (hQ (n i) (a i) (ha.2.2.1 i)) (EReal.coe_le_coe_iff.mpr (hu (a i)))

def reindexData {R M F F' : Type} (D : TapData J R M F K) (e : F' ≃ F) :
    TapData J R M F' K :=
  { dim:=D.dim, center:=D.center, place:=D.place, labels:=D.labels,
    rows:=D.rows, pair:=D.pair ∘ e, signal:=D.signal ∘ e,
    weight:=D.weight, t:=D.t, χ:=D.χ }

theorem reindex_series {R M F F' : Type} [Fintype R] [Fintype M] [Fintype F] [Fintype F']
    (D : TapData J R M F K) (e : F' ≃ F) (l : Fin (D.dim D.center)) (d : F → ℕ) :
    (reindexData D e).series l (d ∘ e) = D.series l d := by
  unfold TapData.series reindexData
  congr 1
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem reindex_score {R M F F' : Type} [Fintype R] [Fintype M] [Fintype F] [Fintype F']
    (D : TapData J R M F K) (e : F' ≃ F) (d : Sum R F → ℕ) (k : M →₀ ℕ) :
    (reindexData D e).score (d ∘ Equiv.sumCongr (Equiv.refl R) e) k = D.score d k := by
  unfold TapData.score reindexData
  change ((∑ x : F', (D.pair (e x)).2 * (d (Sum.inr (e x)) : ℝ)) - ∑ x : R, (D.rows x).2 * (d (Sum.inl x) : ℝ)) / D.t + ∑ x : M, D.χ x * (k x : ℝ) = _
  have hs : (∑ x : F', (D.pair (e x)).2 * (d (Sum.inr (e x)) : ℝ)) = ∑ x : F, (D.pair x).2 * (d (Sum.inr x) : ℝ) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hs]


def appendEquiv {X : Type*} (l : List X) (x : X) :
    Fin (l.length) ⊕ Unit ≃ Fin ((l++[x]).length) :=
  ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv).trans
    (finCongr (by simp))
theorem appendEquiv_get {X : Type*} (l : List X) (x : X) (i : Fin l.length ⊕ Unit) :
    (l++[x]).get (appendEquiv l x i) = Sum.elim l.get (fun _ => x) i := by
  cases i with
  | inl j =>
    change (l++[x])[(appendEquiv l x (Sum.inl j)).val] = l[j.val]
    have hv : (appendEquiv l x (Sum.inl j)).val = j.val := rfl
    simp [hv,List.getElem_append_left,j.isLt]
  | inr j =>
    change (l++[x])[(appendEquiv l x (Sum.inr j)).val] = x
    have hv : (appendEquiv l x (Sum.inr j)).val = l.length := by cases j; rfl
    simp [hv,List.getElem_append_right]

theorem eraseLength {X : Type*} (l : List X) (i : Fin l.length) :
    (l.eraseIdx i.val).length+1=l.length := by
  have h := List.length_eraseIdx_of_lt i.isLt
  have hi := i.isLt
  omega

def eraseToEnd {X : Type*} (l : List X) (i : Fin l.length) :
    Fin (l.eraseIdx i.val).length ⊕ Unit ≃ Fin l.length :=
  ((Equiv.optionEquivSumPUnit _).symm.trans
    (finSuccEquiv' (Fin.cast (eraseLength l i).symm i)).symm).trans (finCongr (eraseLength l i))

theorem eraseToEnd_get {X : Type*} (l : List X) (i : Fin l.length)
    (j : Fin (l.eraseIdx i.val).length ⊕ Unit) :
    l.get (eraseToEnd l i j) = Sum.elim (l.eraseIdx i.val).get (fun _ => l.get i) j := by
  cases j with
  | inr j =>
    cases j
    rfl
  | inl j =>
    change l[(Fin.cast (eraseLength l i) ((Fin.cast (eraseLength l i).symm i).succAbove j)).val] = (l.eraseIdx i.val)[j.val]
    by_cases h : j.val < i.val
    · have hv : ((Fin.cast (eraseLength l i).symm i).succAbove j).val = j.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by exact h)]
        rfl
      rw [List.getElem_eraseIdx_of_lt _ h]
      simp [hv]
    · have hv : ((Fin.cast (eraseLength l i).symm i).succAbove j).val = j.val+1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt h)]
        rfl
      rw [List.getElem_eraseIdx_of_ge _ (Nat.le_of_not_gt h)]
      simp [hv]


-- Same relabel construction without eliminating the dependent index l.
def relabelCoord' (e : J ≃ J') (T : Tensor J K) (U : Tensor J' K)
    (E : ∀ j, Fin (T.1 j) ≃ Fin (U.1 (e j))) (l : J') :
    Fin ((regroup J J' e T).1 l) ≃ Fin (U.1 l) :=
  ((finCongr (congrArg (regroup J J' e T).1 (e.apply_symm_apply l).symm)).trans
    ((SectRestriction.blockEquiv J J' e T (e (e.symm l))).symm.trans
      ((SectRestriction.singletonBlockEquiv e.injective T (e.symm l)).trans (E (e.symm l))))).trans
    (finCongr (congrArg U.1 (e.apply_symm_apply l)))

theorem relabelCoord_at (e : J ≃ J') (T : Tensor J K) (U : Tensor J' K)
    (E : ∀ j, Fin (T.1 j) ≃ Fin (U.1 (e j))) (j : J)
    (v : Fin ((regroup J J' e T).1 (e j))) :
    relabelCoord' e T U E (e j) v =
      E j ((SectRestriction.blockEquiv J J' e T (e j)).symm v ⟨j,rfl⟩) := by
  have hh (a : J) (ha : e a = e j) :
      Fin.cast (congrArg U.1 ha)
        (E a ((SectRestriction.blockEquiv J J' e T (e a)).symm
          (Fin.cast (congrArg (regroup J J' e T).1 ha.symm) v) ⟨a,rfl⟩)) =
      E j ((SectRestriction.blockEquiv J J' e T (e j)).symm v ⟨j,rfl⟩) := by
    have h := e.injective ha
    subst a
    rfl
  exact hh (e.symm (e j)) (e.apply_symm_apply (e j))

theorem Q_relabel {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    (e : J ≃ J') (x' : J' → Point) (T : Tensor J K) (U : Tensor J' K)
    (E : ∀ j, Fin (T.1 j) ≃ Fin (U.1 (e j)))
    (h : ∀ y : ∀ l, Fin (U.1 l), U.2 y = T.2 (fun j => (E j).symm (y (e j)))) :
    Q J (x' ∘ e) T = Q J' x' U := by
  rw [← hreg J J' (x'∘e) x' e (fun _=>rfl) T]
  apply SectRestriction.coordinate_equiv hreg hops x' U (regroup J J' e T)
    (relabelCoord' e T U E)
  intro y
  rw [h]
  apply congrArg T.2
  funext j
  rw [relabelCoord_at,Equiv.symm_apply_apply]
  rfl


def fiberRelabel {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d)) (j : J) :
    {d : D // loc d=j} ≃ {d : D' // loc' d=ej j} where
  toFun d := ⟨ed d.val, (h _).trans (congrArg ej d.property)⟩
  invFun d := ⟨ed.symm d.val, ej.injective (by rw [←h,ed.apply_symm_apply,d.property])⟩
  left_inv d := Subtype.ext (ed.symm_apply_apply d.val)
  right_inv d := Subtype.ext (ed.apply_symm_apply d.val)

def indexRelabel {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d))
    (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J) :
    SectBlock.Index loc (dim ∘ ej) N (tot ∘ ed) j ≃ SectBlock.Index loc' dim N tot (ej j) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft (fun d : {d : D' // loc' d=ej j} =>
      SectBlock.Degree N (tot d.val)) (fiberRelabel ej ed loc loc' h j))

theorem indexRelabel_fst {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d))
    (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J)
    (x : SectBlock.Index loc (dim ∘ ej) N (tot ∘ ed) j) :
    (indexRelabel ej ed loc loc' h dim N tot j x).1 = x.1 := rfl

theorem indexRelabel_snd {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d))
    (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J)
    (x : SectBlock.Index loc (dim ∘ ej) N (tot ∘ ed) j)
    (d : {d : D // loc d=j}) :
    (indexRelabel ej ed loc loc' h dim N tot j x).2 (fiberRelabel ej ed loc loc' h j d) = x.2 d := by
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

theorem indexRelabel_symm_fst {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d))
    (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J)
    (x : SectBlock.Index loc' dim N tot (ej j)) :
    ((indexRelabel ej ed loc loc' h dim N tot j).symm x).1 = x.1 := rfl

theorem indexRelabel_symm_snd {D D' : Type} (ej : J ≃ J') (ed : D ≃ D')
    (loc : D → J) (loc' : D' → J') (h : ∀ d, loc' (ed d)=ej (loc d))
    (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J)
    (x : SectBlock.Index loc' dim N tot (ej j)) (d : {d : D // loc d=j}) :
    ((indexRelabel ej ed loc loc' h dim N tot j).symm x).2 d =
      x.2 (fiberRelabel ej ed loc loc' h j d) := by
  have hh := indexRelabel_snd ej ed loc loc' h dim N tot j
    ((indexRelabel ej ed loc loc' h dim N tot j).symm x) d
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm


def preRelabelCoord {D D' : Type} [Fintype D] [Fintype D']
    (ej : J ≃ J') (ed : D ≃ D') (loc : D → J) (loc' : D' → J')
    (h : ∀ d, loc' (ed d)=ej (loc d)) (dim : J' → ℕ) (N : ℕ) (tot : D' → ℕ) (j : J) :=
  (SectBlock.enc loc (dim ∘ ej) N (tot ∘ ed) j).symm.trans
    ((indexRelabel ej ed loc loc' h dim N tot j).trans
      (SectBlock.enc loc' dim N tot (ej j)))

theorem pre_relabel {D D' M : Type} [Fintype D] [Fintype D'] [Fintype M]
    {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    (ej : J ≃ J') (ed : D ≃ D') (loc : D → J) (loc' : D' → J')
    (h : ∀ d, loc' (ed d)=ej (loc d)) (x' : J' → Point)
    (B : Input (K:=K) (Marker:=M) J' D')
    (Bnew : Input (K:=K) (Marker:=M) J D)
    (hd : Bnew.1 = B.1 ∘ ej)
    (hc : ∀ (x : ∀ j, Fin (B.1 j)) (d : D' → ℕ),
      Bnew.2 (fun j => Fin.cast (congrFun hd j).symm (x (ej j))) (d ∘ ed) = B.2 x d)
    (N : ℕ) (tot : D' → ℕ) (k : M →₀ ℕ) :
    Q J (x' ∘ ej) (extract J (pre J D loc Bnew N (tot ∘ ed)) k) =
      Q J' x' (extract J' (pre J' D' loc' B N tot) k) := by
  rcases Bnew with ⟨dimnew,Cnew⟩
  dsimp at hd
  subst dimnew
  let E := preRelabelCoord ej ed loc loc' h B.1 N tot
  apply Q_relabel hreg hops ej x' _ _ E
  intro y
  change MvPowerSeries.coeff k _ = MvPowerSeries.coeff k _
  congr 1
  let old (j : J') := (SectBlock.enc loc' B.1 N tot j).symm (y j)
  let new (j : J) := (indexRelabel ej ed loc loc' h B.1 N tot j).symm (old (ej j))
  let raw (j : J) := (SectBlock.enc loc (B.1 ∘ ej) N (tot ∘ ed) j).symm
      ((E j).symm (y (ej j)))
  change (∏ a : Fin N, B.2 (fun j => (old j).1 a)
    (fun d => (((old (loc' d)).2 ⟨d,rfl⟩).val a).val)) =
    (∏ a : Fin N, Cnew (fun j => (raw j).1 a)
    (fun d => (((raw (loc d)).2 ⟨d,rfl⟩).val a).val))
  apply Finset.prod_congr rfl
  intro a _
  have hdecode (j : J) : raw j = new j := by
    simp [raw,E,preRelabelCoord,new,old]
  simp_rw [hdecode]
  rw [← hc (fun j => (old j).1 a)
    (fun d => (((old (loc' d)).2 ⟨d,rfl⟩).val a).val)]
  apply congrArg₂ Cnew
  · funext j
    rfl
  · funext d
    change (((old (loc' (ed d))).2 ⟨ed d,rfl⟩).val a).val =
      (((new (loc d)).2 ⟨d,rfl⟩).val a).val
    rw [show new (loc d) = (indexRelabel ej ed loc loc' h B.1 N tot (loc d)).symm
      (old (ej (loc d))) from rfl, indexRelabel_symm_snd]
    have aux (j : J') (hj : loc' (ed d)=j) :
        (((old (loc' (ed d))).2 ⟨ed d,rfl⟩).val a).val =
          (((old j).2 ⟨ed d,hj⟩).val a).val := by subst j; rfl
    exact aux _ (h d)


theorem reindex_sector {R M F F' : Type} [Fintype R] [Fintype M] [Fintype F] [Fintype F']
    {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    (D : TapData J R M F K) (e : F' ≃ F) (N : ℕ) (d : Sum R F → ℕ) (k : M →₀ ℕ) :
    Q _ (reindexData D e).position ((reindexData D e).sector N (d ∘ Equiv.sumCongr (Equiv.refl R) e) k) =
    Q _ D.position (D.sector N d k) := by
  let ed := Equiv.sumCongr (Equiv.refl R) e
  let ej := Equiv.sumCongr (Equiv.refl J) ed
  have hpos : (reindexData D e).position = D.position ∘ ej := by
    funext j
    rcases j with j| (r|f) <;> rfl
  rw [hpos]
  refine pre_relabel hreg hops ej ed Sum.inr Sum.inr (fun _ => rfl) D.position D.input (reindexData D e).input ?_ ?_ N d k
  · funext j
    rcases j with j|d <;> rfl
  · intro x a
    let xx : (j : Sum J (Sum R F')) → Fin ((reindexData D e).dim' j) :=
      fun j => Fin.cast (by cases j with | inl j => rfl | inr j => rfl) (x (ej j))
    change (reindexData D e).coefficient xx (a ∘ ed) = D.coefficient x a
    have hxx (j : J) : xx (Sum.inl j) = x (Sum.inl j) := by
      apply Fin.ext
      rfl
    unfold TapData.coefficient
    simp only [hxx]
    have heq : (reindexData D e).series (x (Sum.inl D.center)) ((fun f => a (Sum.inr f)) ∘ e) =
        D.series (x (Sum.inl D.center)) (fun f => a (Sum.inr f)) := reindex_series D e _ _
    by_cases hh : ∀ j : J, x (Sum.inl j) = D.labels (x (Sum.inl D.center)) j
    · exact (if_pos hh).trans ((congrArg (fun S : MvPowerSeries (Sum R M) K =>
          (fun l => MvPowerSeries.coeff (rowExp (fun r => a (Sum.inl r)) l) S : MvPowerSeries M K)) heq).trans
          (if_pos hh).symm)
    · exact (if_neg hh).trans (if_neg hh).symm


def indexedPressure {R M F : Type} [Fintype R] [Fintype M] [Fintype F]
    (Q : QType K) (D : TapData J R M F K) :=
  SectCompD.pressure Q D.position (fun N a => D.sector N a.1 a.2) (fun a => D.score a.1 a.2)

theorem reindex_pressure {R M F F' : Type} [Fintype R] [Fintype M] [Fintype F] [Fintype F']
    {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q) (hp : QProps Q)
    (D : TapData J R M F K) (e : F' ≃ F) :
    indexedPressure Q (reindexData D e) = indexedPressure Q D := by
  let ed := Equiv.sumCongr (Equiv.refl R) e
  let B : Idx (Sum R F') M → Idx (Sum R F) M := fun a => (a.1 ∘ ed.symm,a.2)
  let C : Idx (Sum R F) M → Idx (Sum R F') M := fun a => (a.1 ∘ ed,a.2)
  have hBC (a : Idx (Sum R F') M) : C (B a)=a := by
    apply Prod.ext
    · funext j
      simp [B,C]
    · rfl
  have hQ (N : ℕ) (a : Idx (Sum R F) M) :
      Q _ (reindexData D e).position ((reindexData D e).sector N (C a).1 (C a).2) =
        Q _ D.position (D.sector N a.1 a.2) := reindex_sector hreg hops D e N a.1 a.2
  have hs (a : Idx (Sum R F) M) :
      (reindexData D e).score (C a).1 (C a).2 = D.score a.1 a.2 := reindex_score D e a.1 a.2
  unfold indexedPressure
  apply le_antisymm
  · apply pressure_pull hp _ _ _ _ _ _ B
    · intro N a _
      rw [← hQ N (B a),hBC]
    · intro a
      rw [← hs (B a),hBC]
    · intro c
      refine ⟨c,?_⟩
      intro N a hd hm
      exact ⟨fun d => hd (ed.symm d),hm⟩
  · apply pressure_pull hp _ _ _ _ _ _ C
    · intro N a _
      rw [hQ N a]
    · intro a
      rw [hs a]
    · intro c
      refine ⟨c,?_⟩
      intro N a hd hm
      exact ⟨fun d => hd (ed d),hm⟩












end TapIndexedTransport


namespace TapRowProduct
open Sect SectBlock SectRestriction TapSectors TapPrimitivePull TapRemainingPull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def subDegree {N a b : ℕ} (x : Degree N a) (y : Degree N b)
    (h : ∀ i, (y.val i).val ≤ (x.val i).val) : Degree N (a-b) :=
  degreeCast (show (∑ i, ((x.val i).val-(y.val i).val)) = a-b from by
    have hh := row_total (fun i => (x.val i).val) (fun i => (y.val i).val) h
    rw [x.property,y.property] at hh
    omega) (mkDegree (fun i => (x.val i).val-(y.val i).val))
@[simp] theorem subDegree_val {N a b : ℕ} (x : Degree N a) (y : Degree N b)
    (h : ∀ i, (y.val i).val ≤ (x.val i).val) (i : Fin N) :
    ((subDegree x y h).val i).val = (x.val i).val-(y.val i).val := by
  simp [subDegree,mkDegree]

def rowData (D : TapData J R M F K) (r : R) :=
  D.append (D.rows r) (fun _ => MvPolynomial.X (Sum.inl r))
def rowTot (r : R) (t : NewD R F → ℕ) (d : OldD R F) : ℕ :=
  if d=Sum.inl r then t (ld d)-t extra else t (ld d)

def localDeg (E : TapData J R M (Sum F Unit) K) (N : ℕ) (t : NewD R F → ℕ)
    (q : NewLeg J R F → L) (s : L)
    (z : Fin ((regroup _ L q (E.sector N t 0)).1 s))
    (d : NewD R F) (hd : q (Sum.inr d)=s) : Degree N (t d) :=
  (localIndex E N t q s z ⟨Sum.inr d,hd⟩).2 ⟨d,rfl⟩

def rowValid (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s)) : Prop :=
  ∀ hs : p (Sum.inr (Sum.inl r))=s, ∀ h : Fin N,
    ((localDeg (rowData D r) N t q s z extra (hf.trans hs)).val h).val ≤
    ((localDeg (rowData D r) N t q s z (ld (Sum.inl r)) ((hp _).trans hs)).val h).val

def rowLocalIndex (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) (j : {j : OldLeg J R F // p j=s}) :
    Index Sum.inr D.dim' N (rowTot r t) j.val := by
  let E := rowData D r
  let v := localIndex E N t q s z ⟨ll j.val,(hp _).trans j.property⟩
  have hdims (l : OldLeg J R F) : E.dim' (ll l)=D.dim' l := by cases l <;> rfl
  refine ⟨fun h => Fin.cast (hdims j.val) (v.1 h),fun d => ?_⟩
  have hleg : ll j.val=Sum.inr (ld d.val) := (congrArg ll d.property).symm
  let a : Degree N (t (ld d.val)) := v.2 ⟨ld d.val,hleg.symm⟩
  by_cases hd : d.val=Sum.inl r
  · have hs : p (Sum.inr (Sum.inl r))=s :=
      (congrArg (fun d => p (Sum.inr d)) hd.symm).trans ((congrArg p d.property).trans j.property)
    let b := localDeg E N t q s z extra (hf.trans hs)
    have hsub : ∀ i, (b.val i).val≤(a.val i).val := by
      have hdd : d.val=Sum.inl r := hd
      have hj : j.val=Sum.inr (Sum.inl r) := d.property.symm.trans (congrArg Sum.inr hd)
      have h1 : j = ⟨Sum.inr (Sum.inl r),hs⟩ := Subtype.ext hj
      -- directly identify a with decoded degree at the row leg after moving both subtype indices.
      have hh : ∀ i, (a.val i).val =
          ((localDeg E N t q s z (ld (Sum.inl r)) ((hp _).trans hs)).val i).val := by
        intro i
        dsimp [a,v,localDeg]
        rcases j with ⟨j,hj0⟩
        rcases d with ⟨d,hd0⟩
        dsimp only at hd hj
        subst d
        subst j
        rfl
      intro i
      rw [hh]
      exact hv hs i
    exact degreeCast (show t (ld d.val)-t extra = rowTot r t d.val from (if_pos hd).symm) (subDegree a b hsub)
  · exact degreeCast (show t (ld d.val) = rowTot r t d.val from (if_neg hd).symm) a

def rowCoord (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) :
    Fin ((regroup _ L p (D.sector N (rowTot r t) 0)).1 s) :=
  blockEquiv _ L p (D.sector N (rowTot r t) 0) s (fun j =>
    enc Sum.inr D.dim' N (rowTot r t) j.val (rowLocalIndex D r N t p q hp hf s z hv j))

def rowPartial (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s)) :
    Option (Fin ((regroup _ L p (D.sector N (rowTot r t) 0)).1 s)) :=
  @dite _ (rowValid D r N t p q hp hf s z) (Classical.propDecidable _)
    (fun hv => some (rowCoord D r N t p q hp hf s z hv)) (fun _ => none)

theorem row_decode (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) (j : {j : OldLeg J R F // p j=s}) :
    localIndex D N (rowTot r t) p s (rowCoord D r N t p q hp hf s z hv) j =
      rowLocalIndex D r N t p q hp hf s z hv j := by
  let E := blockEquiv (OldLeg J R F) L p (D.sector N (rowTot r t) 0) s
  let z0 : Block (OldLeg J R F) L p (D.sector N (rowTot r t) 0) s := fun j =>
    enc Sum.inr D.dim' N (rowTot r t) j.val (rowLocalIndex D r N t p q hp hf s z hv j)
  change (enc Sum.inr D.dim' N (rowTot r t) j.val).symm ((E.symm (E z0)) j) = _
  rw [E.symm_apply_apply]
  exact Equiv.symm_apply_apply _ _

theorem rowLabel (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) (j : J) (hj : p (Sum.inl j)=s) (h : Fin N) :
    (rowLocalIndex D r N t p q hp hf s z hv ⟨Sum.inl j,hj⟩).1 h =
      (localIndex (rowData D r) N t q s z ⟨Sum.inl j,(hp _).trans hj⟩).1 h := by
  apply Fin.ext
  rfl

theorem rowDegree (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) (d : OldD R F) (hd : p (Sum.inr d)=s) (h : Fin N)
    (hne : d≠Sum.inl r) :
    (((rowLocalIndex D r N t p q hp hf s z hv ⟨Sum.inr d,hd⟩).2 ⟨d,rfl⟩).val h).val =
      ((localDeg (rowData D r) N t q s z (ld d) ((hp _).trans hd)).val h).val := by
  simp [rowLocalIndex,hne,localDeg]
  rfl

theorem rowDegreeSub (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (s : L) (z : Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : rowValid D r N t p q hp hf s z) (hd : p (Sum.inr (Sum.inl r))=s) (h : Fin N) :
    (((rowLocalIndex D r N t p q hp hf s z hv ⟨Sum.inr (Sum.inl r),hd⟩).2 ⟨Sum.inl r,rfl⟩).val h).val =
      ((localDeg (rowData D r) N t q s z (ld (Sum.inl r)) ((hp _).trans hd)).val h).val -
      ((localDeg (rowData D r) N t q s z extra (hf.trans hd)).val h).val := by
  simp [rowLocalIndex,localDeg]
  rfl


theorem row_coefficient (D : TapData J R M F K) (r : R)
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((rowData D r).dim' j))
    (d : NewD R F → ℕ) (hx : ∀ j : J, x (Sum.inl j)=y (Sum.inl j)) :
    (rowData D r).coefficient y d =
      if d extra≤d (Sum.inl r) then D.coefficient x (rowTot r d) else 0 := by
  classical
  let E := rowData D r
  let w : (j : J) → Fin (D.dim j) := fun j => y (Sum.inl j)
  have hxy : (fun j : J => x (Sum.inl j))=w := funext hx
  have hdeg : rowTot r d = Sum.elim (Function.update (fun s => d (Sum.inl s)) r
      (d (Sum.inl r)-d extra)) (fun f => d (Sum.inr (Sum.inl f))) := by
    funext s
    cases s with
    | inl a =>
      by_cases hh : a=r
      · subst a; simp [rowTot,ld]
      · simp [rowTot,ld,hh,Function.update_of_ne hh]
    | inr a => simp [rowTot,ld]
  have hdd : (fun f : Sum F Unit => d (Sum.inr f)) =
      Sum.elim (fun f => d (Sum.inr (Sum.inl f))) (fun _ => d extra) := by
    funext f
    cases f with | inl => rfl | inr f => cases f; rfl
  change (@ite _ (∀ j, w j=D.labels (w D.center) j) (Classical.propDecidable _)
      (decodedCoeff E (w D.center) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0) = _
  rw [hdd, hdeg]
  have hh := congrArg (fun z : (j : J) → Fin (D.dim j) =>
    @ite _ (∀ j, z j=D.labels (z D.center) j) (Classical.propDecidable _)
      (decodedCoeff D (z D.center) (fun f => d (Sum.inr (Sum.inl f)))
        (Function.update (fun s => d (Sum.inl s)) r (d (Sum.inl r)-d extra))) 0) hxy
  change _ = if d extra≤d (Sum.inl r) then
    (@ite _ (∀ j, x (Sum.inl j)=D.labels (x (Sum.inl D.center)) j) (Classical.propDecidable _)
      (decodedCoeff D (x (Sum.inl D.center)) (fun f => d (Sum.inr (Sum.inl f)))
        (Function.update (fun s => d (Sum.inl s)) r (d (Sum.inl r)-d extra))) 0) else 0
  apply Eq.trans _ (congrArg (fun z : MvPowerSeries M K => if d extra≤d (Sum.inl r) then z else 0) hh).symm
  by_cases hw : ∀ j, w j=D.labels (w D.center) j
  · simp only [if_pos hw,E,rowData,decoded_row]
  · simp [hw]

theorem row_coeff_zero (D : TapData J R M F K) (r : R)
    (y : (j : NewLeg J R F) → Fin ((rowData D r).dim' j))
    (d : NewD R F → ℕ) (h : ¬ d extra≤d (Sum.inl r)) :
    (rowData D r).coefficient y d = 0 := by
  let x : (j : OldLeg J R F) → Fin (D.dim' j) := fun j => by
    cases j with
    | inl a => exact y (Sum.inl a)
    | inr a => exact (0 : Fin 1)
  rw [row_coefficient D r x y d (fun _ => rfl),if_neg h]

theorem localDeg_at (E : TapData J R M (Sum F Unit) K) (N : ℕ) (t : NewD R F → ℕ)
    (q : NewLeg J R F → L) (y : ∀ s : L, Fin ((regroup _ L q (E.sector N t 0)).1 s))
    (d : NewD R F) (s : L) (hs : q (Sum.inr d)=s) :
    localDeg E N t q s (y s) d hs =
      (localIndex E N t q (q (Sum.inr d)) (y (q (Sum.inr d))) ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩ := by
  subst s
  rfl

theorem row_exact (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (k : M →₀ ℕ) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r))) :
    let T := regroup _ L p (D.sector N (rowTot r t) k)
    let U := regroup _ L q ((rowData D r).sector N t k)
    ∀ y (hv : ∀ s, rowValid D r N t p q hp hf s (y s)),
      U.2 y = T.2 (fun s => rowCoord D r N t p q hp hf s (y s) (hv s)) := by
  dsimp only
  intro y hv
  change (∀ s : L, Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s)) at y
  rw [regrouped_coeff (rowData D r) N t k q y,regrouped_coeff D N (rowTot r t) k p (fun s => rowCoord D r N t p q hp hf s (y s) (hv s))]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro h _
  let E := rowData D r
  let C (j : NewLeg J R F) := localIndex E N t q (q j) (y (q j)) ⟨j,rfl⟩
  let x (j : OldLeg J R F) := localIndex D N (rowTot r t) p (p j)
    (rowCoord D r N t p q hp hf (p j) (y (p j)) (hv (p j))) ⟨j,rfl⟩
  let e (d : NewD R F) : ℕ := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  let e' (d : OldD R F) : ℕ := (((x (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  have hlabels (j : J) : (x (Sum.inl j)).1 h=(C (Sum.inl j)).1 h := by
    change (localIndex D N (rowTot r t) p (p (Sum.inl j)) _ ⟨Sum.inl j,rfl⟩).1 h = _
    rw [row_decode D r N t p q hp hf _ _ _ _,rowLabel D r N t p q hp hf _ _ _ j rfl h]
    rw [localIndex_at E N t q y (Sum.inl j) (p (Sum.inl j)) (hp (Sum.inl j))]
  have hdeg (d : OldD R F) (hd : d≠Sum.inl r) : e' d=e (ld d) := by
    change (((localIndex D N (rowTot r t) p (p (Sum.inr d)) _ ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩).val h).val=_
    rw [row_decode D r N t p q hp hf _ _ _ _,rowDegree D r N t p q hp hf _ _ _ d rfl h hd]
    rw [localDeg_at E N t q y (ld d) (p (Sum.inr d)) (hp (Sum.inr d))]
  have hdegr : e' (Sum.inl r)=e (ld (Sum.inl r))-e extra := by
    change (((localIndex D N (rowTot r t) p (p (Sum.inr (Sum.inl r))) _ ⟨Sum.inr (Sum.inl r),rfl⟩).2 ⟨Sum.inl r,rfl⟩).val h).val=_
    rw [row_decode D r N t p q hp hf _ _ _ _,rowDegreeSub D r N t p q hp hf _ _ _ rfl h]
    rw [localDeg_at E N t q y (ld (Sum.inl r)) (p (Sum.inr (Sum.inl r))) (hp (Sum.inr (Sum.inl r))),
      localDeg_at E N t q y extra (p (Sum.inr (Sum.inl r))) hf]
  have hvalid : e extra≤e (Sum.inl r) := by
    have hh := hv (p (Sum.inr (Sum.inl r))) rfl h
    rw [localDeg_at E N t q y (ld (Sum.inl r)) (p (Sum.inr (Sum.inl r))) (hp (Sum.inr (Sum.inl r))),
      localDeg_at E N t q y extra (p (Sum.inr (Sum.inl r))) hf] at hh
    exact hh
  change E.coefficient (fun j => (C j).1 h) e = D.coefficient (fun j => (x j).1 h) e'
  rw [row_coefficient D r (fun j => (x j).1 h) (fun j => (C j).1 h) e hlabels,if_pos hvalid]
  congr 1
  funext d
  by_cases hh : d=Sum.inl r
  · subst d
    simpa [rowTot] using hdegr.symm
  · simpa [rowTot,hh] using (hdeg d hh).symm

theorem invalid_row (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (k : M →₀ ℕ) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (y : ∀ s : L, Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (s : L) (hbad : ¬rowValid D r N t p q hp hf s (y s)) :
    (regroup _ L q ((rowData D r).sector N t k)).2 y=0 := by
  classical
  unfold rowValid at hbad
  push_neg at hbad
  obtain ⟨hs,i,hi⟩ := hbad
  rw [regrouped_coeff (rowData D r) N t k q y]
  let E := rowData D r
  let C (j : NewLeg J R F) := localIndex E N t q (q j) (y (q j)) ⟨j,rfl⟩
  have hzero : E.coefficient (fun j => (C j).1 i)
      (fun d => (((C (Sum.inr d)).2 ⟨d,rfl⟩).val i).val)=0 := by
    apply row_coeff_zero
    rw [localDeg_at E N t q y (ld (Sum.inl r)) s ((hp _).trans hs),
      localDeg_at E N t q y extra s (hf.trans hs)] at hi
    exact not_le.mpr hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, map_zero]

theorem row_takesTo (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (k : M →₀ ℕ) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r))) :
    let T := regroup _ L p (D.sector N (rowTot r t) k)
    let U := regroup _ L q ((rowData D r).sector N t k)
    ∃ H : LocalMaps L T U, takesTo L T U H ∧ ∀ v : AbsoluteValue K ℝ, integralMaps L v T U H := by
  dsimp only
  let T := regroup _ L p (D.sector N (rowTot r t) k)
  let U := regroup _ L q ((rowData D r).sector N t k)
  let e := rowPartial D r N t p q hp hf
  refine ⟨partialPull T U e (fun _ _ => 1),?_,?_⟩
  · apply partialPull_takesTo
    · intro y x hh
      have hv (s : L) : rowValid D r N t p q hp hf s (y s) := by
        by_contra h
        have hs := hh s
        simp [e,rowPartial,h] at hs
      have hx : x=fun s => rowCoord D r N t p q hp hf s (y s) (hv s) := by
        funext s
        have hs := hh s
        change rowPartial D r N t p q hp hf s (y s) = some (x s) at hs
        unfold rowPartial at hs
        rw [dif_pos (hv s)] at hs
        exact (Option.some.inj hs).symm
      rw [Finset.prod_const_one,mul_one,hx]
      exact row_exact D r N t k p q hp hf y hv
    · intro y hy
      obtain ⟨s,hs⟩ := hy
      have hbad : ¬ rowValid D r N t p q hp hf s (y s) := by
        intro hv
        simp [e,rowPartial,hv] at hs
      exact invalid_row D r N t k p q hp hf y s hbad
  · intro v
    exact partialPull_integral v T U e _ (by simp)


def prodData (D : TapData J R M F K) (f g : F) :=
  D.append ((D.pair f).1,(D.pair f).2+(D.pair g).2) (fun l => D.signal f l * D.signal g l)
def prodTot (f g : F) (t : NewD R F → ℕ) (d : OldD R F) : ℕ :=
  (t (ld d) + (if d=Sum.inr f then t extra else 0)) + (if d=Sum.inr g then t extra else 0)

def prodLocalIndex (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g)))
    (s : L) (z : Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j=s}) :
    Index Sum.inr D.dim' N (prodTot f g t) j.val := by
  let E := prodData D f g
  let v := localIndex E N t q s z ⟨ll j.val,(hp _).trans j.property⟩
  have hdims (l : OldLeg J R F) : E.dim' (ll l)=D.dim' l := by cases l <;> rfl
  refine ⟨fun h => Fin.cast (hdims j.val) (v.1 h),fun d => ?_⟩
  have hleg : ll j.val=Sum.inr (ld d.val) := (congrArg ll d.property).symm
  let a : Degree N (t (ld d.val)) := v.2 ⟨ld d.val,hleg.symm⟩
  let a1 : Degree N (t (ld d.val)+(if d.val=Sum.inr f then t extra else 0)) :=
    if hh : d.val=Sum.inr f then
      let hs : q (Sum.inr extra)=s := hf.trans ((congrArg (fun d => p (Sum.inr d)) hh.symm).trans ((congrArg p d.property).trans j.property))
      degreeCast (by rw [if_pos hh]) (addDegree a (localDeg E N t q s z extra hs))
    else degreeCast (by rw [if_neg hh,Nat.add_zero]) a
  by_cases hh : d.val=Sum.inr g
  · have hs : q (Sum.inr extra)=s := hg.trans ((congrArg (fun d => p (Sum.inr d)) hh.symm).trans ((congrArg p d.property).trans j.property))
    exact degreeCast (by unfold prodTot; rw [if_pos hh]) (addDegree a1 (localDeg E N t q s z extra hs))
  · exact degreeCast (by unfold prodTot; rw [if_neg hh,Nat.add_zero]) a1

def prodCoord (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g)))
    (s : L) (z : Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s)) :
    Fin ((regroup _ L p (D.sector N (prodTot f g t) 0)).1 s) :=
  blockEquiv _ L p (D.sector N (prodTot f g t) 0) s (fun j =>
    enc Sum.inr D.dim' N (prodTot f g t) j.val (prodLocalIndex D f g N t p q hp hf hg s z j))

theorem prod_decode (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g)))
    (s : L) (z : Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s))
    (j : {j : OldLeg J R F // p j=s}) :
    localIndex D N (prodTot f g t) p s (prodCoord D f g N t p q hp hf hg s z) j =
      prodLocalIndex D f g N t p q hp hf hg s z j := by
  let E := blockEquiv (OldLeg J R F) L p (D.sector N (prodTot f g t) 0) s
  let z0 : Block (OldLeg J R F) L p (D.sector N (prodTot f g t) 0) s := fun j =>
    enc Sum.inr D.dim' N (prodTot f g t) j.val (prodLocalIndex D f g N t p q hp hf hg s z j)
  change (enc Sum.inr D.dim' N (prodTot f g t) j.val).symm ((E.symm (E z0)) j)=_
  rw [E.symm_apply_apply]
  exact Equiv.symm_apply_apply _ _

theorem prodLabel (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g)))
    (s : L) (z : Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s))
    (j : J) (hj : p (Sum.inl j)=s) (h : Fin N) :
    (prodLocalIndex D f g N t p q hp hf hg s z ⟨Sum.inl j,hj⟩).1 h =
      (localIndex (prodData D f g) N t q s z ⟨Sum.inl j,(hp _).trans hj⟩).1 h := by
  apply Fin.ext
  rfl

theorem prodDegree (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g)))
    (s : L) (z : Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s))
    (d : OldD R F) (hd : p (Sum.inr d)=s) (h : Fin N) :
    (((prodLocalIndex D f g N t p q hp hf hg s z ⟨Sum.inr d,hd⟩).2 ⟨d,rfl⟩).val h).val =
      ((localDeg (prodData D f g) N t q s z (ld d) ((hp _).trans hd)).val h).val +
      (if hh : d=Sum.inr f then
        ((localDeg (prodData D f g) N t q s z extra (hf.trans ((congrArg (fun d => p (Sum.inr d)) hh.symm).trans hd))).val h).val else 0) +
      (if hh : d=Sum.inr g then
        ((localDeg (prodData D f g) N t q s z extra (hg.trans ((congrArg (fun d => p (Sum.inr d)) hh.symm).trans hd))).val h).val else 0) := by
  by_cases hfg : f=g
  · subst g
    by_cases h1 : d=Sum.inr f <;> simp [prodLocalIndex,h1,addDegree,localDeg] <;> rfl
  · by_cases h1 : d=Sum.inr f <;> by_cases h2 : d=Sum.inr g <;>
      simp [prodLocalIndex,h1,h2,hfg,Ne.symm hfg,addDegree,localDeg] <;> rfl

theorem prodTot_bound (f g : F) (t : NewD R F → ℕ) (C N : ℕ)
    (h : ∀ d, t d ≤ C*N) : ∀ d, prodTot f g t d ≤ (3*C)*N := by
  intro d
  have h1 := h (ld d)
  have h2 := h extra
  unfold prodTot
  rw [Nat.mul_assoc]
  split <;> split <;> omega


theorem prod_indicator {I A : Type*} [Fintype I] [DecidableEq I] [CommMonoid A] (B : I → A) (j : I) (n : ℕ) :
    (∏ i, B i ^ (if i=j then n else 0)) = B j ^ n := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem prod_series_exact (D : TapData J R M F K) (f g : F)
    (l : Fin (D.dim D.center)) (t : NewD R F → ℕ) :
    (prodData D f g).series l (fun x => t (Sum.inr x)) =
      D.series l (fun x => prodTot f g t (Sum.inr x)) := by
  have h : (fun x : Sum F Unit => t (Sum.inr x)) =
      Sum.elim (fun x => t (Sum.inr (Sum.inl x))) (fun _ => t extra) := by
    funext x
    cases x with | inl => rfl | inr u => cases u; rfl
  rw [h]
  unfold prodData
  rw [append_series]
  unfold TapData.series prodTot
  simp only [Sum.inr.injEq,ld,Sum.map_inr,Function.comp_apply,pow_add,map_mul,mul_pow,
    Finset.prod_mul_distrib,prod_indicator]
  rw [MvPolynomial.coe_mul,mul_pow]
  ring

theorem prod_coefficient (D : TapData J R M F K) (f g : F)
    (x : (j : OldLeg J R F) → Fin (D.dim' j))
    (y : (j : NewLeg J R F) → Fin ((prodData D f g).dim' j))
    (d : NewD R F → ℕ) (hx : ∀ j : J, x (Sum.inl j)=y (Sum.inl j)) :
    (prodData D f g).coefficient y d = D.coefficient x (prodTot f g d) := by
  let E := prodData D f g
  let w : (j : J) → Fin (D.dim j) := fun j => y (Sum.inl j)
  have hxy : (fun j : J => x (Sum.inl j))=w := funext hx
  change (@ite _ (∀ j, w j=D.labels (w D.center) j) (Classical.propDecidable _)
      (decodedCoeff E (w D.center) (fun f => d (Sum.inr f)) (fun r => d (Sum.inl r))) 0) =
    (@ite _ (∀ j, x (Sum.inl j)=D.labels (x (Sum.inl D.center)) j) (Classical.propDecidable _)
      (decodedCoeff D (x (Sum.inl D.center)) (fun a => prodTot f g d (Sum.inr a)) (fun r => prodTot f g d (Sum.inl r))) 0)
  have hh0 : (fun a : R => prodTot f g d (Sum.inl a)) = (fun a => d (Sum.inl a)) := by
    funext a
    simp [prodTot,ld]
  rw [hh0]
  have hh := congrArg (fun z : (j : J) → Fin (D.dim j) =>
    @ite _ (∀ j, z j=D.labels (z D.center) j) (Classical.propDecidable _)
      (decodedCoeff D (z D.center) (fun a => prodTot f g d (Sum.inr a)) (fun r => d (Sum.inl r))) 0) hxy
  apply Eq.trans _ hh.symm
  by_cases h : ∀ j, w j=D.labels (w D.center) j
  · simp only [if_pos h]
    ext k
    exact congrArg (MvPowerSeries.coeff (rowExp (fun r => d (Sum.inl r)) k)) (prod_series_exact D f g (w D.center) d)
  · simp [h]

theorem prod_exact (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (k : M →₀ ℕ) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g))) :
    let T := regroup _ L p (D.sector N (prodTot f g t) k)
    let U := regroup _ L q ((prodData D f g).sector N t k)
    ∀ y, U.2 y = T.2 (fun s => prodCoord D f g N t p q hp hf hg s (y s)) := by
  dsimp only
  intro y
  change (∀ s : L, Fin ((regroup _ L q ((prodData D f g).sector N t 0)).1 s)) at y
  rw [regrouped_coeff (prodData D f g) N t k q y,regrouped_coeff D N (prodTot f g t) k p (fun s => prodCoord D f g N t p q hp hf hg s (y s))]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro h _
  let E := prodData D f g
  let C (j : NewLeg J R F) := localIndex E N t q (q j) (y (q j)) ⟨j,rfl⟩
  let x (j : OldLeg J R F) := localIndex D N (prodTot f g t) p (p j)
    (prodCoord D f g N t p q hp hf hg (p j) (y (p j))) ⟨j,rfl⟩
  let e (d : NewD R F) : ℕ := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  let e' (d : OldD R F) : ℕ := (((x (Sum.inr d)).2 ⟨d,rfl⟩).val h).val
  have hlabels (j : J) : (x (Sum.inl j)).1 h=(C (Sum.inl j)).1 h := by
    change (localIndex D N (prodTot f g t) p (p (Sum.inl j)) _ ⟨Sum.inl j,rfl⟩).1 h=_
    rw [prod_decode D f g N t p q hp hf hg _ _ _,prodLabel D f g N t p q hp hf hg _ _ j rfl h]
    rw [localIndex_at E N t q y (Sum.inl j) (p (Sum.inl j)) (hp (Sum.inl j))]
  have hdeg (d : OldD R F) : e' d=prodTot f g e d := by
    change (((localIndex D N (prodTot f g t) p (p (Sum.inr d)) _ ⟨Sum.inr d,rfl⟩).2 ⟨d,rfl⟩).val h).val=_
    rw [prod_decode D f g N t p q hp hf hg _ _ _,prodDegree D f g N t p q hp hf hg _ _ d rfl h]
    rw [localDeg_at E N t q y (ld d) (p (Sum.inr d)) (hp (Sum.inr d))]
    unfold prodTot
    by_cases h1 : d=Sum.inr f
    · rw [dif_pos h1,if_pos h1]
      rw [localDeg_at E N t q y extra (p (Sum.inr d))
        (hf.trans ((congrArg (fun d => p (Sum.inr d)) h1.symm)))]
      by_cases h2 : d=Sum.inr g
      · rw [dif_pos h2,if_pos h2]
        rw [localDeg_at E N t q y extra (p (Sum.inr d))
          (hg.trans ((congrArg (fun d => p (Sum.inr d)) h2.symm)))]
      · rw [dif_neg h2,if_neg h2]
    · rw [dif_neg h1,if_neg h1]
      by_cases h2 : d=Sum.inr g
      · rw [dif_pos h2,if_pos h2]
        rw [localDeg_at E N t q y extra (p (Sum.inr d))
          (hg.trans ((congrArg (fun d => p (Sum.inr d)) h2.symm)))]
      · rw [dif_neg h2,if_neg h2]
  change E.coefficient (fun j => (C j).1 h) e = D.coefficient (fun j => (x j).1 h) e'
  rw [prod_coefficient D f g (fun j => (x j).1 h) (fun j => (C j).1 h) e hlabels]
  rw [funext hdeg]

theorem prod_takesTo (D : TapData J R M F K) (f g : F) (N : ℕ) (t : NewD R F → ℕ)
    (k : M →₀ ℕ) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inr f)))
    (hg : q (Sum.inr extra)=p (Sum.inr (Sum.inr g))) :
    let T := regroup _ L p (D.sector N (prodTot f g t) k)
    let U := regroup _ L q ((prodData D f g).sector N t k)
    ∃ H : LocalMaps L T U, takesTo L T U H ∧ ∀ v : AbsoluteValue K ℝ, integralMaps L v T U H := by
  dsimp only
  let T := regroup _ L p (D.sector N (prodTot f g t) k)
  let U := regroup _ L q ((prodData D f g).sector N t k)
  let e := prodCoord D f g N t p q hp hf hg
  refine ⟨pullMap T U e (fun _ _ => 1),?_,?_⟩
  · apply pull_takesTo
    intro y
    rw [Finset.prod_const_one,mul_one]
    exact prod_exact D f g N t k p q hp hf hg y
  · intro v
    exact pull_integral v T U e _ (by simp)


theorem rowTot_bound (r : R) (t : NewD R F → ℕ) (C N : ℕ)
    (h : ∀ d, t d≤C*N) : ∀ d, rowTot r t d≤C*N := by
  intro d
  unfold rowTot
  split
  · exact (Nat.sub_le _ _).trans (h (ld d))
  · exact h (ld d)

theorem rowTot_score (D : TapData J R M F K) (r : R) (t : NewD R F → ℕ) (k : M →₀ ℕ)
    (ht : t extra≤t (Sum.inl r)) :
    (rowData D r).score t k = D.score (rowTot r t) k := by
  have h1 : t = Sum.elim (fun r => t (Sum.inl r))
      (Sum.elim (fun f => t (Sum.inr (Sum.inl f))) (fun _ => t extra)) := by
    funext x
    rcases x with x|(x|x)
    · rfl
    · rfl
    · cases x; rfl
  have h2 : rowTot r t = Sum.elim (Function.update (fun s => t (Sum.inl s)) r
      (t (Sum.inl r)-t extra)) (fun f => t (Sum.inr (Sum.inl f))) := by
    funext d
    cases d with
    | inl s =>
      by_cases hh : s=r
      · subst s; simp [rowTot,ld]
      · simp [rowTot,ld,hh,Function.update_of_ne hh]
    | inr f => simp [rowTot,ld]
  rw [h2,←score_row D r _ _ _ ht k]
  exact congrArg (fun a => (rowData D r).score a k) h1

theorem rowValid_tot (D : TapData J R M F K) (r : R) (N : ℕ) (t : NewD R F → ℕ)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j)=p j) (hf : q (Sum.inr extra)=p (Sum.inr (Sum.inl r)))
    (y : ∀ s : L, Fin ((regroup _ L q ((rowData D r).sector N t 0)).1 s))
    (hv : ∀ s, rowValid D r N t p q hp hf s (y s)) :
    t extra≤t (Sum.inl r) := by
  let s := p (Sum.inr (Sum.inl r))
  let A := localDeg (rowData D r) N t q s (y s) extra hf
  let B := localDeg (rowData D r) N t q s (y s) (ld (Sum.inl r)) (hp (Sum.inr (Sum.inl r)))
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => (A.val i).val)
      (g:=fun i => (B.val i).val) (fun i _ => hv s rfl i)
  rw [A.property,B.property] at h
  exact h

theorem prodTot_score (D : TapData J R M F K) (f g : F)
    (t : NewD R F → ℕ) (k : M →₀ ℕ) :
    (prodData D f g).score t k = D.score (prodTot f g t) k := by
  have h1 : t = Sum.elim (fun r => t (Sum.inl r))
      (Sum.elim (fun f => t (Sum.inr (Sum.inl f))) (fun _ => t extra)) := by
    funext x
    rcases x with x|(x|x)
    · rfl
    · rfl
    · cases x; rfl
  have ha : (prodData D f g).score t k =
      D.score (copyTot t) k + ((D.pair f).2+(D.pair g).2)*(t extra:ℝ)/D.t := by
    conv_lhs => rw [h1]
    exact score_append D _ _ _ _ _ _
  rw [ha]
  unfold TapData.score
  have hrows : ∑ r : R, (D.rows r).2 * (prodTot f g t (Sum.inl r):ℝ) =
      ∑ r : R, (D.rows r).2 * (copyTot t (Sum.inl r):ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [prodTot,copyTot,ld]
  have htaps : ∑ i : F, (D.pair i).2 * (prodTot f g t (Sum.inr i):ℝ) =
      (∑ i : F, (D.pair i).2 * (copyTot t (Sum.inr i):ℝ)) +
        (D.pair f).2*(t extra:ℝ)+(D.pair g).2*(t extra:ℝ) := by
    unfold prodTot copyTot
    simp only [Sum.inr.injEq,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    have h (j : F) : (∑ i : F, (D.pair i).2 * ((if i=j then t extra else 0 : ℕ):ℝ)) =
        (D.pair j).2*(t extra:ℝ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [h f,h g]
  rw [hrows,htaps]
  ring

end TapRowProduct


namespace TapPrimitivePressure
open Sect SectCompD TapSectors TapIndexedTransport TapPrimitivePull TapRemainingPull TapRowProduct
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

abbrev Common {I J : Type} (x : I → Point) (y : J → Point) := Set.range (Sum.elim x y)
noncomputable instance {I J : Type} [Fintype I] [Fintype J] (x : I → Point) (y : J → Point) :
    Fintype (Common x y) := by
  letI : Finite (Common x y) := (Set.finite_range (Sum.elim x y)).to_subtype
  exact Fintype.ofFinite _
def oldMap {I J : Type} (x : I → Point) (y : J → Point) (i : I) : Common x y :=
  ⟨x i,⟨Sum.inl i,rfl⟩⟩
def newMap {I J : Type} (x : I → Point) (y : J → Point) (j : J) : Common x y :=
  ⟨y j,⟨Sum.inr j,rfl⟩⟩

theorem common_maps_le {I J : Type} [Fintype I] [Fintype J] {Q : QType K}
    (hr : QRegroup Q) (ho : QOps Q) (x : I → Point) (y : J → Point)
    (T : Tensor I K) (U : Tensor J K)
    (A : LocalMaps (Common x y) (regroup _ _ (oldMap x y) T) (regroup _ _ (newMap x y) U))
    (hA : takesTo _ _ _ A) (hI : ∀ v : AbsoluteValue K Real, ∀ (p : Nat) (param : Real),
      Nat.Prime p → 0 < param → IsNonarchimedean v → (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) →
      integralMaps _ v _ _ A) :
    Q J y U ≤ Q I x T := by
  rw [← hr J (Common x y) y Subtype.val (newMap x y) (fun _ => rfl) U,
      ← hr I (Common x y) x Subtype.val (oldMap x y) (fun _ => rfl) T]
  rcases ho with hg|⟨p,v,param,hp,ht,hna,hv,hgeom⟩
  · exact (hg _ _).1 Subtype.val_injective _ _ _ hA
  · exact (hgeom _ _).1 Subtype.val_injective _ _ _ (hI v p param hp ht hna hv) hA

theorem pressure_pull_valid {I J DI DJ M : Type} [Fintype I] [Fintype J]
    {Q : QType K} (hp : QProps Q) (x : I → Point) (y : J → Point)
    (A : Nat → Idx DI M → Tensor I K) (B : Nat → Idx DJ M → Tensor J K)
    (u : Idx DI M → Real) (v : Idx DJ M → Real) (f : Idx DI M → Idx DJ M)
    (hQ : ∀ N a, nonzero I (A N a) → Q I x (A N a) ≤ Q J y (B N (f a)))
    (hu : ∀ N a, nonzero I (A N a) → u a ≤ v (f a))
    (hC : ∀ C : Nat, ∃ C' : Nat, ∀ N a,
      (∀ d, a.1 d ≤ C*N) → (∀ m, a.2 m ≤ C*N) →
      (∀ d, (f a).1 d ≤ C'*N) ∧ (∀ m, (f a).2 m ≤ C'*N)) :
    SectCompD.pressure Q x A u ≤ SectCompD.pressure Q y B v := by
  apply TapPressure.pressure_transport
  intro n a ha
  let b := f ∘ a
  have hn : ∀ i, nonzero J (B (n i) (b i)) := by
    intro i
    by_contra h
    have hb := (hp J y).2.1 (B (n i) (b i)) |>.1.mpr h
    have hle := hQ (n i) (a i) (ha.2.2.1 i)
    change Q I x (A (n i) (a i)) ≤ Q J y (B (n i) (b i)) at hle
    rw [hb,le_bot_iff] at hle
    exact ((hp I x).2.1 _).1.mp hle (ha.2.2.1 i)
  refine ⟨b,TapPressure.admissible_map A B n a b ha hn ?_,?_⟩
  · intro C h1 h2
    obtain ⟨C',hC'⟩ := hC C
    exact ⟨C',fun i d => (hC' (n i) (a i) (h1 i) (h2 i)).1 d,
      fun i m => (hC' (n i) (a i) (h1 i) (h2 i)).2 m⟩
  · intro i
    unfold SectCompD.rate
    apply EReal.div_le_div_right_of_nonneg
    · exact EReal.coe_nonneg.mpr (by positivity)
    · exact add_le_add (hQ (n i) (a i) (ha.2.2.1 i))
        (EReal.coe_le_coe_iff.mpr (hu (n i) (a i) (ha.2.2.1 i)))

variable {J R M F : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F]
variable {Q : QType K} (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)

theorem append_oldMap (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) (j : OldLeg J R F) :
    newMap D.position (D.append a u).position (ll j) = oldMap D.position (D.append a u).position j := by
  apply Subtype.ext
  rcases j with j|(r|f) <;> rfl

include hr ho hp

theorem duplicate_pressure (D : TapData J R M F K) (f : F) :
    indexedPressure Q (D.append (D.pair f) (D.signal f)) ≤ indexedPressure Q D := by
  let E := D.append (D.pair f) (D.signal f)
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  have hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)) := Subtype.ext rfl
  unfold indexedPressure
  apply pressure_pull hp _ _ _ _ _ _ (fun a => (dupTot f a.1,a.2))
  · intro N a _
    obtain ⟨M,hM,hint⟩ := duplicate_takesTo D f N a.1 a.2 p q h₀ hf
    exact common_maps_le hr ho D.position E.position _ _ M hM (fun v _ _ _ _ _ _ => hint v)
  · intro a
    rw [dupTot_score]
  · intro C
    refine ⟨2*C,?_⟩
    intro N a hd hm
    exact ⟨dupTot_bound f a.1 C N hd,fun m => (hm m).trans (Nat.mul_le_mul_right N (by omega))⟩

theorem delete_pressure (D : TapData J R M F K) (a : Pair)
    (u : Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))) :
    indexedPressure Q D ≤ indexedPressure Q (D.append a u) := by
  let E := D.append a u
  let p := newMap E.position D.position
  let q := oldMap E.position D.position
  have h₀ : ∀ j, q (ll j) = p j := by
    intro j; apply Subtype.ext; rcases j with j|(r|f) <;> rfl
  unfold indexedPressure
  apply pressure_pull hp _ _ _ _ _ _ (fun b => (deleteTot b.1,b.2))
  · intro N b _
    obtain ⟨M,hM,hint⟩ := delete_takesTo D a u N b.1 b.2 p q h₀
    exact common_maps_le hr ho E.position D.position _ _ M hM (fun v _ _ _ _ _ _ => hint v)
  · intro b
    rw [deleteTot_score]
  · intro C
    refine ⟨C,?_⟩
    intro N b hd hm
    exact ⟨deleteTot_bound b.1 C N hd,hm⟩

theorem product_pressure (D : TapData J R M F K) (f g : F) (hfg : (D.pair f).1 = (D.pair g).1) :
    indexedPressure Q (prodData D f g) ≤ indexedPressure Q D := by
  let E := prodData D f g
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  have hf : q (Sum.inr extra) = p (Sum.inr (Sum.inr f)) := Subtype.ext rfl
  have hg : q (Sum.inr extra) = p (Sum.inr (Sum.inr g)) := Subtype.ext hfg
  unfold indexedPressure
  apply pressure_pull hp _ _ _ _ _ _ (fun b => (prodTot f g b.1,b.2))
  · intro N b _
    obtain ⟨M,hM,hint⟩ := prod_takesTo D f g N b.1 b.2 p q h₀ hf hg
    exact common_maps_le hr ho D.position E.position _ _ M hM (fun v _ _ _ _ _ _ => hint v)
  · intro b
    rw [prodTot_score]
  · intro C
    refine ⟨3*C,?_⟩
    intro N b hd hm
    exact ⟨prodTot_bound f g b.1 C N hd,fun m => (hm m).trans (Nat.mul_le_mul_right N (by omega))⟩

theorem row_pressure (D : TapData J R M F K) (r : R) :
    indexedPressure Q (rowData D r) ≤ indexedPressure Q D := by
  let E := rowData D r
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  have hf : q (Sum.inr extra) = p (Sum.inr (Sum.inl r)) := Subtype.ext rfl
  unfold indexedPressure
  apply pressure_pull_valid hp _ _ _ _ _ _ (fun b => (rowTot r b.1,b.2))
  · intro N b _
    obtain ⟨M,hM,hint⟩ := row_takesTo D r N b.1 b.2 p q h₀ hf
    exact common_maps_le hr ho D.position E.position _ _ M hM (fun v _ _ _ _ _ _ => hint v)
  · intro N b hb
    have hn : nonzero _ (regroup _ _ q (E.sector N b.1 b.2)) := by
      by_contra hz
      have hbot := (hp _ Subtype.val).2.1 _ |>.1.mpr hz
      rw [hr _ _ E.position Subtype.val q (fun _ => rfl)] at hbot
      exact ((hp _ E.position).2.1 _ |>.1.mp hbot) hb
    obtain ⟨y,hy⟩ := hn
    have hvalid : ∀ s, rowValid D r N b.1 p q h₀ hf s (y s) := by
      intro s
      by_contra h
      exact hy (invalid_row D r N b.1 b.2 p q h₀ hf y s h)
    rw [rowTot_score D r b.1 b.2 (rowValid_tot D r N b.1 p q h₀ hf y hvalid)]
  · intro C
    exact ⟨C,fun N b hd hm => ⟨rowTot_bound r b.1 C N hd,hm⟩⟩

theorem held_pressure (D : TapData J R M F K) (x : Point) (c : Fin (D.dim D.center) → K)
    (H : ((j : {j : J // D.place j = x}) → Fin (D.dim j.val)) → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val))
    (hint : ∀ v : AbsoluteValue K Real, ∀ (p : Nat) (param : Real), Nat.Prime p → 0 < param →
      IsNonarchimedean v → (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) → ∀ l, v (c l) ≤ 1) :
    indexedPressure Q (D.append (x,0) (fun l => MvPolynomial.C (c l))) ≤ indexedPressure Q D := by
  let E := D.append (x,0) (fun l => MvPolynomial.C (c l))
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  let s := q (Sum.inr extra)
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  let H' : LocalTuple D p s → K := fun z => H (fun j =>
    z ⟨j.val,Subtype.ext j.property⟩)
  have hc' : ∀ l, c l = H' (fun j => D.labels l j.val) := hc
  unfold indexedPressure
  apply pressure_pull hp _ _ _ _ _ _ (fun a => (copyTot a.1,a.2))
  · intro N a _
    obtain ⟨M,hM,hi⟩ := held_takesTo D (x,0) c N a.1 a.2 p q h₀ s rfl H' hc'
    exact common_maps_le hr ho D.position E.position _ _ M hM
      (fun v p param hprime hparam hna hv => hi v (hint v p param hprime hparam hna hv))
  · intro a
    rw [copyTot_score D _ _ _ _ rfl]
  · intro C
    exact ⟨C,fun N a hd hm => ⟨fun d => hd (ld d),hm⟩⟩

omit hr ho hp

abbrev Tap (D : TapData J R M F K) :=
  Pair × Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center))

def listData (D : TapData J R M F K) (taps : List (Tap D)) : TapData J R M (Fin taps.length) K :=
  {dim := D.dim, center := D.center, place := D.place, labels := D.labels,
   rows := D.rows, pair := fun f => (taps.get f).1, signal := fun f => (taps.get f).2,
   weight := D.weight, t := D.t, χ := D.χ}

def listPressure (D : TapData J R M F K) (taps : List (Tap D)) : EReal :=
  indexedPressure Q (listData D taps)

theorem listAppend_data (D : TapData J R M F K) (taps : List (Tap D)) (a : Tap D) :
    reindexData (listData D (taps++[a])) (appendEquiv taps a) =
      (listData D taps).append a.1 a.2 := by
  unfold reindexData listData
  congr 1
  · funext f
    cases f <;> exact congrArg Prod.fst (appendEquiv_get taps a _)
  · funext f
    cases f <;> exact congrArg Prod.snd (appendEquiv_get taps a _)

theorem listErase_data (D : TapData J R M F K) (taps : List (Tap D)) (i : Fin taps.length) :
    reindexData (listData D taps) (eraseToEnd taps i) =
      (listData D (taps.eraseIdx i.val)).append (taps.get i).1 (taps.get i).2 := by
  unfold reindexData listData
  congr 1
  · funext f
    cases f <;> exact congrArg Prod.fst (eraseToEnd_get taps i _)
  · funext f
    cases f <;> exact congrArg Prod.snd (eraseToEnd_get taps i _)

include hr ho hp

theorem listAppend_pressure (D : TapData J R M F K) (taps : List (Tap D)) (a : Tap D) :
    listPressure (Q:=Q) D (taps++[a]) =
      indexedPressure Q ((listData D taps).append a.1 a.2) := by
  unfold listPressure
  rw [← reindex_pressure hr ho hp _ (appendEquiv taps a), listAppend_data]

theorem listErase_pressure (D : TapData J R M F K) (taps : List (Tap D)) (i : Fin taps.length) :
    listPressure (Q:=Q) D (taps.eraseIdx i.val) ≤ listPressure (Q:=Q) D taps := by
  unfold listPressure
  rw [← reindex_pressure hr ho hp _ (eraseToEnd taps i), listErase_data]
  exact delete_pressure hr ho hp _ _ _

theorem zero_append_pressure (D : TapData J R M F K) (a : Pair) :
    indexedPressure Q (D.append a (fun _ => MvPolynomial.C (0 : K))) ≤ indexedPressure Q D := by
  let E := D.append a (fun _ => MvPolynomial.C (0 : K))
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  let s := q (Sum.inr extra)
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  let H : LocalTuple D p s → K := fun _ => 0
  have hc : ∀ l : Fin (D.dim D.center), (0 : K) = H (fun j => D.labels l j.val) := fun _ => rfl
  unfold indexedPressure
  apply pressure_pull_valid hp _ _ _ _ _ _ (fun b => (copyTot b.1,b.2))
  · intro N b _
    obtain ⟨M,hM,hi⟩ := held_takesTo D a (fun _ => 0) N b.1 b.2 p q h₀ s rfl H hc
    exact common_maps_le hr ho D.position E.position _ _ M hM (fun v _ _ _ _ _ _ => hi v (by simp))
  · intro N b hb
    have hn : nonzero _ (regroup _ _ q (E.sector N b.1 b.2)) := by
      by_contra hz
      have hbot := (hp _ Subtype.val).2.1 _ |>.1.mpr hz
      rw [hr _ _ E.position Subtype.val q (fun _ => rfl)] at hbot
      exact ((hp _ E.position).2.1 _ |>.1.mp hbot) hb
    obtain ⟨y,hy⟩ := hn
    have htot : b.1 extra = 0 := by
      by_contra hh
      have hpos : 0 < b.1 extra := Nat.pos_of_ne_zero hh
      let z := (localIndex E N b.1 q s (y s) ⟨Sum.inr extra,rfl⟩).2 ⟨extra,rfl⟩
      have hex : ∃ i : Fin N, 0 < (z.val i).val := by
        by_contra! h
        have he : (∑ i : Fin N,(z.val i).val) = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
        exact hh (z.property.symm.trans he)
      obtain ⟨i,hi⟩ := hex
      have hz : heldLocalWeight D a (fun _ => 0) N b.1 p q h₀ s rfl H (y s) = 0 := by
        unfold heldLocalWeight
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have hzero : heldLocalValue D a (fun _ => 0) N b.1 p q h₀ s H (y s) i = 0 := by
          unfold heldLocalValue heldValue H
          split <;> rfl
        rw [hzero]
        exact zero_pow (Nat.ne_of_gt hi)
      have he := held_exact D a (fun _ => 0) N b.1 b.2 p q h₀ s rfl H hc y
      rw [hz,mul_zero] at he
      exact hy he
    have h1 : b.1 = Sum.elim (fun r => b.1 (Sum.inl r))
      (Sum.elim (fun f => b.1 (Sum.inr (Sum.inl f))) (fun _ => b.1 extra)) := by
      funext d; rcases d with r|(f|u)
      · rfl
      · rfl
      · cases u; rfl
    change E.score b.1 b.2 ≤ D.score (copyTot b.1) b.2
    have he : E.score b.1 b.2 = D.score (copyTot b.1) b.2 + a.2 * (b.1 extra : Real) / D.t := by
      conv_lhs => rw [h1]
      exact score_append D _ _ _ _ _ _
    rw [he, htot, Nat.cast_zero, mul_zero, zero_div, add_zero]
  · intro C
    exact ⟨C,fun N b hd hm => ⟨fun d => hd (ld d),hm⟩⟩

def swapLast (F : Type) : Sum (Sum F Unit) Unit ≃ Sum (Sum F Unit) Unit where
  toFun := fun i => match i with
    | Sum.inl (Sum.inl f) => Sum.inl (Sum.inl f)
    | Sum.inl (Sum.inr ()) => Sum.inr ()
    | Sum.inr () => Sum.inl (Sum.inr ())
  invFun := fun i => match i with
    | Sum.inl (Sum.inl f) => Sum.inl (Sum.inl f)
    | Sum.inl (Sum.inr ()) => Sum.inr ()
    | Sum.inr () => Sum.inl (Sum.inr ())
  left_inv i := by rcases i with (f|u)|u <;> first | rfl | cases u; rfl
  right_inv i := by rcases i with (f|u)|u <;> first | rfl | cases u; rfl

theorem scalar_swap (D : TapData J R M F K) (f : F) (c : K) :
    reindexData (prodData (D.append ((D.pair f).1,0) (fun _ => MvPolynomial.C c))
      (Sum.inl f) (Sum.inr ())) (swapLast F) =
      (D.append (D.pair f) (fun l => MvPolynomial.C c * D.signal f l)).append
        ((D.pair f).1,0) (fun _ => MvPolynomial.C c) := by
  unfold reindexData prodData
  congr 1
  · funext j
    rcases j with (g|u)|u
    · rfl
    · cases u
      change ((D.pair f).1,(D.pair f).2 + 0) = D.pair f
      simp
    · cases u; rfl
  · funext j l
    rcases j with (g|u)|u
    · rfl
    · cases u
      change D.signal f l * MvPolynomial.C c = MvPolynomial.C c * D.signal f l
      exact mul_comm _ _
    · cases u; rfl

theorem scalar_pressure (D : TapData J R M F K) (f : F) (c : K)
    (hint : ∀ v : AbsoluteValue K Real, ∀ (p : Nat) (param : Real), Nat.Prime p → 0 < param →
      IsNonarchimedean v → (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) → v c ≤ 1) :
    indexedPressure Q (D.append (D.pair f) (fun l => MvPolynomial.C c * D.signal f l)) ≤ indexedPressure Q D := by
  let E := D.append ((D.pair f).1,0) (fun _ => MvPolynomial.C c)
  let B := prodData E (Sum.inl f) (Sum.inr ())
  have h₀ : indexedPressure Q E ≤ indexedPressure Q D :=
    held_pressure hr ho hp D (D.pair f).1 (fun _ => c) (fun _ => c) (fun _ => rfl)
      (fun v p param hp hparam hna hv _ => hint v p param hp hparam hna hv)
  have h₁ : indexedPressure Q B ≤ indexedPressure Q E :=
    product_pressure hr ho hp E (Sum.inl f) (Sum.inr ()) rfl
  have h₂ : indexedPressure Q ((D.append (D.pair f) (fun l => MvPolynomial.C c * D.signal f l)).append
        ((D.pair f).1,0) (fun _ => MvPolynomial.C c)) = indexedPressure Q B := by
    rw [← scalar_swap hr ho hp D f c]
    exact reindex_pressure hr ho hp _ _
  exact (delete_pressure hr ho hp _ _ _).trans (h₂.le.trans (h₁.trans h₀))

theorem list_eq_of_append_le (D : TapData J R M F K) (taps : List (Tap D)) (a : Tap D)
    (h : indexedPressure Q ((listData D taps).append a.1 a.2) ≤ indexedPressure Q (listData D taps)) :
    listPressure (Q:=Q) D (taps++[a]) = listPressure (Q:=Q) D taps := by
  rw [listAppend_pressure hr ho hp D taps a]
  apply le_antisymm h
  exact delete_pressure hr ho hp _ _ _

theorem list_duplicate (D : TapData J R M F K) (taps : List (Tap D)) (f : Fin taps.length) :
    listPressure (Q:=Q) D (taps++[taps.get f]) = listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr ho hp D taps _ (duplicate_pressure hr ho hp (listData D taps) f)

theorem list_row (D : TapData J R M F K) (taps : List (Tap D)) (r : R) :
    listPressure (Q:=Q) D (taps++[(D.rows r,fun _ => MvPolynomial.X (Sum.inl r))]) =
      listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr ho hp D taps _ (row_pressure hr ho hp (listData D taps) r)

theorem list_product (D : TapData J R M F K) (taps : List (Tap D)) (f g : Fin taps.length)
    (hfg : (taps.get f).1.1 = (taps.get g).1.1) :
    listPressure (Q:=Q) D (taps++[(((taps.get f).1.1,(taps.get f).1.2+(taps.get g).1.2),
        fun l => (taps.get f).2 l * (taps.get g).2 l)]) = listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr ho hp D taps _ (product_pressure hr ho hp (listData D taps) f g hfg)

theorem list_held (D : TapData J R M F K) (taps : List (Tap D)) (x : Point)
    (c : Fin (D.dim D.center) → K)
    (H : ((j : {j : J // D.place j = x}) → Fin (D.dim j.val)) → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val))
    (hint : ∀ v : AbsoluteValue K Real, ∀ (p : Nat) (param : Real), Nat.Prime p → 0 < param →
      IsNonarchimedean v → (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) → ∀ l, v (c l) ≤ 1) :
    listPressure (Q:=Q) D (taps++[((x,0),fun l => MvPolynomial.C (c l))]) = listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr ho hp D taps _ (held_pressure hr ho hp (listData D taps) x c H hc hint)

theorem list_zero (D : TapData J R M F K) (taps : List (Tap D)) (a : Pair) :
    listPressure (Q:=Q) D (taps++[(a,fun _ => 0)]) = listPressure (Q:=Q) D taps := by
  apply list_eq_of_append_le hr ho hp D taps
  change indexedPressure Q ((listData D taps).append a (fun _ => 0)) ≤ indexedPressure Q (listData D taps)
  have he : (fun _ : Fin (D.dim D.center) => (MvPolynomial.C (0 : K) : MvPolynomial (Sum R M) K)) = (fun _ => 0) := by funext l; exact map_zero _
  have hz := zero_append_pressure hr ho hp (listData D taps) a
  exact (congrArg (fun u => indexedPressure Q ((listData D taps).append a u) ≤ indexedPressure Q (listData D taps)) he) ▸ hz

theorem list_scalar (D : TapData J R M F K) (taps : List (Tap D)) (f : Fin taps.length) (c : K)
    (hint : ∀ v : AbsoluteValue K Real, ∀ (p : Nat) (param : Real), Nat.Prime p → 0 < param →
      IsNonarchimedean v → (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) → v c ≤ 1) :
    listPressure (Q:=Q) D (taps++[((taps.get f).1,fun l => MvPolynomial.C c * (taps.get f).2 l)]) =
      listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr ho hp D taps _ (scalar_pressure hr ho hp (listData D taps) f c hint)

end TapPrimitivePressure

namespace TapLinear
open Sect TapSectors
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

abbrev Deg (N a : Nat) := SectBlock.Degree N a
abbrev Choice {N : Nat} (n : Fin N → Nat) := ∀ i, Fin (n i+1)

def degreeOf {N : Nat} (x : Fin N → Nat) : Deg N (∑ i, x i) :=
  ⟨fun i => ⟨x i, Nat.lt_succ_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩, rfl⟩

def splitTotal {N : Nat} {n : Fin N → Nat} (j : Choice n) : Fin ((∑ i, n i)+1) :=
  ⟨∑ i, (j i).val, Nat.lt_succ_iff.mpr (Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.mp (j i).isLt))⟩

def splitCoeff {N : Nat} (n : Fin N → Nat) (j : Choice n) (c b : K) : K :=
  ∏ i, (n i).choose (j i).val * c^(n i-(j i).val) * b^(j i).val

theorem splitCoeff_integral {N : Nat} (v : AbsoluteValue K Real) (hv : IsNonarchimedean v)
    (n : Fin N → Nat) (j : Choice n) (c b : K) (hc : v c ≤ 1) (hb : v b ≤ 1) :
    v (splitCoeff n j c b) ≤ 1 := by
  unfold splitCoeff
  rw [map_prod]
  have hi (i : Fin N) : v ((↑((n i).choose (j i).val) : K) * c^(n i-(j i).val) * b^(j i).val) ≤ 1 := by
    rw [map_mul, map_mul]
    exact mul_le_one₀ (mul_le_one₀ (binomial_integral v hv _ _) (v.nonneg _) (held_integral_pow v c hc _))
      (v.nonneg _) (held_integral_pow v b hb _)
  generalize (Finset.univ : Finset (Fin N)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi' ih =>
    rw [Finset.prod_insert hi']
    exact mul_le_one₀ (hi i) (Finset.prod_nonneg (fun _ _ => v.nonneg _)) ih


def sourceLeft {N : Nat} (a : Fin N → Nat) {n : Fin N → Nat} (j : Choice n) : Fin N → Nat :=
  fun i => a i + (n i-(j i).val)
def sourceRight {N : Nat} (b : Fin N → Nat) {n : Fin N → Nat} (j : Choice n) : Fin N → Nat :=
  fun i => b i + (j i).val

theorem sourceLeft_total {N : Nat} (a n : Fin N → Nat) (j : Choice n) :
    ∑ i, sourceLeft a j i = (∑ i, a i) + ((∑ i, n i) - (splitTotal j).val) := by
  unfold sourceLeft splitTotal
  dsimp
  rw [Finset.sum_add_distrib]
  have hh := row_total n (fun i => (j i).val) (fun i => Nat.lt_succ_iff.mp (j i).isLt)
  omega

theorem sourceRight_total {N : Nat} (b n : Fin N → Nat) (j : Choice n) :
    ∑ i, sourceRight b j i = (∑ i, b i) + (splitTotal j).val := by
  unfold sourceRight splitTotal
  dsimp
  rw [Finset.sum_add_distrib]

theorem sourceRight_inj {N : Nat} (b n : Fin N → Nat) : Function.Injective (sourceRight b (n:=n)) := by
  intro x y h
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (congrFun h i)

theorem block_expansion {N : Nat} {A : Type*} [CommSemiring A]
    (u v : Fin N → A) (a b n : Fin N → Nat) :
    (∏ i, u i ^ a i * v i ^ b i * (u i + v i) ^ n i) =
      ∑ j : Choice n, ∏ i,
        u i ^ sourceLeft a j i * v i ^ sourceRight b j i * ((n i).choose (j i).val : A) := by
  simp only [binary_expansion, Finset.mul_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  unfold sourceLeft sourceRight
  simp only [pow_add]
  ring

-- Degree-split choices partition by their exact global total. There are at
-- most d+1 blocks, not a separate pressure-sector term for every copy choice.
theorem group_total {N : Nat} {A : Type*} [AddCommMonoid A] (n : Fin N → Nat)
    (f : Choice n → A) :
    (∑ j : Choice n, f j) =
      ∑ t : Fin ((∑ i, n i)+1), ∑ j ∈ Finset.univ.filter (fun j : Choice n => splitTotal j = t), f j := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]

-- Finite matrix indexed by actual old degree arrays; recover the unique split
-- from the right array, so no exponential number of entries is added together.
def splitMap {N : Nat} (a b n : Fin N → Nat) (t : Fin ((∑ i, n i)+1))
    (c d : K) (x : Deg N ((∑ i, a i)+((∑ i, n i)-t.val)))
    (y : Deg N ((∑ i, b i)+t.val)) : K :=
  ∑ j ∈ Finset.univ.filter (fun j : Choice n => splitTotal j = t),
    if (∀ i, (x.val i).val = sourceLeft a j i) ∧
      (∀ i, (y.val i).val = sourceRight b j i) then splitCoeff n j c d else 0

theorem splitMap_integral {N : Nat} (v : AbsoluteValue K Real) (hv : IsNonarchimedean v)
    (a b n : Fin N → Nat) (t : Fin ((∑ i, n i)+1)) (c d : K) (hc : v c ≤ 1) (hd : v d ≤ 1)
    (x : Deg N ((∑ i, a i)+((∑ i, n i)-t.val))) (y : Deg N ((∑ i, b i)+t.val)) :
    v (splitMap a b n t c d x y) ≤ 1 := by
  unfold splitMap
  -- Nonarchimedean triangle inequality bounds every finite sum, including zero terms.
  have hsum (s : Finset (Choice n)) (f : Choice n → K) (hf : ∀ j ∈ s, v (f j) ≤ 1) :
      v (∑ j ∈ s, f j) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hv _ _).trans (max_le (hf _ (Finset.mem_insert_self ..))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  apply hsum
  intro j _
  split
  · exact splitCoeff_integral v hv n j c d hc hd
  · simp

def leftDegree {N : Nat} (a n : Fin N → Nat) (j : Choice n) :
    Deg N ((∑ i, a i)+((∑ i, n i)-(splitTotal j).val)) :=
  ⟨fun i => ⟨sourceLeft a j i, Nat.lt_succ_iff.mpr
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sourceLeft_total a n j).le)⟩,
    sourceLeft_total a n j⟩

def rightDegree {N : Nat} (b n : Fin N → Nat) (j : Choice n) :
    Deg N ((∑ i, b i)+(splitTotal j).val) :=
  ⟨fun i => ⟨sourceRight b j i, Nat.lt_succ_iff.mpr
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sourceRight_total b n j).le)⟩,
    sourceRight_total b n j⟩

theorem leftDegree_val {N : Nat} (a n : Fin N → Nat) (j : Choice n) (i : Fin N) :
    ((leftDegree a n j).val i).val = sourceLeft a j i := rfl

theorem rightDegree_val {N : Nat} (b n : Fin N → Nat) (j : Choice n) (i : Fin N) :
    ((rightDegree b n j).val i).val = sourceRight b j i := rfl

def leftAt {N : Nat} (a n : Fin N → Nat) (j : Choice n) (t : Fin ((∑ i, n i)+1))
    (h : splitTotal j = t) : Deg N ((∑ i, a i)+((∑ i, n i)-t.val)) :=
  ⟨fun i => ⟨sourceLeft a j i, Nat.lt_succ_iff.mpr
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (by rw [sourceLeft_total, h]))⟩, by rw [sourceLeft_total, h]⟩

def rightAt {N : Nat} (b n : Fin N → Nat) (j : Choice n) (t : Fin ((∑ i, n i)+1))
    (h : splitTotal j = t) : Deg N ((∑ i, b i)+t.val) :=
  ⟨fun i => ⟨sourceRight b j i, Nat.lt_succ_iff.mpr
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (by rw [sourceRight_total, h]))⟩, by rw [sourceRight_total, h]⟩

theorem degree_eq {N d : Nat} (x y : Deg N d) (h : ∀ i, (x.val i).val = (y.val i).val) : x = y :=
  Subtype.ext (funext fun i => Fin.ext (h i))

theorem leftAt_iff {N : Nat} (a n : Fin N → Nat) (j : Choice n) (t : Fin ((∑ i, n i)+1))
    (h : splitTotal j = t) (x : Deg N ((∑ i, a i)+((∑ i, n i)-t.val))) :
    (∀ i, (x.val i).val = sourceLeft a j i) ↔ x = leftAt a n j t h := by
  constructor
  · intro hh
    apply degree_eq
    exact hh
  · rintro rfl; intro i; rfl

theorem rightAt_iff {N : Nat} (b n : Fin N → Nat) (j : Choice n) (t : Fin ((∑ i, n i)+1))
    (h : splitTotal j = t) (y : Deg N ((∑ i, b i)+t.val)) :
    (∀ i, (y.val i).val = sourceRight b j i) ↔ y = rightAt b n j t h := by
  constructor
  · intro hh
    apply degree_eq
    exact hh
  · rintro rfl; intro i; rfl

-- Exact matrix application at the common point, grouped into the one source
-- sector indexed by the global split total. The input T is the actual
-- remaining coefficient array with all other sites fixed.
theorem splitMap_contract {N : Nat} (a b n : Fin N → Nat) (t : Fin ((∑ i, n i)+1))
    (c d : K)
    (T : Deg N ((∑ i, a i)+((∑ i, n i)-t.val)) → Deg N ((∑ i, b i)+t.val) → K) :
    (∑ x, ∑ y, T x y * splitMap a b n t c d x y) =
      ∑ j : {j : Choice n // splitTotal j = t},
        T (leftAt a n j.val t j.property) (rightAt b n j.val t j.property) * splitCoeff n j.val c d := by
  classical
  simp only [splitMap, Finset.mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Deg N ((∑ i, b i)+t.val))))]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro j hj
  have ht : splitTotal j.val = t := j.property
  simp only [leftAt_iff a n j.val t ht, rightAt_iff b n j.val t ht]
  rw [Finset.sum_eq_single (leftAt a n j.val t ht)]
  · rw [Finset.sum_eq_single (rightAt b n j.val t ht)]
    · simp
    · intro y hy hne; simp [hne]
    · simp
  · intro x hx hne; simp [hne]
  · simp

section Actual
variable {J R M F : Type} [Fintype R] [Fintype M] [Fintype F]

def shifted {N : Nat} (f g : F) (d : Fin N → F → Nat) (n : Fin N → Nat) (j : Choice n)
    (i : Fin N) : F → Nat :=
  Function.update (Function.update (d i) f (sourceLeft (fun i => d i f) j i))
    g (sourceRight (fun i => d i g) j i)

theorem series_shift (D : TapData J R M F K) (f : F) (l : Fin (D.dim D.center))
    (d : F → Nat) (n : Nat) :
    D.series l (Function.update d f (d f+n)) =
      D.series l d * (D.signal f l).toMvPowerSeries ^ n := by
  rw [← append_duplicate, append_series]

theorem series_shift_two (D : TapData J R M F K) (f g : F) (hfg : f ≠ g)
    (l : Fin (D.dim D.center)) (d : F → Nat) (s t : Nat) :
    D.series l (Function.update (Function.update d f (d f+s)) g (d g+t)) =
      D.series l d * (D.signal f l).toMvPowerSeries ^ s * (D.signal g l).toMvPowerSeries ^ t := by
  have h : Function.update d f (d f+s) g = d g := Function.update_of_ne hfg.symm _ _
  have he := series_shift D g l (Function.update d f (d f+s)) t
  rw [h, series_shift] at he
  exact he

def linearSignal (D : TapData J R M F K) (f g : F) (c b : K) :
    Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)) :=
  fun l => MvPolynomial.C c * D.signal f l + MvPolynomial.C b * D.signal g l

theorem series_linear (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K)
    (l : Fin (D.dim D.center)) (d : F → Nat) (n : Nat) :
    (D.append (D.pair f) (linearSignal D f g c b)).series l (Sum.elim d (fun _ => n)) =
      ∑ j : Fin (n+1),
        D.series l (Function.update (Function.update d f (d f+(n-j.val))) g (d g+j.val)) *
          MvPowerSeries.C ((n.choose j.val : K)*c^(n-j.val)*b^j.val) := by
  rw [append_series]
  simp only [linearSignal, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_C, binary_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [series_shift_two D f g hfg, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow, map_natCast]
  ring

theorem decoded_linear (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K)
    (l : Fin (D.dim D.center)) (d : F → Nat) (e : R → Nat) (n : Nat) :
    decodedCoeff (D.append (D.pair f) (linearSignal D f g c b)) l (Sum.elim d (fun _ => n)) e =
      ∑ j : Fin (n+1),
        decodedCoeff D l (Function.update (Function.update d f (d f+(n-j.val))) g (d g+j.val)) e *
          MvPowerSeries.C ((n.choose j.val : K)*c^(n-j.val)*b^j.val) := by
  ext k
  simp only [decodedCoeff_coeff, map_sum, MvPowerSeries.coeff_mul_C]
  rw [series_linear D f g hfg c b, map_sum]
  simp only [MvPowerSeries.coeff_mul_C]

theorem marker_linear {N : Nat} (D : TapData J R M F K) (f g : F) (hfg : f ≠ g)
    (c b : K) (l : Fin N → Fin (D.dim D.center)) (d : Fin N → F → Nat)
    (e : Fin N → R → Nat) (n : Fin N → Nat) (k : M →₀ Nat) :
    MvPowerSeries.coeff k (∏ i, decodedCoeff (D.append (D.pair f) (linearSignal D f g c b))
       (l i) (Sum.elim (d i) (fun _ => n i)) (e i)) =
      ∑ j : Choice n, MvPowerSeries.coeff k (∏ i, decodedCoeff D (l i) (shifted f g d n j i) (e i)) *
        splitCoeff n j c b := by
  simp only [decoded_linear D f g hfg, Fintype.prod_sum, map_sum, Finset.prod_mul_distrib,
    ← map_prod, MvPowerSeries.coeff_mul_C, shifted, sourceLeft, sourceRight, splitCoeff]

-- Matrix contraction on actual source degree arrays, still using the same
-- label, row and marker data of all other sites.
def sourceCoeff {N : Nat} (D : TapData J R M F K) (f g : F)
    (l : Fin N → Fin (D.dim D.center)) (d : Fin N → F → Nat)
    (e : Fin N → R → Nat) (n : Fin N → Nat) (k : M →₀ Nat)
    (t : Fin ((∑ i, n i)+1))
    (x : Deg N ((∑ i, d i f)+((∑ i, n i)-t.val))) (y : Deg N ((∑ i, d i g)+t.val)) : K :=
  MvPowerSeries.coeff k (∏ i, decodedCoeff D (l i)
    (Function.update (Function.update (d i) f ((x.val i).val)) g ((y.val i).val)) (e i))

theorem marker_linear_matrix {N : Nat} (D : TapData J R M F K) (f g : F) (hfg : f ≠ g)
    (c b : K) (l : Fin N → Fin (D.dim D.center)) (d : Fin N → F → Nat)
    (e : Fin N → R → Nat) (n : Fin N → Nat) (k : M →₀ Nat) :
    MvPowerSeries.coeff k (∏ i, decodedCoeff (D.append (D.pair f) (linearSignal D f g c b))
       (l i) (Sum.elim (d i) (fun _ => n i)) (e i)) =
      ∑ t : Fin ((∑ i, n i)+1), ∑ x, ∑ y,
        sourceCoeff D f g l d e n k t x y * splitMap (fun i => d i f) (fun i => d i g) n t c b x y := by
  rw [marker_linear D f g hfg, group_total]
  apply Finset.sum_congr rfl
  intro t _
  rw [splitMap_contract]
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro j _
  rfl

theorem score_linear (D : TapData J R M F K) (f g : F) (hfg : f ≠ g)
    (hp : D.pair f = D.pair g) (c b : K) (e : R → Nat) (d : F → Nat)
    (n t : Nat) (ht : t ≤ n) (k : M →₀ Nat) :
    (D.append (D.pair f) (linearSignal D f g c b)).score (Sum.elim e (Sum.elim d (fun _ => n))) k =
      D.score (Sum.elim e (Function.update (Function.update d f (d f+(n-t))) g (d g+t))) k := by
  rw [score_append]
  unfold TapData.score
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_update_real, sum_update_real, Function.update_of_ne hfg.symm, Nat.cast_add, Nat.cast_add, Nat.cast_sub ht, hp]
  ring

end Actual

section SiteMatrix
variable {I : Type} [Fintype I] (s : I) (A B : I → Type) [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)]
    (e : ∀ i, i ≠ s → B i → A i)
    (M : B s → A s → K)

def insertAt (y : ∀ i, B i) (x : A s) : ∀ i, A i :=
  fun i => if h : i = s then cast (congrArg A h.symm) x else e i h (y i)

def oneSiteMap (i : I) (y : B i) (x : A i) : K :=
  if h : i = s then M (cast (congrArg B h) y) (cast (congrArg A h) x)
  else if x = e i h y then 1 else 0

@[simp] theorem insertAt_self (y : ∀ i, B i) (x : A s) :
    insertAt s A B e y x s = x := by simp [insertAt]

theorem insertAt_other (y : ∀ i, B i) (x : A s) {i : I} (hi : i ≠ s) :
    insertAt s A B e y x i = e i hi (y i) := by simp [insertAt, hi]

theorem oneSiteMap_integral (v : AbsoluteValue K Real) (hM : ∀ y x, v (M y x) ≤ 1) :
    ∀ i y x, v (oneSiteMap s A B e M i y x) ≤ 1 := by
  intro i y x
  unfold oneSiteMap
  split
  · exact hM _ _
  · split <;> simp

theorem oneSiteMap_product (y : ∀ i, B i) (x : ∀ i, A i) :
    (∏ i, oneSiteMap s A B e M i (y i) (x i)) =
      if ∀ i (hi : i ≠ s), x i = e i hi (y i) then M (y s) (x s) else 0 := by
  classical
  by_cases h : ∀ i (hi : i ≠ s), x i = e i hi (y i)
  · rw [if_pos h, Finset.prod_eq_single s]
    · simp [oneSiteMap]
    · intro i _ hi; simp [oneSiteMap, hi, h i hi]
    · simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hn⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [oneSiteMap,hi,hn]

theorem oneSiteMap_action (T : (∀ i, A i) → K) (y : ∀ i, B i) :
    (∑ x : (∀ i, A i), T x * ∏ i, oneSiteMap s A B e M i (y i) (x i)) =
      ∑ x : A s, T (insertAt s A B e y x) * M (y s) x := by
  classical
  simp only [oneSiteMap_product]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun x _ => insertAt s A B e y x)
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => insertAt_other s A B e y x hi⟩
  · intro x _ x' _ h
    have hh := congrFun h s
    simpa only [insertAt_self] using hh
  · intro x hx
    refine ⟨x s, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = s
    · subst i; exact insertAt_self s A B e y _
    · rw [insertAt_other s A B e y _ hi, (Finset.mem_filter.mp hx).2 i hi]
  · intro x _
    rw [insertAt_self]

end SiteMatrix
end TapLinear

namespace TapLinearFull
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def linTot (f g : F) (t : NewD R F → Nat) (j : Fin (t extra+1)) : OldD R F → Nat :=
  Sum.elim (fun r => t (Sum.inl r))
    (Function.update (Function.update (fun f => t (Sum.inr (Sum.inl f))) f
        (t (Sum.inr (Sum.inl f))+(t extra-j.val))) g (t (Sum.inr (Sum.inl g))+j.val))

theorem linTot_bound (f g : F) (t : NewD R F → Nat) (j : Fin (t extra+1)) (C N : Nat)
    (h : ∀ d, t d ≤ C*N) : ∀ d, linTot f g t j d ≤ (2*C)*N := by
  intro d
  rw [Nat.mul_assoc]
  cases d with
  | inl r =>
    have := h (Sum.inl r)
    simp [linTot]
    omega
  | inr e =>
    by_cases hg : e=g
    · subst e
      simp [linTot]
      have he := h (Sum.inr (Sum.inl g))
      have hx := h extra
      have hj := j.isLt
      omega
    · by_cases hf : e=f
      · subst e
        simp [linTot,hg]
        have he := h (Sum.inr (Sum.inl f))
        have hx := h extra
        omega
      · simp [linTot,hg,hf]
        have he := h (Sum.inr (Sum.inl e))
        omega

theorem linTot_score (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (hp : D.pair f = D.pair g)
    (c b : K) (t : NewD R F → Nat) (j : Fin (t extra+1)) (k : M →₀ Nat) :
    (D.append (D.pair f) (linearSignal D f g c b)).score t k = D.score (linTot f g t j) k := by
  have ht : t = Sum.elim (fun r => t (Sum.inl r))
      (Sum.elim (fun f => t (Sum.inr (Sum.inl f))) (fun _ => t extra)) := by
    funext x
    rcases x with x|x
    · rfl
    · rcases x with x|x
      · rfl
      · cases x; rfl
  exact (congrArg (fun d => (D.append (D.pair f) (linearSignal D f g c b)).score d k) ht).trans
    (score_linear D f g hfg hp c b _ _ _ _ (Nat.le_of_lt_succ j.isLt) k)

-- An actual sector split determines the source totals, independent of the sector
-- coordinate. For each nonzero matrix row the per-copy j lies in a finite fibre
-- whose total is the fixed source total.
theorem source_total_exact {N : Nat} (f g : F) (hfg : f ≠ g)
    (d : Fin N → F → Nat) (e : Fin N → R → Nat) (n : Fin N → Nat)
    (j : Choice n) (t : NewD R F → Nat)
    (hd : ∀ f, ∑ i, d i f = t (Sum.inr (Sum.inl f)))
    (he : ∀ r, ∑ i, e i r = t (Sum.inl r))
    (hn : ∑ i, n i = t extra) :
    let j' : Fin (t extra+1) := Fin.cast (congrArg (·+1) hn) (splitTotal j)
    ∀ v : OldD R F,
      ∑ i, Sum.elim (e i) (shifted f g d n j i) v = linTot f g t j' v := by
  dsimp only
  intro v
  cases v with
  | inl r => exact he r
  | inr v =>
    by_cases hvg : v=g
    · subst v
      simp only [Sum.elim_inr, shifted, Function.update_self, linTot, Fin.val_cast]
      rw [sourceRight_total,hd]
    · by_cases hvf : v=f
      · subst v
        simp only [Sum.elim_inr, shifted, Function.update_of_ne hfg, Function.update_self, linTot, Fin.val_cast]
        rw [sourceLeft_total,hd]; omega
      · simp only [Sum.elim_inr,shifted,Function.update_of_ne hvg,Function.update_of_ne hvf,linTot]
        exact hd v
end TapLinearFull

namespace TapLinearFull
open Sect SectCompD SectCompB Filter
open scoped BigOperators Topology
universe u
variable {K : Type u} [Field K] {J Ds Ms Dt Mt : Type} [Fintype J]

-- Exact comparison with a finite sum of matrices. Unlike Decomp,
-- the cardinal estimate is only required for admissible sequences;
-- zero source terms are allowed because selection comes from nonzero images.
theorem comparison_filtered (Q : Sect.QType K) (place : J → Sect.Point)
    (As : ℕ → Idx Ds Ms → Tensor J K) (At : ℕ → Idx Dt Mt → Tensor J K)
    (us : Idx Ds Ms → ℝ) (ut : Idx Dt Mt → ℝ)
    (hQ : QProps Q) (hOps : QOps Q) (hinj : Function.Injective place)
    (center : J) (hc : place center = (0,0))
    (ct : ℕ → Idx Dt Mt → ℕ)
    (src : (N : ℕ) → (a : Idx Dt Mt) → Fin (ct N a) → Idx Ds Ms)
    (H : (N : ℕ) → (a : Idx Dt Mt) → (l : Fin (ct N a)) → LocalMaps J (As N (src N a l)) (At N a))
    (hSum : ∀ N a y, (At N a).2 y = ∑ l, image (As N (src N a l)) (At N a) (H N a l) y)
    (hInt : ∀ (p : ℕ) (v : AbsoluteValue K ℝ) (param : ℝ), Nat.Prime p → 0 < param → IsNonarchimedean v →
      (∀ r : ℚ, v (r : K) = (padicNorm p r : ℝ)) →
      ∀ N a l, integralMaps J v (As N (src N a l)) (At N a) (H N a l))
    (hscore : ∀ N a l, ut a ≤ us (src N a l))
    (hcount : ∀ n a, Admissible At n a →
      Tendsto (fun i => Real.log (ct (n i) (a i))/(n i : ℝ)) atTop (𝓝 0))
    (hbd : ∀ n a, Admissible At n a →
      ∃ C : ℕ, (∀ i l d, (src (n i) (a i) l).1 d ≤ C*n i) ∧
        (∀ i l m, (src (n i) (a i) l).2 m ≤ C*n i)) :
    pressure Q place At ut ≤ pressure Q place As us := by
  classical
  letI : Nonempty J := ⟨center⟩
  have hw := SectCompA.width_nonneg place center hc
  have hle : pressure Q place At ut ≤ pressure Q place As us + (0:ℝ) := by
    apply SectCompD.comparison Q place As At us ut hQ 0 (width J place)
    intro n a ha
    have hselect : ∀ i, ∃ l : Fin (ct (n i) (a i)),
        nonzeroImage (As (n i) (src (n i) (a i) l)) (At (n i) (a i)) (H (n i) (a i) l) ∧
        Q J place (At (n i) (a i)) ≤
        Q J place (imageTensor (As (n i) (src (n i) (a i) l)) (At (n i) (a i)) (H (n i) (a i) l)) +
          (↑(width J place * Real.log (ct (n i) (a i) : ℝ)) : EReal) := by
      intro i
      let T := At (n i) (a i)
      let f := fun l => image (As (n i) (src (n i) (a i) l)) T (H (n i) (a i) l)
      have he : T = SectCompC.ct T.1 (∑ l,f l) := by
        change (⟨T.1,T.2⟩ : Tensor J K) = ⟨T.1,∑ l,f l⟩
        apply congrArg (Sigma.mk T.1)
        funext y
        simpa only [Finset.sum_apply] using hSum (n i) (a i) y
      have hnz : nonzero J (SectCompC.ct T.1 (∑ l,f l)) := he ▸ ha.2.2.1 i
      obtain ⟨l,hn,hq⟩ := SectCompC.finite_fold Q place T.1 hQ hinj hw
        (fun f g => SectCompA.fold_mono Q hOps place hinj center T.1 f g) _ f hnz
      refine ⟨l,hn,?_⟩
      calc
        Q J place (At (n i) (a i)) = Q J place (SectCompC.ct T.1 (∑ l,f l)) := congrArg (Q J place) he
        _ ≤ _ := hq
    choose l hln hl using hselect
    let b := fun i => src (n i) (a i) (l i)
    have hnz (i : ℕ) : nonzero J (As (n i) (b i)) := by
      obtain ⟨y,hy⟩ := hln i
      by_contra hh
      push_neg at hh
      apply hy
      unfold image
      apply Finset.sum_eq_zero
      intro x _
      rw [hh x,zero_mul]
    obtain ⟨C,hC1,hC2⟩ := hbd n a ha
    have hb : Admissible As n b := ⟨ha.1,ha.2.1,hnz,C,fun i d => hC1 i (l i) d,fun i m => hC2 i (l i) m⟩
    refine ⟨b,fun i=>ct (n i) (a i),fun _=>0,hb,tendsto_const_nhds,hcount n a ha,?_⟩
    intro i
    let T := At (n i) (a i)
    let U := As (n i) (b i)
    let V := imageTensor U T (H (n i) (a i) (l i))
    have hi : Q J place V ≤ Q J place U := by
      have htake := image_takesTo U T (H (n i) (a i) (l i))
      rcases hOps with hg|⟨p,v,param,hp,hparam,hv,hr,hlocal⟩
      · exact (hg J place).1 hinj U V _ htake
      · exact (hlocal J place).1 hinj U V _ (hInt p v param hp hparam hv hr _ _ _) htake
    have ht := SectRestriction.Q_ne_top_bot hQ place T (ha.2.2.1 i)
    have hu := SectRestriction.Q_ne_top_bot hQ place U (hb.2.2.1 i)
    have hv := SectRestriction.Q_ne_top_bot hQ place V (hln i)
    have ht' := EReal.coe_toReal ht.1 ht.2
    have hu' := EReal.coe_toReal hu.1 hu.2
    have hv' := EReal.coe_toReal hv.1 hv.2
    have hq' : Q J place T ≤ Q J place V + ((width J place * Real.log (ct (n i) (a i) : ℝ) : ℝ):EReal) := hl i
    rw [← ht',← hv',← EReal.coe_add,EReal.coe_le_coe_iff] at hq'
    rw [← hv',← hu',EReal.coe_le_coe_iff] at hi
    change Q J place T + (ut (a i) : EReal) ≤ Q J place U +
      ((us (b i)+(n i:ℝ)*0-(n i:ℝ)*0+width J place*Real.log (ct (n i) (a i):ℝ):ℝ):EReal)
    rw [← ht',← hu',← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff]
    linarith [hscore (n i) (a i) (l i)]
  simpa using hle
end TapLinearFull

namespace TapLinearFull
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

-- Decoded original coordinate and shifted degree values at the exact new sector.
def newDecoded (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y : ∀ s : L, Fin ((regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t 0)).1 s))
    (j : NewLeg J R F) :
    Index Sum.inr (D.append (D.pair f) (linearSignal D f g c b)).dim' N t j :=
  localIndex (D.append (D.pair f) (linearSignal D f g c b)) N t q (q j) (y (q j)) ⟨j,rfl⟩

def newDegree (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y : ∀ s : L, Fin ((regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t 0)).1 s))
    (d : NewD R F) : Degree N (t d) :=
  (newDecoded D f g c b N t q y (Sum.inr d)).2 ⟨d,rfl⟩

theorem newDegree_total (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y : ∀ s : L, Fin ((regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t 0)).1 s))
    (d : NewD R F) :
    ∑ i, ((newDegree D f g c b N t q y d).val i).val = t d :=
  (newDegree D f g c b N t q y d).property

-- Whole regrouped target array coefficient expands as weighted actual old
-- coefficients at unchanged base labels and rows. This is before encoding
-- the dependent source degree arrays into a local input coordinate.
theorem regrouped_linear_expansion (D : TapData J R M F K) (f g : F) (hfg : f ≠ g)
    (c b : K) (N : Nat) (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (k : M →₀ Nat)
    (y : ∀ s : L, Fin ((regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t k)).1 s)) :
    let E := D.append (D.pair f) (linearSignal D f g c b)
    let C := newDecoded D f g c b N t q y
    let deg (d : NewD R F) (i : Fin N) := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val i).val
    let n := deg extra
    let d (i : Fin N) (f : F) := deg (Sum.inr (Sum.inl f)) i
    let e (i : Fin N) (r : R) := deg (Sum.inl r) i
    let compat (i : Fin N) := ∀ v : J, (C (Sum.inl v)).1 i = D.labels ((C (Sum.inl D.center)).1 i) v
    (regroup _ L q (E.sector N t k)).2 y =
      ∑ j : Choice n,
        MvPowerSeries.coeff k (∏ i, @ite _ (compat i) (Classical.propDecidable _) (decodedCoeff D ((C (Sum.inl D.center)).1 i)
           (shifted f g d n j i) (e i)) 0) * splitCoeff n j c b := by
  classical
  dsimp only
  rw [regrouped_coeff]
  let C := newDecoded D f g c b N t q y
  let deg (d : NewD R F) (i : Fin N) := (((C (Sum.inr d)).2 ⟨d,rfl⟩).val i).val
  let n := deg extra
  let d (i : Fin N) (f : F) := deg (Sum.inr (Sum.inl f)) i
  let e (i : Fin N) (r : R) := deg (Sum.inl r) i
  let compat (i : Fin N) := ∀ v : J, (C (Sum.inl v)).1 i = D.labels ((C (Sum.inl D.center)).1 i) v
  by_cases hc : ∀ i, compat i
  · have hcoeff (i : Fin N) :
      (D.append (D.pair f) (linearSignal D f g c b)).coefficient (fun j => (C j).1 i) (fun d => deg d i) =
        decodedCoeff (D.append (D.pair f) (linearSignal D f g c b)) ((C (Sum.inl D.center)).1 i)
           (Sum.elim (d i) (fun _ => n i)) (e i) := by
      change (@ite _ (compat i) (Classical.propDecidable _)
        (decodedCoeff (D.append (D.pair f) (linearSignal D f g c b)) ((C (Sum.inl D.center)).1 i)
          (fun f => deg (Sum.inr f) i) (e i)) 0) = _
      rw [if_pos (hc i)]
      congr 1
      funext j
      cases j with
      | inl f => rfl
      | inr u => cases u; rfl
    change MvPowerSeries.coeff k (∏ i, (D.append (D.pair f) (linearSignal D f g c b)).coefficient
        (fun j => (C j).1 i) (fun d=>deg d i)) = _
    refine (congrArg (MvPowerSeries.coeff k) (Finset.prod_congr rfl (fun i _ => hcoeff i))).trans ?_
    refine (marker_linear D f g hfg c b _ d e n k).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply congrArg (MvPowerSeries.coeff k)
    apply Finset.prod_congr rfl
    intro i _
    exact (if_pos (hc i)).symm
  · push_neg at hc
    obtain ⟨i,hi⟩ := hc
    change MvPowerSeries.coeff k (∏ j, (D.append (D.pair f) (linearSignal D f g c b)).coefficient
        (fun v => (C v).1 j) (fun d=>deg d j)) = _
    have hprod : (∏ j, (D.append (D.pair f) (linearSignal D f g c b)).coefficient
        (fun v => (C v).1 j) (fun d=>deg d j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change (@ite _ (compat i) (Classical.propDecidable _) _ 0) = 0
      exact if_neg hi
    rw [hprod,map_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [show (∏ i, @ite _ (compat i) (Classical.propDecidable _) (decodedCoeff D ((C (Sum.inl D.center)).1 i)
           (shifted f g d n j i) (e i)) 0) = 0 by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi, map_zero,zero_mul]
end TapLinearFull

namespace TapLinearFull
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

-- Encode exact prescribed base labels and all degree arrays in the old sector.
-- The proof of total consistency is supplied by source_total_exact.
def encodeOld (D : TapData J R M F K) (N : ℕ) (t : OldD R F → ℕ)
    (x : ∀ j : OldLeg J R F, Fin N → Fin (D.dim' j))
    (d : Fin N → OldD R F → ℕ) (hd : ∀ v, ∑ i, d i v = t v)
    (p : OldLeg J R F → L) :
    ∀ s : L, Fin ((regroup _ L p (D.sector N t 0)).1 s) :=
  fun s => blockEquiv _ L p (D.sector N t 0) s (fun j =>
    enc Sum.inr D.dim' N t j.val
      ⟨x j.val, fun v => degreeCast (hd v.val) (mkDegree (fun i => d i v.val))⟩)

theorem encodeOld_decode (D : TapData J R M F K) (N : ℕ) (t : OldD R F → ℕ)
    (x : ∀ j : OldLeg J R F, Fin N → Fin (D.dim' j))
    (d : Fin N → OldD R F → ℕ) (hd : ∀ v, ∑ i, d i v = t v)
    (p : OldLeg J R F → L) (s : L) (j : {j : OldLeg J R F // p j=s}) :
    localIndex D N t p s (encodeOld D N t x d hd p s) j =
      ⟨x j.val, fun v => degreeCast (hd v.val) (mkDegree (fun i => d i v.val))⟩ := by
  let E := blockEquiv (OldLeg J R F) L p (D.sector N t 0) s
  let z0 : Block (OldLeg J R F) L p (D.sector N t 0) s := fun j =>
    enc Sum.inr D.dim' N t j.val ⟨x j.val,fun v => degreeCast (hd v.val) (mkDegree (fun i=>d i v.val))⟩
  change (enc Sum.inr D.dim' N t j.val).symm ((E.symm (E z0)) j) = _
  rw [E.symm_apply_apply]
  change (enc Sum.inr D.dim' N t j.val).symm ((enc Sum.inr D.dim' N t j.val) _) = _
  exact Equiv.symm_apply_apply _ _

theorem encodeOld_coeff (D : TapData J R M F K) (N : ℕ) (t : OldD R F → ℕ)
    (x : ∀ j : OldLeg J R F, Fin N → Fin (D.dim' j))
    (d : Fin N → OldD R F → ℕ) (hd : ∀ v, ∑ i, d i v = t v)
    (p : OldLeg J R F → L) (k : M →₀ ℕ) :
    (regroup _ L p (D.sector N t k)).2 (encodeOld D N t x d hd p) =
      MvPowerSeries.coeff k (∏ i, D.coefficient (fun j => x j i) (d i)) := by
  refine (regrouped_coeff D N t k p (encodeOld D N t x d hd p)).trans ?_
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  · funext j
    rw [encodeOld_decode]
  · funext v
    rw [encodeOld_decode,degreeCast_val]
    rfl
end TapLinearFull

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem split_exists {N : Nat} (n : Fin N → Nat) (t : Nat) (ht : t ≤ ∑ i, n i) :
    ∃ j : Choice n, (splitTotal j).val = t := by
  induction N generalizing t with
  | zero =>
    have h : t=0 := by simpa using ht
    exact ⟨fun i => Fin.elim0 i, by simp [splitTotal,h]⟩
  | succ N ih =>
    let a := min t (n 0)
    have ha : a ≤ n 0 := min_le_right _ _
    have hat : a ≤ t := min_le_left _ _
    have htail : t-a ≤ ∑ i : Fin N, n i.succ := by
      rw [Fin.sum_univ_succ] at ht
      dsimp [a]
      omega
    obtain ⟨j,hj⟩ := ih (fun i : Fin N => n i.succ) (t-a) htail
    let z : Choice n := Fin.cases ⟨a,Nat.lt_succ_of_le ha⟩ j
    refine ⟨z,?_⟩
    change (∑ i, (z i).val) = t
    rw [Fin.sum_univ_succ]
    have h0 : (z 0).val = a := rfl
    rw [h0]
    have hs : (∑ i : Fin N, (z i.succ).val) = (splitTotal j).val := rfl
    rw [hs,hj]
    omega

section Bind
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
variable (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
variable (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
abbrev E := D.append (D.pair f) (linearSignal D f g c b)
abbrev Out (s : L) := Fin ((regroup _ L q ((E D f g c b).sector N t 0)).1 s)
abbrev In (j : Fin (t extra+1)) (s : L) := Fin ((regroup _ L p (D.sector N (linTot f g t j) 0)).1 s)
abbrev nOf (y : ∀ s, Out D f g c b N t q s) (i : Fin N) : Nat :=
    ((newDegree D f g c b N t q y extra).val i).val
abbrev dOf (y : ∀ s, Out D f g c b N t q s) (i : Fin N) (v : F) : Nat :=
    ((newDegree D f g c b N t q y (Sum.inr (Sum.inl v))).val i).val
abbrev eOf (y : ∀ s, Out D f g c b N t q s) (i : Fin N) (v : R) : Nat :=
    ((newDegree D f g c b N t q y (Sum.inl v)).val i).val

def splitIndex (y : ∀ s, Out D f g c b N t q s) (j : Choice (nOf D f g c b N t q y)) :
    Fin (t extra+1) :=
  Fin.cast (congrArg (·+1) (newDegree_total D f g c b N t q y extra)) (splitTotal j)

theorem splitIndex_exists (y : ∀ s, Out D f g c b N t q s) (j : Fin (t extra+1)) :
    ∃ z : Choice (nOf D f g c b N t q y), splitIndex D f g c b N t q y z = j := by
  obtain ⟨z,hz⟩ := split_exists (nOf D f g c b N t q y) j.val
    (by rw [newDegree_total]; exact Nat.le_of_lt_succ j.isLt)
  exact ⟨z,Fin.ext hz⟩

def oldLabels (y : ∀ s, Out D f g c b N t q s) (j : OldLeg J R F) (i : Fin N) : Fin (D.dim' j) :=
  Fin.cast (by cases j <;> rfl) ((newDecoded D f g c b N t q y (ll j)).1 i)

abbrev oldDegrees (y : ∀ s, Out D f g c b N t q s) (j : Choice (nOf D f g c b N t q y))
    (i : Fin N) : OldD R F → Nat :=
  Sum.elim (eOf D f g c b N t q y i) (shifted f g (dOf D f g c b N t q y) (nOf D f g c b N t q y) j i)

include hfg in
set_option maxHeartbeats 1000000 in
theorem oldDegrees_total (y : ∀ s, Out D f g c b N t q s)
    (j : Choice (nOf D f g c b N t q y)) (v : OldD R F) :
    ∑ i, oldDegrees D f g c b N t q y j i v =
      linTot f g t (splitIndex D f g c b N t q y j) v := by
  have hd (v : F) : ∑ i : Fin N, dOf D f g c b N t q y i v = t (Sum.inr (Sum.inl v)) :=
    newDegree_total D f g c b N t q y (Sum.inr (Sum.inl v))
  have he (v : R) : ∑ i : Fin N, eOf D f g c b N t q y i v = t (Sum.inl v) :=
    newDegree_total D f g c b N t q y (Sum.inl v)
  have hn : ∑ i : Fin N, nOf D f g c b N t q y i = t extra :=
    newDegree_total D f g c b N t q y extra
  exact source_total_exact f g hfg (dOf D f g c b N t q y) (eOf D f g c b N t q y)
    (nOf D f g c b N t q y) j t hd he hn v


include hfg in
def sourceCoord (y : ∀ s, Out D f g c b N t q s)
    (j : Choice (nOf D f g c b N t q y)) (a : Fin (t extra+1))
    (hj : splitIndex D f g c b N t q y j = a) : ∀ s, In (L:=L) D f g N t p a s :=
  encodeOld D N (linTot f g t a) (oldLabels D f g c b N t q y)
    (oldDegrees D f g c b N t q y j)
    (fun v => (oldDegrees_total D f g hfg c b N t q y j v).trans (congrArg (fun z => linTot f g t z v) hj)) p

end Bind
end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem newDecoded_local (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y y' : ∀ s, Out D f g c b N t q s) (s : L) (hy : y s = y' s)
    (j : NewLeg J R F) (hj : q j = s) :
    newDecoded D f g c b N t q y j = newDecoded D f g c b N t q y' j := by
  unfold newDecoded
  have hh : y (q j) = y' (q j) := hj.symm ▸ hy
  exact congrArg (fun z => localIndex (D.append (D.pair f) (linearSignal D f g c b)) N t q (q j) z ⟨j,rfl⟩) hh

theorem oldSource_local (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j)
    (hsf : p (Sum.inr (Sum.inr f)) = q (Sum.inr extra))
    (hsg : p (Sum.inr (Sum.inr g)) = q (Sum.inr extra))
    (s : L) (y y' : ∀ s, Out D f g c b N t q s) (hy : y s = y' s)
    (j : Choice (nOf D f g c b N t q y)) (j' : Choice (nOf D f g c b N t q y'))
    (a : Fin (t extra+1)) (hj : splitIndex D f g c b N t q y j = a)
    (hj' : splitIndex D f g c b N t q y' j' = a)
    (hc : s = q (Sum.inr extra) → ∀ i, (j i).val = (j' i).val) :
    sourceCoord D f g hfg c b N t p q y j a hj s = sourceCoord D f g hfg c b N t p q y' j' a hj' s := by
  let T := D.sector N (linTot f g t a) 0
  let E := blockEquiv (OldLeg J R F) L p T s
  apply E.symm.injective
  funext v
  have hlabel : oldLabels D f g c b N t q y v.val = oldLabels D f g c b N t q y' v.val := by
    funext i
    unfold oldLabels
    rw [newDecoded_local D f g c b N t q y y' s hy (ll v.val) ((hp _).trans v.property)]
  have hdeg (d : {d : OldD R F // Sum.inr d = v.val}) (i : Fin N) :
      oldDegrees D f g c b N t q y j i d.val = oldDegrees D f g c b N t q y' j' i d.val := by
    have hv : p (Sum.inr d.val) = s := (congrArg p d.property).trans v.property
    have hq' : q (Sum.inr (ld d.val)) = s := (hp (Sum.inr d.val)).trans hv
    have hval : newDegree D f g c b N t q y (ld d.val) =
        newDegree D f g c b N t q y' (ld d.val) := by
      unfold newDegree
      rw [newDecoded_local D f g c b N t q y y' s hy _ hq']
    obtain ⟨d,hd⟩ := d
    cases d with
    | inl r =>
      exact congrArg (fun z : Degree N (t (ld (Sum.inl r))) => (z.val i).val) hval
    | inr v =>
      have hh : dOf D f g c b N t q y i v = dOf D f g c b N t q y' i v :=
        congrArg (fun z : Degree N (t (ld (Sum.inr v))) => (z.val i).val) hval
      by_cases hg : v=g
      · subst v
        have he : s = q (Sum.inr extra) := hv.symm.trans hsg
        simp [oldDegrees,shifted,sourceRight,hh,hc he i]
      · by_cases hf : v=f
        · subst v
          have he : s = q (Sum.inr extra) := hv.symm.trans hsf
          have hn : nOf D f g c b N t q y i = nOf D f g c b N t q y' i := by
            exact congrArg (fun z : Degree N (t extra) => (z.val i).val)
              (by unfold newDegree; rw [newDecoded_local D f g c b N t q y y' s hy _ he.symm])
          simp [oldDegrees,shifted,sourceLeft,hh,hg,hn,hc he i]
        · simp [oldDegrees,shifted,hg,hf,hh]
  let z0 : Block (OldLeg J R F) L p T s := fun j0 =>
    enc Sum.inr D.dim' N (linTot f g t a) j0.val
      ⟨oldLabels D f g c b N t q y j0.val, fun v =>
        degreeCast ((oldDegrees_total D f g hfg c b N t q y j v.val).trans
          (congrArg (fun z => linTot f g t z v.val) hj)) (mkDegree (fun i => oldDegrees D f g c b N t q y j i v.val))⟩
  let z1 : Block (OldLeg J R F) L p T s := fun j0 =>
    enc Sum.inr D.dim' N (linTot f g t a) j0.val
      ⟨oldLabels D f g c b N t q y' j0.val, fun v =>
        degreeCast ((oldDegrees_total D f g hfg c b N t q y' j' v.val).trans
          (congrArg (fun z => linTot f g t z v.val) hj')) (mkDegree (fun i => oldDegrees D f g c b N t q y' j' i v.val))⟩
  change (E.symm (E z0)) v = (E.symm (E z1)) v
  rw [E.symm_apply_apply,E.symm_apply_apply]
  change enc Sum.inr D.dim' N (linTot f g t a) v.val _ = enc Sum.inr D.dim' N (linTot f g t a) v.val _
  apply congrArg (fun z : Index Sum.inr D.dim' N (linTot f g t a) v.val => enc Sum.inr D.dim' N (linTot f g t a) v.val z)
  apply Prod.ext
  · exact hlabel
  · funext d
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp only [degreeCast_val]
    exact hdeg d i
end TapBinaryBind

namespace TapBinaryBind
open Sect TapLinear
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def accumulate {X C : Type} [Fintype C] (opt : C → Option X) (w : C → K) (x : X) : K :=
  ∑ j, if opt j = some x then w j else 0

theorem accumulate_integral {X C : Type} [Fintype C] (v : AbsoluteValue K Real)
    (hv : IsNonarchimedean v) (opt : C → Option X) (w : C → K)
    (hw : ∀ j, v (w j) ≤ 1) (x : X) : v (accumulate opt w x) ≤ 1 := by
  classical
  unfold accumulate
  generalize (Finset.univ : Finset C) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hv _ _).trans (max_le (by split <;> simp [hw]) ih)

theorem accumulate_contract {X C : Type} [Fintype X] [Fintype C]
    (opt : C → Option X) (w : C → K) (T : X → K) :
    (∑ x, T x * accumulate opt w x) =
      ∑ j, match opt j with | none => 0 | some x => T x * w j := by
  classical
  unfold accumulate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases he : opt j with
  | none => simp [he]
  | some x =>
    rw [Finset.sum_eq_single x]
    · simp [he]
    · intro y _ hy; simp [he,Ne.symm hy]
    · simp

theorem oneSite_accumulate {I : Type} [Fintype I] (s : I) (A B : I → Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (e : ∀ i, i ≠ s → B i → A i)
    (C : B s → Type) [∀ y, Fintype (C y)]
    (opt : ∀ y, C y → Option (A s)) (w : ∀ y, C y → K)
    (T : (∀ i, A i) → K) (y : ∀ i, B i) :
    ∑ x, T x * ∏ i, oneSiteMap s A B e (fun y => accumulate (opt y) (w y)) i (y i) (x i) =
      ∑ j : C (y s), match opt (y s) j with
        | none => 0
        | some x => T (insertAt s A B e y x) * w (y s) j := by
  rw [oneSiteMap_action]
  convert accumulate_contract (opt (y s)) (w (y s)) (fun x => T (insertAt s A B e y x)) using 1 <;> try rfl
  all_goals exact Fintype.sum_equiv (Equiv.refl _) _ _ (by intro x; simp only [Equiv.refl_apply]; cases opt (y s) x <;> rfl)
end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem sourceCoord_coeff (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (y : ∀ s, Out D f g c b N t q s) (j : Choice (nOf D f g c b N t q y))
    (a : Fin (t extra+1)) (hj : splitIndex D f g c b N t q y j = a) (k : M →₀ Nat) :
    (regroup _ L p (D.sector N (linTot f g t a) k)).2
        (sourceCoord D f g hfg c b N t p q y j a hj) =
      MvPowerSeries.coeff k (∏ i,
        @ite _ (∀ v : J, (newDecoded D f g c b N t q y (Sum.inl v)).1 i =
          D.labels ((newDecoded D f g c b N t q y (Sum.inl D.center)).1 i) v)
          (Classical.propDecidable _)
          (decodedCoeff D ((newDecoded D f g c b N t q y (Sum.inl D.center)).1 i)
             (shifted f g (dOf D f g c b N t q y) (nOf D f g c b N t q y) j i)
             (eOf D f g c b N t q y i)) 0) := by
  unfold sourceCoord
  rw [encodeOld_coeff]
  apply congrArg (MvPowerSeries.coeff k)
  apply Finset.prod_congr rfl
  intro i _
  rfl

def choiceCast {N : Nat} {n m : Fin N → Nat} (h : n = m) : Choice n ≃ Choice m :=
  Equiv.cast (congrArg Choice h)
@[simp] theorem choiceCast_val {N : Nat} {n m : Fin N → Nat} (h : n = m)
    (j : Choice n) (i : Fin N) : ((choiceCast h j) i).val = (j i).val := by subst m; rfl

theorem nOf_local (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y y' : ∀ s, Out D f g c b N t q s) (hy : y (q (Sum.inr extra)) = y' (q (Sum.inr extra))) :
    nOf D f g c b N t q y = nOf D f g c b N t q y' := by
  funext i
  have h : newDegree D f g c b N t q y extra = newDegree D f g c b N t q y' extra := by
    unfold newDegree
    rw [newDecoded_local D f g c b N t q y y' _ hy _ rfl]
  exact congrArg (fun z : Degree N (t extra) => (z.val i).val) h

theorem choiceCast_splitIndex (D : TapData J R M F K) (f g : F) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (q : NewLeg J R F → L)
    (y y' : ∀ s, Out D f g c b N t q s)
    (h : nOf D f g c b N t q y = nOf D f g c b N t q y')
    (j : Choice (nOf D f g c b N t q y)) :
    splitIndex D f g c b N t q y' (choiceCast h j) = splitIndex D f g c b N t q y j := by
  apply Fin.ext
  change (∑ i, ((choiceCast h j) i).val) = ∑ i, (j i).val
  simp only [choiceCast_val]

theorem choiceCast_coeff {N : Nat} {n m : Fin N → Nat} (h : n=m)
    (j : Choice n) (c b : K) : splitCoeff m (choiceCast h j) c b = splitCoeff n j c b := by
  subst m
  rfl

end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def filteredValue (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (y : ∀ s, Out D f g c b N t q s) (a : Fin (t extra+1)) (k : M →₀ Nat) : K :=
  ∑ j : Choice (nOf D f g c b N t q y), if hj : splitIndex D f g c b N t q y j = a then
    (regroup _ L p (D.sector N (linTot f g t a) k)).2 (sourceCoord D f g hfg c b N t p q y j a hj) *
      splitCoeff (nOf D f g c b N t q y) j c b else 0

theorem filtered_sum (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (y : ∀ s, Out D f g c b N t q s) (k : M →₀ Nat) :
    (regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t k)).2 y =
      ∑ a : Fin (t extra+1), filteredValue D f g hfg c b N t p q y a k := by
  classical
  rw [regrouped_linear_expansion D f g hfg c b N t q k y]
  unfold filteredValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  symm
  rw [Finset.sum_eq_single (splitIndex D f g c b N t q y j)]
  · rw [dif_pos rfl]
    exact congrArg (fun z => z * splitCoeff (nOf D f g c b N t q y) j c b)
      (sourceCoord_coeff D f g hfg c b N t p q y j _ rfl k)
  · intro a _ ha
    rw [dif_neg (Ne.symm ha)]
  · simp

end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull SectCompB
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

set_option maxHeartbeats 1800000 in
theorem binary_local_matrix (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (c b : K) (N : Nat)
    (t : NewD R F → Nat) (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j)
    (hsf : p (Sum.inr (Sum.inr f)) = q (Sum.inr extra))
    (hsg : p (Sum.inr (Sum.inr g)) = q (Sum.inr extra))
    (a : Fin (t extra+1)) (k : M →₀ Nat) :
    let T := regroup _ L p (D.sector N (linTot f g t a) k)
    let U := regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t k)
    ∃ H : LocalMaps L T U,
      (∀ y, image T U H y = filteredValue D f g hfg c b N t p q y a k) ∧
      ∀ (v : AbsoluteValue K Real), IsNonarchimedean v → v c ≤ 1 → v b ≤ 1 → integralMaps L v T U H := by
  classical
  dsimp only
  let T := regroup _ L p (D.sector N (linTot f g t a) k)
  let U := regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N t k)
  let X := In D f g N t p a
  let Y := Out D f g c b N t q
  let s := q (Sum.inr (extra : NewD R F))
  by_cases hn : Nonempty (∀ i, Y i)
  · let y₀ := Classical.choice hn
    let fill (i : L) (z : Y i) : ∀ i, Y i := Function.update y₀ i z
    let C (z : Y s) := Choice (nOf D f g c b N t q (fill s z))
    letI (z : Y s) : Fintype (C z) := inferInstanceAs (Fintype (Choice (nOf D f g c b N t q (fill s z))))
    let e (i : L) (_ : i ≠ s) (z : Y i) : X i :=
      let y := fill i z
      let j := Classical.choose (splitIndex_exists D f g c b N t q y a)
      sourceCoord D f g hfg c b N t p q y j a (Classical.choose_spec (splitIndex_exists D f g c b N t q y a)) i
    let opt (z : Y s) (j : C z) : Option (X s) :=
      if hj : splitIndex D f g c b N t q (fill s z) j = a then
        some (sourceCoord D f g hfg c b N t p q (fill s z) j a hj s)
      else none
    let w (z : Y s) (j : C z) : K := splitCoeff (nOf D f g c b N t q (fill s z)) j c b
    let H : LocalMaps L T U := oneSiteMap s X Y e (fun y => accumulate (opt y) (w y))
    refine ⟨H,?_,?_⟩
    · intro y
      change (∀ i, Y i) at y
      change (∑ x : ∀ j, X j, T.2 x * ∏ i, H i (y i) (x i)) = _
      rw [show (∑ x : ∀ j, X j, T.2 x * ∏ i, H i (y i) (x i)) =
        ∑ j : C (y s), match opt (y s) j with
          | none => 0
          | some x => T.2 (insertAt s X Y e y x) * w (y s) j by
            unfold H
            convert oneSite_accumulate s X Y e C opt w T.2 y using 1 <;> try rfl
            all_goals exact Fintype.sum_equiv (Equiv.refl _) _ _ (by intro x; simp only [Equiv.refl_apply]; cases opt (y s) x <;> rfl)]
      let z := fill s (y s)
      have hy : z s = y s := Function.update_self _ _ _
      have hN := nOf_local D f g c b N t q z y hy
      let equiv : C (y s) ≃ Choice (nOf D f g c b N t q y) := choiceCast hN
      unfold filteredValue
      apply Fintype.sum_equiv equiv
      intro j
      have hi : splitIndex D f g c b N t q y (equiv j) = splitIndex D f g c b N t q z j :=
        choiceCast_splitIndex D f g c b N t q z y hN j
      have hw : w (y s) j = splitCoeff (nOf D f g c b N t q y) (equiv j) c b :=
        (choiceCast_coeff hN j c b).symm
      by_cases hj : splitIndex D f g c b N t q z j = a
      · have hj' := hi.trans hj
        have hop : opt (y s) j = some (sourceCoord D f g hfg c b N t p q z j a hj s) := by
          unfold opt
          rw [dif_pos hj]
        rw [hop,dif_pos hj',hw]
        dsimp only
        congr 1
        apply congrArg T.2
        funext i
        by_cases hsi : i=s
        · subst i
          rw [insertAt_self s X Y e y _]
          exact oldSource_local D f g hfg c b N t p q hp hsf hsg s z y hy j (equiv j) a hj hj'
            (fun _ i => (choiceCast_val hN j i).symm)
        · rw [insertAt_other s X Y e y _ hsi]
          let z' := fill i (y i)
          let j' := Classical.choose (splitIndex_exists D f g c b N t q z' a)
          have hj'' := Classical.choose_spec (splitIndex_exists D f g c b N t q z' a)
          have hy' : z' i = y i := Function.update_self _ _ _
          exact oldSource_local D f g hfg c b N t p q hp hsf hsg i z' y hy' j' (equiv j) a hj'' hj'
            (fun h => (hsi h).elim)
      · have hj' : splitIndex D f g c b N t q y (equiv j) ≠ a := fun h => hj (hi.symm.trans h)
        have hop : opt (y s) j = none := by unfold opt; rw [dif_neg hj]
        rw [hop,dif_neg hj']
    · intro v hv hc hb
      apply oneSiteMap_integral
      intro y x
      apply accumulate_integral v hv
      intro j
      exact splitCoeff_integral v hv _ _ c b hc hb
  · refine ⟨fun _ _ _ => 0, ?_, ?_⟩
    · intro y
      exact (hn ⟨y⟩).elim
    · intro v hv hc hb i y x
      simp
end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull SectCompB SectCompD Filter
open scoped BigOperators Topology
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I
theorem count_vanish (n b : Nat → Nat) (hn : ∀ i, 0 < n i) (hm : StrictMono n)
    (C : Nat) (hb : ∀ i, b i ≤ C*n i) :
    Tendsto (fun i => Real.log ((b i + 1 : Nat) : Real) / (n i : Real)) atTop (𝓝 0) := by
  have hnt : Tendsto (fun i => (n i : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have h1 : Tendsto (fun i => Real.log (n i : Real) / (n i : Real)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnt
  have h2 : Tendsto (fun i => Real.log ((C : Real)+1) / (n i : Real)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnt
  have h3 := h2.add h1
  rw [zero_add] at h3
  apply squeeze_zero (fun i => div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (b i))) (Nat.cast_nonneg _)) _ h3
  intro i
  have hi : (0 : Real) < n i := by exact_mod_cast hn i
  have hC : (0 : Real) < (C : Real)+1 := by positivity
  have hle : ((b i + 1 : Nat) : Real) ≤ ((C : Real)+1)*(n i : Real) := by
    have h := hb i
    have hn1 : 1 ≤ n i := hn i
    exact_mod_cast (show b i+1 ≤ (C+1)*n i by rw [Nat.add_mul,one_mul]; omega)
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hi).mpr
  rw [← Real.log_mul hC.ne' hi.ne']
  exact Real.log_le_log (by positivity) hle

theorem binary_regrouped_pressure (Q : QType K) (hQ : QProps Q) (hOps : QOps Q)
    (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (hpairs : D.pair f = D.pair g) (c b : K)
    (p : OldLeg J R F → L) (q : NewLeg J R F → L)
    (hp : ∀ j, q (ll j) = p j)
    (hsf : p (Sum.inr (Sum.inr f)) = q (Sum.inr extra))
    (hsg : p (Sum.inr (Sum.inr g)) = q (Sum.inr extra))
    (place : L → Sect.Point) (hinj : Function.Injective place) (center : L) (hc : place center = (0,0))
    (hscalar : ∀ (prime : Nat) (v : AbsoluteValue K Real) (param : Real),
       Nat.Prime prime → 0 < param → IsNonarchimedean v →
       (∀ r : Rat, v (r : K) = (padicNorm prime r : Real)) → v c ≤ 1 ∧ v b ≤ 1) :
    let As := fun N (a : Idx (OldD R F) M) => regroup _ L p (D.sector N a.1 a.2)
    let At := fun N (a : Idx (NewD R F) M) => regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N a.1 a.2)
    let us := fun a : Idx (OldD R F) M => D.score a.1 a.2
    let ut := fun a : Idx (NewD R F) M => (D.append (D.pair f) (linearSignal D f g c b)).score a.1 a.2
    SectCompD.pressure Q place At ut ≤ SectCompD.pressure Q place As us := by
  classical
  dsimp only
  let As := fun N (a : Idx (OldD R F) M) => regroup _ L p (D.sector N a.1 a.2)
  let At := fun N (a : Idx (NewD R F) M) => regroup _ L q ((D.append (D.pair f) (linearSignal D f g c b)).sector N a.1 a.2)
  let us := fun a : Idx (OldD R F) M => D.score a.1 a.2
  let ut := fun a : Idx (NewD R F) M => (D.append (D.pair f) (linearSignal D f g c b)).score a.1 a.2
  let ct (N : Nat) (a : Idx (NewD R F) M) := a.1 extra + 1
  let src (N : Nat) (a : Idx (NewD R F) M) (j : Fin (ct N a)) : Idx (OldD R F) M := (linTot f g a.1 j,a.2)
  let H (N : Nat) (a : Idx (NewD R F) M) (j : Fin (ct N a)) :
      LocalMaps L (As N (src N a j)) (At N a) :=
    Classical.choose (binary_local_matrix D f g hfg c b N a.1 p q hp hsf hsg j a.2)
  change SectCompD.pressure Q place At ut ≤ SectCompD.pressure Q place As us
  apply comparison_filtered Q place As At us ut hQ hOps hinj center hc ct src H
  · intro N a y
    have h (j : Fin (ct N a)) : image (As N (src N a j)) (At N a) (H N a j) y =
        filteredValue D f g hfg c b N a.1 p q y j a.2 :=
      (Classical.choose_spec (binary_local_matrix D f g hfg c b N a.1 p q hp hsf hsg j a.2)).1 y
    exact (filtered_sum D f g hfg c b N a.1 p q y a.2).trans
      (Finset.sum_congr rfl (fun j _ => (h j).symm))
  · intro prime v param hprime hparam hv hnorm N a j
    obtain ⟨hcv,hbv⟩ := hscalar prime v param hprime hparam hv hnorm
    exact (Classical.choose_spec (binary_local_matrix D f g hfg c b N a.1 p q hp hsf hsg j a.2)).2 v hv hcv hbv
  · intro N a j
    exact le_of_eq (linTot_score D f g hfg hpairs c b a.1 j a.2)
  · intro n a ha
    obtain ⟨C,hc,_⟩ := ha.2.2.2
    exact count_vanish n (fun i => (a i).1 extra) ha.1 ha.2.1 C (fun i => hc i extra)
  · intro n a ha
    obtain ⟨C,hc,hm⟩ := ha.2.2.2
    refine ⟨2*C,?_,?_⟩
    · intro i j d
      exact linTot_bound f g (a i).1 j C (n i) (hc i) d
    · intro i j m
      exact (hm i m).trans (by rw [Nat.mul_assoc]; omega)
end TapBinaryBind

namespace TapBinaryBind
open Sect TapSectors TapPrimitivePull TapLinear SectBlock SectRestriction TapLinearFull SectCompB SectCompD Filter
open scoped BigOperators Topology
universe u
variable {K : Type u} [Field K]
variable {J R M F L : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F] [Fintype L]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem regroup_pressure (Q : QType K) (hQ : QProps Q) (hr : QRegroup Q)
    {I H D M : Type} [Fintype I] [Fintype H]
    (x : I → Point) (y : H → Point) (p : I → H) (hp : ∀ j, y (p j) = x j)
    (A : Nat → Idx D M → Tensor I K) (u : Idx D M → Real) :
    SectCompD.pressure Q y (fun N a => regroup I H p (A N a)) u =
      SectCompD.pressure Q x A u := by
  have hval (N : Nat) (a : Idx D M) :
      Q H y (regroup I H p (A N a)) = Q I x (A N a) :=
    hr I H x y p hp _
  have hnon (N : Nat) (a : Idx D M) :
      nonzero H (regroup I H p (A N a)) ↔ nonzero I (A N a) := by
    have h1 := (hQ H y).2.1 (regroup I H p (A N a)) |>.1
    have h2 := (hQ I x).2.1 (A N a) |>.1
    rw [hval] at h1
    exact not_iff_not.mp (h1.symm.trans h2)
  have had (n : Nat → Nat) (a : Nat → Idx D M) :
      Admissible (fun N a => regroup I H p (A N a)) n a ↔ Admissible A n a := by
    constructor <;> rintro ⟨hn,hm,hz,hb⟩
    · exact ⟨hn,hm,fun i => (hnon _ _).mp (hz i),hb⟩
    · exact ⟨hn,hm,fun i => (hnon _ _).mpr (hz i),hb⟩
  have hrate (N : Nat) (a : Idx D M) :
      SectCompD.rate Q y (fun N a => regroup I H p (A N a)) u N a =
        SectCompD.rate Q x A u N a := by
    unfold SectCompD.rate
    rw [hval]
  unfold SectCompD.pressure
  apply iSup_congr
  intro n
  apply iSup_congr
  intro a
  simp only [hrate]
  apply le_antisymm
  · apply iSup_le
    intro ha
    exact le_iSup_of_le ((had n a).mp ha) le_rfl
  · apply iSup_le
    intro ha
    exact le_iSup_of_le ((had n a).mpr ha) le_rfl

theorem binary_pressure (Q : QType K) (hQ : QProps Q) (hOps : QOps Q) (hreg : QRegroup Q)
    (D : TapData J R M F K) (f g : F) (hfg : f ≠ g) (hpairs : D.pair f = D.pair g) (c b : K)
    (hcenter : D.place D.center = (0,0))
    (hscalar : ∀ (prime : Nat) (v : AbsoluteValue K Real) (param : Real),
       Nat.Prime prime → 0 < param → IsNonarchimedean v →
       (∀ r : Rat, v (r : K) = (padicNorm prime r : Real)) → v c ≤ 1 ∧ v b ≤ 1) :
    let E := D.append (D.pair f) (linearSignal D f g c b)
    let As := fun N (a : Idx (OldD R F) M) => D.sector N a.1 a.2
    let At := fun N (a : Idx (NewD R F) M) => E.sector N a.1 a.2
    let us := fun a : Idx (OldD R F) M => D.score a.1 a.2
    let ut := fun a : Idx (NewD R F) M => E.score a.1 a.2
    SectCompD.pressure Q E.position At ut ≤ SectCompD.pressure Q D.position As us := by
  classical
  dsimp only
  let E := D.append (D.pair f) (linearSignal D f g c b)
  let S := Set.range E.position
  letI : Finite S := (Set.finite_range E.position).to_subtype
  letI : Fintype S := Fintype.ofFinite _
  let q (j : NewLeg J R F) : S := ⟨E.position j,⟨j,rfl⟩⟩
  let p (j : OldLeg J R F) : S := q (ll j)
  let x : S → Point := Subtype.val
  have hpos (j : OldLeg J R F) : x (p j) = D.position j := by
    rcases j with j|(_|_) <;> rfl
  have hnew (j : NewLeg J R F) : x (q j) = E.position j := rfl
  have hf : p (Sum.inr (Sum.inr f)) = q (Sum.inr extra) := Subtype.ext rfl
  have hg : p (Sum.inr (Sum.inr g)) = q (Sum.inr extra) := Subtype.ext (congrArg Prod.fst hpairs.symm)
  have hcen : x (q (Sum.inl D.center)) = (0,0) := hcenter
  have h := binary_regrouped_pressure Q hQ hOps D f g hfg hpairs c b p q (fun _ => rfl) hf hg
    x Subtype.val_injective (q (Sum.inl D.center)) hcen hscalar
  dsimp only at h
  rwa [regroup_pressure Q hQ hreg E.position x q hnew, regroup_pressure Q hQ hreg D.position x p hpos] at h
end TapBinaryBind

namespace TapWireCost
open Real
abbrev Point := Sect.Point
def dot (p : Point) (θ : ℝ) : ℝ := p.1*cos θ+p.2*sin θ
def distance (p q : Point) : ℝ := ‖(⟨p.1-q.1,p.2-q.2⟩ : ℂ)‖

theorem integral_pos_cos : (∫ θ in (0:ℝ)..2*π, max (cos θ) 0) = 2 := by
  have hp : Function.Periodic (fun θ : ℝ => max (cos θ) 0) (2*π) := by
    intro θ
    simp only [cos_add_two_pi]
  have hshift := hp.intervalIntegral_add_eq 0 (-(π/2))
  simp only [zero_add] at hshift
  rw [hshift,show -(π/2)+2*π=π+π/2 by ring]
  have hcont : Continuous (fun θ : ℝ => max (cos θ) 0) := continuous_cos.max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ (π/2)) (hcont.intervalIntegrable (π/2) _)]
  have h1 : (∫ θ in -(π/2)..π/2, max (cos θ) 0) = ∫ θ in -(π/2)..π/2, cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    exact max_eq_left (cos_nonneg_of_mem_Icc hθ)
  have h2 : (∫ θ in π/2..π+π/2, max (cos θ) 0) = ∫ θ in π/2..π+π/2, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    exact max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2)
  rw [h1,h2,integral_cos,intervalIntegral.integral_zero,sin_neg,sin_pi_div_two]
  norm_num

theorem integral_shift_cos (a : ℝ) :
    (∫ θ in (0:ℝ)..2*π, max (cos (θ-a)) 0) = 2 := by
  have hp : Function.Periodic (fun θ : ℝ => max (cos θ) 0) (2*π) := by
    intro θ
    simp only [cos_add_two_pi]
  have h := intervalIntegral.integral_comp_add_right (f:=fun θ => max (cos θ) 0) (a:=0) (b:=2*π) (-a)
  simp only [zero_add] at h
  rw [show (fun θ : ℝ => max (cos (θ-a)) 0) = (fun θ : ℝ => max (cos (θ+(-a))) 0) by rfl]
  rw [h,add_comm (2*π) (-a), hp.intervalIntegral_add_eq (-a) 0,zero_add,integral_pos_cos]

theorem integral_dot (p : Point) : (∫ θ in (0:ℝ)..2*π, dot p θ) = 0 := by
  unfold dot
  have hc : Continuous (fun θ : ℝ => p.1*cos θ) := continuous_const.mul continuous_cos
  have hs : Continuous (fun θ : ℝ => p.2*sin θ) := continuous_const.mul continuous_sin
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const_mul,integral_cos,integral_sin]

theorem integral_pos_dot (p q : Point) :
    (∫ θ in (0:ℝ)..2*π, max (dot p θ-dot q θ) 0) = 2*distance p q := by
  let z : ℂ := ⟨p.1-q.1,p.2-q.2⟩
  have hpoint (θ : ℝ) : dot p θ-dot q θ = ‖z‖*cos (θ-z.arg) := by
    unfold dot
    rw [cos_sub]
    have h1 := Complex.norm_mul_cos_arg z
    have h2 := Complex.norm_mul_sin_arg z
    change ‖z‖*cos z.arg = p.1-q.1 at h1
    change ‖z‖*sin z.arg = p.2-q.2 at h2
    calc
      _ = (p.1-q.1)*cos θ+(p.2-q.2)*sin θ := by ring
      _ = _ := by rw [← h1,← h2]; ring
  have hmax : (fun θ : ℝ => max (dot p θ-dot q θ) 0) =
      fun θ => ‖z‖*max (cos (θ-z.arg)) 0 := by
    funext θ
    rw [hpoint, mul_max_of_nonneg _ _ (norm_nonneg z),mul_zero]
  rw [hmax,intervalIntegral.integral_const_mul,integral_shift_cos]
  change ‖z‖ * 2 = 2 * ‖z‖
  ring

theorem integral_max_dot (p q : Point) :
    (∫ θ in (0:ℝ)..2*π, max (dot p θ) (dot q θ)) = 2*distance p q := by
  have hcont (p : Point) : Continuous (dot p) := continuous_const.mul continuous_cos |>.add (continuous_const.mul continuous_sin)
  have hpoint : (fun θ => max (dot p θ) (dot q θ)) = fun θ => dot q θ+max (dot p θ-dot q θ) 0 := by
    funext θ
    rw [add_max,add_zero]
    congr 1
    ring
  rw [hpoint]
  have hc : Continuous (fun θ => max (dot p θ-dot q θ) 0) := ((hcont p).sub (hcont q)).max continuous_const
  rw [intervalIntegral.integral_add ((hcont q).intervalIntegrable _ _) (hc.intervalIntegrable _ _),integral_dot,zero_add,integral_pos_dot]

theorem width_pair (p q : Point) :
    Sect.width (Fin 2) (fun i => if i=0 then p else q) = distance p q := by
  classical
  unfold Sect.width
  rw [dif_pos (by simp)]
  have he : (fun θ => (Finset.univ : Finset (Fin 2)).sup' (by simp)
      (fun i => (if i=0 then p else q).1*cos θ+(if i=0 then p else q).2*sin θ)) =
      (fun θ => max (dot p θ) (dot q θ)) := by
    funext θ
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i <;> simp [dot,le_max_left,le_max_right]
    · apply max_le
      · exact Finset.le_sup' (f:=fun i : Fin 2 => (if i=0 then p else q).1*cos θ+(if i=0 then p else q).2*sin θ) (by simp : (0:Fin 2)∈Finset.univ)
      · have h := Finset.le_sup' (f:=fun i : Fin 2 => (if i=0 then p else q).1*cos θ+(if i=0 then p else q).2*sin θ) (by simp : (1:Fin 2)∈Finset.univ)
        simpa [dot] using h
  rw [he,integral_max_dot]
  ring

theorem midpoint_distance (p q : Point) :
    distance p ((p.1/2+q.1/2,p.2/2+q.2/2)) = distance p q / 2 := by
  unfold distance
  rw [show (⟨p.1-(p.1/2+q.1/2),p.2-(p.2/2+q.2/2)⟩ : ℂ) =
    (1/2:ℂ) * (⟨p.1-q.1,p.2-q.2⟩ : ℂ) by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring]
  rw [norm_mul]
  norm_num
  ring
end TapWireCost

namespace TapWireCost
open Sect
universe u
variable {K : Type u} [Field K] {J : Type} [Fintype J]
def tensorPower (T : Sect.Tensor J K) : ℕ → Sect.Tensor J K
  | 0 => Sect.unit J
  | n+1 => Sect.product J (tensorPower T n) T

theorem power_dim (T : Sect.Tensor J K) (n : ℕ) (j : J) :
    (tensorPower T n).1 j = (T.1 j)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tensorPower T n).1 j * T.1 j = _
    rw [ih,pow_succ]

theorem power_nonzero (T : Sect.Tensor J K) (hT : nonzero J T) (n : ℕ) :
    nonzero J (tensorPower T n) := by
  induction n with
  | zero =>
    change nonzero J (Sect.unit J)
    exact ⟨fun _ => (0:Fin 1),one_ne_zero⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hT
    refine ⟨fun j=>finProdFinEquiv (x j,y j),?_⟩
    change (tensorPower T n).2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv (x j,y j))).1) *
      T.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv (x j,y j))).2) ≠ 0
    simpa using mul_ne_zero hx hy

theorem power_value (Q : QType K) (hQ : QProps Q) (place : J → Point)
    (T : Sect.Tensor J K) (hT : nonzero J T) (n : ℕ) :
    Q J place (tensorPower T n) = (↑((n:ℝ)*(Q J place T).toReal):EReal) := by
  have hb := SectRestriction.Q_ne_top_bot hQ place T hT
  have hval := EReal.coe_toReal hb.1 hb.2
  induction n with
  | zero => simpa [tensorPower] using (hQ J place).1
  | succ n ih =>
    change Q J place (Sect.product J (tensorPower T n) T) = _
    rw [(hQ J place).2.2.1,ih,← hval,← EReal.coe_add]
    congr 1
    push_cast
    simp only [EReal.toReal_coe]
    ring
end TapWireCost

namespace TapJointConvexity
variable {K : Type*} [Field K]
variable {r : ℕ}
abbrev Mask (r : ℕ) := Finset (Fin r)
def rank (i : Fin r) (s : Mask r) : ℕ := (s.filter (fun j => j < i)).card
def sign (i : Fin r) (s : Mask r) : K := (-1 : K) ^ rank i s

theorem rank_insert (i j : Fin r) (s : Mask r) (hj : j ∉ s) :
    rank i (insert j s) = rank i s + if j < i then 1 else 0 := by
  unfold rank
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
  · simp

theorem sign_insert (i j : Fin r) (s : Mask r) (hj : j ∉ s) :
    sign (K:=K) i (insert j s) = sign (K:=K) i s * (if j < i then -1 else 1) := by
  unfold sign
  rw [rank_insert i j s hj,pow_add]
  split <;> simp

theorem sign_sq (i : Fin r) (s : Mask r) : sign (K:=K) i s * sign (K:=K) i s = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

-- Operators in the full exterior-basis direct sum. They act only on adjacent degrees.
def create (i : Fin r) : Matrix (Mask r) (Mask r) K :=
  fun t s => if i ∉ s ∧ t = insert i s then sign (K:=K) i s else 0
def contract (i : Fin r) : Matrix (Mask r) (Mask r) K :=
  fun t s => if i ∈ s ∧ t = s.erase i then sign (K:=K) i t else 0

theorem contract_create (i j : Fin r) (s t : Mask r) :
    (contract (K:=K) j * create (K:=K) i) t s =
      if i ∉ s then
        if j ∈ insert i s ∧ t = (insert i s).erase j
        then sign (K:=K) j t * sign (K:=K) i s else 0
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ s
  · simp [create,hi]
  · rw [if_pos hi, Finset.sum_eq_single (insert i s)]
    · simp [create,contract,hi]
    · intro u _ hu
      simp [create,hu,hi]
    · simp

theorem create_contract (i j : Fin r) (s t : Mask r) :
    (create (K:=K) i * contract (K:=K) j) t s =
      if j ∈ s then
        if i ∉ s.erase j ∧ t = insert i (s.erase j)
        then sign (K:=K) i (s.erase j) * sign (K:=K) j (s.erase j) else 0
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ s
  · rw [if_pos hj, Finset.sum_eq_single (s.erase j)]
    · simp [create,contract,hj]
    · intro u _ hu
      simp [contract,hu,hj]
    · simp
  · simp [contract,hj]

theorem anticommutator_same (i : Fin r) (s t : Mask r) :
    (contract (K:=K) i * create (K:=K) i + create (K:=K) i * contract (K:=K) i) t s =
      if t = s then 1 else 0 := by
  rw [Matrix.add_apply,contract_create,create_contract]
  by_cases hi : i ∈ s
  · simp only [hi,not_true_eq_false,if_false,if_true,zero_add,Finset.notMem_erase,
      true_and,Finset.insert_erase hi]
    by_cases h : t = s <;> simp [h,sign_sq]
  · simp only [hi,not_false_eq_true,if_true,if_false,add_zero,Finset.mem_insert_self,
      true_and,Finset.erase_insert hi]
    by_cases h : t = s <;> simp [h,sign_sq]

theorem anticommutator_diff (i j : Fin r) (hij : i ≠ j) (s t : Mask r) :
    (contract (K:=K) j * create (K:=K) i + create (K:=K) i * contract (K:=K) j) t s = 0 := by
  rw [Matrix.add_apply,contract_create,create_contract]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [hi,hj,hij,Finset.mem_erase]
    · simp [hi,hj]
  · by_cases hj : j ∈ s
    · have hs : s = insert j (s.erase j) := (Finset.insert_erase hj).symm
      have he : (insert i s).erase j = insert i (s.erase j) := by
        ext a
        simp only [Finset.mem_erase,Finset.mem_insert]
        by_cases hai : a = i
        · subst a
          simp [hij]
        · simp [hai]
      have hni : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      simp only [hi,not_false_eq_true,if_true,hj,Finset.mem_insert,or_true,true_and,he,hni]
      by_cases ht : t = insert i (s.erase j)
      · rw [if_pos ht,if_pos ht,ht,sign_insert j i _ hni]
        conv_lhs =>
          rw [show sign (K:=K) i s = sign (K:=K) i (s.erase j) * (if j < i then -1 else 1) by
            conv_lhs => rw [hs]
            exact sign_insert i j _ (Finset.notMem_erase _ _)]
        rcases lt_or_gt_of_ne hij with hlt|hlt
        · simp [hlt,not_lt_of_gt hlt]; ring
        · simp [hlt,not_lt_of_gt hlt]; ring
      · simp [ht]
    · have hj' : j ∉ insert i s := by simp [hj,hij.symm]
      simp [hi,hj,hj']
theorem anticommutator (i j : Fin r) :
    contract (K:=K) j * create (K:=K) i + create (K:=K) i * contract (K:=K) j =
      if i = j then 1 else 0 := by
  classical
  ext t s
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,Matrix.one_apply]
    exact anticommutator_same (K:=K) i s t
  · simpa [h] using anticommutator_diff (K:=K) i j h s t
end TapJointConvexity

namespace TapJointConvexity
variable {K : Type*} [Field K] {r : ℕ}

theorem create_degree (i : Fin r) (s t : Mask r) (h : create (K:=K) i t s ≠ 0) :
    t.card = s.card+1 := by
  unfold create at h
  split at h
  · rename_i hp
    rw [hp.2,Finset.card_insert_of_notMem hp.1]
  · exact False.elim (h rfl)

theorem contract_degree (i : Fin r) (s t : Mask r) (h : contract (K:=K) i t s ≠ 0) :
    s.card = t.card+1 := by
  unfold contract at h
  split at h
  · rename_i hp
    rw [hp.2]
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,hp.1⟩)).symm.trans
      (congrArg (·+1) (Finset.card_erase_of_mem hp.1).symm)
  · exact False.elim (h rfl)

theorem sign_integral (i : Fin r) (s : Mask r) : sign (K:=K) i s = 1 ∨ sign (K:=K) i s = -1 := by
  unfold sign
  induction rank i s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> simp

theorem creation_integral (i : Fin r) (s t : Mask r) :
    create (K:=K) i t s = 0 ∨ create (K:=K) i t s = 1 ∨ create (K:=K) i t s = -1 := by
  unfold create
  split
  · exact Or.inr (sign_integral i s)
  · exact Or.inl rfl

theorem contraction_integral (i : Fin r) (s t : Mask r) :
    contract (K:=K) i t s = 0 ∨ contract (K:=K) i t s = 1 ∨ contract (K:=K) i t s = -1 := by
  unfold contract
  split
  · exact Or.inr (sign_integral i t)
  · exact Or.inl rfl

theorem adjacent_ratio (q l : ℕ) (hl : l < q) :
    ((q.choose (l+1) : ℝ) / (q.choose l : ℝ)) =
      ((q:ℝ)-(l:ℝ))/((l:ℝ)+1) := by
  have h := Nat.choose_succ_right_eq q l
  have hc : 0 < q.choose l := Nat.choose_pos hl.le
  have hcast : (q.choose (l+1):ℝ)*((l:ℝ)+1) = (q.choose l:ℝ)*((q:ℝ)-(l:ℝ)) := by
    have hh := congrArg (fun z : ℕ => (z:ℝ)) h
    simpa [Nat.cast_sub hl.le] using hh
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linarith
theorem adjacent_ratio_prev (q l : ℕ) (hl : 0 < l) (hq : l ≤ q) :
    ((q.choose (l-1) : ℝ) / (q.choose l : ℝ)) =
      (l:ℝ)/((q:ℝ)-(l:ℝ)+1) := by
  have h := Nat.choose_succ_right_eq q (l-1)
  have hc : 0 < q.choose l := Nat.choose_pos hq
  have he : l-1+1 = l := Nat.sub_add_cancel hl
  rw [he] at h
  have hq' : l-1 ≤ q := (Nat.sub_le _ _).trans hq
  have hcast : (q.choose l:ℝ)*(l:ℝ) = (q.choose (l-1):ℝ)*((q:ℝ)-((l-1:ℕ):ℝ)) := by
    exact_mod_cast h
  have hl' : ((l-1:ℕ):ℝ) = (l:ℝ)-1 := by rw [Nat.cast_sub hl, Nat.cast_one]
  rw [hl'] at hcast
  apply (div_eq_div_iff (by positivity) (by linarith [show (l:ℝ) ≤ q by exact_mod_cast hq])).2
  linarith
end TapJointConvexity

namespace TapJointConvexity
variable {K : Type*} [Field K] {r : ℕ}
abbrev Grade (r l : ℕ) := {s : Mask r // s.card = l}

theorem grade_card (r l : ℕ) : Fintype.card (Grade r l) = r.choose l := by
  classical
  rw [Fintype.card_subtype]
  have h : (Finset.univ : Finset (Mask r)).filter (fun s => s.card=l) =
      (Finset.univ : Finset (Fin r)).powersetCard l := by
    ext s
    simp
  rw [h,Finset.card_powersetCard]
  simp

def creation (i : Fin r) (l : ℕ) : Matrix (Grade r (l+1)) (Grade r l) K :=
  fun t s => create (K:=K) i t.val s.val
def contraction (i : Fin r) (l : ℕ) : Matrix (Grade r l) (Grade r (l+1)) K :=
  fun t s => contract (K:=K) i t.val s.val

theorem grade_create_contract (i j : Fin r) (l : ℕ) (s t : Grade r l) :
    (contraction (K:=K) j l * creation (K:=K) i l) t s =
      (contract (K:=K) j * create (K:=K) i) t.val s.val := by
  classical
  rw [Matrix.mul_apply,Matrix.mul_apply]
  change (∑ x : Grade r (l+1), contract j t.val x.val * create i x.val s.val) = _
  rw [← Finset.sum_subtype (p:=fun x : Mask r => x.card = l+1)
      (Finset.univ.filter (fun x : Mask r => x.card=l+1)) (by simp)
      (fun x => contract (K:=K) j t.val x * create (K:=K) i x s.val)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hx'
  have hc : create (K:=K) i x s.val = 0 := by
    by_contra h
    apply hx'
    simp [create_degree i s.val x h,s.property]
  rw [hc,mul_zero]

theorem grade_contract_create (i j : Fin r) (l : ℕ) (s t : Grade r (l+1)) :
    (creation (K:=K) i l * contraction (K:=K) j l) t s =
      (create (K:=K) i * contract (K:=K) j) t.val s.val := by
  classical
  rw [Matrix.mul_apply,Matrix.mul_apply]
  change (∑ x : Grade r l, create i t.val x.val * contract j x.val s.val) = _
  rw [← Finset.sum_subtype (p:=fun x : Mask r => x.card = l)
      (Finset.univ.filter (fun x : Mask r => x.card=l)) (by simp)
      (fun x => create (K:=K) i t.val x * contract (K:=K) j x s.val)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hx'
  have hc : contract (K:=K) j x s.val = 0 := by
    by_contra h
    apply hx'
    have hd := contract_degree j s.val x h
    rw [s.property] at hd
    simp [show x.card=l by omega]
  rw [hc,mul_zero]

theorem grade_anticommutator (i j : Fin r) (l : ℕ) :
    contraction (K:=K) j (l+1) * creation (K:=K) i (l+1) +
      creation (K:=K) i l * contraction (K:=K) j l =
      if i=j then 1 else 0 := by
  classical
  ext t s
  rw [Matrix.add_apply,grade_create_contract,grade_contract_create]
  have hh := congrFun (congrFun (anticommutator (K:=K) i j) t.val) s.val
  by_cases hi : i=j
  · simp only [hi,ite_true,Matrix.one_apply,Matrix.add_apply] at hh ⊢
    simpa [Subtype.ext_iff] using hh
  · simpa [hi,Matrix.add_apply] using hh

theorem slice_decomp (l : ℕ) (U : Fin r → K) (i : Fin r) (t s : Grade r (l+1)) :
    (if t=s then U i else 0) =
      (∑ j, U j * (contraction (K:=K) j (l+1) * creation (K:=K) i (l+1)) t s) +
      (∑ j, U j * (creation (K:=K) i l * contraction (K:=K) j l) t s) := by
  classical
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add,← Matrix.add_apply,grade_anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
end TapJointConvexity

namespace TapJointConvexity
open Filter
open scoped Topology

theorem midpoint_limit (p₀ p₁ pmid d : ℝ) (n : ℕ → ℕ)
    (plus minus correction : ℕ → ℝ)
    (hplus : Tendsto plus atTop (𝓝 (p₀-p₁)))
    (hminus : Tendsto minus atTop (𝓝 (p₁-p₀)))
    (hc : Tendsto correction atTop (𝓝 0))
    (hbound : ∀ i, pmid ≤ max (p₁+plus i/2) (p₀+minus i/2)+correction i) :
    pmid ≤ (p₀+p₁)/2 := by
  have hp : Tendsto (fun i => p₁+plus i/2) atTop (𝓝 ((p₀+p₁)/2)) := by
    convert tendsto_const_nhds.add (hplus.div_const 2) using 1 <;> ring
  have hm : Tendsto (fun i => p₀+minus i/2) atTop (𝓝 ((p₀+p₁)/2)) := by
    convert tendsto_const_nhds.add (hminus.div_const 2) using 1 <;> ring
  have H := (hp.max hm).add hc
  have H' : Tendsto (fun i => max (p₁+plus i/2) (p₀+minus i/2)+correction i) atTop
      (𝓝 ((p₀+p₁)/2)) := by simpa using H
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds H' hbound
end TapJointConvexity

namespace TapConvexAsymptotic
open Filter
open scoped Topology
def degree (r : ℕ) (a : ℝ) (n : ℕ) : ℕ :=
  min ⌊Real.exp ((n:ℝ)*(Real.log (r:ℝ)-a))⌋₊ (r^n/2)

theorem exp_q (r n : ℕ) (hr : 0<r) :
    Real.exp ((n:ℝ)*Real.log (r:ℝ)) = ((r^n:ℕ):ℝ) := by
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), Nat.cast_pow]

theorem degree_bounds (r n : ℕ) (hr : 2≤r) (hn : 0<n)
    (a : ℝ) (ha : 0≤a) (hu : a≤Real.log (r:ℝ)) :
    let q := r^n
    let E := Real.exp ((n:ℝ)*(Real.log (r:ℝ)-a))
    let l := degree r a n
    1≤l ∧ l<q ∧ E/3≤(l:ℝ) ∧ (l:ℝ)≤E ∧ (l:ℝ)≤(q:ℝ)/2 := by
  dsimp only
  let q := r^n
  let E := Real.exp ((n:ℝ)*(Real.log (r:ℝ)-a))
  let l := min ⌊E⌋₊ (q/2)
  have hq : 2≤q := by
    exact hr.trans (Nat.le_pow hn)
  have hE1 : 1≤E := Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
  have hEq : E≤(q:ℝ) := by
    rw [← exp_q r n (by omega)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hf1 : 1≤⌊E⌋₊ := Nat.le_floor (by simpa using hE1)
  have hl1 : 1≤l := le_min hf1 (by omega)
  have hlq : l≤q/2 := min_le_right _ _
  have hlf : l≤⌊E⌋₊ := min_le_left _ _
  have hlE : (l:ℝ)≤E := (by exact_mod_cast hlf : (l:ℝ)≤(⌊E⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
  have hf : E/3 ≤ (⌊E⌋₊:ℝ) := by
    have hfpos : (1:ℝ)≤(⌊E⌋₊:ℝ) := by exact_mod_cast hf1
    have he := Nat.lt_floor_add_one E
    linarith
  have hhalf : E/3≤(q/2:ℕ) := by
    have hnat : q≤3*(q/2) := by omega
    have hcast : (q:ℝ)≤3*((q/2:ℕ):ℝ) := by exact_mod_cast hnat
    linarith
  have hEl : E/3≤(l:ℝ) := by
    dsimp [l]
    rw [Nat.cast_min]
    exact le_min hf hhalf
  have hqhalf : (l:ℝ)≤(q:ℝ)/2 := by
    have hnat : 2*l≤q := by omega
    have hcast : 2*(l:ℝ)≤(q:ℝ) := by exact_mod_cast hnat
    linarith
  change 1≤l ∧ l<q ∧ E/3≤(l:ℝ) ∧ (l:ℝ)≤E ∧ (l:ℝ)≤(q:ℝ)/2
  exact ⟨hl1,by omega,hEl,hlE,hqhalf⟩

theorem ratio_bounds (r n : ℕ) (hr : 2≤r) (hn : 0<n)
    (a : ℝ) (ha : 0≤a) (hu : a≤Real.log (r:ℝ)) :
    let q := r^n
    let l := degree r a n
    let V := Real.exp ((n:ℝ)*a)
    1≤l ∧ l<q ∧
      V/6 ≤ ((q.choose (l+1):ℝ)/(q.choose l:ℝ)) ∧
      ((q.choose (l+1):ℝ)/(q.choose l:ℝ)) ≤ 6*V ∧
      (1/V)/6 ≤ ((q.choose (l-1):ℝ)/(q.choose l:ℝ)) ∧
      ((q.choose (l-1):ℝ)/(q.choose l:ℝ)) ≤ 6*(1/V) := by
  dsimp only
  let q := r^n
  let l := degree r a n
  let E := Real.exp ((n:ℝ)*(Real.log (r:ℝ)-a))
  let V := Real.exp ((n:ℝ)*a)
  obtain ⟨hl1,hlq,hEl,hlE,hhalf⟩ := degree_bounds r n hr hn a ha hu
  change 1≤l at hl1
  change l<q at hlq
  change E/3≤(l:ℝ) at hEl
  change (l:ℝ)≤E at hlE
  change (l:ℝ)≤(q:ℝ)/2 at hhalf
  have heq : E*V = (q:ℝ) := by
    unfold E V q
    rw [← Real.exp_add, ← exp_q r n (by omega)]
    congr 1
    ring
  have hE1 : 1≤E := Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
  have hV : 0<V := Real.exp_pos _
  have hlpos : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have hqpos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hlqR : (l:ℝ)<(q:ℝ) := by exact_mod_cast hlq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  change 1≤l ∧ l<q ∧ _
  refine ⟨hl1,hlq,?_,?_,?_,?_⟩
  · rw [TapJointConvexity.adjacent_ratio q l hlq]
    apply (le_div_iff₀ (by positivity : 0<(l:ℝ)+1)).2
    have hm := mul_le_mul_of_nonneg_left (show (l:ℝ)+1≤2*E by linarith) (by positivity : 0≤V/6)
    nlinarith
  · rw [TapJointConvexity.adjacent_ratio q l hlq]
    apply (div_le_iff₀ (by positivity : 0<(l:ℝ)+1)).2
    have hm := mul_le_mul_of_nonneg_left hEl (show 0≤V by positivity)
    nlinarith
  · rw [TapJointConvexity.adjacent_ratio_prev q l (by omega) hlq.le]
    apply (le_div_iff₀ (by linarith : 0<(q:ℝ)-(l:ℝ)+1)).2
    have hm := mul_le_mul_of_nonneg_left (show (q:ℝ)-(l:ℝ)+1≤2*(q:ℝ) by linarith) (by positivity : 0≤1/V/6)
    have hEV : (1/V) * (q:ℝ) = E := by rw [← heq]; field_simp
    nlinarith
  · rw [TapJointConvexity.adjacent_ratio_prev q l (by omega) hlq.le]
    apply (div_le_iff₀ (by linarith : 0<(q:ℝ)-(l:ℝ)+1)).2
    have hm := mul_le_mul_of_nonneg_left (show (q:ℝ)/2≤(q:ℝ)-(l:ℝ)+1 by linarith)
      (by positivity : 0≤6*(1/V))
    have hEV : (1/V) * (q:ℝ) = E := by rw [← heq]; field_simp
    nlinarith


theorem log_rate (a : ℝ) (F : ℕ → ℝ)
    (h : ∀ n : ℕ, 0<n → Real.exp ((n:ℝ)*a)/6≤F n ∧ F n≤6*Real.exp ((n:ℝ)*a)) :
    Tendsto (fun n : ℕ => Real.log (F n)/(n:ℝ)) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ => (Real.log 6)/(n:ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0))
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using tendsto_const_nhds.mul hh (a:=Real.log 6)
  have hLower : Tendsto (fun n : ℕ => a-Real.log 6/(n:ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv (a:=a)
  have hUpper : Tendsto (fun n : ℕ => a+Real.log 6/(n:ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add hinv (a:=a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hF : 0<F n := lt_of_lt_of_le (by positivity) (h n hn).1
    have hlo := Real.log_le_log (by positivity : 0<Real.exp ((n:ℝ)*a)/6) (h n hn).1
    rw [Real.log_div (by positivity) (by norm_num),Real.log_exp] at hlo
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hnR).2
    calc
      (a-Real.log 6/(n:ℝ))*(n:ℝ) = (n:ℝ)*a-Real.log 6 := by field_simp <;> ring
      _ ≤ Real.log (F n) := hlo
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hF : 0<F n := lt_of_lt_of_le (by positivity) (h n hn).1
    have hhi := Real.log_le_log hF (h n hn).2
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hhi
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).2
    calc
      Real.log (F n) ≤ Real.log 6+(n:ℝ)*a := hhi
      _ = (a+Real.log 6/(n:ℝ))*(n:ℝ) := by field_simp <;> ring

def plusRatio (r : ℕ) (l : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((r^n).choose (l n+1):ℝ) / ((r^n).choose (l n):ℝ)
def minusRatio (r : ℕ) (l : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((r^n).choose (l n-1):ℝ) / ((r^n).choose (l n):ℝ)

theorem positive_limits (r : ℕ) (hr : 2≤r) (a : ℝ) (ha : 0≤a)
    (hu : a≤Real.log (r:ℝ)) :
    Tendsto (fun n => Real.log (plusRatio r (degree r a) n)/(n:ℝ)) atTop (𝓝 a) ∧
    Tendsto (fun n => Real.log (minusRatio r (degree r a) n)/(n:ℝ)) atTop (𝓝 (-a)) := by
  constructor
  · apply log_rate
    intro n hn
    have h := ratio_bounds r n hr hn a ha hu
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  · apply log_rate
    intro n hn
    have h := ratio_bounds r n hr hn a ha hu
    have he : Real.exp ((n:ℝ)*(-a))=1/Real.exp ((n:ℝ)*a) := by
      rw [mul_neg,Real.exp_neg,one_div]
    rw [he]
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem complement_plus (r : ℕ) (l : ℕ → ℕ) (n : ℕ)
    (h1 : 1≤l n) (h2 : l n < r^n) :
    plusRatio r (fun n => r^n-l n) n = minusRatio r l n := by
  unfold plusRatio minusRatio
  rw [Nat.choose_symm_of_eq_add (show r^n = (r^n-l n+1)+(l n-1) by omega), Nat.choose_symm h2.le]

theorem complement_minus (r : ℕ) (l : ℕ → ℕ) (n : ℕ)
    (h1 : 1≤l n) (h2 : l n < r^n) :
    minusRatio r (fun n => r^n-l n) n = plusRatio r l n := by
  unfold plusRatio minusRatio
  rw [Nat.choose_symm_of_eq_add (show r^n = (r^n-l n-1)+(l n+1) by omega), Nat.choose_symm h2.le]

theorem optimizer (r : ℕ) (hr : 2≤r) (d c : ℝ) (hd : 0<d)
    (hc : |c|≤d*Real.log (r:ℝ)) :
    ∃ l : ℕ → ℕ, (∀ n, 0<n → 1≤l n ∧ l n < r^n) ∧
      Tendsto (fun n : ℕ => d/(n:ℝ)*Real.log (plusRatio r l n)) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => d/(n:ℝ)*Real.log (minusRatio r l n)) atTop (𝓝 (-c)) := by
  let a := |c|/d
  have ha : 0≤a := by positivity
  have hu : a≤Real.log (r:ℝ) := (div_le_iff₀ hd).2 (by linarith)
  let k := degree r a
  have hk (n : ℕ) (hn : 0<n) : 1≤k n ∧ k n<r^n :=
    ⟨(degree_bounds r n hr hn a ha hu).1,(degree_bounds r n hr hn a ha hu).2.1⟩
  have ⟨hp,hm⟩ := positive_limits r hr a ha hu
  by_cases hc0 : 0≤c
  · have hda : d*a=c := by dsimp [a]; rw [abs_of_nonneg hc0]; field_simp
    refine ⟨k,hk,?_,?_⟩
    · have h := (tendsto_const_nhds (x:=d)).mul hp
      rw [hda] at h
      convert h using 1
      funext n
      ring
    · have h := (tendsto_const_nhds (x:=d)).mul hm
      rw [mul_neg,hda] at h
      convert h using 1
      funext n
      ring
  · have hda : d*a= -c := by dsimp [a]; rw [abs_of_neg (lt_of_not_ge hc0)]; field_simp
    let l := fun n : ℕ => r^n-k n
    have hl (n : ℕ) (hn : 0<n) : 1≤l n ∧ l n<r^n := by
      obtain ⟨h1,h2⟩ := hk n hn
      dsimp [l]
      omega
    refine ⟨l,hl,?_,?_⟩
    · have h := (tendsto_const_nhds (x:=d)).mul hm
      rw [mul_neg,hda,neg_neg] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [show plusRatio r l n = minusRatio r k n from complement_plus r k n (hk n hn).1 (hk n hn).2]
      ring
    · have h := (tendsto_const_nhds (x:=d)).mul hp
      rw [hda] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [show minusRatio r l n = plusRatio r k n from complement_minus r k n (hk n hn).1 (hk n hn).2]
      ring



end TapConvexAsymptotic

namespace TapWireCost
open Filter
open scoped Topology
open TapConvexAsymptotic
-- Exact amplification arithmetic: the (n-copy) common full wire is cancelled
-- from both sides, leaving the two adjacent-degree log ratios.
theorem midpoint_amplified (r : ℕ) (hr : 2≤r)
    (p₀ p₁ pmid d W : ℝ) (hd : 0<d) (hLip : |p₀-p₁| ≤ d*Real.log (r:ℝ))
    (hBound : ∀ (n l : ℕ), 0<n → 1≤l → l<r^n →
      (n:ℝ)*pmid + d*Real.log ((r^n).choose l : ℝ) ≤
       max ((n:ℝ)*p₁ + (d/2)*Real.log ((r^n).choose l : ℝ) + (d/2)*Real.log ((r^n).choose (l+1):ℝ))
           ((n:ℝ)*p₀ + (d/2)*Real.log ((r^n).choose l : ℝ) + (d/2)*Real.log ((r^n).choose (l-1):ℝ))
       + W*Real.log 2) :
    pmid ≤ (p₀+p₁)/2 := by
  obtain ⟨l,hl,hp,hm⟩ := optimizer r hr d (p₀-p₁) hd hLip
  let plus := fun n : ℕ => d/(n:ℝ)*Real.log (plusRatio r l n)
  let minus := fun n : ℕ => d/(n:ℝ)*Real.log (minusRatio r l n)
  let err := fun n : ℕ => W*Real.log 2/(n:ℝ)
  have he : Tendsto err atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [err,div_eq_mul_inv,Function.comp_def] using tendsto_const_nhds.mul h
  have hineq : ∀ᶠ n : ℕ in atTop,
       pmid ≤ max (p₁+plus n/2) (p₀+minus n/2)+err n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨hl₁,hl₂⟩ := hl n hn
    have h := hBound n (l n) hn hl₁ hl₂
    have hN : 0 < (n:ℝ) := by exact_mod_cast hn
    have h0 : 0 < ((r^n).choose (l n) : ℝ) := by exact_mod_cast Nat.choose_pos hl₂.le
    have h1 : 0 < ((r^n).choose (l n+1) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hl₂)
    have h2 : 0 < ((r^n).choose (l n-1) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _ |>.trans hl₂.le)
    dsimp [plus,minus,err,plusRatio,minusRatio]
    rw [Real.log_div h1.ne' h0.ne',Real.log_div h2.ne' h0.ne']
    rw [← max_add_add_right,le_max_iff]
    -- distribute common correction before splitting the maximum
    rw [← max_add_add_right] at h
    rw [le_max_iff] at h
    rcases h with h|h
    · left
      apply le_of_mul_le_mul_right ?_ hN
      field_simp
      nlinarith
    · right
      apply le_of_mul_le_mul_right ?_ hN
      field_simp
      nlinarith
  have hplus : Tendsto (fun n=>p₁+plus n/2) atTop (𝓝 ((p₀+p₁)/2)) := by
    have hp' : Tendsto plus atTop (𝓝 (p₀-p₁)) := hp
    convert (tendsto_const_nhds (x:=p₁)).add (hp'.div_const 2) using 1 <;> ring
  have hminus : Tendsto (fun n=>p₀+minus n/2) atTop (𝓝 ((p₀+p₁)/2)) := by
    have hm' : Tendsto minus atTop (𝓝 (-(p₀-p₁))) := hm
    convert (tendsto_const_nhds (x:=p₀)).add (hm'.div_const 2) using 1 <;> ring
  have H := (hplus.max hminus).add he
  have H' : Tendsto (fun n=>max (p₁+plus n/2) (p₀+minus n/2)+err n) atTop (𝓝 ((p₀+p₁)/2)) := by simpa using H
  exact le_of_tendsto_of_tendsto tendsto_const_nhds H' hineq
end TapWireCost

namespace TapConvexWire
open Sect
open scoped BigOperators ENNReal
universe u
variable {K : Type u} [Field K]
def diag (I : Type) (r : Nat) : Sect.Tensor I K :=
  ⟨fun _ => r, fun y => @ite K (∀ i j, y i = y j) (Classical.propDecidable _) 1 0⟩

theorem diag_one (I : Type) : diag (K:=K) I 1 = Sect.unit I := by
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext y
  change (I → Fin 1) at y
  have h : ∀ i j, y i = y j := fun i j => Subsingleton.elim _ _
  simp only [diag,if_pos h]

theorem diag_succ (I : Type) [Fintype I] [Nonempty I] (r : Nat) :
    diag (K:=K) I (r+1) = Sect.directSum I (diag I r) (unit I) := by
  classical
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext y
  change (I → Fin (r+1)) at y
  unfold diag Sect.directSum Sect.unit
  dsimp only
  by_cases h : ∀ i : I, (y i).val < r
  · rw [dif_pos h]
    congr 1
    apply propext
    constructor
    · intro hh i j; exact Fin.ext (congrArg (fun a : Fin (r+1) => a.val) (hh i j))
    · intro hh i j; exact Fin.ext (congrArg (fun a : Fin r => a.val) (hh i j))
  · rw [dif_neg h]
    by_cases h' : ∀ i : I, r ≤ (y i).val
    · rw [dif_pos h']
      have he (i j : I) : y i = y j := by
        apply Fin.ext
        have hi := (y i).isLt
        have hj := (y j).isLt
        have := h' i
        have := h' j
        omega
      simp only [if_pos he]
    · rw [dif_neg h']
      have he : ¬ ∀ i j : I, y i = y j := by
        intro hEq
        obtain ⟨i,hi⟩ := not_forall.mp h
        obtain ⟨j,hj⟩ := not_forall.mp h'
        have hval := congrArg Fin.val (hEq i j)
        omega
      simp only [if_neg he]

theorem diag_nonzero (I : Type) (r : Nat) (hr : 0 < r) : Sect.nonzero I (diag (K:=K) I r) := by
  refine ⟨fun _ => ⟨0,hr⟩,?_⟩
  simp [diag]

theorem diag_exp (Q : QType K) (hQ : QProps Q) {I : Type} [Fintype I] [Nonempty I]
    (x : I → Point) (hx : Function.Injective x) (hw : 0 < Sect.width I x) (r : Nat)
    (hr : 0 < r) :
    EReal.exp (Q I x (diag I r) / (Sect.width I x : EReal)) = r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=0
    · subst r
      rw [diag_one,(hQ I x).1]
      simp
    · rw [diag_succ]
      rw [((hQ I x).2.2.2 hx inferInstance _ _).1 hw]
      rw [ih (Nat.pos_of_ne_zero h),(hQ I x).1]
      simp [Nat.cast_succ]

theorem diag_value (Q : QType K) (hQ : QProps Q) {I : Type} [Fintype I] [Nonempty I]
    (x : I → Point) (hx : Function.Injective x) (hw : 0 < Sect.width I x) (r : Nat)
    (hr : 0 < r) :
    Q I x (diag I r) = ((Sect.width I x * Real.log (r : Real) : Real) : EReal) := by
  obtain ⟨htop,hbot⟩ := SectRestriction.Q_ne_top_bot hQ x _ (diag_nonzero I r hr)
  let q := (Q I x (diag I r)).toReal
  have hq : (q : EReal) = Q I x (diag I r) := EReal.coe_toReal htop hbot
  have he := diag_exp Q hQ x hx hw r hr
  rw [← hq,← EReal.coe_div,EReal.exp_coe] at he
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast] at hreal
  have heq := congrArg Real.log hreal
  rw [Real.log_exp] at heq
  rw [← hq]
  exact_mod_cast (calc q = q / Sect.width I x * Sect.width I x := (div_mul_cancel₀ _ hw.ne').symm
                     _ = _ := by rw [heq]; ring)
end TapConvexWire

namespace TapConvexWire
open Sect TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

def typed {I : Type} (A : I → Type) [∀ i, Fintype (A i)]
    (f : (∀ i, A i) → K) : Sect.Tensor I K :=
  ⟨fun i => Fintype.card (A i),fun y => f (fun i => (Fintype.equivFin (A i)).symm (y i))⟩

local instance (I : Type) : DecidableEq I := Classical.decEq I
theorem typed_map {I : Type} [Fintype I]
    (A B : I → Type) [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (f : (∀ i, A i) → K) (g : (∀ i, B i) → K)
    (L : ∀ i, B i → A i → K)
    (h : ∀ y, g y = ∑ x : ∀ i, A i, f x * ∏ i, L i (y i) (x i)) :
    Sect.takesTo I (typed A f) (typed B g)
      (fun i y x => L i ((Fintype.equivFin (B i)).symm y) ((Fintype.equivFin (A i)).symm x)) := by
  classical
  intro y
  let y' := fun i => (Fintype.equivFin (B i)).symm (y i)
  change g y' = ∑ x : (∀ i, Fin (Fintype.card (A i))), f (fun i => (Fintype.equivFin (A i)).symm (x i)) *
    ∏ i, L i (y' i) ((Fintype.equivFin (A i)).symm (x i))
  rw [h]
  exact Fintype.sum_equiv (Equiv.piCongrRight (fun i => Fintype.equivFin (A i))) _ _ (by intro x; simp)

theorem typed_integral {I : Type}
    (A B : I → Type) [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (f : (∀ i, A i) → K) (g : (∀ i, B i) → K)
    (L : ∀ i, B i → A i → K) (v : AbsoluteValue K Real)
    (h : ∀ i y x, v (L i y x) ≤ 1) :
    Sect.integralMaps I v (typed A f) (typed B g)
      (fun i y x => L i ((Fintype.equivFin (B i)).symm y) ((Fintype.equivFin (A i)).symm x)) := by
  intro i y x
  exact h _ _ _

abbrev Sites (A : Type) := Sum A (Sum Unit (Sum Unit Unit))
abbrev leftSite {A : Type} : Sites A := Sum.inr (Sum.inl ())
abbrev midSite {A : Type} : Sites A := Sum.inr (Sum.inr (Sum.inl ()))
abbrev rightSite {A : Type} : Sites A := Sum.inr (Sum.inr (Sum.inr ()))
abbrev Fam {A : Type} (d : A → Nat) (X Y Z : Type) : Sites A → Type :=
  Sum.elim (fun a => Fin (d a)) (Sum.elim (fun _ => X) (Sum.elim (fun _ => Y) (fun _ => Z)))

instance {A : Type} (d : A → Nat) (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (s : Sites A) : Fintype (Fam d X Y Z s) := by
  rcases s with a|(_|(_|_))
  · exact inferInstanceAs (Fintype (Fin (d a)))
  · exact inferInstanceAs (Fintype X)
  · exact inferInstanceAs (Fintype Y)
  · exact inferInstanceAs (Fintype Z)

def tuple {A : Type} (d : A → Nat) (X Y Z : Type)
    (a : ∀ j, Fin (d j)) (x : X) (y : Y) (z : Z) : ∀ j, Fam d X Y Z j :=
  fun j => match j with
  | Sum.inl i => a i
  | Sum.inr (Sum.inl _) => x
  | Sum.inr (Sum.inr (Sum.inl _)) => y
  | Sum.inr (Sum.inr (Sum.inr _)) => z

def tupleEquiv {A : Type} (d : A → Nat) (X Y Z : Type) :
    ((j : Sites A) → Fam d X Y Z j) ≃ ((∀ j, Fin (d j)) × X × Y × Z) where
  toFun f := (fun j => f (Sum.inl j),f leftSite,f midSite,f rightSite)
  invFun f := tuple d X Y Z f.1 f.2.1 f.2.2.1 f.2.2.2
  left_inv f := by funext j; rcases j with j|(_|(_|_)) <;> rfl
  right_inv f := rfl

local instance (priority := 2000) (A : Type) : DecidableEq (Sites A) := Classical.decEq _
theorem sum_tuple {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) (X Y Z : Type)
    [Fintype X] [Fintype Y] [Fintype Z] (f : ((j : Sites A) → Fam d X Y Z j) → K) :
    (∑ w, f w) = ∑ a : (∀ j, Fin (d j)), ∑ x : X, ∑ y : Y, ∑ z : Z, f (tuple d X Y Z a x y z) := by
  calc
    _ = ∑ v : (∀ j, Fin (d j)) × X × Y × Z, f ((tupleEquiv d X Y Z).symm v) :=
      Fintype.sum_equiv (tupleEquiv d X Y Z) _ _ (by intro w; simp)
    _ = _ := by simp only [Fintype.sum_prod_type,tupleEquiv,Equiv.symm_apply_apply]; rfl

def delta {X : Type} (x y : X) : K := @ite K (x=y) (Classical.propDecidable _) 1 0

-- Exact source tensor of the first piece on the three distinguished sites:
-- left carries the degree-l wire, midpoint has both wire degrees, right carries
-- the old moved leg and degree-(l+1) wire. Ancillary legs retain their coordinates.
def plusSource {A : Type} (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1)) j) : K :=
  U (fun j => w (Sum.inl j)) (w rightSite).1 *
    delta (w leftSite) (w midSite).1 * delta (w midSite).2 (w rightSite).2

def plusTarget {A : Type} (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r l) (Fin r) (Grade r l) j) : K :=
  ∑ j : Fin r, U (fun j => w (Sum.inl j)) j *
    (contraction (K:=K) j l * creation (K:=K) (w midSite) l) (w rightSite) (w leftSite)

def plusMap {A : Type} (d : A → Nat) (r l : Nat) :
    ∀ j : Sites A, Fam d (Grade r l) (Fin r) (Grade r l) j →
      Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1)) j → K :=
  fun j => match j with
  | Sum.inl _ => fun u v => delta u v
  | Sum.inr (Sum.inl _) => fun u v => delta u v
  | Sum.inr (Sum.inr (Sum.inl _)) => fun i v => creation i l v.2 v.1
  | Sum.inr (Sum.inr (Sum.inr _)) => fun t v => contraction v.1 l t v.2

theorem plus_entries {A : Type} (d : A → Nat) (r l : Nat)
    (j : Sites A) (y : Fam d (Grade r l) (Fin r) (Grade r l) j)
    (x : Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1)) j) :
    plusMap (K:=K) d r l j y x = 0 ∨ plusMap (K:=K) d r l j y x = 1 ∨ plusMap (K:=K) d r l j y x = -1 := by
  rcases j with j|(_|(_|_))
  · change delta (K:=K) y x = 0 ∨ delta y x = 1 ∨ delta y x = -1
    unfold delta; split <;> simp
  · change delta (K:=K) y x = 0 ∨ delta y x = 1 ∨ delta y x = -1
    unfold delta; split <;> simp
  · exact creation_integral y x.1.val x.2.val
  · exact contraction_integral x.1 x.2.val y.val

end TapConvexWire

namespace TapConvexWire
open Sect TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

theorem prod_delta {A : Type} [Fintype A] (d : A → Nat) (x y : ∀ i, Fin (d i)) :
    (∏ j : A, delta (K:=K) (x j) (y j)) = delta x y := by
  classical
  by_cases h : x=y
  · subst y; simp [delta]
  · have hh : ∃ i, x i ≠ y i := by
      by_contra! hh; exact h (funext hh)
    obtain ⟨i,hi⟩ := hh
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta,hi])]
    simp [delta,h]

theorem sum_delta {X : Type} [Fintype X] (x : X) (f : X → K) :
    (∑ y, delta (K:=K) x y * f y) = f x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [delta]
  · intro y _ hy
    simp [delta,Ne.symm hy]
  · simp

local instance (priority := 2000) (A : Type) : DecidableEq (Sites A) := Classical.decEq _
theorem plus_factor {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r l) (Fin r) (Grade r l) j) :
    plusTarget d U w = ∑ x : ∀ j, Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1)) j,
      plusSource d U x * ∏ j, plusMap d r l j (w j) (x j) := by
  classical
  rw [sum_tuple d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1))]
  simp only [plusTarget,plusSource,plusMap,tuple,Fintype.prod_sum_type,Fintype.prod_unique,prod_delta]
  simp only [Fintype.sum_prod_type]
  have hh (a : ∀ j, Fin (d j)) : (∏ j, delta (K:=K) (w (Sum.inl j)) (a j)) =
      delta (fun j => w (Sum.inl j)) a := prod_delta d _ _
  simp_rw [hh]
  symm
  let a0 : ∀ j, Fin (d j) := fun j => w (Sum.inl j)
  let s0 : Grade r l := w leftSite
  let i0 : Fin r := w midSite
  let t0 : Grade r l := w rightSite
  change (∑ a, ∑ s, ∑ b, ∑ u, ∑ j, ∑ v,
    U a j * delta s b * delta u v *
      (delta a0 a * (delta s0 s * (creation i0 l u b * contraction j l t0 v)))) = _
  calc
    _ = ∑ a, delta a0 a * ∑ s, delta s0 s * ∑ b, delta s b *
      ∑ u, ∑ j, ∑ v, delta u v * (U a j * creation i0 l u b * contraction j l t0 v) := by
        simp_rw [Finset.mul_sum]
        repeat' (apply Finset.sum_congr rfl; intro _ _)
        ring
    _ = ∑ u : Grade r (l+1), ∑ j : Fin r, U a0 j * creation i0 l u s0 * contraction j l t0 u := by
      simp_rw [sum_delta]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      change (∑ u : Grade r (l+1), U a0 j * creation i0 l u s0 * contraction j l t0 u) =
        U a0 j * (contraction (K:=K) j l * creation (K:=K) i0 l) t0 s0
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

end TapConvexWire

namespace TapConvexWire
open Sect TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
theorem plus_restrict {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) :
    let T := typed (Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1))) (plusSource d U)
    let V := typed (Fam d (Grade r l) (Fin r) (Grade r l)) (plusTarget d U)
    ∃ L : Sect.LocalMaps (Sites A) T V, Sect.takesTo (Sites A) T V L ∧
      ∀ v : AbsoluteValue K Real, Sect.integralMaps (Sites A) v T V L := by
  classical
  dsimp only
  refine ⟨fun i y x => plusMap d r l i ((Fintype.equivFin _).symm y) ((Fintype.equivFin _).symm x), ?_, ?_⟩
  · exact typed_map _ _ _ _ _ (plus_factor (l:=l) d U)
  · intro v
    apply typed_integral
    intro i y x
    rcases plus_entries (K:=K) d r l i y x with h|h|h <;> rw [h] <;> simp
end TapConvexWire

namespace TapConvexWire
open Sect
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
theorem typed_product_value (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {I : Type} [Fintype I] (x : I → Point)
    (A B : I → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (f : (∀ j, A j) → K) (g : (∀ j, B j) → K) :
    Q I x (typed (fun j => A j × B j) (fun z => f (fun j => (z j).1) * g (fun j => (z j).2))) =
      Q I x (typed A f) + Q I x (typed B g) := by
  let T := typed A f
  let U := typed B g
  let V := typed (fun j => A j × B j) (fun z => f (fun j => (z j).1) * g (fun j => (z j).2))
  let e (j : I) : Fin (V.1 j) ≃ Fin ((Sect.product I T U).1 j) :=
    (Fintype.equivFin (A j × B j)).symm.trans
      ((Equiv.prodCongr (Fintype.equivFin (A j)) (Fintype.equivFin (B j))).trans finProdFinEquiv)
  have he : Q I x (Sect.product I T U) = Q I x V := by
    symm
    apply SectRestriction.coordinate_equiv hr ho x _ _ e
    intro z
    change f (fun j => ((Fintype.equivFin (A j × B j)).symm (z j)).1) *
      g (fun j => ((Fintype.equivFin (A j × B j)).symm (z j)).2) =
      f (fun j => (Fintype.equivFin (A j)).symm (finProdFinEquiv.symm (e j (z j))).1) *
        g (fun j => (Fintype.equivFin (B j)).symm (finProdFinEquiv.symm (e j (z j))).2)
    have he' (j : I) : finProdFinEquiv.symm (e j (z j)) =
        (Fintype.equivFin (A j) ((Fintype.equivFin (A j × B j)).symm (z j)).1,
          Fintype.equivFin (B j) ((Fintype.equivFin (A j × B j)).symm (z j)).2) := by
      change finProdFinEquiv.symm (finProdFinEquiv _) = _
      exact Equiv.symm_apply_apply _ _
    simp only [he',Equiv.symm_apply_apply]
  change Q I x V = Q I x T + Q I x U
  rw [← he,(hp I x).2.2.1]
end TapConvexWire

namespace TapConvexWire
open Sect TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

theorem typed_equiv_value (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    {I : Type} [Fintype I] (x : I → Point)
    (A B : I → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (f : (∀ j, A j) → K) (g : (∀ j, B j) → K)
    (e : ∀ j, B j ≃ A j) (h : ∀ z, g z = f (fun j => e j (z j))) :
    Q I x (typed A f) = Q I x (typed B g) := by
  symm
  refine SectRestriction.coordinate_equiv hr ho x (typed A f) (typed B g)
    (fun j => (Fintype.equivFin (B j)).symm.trans ((e j).trans (Fintype.equivFin (A j)))) ?_
  intro z
  change g (fun j => (Fintype.equivFin (B j)).symm (z j)) = _
  rw [h]
  congr 1
  funext j
  exact (Equiv.symm_apply_apply _ _).symm

abbrev PlusBase {A : Type} (d : A → Nat) (r : Nat) := Fam d Unit Unit (Fin r)
abbrev WireLeft (A : Type) (r l : Nat) := Fam (fun _ : A => 1) (Grade r l) (Grade r l) Unit
abbrev WireRight (A : Type) (r l : Nat) := Fam (fun _ : A => 1) Unit (Grade r (l+1)) (Grade r (l+1))

def plusProductEquiv {A : Type} (d : A → Nat) (r l : Nat) (j : Sites A) :
    Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1)) j ≃
      (PlusBase d r j × WireLeft A r l j) × WireRight A r l j := by
  rcases j with j|(_|(_|_))
  · change Fin (d j) ≃ ((Fin (d j) × Fin 1) × Fin 1)
    exact ⟨fun a => ((a,0),0),fun z => z.1.1,fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩
      have hb : b = 0 := Subsingleton.elim _ _
      have hc : c = 0 := Subsingleton.elim _ _
      subst b; subst c; rfl⟩
  · exact ⟨fun a => (((),a),()),fun z => z.1.2,fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩
      cases a; cases c; rfl⟩
  · exact ⟨fun a => (((),a.1),a.2),fun z => (z.1.2,z.2),fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩
      cases a; rfl⟩
  · exact ⟨fun a => ((a.1,()),a.2),fun z => (z.1.1,z.2),fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩
      cases b; rfl⟩

theorem plus_value (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point) :
    let T := typed (PlusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1))) (plusSource d U)
    Q (Sites A) x V = Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  let B := PlusBase d r
  let C := WireLeft A r l
  let D := WireRight A r l
  let F := Fam d (Grade r l) (Grade r l × Grade r (l+1)) (Fin r × Grade r (l+1))
  let t (y : ∀ j, B j) := U (fun j => y (Sum.inl j)) (y rightSite)
  let w₀ (y : ∀ j, C j) : K := delta (y leftSite) (y midSite)
  let w₁ (y : ∀ j, D j) : K := delta (y midSite) (y rightSite)
  let g (z : ∀ j, (B j × C j) × D j) := t (fun j => (z j).1.1) * w₀ (fun j => (z j).1.2) * w₁ (fun j => (z j).2)
  have h : Q (Sites A) x (typed (fun j => (B j × C j) × D j) g) = Q (Sites A) x (typed F (plusSource d U)) := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (plusProductEquiv d r l)
    intro y
    rfl
  change Q (Sites A) x (typed F (plusSource d U)) =
    Q (Sites A) x (typed B t) + Q (Sites A) x (typed C w₀) + Q (Sites A) x (typed D w₁)
  rw [← h]
  exact (typed_product_value Q hr ho hp x (fun j => B j × C j) D
      (fun z => t (fun j => (z j).1) * w₀ (fun j => (z j).2)) w₁).trans
        (congrArg (fun a => a + Q (Sites A) x (typed D w₁)) (typed_product_value Q hr ho hp x B C t w₀))
end TapConvexWire

namespace TapConvexWire
open Sect TapJointConvexity
universe u
variable {K : Type u} [Field K]
theorem plus_bound (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point)
    (hx : Function.Injective x) :
    let T := typed (PlusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Grade r l) (Fin r) (Grade r l)) (plusTarget d U)
    Q (Sites A) x V ≤ Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  classical
  dsimp only
  obtain ⟨M,hM,hint⟩ := plus_restrict (l:=l) d U
  have h := plus_value Q hr ho hp d (l:=l) U x
  dsimp only at h
  rw [← h]
  rcases ho with hg|⟨p,v,param,hp,ht,hna,hv,hgeom⟩
  · exact (hg (Sites A) x).1 hx _ _ _ hM
  · exact (hgeom (Sites A) x).1 hx _ _ _ (hint v) hM
end TapConvexWire

namespace TapWireCost
open Sect
universe u
variable {K : Type u} [Field K]

theorem distance_pos {p q : Point} (h : p ≠ q) : 0 < distance p q := by
  unfold distance
  apply norm_pos_iff.mpr
  intro he
  apply h
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp at h1 h2
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

theorem pair_injective (p q : Point) (h : p ≠ q) :
    Function.Injective (fun i : Fin 2 => if i=0 then p else q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem wire_value_two (Q : QType K) (hQ : QProps Q) (p q : Point) (h : p ≠ q)
    (r : ℕ) (hr : 0<r) :
    Q (Fin 2) (fun i=>if i=0 then p else q) (TapConvexWire.diag (K:=K) (Fin 2) r) =
      (↑(distance p q * Real.log (r:ℝ)) : EReal) := by
  have hw : 0 < width (Fin 2) (fun i=>if i=0 then p else q) := by
    rw [width_pair]
    exact distance_pos h
  rw [TapConvexWire.diag_value Q hQ _ (pair_injective p q h) hw r hr,width_pair]

theorem regrouped_wire_value (Q : QType K) (hreg : QRegroup Q) (hQ : QProps Q)
    {I : Type} [Fintype I] (x : I → Point) (a b : I) (h : x a ≠ x b)
    (r : ℕ) (hr : 0<r) :
    Q I x (regroup (Fin 2) I (fun i=>if i=0 then a else b) (TapConvexWire.diag (K:=K) (Fin 2) r)) =
      (↑(distance (x a) (x b) * Real.log (r:ℝ)):EReal) := by
  have he (i : Fin 2) : x (if i=0 then a else b) = if i=0 then x a else x b := by split <;> rfl
  rw [hreg (Fin 2) I _ x _ he]
  exact wire_value_two Q hQ (x a) (x b) h r hr
end TapWireCost

namespace TapWireCost
open Sect SectRestriction TapConvexWire
universe u
variable {K : Type u} [Field K]
variable {I : Type} [Fintype I]
-- Encode a padded local index by the unique active wire coordinate, or the
-- unique empty fibre if it is not an endpoint.
def padBlock (f : Fin 2 → I) (hf : Function.Injective f) (r : ℕ)
    (A : I → Type) [∀ j, Nonempty (A j)]
    (e : ∀ i, A (f i) ≃ Fin r)
    (hother : ∀ j, (∀ i, f i ≠ j) → Subsingleton (A j)) (j : I) :
    A j ≃ Block (Fin 2) I (K:=K) f (diag (Fin 2) r) j := by
  classical
  let F := fun x : A j => fun i : {i : Fin 2 // f i=j} =>
    e i.val (cast (congrArg A i.property.symm) x)
  apply Equiv.ofBijective F
  constructor
  · intro x y h
    by_cases hex : ∃ i : Fin 2, f i=j
    · obtain ⟨i,hi⟩ := hex
      have hh := congrFun h ⟨i,hi⟩
      have h' := (e i).injective hh
      exact (Equiv.cast (congrArg A hi.symm)).injective h'
    · haveI := hother j (fun i h => hex ⟨i,h⟩)
      exact Subsingleton.elim _ _
  · intro z
    by_cases hex : ∃ i : Fin 2, f i=j
    · obtain ⟨i,hi⟩ := hex
      let x : A j := cast (congrArg A hi) ((e i).symm (z ⟨i,hi⟩))
      refine ⟨x,?_⟩
      funext i'
      have hEq : i' = ⟨i,hi⟩ := Subtype.ext (hf (i'.property.trans hi.symm))
      subst i'
      simp [F,x]
    · refine ⟨Classical.choice inferInstance,?_⟩
      funext i
      exact (hex ⟨i.val,i.property⟩).elim

theorem typed_padded_value (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    (x : I → Point) (a b : I) (h : x a ≠ x b) (r : ℕ) (hr : 0<r)
    (A : I → Type) [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (e : ∀ i : Fin 2, A (if i=0 then a else b) ≃ Fin r)
    (hother : ∀ j, (∀ i : Fin 2, (if i=0 then a else b) ≠ j) → Subsingleton (A j)) :
    Q I x (typed A (fun y => @ite K (e 0 (y a) = e 1 (y b)) (Classical.propDecidable _) 1 0)) =
      (↑(distance (x a) (x b) * Real.log (r:ℝ)):EReal) := by
  classical
  let f : Fin 2 → I := fun i => if i=0 then a else b
  have hf : Function.Injective f := by
    have hab : a ≠ b := fun he => h (congrArg x he)
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let T := diag (K:=K) (Fin 2) r
  let U := typed A (fun y => @ite K (e 0 (y a) = e 1 (y b)) (Classical.propDecidable _) 1 0)
  have hv : Q I x U = Q I x (regroup _ I f T) := by
    refine coordinate_equiv hreg ho x (regroup _ I f T) U
      (fun j => (Fintype.equivFin (A j)).symm.trans ((padBlock f hf r A e hother j).trans (blockEquiv _ I f T j))) ?_
    intro y
    let z := fun j => (Fintype.equivFin (A j)).symm (y j)
    change (@ite K (e 0 (z a) = e 1 (z b)) (Classical.propDecidable _) 1 0) = _
    let bcoord (i : Fin 2) : Fin r := (blockEquiv _ I f T (f i)).symm
      ((blockEquiv _ I f T (f i)) (padBlock f hf r A e hother (f i) (z (f i)))) ⟨i,rfl⟩
    have hb (i : Fin 2) : bcoord i = e i (z (f i)) := by
      dsimp only [bcoord]
      rw [Equiv.symm_apply_apply]
      rfl
    change _ = @ite K (∀ i j, bcoord i = bcoord j) (Classical.propDecidable _) 1 0
    have heq : (e 0 (z a) = e 1 (z b)) ↔ ∀ i j, bcoord i=bcoord j := by
      rw [show e 0 (z a)=e 1 (z b) ↔ bcoord 0=bcoord 1 by rw [hb,hb]; rfl]
      constructor
      · intro hh i j
        fin_cases i <;> fin_cases j <;> simp_all
      · intro hh
        exact hh 0 1
    by_cases hh : e 0 (z a) = e 1 (z b)
    · exact (if_pos hh).trans (if_pos (heq.mp hh)).symm
    · exact (if_neg hh).trans (if_neg (fun h' => hh (heq.mpr h'))).symm
  exact hv.trans (regrouped_wire_value Q hreg hQ x a b h r hr)
end TapWireCost

namespace TapWireCost
open Sect TapConvexWire TapJointConvexity
universe u
variable {K : Type u} [Field K] {A : Type} [Fintype A]

theorem left_wire_cost (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    (x : Sites A → Point) (r l : ℕ) (hl : l ≤ r)
    (h : x leftSite ≠ x midSite) :
    Q (Sites A) x (typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))) =
      (↑(distance (x leftSite) (x midSite) * Real.log (r.choose l:ℝ)):EReal) := by
  classical
  let X := Grade r l
  let e0 : X ≃ Fin (r.choose l) := (Fintype.equivFin X).trans (finCongr (grade_card r l))
  letI : Nonempty X := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hl)
  letI (s : Sites A) : Nonempty (WireLeft A r l s) := by
    rcases s with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact inferInstanceAs (Nonempty X)
    · exact inferInstanceAs (Nonempty X)
    · exact ⟨()⟩
  let e (i : Fin 2) : WireLeft A r l (if i=0 then leftSite else midSite) ≃ Fin (r.choose l) := by
    exact (Equiv.cast (by by_cases h : i=0 <;> simp [h]; all_goals rfl)).trans e0
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then leftSite else midSite) ≠ j) :
      Subsingleton (WireLeft A r l j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact (hj 0 rfl).elim
    · exact (hj 1 rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
  have H := typed_padded_value Q hreg ho hQ x leftSite midSite h (r.choose l) (Nat.choose_pos hl)
    (WireLeft A r l) e hother
  have he : (fun y : ∀ j, WireLeft A r l j => delta (K:=K) (y leftSite) (y midSite)) =
    (fun y => @ite K (e 0 (y leftSite)=e 1 (y midSite)) (Classical.propDecidable _) 1 0) := by
    funext y
    unfold delta
    simp only [e]
    change (@ite K (y leftSite=y midSite) (Classical.propDecidable _) 1 0) =
      @ite K (e0 (y leftSite)=e0 (y midSite)) (Classical.propDecidable _) 1 0
    by_cases hh : y leftSite = y midSite
    · exact (if_pos hh).trans (if_pos (congrArg e0 hh)).symm
    · exact (if_neg hh).trans (if_neg (fun hf => hh (e0.injective hf))).symm
  rw [he]
  exact H
end TapWireCost

namespace TapWireCost
open Sect TapConvexWire TapJointConvexity
universe u
variable {K : Type u} [Field K] {A : Type} [Fintype A]

theorem right_wire_cost (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    (x : Sites A → Point) (r l : ℕ) (hl : l ≤ r)
    (h : x midSite ≠ x rightSite) :
    Q (Sites A) x (typed (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l)) (fun y => delta (y midSite) (y rightSite))) =
      (↑(distance (x midSite) (x rightSite) * Real.log (r.choose l:ℝ)):EReal) := by
  classical
  let X := Grade r l
  let e0 : X ≃ Fin (r.choose l) := (Fintype.equivFin X).trans (finCongr (grade_card r l))
  letI : Nonempty X := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hl)
  letI (s : Sites A) : Nonempty (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) s) := by
    rcases s with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact ⟨()⟩
    · exact inferInstanceAs (Nonempty X)
    · exact inferInstanceAs (Nonempty X)
  let e (i : Fin 2) : Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) (if i=0 then midSite else rightSite) ≃ Fin (r.choose l) := by
    exact (Equiv.cast (by by_cases h : i=0 <;> simp [h]; all_goals rfl)).trans e0
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then midSite else rightSite) ≠ j) :
      Subsingleton (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj 0 rfl).elim
    · exact (hj 1 rfl).elim
  have H := typed_padded_value Q hreg ho hQ x midSite rightSite h (r.choose l) (Nat.choose_pos hl)
    (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l)) e hother
  have he : (fun y : ∀ j, Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) j => delta (K:=K) (y midSite) (y rightSite)) =
    (fun y => @ite K (e 0 (y midSite)=e 1 (y rightSite)) (Classical.propDecidable _) 1 0) := by
    funext y
    unfold delta
    simp only [e]
    change (@ite K (y midSite=y rightSite) (Classical.propDecidable _) 1 0) =
      @ite K (e0 (y midSite)=e0 (y rightSite)) (Classical.propDecidable _) 1 0
    by_cases hh : y midSite = y rightSite
    · exact (if_pos hh).trans (if_pos (congrArg e0 hh)).symm
    · exact (if_neg hh).trans (if_neg (fun hf => hh (e0.injective hf))).symm
  rw [he]
  exact H
end TapWireCost

namespace TapWireCost
open Sect TapConvexWire TapJointConvexity
universe u
variable {K : Type u} [Field K] {A : Type} [Fintype A]

theorem full_wire_cost (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    (x : Sites A → Point) (r l : ℕ) (hl : l ≤ r)
    (h : x leftSite ≠ x rightSite) :
    Q (Sites A) x (typed (Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l)) (fun y => delta (y leftSite) (y rightSite))) =
      (↑(distance (x leftSite) (x rightSite) * Real.log (r.choose l:ℝ)):EReal) := by
  classical
  let X := Grade r l
  let e0 : X ≃ Fin (r.choose l) := (Fintype.equivFin X).trans (finCongr (grade_card r l))
  letI : Nonempty X := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hl)
  letI (s : Sites A) : Nonempty (Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l) s) := by
    rcases s with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact inferInstanceAs (Nonempty X)
    · exact ⟨()⟩
    · exact inferInstanceAs (Nonempty X)
  let e (i : Fin 2) : Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l) (if i=0 then leftSite else rightSite) ≃ Fin (r.choose l) := by
    exact (Equiv.cast (by by_cases h : i=0 <;> simp [h]; all_goals rfl)).trans e0
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then leftSite else rightSite) ≠ j) :
      Subsingleton (Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l) j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact (hj 0 rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj 1 rfl).elim
  have H := typed_padded_value Q hreg ho hQ x leftSite rightSite h (r.choose l) (Nat.choose_pos hl)
    (Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l)) e hother
  have he : (fun y : ∀ j, Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l) j => delta (K:=K) (y leftSite) (y rightSite)) =
    (fun y => @ite K (e 0 (y leftSite)=e 1 (y rightSite)) (Classical.propDecidable _) 1 0) := by
    funext y
    unfold delta
    simp only [e]
    change (@ite K (y leftSite=y rightSite) (Classical.propDecidable _) 1 0) =
      @ite K (e0 (y leftSite)=e0 (y rightSite)) (Classical.propDecidable _) 1 0
    by_cases hh : y leftSite = y rightSite
    · exact (if_pos hh).trans (if_pos (congrArg e0 hh)).symm
    · exact (if_neg hh).trans (if_neg (fun hf => hh (e0.injective hf))).symm
  rw [he]
  exact H
end TapWireCost

namespace TapMinusWire
open Sect TapJointConvexity TapConvexWire
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (priority := 2000) (A : Type) : DecidableEq (Sites A) := Classical.decEq _

def minusSource {A : Type} (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1)) j) : K :=
  U (fun j => w (Sum.inl j)) (w leftSite).1 *
    delta (w leftSite).2 (w midSite).1 * delta (w midSite).2 (w rightSite)

def minusTarget {A : Type} (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1)) j) : K :=
  ∑ j : Fin r, U (fun j => w (Sum.inl j)) j *
    (creation (K:=K) (w midSite) l * contraction (K:=K) j l) (w rightSite) (w leftSite)

def minusMap {A : Type} (d : A → Nat) (r l : Nat) :
    ∀ j : Sites A, Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1)) j →
      Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1)) j → K :=
  fun j => match j with
  | Sum.inl _ => fun u v => delta u v
  | Sum.inr (Sum.inl _) => fun s v => contraction v.1 l v.2 s
  | Sum.inr (Sum.inr (Sum.inl _)) => fun i v => creation i l v.2 v.1
  | Sum.inr (Sum.inr (Sum.inr _)) => fun t v => delta t v

theorem minus_entries {A : Type} (d : A → Nat) (r l : Nat)
    (j : Sites A) (y : Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1)) j)
    (x : Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1)) j) :
    minusMap (K:=K) d r l j y x = 0 ∨ minusMap (K:=K) d r l j y x = 1 ∨ minusMap (K:=K) d r l j y x = -1 := by
  rcases j with j|(_|(_|_))
  · change delta (K:=K) y x = 0 ∨ delta y x = 1 ∨ delta y x = -1
    unfold delta; split <;> simp
  · exact contraction_integral x.1 y.val x.2.val
  · exact creation_integral y x.1.val x.2.val
  · change delta (K:=K) y x = 0 ∨ delta y x = 1 ∨ delta y x = -1
    unfold delta; split <;> simp

theorem minus_factor {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1)) j) :
    minusTarget d U w = ∑ x : ∀ j, Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1)) j,
      minusSource d U x * ∏ j, minusMap d r l j (w j) (x j) := by
  classical
  rw [sum_tuple d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1))]
  simp only [minusTarget,minusSource,minusMap,tuple,Fintype.prod_sum_type,Fintype.prod_unique,prod_delta]
  simp only [Fintype.sum_prod_type]
  have hh (a : ∀ j, Fin (d j)) : (∏ j, delta (K:=K) (w (Sum.inl j)) (a j)) =
      delta (fun j => w (Sum.inl j)) a := prod_delta d _ _
  simp_rw [hh]
  symm
  let a0 : ∀ j, Fin (d j) := fun j => w (Sum.inl j)
  let s0 : Grade r (l+1) := w leftSite
  let i0 : Fin r := w midSite
  let t0 : Grade r (l+1) := w rightSite
  change (∑ a, ∑ j, ∑ v, ∑ b, ∑ u, ∑ t,
    U a j * delta v b * delta u t *
      (delta a0 a * (contraction j l v s0 * (creation i0 l u b * delta t0 t)))) = _
  calc
    _ = ∑ a, delta a0 a * ∑ j, ∑ v, ∑ b, delta v b * ∑ u, ∑ t,
      delta t0 t * (delta u t * (U a j * contraction j l v s0 * creation i0 l u b)) := by
        simp_rw [Finset.mul_sum]
        repeat' (apply Finset.sum_congr rfl; intro _ _)
        ring
    _ = ∑ j : Fin r, ∑ v : Grade r l, ∑ u : Grade r (l+1),
      delta u t0 * (U a0 j * contraction j l v s0 * creation i0 l u v) := by
      simp_rw [sum_delta]
    _ = ∑ j : Fin r, ∑ v : Grade r l,
      U a0 j * contraction j l v s0 * creation i0 l t0 v := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [show ∀ u : Grade r (l+1), delta (K:=K) u t0 = delta t0 u from fun u => by simp [delta,eq_comm]]
      rw [sum_delta]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ v : Grade r l, U a0 j * contraction j l v s0 * creation i0 l t0 v) =
        U a0 j * (creation (K:=K) i0 l * contraction (K:=K) j l) t0 s0
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem minus_restrict {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) :
    let T := typed (Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1))) (minusSource d U)
    let V := typed (Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1))) (minusTarget d U)
    ∃ L : Sect.LocalMaps (Sites A) T V, Sect.takesTo (Sites A) T V L ∧
      ∀ v : AbsoluteValue K Real, Sect.integralMaps (Sites A) v T V L := by
  classical
  dsimp only
  refine ⟨fun i y x => minusMap d r l i ((Fintype.equivFin _).symm y) ((Fintype.equivFin _).symm x), ?_, ?_⟩
  · exact typed_map _ _ _ _ _ (minus_factor (l:=l) d U)
  · intro v
    apply typed_integral
    intro i y x
    rcases minus_entries (K:=K) d r l i y x with h|h|h <;> rw [h] <;> simp

abbrev MinusBase {A : Type} (d : A → Nat) (r : Nat) := Fam d (Fin r) Unit Unit
def minusProductEquiv {A : Type} (d : A → Nat) (r l : Nat) (j : Sites A) :
    Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1)) j ≃
      (MinusBase d r j × WireLeft A r l j) × WireRight A r l j := by
  rcases j with j|(_|(_|_))
  · change Fin (d j) ≃ ((Fin (d j) × Fin 1) × Fin 1)
    exact ⟨fun a => ((a,0),0),fun z => z.1.1,fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩
      have hb : b = 0 := Subsingleton.elim _ _
      have hc : c = 0 := Subsingleton.elim _ _
      subst b; subst c; rfl⟩
  · exact ⟨fun a => ((a.1,a.2),()),fun z => z.1,fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩; cases c; rfl⟩
  · exact ⟨fun a => (((),a.1),a.2),fun z => (z.1.2,z.2),fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩; cases a; rfl⟩
  · exact ⟨fun a => (((),()),a),fun z => z.2,fun _ => rfl,fun z => by
      rcases z with ⟨⟨a,b⟩,c⟩; cases a; cases b; rfl⟩

theorem minus_value (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point) :
    let T := typed (MinusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1))) (minusSource d U)
    Q (Sites A) x V = Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  let B := MinusBase d r
  let C := WireLeft A r l
  let D := WireRight A r l
  let F := Fam d (Fin r × Grade r l) (Grade r l × Grade r (l+1)) (Grade r (l+1))
  let t (y : ∀ j, B j) := U (fun j => y (Sum.inl j)) (y leftSite)
  let w₀ (y : ∀ j, C j) : K := delta (y leftSite) (y midSite)
  let w₁ (y : ∀ j, D j) : K := delta (y midSite) (y rightSite)
  let g (z : ∀ j, (B j × C j) × D j) := t (fun j => (z j).1.1) * w₀ (fun j => (z j).1.2) * w₁ (fun j => (z j).2)
  have h : Q (Sites A) x (typed (fun j => (B j × C j) × D j) g) = Q (Sites A) x (typed F (minusSource d U)) := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (minusProductEquiv d r l)
    intro y
    rfl
  change Q (Sites A) x (typed F (minusSource d U)) =
    Q (Sites A) x (typed B t) + Q (Sites A) x (typed C w₀) + Q (Sites A) x (typed D w₁)
  rw [← h]
  exact (typed_product_value Q hr ho hp x (fun j => B j × C j) D
      (fun z => t (fun j => (z j).1) * w₀ (fun j => (z j).2)) w₁).trans
        (congrArg (fun a => a + Q (Sites A) x (typed D w₁)) (typed_product_value Q hr ho hp x B C t w₀))

theorem minus_bound (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point)
    (hx : Function.Injective x) :
    let T := typed (MinusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1))) (minusTarget d U)
    Q (Sites A) x V ≤ Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  classical
  dsimp only
  obtain ⟨M,hM,hint⟩ := minus_restrict (l:=l) d U
  have h := minus_value Q hr ho hp d (l:=l) U x
  dsimp only at h
  rw [← h]
  rcases ho with hg|⟨p,v,param,hp,ht,hna,hv,hgeom⟩
  · exact (hg (Sites A) x).1 hx _ _ _ hM
  · exact (hgeom (Sites A) x).1 hx _ _ _ (hint v) hM

end TapMinusWire

namespace TapMinusWire
open Sect SectRestriction TapConvexWire TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def regroupCoord {J L : Type} [Fintype J] (f : J → L) (T : Tensor J K) :
    ((j : J) → Fin (T.1 j)) ≃ ((l : L) → Fin ((regroup J L f T).1 l)) where
  toFun x l := blockEquiv J L f T l (fun j => x j.val)
  invFun y j := (blockEquiv J L f T (f j)).symm (y (f j)) ⟨j,rfl⟩
  left_inv x := by
    funext j
    change (blockEquiv J L f T (f j)).symm ((blockEquiv J L f T (f j)) _) ⟨j,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext l
    apply (blockEquiv J L f T l).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    obtain ⟨j,hj⟩ := j
    subst l
    rfl

def regroupMap {J L : Type} [Fintype J] (f : J → L) (T U : Tensor J K)
    (M : LocalMaps J T U) : LocalMaps L (regroup J L f T) (regroup J L f U) :=
  fun l y x => ∏ j : {j : J // f j = l},
    M j.val ((blockEquiv J L f U l).symm y j) ((blockEquiv J L f T l).symm x j)

theorem group_prod {J L : Type} [Fintype J] [Fintype L] (f : J → L) (a : J → K) :
    (∏ l : L, ∏ j : {j : J // f j = l}, a j.val) = ∏ j, a j := by
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv f) _ _ (fun _ => rfl)

theorem regroupMap_prod {J L : Type} [Fintype J] [Fintype L] (f : J → L)
    (T U : Tensor J K) (M : LocalMaps J T U)
    (x : ∀ j, Fin (T.1 j)) (y : ∀ j, Fin (U.1 j)) :
    (∏ l, regroupMap f T U M l (regroupCoord f U y l) (regroupCoord f T x l)) =
      ∏ j, M j (y j) (x j) := by
  unfold regroupMap
  have h (l : L) : (∏ j : {j : J // f j = l},
      M j.val ((blockEquiv J L f U l).symm (regroupCoord f U y l) j)
        ((blockEquiv J L f T l).symm (regroupCoord f T x l) j)) =
      ∏ j : {j : J // f j = l}, M j.val (y j.val) (x j.val) := by
    apply Finset.prod_congr rfl
    intro j _
    change M j.val ((blockEquiv J L f U l).symm (blockEquiv J L f U l _) j)
      ((blockEquiv J L f T l).symm (blockEquiv J L f T l _) j) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp_rw [h]
  exact group_prod f (fun j => M j (y j) (x j))

theorem regroup_eval {J L : Type} [Fintype J] (f : J → L) (T : Tensor J K)
    (x : ∀ j, Fin (T.1 j)) : (regroup J L f T).2 (regroupCoord f T x) = T.2 x :=
  congrArg T.2 ((regroupCoord f T).left_inv x)

theorem regroupMap_takesTo {J L : Type} [Fintype J] [Fintype L] (f : J → L)
    (T U : Tensor J K) (M : LocalMaps J T U) (h : takesTo J T U M) :
    takesTo L (regroup J L f T) (regroup J L f U) (regroupMap f T U M) := by
  intro y
  obtain ⟨y,rfl⟩ := (regroupCoord f U).surjective y
  rw [regroup_eval, h]
  apply Fintype.sum_equiv (regroupCoord f T)
  intro x
  rw [regroup_eval, regroupMap_prod]

theorem regroupMap_integral {J L : Type} [Fintype J] (f : J → L)
    (T U : Tensor J K) (M : LocalMaps J T U) (v : AbsoluteValue K Real)
    (hv : integralMaps J v T U M) : integralMaps L v (regroup J L f T) (regroup J L f U) (regroupMap f T U M) := by
  intro l y x
  unfold regroupMap
  rw [map_prod]
  have hprod (s : Finset {j : J // f j = l}) : (∏ j ∈ s,
      v (M j.val ((blockEquiv J L f U l).symm y j) ((blockEquiv J L f T l).symm x j))) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact mul_le_one₀ (hv _ _ _) (Finset.prod_nonneg (fun _ _ => v.nonneg _)) ih
  exact hprod Finset.univ

theorem allplace_maps {Q : QType K} (hr : QRegroup Q) (ho : QOps Q)
    {J : Type} [Fintype J] (x : J → Point) (T U : Tensor J K)
    (M : LocalMaps J T U) (h : takesTo J T U M)
    (hv : ∀ v : AbsoluteValue K Real, integralMaps J v T U M) :
    Q J x U ≤ Q J x T := by
  let L := Set.range x
  letI : Finite L := (Set.finite_range x).to_subtype
  letI : Fintype L := Fintype.ofFinite _
  let f : J → L := fun j => ⟨x j,⟨j,rfl⟩⟩
  let y : L → Point := Subtype.val
  rw [← hr J L x y f (fun _ => rfl) U, ← hr J L x y f (fun _ => rfl) T]
  rcases ho with hg|⟨p,v,param,hp,ht,hna,hv',hgeom⟩
  · exact (hg L y).1 Subtype.val_injective _ _ _ (regroupMap_takesTo f T U M h)
  · exact (hgeom L y).1 Subtype.val_injective _ _ _ (regroupMap_integral f T U M v (hv v))
      (regroupMap_takesTo f T U M h)

theorem plus_bound_all (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point) :
    let T := typed (PlusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Grade r l) (Fin r) (Grade r l)) (plusTarget d U)
    Q (Sites A) x V ≤ Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  classical
  dsimp only
  obtain ⟨M,hM,hint⟩ := plus_restrict (l:=l) d U
  have h := plus_value Q hr ho hp d (l:=l) U x
  dsimp only at h
  rw [← h]
  exact allplace_maps hr ho x _ _ M hM hint

end TapMinusWire

namespace TapMinusWire
open Sect TapConvexWire TapJointConvexity
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

theorem minus_bound_all (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Point) :
    let T := typed (MinusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite))
    let W₀ := typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))
    let W₁ := typed (WireRight A r l) (fun y => delta (y midSite) (y rightSite))
    let V := typed (Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1))) (minusTarget d U)
    Q (Sites A) x V ≤ Q (Sites A) x T + Q (Sites A) x W₀ + Q (Sites A) x W₁ := by
  classical
  dsimp only
  obtain ⟨M,hM,hint⟩ := minus_restrict (l:=l) d U
  have h := minus_value Q hr ho hp d (l:=l) U x
  dsimp only at h
  rw [← h]
  exact allplace_maps hr ho x _ _ M hM hint

theorem target_split {A : Type} (d : A → Nat) {r l : Nat}
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (w : ∀ j, Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1)) j) :
    U (fun j => w (Sum.inl j)) (w midSite) * delta (w leftSite) (w rightSite) =
      plusTarget (l:=l+1) d U w + minusTarget (l:=l) d U w := by
  classical
  unfold plusTarget minusTarget
  have h := slice_decomp (r:=r) l (U (fun j => w (Sum.inl j))) (w midSite) (w rightSite) (w leftSite)
  rw [← h]
  let a : Grade r (l+1) := w leftSite
  let b : Grade r (l+1) := w rightSite
  let c : K := U (fun j => w (Sum.inl j)) (w midSite)
  change c * (@ite K (a=b) (Classical.propDecidable _) 1 0) = (if b=a then c else 0)
  by_cases he : b=a
  · rw [if_pos he, if_pos he.symm, mul_one]
  · rw [if_neg he, if_neg (Ne.symm he), mul_zero]

end TapMinusWire

namespace TapMotionFinish
open Sect SectRestriction TapConvexWire TapWireCost TapMinusWire
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

def padGenBlock {I L : Type} [Fintype I] (p : I → L) (hp : Function.Injective p)
    (A : I → Type) [∀ i, Fintype (A i)] (B : L → Type) [∀ j, Nonempty (B j)]
    (e : ∀ i, B (p i) ≃ A i)
    (hother : ∀ j, (∀ i, p i ≠ j) → Subsingleton (B j))
    (f : (∀ i, A i) → K) (j : L) :
    B j ≃ Block I L p (typed A f) j := by
  classical
  let F := fun x : B j => fun i : {i : I // p i=j} =>
    Fintype.equivFin (A i.val) (e i.val (cast (congrArg B i.property.symm) x))
  apply Equiv.ofBijective F
  constructor
  · intro x y h
    by_cases hex : ∃ i : I, p i=j
    · obtain ⟨i,hi⟩ := hex
      have hh := congrFun h ⟨i,hi⟩
      have hz := (e i).injective ((Fintype.equivFin (A i)).injective hh)
      exact (Equiv.cast (congrArg B hi.symm)).injective hz
    · haveI := hother j (fun i h => hex ⟨i,h⟩)
      exact Subsingleton.elim _ _
  · intro z
    by_cases hex : ∃ i : I, p i=j
    · obtain ⟨i,hi⟩ := hex
      let x : B j := cast (congrArg B hi) ((e i).symm ((Fintype.equivFin (A i)).symm (z ⟨i,hi⟩)))
      refine ⟨x,?_⟩
      funext i'
      have hEq : i' = ⟨i,hi⟩ := Subtype.ext (hp (i'.property.trans hi.symm))
      subst i'
      simp [F,x]
    · refine ⟨Classical.choice inferInstance,?_⟩
      funext i
      exact (hex ⟨i.val,i.property⟩).elim

theorem typed_pad_general (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q)
    {I L : Type} [Fintype I] [Fintype L]
    (x : I → Sect.Point) (y : L → Sect.Point) (p : I → L) (hp : Function.Injective p)
    (hpos : ∀ i, y (p i) = x i)
    (A : I → Type) [∀ i, Fintype (A i)] (B : L → Type) [∀ j, Nonempty (B j)]
    [∀ j, Fintype (B j)]
    (e : ∀ i, B (p i) ≃ A i)
    (hother : ∀ j, (∀ i, p i ≠ j) → Subsingleton (B j))
    (f : (∀ i, A i) → K) (g : (∀ j, B j) → K)
    (hg : ∀ z, g z = f (fun i => e i (z (p i)))) :
    Q L y (typed B g) = Q I x (typed A f) := by
  let T := typed A f
  let U := typed B g
  have hval : Q L y U = Q L y (regroup I L p T) := by
    refine coordinate_equiv hreg ho y (regroup I L p T) U
      (fun j => (Fintype.equivFin (B j)).symm.trans
        ((padGenBlock p hp A B e hother f j).trans (blockEquiv I L p T j))) ?_
    intro z
    let z0 := fun j => (Fintype.equivFin (B j)).symm (z j)
    change g z0 = _
    rw [hg]
    apply congrArg f
    funext i
    change e i (z0 (p i)) = (Fintype.equivFin (A i)).symm
      ((blockEquiv I L p T (p i)).symm
        ((blockEquiv I L p T (p i)) (padGenBlock p hp A B e hother f (p i) (z0 (p i)))) ⟨i,rfl⟩)
    rw [Equiv.symm_apply_apply]
    change _ = (Fintype.equivFin (A i)).symm (Fintype.equivFin (A i) _)
    exact (Equiv.symm_apply_apply _ _).symm
  exact hval.trans (hreg I L x y p hpos T)

abbrev BaseFam {A : Type} (d : A → Nat) (r : Nat) : Sum A Unit → Type :=
    Sum.elim (fun j => Fin (d j)) (fun _ => Fin r)
instance {A : Type} (d : A → Nat) (r : Nat) (j : Sum A Unit) :
    Fintype (BaseFam d r j) := by
  cases j <;> exact inferInstanceAs (Fintype (Fin _))
def baseValue (Q : QType K) {A : Type} [Fintype A] (d : A → Nat) (r : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K) (x : A → Sect.Point) (z : Sect.Point) : EReal :=
  Q (Sum A Unit) (Sum.elim x (fun _ => z))
    (typed (BaseFam d r) (fun y => U (fun j => y (Sum.inl j)) (y (Sum.inr ()))))

theorem base_nonzero {A : Type} [Fintype A] (d : A → Nat) (r : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) :
    Sect.nonzero (Sum A Unit) (typed (BaseFam d r) (fun y => U (fun j => y (Sum.inl j)) (y (Sum.inr ())))) := by
  obtain ⟨a,i,hi⟩ := hU
  let z : ∀ j, BaseFam d r j := fun j => match j with
    | Sum.inl j => a j
    | Sum.inr _ => i
  refine ⟨fun j => Fintype.equivFin (BaseFam d r j) (z j),?_⟩
  change U (fun j => (Fintype.equivFin (BaseFam d r (Sum.inl j))).symm
    (Fintype.equivFin _ (z (Sum.inl j)))) ((Fintype.equivFin (BaseFam d r (Sum.inr ()))).symm (Fintype.equivFin _ (z (Sum.inr ())))) ≠ 0
  simp only [Equiv.symm_apply_apply]
  exact hi

def pLeft {A : Type} : Sum A Unit → Sites A := Sum.elim Sum.inl (fun _ => leftSite)
def pRight {A : Type} : Sum A Unit → Sites A := Sum.elim Sum.inl (fun _ => rightSite)
theorem pLeft_inj {A : Type} : Function.Injective (pLeft (A:=A)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [pLeft]
theorem pRight_inj {A : Type} : Function.Injective (pRight (A:=A)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [pRight]

abbrev LeftBase {A : Type} (d : A → Nat) (r : Nat) := Fam d (Fin r) Unit Unit
abbrev RightBase {A : Type} (d : A → Nat) (r : Nat) := Fam d Unit Unit (Fin r)
abbrev FullWire (A : Type) (r : Nat) := Fam (fun _ : A => 1) (Fin r) Unit (Fin r)

theorem left_base_value (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : Sites A → Sect.Point) :
    Q (Sites A) x (typed (LeftBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite))) =
      baseValue Q d r U (fun j => x (Sum.inl j)) (x leftSite) := by
  classical
  obtain ⟨a,i,hi⟩ := hU
  letI (j : Sites A) : Nonempty (LeftBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact ⟨a j⟩
    · exact ⟨i⟩
    · exact ⟨()⟩
    · exact ⟨()⟩
  let e (j : Sum A Unit) : LeftBase d r (pLeft j) ≃ BaseFam d r j := by
    cases j <;> exact Equiv.refl _
  have hother (j : Sites A) (hj : ∀ i, pLeft i ≠ j) : Subsingleton (LeftBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact (hj (Sum.inl j) rfl).elim
    · exact (hj (Sum.inr ()) rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
    · exact inferInstanceAs (Subsingleton Unit)
  apply typed_pad_general Q hreg ho _ _ pLeft pLeft_inj _ (BaseFam d r) (LeftBase d r) e hother
  · intro z; rfl
  · intro j; cases j <;> rfl

theorem right_base_value (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : Sites A → Sect.Point) :
    Q (Sites A) x (typed (RightBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite))) =
      baseValue Q d r U (fun j => x (Sum.inl j)) (x rightSite) := by
  classical
  obtain ⟨a,i,hi⟩ := hU
  letI (j : Sites A) : Nonempty (RightBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact ⟨a j⟩
    · exact ⟨()⟩
    · exact ⟨()⟩
    · exact ⟨i⟩
  let e (j : Sum A Unit) : RightBase d r (pRight j) ≃ BaseFam d r j := by
    cases j <;> exact Equiv.refl _
  have hother (j : Sites A) (hj : ∀ i, pRight i ≠ j) : Subsingleton (RightBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact (hj (Sum.inl j) rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj (Sum.inr ()) rfl).elim
  apply typed_pad_general Q hreg ho _ _ pRight pRight_inj _ (BaseFam d r) (RightBase d r) e hother
  · intro z; rfl
  · intro j; cases j <;> rfl

theorem ordinary_wire_cost (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (r : Nat) (hr : 0<r) (x : Sites A → Sect.Point)
    (h : x leftSite ≠ x rightSite) :
    Q (Sites A) x (typed (FullWire A r) (fun y => delta (y leftSite) (y rightSite))) =
      (↑(distance (x leftSite) (x rightSite) * Real.log (r:ℝ)):EReal) := by
  classical
  letI (j : Sites A) : Nonempty (FullWire A r j) := by
    rcases j with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact ⟨⟨0,hr⟩⟩
    · exact ⟨()⟩
    · exact ⟨⟨0,hr⟩⟩
  let e (i : Fin 2) : FullWire A r (if i=0 then leftSite else rightSite) ≃ Fin r := by
    exact (Equiv.cast (by by_cases hi : i=0 <;> simp [hi]; all_goals rfl))
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then leftSite else rightSite) ≠ j) :
      Subsingleton (FullWire A r j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact (hj 0 rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj 1 rfl).elim
  exact typed_padded_value Q hreg ho hQ x leftSite rightSite h r hr (FullWire A r) e hother

end TapMotionFinish

namespace TapMotionFinish
open Sect SectRestriction TapConvexWire TapWireCost TapMinusWire
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (priority := 2000) (A : Type) : DecidableEq (Sites A) := Classical.decEq _
abbrev MoveSrc {A : Type} (d : A → Nat) (r : Nat) := Fam d (Fin r × Fin r) Unit (Fin r)
def moveSource {A : Type} (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (y : ∀ j, MoveSrc d r j) : K :=
  U (fun j => y (Sum.inl j)) (y leftSite).1 * delta (y leftSite).2 (y rightSite)
def moveTarget {A : Type} (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (y : ∀ j, RightBase d r j) : K := U (fun j => y (Sum.inl j)) (y rightSite)
def moveMap {A : Type} (d : A → Nat) (r : Nat) :
    ∀ j : Sites A, RightBase d r j → MoveSrc d r j → K :=
  fun j => match j with
  | Sum.inl _ => fun u v => delta u v
  | Sum.inr (Sum.inl _) => fun _ v => delta v.1 v.2
  | Sum.inr (Sum.inr (Sum.inl _)) => fun _ _ => 1
  | Sum.inr (Sum.inr (Sum.inr _)) => fun u v => delta u v

theorem move_entries {A : Type} (d : A → Nat) (r : Nat) (j : Sites A)
    (y : RightBase d r j) (x : MoveSrc d r j) :
    moveMap (K:=K) d r j y x = 0 ∨ moveMap (K:=K) d r j y x = 1 := by
  rcases j with j|(_|(_|_))
  · change delta (K:=K) y x = 0 ∨ delta y x = 1
    unfold delta; split <;> simp
  · change delta (K:=K) x.1 x.2 = 0 ∨ delta x.1 x.2 = 1
    unfold delta; split <;> simp
  · exact Or.inr rfl
  · change delta (K:=K) y x = 0 ∨ delta y x = 1
    unfold delta; split <;> simp

theorem move_factor {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) (r : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K) (w : ∀ j, RightBase d r j) :
    moveTarget d r U w = ∑ x : ∀ j, MoveSrc d r j,
      moveSource d r U x * ∏ j, moveMap d r j (w j) (x j) := by
  classical
  rw [sum_tuple d (Fin r × Fin r) Unit (Fin r)]
  simp only [moveTarget,moveSource,moveMap,tuple,Fintype.prod_sum_type,Fintype.prod_unique,Fintype.sum_unique,Fintype.sum_prod_type,mul_one,one_mul]
  have hh (a : ∀ j, Fin (d j)) : (∏ j, delta (K:=K) (w (Sum.inl j)) (a j)) =
      delta (fun j => w (Sum.inl j)) a := prod_delta d _ _
  simp_rw [hh]
  symm
  let a0 : ∀ j, Fin (d j) := fun j => w (Sum.inl j)
  let i0 : Fin r := w rightSite
  change (∑ a, ∑ x, ∑ y, ∑ z, U a x * delta y z * (delta a0 a * (delta x y * delta i0 z))) = U a0 i0
  calc
    _ = ∑ a, delta a0 a * ∑ x, U a x * ∑ y, delta x y * ∑ z, delta y z * delta i0 z := by
      simp_rw [Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring
    _ = _ := by
      simp_rw [sum_delta]
      have he (a : ∀ j, Fin (d j)) (i : Fin r) : U a i * delta (K:=K) i0 i = delta i0 i * U a i := mul_comm _ _
      simp_rw [he,sum_delta]

theorem move_restrict {A : Type} [Fintype A] [DecidableEq A] (d : A → Nat) (r : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K) :
    let T := typed (MoveSrc d r) (moveSource d r U)
    let V := typed (RightBase d r) (moveTarget d r U)
    ∃ L : Sect.LocalMaps (Sites A) T V, Sect.takesTo (Sites A) T V L ∧
      ∀ v : AbsoluteValue K Real, Sect.integralMaps (Sites A) v T V L := by
  classical
  dsimp only
  refine ⟨fun i y x => moveMap d r i ((Fintype.equivFin _).symm y) ((Fintype.equivFin _).symm x), ?_, ?_⟩
  · exact typed_map _ _ _ _ _ (move_factor d r U)
  · intro v
    apply typed_integral
    intro i y x
    rcases move_entries (K:=K) d r i y x with h|h <;> rw [h] <;> simp

def moveProdEquiv {A : Type} (d : A → Nat) (r : Nat) (j : Sites A) :
    MoveSrc d r j ≃ LeftBase d r j × FullWire A r j := by
  rcases j with j|(_|(_|_))
  · change Fin (d j) ≃ Fin (d j) × Fin 1
    exact ⟨fun a => (a,0),Prod.fst,fun _=>rfl,fun z=>by
      rcases z with ⟨a,b⟩
      have hb : b=0 := Subsingleton.elim _ _
      subst b; rfl⟩
  · exact Equiv.refl _
  · exact ⟨fun _ => ((),()),fun _ => (),fun a => by cases a; rfl,fun z => by rcases z with ⟨a,b⟩; cases a; cases b; rfl⟩
  · exact ⟨fun a => ((),a),Prod.snd,fun _ => rfl,fun z => by rcases z with ⟨a,b⟩; cases a; rfl⟩

theorem move_value (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (x : Sites A → Sect.Point) :
    Q (Sites A) x (typed (MoveSrc d r) (moveSource d r U)) =
      Q (Sites A) x (typed (LeftBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite))) +
      Q (Sites A) x (typed (FullWire A r) (fun y => delta (y leftSite) (y rightSite))) := by
  let B := LeftBase d r
  let C := FullWire A r
  let t (y : ∀ j, B j) := U (fun j => y (Sum.inl j)) (y leftSite)
  let w (y : ∀ j, C j) : K := delta (y leftSite) (y rightSite)
  let g (z : ∀ j, B j × C j) := t (fun j => (z j).1) * w (fun j => (z j).2)
  have he : Q (Sites A) x (typed (fun j => B j × C j) g) =
      Q (Sites A) x (typed (MoveSrc d r) (moveSource d r U)) := by
    apply typed_equiv_value Q hreg ho x _ _ _ _ (moveProdEquiv d r)
    intro z
    rfl
  rw [← he]
  exact typed_product_value Q hreg ho hQ x B C t w

theorem move_one_bound (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point) (p q : Sect.Point) :
    baseValue Q d r U x q ≤ baseValue Q d r U x p +
      (↑(distance p q * Real.log (r:ℝ)):EReal) := by
  classical
  by_cases he : p=q
  · subst q
    have hz : (⟨p.1-p.1,p.2-p.2⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    unfold distance
    rw [hz,norm_zero,zero_mul,EReal.coe_zero,add_zero]
  · let y : Sites A → Sect.Point := Sum.elim x (Sum.elim (fun _=>p) (Sum.elim (fun _=>p) (fun _=>q)))
    obtain ⟨M,hM,hint⟩ := move_restrict d r U
    have hh := allplace_maps hreg ho y _ _ M hM hint
    rw [move_value Q hreg ho hQ] at hh
    rw [left_base_value Q hreg ho _ _ _ hU,ordinary_wire_cost Q hreg ho hQ _ (by
      obtain ⟨a,i,_⟩ := hU; exact Nat.zero_lt_of_lt i.isLt) _ he] at hh
    change Q (Sites A) y (typed (RightBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite))) ≤ _ at hh
    rw [right_base_value Q hreg ho _ _ _ hU] at hh
    exact hh

end TapMotionFinish

namespace TapMotionFinish
open Sect TapWireCost
open scoped BigOperators Topology
universe u
variable {K : Type u} [Field K]

def realBase (Q : QType K) {A : Type} [Fintype A] (d : A → Nat) (r : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K) (x : A → Sect.Point) (p : Sect.Point) :=
  (baseValue Q d r U x p).toReal

theorem base_coe (Q : QType K) (hQ : QProps Q) {A : Type} [Fintype A]
    (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point) (p : Sect.Point) :
    ((realBase Q d r U x p : Real) : EReal) = baseValue Q d r U x p := by
  exact EReal.coe_toReal
    (SectRestriction.Q_ne_top_bot hQ _ _ (base_nonzero d r U hU)).1
    (SectRestriction.Q_ne_top_bot hQ _ _ (base_nonzero d r U hU)).2

theorem distance_symm (p q : Sect.Point) : distance p q = distance q p := by
  unfold distance
  rw [show (⟨q.1-p.1,q.2-p.2⟩ : ℂ) = -(⟨p.1-q.1,p.2-q.2⟩ : ℂ) by
    apply Complex.ext <;> simp <;> ring, norm_neg]

theorem one_leg_lipschitz (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point) (p q : Sect.Point) :
    |realBase Q d r U x p - realBase Q d r U x q| ≤ distance p q * Real.log (r:ℝ) := by
  have h1 := move_one_bound Q hreg ho hQ d r U hU x p q
  have h2 := move_one_bound Q hreg ho hQ d r U hU x q p
  rw [distance_symm q p] at h2
  rw [← base_coe Q hQ d r U hU x p,← base_coe Q hQ d r U hU x q,← EReal.coe_add] at h1 h2
  have ha : realBase Q d r U x q ≤ realBase Q d r U x p + distance p q*Real.log (r:ℝ) := by exact_mod_cast h1
  have hb : realBase Q d r U x p ≤ realBase Q d r U x q + distance p q*Real.log (r:ℝ) := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem distance_le_prod (p q : Sect.Point) : distance p q ≤ 2 * dist p q := by
  unfold distance
  have h : (⟨p.1-q.1,p.2-q.2⟩ : ℂ) =
      ((p.1-q.1:ℝ):ℂ) + ((p.2-q.2:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> simp
  rw [h]
  calc
    _ ≤ ‖((p.1-q.1:ℝ):ℂ)‖ + ‖((p.2-q.2:ℝ):ℂ)*Complex.I‖ := norm_add_le _ _
    _ = dist p.1 q.1 + dist p.2 q.2 := by
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Real.dist_eq]
    _ ≤ _ := by
      rw [Prod.dist_eq]
      linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem base_continuous (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point) :
    Continuous (realBase Q d r U x) := by
  have hr : 1≤r := by obtain ⟨a,i,_⟩ := hU; exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  apply (show LipschitzWith (Real.toNNReal (2*Real.log (r:ℝ))) (realBase Q d r U x) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  exact (one_leg_lipschitz Q hreg ho hQ d r U hU x p q).trans (by
    have hh := mul_le_mul_of_nonneg_right (distance_le_prod p q) hl
    nlinarith)

theorem midpoint_to_convex (f : Sect.Point → Real) (hf : Continuous f)
    (hmid : ∀ p q, f ((1/2:Real) • p + (1/2:Real) • q) ≤ (f p+f q)/2) :
    ConvexOn Real Set.univ f := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  let P (t : Real) : Sect.Point := (1-t) • p + t • q
  let g (t : Real) := f (P t) - ((1-t)*f p+t*f q)
  have hg : Continuous g := by unfold g P; fun_prop
  have h0 : g 0 = 0 := by simp [g,P]
  have h1 : g 1 = 0 := by simp [g,P]
  have hgmid (a b : Real) : g ((a+b)/2) ≤ (g a+g b)/2 := by
    have he : P ((a+b)/2) = (1/2:Real) • P a + (1/2:Real) • P b := by
      apply Prod.ext <;> simp [P] <;> ring
    have hh := hmid (P a) (P b)
    rw [← he] at hh
    unfold g
    linarith
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Set.Icc (0:Real) 1).Nonempty from ⟨0,by norm_num⟩) hg.continuousOn
  have hmax0 : g m ≤ 0 := by
    by_cases h : m ≤ 1/2
    · have he : 2*m ∈ Set.Icc (0:Real) 1 := ⟨by linarith [hm.1],by linarith⟩
      have h2 : g (2*m) ≤ g m := hmax he
      have hh := hgmid 0 (2*m)
      rw [show (0+2*m)/2 = m by ring,h0] at hh
      linarith
    · have he : 2*m-1 ∈ Set.Icc (0:Real) 1 := ⟨by linarith,by linarith [hm.2]⟩
      have h2 : g (2*m-1) ≤ g m := hmax he
      have hh := hgmid 1 (2*m-1)
      rw [show (1+(2*m-1))/2 = m by ring,h1] at hh
      linarith
  have hgb : g b ≤ 0 := (hmax ⟨hb,by linarith⟩).trans hmax0
  have ha' : 1-b=a := by linarith
  simpa [g,P,ha',sub_nonpos] using hgb

theorem base_midpoint (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point) (p q : Sect.Point)
    (W : Real)
    (hBound : ∀ (n l : Nat), 0<n → 1≤l → l<r^n →
      (n:Real)*realBase Q d r U x ((1/2:Real) • p+(1/2:Real) • q) + distance p q*Real.log ((r^n).choose l:Real) ≤
        max ((n:Real)*realBase Q d r U x q + distance p q/2*Real.log ((r^n).choose l:Real) + distance p q/2*Real.log ((r^n).choose (l+1):Real))
          ((n:Real)*realBase Q d r U x p + distance p q/2*Real.log ((r^n).choose l:Real) + distance p q/2*Real.log ((r^n).choose (l-1):Real)) + W*Real.log 2) :
    realBase Q d r U x ((1/2:Real) • p+(1/2:Real) • q) ≤
      (realBase Q d r U x p + realBase Q d r U x q)/2 := by
  have hr : 1≤r := by obtain ⟨a,i,_⟩ := hU; exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  by_cases h : r=1
  · have h1 := one_leg_lipschitz Q hreg ho hQ d r U hU x ((1/2:Real) • p+(1/2:Real) • q) p
    have h2 := one_leg_lipschitz Q hreg ho hQ d r U hU x ((1/2:Real) • p+(1/2:Real) • q) q
    simp [h] at h1 h2
    linarith
  · by_cases hp : p=q
    · subst q
      rw [← add_smul]
      norm_num
    · exact midpoint_amplified r (by omega) _ _ _ _ W (distance_pos hp)
        (one_leg_lipschitz Q hreg ho hQ d r U hU x p q) hBound
end TapMotionFinish

namespace TapMotionFinish
open Sect TapWireCost
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

def amplifiedEstimate (f : Sect.Point → Real) (r : Nat) (p q : Sect.Point) (W : Real) : Prop :=
  ∀ (n l : Nat), 0<n → 1≤l → l<r^n →
      (n:Real)*f ((1/2:Real) • p+(1/2:Real) • q) + distance p q*Real.log ((r^n).choose l:Real) ≤
        max ((n:Real)*f q + distance p q/2*Real.log ((r^n).choose l:Real) + distance p q/2*Real.log ((r^n).choose (l+1):Real))
          ((n:Real)*f p + distance p q/2*Real.log ((r^n).choose l:Real) + distance p q/2*Real.log ((r^n).choose (l-1):Real)) + W*Real.log 2

theorem base_convex (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point)
    (h : ∀ p q, ∃ W, amplifiedEstimate (realBase Q d r U x) r p q W) :
    ConvexOn Real Set.univ (realBase Q d r U x) := by
  apply midpoint_to_convex _ (base_continuous Q hreg ho hQ d r U hU x)
  intro p q
  obtain ⟨W,hW⟩ := h p q
  exact base_midpoint Q hreg ho hQ d r U hU x p q W hW

theorem base_jensen (Q : QType K) (hreg : QRegroup Q) (ho : QOps Q) (hQ : QProps Q)
    {A : Type} [Fintype A] (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : A → Sect.Point)
    (h : ∀ p q, ∃ W, amplifiedEstimate (realBase Q d r U x) r p q W)
    {I : Type} [Fintype I] (w : I → Real) (z : I → Sect.Point)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j,w j = 1) :
    realBase Q d r U x (∑ j, w j • z j) ≤ ∑ j, w j * realBase Q d r U x (z j) := by
  exact (base_convex Q hreg ho hQ d r U hU x h).map_sum_le (fun i _ => hw i) hs (fun i _ => Set.mem_univ _)

end TapMotionFinish

namespace TapMidpointFold
open Sect TapWireCost TapConvexWire TapJointConvexity TapMinusWire MeasureTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem width_nonneg_any {I : Type} [Fintype I] (x : I → Sect.Point) : 0≤Sect.width I x := by
  classical
  unfold Sect.width
  split
  · rename_i hn
    let i := hn.choose
    have hi := hn.choose_spec
    have hc : Continuous (fun θ : ℝ => (Finset.univ : Finset I).sup' hn (fun j => dot (x j) θ)) := by
      exact Continuous.finset_sup'_apply _ (fun j _ => continuous_const.mul Real.continuous_cos |>.add (continuous_const.mul Real.continuous_sin))
    have hd : Continuous (dot (x i)) := continuous_const.mul Real.continuous_cos |>.add (continuous_const.mul Real.continuous_sin)
    have hm := intervalIntegral.integral_mono_on (μ:=volume)
      (by positivity : (0:ℝ)≤2*Real.pi) (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun θ _ => Finset.le_sup' (fun j => dot (x j) θ) hi)
    rw [integral_dot] at hm
    exact mul_nonneg (by norm_num) hm
  · exact le_rfl

def coeffTensor {I : Type} (d : I → ℕ) (f : ((i : I) → Fin (d i)) → K) : Tensor I K := ⟨d,f⟩

theorem fold_two {I : Type} [Fintype I] [Nonempty I]
    (Q : QType K) (ho : QOps Q) (hp : QProps Q) (x : I → Sect.Point) (hx : Function.Injective x)
    (d : I → ℕ) (f g : ((i : I) → Fin (d i)) → K)
    (hn : nonzero I (coeffTensor d (f+g))) :
    Q I x (coeffTensor d (f+g)) ≤ max (Q I x (coeffTensor d f)) (Q I x (coeffTensor d g)) +
      ((Sect.width I x * Real.log 2 : ℝ) : EReal) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let H : Fin 2 → (((i : I) → Fin (d i)) → K) := ![f,g]
  have he : (∑ i,H i)=f+g := by simp [H,Fin.sum_univ_two]
  obtain ⟨i,hi,hfold⟩ := SectCompC.finite_fold Q x d hp hx (width_nonneg_any x)
    (fun a b => SectCompA.fold_mono Q ho x hx i₀ d a b) 2 H (by rw [he]; exact hn)
  have hmax : Q I x (coeffTensor d (H i)) ≤ max (Q I x (coeffTensor d f)) (Q I x (coeffTensor d g)) := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [he] at hfold
  have hfold' : Q I x (coeffTensor d (f+g)) ≤ Q I x (coeffTensor d (H i)) + ((Sect.width I x * Real.log 2 : ℝ) : EReal) := by exact_mod_cast hfold
  exact hfold'.trans (add_le_add hmax le_rfl)

theorem regroup_fold {I L : Type} [Fintype I] [Fintype L] [Nonempty L]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (x : I → Sect.Point) (z : L → Sect.Point) (hz : Function.Injective z)
    (i : I → L) (hi : ∀ j, z (i j)=x j)
    (d : I → ℕ) (f g : ((j : I) → Fin (d j)) → K)
    (hnz : nonzero I (coeffTensor d (f+g))) :
    Q I x (coeffTensor d (f+g)) ≤ max (Q I x (coeffTensor d f)) (Q I x (coeffTensor d g)) +
      ((Sect.width L z * Real.log 2 : ℝ) : EReal) := by
  let A := regroup I L i (coeffTensor d f)
  let B := regroup I L i (coeffTensor d g)
  let C := regroup I L i (coeffTensor d (f+g))
  let F : (∀ j : L, Fin (A.1 j)) → K := A.2
  let G : (∀ j : L, Fin (A.1 j)) → K := B.2
  have hC : C = coeffTensor A.1 (F+G) := rfl
  have hc : nonzero L C := by
    by_contra h
    have hb := ((hp L z).2.1 C).1.mpr h
    have he := hr I L x z i hi (coeffTensor d (f+g))
    change Q L z C = _ at he
    rw [hb] at he
    exact ((hp I x).2.1 _).1.mp he.symm hnz
  have hv := fold_two Q ho hp z hz A.1 F G (hC ▸ hc)
  rw [← hC] at hv
  have ha := hr I L x z i hi (coeffTensor d f)
  have hb := hr I L x z i hi (coeffTensor d g)
  have hh := hr I L x z i hi (coeffTensor d (f+g))
  change Q L z A = _ at ha
  change Q L z B = _ at hb
  change Q L z C = _ at hh
  change Q L z C ≤ max (Q L z A) (Q L z B) + _ at hv
  rwa [hh,ha,hb] at hv

theorem typed_split_fold {I L : Type} [Fintype I] [Fintype L] [Nonempty L]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (x : I → Sect.Point) (z : L → Sect.Point) (hz : Function.Injective z)
    (i : I → L) (hi : ∀ j, z (i j)=x j)
    (D : I → Type) [∀ j,Fintype (D j)]
    (f g t : (∀ j,D j) → K) (he : ∀ y, t y=f y+g y)
    (hn : ∃ y,t y≠0) :
    Q I x (typed D t) ≤ max (Q I x (typed D f)) (Q I x (typed D g)) +
      ((Sect.width L z * Real.log 2 : ℝ) : EReal) := by
  let d (i : I) := Fintype.card (D i)
  let F : (∀ j,Fin (d j)) → K := fun y => f (fun j => (Fintype.equivFin (D j)).symm (y j))
  let G : (∀ j,Fin (d j)) → K := fun y => g (fun j => (Fintype.equivFin (D j)).symm (y j))
  have ht : typed D t=coeffTensor d (F+G) := by
    refine Sigma.ext (show (typed D t).1 = (coeffTensor d (F+G)).1 from rfl) ?_
    apply heq_of_eq
    funext y
    exact he _
  rw [ht]
  apply regroup_fold Q hr ho hp x z hz i hi
  obtain ⟨y,hy⟩ := hn
  refine ⟨fun j => Fintype.equivFin (D j) (y j),?_⟩
  simpa [coeffTensor,F,G,← he] using hy


abbrev MidBase {A : Type} (d : A → ℕ) (r : ℕ) := Fam d Unit (Fin r) Unit
abbrev FullWire (A : Type) (r l : ℕ) := Fam (fun _ : A => 1) (Grade r l) Unit (Grade r l)
abbrev FullTarget {A : Type} (d : A → ℕ) (r l : ℕ) := Fam d (Grade r l) (Fin r) (Grade r l)

def fullProductEquiv {A : Type} (d : A → ℕ) (r l : ℕ) (j : Sites A) :
    FullTarget d r l j ≃ MidBase d r j × FullWire A r l j := by
  rcases j with j|(_|(_|_))
  · change Fin (d j) ≃ Fin (d j) × Fin 1
    exact ⟨fun a => (a,0),Prod.fst,fun _=>rfl,fun z => Prod.ext rfl (Subsingleton.elim _ _)⟩
  · change Grade r l ≃ Unit × Grade r l
    exact ⟨fun a => ((),a),Prod.snd,fun _=>rfl,fun z => Prod.ext (Subsingleton.elim _ _) rfl⟩
  · change Fin r ≃ Fin r × Unit
    exact ⟨fun a => (a,()),Prod.fst,fun _=>rfl,fun z => Prod.ext rfl (Subsingleton.elim _ _)⟩
  · change Grade r l ≃ Unit × Grade r l
    exact ⟨fun a => ((),a),Prod.snd,fun _=>rfl,fun z => Prod.ext (Subsingleton.elim _ _) rfl⟩

theorem full_value (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → ℕ) {r l : ℕ}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Sect.Point) :
    Q (Sites A) x (typed (FullTarget d r l) (fun y => U (fun j => y (Sum.inl j)) (y midSite) * delta (y leftSite) (y rightSite))) =
      Q (Sites A) x (typed (MidBase d r) (fun y => U (fun j => y (Sum.inl j)) (y midSite))) +
      Q (Sites A) x (typed (FullWire A r l) (fun y => delta (y leftSite) (y rightSite))) := by
  let B := MidBase d r
  let C := FullWire A r l
  let t (y : ∀ j,B j) := U (fun j => y (Sum.inl j)) (y midSite)
  let w (y : ∀ j,C j) : K := delta (y leftSite) (y rightSite)
  let F := FullTarget d r l
  let g (y : ∀ j,B j × C j) := t (fun j => (y j).1) * w (fun j => (y j).2)
  have hh : Q (Sites A) x (typed (fun j => B j × C j) g) =
      Q (Sites A) x (typed F (fun y => U (fun j => y (Sum.inl j)) (y midSite)*delta (y leftSite) (y rightSite))) := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (fullProductEquiv d r l)
    intro y
    rfl
  rw [← hh]
  exact typed_product_value Q hr ho hp x B C t w

def lhsVal (Q : QType K) {A : Type} [Fintype A] (d : A → ℕ) {r : ℕ}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Sect.Point) :=
  Q (Sites A) x (typed (MinusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y leftSite)))
def midVal (Q : QType K) {A : Type} [Fintype A] (d : A → ℕ) {r : ℕ}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Sect.Point) :=
  Q (Sites A) x (typed (MidBase d r) (fun y => U (fun j => y (Sum.inl j)) (y midSite)))
def rhsVal (Q : QType K) {A : Type} [Fintype A] (d : A → ℕ) {r : ℕ}
    (U : ((j : A) → Fin (d j)) → Fin r → K) (x : Sites A → Sect.Point) :=
  Q (Sites A) x (typed (PlusBase d r) (fun y => U (fun j => y (Sum.inl j)) (y rightSite)))

theorem concrete_bound {A L : Type} [Fintype A] [Fintype L] [Nonempty L]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (d : A → ℕ) {r l : ℕ} (hl : 1≤l) (hq : l<r)
    (U : ((j : A) → Fin (d j)) → Fin r → K) (hn : ∃ a i, U a i≠0)
    (x : Sites A → Sect.Point) (z : L → Sect.Point) (hz : Function.Injective z)
    (i : Sites A → L) (hi : ∀ j, z (i j)=x j)
    (h0 : x leftSite≠x midSite) (h1 : x midSite≠x rightSite) (h2 : x leftSite≠x rightSite)
    (hmid0 : distance (x leftSite) (x midSite)=distance (x leftSite) (x rightSite)/2)
    (hmid1 : distance (x midSite) (x rightSite)=distance (x leftSite) (x rightSite)/2) :
    let D := distance (x leftSite) (x rightSite)
    midVal Q d U x + ((D * Real.log (r.choose l:ℝ) : ℝ) : EReal) ≤
      max (rhsVal Q d U x + ((D/2 * Real.log (r.choose l:ℝ):ℝ):EReal) +
            ((D/2*Real.log (r.choose (l+1):ℝ):ℝ):EReal))
        (lhsVal Q d U x + ((D/2*Real.log (r.choose (l-1):ℝ):ℝ):EReal) +
            ((D/2*Real.log (r.choose l:ℝ):ℝ):EReal)) +
      ((Sect.width L z*Real.log 2:ℝ):EReal) := by
  classical
  dsimp only
  let F := FullTarget d r l
  let t (y : ∀ j,F j) : K := U (fun j=>y (Sum.inl j)) (y midSite) * delta (y leftSite) (y rightSite)
  let f := plusTarget (r:=r) (l:=l) d U
  -- predecessor degree must be l-1, and l-1+1=l
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
  subst l
  let g := minusTarget (r:=r) (l:=b) d U
  have hsplit (w : ∀ j, FullTarget d r (b+1) j) : t w=f w+g w := by
    exact target_split d U w
  obtain ⟨a,j,haj⟩ := hn
  letI : Nonempty (Grade r (b+1)) := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hq.le)
  let w₀ := Classical.choice (inferInstance : Nonempty (Grade r (b+1)))
  have hnt : ∃ w, t w≠0 := by
    refine ⟨tuple d _ _ _ a w₀ j w₀,?_⟩
    change U a j * delta w₀ w₀ ≠ 0
    have he : delta (K:=K) w₀ w₀=1 := if_pos rfl
    rw [he,mul_one]
    exact haj
  have hfold := typed_split_fold Q hr ho hp x z hz i hi _ f g t hsplit hnt
  have hplus := plus_bound_all Q hr ho hp d (r:=r) (l:=b+1) U x
  have hminus := minus_bound_all Q hr ho hp d (r:=r) (l:=b) U x
  dsimp only at hplus hminus
  rw [left_wire_cost Q hr ho hp x r (b+1) hq.le h0,
    right_wire_cost Q hr ho hp x r (b+2) (by omega) h1] at hplus
  rw [left_wire_cost Q hr ho hp x r b (by omega) h0,
    right_wire_cost Q hr ho hp x r (b+1) hq.le h1] at hminus
  have htarget := full_value Q hr ho hp d (r:=r) (l:=b+1) U x
  rw [full_wire_cost Q hr ho hp x r (b+1) hq.le h2] at htarget
  change Q (Sites A) x (typed (FullTarget d r (b+1)) t) = _ at htarget
  rw [htarget] at hfold
  change _ ≤ max (Q (Sites A) x (typed (FullTarget d r (b+1)) f))
    (Q (Sites A) x (typed (FullTarget d r (b+1)) g)) + _ at hfold
  have hm := hfold.trans (add_le_add (max_le_max hplus hminus) le_rfl)
  rw [hmid0,hmid1] at hm
  simpa [lhsVal,midVal,rhsVal] using hm


def typedPower {I : Type} (D : I → Type) [∀ j,Fintype (D j)]
    (f : (∀ j,D j) → K) (n : ℕ) : Tensor I K :=
  typed (fun j => Fin n → D j) (fun y => ∏ a : Fin n, f (fun j=>y j a))

theorem typedPower_value {I : Type} [Fintype I]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (x : I → Sect.Point) (D : I → Type) [∀ j,Fintype (D j)] (f : (∀ j,D j) → K) (n : ℕ) :
    Q I x (typedPower D f n) = n • Q I x (typed D f) := by
  induction n with
  | zero =>
    have he : typedPower D f 0 = unit I := by
      have hd : (typedPower D f 0).1 = (unit (K:=K) I).1 := by
        funext j
        change Fintype.card (Fin 0 → D j)=1
        simp [Fintype.card_fun]
      refine Sigma.ext hd ?_
      -- both coefficient functions are constant one despite dependent formats
      unfold typedPower typed unit
      simp only [Finset.univ_eq_empty,Finset.prod_empty]
      congr
    rw [he,(hp I x).1,zero_nsmul]
  | succ n ih =>
    let g (y : ∀ j,Fin n→D j) : K := ∏ a : Fin n, f (fun j=>y j a)
    let h (y : ∀ j,D j × (Fin n→D j)) : K := f (fun j=>(y j).1)*g (fun j=>(y j).2)
    have he : Q I x (typed (fun j => D j × (Fin n→D j)) h) = Q I x (typedPower D f (n+1)) := by
      apply typed_equiv_value Q hr ho x _ _ h _ (fun j => (Fin.consEquiv (fun _ : Fin (n+1)=>D j)).symm)
      intro y
      rw [Fin.prod_univ_succ]
      rfl
    rw [← he, typed_product_value Q hr ho hp x D (fun j=>Fin n→D j) f g]
    change Q I x (typed D f) + Q I x (typedPower D f n) = _
    rw [ih,succ_nsmul,add_comm]

def powEquiv (r n : ℕ) : (Fin n→Fin r) ≃ Fin (r^n) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_fun]))

def amplify {A : Type} (d : A → ℕ) (r n : ℕ)
    (U : ((j : A) → Fin (d j)) → Fin r → K)
    (v : (j : A)→Fin (d j ^ n)) (w : Fin (r^n)) : K :=
  ∏ i : Fin n, U (fun j => (powEquiv (d j) n).symm (v j) i) ((powEquiv r n).symm w i)

theorem amplify_nonzero {A : Type} (d : A → ℕ) (r n : ℕ)
    (U : ((j : A) → Fin (d j)) → Fin r → K) (hn : ∃ a i, U a i≠0) :
    ∃ a i, amplify d r n U a i≠0 := by
  obtain ⟨a,i,hi⟩ := hn
  refine ⟨fun j => powEquiv (d j) n (fun _=>a j),powEquiv r n (fun _=>i),?_⟩
  simp only [amplify,Equiv.symm_apply_apply]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hi


def leftPowEquiv {A : Type} (d : A → ℕ) (r n : ℕ) (j : Sites A) :
    MinusBase (fun j=>d j^n) (r^n) j ≃ (Fin n→MinusBase d r j) := by
  rcases j with j|(_|(_|_))
  · exact (powEquiv (d j) n).symm
  · exact (powEquiv r n).symm
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _

def midPowEquiv {A : Type} (d : A → ℕ) (r n : ℕ) (j : Sites A) :
    MidBase (fun j=>d j^n) (r^n) j ≃ (Fin n→MidBase d r j) := by
  rcases j with j|(_|(_|_))
  · exact (powEquiv (d j) n).symm
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _
  · exact (powEquiv r n).symm
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _

def rightPowEquiv {A : Type} (d : A → ℕ) (r n : ℕ) (j : Sites A) :
    PlusBase (fun j=>d j^n) (r^n) j ≃ (Fin n→PlusBase d r j) := by
  rcases j with j|(_|(_|_))
  · exact (powEquiv (d j) n).symm
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _
  · change Unit ≃ (Fin n → Unit)
    exact Equiv.ofUnique _ _
  · exact (powEquiv r n).symm

theorem lhs_amplify {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (d : A→ℕ) (r n : ℕ) (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    lhsVal Q (fun j => d j^n) (amplify d r n U) x = n • lhsVal Q d U x := by
  let B := MinusBase d r
  let f (y : ∀ j,B j) := U (fun j=>y (Sum.inl j)) (y leftSite)
  have h : Q (Sites A) x (typedPower B f n) = lhsVal Q (fun j => d j^n) (amplify d r n U) x := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (leftPowEquiv d r n)
    intro y
    rfl
  rw [←h,typedPower_value Q hr ho hp]
  rfl
theorem mid_amplify {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (d : A→ℕ) (r n : ℕ) (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    midVal Q (fun j => d j^n) (amplify d r n U) x = n • midVal Q d U x := by
  let B := MidBase d r
  let f (y : ∀ j,B j) := U (fun j=>y (Sum.inl j)) (y midSite)
  have h : Q (Sites A) x (typedPower B f n) = midVal Q (fun j => d j^n) (amplify d r n U) x := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (midPowEquiv d r n)
    intro y
    rfl
  rw [←h,typedPower_value Q hr ho hp]
  rfl
theorem rhs_amplify {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (d : A→ℕ) (r n : ℕ) (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    rhsVal Q (fun j => d j^n) (amplify d r n U) x = n • rhsVal Q d U x := by
  let B := PlusBase d r
  let f (y : ∀ j,B j) := U (fun j=>y (Sum.inl j)) (y rightSite)
  have h : Q (Sites A) x (typedPower B f n) = rhsVal Q (fun j => d j^n) (amplify d r n U) x := by
    apply typed_equiv_value Q hr ho x _ _ _ _ (rightPowEquiv d r n)
    intro y
    rfl
  rw [←h,typedPower_value Q hr ho hp]
  rfl

theorem hBound {A L : Type} [Fintype A] [Fintype L] [Nonempty L]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    (dim : A → ℕ) {r : ℕ} (U : ((j : A)→Fin (dim j))→Fin r→K) (hn : ∃ a i,U a i≠0)
    (x : Sites A → Sect.Point) (z : L → Sect.Point) (hz : Function.Injective z)
    (i : Sites A → L) (hi : ∀ j, z (i j)=x j)
    (h0 : x leftSite≠x midSite) (h1 : x midSite≠x rightSite) (h2 : x leftSite≠x rightSite)
    (hmid0 : distance (x leftSite) (x midSite)=distance (x leftSite) (x rightSite)/2)
    (hmid1 : distance (x midSite) (x rightSite)=distance (x leftSite) (x rightSite)/2)
    (p₀ p₁ pmid : ℝ) (hP0 : lhsVal Q dim U x=(p₀:EReal))
    (hP1 : rhsVal Q dim U x=(p₁:EReal)) (hPm : midVal Q dim U x=(pmid:EReal)) :
    let d := distance (x leftSite) (x rightSite)
    let W := Sect.width L z
    ∀ (n l : ℕ), 0<n → 1≤l → l<r^n →
      (n:ℝ)*pmid + d*Real.log ((r^n).choose l:ℝ) ≤
       max ((n:ℝ)*p₁ + (d/2)*Real.log ((r^n).choose l:ℝ) + (d/2)*Real.log ((r^n).choose (l+1):ℝ))
           ((n:ℝ)*p₀ + (d/2)*Real.log ((r^n).choose l:ℝ) + (d/2)*Real.log ((r^n).choose (l-1):ℝ))
       + W*Real.log 2 := by
  dsimp only
  intro n l _ hl hq
  have h := concrete_bound Q hr ho hp (fun j=>dim j^n) hl hq (amplify dim r n U)
    (amplify_nonzero dim r n U hn) x z hz i hi h0 h1 h2 hmid0 hmid1
  dsimp only at h
  rw [lhs_amplify Q hr ho hp dim r n U x, mid_amplify Q hr ho hp dim r n U x,
    rhs_amplify Q hr ho hp dim r n U x,hP0,hP1,hPm] at h
  have coe_max_real (a b : ℝ) : ((max a b : ℝ):EReal) = max (a:EReal) (b:EReal) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab,max_eq_right (EReal.coe_le_coe_iff.mpr hab)]
    · rw [max_eq_left hba,max_eq_left (EReal.coe_le_coe_iff.mpr hba)]
  simp only [←EReal.coe_nsmul,nsmul_eq_mul,←EReal.coe_add,←coe_max_real,EReal.coe_le_coe_iff] at h
  simpa only [add_assoc,add_left_comm,add_comm] using h


def paddingCoord {I L : Type} [Fintype I] (f : I → L) (hf : Function.Injective f)
    (T : Tensor I K) (U : Tensor L K)
    (E : ∀ j, Fin (U.1 (f j)) ≃ Fin (T.1 j))
    (hout : ∀ l, (∀ j,f j≠l) → U.1 l=1) (l : L) :
    Fin (U.1 l) ≃ Fin ((regroup I L f T).1 l) := by
  classical
  by_cases h : ∃ j, f j=l
  · let j := h.choose
    have hj := h.choose_spec
    exact ((finCongr (congrArg U.1 hj.symm)).trans ((E j).trans
      ((SectRestriction.singletonBlockEquiv hf T j).symm.trans
        (SectRestriction.blockEquiv I L f T (f j))))).trans
          (finCongr (congrArg (regroup I L f T).1 hj))
  · have hh : ∀ j,f j≠l := fun j hj => h ⟨j,hj⟩
    exact (finCongr (hout l hh)).trans
      ((SectRestriction.emptyBlockEquiv (f:=f) T l hh).symm.trans (SectRestriction.blockEquiv I L f T l))

theorem paddingCoord_at {I L : Type} [Fintype I] (f : I → L) (hf : Function.Injective f)
    (T : Tensor I K) (U : Tensor L K)
    (E : ∀ j, Fin (U.1 (f j)) ≃ Fin (T.1 j))
    (hout : ∀ l, (∀ j,f j≠l) → U.1 l=1) (j : I) (v : Fin (U.1 (f j))) :
    (SectRestriction.blockEquiv I L f T (f j)).symm (paddingCoord f hf T U E hout (f j) v) ⟨j,rfl⟩ = E j v := by
  classical
  unfold paddingCoord
  split
  · rename_i h
    have hh (a : I) (ha : f a=f j) :
        (SectRestriction.blockEquiv I L f T (f j)).symm
          (Fin.cast (congrArg (regroup I L f T).1 ha)
            (SectRestriction.blockEquiv I L f T (f a)
              ((SectRestriction.singletonBlockEquiv hf T a).symm
                (E a (Fin.cast (congrArg U.1 ha.symm) v))))) ⟨j,rfl⟩ = E j v := by
      have he := hf ha
      subst a
      simp only [Fin.cast_eq_self,Equiv.symm_apply_apply]
      rfl
    exact hh h.choose h.choose_spec
  · rename_i h
    exact (h ⟨j,rfl⟩).elim

theorem padding_value {I L : Type} [Fintype I] [Fintype L]
    (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (f : I → L) (hf : Function.Injective f)
    (x : L→Sect.Point) (T : Tensor I K) (U : Tensor L K)
    (E : ∀ j, Fin (U.1 (f j)) ≃ Fin (T.1 j))
    (hout : ∀ l, (∀ j,f j≠l) → U.1 l=1)
    (h : ∀ y, U.2 y=T.2 (fun j=>E j (y (f j)))) :
    Q I (x∘f) T=Q L x U := by
  rw [←hr I L (x∘f) x f (fun _=>rfl) T]
  symm
  apply SectRestriction.coordinate_equiv hr ho x (regroup I L f T) U
    (paddingCoord f hf T U E hout)
  intro y
  rw [h]
  apply congrArg T.2
  funext j
  exact (paddingCoord_at f hf T U E hout j (y (f j))).symm


def midPoint (p q : Sect.Point) : Sect.Point := ((p.1+q.1)/2,(p.2+q.2)/2)

theorem midpoint_distances (p q : Sect.Point) :
    distance p (midPoint p q) = distance p q / 2 ∧
    distance (midPoint p q) q = distance p q / 2 := by
  let a : ℂ := ⟨p.1-q.1,p.2-q.2⟩
  have hleft : (⟨p.1-(midPoint p q).1,p.2-(midPoint p q).2⟩:ℂ) = (1/2:ℂ)*a := by
    apply Complex.ext <;> simp [midPoint,a,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  have hright : (⟨(midPoint p q).1-q.1,(midPoint p q).2-q.2⟩:ℂ) = (1/2:ℂ)*a := by
    apply Complex.ext <;> simp [midPoint,a,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  unfold distance
  rw [hleft,hright,norm_mul]
  have hc : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  rw [hc]
  change (1/2:ℝ)*‖a‖=‖a‖/2 ∧ _
  constructor <;> ring


abbrev BaseFam {A : Type} (d : A→ℕ) (r : ℕ) : A ⊕ Unit → Type := Sum.elim (fun j=>Fin (d j)) (fun _=>Fin r)
instance baseFintype {A : Type} (d : A→ℕ) (r : ℕ) (j : A ⊕ Unit) : Fintype (BaseFam d r j) := by
  cases j with | inl j => exact inferInstanceAs (Fintype (Fin (d j))) | inr j => exact inferInstanceAs (Fintype (Fin r))

def baseTensor {A : Type} (d : A→ℕ) {r : ℕ} (U : ((j : A)→Fin (d j))→Fin r→K) :=
  typed (BaseFam d r) (fun y=>U (fun j=>y (Sum.inl j)) (y (Sum.inr ())))

def baseInclusion {A : Type} (j : Sites A) : A ⊕ Unit → Sites A :=
  Sum.elim Sum.inl (fun _ => j)
theorem baseInclusion_inj {A : Type} (j : Sites A) (hj : ∀ a : A, Sum.inl a≠j) :
    Function.Injective (baseInclusion j) := by
  intro a b hab
  cases a <;> cases b
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · exact (hj _ hab).elim
  · exact (hj _ hab.symm).elim
  · congr

theorem left_pad {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A→ℕ) {r : ℕ} (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    Q (A⊕Unit) (x∘baseInclusion leftSite) (baseTensor d U) = lhsVal Q d U x := by
  unfold lhsVal
  apply padding_value Q hr ho (baseInclusion leftSite) (baseInclusion_inj _ (by simp)) x (baseTensor d U) _
    (fun j => by cases j <;> exact finCongr rfl)
  · intro l hl
    rcases l with a|(_|(_|_))
    · exact (hl (Sum.inl a) rfl).elim
    · exact (hl (Sum.inr ()) rfl).elim
    · change Fintype.card Unit=1
      simp
    · change Fintype.card Unit=1
      simp
  · intro y
    rfl

theorem mid_pad {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A→ℕ) {r : ℕ} (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    Q (A⊕Unit) (x∘baseInclusion midSite) (baseTensor d U) = midVal Q d U x := by
  unfold midVal
  apply padding_value Q hr ho (baseInclusion midSite) (baseInclusion_inj _ (by simp)) x (baseTensor d U) _
    (fun j => by cases j <;> exact finCongr rfl)
  · intro l hl
    rcases l with a|(_|(_|_))
    · exact (hl (Sum.inl a) rfl).elim
    · change Fintype.card Unit=1
      simp
    · exact (hl (Sum.inr ()) rfl).elim
    · change Fintype.card Unit=1
      simp
  · intro y
    rfl

theorem right_pad {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A→ℕ) {r : ℕ} (U : ((j : A)→Fin (d j))→Fin r→K) (x : Sites A→Sect.Point) :
    Q (A⊕Unit) (x∘baseInclusion rightSite) (baseTensor d U) = rhsVal Q d U x := by
  unfold rhsVal
  apply padding_value Q hr ho (baseInclusion rightSite) (baseInclusion_inj _ (by simp)) x (baseTensor d U) _
    (fun j => by cases j <;> exact finCongr rfl)
  · intro l hl
    rcases l with a|(_|(_|_))
    · exact (hl (Sum.inl a) rfl).elim
    · change Fintype.card Unit=1
      simp
    · change Fintype.card Unit=1
      simp
    · exact (hl (Sum.inr ()) rfl).elim
  · intro y
    rfl















end TapMidpointFold


namespace TapAvailability
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {R M L : Type}
abbrev Pair := TapPressure.Pair
abbrev Signal := L → MvPolynomial (Sum R M) K
abbrev Tap := Pair × Signal (K:=K) (R:=R) (M:=M) (L:=L)
abbrev Taps := List (Tap (K:=K) (R:=R) (M:=M) (L:=L))
variable (P : Taps (K:=K) (R:=R) (M:=M) (L:=L) → EReal)

def available (taps : Taps (K:=K) (R:=R) (M:=M) (L:=L))
    (integral : K → Prop) (rows : R → Pair)
    (held : TapPressure.Point → Signal (K:=K) (R:=R) (M:=M) (L:=L) → Prop)
    (a : Pair) (u : Signal (K:=K) (R:=R) (M:=M) (L:=L)) : Prop :=
  ∀ V : Pair → Signal (K:=K) (R:=R) (M:=M) (L:=L) → Prop,
    (∀ a u, (a,u) ∈ taps → V a u) →
    (∀ (n : ℕ) (A : Fin (n+1) → Pair) u, (∀ j, V (A j) u) →
      ∀ b, (∀ p, TapPressure.affine b p ≤ TapPressure.maximum n A p) → V b u) →
    (∀ r, V (rows r) (fun _=>MvPolynomial.X (Sum.inl r))) →
    (∀ x u, held x u → V (x,0) u) →
    (∀ (n : ℕ) (a : Pair) (coeff : Fin n → K) (signals : Fin n → Signal (K:=K) (R:=R) (M:=M) (L:=L)),
      (∀ j, integral (coeff j) ∧ V a (signals j)) →
      V a (fun l => ∑ j, MvPolynomial.C (coeff j)*signals j l)) →
    (∀ (x : TapPressure.Point) (b c : ℝ) u v, V (x,b) u → V (x,c) v →
      V (x,b+c) (fun l => u l*v l)) → V a u

theorem append_mono (hm : ∀ ctx x, P ctx ≤ P (ctx++[x])) (a b : Taps (K:=K) (R:=R) (M:=M) (L:=L)) :
    P a ≤ P (a++b) := by
  induction b generalizing a with
  | nil => simp
  | cons x xs ih =>
    exact (hm a x).trans (by simpa [List.append_assoc] using ih (a++[x]))

theorem append_duplicate (hd : ∀ ctx x, x∈ctx → P (ctx++[x]) = P ctx)
    (a b : Taps (K:=K) (R:=R) (M:=M) (L:=L)) (h : ∀ x∈b, x∈a) : P (a++b) = P a := by
  induction b generalizing a with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    calc
      P (a++x::xs) = P ((a++[x])++xs) := by simp
      _ = P (a++[x]) := ih _ (fun y hy => List.mem_append_left _ (h y (List.mem_cons_of_mem _ hy)))
      _ = P a := hd a x hx

theorem subset_mono (hm : ∀ ctx x, P ctx ≤ P (ctx++[x]))
    (hd : ∀ ctx x, x∈ctx → P (ctx++[x]) = P ctx)
    (hp : ∀ ctx ctx', ctx.Perm ctx' → P ctx = P ctx')
    (a b : Taps (K:=K) (R:=R) (M:=M) (L:=L)) (h : ∀ x∈a, x∈b) : P a ≤ P b := by
  calc
    P a ≤ P (a++b) := append_mono P hm a b
    _ = P (b++a) := hp _ _ (List.perm_append_comm)
    _ = P b := append_duplicate P hd b a h

def Good (base : Taps (K:=K) (R:=R) (M:=M) (L:=L)) (a : Pair)
    (u : Signal (K:=K) (R:=R) (M:=M) (L:=L)) : Prop :=
  ∀ ctx, (∀ x∈base, x∈ctx) → P (ctx++[(a,u)]) = P ctx

theorem good_append (base ctx additions : Taps (K:=K) (R:=R) (M:=M) (L:=L))
    (hb : ∀ x∈base, x∈ctx) (h : ∀ a u, (a,u)∈additions → Good P base a u) :
    P (ctx++additions) = P ctx := by
  induction additions generalizing ctx with
  | nil => simp
  | cons x xs ih =>
    have hx := h x.1 x.2 (by simp)
    calc
      P (ctx++x::xs) = P ((ctx++[x])++xs) := by simp
      _ = P (ctx++[x]) := ih _ (fun y hy => List.mem_append_left _ (hb y hy))
        (fun a u hu => h a u (List.mem_cons_of_mem _ hu))
      _ = P ctx := hx ctx hb

theorem good_from_upper (hm : ∀ ctx x, P ctx ≤ P (ctx++[x]))
    (hmemb : ∀ a b, (∀ x∈a, x∈b) → P a ≤ P b)
    (base : Taps (K:=K) (R:=R) (M:=M) (L:=L))
    (a : Pair) (u : Signal (K:=K) (R:=R) (M:=M) (L:=L))
    (input : Taps (K:=K) (R:=R) (M:=M) (L:=L))
    (hgood : ∀ b v, (b,v)∈input → Good P base b v)
    (hupper : ∀ ctx, (∀ x∈input, x∈ctx) → P (ctx++[(a,u)]) ≤ P ctx) :
    Good P base a u := by
  intro ctx hctx
  apply le_antisymm _ (hm ctx _)
  calc
    P (ctx++[(a,u)]) ≤ P ((ctx++input)++[(a,u)]) := hmemb _ _
      (fun x hx => by
        simp only [List.mem_append] at hx ⊢
        tauto)
    _ ≤ P (ctx++input) := hupper _ (fun x hx=>List.mem_append_right _ hx)
    _ = P ctx := good_append P base ctx input hctx hgood
end TapAvailability

namespace TapAvailability
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {R M L : Type}
variable (P : Taps (K:=K) (R:=R) (M:=M) (L:=L) → EReal)

theorem closure (integral : K → Prop) (rows : R → Pair)
    (held : TapPressure.Point → Signal (K:=K) (R:=R) (M:=M) (L:=L) → Prop)
    (hm : ∀ ctx x, P ctx ≤ P (ctx++[x]))
    (hd : ∀ ctx x, x∈ctx → P (ctx++[x]) = P ctx)
    (hp : ∀ ctx ctx', ctx.Perm ctx' → P ctx = P ctx')
    (hminor : ∀ ctx (n : ℕ) (A : Fin (n+1) → Pair) u,
      (∀ j, (A j,u)∈ctx) → ∀ b, (∀ p, TapPressure.affine b p ≤ TapPressure.maximum n A p) →
        P (ctx++[(b,u)]) ≤ P ctx)
    (hrow : ∀ ctx r, P (ctx++[(rows r,fun _=>MvPolynomial.X (Sum.inl r))]) ≤ P ctx)
    (hheld : ∀ ctx x u, held x u → P (ctx++[((x,0),u)]) ≤ P ctx)
    (hscalar : ∀ ctx a u c, integral c → (a,u)∈ctx →
      P (ctx++[(a,fun l=>MvPolynomial.C c*u l)]) ≤ P ctx)
    (hzero : ∀ ctx a, P (ctx++[(a,fun _=>0)]) ≤ P ctx)
    (hbinary : ∀ ctx a u v, (a,u)∈ctx → (a,v)∈ctx →
      P (ctx++[(a,fun l=>u l+v l)]) ≤ P ctx)
    (hprod : ∀ ctx x b c u v, ((x,b),u)∈ctx → ((x,c),v)∈ctx →
      P (ctx++[((x,b+c),fun l=>u l*v l)]) ≤ P ctx)
    (taps additions : Taps (K:=K) (R:=R) (M:=M) (L:=L))
    (ha : ∀ a u, (a,u)∈additions → available taps integral rows held a u) :
    P (taps++additions) = P taps := by
  have hmemb := subset_mono P hm hd hp
  have hsingle : ∀ a u, available taps integral rows held a u → Good P taps a u := by
    intro a u hav
    apply hav (Good P taps)
    · intro a u h ctx hctx
      exact hd ctx (a,u) (hctx _ h)
    · intro n A u h b hb
      let input := List.ofFn (fun j : Fin (n+1) => (A j,u))
      apply good_from_upper P hm hmemb taps b u input
      · intro a v hv
        obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
        cases hj
        exact h j
      · intro ctx hin
        exact hminor ctx n A u (fun j => hin _ (List.mem_ofFn.mpr ⟨j,rfl⟩)) b hb
    · intro r ctx hctx
      exact le_antisymm (hrow ctx r) (hm ctx _)
    · intro x u hh ctx hctx
      exact le_antisymm (hheld ctx x u hh) (hm ctx _)
    · intro n a coeff signals h
      have hscaled (j : Fin n) : Good P taps a (fun l=>MvPolynomial.C (coeff j)*signals j l) := by
        apply good_from_upper P hm hmemb taps a _ [(a,signals j)]
        · intro b v hv
          have he : (b,v) = (a,signals j) := by simpa using hv
          cases he
          exact (h j).2
        · intro ctx hc
          exact hscalar ctx a (signals j) (coeff j) (h j).1 (hc _ (by simp))
      have hadd (u v : Signal (K:=K) (R:=R) (M:=M) (L:=L)) :
          Good P taps a u → Good P taps a v → Good P taps a (fun l=>u l+v l) := by
        intro hu hv
        apply good_from_upper P hm hmemb taps a _ [(a,u),(a,v)]
        · intro b w hw
          simp at hw
          rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hu
          · exact hv
        · intro ctx hc
          exact hbinary ctx a u v (hc _ (by simp)) (hc _ (by simp))
      have hsum (n : ℕ) (f : Fin n → Signal (K:=K) (R:=R) (M:=M) (L:=L))
          (hf : ∀ j, Good P taps a (f j)) : Good P taps a (fun l=>∑ j,f j l) := by
        induction n with
        | zero =>
          simpa using (show Good P taps a (fun _=>0) from
            fun ctx _ => le_antisymm (hzero ctx a) (hm ctx _))
        | succ n ih =>
          simpa only [Fin.sum_univ_succ] using hadd (f 0) (fun l=>∑ j : Fin n, f j.succ l)
            (hf 0) (ih (fun j=>f j.succ) (fun j=>hf j.succ))
      exact hsum n _ hscaled
    · intro x b c u v hu hv
      apply good_from_upper P hm hmemb taps (x,b+c) _ [((x,b),u),((x,c),v)]
      · intro a w hw
        simp at hw
        rcases hw with ⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩
        · exact hu
        · exact hv
      · intro ctx hc
        exact hprod ctx x b c u v (hc _ (by simp)) (hc _ (by simp))
  exact good_append P taps taps additions (fun _ h=>h) (fun a u h=>hsingle a u (ha a u h))
end TapAvailability

namespace TapAvailability
open Filter
open scoped Topology BigOperators
theorem limsup_finite_dominance {I : Type} [Fintype I]
    (u : ℕ → EReal) (v : I → ℕ → EReal) (P : EReal)
    (h : ∀ n, ∃ j, u n ≤ v j n) (hv : ∀ j, limsup (v j) atTop ≤ P) :
    limsup u atTop ≤ P := by
  by_contra! hh
  obtain ⟨c,hPc,hcu⟩ := exists_between hh
  have hEvent (j : I) : ∀ᶠ n in atTop, v j n ≤ c := by
    have H := (hv j).trans_lt hPc
    rw [limsup_eq,sInf_lt_iff] at H
    obtain ⟨w,hw,hwc⟩ := H
    exact hw.mono (fun _ h => h.trans hwc.le)
  have hAll : ∀ᶠ n in atTop, ∀ j, v j n ≤ c := Filter.eventually_all.mpr hEvent
  have hU : ∀ᶠ n in atTop, u n ≤ c := hAll.mono (fun n hn =>
    let ⟨j,hj⟩ := h n; hj.trans (hn j))
  have hlim : limsup u atTop ≤ c := by rw [limsup_eq]; exact sInf_le hU
  exact (not_le_of_gt hcu) hlim

open Sect TapSectors TapIndexedTransport SectCompD
universe u
variable {K : Type u} [Field K] {J R M F : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem append_sector_pair (D : TapData J R M F K) (a b : Pair) (u : TapSectors.Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (N : ℕ) (v : Idx (Sum R (Sum F Unit)) M) :
    (D.append a u).sector N v.1 v.2 = (D.append b u).sector N v.1 v.2 := rfl

theorem append_score_pair (D : TapData J R M F K) (a b : Pair) (u : TapSectors.Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (v : Idx (Sum R (Sum F Unit)) M) :
    (D.append a u).score v.1 v.2 =
      (D.append b u).score v.1 v.2 + (a.2-b.2)*(v.1 (Sum.inr (Sum.inr ())) : ℝ)/D.t := by
  unfold TapData.score
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp
  ring

-- The actual appended sector is identical at all candidate pairs; only
-- position and the linear intercept score change.
theorem minorant_pressure (Q : QType K) (hQ : QProps Q)
    (D : TapData J R M F K) (ht : 0<D.t)
    (u : TapSectors.Signal (R:=R) (M:=M) (K:=K) (Fin (D.dim D.center)))
    (n : ℕ) (A : Fin (n+1) → Pair) (b : Pair)
    (hminor : ∀ p, TapPressure.affine b p ≤ TapPressure.maximum n A p)
    (hconv : ∀ (I : Type) [Fintype I] (w : I → ℝ) (j : I → Fin (n+1)),
      (∀ i, 0≤w i) → ∑ i,w i = 1 → (∑ i,w i • (A (j i)).1) = b.1 →
      ∀ (N : ℕ) (v : Idx (Sum R (Sum F Unit)) M), nonzero _ ((D.append b u).sector N v.1 v.2) →
      (Q _ (D.append b u).position ((D.append b u).sector N v.1 v.2)).toReal ≤
      ∑ i,w i*(Q _ (D.append (A (j i)) u).position ((D.append (A (j i)) u).sector N v.1 v.2)).toReal)
    (pmax : EReal) (hp : ∀ j, indexedPressure Q (D.append (A j) u) ≤ pmax) :
    indexedPressure Q (D.append b u) ≤ pmax := by
  classical
  obtain ⟨I,inst,w,j,hw,hs,hx,hb⟩ := TapPressure.minorant_barycentric n A b hminor
  letI := inst
  unfold indexedPressure SectCompD.pressure
  refine iSup_le fun ns => iSup_le fun vs => iSup_le fun ha => ?_
  let B := D.append b u
  let E := fun j : Fin (n+1) => D.append (A j) u
  let U (i : ℕ) := (Q _ B.position (B.sector (ns i) (vs i).1 (vs i).2)).toReal
  let V (j : Fin (n+1)) (i : ℕ) := (Q _ (E j).position ((E j).sector (ns i) (vs i).1 (vs i).2)).toReal
  let scoreB i := B.score (vs i).1 (vs i).2
  let scoreE j i := (E j).score (vs i).1 (vs i).2
  have hsame (j : Fin (n+1)) : Admissible (fun N a => (E j).sector N a.1 a.2) ns vs := ha
  have hbound (i : ℕ) : ∃ j : Fin (n+1), U i+scoreB i ≤ V j i+scoreE j i := by
    obtain ⟨z,hz⟩ := Finite.exists_max (fun j : Fin (n+1) => V j i+scoreE j i)
    refine ⟨z,?_⟩
    have hU := hconv I w j hw hs hx (ns i) (vs i) (ha.2.2.1 i)
    have hS : scoreB i ≤ ∑ k,w k*scoreE (j k) i := by
      let v := vs i
      let s := (v.1 (Sum.inr (Sum.inr ())) : ℝ)/D.t
      have hs0 : 0 ≤ s := by positivity
      have he (k : I) : scoreE (j k) i = scoreB i + ((A (j k)).2-b.2)*s := by
        dsimp [scoreE,scoreB,E,B,s,v]
        rw [append_score_pair D (A (j k)) b u]
        ring
      simp_rw [he,mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
      have heq : (∑ k, w k * (((A (j k)).2-b.2)*s)) =
          ((∑ k,w k*(A (j k)).2)-b.2)*s := by
        simp_rw [← mul_assoc,mul_sub]
        rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
      rw [heq]
      linarith [mul_nonneg (sub_nonneg.mpr hb) hs0]
    have hmax : (∑ k,w k*(V (j k) i+scoreE (j k) i)) ≤ V z i+scoreE z i := by
      calc
        _ ≤ ∑ k,w k*(V z i+scoreE z i) := Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hz (j k)) (hw k))
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    simp_rw [mul_add,Finset.sum_add_distrib] at hmax
    change U i ≤ ∑ k,w k*V (j k) i at hU
    linarith
  apply limsup_finite_dominance _ (fun j i => rate Q (E j).position (fun N a => (E j).sector N a.1 a.2)
    (fun a => (E j).score a.1 a.2) (ns i) (vs i)) pmax
  · intro i
    obtain ⟨j,hj⟩ := hbound i
    refine ⟨j,?_⟩
    have hU := SectRestriction.Q_ne_top_bot hQ B.position _ (ha.2.2.1 i)
    have hV := SectRestriction.Q_ne_top_bot hQ (E j).position _ ((hsame j).2.2.1 i)
    change (Q _ B.position _ + (scoreB i:EReal))/((ns i:ℝ):EReal) ≤
      (Q _ (E j).position _ + (scoreE j i:EReal))/((ns i:ℝ):EReal)
    rw [← EReal.coe_toReal hU.1 hU.2,← EReal.coe_toReal hV.1 hV.2,← EReal.coe_add,← EReal.coe_add,← EReal.coe_div,← EReal.coe_div,EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right hj (by positivity)
  · intro j
    apply le_trans _ (hp j)
    exact le_iSup_of_le ns (le_iSup_of_le vs (le_iSup
      (fun _ : Admissible (fun N a => (E j).sector N a.1 a.2) ns vs =>
        limsup (fun i => rate Q (E j).position _ _ (ns i) (vs i)) atTop) (hsame j)))
end TapAvailability

namespace TapAvailability
open Sect TapSectors TapIndexedTransport
universe u
variable {K : Type u} [Field K] {J R M : Type} [Fintype J] [Fintype R] [Fintype M]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def listData (D : TapData J R M Empty K)
    (taps : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) :
    TapData J R M (Fin taps.length) K :=
  { dim:=D.dim, center:=D.center,place:=D.place,labels:=D.labels,rows:=D.rows,
    pair:=fun j => (taps.get j).1,signal:=fun j => (taps.get j).2,
    weight:=D.weight,t:=D.t,χ:=D.χ }

def listPressure (Q : QType K) (D : TapData J R M Empty K)
    (taps : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) : EReal :=
  indexedPressure Q (listData D taps)

theorem list_reindex (Q : QType K) (hreg : QRegroup Q) (hops : QOps Q) (hQ : QProps Q)
    (D : TapData J R M Empty K)
    (a b : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center)))
    (e : Fin a.length ≃ Fin b.length) (h : ∀ j, b.get (e j) = a.get j) :
    listPressure Q D a = listPressure Q D b := by
  have he : reindexData (listData D b) e = listData D a := by
    unfold reindexData listData
    congr 1
    · funext j
      exact congrArg Prod.fst (h j)
    · funext j
      exact congrArg Prod.snd (h j)
  unfold listPressure
  rw [← he]
  exact reindex_pressure hreg hops hQ _ e

theorem list_append (Q : QType K) (hreg : QRegroup Q) (hops : QOps Q) (hQ : QProps Q)
    (D : TapData J R M Empty K)
    (a : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center)))
    (b : Pair) (u : Signal (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) :
    listPressure Q D (a++[(b,u)]) = indexedPressure Q ((listData D a).append b u) := by
  let e := appendEquiv a (b,u)
  have he : reindexData (listData D (a++[(b,u)])) e = (listData D a).append b u := by
    unfold reindexData listData TapData.append
    congr 1
    · funext j
      have h := congrArg Prod.fst (appendEquiv_get a (b,u) j)
      cases j with
      | inl j => exact h
      | inr j => exact h
    · funext j
      have h := congrArg Prod.snd (appendEquiv_get a (b,u) j)
      cases j with
      | inl j => exact h
      | inr j => exact h
  unfold listPressure
  rw [← he]
  exact (reindex_pressure hreg hops hQ _ e).symm
end TapAvailability

namespace TapAvailability
theorem perm_get_equiv {X : Type*} {a b : List X} (h : a.Perm b) :
    ∃ e : Fin a.length ≃ Fin b.length, ∀ j, b.get (e j) = a.get j := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun j => Fin.elim0 j⟩
  | cons x h ih =>
    obtain ⟨e,he⟩ := ih
    let E := (finSuccEquiv' (0:Fin (_+1))).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv' (0:Fin (_+1))).symm)
    refine ⟨E,?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · have h0 : E 0 = 0 := by simp [E,finSuccEquiv'_at]
      rw [h0]
      rfl
    · have hs : E i.succ = (e i).succ := by
        change (finSuccEquiv' 0).symm (Equiv.optionCongr e ((finSuccEquiv' 0) i.succ)) = _
        have hi : (finSuccEquiv' 0) i.succ = some i := by
          simpa only [Fin.succAbove_zero] using finSuccEquiv'_succAbove 0 i
        rw [hi]
        change (finSuccEquiv' 0).symm (some (e i)) = _
        rw [finSuccEquiv'_symm_some,Fin.succAbove_zero]
      rw [hs]
      exact he i
  | swap x y l =>
    let e : Equiv.Perm (Fin (l.length+2)) := Equiv.swap 0 1
    refine ⟨e,?_⟩
    intro j
    refine Fin.cases ?_ (fun i=>?_ ) j
    · simp [e,Equiv.swap_apply_left]
    · refine Fin.cases ?_ (fun i=>?_) i
      · simp [e,Equiv.swap_apply_right]
      · have h0 : i.succ.succ ≠ (0:Fin (l.length+2)) := by simp
        have h1 : i.succ.succ ≠ (1:Fin (l.length+2)) := by
          intro he
          have := congrArg Fin.val he
          simp at this
        have hfix : e i.succ.succ = i.succ.succ := Equiv.swap_apply_of_ne_of_ne h0 h1
        rw [hfix]
        rfl
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨e1,he1⟩ := ih1
    obtain ⟨e2,he2⟩ := ih2
    exact ⟨e1.trans e2,fun j => (he2 _).trans (he1 _)⟩
end TapAvailability

namespace TapAvailability
open Sect TapSectors TapIndexedTransport SectCompD
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {J R M : Type} [Fintype J] [Fintype R] [Fintype M]
local instance (I : Type) : DecidableEq I := Classical.decEq I
theorem list_minorant (Q : QType K) (hQ : QProps Q) (hreg : QRegroup Q) (hops : QOps Q)
    (D₀ : TapData J R M Empty K) (ht : 0<D₀.t)
    (ctx : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D₀.dim D₀.center)))
    (hd : ∀ x∈ctx, listPressure Q D₀ (ctx++[x]) = listPressure Q D₀ ctx)
    (n : ℕ) (A : Fin (n+1) → Pair)
    (u : Signal (K:=K) (R:=R) (M:=M) (L:=Fin (D₀.dim D₀.center)))
    (b : Pair)
    (hmem : ∀ j, (A j,u)∈ctx)
    (hminor : ∀ p, TapPressure.affine b p ≤ TapPressure.maximum n A p)
    (hconv : ∀ (I : Type) [Fintype I] (w : I → ℝ) (j : I → Fin (n+1)),
      (∀ i, 0≤w i) → ∑ i,w i = 1 → (∑ i,w i • (A (j i)).1) = b.1 →
      ∀ (N : ℕ) (v : Idx (Sum R (Sum (Fin ctx.length) Unit)) M),
      nonzero _ (((listData D₀ ctx).append b u).sector N v.1 v.2) →
      (Q _ ((listData D₀ ctx).append b u).position (((listData D₀ ctx).append b u).sector N v.1 v.2)).toReal ≤
      ∑ i,w i*(Q _ ((listData D₀ ctx).append (A (j i)) u).position
        (((listData D₀ ctx).append (A (j i)) u).sector N v.1 v.2)).toReal) :
      listPressure Q D₀ (ctx++[(b,u)]) ≤ listPressure Q D₀ ctx := by
  rw [list_append Q hreg hops hQ D₀ ctx b u]
  apply minorant_pressure Q hQ (listData D₀ ctx) ht u n A b hminor hconv
  intro j
  rw [← list_append Q hreg hops hQ D₀ ctx (A j) u,hd _ (hmem j)]
end TapAvailability

namespace TapAvailability
open Sect TapSectors TapIndexedTransport
universe u
variable {K : Type u} [Field K] {J R M : Type} [Fintype J] [Fintype R] [Fintype M]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem list_perm (Q : QType K) (hreg : QRegroup Q) (hops : QOps Q) (hQ : QProps Q)
    (D : TapData J R M Empty K)
    (a b : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) (h : a.Perm b) :
    listPressure Q D a = listPressure Q D b := by
  obtain ⟨e,he⟩ := perm_get_equiv h
  exact list_reindex Q hreg hops hQ D a b e he

theorem list_erase_append (Q : QType K) (hreg : QRegroup Q) (hops : QOps Q) (hQ : QProps Q)
    (D : TapData J R M Empty K)
    (a : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) (i : Fin a.length) :
    listPressure Q D (a.eraseIdx i.val ++ [a.get i]) = listPressure Q D a := by
  let e := (appendEquiv (a.eraseIdx i.val) (a.get i)).symm.trans (eraseToEnd a i)
  apply list_reindex Q hreg hops hQ D _ _ e
  intro j
  let k := (appendEquiv (a.eraseIdx i.val) (a.get i)).symm j
  have he : appendEquiv (a.eraseIdx i.val) (a.get i) k = j := Equiv.apply_symm_apply _ _
  rw [← he]
  change a.get (eraseToEnd a i ((appendEquiv (a.eraseIdx i.val) (a.get i)).symm
    (appendEquiv (a.eraseIdx i.val) (a.get i) k))) = _
  rw [Equiv.symm_apply_apply,eraseToEnd_get,appendEquiv_get]
end TapAvailability

namespace TapAvailability
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {R M L : Type}
variable (taps : Taps (K:=K) (R:=R) (M:=M) (L:=L))
variable (integral : K → Prop) (rows : R → Pair)
variable (held : TapPressure.Point → Signal (K:=K) (R:=R) (M:=M) (L:=L) → Prop)

def read (f : TapPressure.Point → ℝ) (u : Signal (K:=K) (R:=R) (M:=M) (L:=L)) : Prop :=
  ∃ (n : ℕ) (A : Fin (n+1) → Pair), f = TapPressure.maximum n A ∧
    ∀ j, available taps integral rows held (A j) u

theorem avail_minorant {n : ℕ} (A : Fin (n+1) → Pair) (u : Signal (K:=K) (R:=R) (M:=M) (L:=L))
    (h : ∀ j, available taps integral rows held (A j) u)
    (b : Pair) (hb : ∀ p, TapPressure.affine b p ≤ TapPressure.maximum n A p) :
    available taps integral rows held b u := by
  intro V hv hm hr hh hl hp
  exact hm n A u (fun j => h j V hv hm hr hh hl hp) b hb

theorem avail_product (x : TapPressure.Point) (b c : ℝ)
    (u v : Signal (K:=K) (R:=R) (M:=M) (L:=L))
    (hu : available taps integral rows held (x,b) u)
    (hv : available taps integral rows held (x,c) v) :
    available taps integral rows held (x,b+c) (fun l=>u l*v l) := by
  intro V ht hm hr hh hl hp
  exact hp x b c u v (hu V ht hm hr hh hl hp) (hv V ht hm hr hh hl hp)

theorem read_product (f g : TapPressure.Point → ℝ) (u v : Signal (K:=K) (R:=R) (M:=M) (L:=L))
    (hu : read taps integral rows held f u) (hv : read taps integral rows held g v)
    (hfin : ∃ (P : TapPressure.Point) (r : ℝ), TapConvolution.convolution f g P = (r:EReal)) :
    ∃ h : TapPressure.Point → ℝ,
      (∀ P, TapConvolution.convolution f g P = (h P:EReal)) ∧
      read taps integral rows held h (fun l=>u l*v l) := by
  obtain ⟨n,A,rfl,hA⟩ := hu
  obtain ⟨m,B,rfl,hB⟩ := hv
  obtain ⟨r,U,V,hpoint,hbound,hval⟩ := TapConvolution.matched_repr A B hfin
  let C := fun i => ((U i).1,(U i).2+(V i).2)
  refine ⟨TapPressure.maximum r C,hval, r,C,rfl,?_⟩
  intro i
  have hU := avail_minorant taps integral rows held A u hA (U i) (fun P => (hbound i P).1)
  have hV := avail_minorant taps integral rows held B v hB (V i) (fun P => (hbound i P).2)
  have hU' : available taps integral rows held ((U i).1,(U i).2) u := hU
  have hV' : available taps integral rows held ((U i).1,(V i).2) v := by
    rw [hpoint i]
    exact hV
  exact avail_product taps integral rows held _ _ _ u v hU' hV'
end TapAvailability

namespace TapAvailability
open Sect TapSectors TapIndexedTransport SectCompD
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def movePoint {J : Type} (x : J → Sect.Point) (j : J) (p : Sect.Point) : J → Sect.Point :=
  @Function.update J (fun _ => Sect.Point) (Classical.decEq J) x j p

def SingleLegJensen (Q : QType K) : Prop :=
  ∀ (J : Type) [Fintype J] (x : J → Sect.Point) (j : J) (T : Tensor J K),
    nonzero J T → ∀ (I : Type) [Fintype I] (w : I → ℝ) (z : I → Sect.Point),
    (∀ i, 0≤w i) → ∑ i,w i = 1 →
    (Q J (movePoint x j (∑ i,w i • z i)) T).toReal ≤
      ∑ i,w i*(Q J (movePoint x j (z i)) T).toReal

variable {J R M F : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F]

theorem append_position_update (D : TapData J R M F K)
    (a b : Pair) (u : Signal (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))) :
    (D.append a u).position =
      movePoint (D.append b u).position (Sum.inr (Sum.inr (Sum.inr ()))) a.1 := by
  funext j
  rcases j with j| (j|(j|j)) <;> simp [movePoint,TapData.position,TapData.append]

theorem appended_jensen (Q : QType K) (h : SingleLegJensen Q)
    (D : TapData J R M F K) (u : Signal (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center)))
    (n : ℕ) (A : Fin (n+1) → Pair) (b : Pair)
    (I : Type) [Fintype I] (w : I → ℝ) (j : I → Fin (n+1))
    (hw : ∀ i, 0≤w i) (hs : ∑ i,w i = 1) (hz : (∑ i,w i • (A (j i)).1) = b.1)
    (N : ℕ) (v : Idx (Sum R (Sum F Unit)) M)
    (hnz : nonzero _ ((D.append b u).sector N v.1 v.2)) :
    (Q _ (D.append b u).position ((D.append b u).sector N v.1 v.2)).toReal ≤
    ∑ i,w i*(Q _ (D.append (A (j i)) u).position ((D.append (A (j i)) u).sector N v.1 v.2)).toReal := by
  have H := h _ (D.append b u).position (Sum.inr (Sum.inr (Sum.inr ()))) ((D.append b u).sector N v.1 v.2)
    hnz I w (fun i=>(A (j i)).1) hw hs
  rw [hz] at H
  erw [← append_position_update D b b u] at H
  have hterm (i : I) :
      (Q _ (movePoint (D.append b u).position (Sum.inr (Sum.inr (Sum.inr ()))) (A (j i)).1)
        ((D.append b u).sector N v.1 v.2)).toReal =
      (Q _ (D.append (A (j i)) u).position ((D.append (A (j i)) u).sector N v.1 v.2)).toReal := by
    erw [← append_position_update D (A (j i)) b u, append_sector_pair D b (A (j i)) u]
  exact H.trans_eq (Finset.sum_congr rfl (fun i _=>congrArg (w i * ·) (hterm i)))

theorem list_closure (Q : QType K) (hQ : QProps Q) (hreg : QRegroup Q) (hops : QOps Q)
    (hJensen : SingleLegJensen Q) (D : TapData J R M Empty K) (ht : 0<D.t)
    (integral : K → Prop)
    (held : TapPressure.Point → Signal (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center)) → Prop)

    : let P := listPressure Q D
    (∀ ctx x, P ctx ≤ P (ctx++[x])) →
    (∀ ctx x, x∈ctx → P (ctx++[x]) = P ctx) →
    (∀ ctx r, P (ctx++[(D.rows r,fun _=>MvPolynomial.X (Sum.inl r))]) ≤ P ctx) →
    (∀ ctx x u, held x u → P (ctx++[((x,0),u)]) ≤ P ctx) →
    (∀ ctx a u c, integral c → (a,u)∈ctx → P (ctx++[(a,fun l=>MvPolynomial.C c*u l)]) ≤ P ctx) →
    (∀ ctx a, P (ctx++[(a,fun _=>0)]) ≤ P ctx) →
    (∀ ctx a u v, (a,u)∈ctx → (a,v)∈ctx → P (ctx++[(a,fun l=>u l+v l)]) ≤ P ctx) →
    (∀ ctx x b c u v, ((x,b),u)∈ctx → ((x,c),v)∈ctx → P (ctx++[((x,b+c),fun l=>u l*v l)]) ≤ P ctx) →
    ∀ (taps additions : Taps (K:=K) (R:=R) (M:=M) (L:=Fin (D.dim D.center))),
    (∀ a u, (a,u)∈additions → available taps integral D.rows held a u) →
    P (taps++additions) = P taps := by
  dsimp only
  intro hm hd hrow hheld hscalar hzero hbinary hprod taps additions ha
  let P := listPressure Q D
  apply closure P integral D.rows held hm hd (list_perm Q hreg hops hQ D) _ hrow hheld hscalar hzero hbinary hprod taps additions ha
  intro ctx n A u hm b hb
  exact list_minorant Q hQ hreg hops D ht ctx (hd ctx) n A u b hm hb
    (fun I _ w j hw hs hz N v hnz => appended_jensen Q hJensen (listData D ctx) u n A b I w j hw hs hz N v hnz)
end TapAvailability
end


noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology Pointwise
set_option maxHeartbeats 2000000

namespace TapMain
open Sect TapMotionFinish TapMidpointFold TapConvexWire TapWireCost
universe u
variable {K : Type u} [Field K]

theorem amplified (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
    {A : Type} [Fintype A] (d : A → ℕ) (r : ℕ)
    (U : (∀ j, Fin (d j)) → Fin r → K) (hn : ∃ a i,U a i≠0)
    (x : A → Sect.Point) (p q : Sect.Point) :
    ∃ W, amplifiedEstimate (realBase Q d r U x) r p q W := by
  classical
  by_cases h : p=q
  · subst q
    refine ⟨0,?_⟩
    intro n l hn hl hq
    have he : (1/2:ℝ) • p + (1/2:ℝ) • p = p := by
      rw [← add_smul]; norm_num
    have hd : distance p p = 0 := by
      unfold distance
      rw [show (⟨p.1-p.1,p.2-p.2⟩:ℂ) = 0 by apply Complex.ext <;> simp, norm_zero]
    rw [he,hd]
    simp
  · let X : Sites A → Sect.Point := Sum.elim x (Sum.elim (fun _ => p) (Sum.elim (fun _ => midPoint p q) (fun _ => q)))
    let L := Set.range X
    letI : Fintype L := Fintype.ofFinite _
    let i : Sites A → L := fun j => ⟨X j,⟨j,rfl⟩⟩
    letI : Nonempty L := ⟨i leftSite⟩
    have h0 : p ≠ midPoint p q := by
      intro hh; apply h; apply Prod.ext
      · have e := congrArg Prod.fst hh; simp [midPoint] at e; linarith
      · have e := congrArg Prod.snd hh; simp [midPoint] at e; linarith
    have h1 : midPoint p q ≠ q := by
      intro hh; apply h; apply Prod.ext
      · have e := congrArg Prod.fst hh; simp [midPoint] at e; linarith
      · have e := congrArg Prod.snd hh; simp [midPoint] at e; linarith
    have hc : (1/2:ℝ) • p + (1/2:ℝ) • q = midPoint p q := by
      apply Prod.ext <;> simp [midPoint] <;> ring
    refine ⟨Sect.width L Subtype.val,?_⟩
    have be : TapMidpointFold.baseTensor d U =
        typed (TapMotionFinish.BaseFam d r) (fun y => U (fun j => y (Sum.inl j)) (y (Sum.inr ()))) := by
      unfold TapMidpointFold.baseTensor
      congr 1
    have hpL : X ∘ baseInclusion leftSite = Sum.elim x (fun _ => p) := by
      funext j; cases j <;> rfl
    have hpR : X ∘ baseInclusion rightSite = Sum.elim x (fun _ => q) := by
      funext j; cases j <;> rfl
    have hpM : X ∘ baseInclusion midSite = Sum.elim x (fun _ => midPoint p q) := by
      funext j; cases j <;> rfl
    have hl' := left_pad Q hr ho d U X
    have hm' := mid_pad Q hr ho d U X
    have hr' := right_pad Q hr ho d U X
    rw [hpL,be] at hl'
    rw [hpM,be] at hm'
    rw [hpR,be] at hr'
    have H := hBound Q hr ho hp d U hn X (Subtype.val : L → Sect.Point)
      Subtype.val_injective i (fun _ => rfl) h0 h1 h
      (midpoint_distances p q).1 (midpoint_distances p q).2
      (realBase Q d r U x p) (realBase Q d r U x q) (realBase Q d r U x (midPoint p q))
      (hl'.symm.trans (base_coe Q hp d r U hn x p).symm)
      (hr'.symm.trans (base_coe Q hp d r U hn x q).symm)
      (hm'.symm.trans (base_coe Q hp d r U hn x (midPoint p q)).symm)
    intro n l hn' hl hq
    rw [hc]
    exact H n l hn' hl hq

theorem singleLeg (Q : QType K) (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q) :
    TapAvailability.SingleLegJensen Q := by
  classical
  intro J _ x j T hn I _ w z hw hs
  let A := {a : J // a ≠ j}
  letI : Fintype A := Fintype.ofFinite _
  let e : A ⊕ Unit ≃ J := Equiv.ofBijective (Sum.elim Subtype.val (fun _ => j)) (by
    constructor
    · intro a b h
      rcases a with a|a <;> rcases b with b|b
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (a.property h).elim
      · exact (b.property h.symm).elim
      · congr
    · intro a
      by_cases h : a=j
      · exact ⟨Sum.inr (),h.symm⟩
      · exact ⟨Sum.inl ⟨a,h⟩,rfl⟩)
  let d : A → ℕ := fun a => T.1 a.val
  let r := T.1 j
  let U (a : ∀ i : A, Fin (d i)) (b : Fin r) : K :=
    T.2 (fun i => if h : i=j then Fin.cast (congrArg T.1 h.symm) b else a ⟨i,h⟩)
  have hU : ∃ a b, U a b ≠ 0 := by
    obtain ⟨y,hy⟩ := hn
    refine ⟨fun a => y a.val,y j,?_⟩
    have he : (fun i => if h : i=j then Fin.cast (congrArg T.1 h.symm) (y j) else y i) = y := by
      funext i
      split
      · next h => subst i; rfl
      · rfl
    simpa [U,he] using hy
  let x' : A → Sect.Point := fun a => x a.val
  have eqval (p : Sect.Point) :
      realBase Q d r U x' p = (Q J (TapAvailability.movePoint x j p) T).toReal := by
    unfold realBase baseValue
    congr 1
    let B := typed (TapMotionFinish.BaseFam d r) (fun y => U (fun j => y (Sum.inl j)) (y (Sum.inr ())))
    let y := TapAvailability.movePoint x j p
    have hz : Sum.elim x' (fun _ => p) = y ∘ e := by
      funext a
      rcases a with a|a
      · change x a.val = TapAvailability.movePoint x j p a.val
        simp [TapAvailability.movePoint,a.property]
      · change p = TapAvailability.movePoint x j p j
        simp [TapAvailability.movePoint]
    rw [hz]
    change Q (A ⊕ Unit) (y ∘ e) B = Q J y T
    let E (a : A ⊕ Unit) : Fin (B.1 a) ≃ Fin (T.1 (e a)) :=
      (Fintype.equivFin (TapMotionFinish.BaseFam d r a)).symm.trans (by
        cases a <;> exact Equiv.refl _)
    apply TapIndexedTransport.Q_relabel hr ho e y B T E
    intro v
    dsimp only [B,typed]
    unfold U
    apply congrArg T.2
    funext i
    by_cases h : i=j
    · subst i
      simp [E,e]
      change v j = (Fintype.equivFin (Fin r)).symm (Fintype.equivFin (Fin r) (v j))
      exact (Equiv.symm_apply_apply _ _).symm
    · simp [E,e,h]
      change v i = (Fintype.equivFin (Fin (d ⟨i,h⟩))).symm (Fintype.equivFin _ (v i))
      exact (Equiv.symm_apply_apply _ _).symm
  have H := base_jensen Q hr ho hp d r U hU x' (amplified Q hr ho hp d r U hU x') w z hw hs
  simpa only [eqval] using H
end TapMain

namespace TapPrimitivePressure
open Sect SectCompD TapSectors TapIndexedTransport TapPrimitivePull TapRemainingPull TapRowProduct
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I
def Mode (Q : QType K) (integral : K → Prop) : Prop :=
  (∀ (J : Type) [Fintype J] (x : J → Point),
    (Function.Injective x → ∀ T U L, takesTo J T U L → Q J x U ≤ Q J x T) ∧
    (∀ (a : Real), 0 < a → ∀ T, Q J (scalePlace J a x) T = (a : EReal) * Q J x T)) ∨
  (∃ (p : Nat) (v : AbsoluteValue K Real) (parameter : Real),
    Nat.Prime p ∧ 0 < parameter ∧ IsNonarchimedean v ∧
    (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) ∧
    (∀ (J : Type) [Fintype J] (x : J → Point),
      (Function.Injective x → ∀ T U L, integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
      (∀ (c : K), c ≠ 0 → ∀ T, Q J x (scaleCoeff J c T) = Q J x T + ((parameter * Real.log (v c)) : EReal))) ∧
    (∀ c, integral c → v c ≤ 1))

theorem Mode.ops {Q : QType K} {integral : K → Prop} (h : Mode Q integral) : QOps Q := by
  rcases h with hg|⟨p,v,t,hp,ht,hn,hv,ho,hi⟩
  · exact Or.inl hg
  · exact Or.inr ⟨p,v,t,hp,ht,hn,hv,ho⟩

theorem common_maps_le_mode {I J : Type} [Fintype I] [Fintype J] {Q : QType K}
    (hr : QRegroup Q) {integral : K → Prop} (ho : Mode Q integral) (x : I → Point) (y : J → Point)
    (T : Tensor I K) (U : Tensor J K)
    (A : LocalMaps (Common x y) (regroup _ _ (oldMap x y) T) (regroup _ _ (newMap x y) U))
    (hA : takesTo _ _ _ A) (hI : ∀ v : AbsoluteValue K Real, (∀ c, integral c → v c ≤ 1) → integralMaps _ v _ _ A) :
    Q J y U ≤ Q I x T := by
  rw [← hr J (Common x y) y Subtype.val (newMap x y) (fun _ => rfl) U,
      ← hr I (Common x y) x Subtype.val (oldMap x y) (fun _ => rfl) T]
  rcases ho with hg|⟨p,v,param,hp,ht,hna,hv,hgeom,hint⟩
  · exact (hg _ _).1 Subtype.val_injective _ _ _ hA
  · exact (hgeom _ _).1 Subtype.val_injective _ _ _ (hI v hint) hA
variable {J R M F : Type} [Fintype J] [Fintype R] [Fintype M] [Fintype F]
variable {Q : QType K} (hr : QRegroup Q) (ho : QOps Q) (hp : QProps Q)
variable {integral : K → Prop} (hm : Mode Q integral)
include hr hp hm

theorem held_pressure_mode (D : TapData J R M F K) (x : Point) (c : Fin (D.dim D.center) → K)
    (H : ((j : {j : J // D.place j = x}) → Fin (D.dim j.val)) → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val))
    (hint : ∀ l, integral (c l)) :
    indexedPressure Q (D.append (x,0) (fun l => MvPolynomial.C (c l))) ≤ indexedPressure Q D := by
  let E := D.append (x,0) (fun l => MvPolynomial.C (c l))
  let p := oldMap D.position E.position
  let q := newMap D.position E.position
  let s := q (Sum.inr extra)
  have h₀ : ∀ j, q (ll j) = p j := append_oldMap D _ _
  let H' : LocalTuple D p s → K := fun z => H (fun j =>
    z ⟨j.val,Subtype.ext j.property⟩)
  have hc' : ∀ l, c l = H' (fun j => D.labels l j.val) := hc
  unfold indexedPressure
  apply pressure_pull hp _ _ _ _ _ _ (fun a => (copyTot a.1,a.2))
  · intro N a _
    obtain ⟨M,hM,hi⟩ := held_takesTo D (x,0) c N a.1 a.2 p q h₀ s rfl H' hc'
    exact common_maps_le_mode hr hm D.position E.position _ _ M hM
      (fun v hv => hi v (fun l => hv _ (hint l)))
  · intro a
    rw [copyTot_score D _ _ _ _ rfl]
  · intro C
    exact ⟨C,fun N a hd hm => ⟨fun d => hd (ld d),hm⟩⟩

theorem scalar_pressure_mode (D : TapData J R M F K) (f : F) (c : K)
    (hint : integral c) :
    indexedPressure Q (D.append (D.pair f) (fun l => MvPolynomial.C c * D.signal f l)) ≤ indexedPressure Q D := by
  let E := D.append ((D.pair f).1,0) (fun _ => MvPolynomial.C c)
  let B := prodData E (Sum.inl f) (Sum.inr ())
  have h₀ : indexedPressure Q E ≤ indexedPressure Q D :=
    held_pressure_mode hr hp hm D (D.pair f).1 (fun _ => c) (fun _ => c) (fun _ => rfl)
      (fun _ => hint)
  have h₁ : indexedPressure Q B ≤ indexedPressure Q E :=
    product_pressure hr hm.ops hp E (Sum.inl f) (Sum.inr ()) rfl
  have h₂ : indexedPressure Q ((D.append (D.pair f) (fun l => MvPolynomial.C c * D.signal f l)).append
        ((D.pair f).1,0) (fun _ => MvPolynomial.C c)) = indexedPressure Q B := by
    rw [← scalar_swap hr hm.ops hp D f c]
    exact reindex_pressure hr hm.ops hp _ _
  exact (delete_pressure hr hm.ops hp _ _ _).trans (h₂.le.trans (h₁.trans h₀))

theorem list_held_mode (D : TapData J R M F K) (taps : List (Tap D)) (x : Point)
    (c : Fin (D.dim D.center) → K)
    (H : ((j : {j : J // D.place j = x}) → Fin (D.dim j.val)) → K)
    (hc : ∀ l, c l = H (fun j => D.labels l j.val))
    (hint : ∀ l, integral (c l)) :
    listPressure (Q:=Q) D (taps++[((x,0),fun l => MvPolynomial.C (c l))]) = listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr hm.ops hp D taps _ (held_pressure_mode hr hp hm (listData D taps) x c H hc hint)

theorem list_scalar_mode (D : TapData J R M F K) (taps : List (Tap D)) (f : Fin taps.length) (c : K)
    (hint : integral c) :
    listPressure (Q:=Q) D (taps++[((taps.get f).1,fun l => MvPolynomial.C c * (taps.get f).2 l)]) =
      listPressure (Q:=Q) D taps :=
  list_eq_of_append_le hr hm.ops hp D taps _ (scalar_pressure_mode hr hp hm (listData D taps) f c hint)
end TapPrimitivePressure

namespace TapMain
open Sect TapSectors TapIndexedTransport
universe u
variable {K : Type u} [Field K] {J R M : Type} [Fintype J] [Fintype R] [Fintype M]
variable {Q : QType K} (hreg : QRegroup Q) (hQ : QProps Q) {integral : K → Prop}
variable (hm : TapPrimitivePressure.Mode Q integral) (D : TapData J R M Empty K)
variable (hcenter : D.place D.center = (0,0))
include hreg hQ hm hcenter
theorem binary_list (ctx : List (TapPrimitivePressure.Tap D)) (a : TapPressure.Pair)
      (u v : Fin (D.dim D.center) → MvPolynomial (Sum R M) K) (hu : (a,u)∈ctx) (hv : (a,v)∈ctx) :
      TapAvailability.listPressure Q D (ctx++[(a,fun l => u l+v l)]) ≤ TapAvailability.listPressure Q D ctx := by
    obtain ⟨f,hf⟩ := List.mem_iff_get.mp hu
    obtain ⟨g,hg⟩ := List.mem_iff_get.mp hv
    by_cases hfg : f=g
    · have huv : u=v := by
        subst g
        exact congrArg Prod.snd (hf.symm.trans hg)
      subst v
      have H := TapPrimitivePressure.list_scalar hreg hm.ops hQ D ctx f ((1:K)+1) (by
        intro val p param hp ht hn hv
        exact (hn 1 1).trans (by simp))
      rw [hf] at H
      change TapPrimitivePressure.listPressure (Q:=Q) D (ctx++[(a,fun l => u l+u l)]) ≤ TapPrimitivePressure.listPressure (Q:=Q) D ctx
      simpa [map_add,add_mul] using H.le
    · have hpairs : (TapPrimitivePressure.listData D ctx).pair f = (TapPrimitivePressure.listData D ctx).pair g :=
        (congrArg Prod.fst hf).trans (congrArg Prod.fst hg).symm
      have H := TapBinaryBind.binary_pressure Q hQ hm.ops hreg (TapPrimitivePressure.listData D ctx) f g hfg hpairs 1 1 hcenter
        (fun _ val _ _ _ _ _ => by simp)
      have hsig : TapLinear.linearSignal (TapPrimitivePressure.listData D ctx) f g 1 1 = fun l => u l+v l := by
        funext l
        simp only [TapLinear.linearSignal,TapPrimitivePressure.listData,map_one,one_mul]
        change (ctx.get f).2 l + (ctx.get g).2 l = u l+v l
        rw [hf,hg]
      change TapIndexedTransport.indexedPressure Q ((TapPrimitivePressure.listData D ctx).append ((TapPrimitivePressure.listData D ctx).pair f) (TapLinear.linearSignal (TapPrimitivePressure.listData D ctx) f g 1 1)) ≤
        TapIndexedTransport.indexedPressure Q (TapPrimitivePressure.listData D ctx) at H
      rw [hsig] at H
      have hf' : (TapPrimitivePressure.listData D ctx).pair f = a := congrArg Prod.fst hf
      rw [hf'] at H
      have H' : TapIndexedTransport.indexedPressure Q ((TapPrimitivePressure.listData D ctx).append a (fun l => u l+v l)) ≤
          TapIndexedTransport.indexedPressure Q (TapPrimitivePressure.listData D ctx) := H
      have heq := TapPrimitivePressure.list_eq_of_append_le hreg hm.ops hQ D ctx (a,fun l => u l+v l) H'
      exact heq.le

end TapMain

end
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000


theorem TapsAndProfiles : (
let Point := _root_.Real × _root_.Real
let Pair := Point × _root_.Real
let affine (a : Pair) (P : Point) : _root_.Real :=
  a.1.1 * P.1 + a.1.2 * P.2 + a.2
let maximum (n : _root_.Nat) (A : _root_.Fin (n + 1) → Pair) (P : Point) : _root_.Real :=
  ⨆ j, affine (A j) P
let minimum (n : _root_.Nat) (A : _root_.Fin (n + 1) → Pair) (P : Point) : _root_.Real :=
  ⨅ j, affine (A j) P
let profile (f : Point → _root_.Real) : Prop :=
  _root_.Continuous f ∧
    ∃ (n : _root_.Nat) (halfspaces : _root_.Fin (n + 1) → _root_.List Pair)
      (pieces : _root_.Fin (n + 1) → Pair),
      (∀ P, ∃ j, ∀ a ∈ halfspaces j, affine a P ≤ 0) ∧
      ∀ j P, (∀ a ∈ halfspaces j, affine a P ≤ 0) → f P = affine (pieces j) P
let convolution (f g : Point → _root_.Real) (P : Point) : _root_.EReal :=
  ⨅ X : Point, ((f X + g (P - X) : _root_.Real) : _root_.EReal)
let finiteSomewhere (c : Point → _root_.EReal) : Prop :=
  ∃ (P : Point) (r : _root_.Real), c P = (r : _root_.EReal)
(∀ f g, profile f → profile g → finiteSomewhere (convolution f g) →
  ∃ h, profile h ∧ ∀ P, convolution f g P = (h P : _root_.EReal)) ∧
(∀ f, profile f →
  (∃ (n : _root_.Nat) (G : _root_.Fin (n + 1) → Point → _root_.Real),
    (∀ i, profile (G i) ∧ _root_.ConvexOn _root_.Real _root_.Set.univ (G i)) ∧
    ∀ P, f P = ⨅ i, G i P) ∧
  (∃ (n : _root_.Nat) (m : _root_.Fin (n + 1) → _root_.Nat)
    (A : (i : _root_.Fin (n + 1)) → _root_.Fin (m i + 1) → Pair),
    ∀ P, f P = ⨆ i, minimum (m i) (A i) P)) ∧
  (∀ (K : Type*) [_root_.Field K],
    let Tensor (J : Type) (C : Type _) := Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → C
    let nonzero (J : Type) (T : Tensor J K) : Prop := ∃ i, T.2 i ≠ 0
    let unit (J : Type) : Tensor J K := ⟨fun _ => 1, fun _ => 1⟩
    let product (J : Type) (T U : Tensor J K) : Tensor J K :=
      ⟨fun j => T.1 j * U.1 j, fun i =>
        T.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).1) *
        U.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).2)⟩
    let regroup (J L : Type) [_root_.Fintype J] (f : J → L) (T : Tensor J K) : Tensor L K :=
      let Block (l : L) := (j : {j : J // f j = l}) → _root_.Fin (T.1 j.val)
      letI (l : L) : _root_.Fintype (Block l) := _root_.Fintype.ofFinite _
      let decode (l : L) := (_root_.Fintype.equivFin (Block l)).symm
      ⟨fun l => _root_.Fintype.card (Block l),
        fun i => T.2 (fun j => decode (f j) (i (f j)) ⟨j, rfl⟩)⟩
    let directSum (J : Type) [_root_.Fintype J] (T U : Tensor J K) : Tensor J K :=
      ⟨fun j => T.1 j + U.1 j, fun i =>
        if h : ∀ j, (i j).val < T.1 j then
          T.2 (fun j => _root_.Fin.castLT (i j) (h j))
        else if h : ∀ j, T.1 j ≤ (i j).val then
          U.2 (fun j => _root_.Fin.subNat (T.1 j)
            (_root_.Fin.cast (_root_.Nat.add_comm _ _) (i j)) (h j))
        else 0⟩
    let scaleCoeff (J : Type) (c : K) (T : Tensor J K) : Tensor J K := ⟨T.1, fun i => c * T.2 i⟩
    let scalePlace (J : Type) (a : _root_.Real) (x : J → Point) : J → Point :=
      fun j => (a * (x j).1, a * (x j).2)
    let width (J : Type) [_root_.Fintype J] (x : J → Point) : _root_.Real :=
      if h : (_root_.Finset.univ : _root_.Finset J).Nonempty then
        (1 / 2) * _root_.intervalIntegral
          (fun θ => _root_.Finset.sup' (_root_.Finset.univ : _root_.Finset J) h
            (fun j => (x j).1 * _root_.Real.cos θ + (x j).2 * _root_.Real.sin θ))
          0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
      else 0
    let LocalMaps (J : Type) (T U : Tensor J K) :=
      (j : J) → _root_.Matrix (_root_.Fin (U.1 j)) (_root_.Fin (T.1 j)) K
    let image (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps J T U) :
        ((j : J) → _root_.Fin (U.1 j)) → K :=
      letI : _root_.DecidableEq J := _root_.Classical.decEq J
      fun y => _root_.Finset.sum _root_.Finset.univ (fun x =>
        T.2 x * _root_.Finset.prod _root_.Finset.univ (fun j => L j (y j) (x j)))
    let takesTo (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
      ∀ y, U.2 y = image J T U L y
    let integralMaps (J : Type) (v : _root_.AbsoluteValue K _root_.Real)
        (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
      ∀ j y x, v (L j y x) ≤ 1
    ∀ Q : ∀ (J : Type) [_root_.Fintype J], (J → Point) → Tensor J K → _root_.EReal,
      (∀ (J L : Type) [_root_.Fintype J] [_root_.Fintype L]
          (x : J → Point) (y : L → Point) (f : J → L),
        (∀ j, y (f j) = x j) → ∀ T, Q L y (regroup J L f T) = Q J x T) →
      (∀ (J : Type) [_root_.Fintype J] (x : J → Point),
        Q J x (unit J) = 0 ∧
        (∀ T, (Q J x T = ⊥ ↔ ¬ nonzero J T) ∧ Q J x T < ⊤) ∧
        (∀ T U, Q J x (product J T U) = Q J x T + Q J x U) ∧
        (_root_.Function.Injective x → _root_.Nonempty J → ∀ T U, let w := width J x
          (0 < w →
            _root_.EReal.exp (Q J x (directSum J T U) / (w : _root_.EReal)) =
              _root_.EReal.exp (Q J x T / (w : _root_.EReal)) +
                _root_.EReal.exp (Q J x U / (w : _root_.EReal))) ∧
          (w = 0 → Q J x (directSum J T U) = _root_.Max.max (Q J x T) (Q J x U)))) →
      let geometric : Prop :=
        ∀ (J : Type) [_root_.Fintype J] (x : J → Point),
          (_root_.Function.Injective x → ∀ T U L, takesTo J T U L → Q J x U ≤ Q J x T) ∧
          (∀ (a : _root_.Real), 0 < a → ∀ T,
            Q J (scalePlace J a x) T = (a : _root_.EReal) * Q J x T)
      let localEvaluation (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real)
          (parameter : _root_.Real) : Prop :=
        _root_.Nat.Prime p ∧ 0 < parameter ∧ _root_.IsNonarchimedean v ∧
        (∀ r : _root_.Rat, v (r : K) = (_root_.padicNorm p r : _root_.Real)) ∧
        ∀ (J : Type) [_root_.Fintype J] (x : J → Point),
          (_root_.Function.Injective x → ∀ T U L,
            integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
          (∀ (c : K), c ≠ 0 → ∀ T,
            Q J x (scaleCoeff J c T) = Q J x T + ((parameter * _root_.Real.log (v c)) : _root_.EReal))
    let Index (D M : Type) := (D → _root_.Nat) × _root_.Finsupp M _root_.Nat
    let sector (J D M : Type) [_root_.Fintype J] [_root_.Fintype D] [_root_.DecidableEq M]
        (loc : D → J) (dim : J → _root_.Nat)
        (coefficient : ((j : J) → _root_.Fin (dim j)) → (D → _root_.Nat) → _root_.MvPowerSeries M K)
        (N : _root_.Nat) (a : Index D M) : Tensor J K :=
      let LegIndex (j : J) :=
        (_root_.Fin N → _root_.Fin (dim j)) ×
          ((d : {d : D // loc d = j}) →
            {v : _root_.Fin N → _root_.Fin (a.1 d.val + 1) //
              _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = a.1 d.val})
      letI (j : J) : _root_.Fintype (LegIndex j) := _root_.Fintype.ofFinite _
      let decode (j : J) := (_root_.Fintype.equivFin (LegIndex j)).symm
      ⟨fun j => _root_.Fintype.card (LegIndex j), fun i =>
        _root_.MvPowerSeries.coeff a.2
          (_root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
            coefficient (fun j => (decode j (i j)).1 h)
              (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val)))⟩
    let score (R F M : Type) [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype M]
        (t : _root_.Real) (σ : R → _root_.Real) (b : F → _root_.Real) (χ : M → _root_.Real)
        (a : Index (_root_.Sum R F) M) : _root_.Real :=
      (_root_.Finset.sum _root_.Finset.univ (fun f => b f * (a.1 (_root_.Sum.inr f) : _root_.Real)) -
        _root_.Finset.sum _root_.Finset.univ (fun r => σ r * (a.1 (_root_.Sum.inl r) : _root_.Real))) / t +
        _root_.Finset.sum _root_.Finset.univ (fun m => χ m * (a.2 m : _root_.Real))
    let admissible (J D M : Type) (A : _root_.Nat → Index D M → Tensor J K)
        (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index D M) : Prop :=
      (∀ i, 0 < n i) ∧ _root_.StrictMono n ∧ (∀ i, nonzero J (A (n i) (a i))) ∧
        ∃ C : _root_.Nat, (∀ i d, (a i).1 d ≤ C * n i) ∧ (∀ i m, (a i).2 m ≤ C * n i)
    let pressure (J D M : Type) [_root_.Fintype J] (place : J → Point)
        (A : _root_.Nat → Index D M → Tensor J K) (u : Index D M → _root_.Real) : _root_.EReal :=
      ⨆ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index D M)
        (_ : admissible J D M A n a),
        _root_.Filter.limsup
          (fun i => (Q J place (A (n i) (a i)) + (u (a i) : _root_.EReal)) /
            ((n i : _root_.Real) : _root_.EReal)) _root_.Filter.atTop
    let Mono (integral : K → Prop) : Prop :=
      geometric ∧ (∀ c, integral c) ∨
      ∃ (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real),
        localEvaluation p v parameter ∧ ∀ c, (integral c ↔ v c ≤ 1)
    ∀ (integral : K → Prop), Mono integral →
    ∀ (J R M : Type) [_root_.Fintype J] [_root_.Fintype R] [_root_.Fintype M],
    letI : _root_.DecidableEq M := _root_.Classical.decEq M
    letI : _root_.DecidableEq J := _root_.Classical.decEq J
    letI : _root_.DecidableEq R := _root_.Classical.decEq R
    ∀ (place : J → Point) (center : J), place center = (0, 0) →
    ∀ (dim : J → _root_.Nat), 0 < dim center →
    let Label := _root_.Fin (dim center)
    let Signal := Label → _root_.MvPolynomial (_root_.Sum R M) K
    let Taps := _root_.List (Pair × Signal)
    ∀ (labels : Label → (j : J) → _root_.Fin (dim j)), (∀ l, labels l center = l) →
    ∀ (rows : R → Pair) (weight : Label → _root_.MvPowerSeries (_root_.Sum R M) K),
      (∀ l, _root_.MvPowerSeries.constantCoeff (weight l) = 1) →
    ∀ (t : _root_.Real), 0 < t →
    ∀ (χ : M → _root_.Real),
    let held (x : Point) (u : Signal) : Prop :=
      ∃ decode : ((j : {j : J // place j = x}) → _root_.Fin (dim j.val)) → K,
        ∀ l, let c := decode (fun j => labels l j.val)
        integral c ∧ u l = _root_.MvPolynomial.C c
    let tapAvailable (taps : Taps) (a : Pair) (u : Signal) : Prop :=
      ∀ available : Pair → Signal → Prop,
        (∀ a u, (a, u) ∈ taps → available a u) →
        (∀ (n : _root_.Nat) (A : _root_.Fin (n + 1) → Pair) u,
          (∀ j, available (A j) u) →
          ∀ b, (∀ P, affine b P ≤ maximum n A P) → available b u) →
        (∀ r : R, available (rows r) (fun _ => _root_.MvPolynomial.X (_root_.Sum.inl r))) →
        (∀ x u, held x u → available (x, 0) u) →
        (∀ (n : _root_.Nat) (a : Pair) (coeff : _root_.Fin n → K) (signals : _root_.Fin n → Signal),
          (∀ j, integral (coeff j) ∧ available a (signals j)) →
          available a (fun l => _root_.Finset.sum _root_.Finset.univ (fun j =>
            _root_.MvPolynomial.C (σ := _root_.Sum R M) (coeff j) * signals j l))) →
        (∀ (x : Point) (b c : _root_.Real) u v,
          available (x, b) u → available (x, c) v →
          available (x, b + c) (fun l => u l * v l)) →
        available a u
    let read (taps : Taps) (f : Point → _root_.Real) (u : Signal) : Prop :=
      ∃ (n : _root_.Nat) (A : _root_.Fin (n + 1) → Pair),
        f = maximum n A ∧ ∀ j, tapAvailable taps (A j) u
    let tapPressure (taps : Taps) : _root_.EReal :=
      let F := _root_.Fin taps.length
      let D := _root_.Sum R F
      let Leg := _root_.Sum J D
      letI : _root_.DecidableEq Leg := _root_.Classical.decEq Leg
      let dim' : Leg → _root_.Nat := _root_.Sum.elim dim (fun _ => 1)
      let position : Leg → Point := _root_.Sum.elim place
        (_root_.Sum.elim (fun r => (rows r).1) (fun f : F => (taps.get f).1.1))
      let coefficient (x : (j : Leg) → _root_.Fin (dim' j)) (degrees : D → _root_.Nat) :
          _root_.MvPowerSeries M K :=
        let l : Label := x (_root_.Sum.inl center)
        let compatible : Prop := ∀ j : J, x (_root_.Sum.inl j) = labels l j
        letI : _root_.Decidable compatible := _root_.Classical.propDecidable compatible
        if compatible then
          let series := weight l *
            _root_.Finset.prod (_root_.Finset.univ : _root_.Finset F) (fun f =>
              _root_.MvPolynomial.toMvPowerSeries ((taps.get f).2 l) ^ degrees (_root_.Sum.inr f))
          fun k => _root_.MvPowerSeries.coeff
            (_root_.Finsupp.equivFunOnFinite.symm
              (_root_.Sum.elim (fun r : R => degrees (_root_.Sum.inl r)) (fun m : M => k m))) series
        else 0
      pressure Leg D M position (sector Leg D M _root_.Sum.inr dim' coefficient)
        (score R F M t (fun r => (rows r).2) (fun f => (taps.get f).1.2) χ)
    ∀ taps : Taps,
      (∀ i : _root_.Fin taps.length, tapPressure (taps.eraseIdx i.val) ≤ tapPressure taps) ∧
      (∀ additions : Taps,
        (∀ a u, (a, u) ∈ additions → tapAvailable taps a u) →
        tapPressure (taps ++ additions) = tapPressure taps) ∧
      (∀ (f g : Point → _root_.Real) (u v : Signal), read taps f u → read taps g v →
        finiteSomewhere (convolution f g) →
        ∃ h : Point → _root_.Real,
          (∀ P, convolution f g P = (h P : _root_.EReal)) ∧
          read taps h (fun l => u l * v l))
)
) :=
(by
  classical
  refine ⟨TapProfileFinish.convolution_profile, TapProfile.representation, ?_⟩
  intro K inst
  dsimp only
  intro Q hr hp integral hmono J R M instJ instR instM
  try dsimp only
  intro place center hcenter dim hdim labels hlabels rows weight hweight t ht χ
  try dsimp only
  intro taps
  let D : TapSectors.TapData J R M Empty K :=
    { dim := dim, center := center, place := place, labels := labels, rows := rows,
      pair := Empty.elim, signal := Empty.elim, weight := weight, t := t, χ := χ }
  have hreg : Sect.QRegroup Q := hr
  have hQ : Sect.QProps Q := hp
  have hm : TapPrimitivePressure.Mode Q integral := by
    rcases hmono with ⟨hg,hint⟩ | ⟨p,v,param,⟨hprime,hparam,hna,hv,hops⟩,hint⟩
    · exact Or.inl hg
    · exact Or.inr ⟨p,v,param,hprime,hparam,hna,hv,hops,fun c hc => (hint c).mp hc⟩
  let P := TapAvailability.listPressure Q D
  let held : Sect.Point → (Fin (dim center) → MvPolynomial (Sum R M) K) → Prop :=
    fun x u => ∃ decode : ((j : {j : J // place j = x}) → Fin (dim j.val)) → K,
      ∀ l, integral (decode (fun j => labels l j.val)) ∧ u l = MvPolynomial.C (decode (fun j => labels l j.val))
  have hdel := TapPrimitivePressure.listErase_pressure hreg hm.ops hQ D
  have happend (ctx : List (TapPrimitivePressure.Tap D)) (a : TapPrimitivePressure.Tap D) :
      P ctx ≤ P (ctx++[a]) := by
    have H := TapPrimitivePressure.delete_pressure hreg hm.ops hQ (TapPrimitivePressure.listData D ctx) a.1 a.2
    change TapPrimitivePressure.listPressure (Q:=Q) D ctx ≤ TapPrimitivePressure.listPressure (Q:=Q) D (ctx++[a])
    rw [TapPrimitivePressure.listAppend_pressure hreg hm.ops hQ D ctx a]
    exact H
  have hdup (ctx : List (TapPrimitivePressure.Tap D)) (a : TapPrimitivePressure.Tap D) (ha : a∈ctx) :
      P (ctx++[a]) = P ctx := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    rw [← hi]
    exact TapPrimitivePressure.list_duplicate hreg hm.ops hQ D ctx i
  have hrow (ctx : List (TapPrimitivePressure.Tap D)) (r : R) :
      P (ctx++[(D.rows r,fun _ => MvPolynomial.X (Sum.inl r))]) ≤ P ctx :=
    (TapPrimitivePressure.list_row hreg hm.ops hQ D ctx r).le
  have hheld (ctx : List (TapPrimitivePressure.Tap D)) (x : Sect.Point) (u : Fin (D.dim D.center) → MvPolynomial (Sum R M) K)
      (hu : held x u) : P (ctx++[((x,0),u)]) ≤ P ctx := by
    obtain ⟨H,hH⟩ := hu
    let c : Fin (D.dim D.center) → K := fun l => H (fun j => D.labels l j.val)
    have he : u = fun l => MvPolynomial.C (c l) := funext (fun l => (hH l).2)
    rw [he]
    exact (TapPrimitivePressure.list_held_mode hreg hQ hm D ctx x c H (fun _ => rfl) (fun l => (hH l).1)).le
  have hscalar (ctx : List (TapPrimitivePressure.Tap D)) (a : TapPressure.Pair)
      (u : Fin (D.dim D.center) → MvPolynomial (Sum R M) K) (c : K) (hc : integral c) (hu : (a,u)∈ctx) :
      P (ctx++[(a,fun l => MvPolynomial.C c * u l)]) ≤ P ctx := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
    have H := TapPrimitivePressure.list_scalar_mode hreg hQ hm D ctx i c hc
    rw [hi] at H
    exact H.le
  have hzero (ctx : List (TapPrimitivePressure.Tap D)) (a : TapPressure.Pair) :
      P (ctx++[(a,fun _ => 0)]) ≤ P ctx :=
    (TapPrimitivePressure.list_zero hreg hm.ops hQ D ctx a).le
  have hbinary := TapMain.binary_list hreg hQ hm D hcenter
  have hprod (ctx : List (TapPrimitivePressure.Tap D)) (x : Sect.Point) (b c : ℝ)
      (u v : Fin (D.dim D.center) → MvPolynomial (Sum R M) K) (hu : ((x,b),u)∈ctx) (hv : ((x,c),v)∈ctx) :
      P (ctx++[((x,b+c),fun l => u l*v l)]) ≤ P ctx := by
    obtain ⟨f,hf⟩ := List.mem_iff_get.mp hu
    obtain ⟨g,hg⟩ := List.mem_iff_get.mp hv
    have hfg : (ctx.get f).1.1 = (ctx.get g).1.1 := by rw [hf,hg]
    have H := TapPrimitivePressure.list_product hreg hm.ops hQ D ctx f g hfg
    rw [hf,hg] at H
    exact H.le
  have hclosure := TapAvailability.list_closure Q hQ hreg hm.ops (TapMain.singleLeg Q hreg hm.ops hQ)
      D ht integral held happend hdup hrow hheld hscalar hzero hbinary hprod
  refine ⟨hdel taps, hclosure taps, ?_⟩
  exact TapAvailability.read_product taps integral rows held)
