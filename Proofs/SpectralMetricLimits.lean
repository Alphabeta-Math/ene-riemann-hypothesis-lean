import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Proofs.SpectralIndexMotion

set_option maxHeartbeats 2000000

/- Manuscript Lemma 4.7, p.18, Sources/paper.tex lines 1293–1312, https://hexagonmath.org/pdf/2612.02867v1#page=18. The proof follows the author's Cauchy and ultrafilter limiting argument. Rescaling is explicit; completion approximants and arbitrary convergent sequences use checked motion inequality; bounded pointed sections define a pseudometric by ultrafilter distance limits and then use the separation quotient, with representative independence from the same motion estimate. Width lower bounds, actual pointwise spectral transfer by exponentiation, exact finite fiber-coordinate regrouping and trivial-leg inclusion transport supply the remaining finite-support axioms. Empty supports are handled by literal tensor equality, not by assuming a zero value or positive width. Source-faithful: exact reviewed statement unchanged; no new hypothesis. The actual author-cited OpenAI reference consulted for inspiration only is https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b), via_wire, move_leg_left, move_one, real_on_comap; Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Strategy only, no imported or assumed OpenAI theorem. All checked external proof dependencies come solely from pinned Mathlib https://github.com/leanprover-community/mathlib4/tree/6174942a3eb82a0cae809731eeda21bf09eece8c, and independently checked native Proofs.SpectralIndexMotion. No separate Alphabeta numbered proof available; no genuine source error was found. A–D native helper supports compiled together once in SMLBase; exact endpoint SMLFinish.finish compiled against that scratch module exit 0 with standard axioms [propext, choice, Quot.sound]. -/
set_option maxHeartbeats 2000000
namespace SML
open Classical SpectralWidthBase SIMBase
open scoped BigOperators
universe u v w
noncomputable section
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
def scaleMetric [m : MetricSpace S] (c : ℝ) (hc : 0<c) : MetricSpace S where
  dist x y := c*dist x y
  dist_self x := by rw [dist_self,mul_zero]
  dist_comm x y := by rw [dist_comm x y]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
  eq_of_dist_eq_zero := by
    intro x y h
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')
theorem scale_dist [m : MetricSpace S] (c : ℝ) (hc : 0<c) (x y : S) :
    @dist S (scaleMetric c hc).toPseudoMetricSpace.toDist x y=c*dist x y := rfl
def scaleValue (c : ℝ) (H : Values (k:=k) S) : Values (k:=k) S := fun B T=>c*H B T
theorem scale_width (c : ℝ) (H : Values (k:=k) S) (B : Finset S) :
    SIMBase.width S (scaleValue c H) B=c*SIMBase.width S H B := by
  unfold SIMBase.width scaleValue
  ring
theorem scale_placement (c : ℝ) (H : Values (k:=k) S) (n : Nat)
    (T : Tensor (k:=k) (Fin n)) (p : Fin n→S) :
    placement S (scaleValue c H) n T p=c*placement S H n T p := rfl
theorem scale_space [m : MetricSpace S] (c : ℝ) (hc : 0<c) (H : Values (k:=k) S)
    (hH : isSpace S m.toPseudoMetricSpace H) :
    isSpace S (scaleMetric c hc).toPseudoMetricSpace (scaleValue c H) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro B C hBC X hX
    exact congrArg (c*·) (hH.1 B C hBC X hX)
  · intro B hB
    have hold : 0 < Metric.diam (↑B : Set S) := by
      by_contra! h
      have hs : (↑B : Set S).Subsingleton := by
        intro x hx y hy
        apply dist_eq_zero.mp
        exact le_antisymm ((Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hx hy).trans h) dist_nonneg
      have hzero := @Metric.diam_subsingleton S (↑B:Set S) (scaleMetric c hc).toPseudoMetricSpace hs
      rw [hzero] at hB
      exact (lt_irrefl 0) hB
    obtain ⟨hw,F,hF,hval⟩ := hH.2.1 B hold
    rw [scale_width]
    refine ⟨mul_pos hc hw,F,hF,?_⟩
    intro X hX
    unfold scaleValue
    rw [hval X hX]
    ring
  · intro x y
    rw [scale_dist,scale_width, hH.2.2.1 x y]
  · intro x X hX
    unfold scaleValue
    rw [hH.2.2.2 x X hX,mul_zero]
#print axioms scale_space

def legs {C : Type v} (B : Finset C) (T : Tensor (k:=k) ↥B) :
    Tensor (k:=k) (Fin (Fintype.card ↥B)) :=
  ⟨fun i=>T.1 ((Fintype.equivFin ↥B).symm i),
    fun a=>T.2 (fun x=>Fin.cast (congrArg T.1 ((Fintype.equivFin ↥B).symm_apply_apply x)) (a (Fintype.equivFin ↥B x)))⟩
def sites {C : Type v} (B : Finset C) : Fin (Fintype.card ↥B)→C :=
  fun i=>((Fintype.equivFin ↥B).symm i).val
def legValue {ι : Type w} {C : Type v} (S : ι→Type v)
    (H : ∀ j, Values (k:=k) (S j)) (sample : ∀ j, C→S j)
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n→C) (j : ι) : ℝ :=
  placement (S j) (H j) n T (fun i=>sample j (p i))
def legLimit {ι : Type w} {C : Type v} (l : Filter ι) (S : ι→Type v)
    (H : ∀ j, Values (k:=k) (S j)) (sample : ∀ j, C→S j)
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n→C) : ℝ :=
  Filter.limUnder l (legValue S H sample n T p)
def limitValues {ι : Type w} {C : Type v} (l : Filter ι) (S : ι→Type v)
    (H : ∀ j, Values (k:=k) (S j)) (sample : ∀ j, C→S j) : Values (k:=k) C :=
  fun B T=>legLimit l S H sample _ (legs B T) (sites B)
end
end SML
namespace SML
open Classical SpectralWidthBase SIMBase Filter UniformSpace
open scoped BigOperators Topology
universe u v
noncomputable section
variable {k : Type u} [Field k] {S : Type v} [MetricSpace S]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem completion_sample : ∃ sample : Nat → Completion S → S,
    ∀ x, Tendsto (fun j => (sample j x : Completion S)) atTop (𝓝 x) := by
  have h : ∀ (j : Nat) (x : Completion S), ∃ y : S,
      dist x (y : Completion S) < 1 / ((j : ℝ) + 1) :=
    fun j x => Completion.denseRange_coe.exists_dist_lt x (by positivity)
  choose sample hs using h
  refine ⟨sample,fun x=>tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (g := fun j : Nat=>1 / ((j : ℝ)+1)) (fun _=>dist_nonneg) (fun j=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact (hs j x).le

theorem completion_distance (sample : Nat→Completion S→S)
    (hs : ∀ x, Tendsto (fun j => (sample j x : Completion S)) atTop (𝓝 x))
    (x y : Completion S) :
    Tendsto (fun j=>dist (sample j x) (sample j y)) atTop (𝓝 (dist x y)) := by
  simpa only [Completion.dist_eq] using (hs x).dist (hs y)

theorem completion_cauchy (H : Values (k:=k) S)
    (hH : isSpace S (inferInstance : PseudoMetricSpace S) H)
    (sample : Nat→Completion S→S)
    (hs : ∀ x, Tendsto (fun j => (sample j x : Completion S)) atTop (𝓝 x))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→Completion S) :
    CauchySeq (legValue (fun _ : Nat=>S) (fun _=>H) sample n T p) := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hfst : Tendsto (Prod.fst : Nat×Nat→Nat) atTop atTop := by
    refine tendsto_atTop.mpr (fun b=>?_ )
    filter_upwards [eventually_ge_atTop (b,0)] with z hz
    exact hz.1
  have hsnd : Tendsto (Prod.snd : Nat×Nat→Nat) atTop atTop := by
    refine tendsto_atTop.mpr (fun b=>?_ )
    filter_upwards [eventually_ge_atTop (0,b)] with z hz
    exact hz.2
  have hsum : Tendsto (fun z : Nat×Nat=>∑ i,
      dist (sample z.1 (p i)) (sample z.2 (p i))*Real.log (T.1 i : ℝ))
      atTop (𝓝 0) := by
    have he (i : Fin n) : Tendsto (fun z : Nat×Nat=>
        dist (sample z.1 (p i)) (sample z.2 (p i))*Real.log (T.1 i : ℝ))
        atTop (𝓝 0) := by
      have hd := ((hs (p i)).comp hfst).dist ((hs (p i)).comp hsnd)
      simpa only [Function.comp_apply,Completion.dist_eq,dist_self,zero_mul] using
        hd.mul_const (Real.log (T.1 i : ℝ))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _=>he i)
  refine squeeze_zero (fun _=>dist_nonneg) (fun z=>?_) hsum
  rw [Real.dist_eq]
  exact SIMMain.motion (inferInstance : PseudoMetricSpace S) H hH
    (SIMQuotientPlacement.metric_zero H hH) n T hT
    (fun i=>sample z.1 (p i)) (fun i=>sample z.2 (p i))

theorem completion_limit (H : Values (k:=k) S)
    (hH : isSpace S (inferInstance : PseudoMetricSpace S) H)
    (sample : Nat→Completion S→S)
    (hs : ∀ x, Tendsto (fun j => (sample j x : Completion S)) atTop (𝓝 x))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→Completion S) :
    Tendsto (legValue (fun _ : Nat=>S) (fun _=>H) sample n T p) atTop
      (𝓝 (legLimit atTop (fun _ : Nat=>S) (fun _=>H) sample n T p)) :=
  (completion_cauchy H hH sample hs n T hT p).tendsto_limUnder

theorem completion_arbitrary (H : Values (k:=k) S)
    (hH : isSpace S (inferInstance : PseudoMetricSpace S) H)
    (sample : Nat→Completion S→S)
    (hs : ∀ x, Tendsto (fun j => (sample j x : Completion S)) atTop (𝓝 x))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→Completion S) (q : Nat→Fin n→S)
    (hq : ∀ i, Tendsto (fun j=>(q j i : Completion S)) atTop (𝓝 (p i))) :
    Tendsto (fun j=>placement S H n T (q j)) atTop
      (𝓝 (legLimit atTop (fun _ : Nat=>S) (fun _=>H) sample n T p)) := by
  have hsum : Tendsto (fun j : Nat=>∑ i,
      dist (q j i) (sample j (p i))*Real.log (T.1 i : ℝ)) atTop (𝓝 0) := by
    have he (i : Fin n) : Tendsto (fun j : Nat=>
        dist (q j i) (sample j (p i))*Real.log (T.1 i : ℝ)) atTop (𝓝 0) := by
      simpa only [Completion.dist_eq,dist_self,zero_mul] using
        ((hq i).dist (hs (p i))).mul_const (Real.log (T.1 i : ℝ))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _=>he i)
  have hd : Tendsto (fun j => dist (placement S H n T (q j))
      (legValue (fun _ : Nat=>S) (fun _=>H) sample n T p j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>dist_nonneg) (fun j=>?_) hsum
    rw [Real.dist_eq]
    exact SIMMain.motion (inferInstance : PseudoMetricSpace S) H hH
      (SIMQuotientPlacement.metric_zero H hH) n T hT (q j) (fun i=>sample j (p i))
  have hlim := completion_limit H hH sample hs n T hT p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun j=>dist_triangle _ (legValue (fun _ : Nat=>S) (fun _=>H) sample n T p j) _) ?_
  simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hlim)
#print axioms completion_sample
#print axioms completion_distance
#print axioms completion_limit
#print axioms completion_arbitrary
end
end SML
namespace SMLUltra
open Classical SpectralWidthBase SIMBase SML Filter
open scoped BigOperators Topology
universe u v w
noncomputable section
variable {k : Type u} [Field k] {ι : Type v} (S : ι→Type v)
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem bounded_limit (u : Ultrafilter ι) (f : ι→ℝ) (a b : ℝ)
    (hf : ∀ j, f j ∈ Set.Icc a b) :
    Tendsto f u.toFilter (𝓝 (limUnder u.toFilter f)) := by
  have hm : Set.Icc a b ∈ u.map f := Ultrafilter.mem_map.mpr
    (Filter.Eventually.of_forall hf)
  obtain ⟨x, hx, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hm
  have ht : Tendsto f u.toFilter (𝓝 x) := h
  exact ht.limUnder_eq.symm ▸ ht

def Bounded (m : ∀ j, MetricSpace (S j)) (base : ∀ j, S j) :=
  {s : ∀ j, S j // ∃ b : ℝ, ∀ j, @dist (S j) (m j).toPseudoMetricSpace.toDist (s j) (base j) ≤ b}

variable (m : ∀ j, MetricSpace (S j)) (base : ∀ j, S j)
def fiberDist (j : ι) (x y : S j) : ℝ := @dist (S j) (m j).toPseudoMetricSpace.toDist x y

def rawDist (p q : Bounded S m base) (j : ι) : ℝ := fiberDist S m j (p.val j) (q.val j)
def dlim (u : Ultrafilter ι) (p q : Bounded S m base) : ℝ :=
  limUnder u.toFilter (rawDist S m base p q)
theorem rawDist_limit (u : Ultrafilter ι) (p q : Bounded S m base) :
    Tendsto (rawDist S m base p q) u.toFilter (𝓝 (dlim S m base u p q)) := by
  obtain ⟨a,ha⟩ := p.property
  obtain ⟨b,hb⟩ := q.property
  refine bounded_limit u _ 0 (a+b) (fun j=>?_)
  letI : MetricSpace (S j) := m j
  change 0 ≤ dist (p.val j) (q.val j) ∧ dist (p.val j) (q.val j) ≤ a+b
  refine ⟨dist_nonneg,?_⟩
  exact (dist_triangle (p.val j) (base j) (q.val j)).trans
    (add_le_add (ha j) (by rw [dist_comm]; exact hb j))

def ultraMetric (u : Ultrafilter ι) : PseudoMetricSpace (Bounded S m base) where
  dist := dlim S m base u
  dist_self p := by
    apply tendsto_nhds_unique (rawDist_limit S m base u p p)
    apply Tendsto.congr (f₁:=fun _ : ι=> (0:ℝ)) _ tendsto_const_nhds
    intro j
    letI : MetricSpace (S j) := m j
    exact (dist_self (p.val j)).symm
  dist_comm p q := by
    apply tendsto_nhds_unique (rawDist_limit S m base u p q)
    apply (rawDist_limit S m base u q p).congr
    intro j
    letI : MetricSpace (S j) := m j
    exact dist_comm (q.val j) (p.val j)
  dist_triangle p q r := by
    apply le_of_tendsto_of_tendsto' (rawDist_limit S m base u p r)
      ((rawDist_limit S m base u p q).add (rawDist_limit S m base u q r))
    intro j
    letI : MetricSpace (S j) := m j
    exact dist_triangle (p.val j) (q.val j) (r.val j)

variable (u : Ultrafilter ι)
def U := @SeparationQuotient (Bounded S m base) (ultraMetric S m base u).toUniformSpace.toTopologicalSpace
local instance : MetricSpace (U S m base u) :=
  @SeparationQuotient.instMetricSpace (Bounded S m base) (ultraMetric S m base u)
def mk (p : Bounded S m base) : U S m base u :=
  @SeparationQuotient.mk _ (ultraMetric S m base u).toUniformSpace.toTopologicalSpace p
theorem mk_surj : Function.Surjective (mk S m base u) := @SeparationQuotient.surjective_mk _ (ultraMetric S m base u).toUniformSpace.toTopologicalSpace
def rep (x : U S m base u) : Bounded S m base := Classical.choose (mk_surj S m base u x)
theorem mk_rep (x : U S m base u) : mk S m base u (rep S m base u x) = x :=
  Classical.choose_spec (mk_surj S m base u x)
def sample (j : ι) (x : U S m base u) : S j := (rep S m base u x).val j

theorem sample_dist (x y : U S m base u) :
    Tendsto (fun j=>fiberDist S m j (sample S m base u j x) (sample S m base u j y)) u.toFilter (𝓝 (dist x y)) := by
  have h : dist x y = dlim S m base u (rep S m base u x) (rep S m base u y) := by
    conv_lhs => rw [← mk_rep S m base u x, ← mk_rep S m base u y]
    rfl
  rw [h]
  exact rawDist_limit S m base u _ _

theorem rep_dist_zero (p : Bounded S m base) :
    Tendsto (fun j=>fiberDist S m j (p.val j) (sample S m base u j (mk S m base u p))) u.toFilter (𝓝 0) := by
  have h : dlim S m base u p (rep S m base u (mk S m base u p)) = 0 := by
    change dist (mk S m base u p) (mk S m base u (rep S m base u (mk S m base u p))) = 0
    rw [mk_rep,dist_self]
  rw [← h]
  exact rawDist_limit S m base u p (rep S m base u (mk S m base u p))

theorem constant_place (H : ∀ j, Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (j : ι) (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) :
    placement (S j) (H j) n T (fun _=>base j) = 0 := by
  letI : MetricSpace (S j) := m j
  let B : Finset (S j) := {base j}
  have hp : ∀ i : Fin n, base j ∈ B := by intro i; simp [B]
  rw [SIMGrouping.placement_value (m j).toPseudoMetricSpace (H j) (hH j)
    (SIMQuotientPlacement.metric_zero (H j) (hH j)) T hT _ B (by simp [B]) hp]
  exact (hH j).2.2.2 (base j) _ (SIMGrouping.grouped_nonzero T hT _ B hp)

theorem placement_limit (H : ∀ j, Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→Bounded S m base) :
    Tendsto (fun j=>placement (S j) (H j) n T (fun i=>(p i).val j)) u.toFilter
      (𝓝 (limUnder u.toFilter (fun j=>placement (S j) (H j) n T (fun i=>(p i).val j)))) := by
  choose b hb using fun i=> (p i).property
  have hlog (i : Fin n) : 0 ≤ Real.log (T.1 i : ℝ) := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    have hp : 1 ≤ T.1 i := by have := (x i).isLt; omega
    exact Real.log_nonneg (by exact_mod_cast hp)
  let B := ∑ i, b i * Real.log (T.1 i : ℝ)
  refine bounded_limit u _ (-B) B (fun j=>abs_le.mp ?_)
  letI : MetricSpace (S j) := m j
  have hm := SIMMain.motion (m j).toPseudoMetricSpace (H j) (hH j)
    (SIMQuotientPlacement.metric_zero (H j) (hH j)) n T hT (fun i=>(p i).val j) (fun _=>base j)
  rw [constant_place S m base H hH j n T hT, sub_zero] at hm
  exact hm.trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hb i j) (hlog i)))

theorem sample_limit (H : ∀ j, Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→U S m base u) :
    Tendsto (legValue S H (sample S m base u) n T p) u.toFilter
      (𝓝 (legLimit u.toFilter S H (sample S m base u) n T p)) :=
  placement_limit S m base u H hH n T hT (fun i=>rep S m base u (p i))

theorem arbitrary_limit (H : ∀ j, Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n→Bounded S m base) :
    Tendsto (fun j=>placement (S j) (H j) n T (fun i=>(p i).val j)) u.toFilter
      (𝓝 (legLimit u.toFilter S H (sample S m base u) n T (fun i=>mk S m base u (p i)))) := by
  have hsum : Tendsto (fun j=>∑ i, fiberDist S m j ((p i).val j) (sample S m base u j (mk S m base u (p i))) *
      Real.log (T.1 i : ℝ)) u.toFilter (𝓝 0) := by
    have hi (i : Fin n) := (rep_dist_zero S m base u (p i)).mul_const (Real.log (T.1 i : ℝ))
    simpa only [zero_mul,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _=>hi i)
  let f := fun j=>placement (S j) (H j) n T (fun i=>(p i).val j)
  let g := legValue S H (sample S m base u) n T (fun i=>mk S m base u (p i))
  have hd : Tendsto (fun j=>dist (f j) (g j)) u.toFilter (𝓝 0) := by
    refine squeeze_zero (fun _=>dist_nonneg) (fun j=>?_) hsum
    letI : MetricSpace (S j) := m j
    rw [Real.dist_eq]
    exact SIMMain.motion (m j).toPseudoMetricSpace (H j) (hH j)
      (SIMQuotientPlacement.metric_zero (H j) (hH j)) n T hT
      (fun i=>(p i).val j) (fun i=>sample S m base u j (mk S m base u (p i)))
  have hg := sample_limit S m base u H hH n T hT (fun i=>mk S m base u (p i))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun j=>dist_triangle _ (g j) _) ?_
  simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hg)

#print axioms ultraMetric
#print axioms sample_dist
#print axioms sample_limit
#print axioms arbitrary_limit
end
end SMLUltra
noncomputable section
namespace SMLTransfer
open SpectralWidthBase Classical Filter
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
variable {ι : Type w} {l : Filter ι} [l.NeBot]
abbrev Spectrum := Quot (equivalent (k:=k) I) → NNReal
def evaluated (h : Tensor (k:=k) I → ℝ) (w : ℝ) (T : Tensor (k:=k) I) : NNReal :=
  if T.2 = 0 then 0 else Real.toNNReal (Real.exp (h T / w))

theorem value_limit (F : ι → Spectrum (k:=k) (I:=I))
    (h : ι → Tensor (k:=k) I → ℝ) (hLim : Tensor (k:=k) I → ℝ)
    (w : ι → ℝ) (wLim : ℝ) (hw : 0 < wLim)
    (hwlim : Tendsto w l (𝓝 wLim))
    (he : ∀ᶠ j in l, isSpectral I (F j) ∧ 0 < w j ∧
      ∀ T : Tensor (k:=k) I, T.2 ≠ 0 →
        h j T = w j * Real.log (F j (tensorClass I T) : ℝ))
    (hlim : ∀ T, T.2 ≠ 0 → Tendsto (fun j => h j T) l (𝓝 (hLim T)))
    (T : Tensor (k:=k) I) :
    Tendsto (fun j => F j (tensorClass I T)) l (𝓝 (evaluated hLim wLim T)) := by
  by_cases hT : T.2 = 0
  · rw [evaluated,if_pos hT, (SWDiagonal.zero_iff T).mpr hT]
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    exact hj.1.1.symm
  · rw [evaluated,if_neg hT]
    have ht : Tendsto (fun j => (h j T / w j)) l (𝓝 (hLim T / wLim)) :=
      (hlim T hT).div hwlim hw.ne'
    have ht' := continuous_real_toNNReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp ht)
    apply ht'.congr'
    filter_upwards [he] with j hj
    have hx := hj.2.2 T hT
    have hp : 0 < (F j (tensorClass I T) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero (F j) hj.1 T hT))
    change Real.toNNReal (Real.exp (h j T / w j)) = _
    rw [hx,mul_div_cancel_left₀ _ hj.2.1.ne',Real.exp_log hp]
    exact Real.toNNReal_coe

theorem limit_spectrum (F : ι → Spectrum (k:=k) (I:=I))
    (h : ι → Tensor (k:=k) I → ℝ) (hLim : Tensor (k:=k) I → ℝ)
    (w : ι → ℝ) (wLim : ℝ) (hw : 0 < wLim)
    (hwlim : Tendsto w l (𝓝 wLim))
    (he : ∀ᶠ j in l, isSpectral I (F j) ∧ 0 < w j ∧
      ∀ T : Tensor (k:=k) I, T.2 ≠ 0 →
        h j T = w j * Real.log (F j (tensorClass I T) : ℝ))
    (hlim : ∀ T, T.2 ≠ 0 → Tendsto (fun j => h j T) l (𝓝 (hLim T))) :
    ∃ G : Spectrum (k:=k) (I:=I), isSpectral I G ∧
      ∀ T, T.2 ≠ 0 → hLim T = wLim * Real.log (G (tensorClass I T) : ℝ) := by
  let G : Spectrum (k:=k) (I:=I) := fun q => evaluated hLim wLim q.out
  have hG (q : Quot (equivalent (k:=k) I)) : Tendsto (fun j => F j q) l (𝓝 (G q)) := by
    have ht := value_limit F h hLim w wLim hw hwlim he hlim q.out
    change Tendsto (fun j => F j (Quot.mk _ q.out)) l (𝓝 (G q)) at ht
    rwa [Quot.out_eq] at ht
  have hGe (T : Tensor (k:=k) I) : G (tensorClass I T) = evaluated hLim wLim T :=
    tendsto_nhds_unique (hG _) (value_limit F h hLim w wLim hw hwlim he hlim T)
  refine ⟨G,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply tendsto_nhds_unique (hG _)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    exact hj.1.1.symm
  · apply tendsto_nhds_unique (hG _)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    exact hj.1.2.1.symm
  · intro U V
    apply tendsto_nhds_unique (hG _)
    apply ((hG (tensorClass I U)).add (hG (tensorClass I V))).congr'
    filter_upwards [he] with j hj
    exact (hj.1.2.2.1 U V).symm
  · intro U V
    apply tendsto_nhds_unique (hG _)
    apply ((hG (tensorClass I U)).mul (hG (tensorClass I V))).congr'
    filter_upwards [he] with j hj
    exact (hj.1.2.2.2.1 U V).symm
  · intro U V huv
    apply le_of_tendsto_of_tendsto (hG _) (hG _)
    filter_upwards [he] with j hj
    exact hj.1.2.2.2.2 U V huv
  · intro T hT
    rw [hGe,evaluated,if_neg hT,Real.coe_toNNReal _ (Real.exp_pos _).le,Real.log_exp,
      mul_div_cancel₀ _ hw.ne']

end SMLTransfer
#print axioms SMLTransfer.limit_spectrum
noncomputable section
namespace SMLTransfer
open SpectralWidthBase SIMBase Filter Classical
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
def subfin (A B : Finset S) : Finset ↥B := Finset.univ.filter (fun x => x.val ∈ A)
theorem subfin_mem (A B : Finset S) (x : ↥B) : x ∈ subfin A B ↔ x.val ∈ A := by
  simp [subfin]
theorem diag_include_eq (A B : Finset S) (hAB : A ⊆ B) (r : ℕ) :
    includeSubset S A B hAB (SIMBase.diagonal (k:=k) ↥A r) =
      SpectralWidthBase.diagonal (subfin A B) r := by
  apply SIMQuotientSpace.tensor_ext
  case hd =>
    intro i
    by_cases hi : i.val ∈ A <;>
      simp [includeSubset,adjoinTrivial,SIMBase.diagonal,SpectralWidthBase.diagonal,subfin_mem,hi]
  case hv =>
    intro a
    unfold includeSubset adjoinTrivial SIMBase.diagonal SpectralWidthBase.diagonal
    dsimp only
    congr 1
    apply propext
    constructor
    · intro h i j
      let i' : ↥A := ⟨i.val.val,(subfin_mem A B i.val).mp i.property⟩
      let j' : ↥A := ⟨j.val.val,(subfin_mem A B j.val).mp j.property⟩
      exact congrArg Fin.val (h i' j')
    · intro h i j
      let i' : ↥(subfin A B) := ⟨⟨i.val,hAB i.property⟩,(subfin_mem A B _).mpr i.property⟩
      let j' : ↥(subfin A B) := ⟨⟨j.val,hAB j.property⟩,(subfin_mem A B _).mpr j.property⟩
      apply Fin.ext
      exact h i' j'

theorem width_subset_pos [MetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : isSpace S inferInstance H) (A B : Finset S) (hA : A.Nonempty) (hAB : A ⊆ B)
    (hB : 0 < Metric.diam (↑B : Set S)) :
    SIMBase.width S H A ≤ SIMBase.width S H B := by
  have hBn := hA.mono hAB
  letI : Nonempty ↥B := hBn.to_subtype
  have hAn : (subfin A B).Nonempty := by
    obtain ⟨x,hx⟩ := hA
    exact ⟨⟨x,hAB hx⟩,(subfin_mem A B _).mpr hx⟩
  obtain ⟨hw,F,hF,hval⟩ := hH.2.1 B hB
  have hrest : restricts ↥B (SIMBase.diagonal (k:=k) ↥B 2)
      (includeSubset S A B hAB (SIMBase.diagonal ↥A 2)) := by
    rw [diag_include_eq,SIMWire.diag_univ]
    exact SWDiagonal.diag_subset _ _ _ hAn (Finset.subset_univ _)
  have hn1 := SIMWire.diag_ne (k:=k) ↥A 2 (by decide)
  have hn2 := SIMWire.diag_ne (k:=k) ↥B 2 (by decide)
  have hn3 : (includeSubset S A B hAB (SIMBase.diagonal (k:=k) ↥A 2)).2 ≠ 0 := by
    rw [diag_include_eq]
    exact SWDiagonal.diag_nonzero _ _ hAn (by decide)
  have hmono := hF.2.2.2.2 _ _ hrest
  have hp := SWDiagonal.positive_nonzero F hF _ hn3
  have hp' : 0 < (F (tensorClass ↥B (includeSubset S A B hAB (SIMBase.diagonal ↥A 2))) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hp)
  have hl := Real.log_le_log hp' (by exact_mod_cast hmono)
  unfold SIMBase.width
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [← hH.1 A B hAB _ hn1,hval _ hn3,hval _ hn2]
  exact mul_le_mul_of_nonneg_left hl hw.le

theorem width_pair_pos [MetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : isSpace S inferInstance H) (B : Finset S) (x y : S) (hx : x∈B) (hy : y∈B)
    (hB : 0 < Metric.diam (↑B : Set S)) : dist x y ≤ SIMBase.width S H B := by
  rw [hH.2.2.1 x y]
  apply width_subset_pos H hH _ _ _ _ hB
  · exact ⟨x,by simp [SIMBase.pair]⟩
  · intro z hz
    simp [SIMBase.pair] at hz
    rcases hz with rfl|rfl <;> assumption

variable {ι : Type w} {C : Type v} [MetricSpace C] (S : ι → Type v)
variable (m : ∀ j, MetricSpace (S j)) (sample : ∀ j, C → S j)


theorem eventual_inj (l : Filter ι)
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (B : Finset C) : ∀ᶠ j in l, Set.InjOn (sample j) (↑B : Set C) := by
  have hv (x y : C) : ∀ᶠ j in l, x ≠ y → sample j x ≠ sample j y := by
    by_cases hxy : x = y
    · simp [hxy]
    · filter_upwards [(hd x y).eventually_const_lt (dist_pos.mpr hxy)] with j hj
      letI : MetricSpace (S j) := m j
      exact fun _ => dist_pos.mp hj
  have h : ∀ᶠ j in l, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → sample j x ≠ sample j y := by
    rw [Filter.eventually_all_finset B]
    intro x hx
    rw [Filter.eventually_all_finset B]
    intro y hy
    exact hv x y
  filter_upwards [h] with j hj
  intro x hx y hy he
  by_contra hxy
  exact (hj x hx y hy hxy) he

theorem image_diam_pos (j : ι) (B : Finset C) (x y : C) (hx : x∈B) (hy : y∈B)
    (h : 0 < @dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) :
    0 < @Metric.diam (S j) (m j).toPseudoMetricSpace (↑(B.image (sample j)) : Set (S j)) := by
  letI : MetricSpace (S j) := m j
  exact h.trans_le (Metric.dist_le_diam_of_mem (B.image (sample j)).finite_toSet.isBounded
    (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (Finset.mem_image.mpr ⟨y,hy,rfl⟩))

end SMLTransfer
#print axioms SMLTransfer.width_pair_pos
#print axioms SMLTransfer.eventual_inj
#print axioms SMLTransfer.image_diam_pos
namespace SMLTransfer
open SpectralWidthBase SIMBase SIMQuotient SIMQuotientSpace Filter Classical
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {C : Type v} [MetricSpace C] {ι : Type w}
variable (S : ι → Type v) (m : ∀ j, MetricSpace (S j)) (sample : ∀ j, C → S j)
local instance (I : Type v) : DecidableEq I := Classical.decEq I

def sampleEquiv (B : Finset C) (j : ι) (hj : Set.InjOn (sample j) (↑B : Set C)) :
    ↥B ≃ ↥(B.image (sample j)) :=
  Equiv.ofBijective (fun x => ⟨sample j x.val, Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (hj x.property y.property (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

def sampleValue (H : ∀ j, SIMBase.Values (k:=k) (S j)) (B : Finset C)
    (j : ι) (T : Tensor (k:=k) ↥B) : ℝ :=
  if hj : Set.InjOn (sample j) (↑B : Set C) then
    H j (B.image (sample j)) (reindex (sampleEquiv S sample B j hj) T)
  else 0

def sampleWidth (H : ∀ j, SIMBase.Values (k:=k) (S j)) (B : Finset C) (j : ι) : ℝ :=
  SIMBase.width (S j) (H j) (B.image (sample j))

theorem positive_transfer (l : Filter ι) [l.NeBot] (H : ∀ j, SIMBase.Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (B : Finset C) (hB : 0 < Metric.diam (↑B : Set C))
    (Hlim : SIMBase.Values (k:=k) C)
    (hlim : ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 →
      Tendsto (fun j => sampleValue S sample H B j T) l (𝓝 (Hlim B T))) :
    0 < SIMBase.width C Hlim B ∧
    ∃ F : Quot (equivalent (k:=k) ↥B) → NNReal, isSpectral ↥B F ∧
      ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 → Hlim B T =
      SIMBase.width C Hlim B * Real.log (F (tensorClass ↥B T) : ℝ) := by
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
    by_contra! hn
    have hsub : (↑B : Set C).Subsingleton := fun a ha b hb => hn a ha b hb
    rw [Metric.diam_subsingleton hsub] at hB
    exact (lt_irrefl 0) hB
  letI : Nonempty ↥B := ⟨⟨x,hx⟩⟩
  have hinj := eventual_inj S m sample l hd B
  have hdist : ∀ᶠ j in l, 0 < @dist (S j) (m j).toPseudoMetricSpace.toDist
      (sample j x) (sample j y) := (hd x y).eventually_const_lt (dist_pos.mpr hxy)
  have hwlim : Tendsto (sampleWidth S sample H B) l (𝓝 (SIMBase.width C Hlim B)) := by
    have ht := (hlim (SIMBase.diagonal ↥B 2) (SIMWire.diag_ne _ 2 (by decide))).div_const (Real.log 2)
    apply ht.congr'
    filter_upwards [hinj] with j hj
    unfold sampleValue
    rw [dif_pos hj,SIMQuotientSpace.reindex_diagonal]
    rfl
  have hwlower : dist x y ≤ SIMBase.width C Hlim B := by
    apply le_of_tendsto_of_tendsto (hd x y) hwlim
    filter_upwards [hdist] with j hj
    letI : MetricSpace (S j) := m j
    apply width_pair_pos (H j) (hH j) (B.image (sample j))
      (sample j x) (sample j y)
    · exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    · exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
    · exact image_diam_pos S m sample j B x y hx hy hj
  have hw : 0 < SIMBase.width C Hlim B := (dist_pos.mpr hxy).trans_le hwlower
  have hex : ∀ᶠ j in l, ∃ F : Spectrum (k:=k) (I:=↥B),
      isSpectral ↥B F ∧ 0 < sampleWidth S sample H B j ∧
      ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 →
        sampleValue S sample H B j T = sampleWidth S sample H B j *
          Real.log (F (tensorClass ↥B T) : ℝ) := by
    filter_upwards [hinj,hdist] with j hj hjd
    letI : MetricSpace (S j) := m j
    obtain ⟨hwj,F,hF,hval⟩ := (hH j).2.1 (B.image (sample j))
      (image_diam_pos S m sample j B x y hx hy hjd)
    let e := sampleEquiv S sample B j hj
    refine ⟨spectralPull e F,spectralPull_spectral e F hF,hwj,?_⟩
    intro T hT
    unfold sampleValue
    rw [dif_pos hj]
    exact hval _ (reindex_nonzero e T hT)
  let F (j : ι) : Spectrum (k:=k) (I:=↥B) :=
    if he : ∃ F : Spectrum (k:=k) (I:=↥B), isSpectral ↥B F ∧
       0 < sampleWidth S sample H B j ∧ ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 →
        sampleValue S sample H B j T = sampleWidth S sample H B j *
          Real.log (F (tensorClass ↥B T) : ℝ)
    then Classical.choose he else fun _ => 0
  have heF : ∀ᶠ j in l, isSpectral ↥B (F j) ∧ 0 < sampleWidth S sample H B j ∧
      ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 →
        sampleValue S sample H B j T = sampleWidth S sample H B j *
          Real.log (F j (tensorClass ↥B T) : ℝ) := by
    filter_upwards [hex] with j hj
    simp only [F,dif_pos hj]
    exact Classical.choose_spec hj
  exact ⟨hw,limit_spectrum F (sampleValue S sample H B) (Hlim B) (sampleWidth S sample H B)
    (SIMBase.width C Hlim B) hw hwlim heF hlim⟩
end SMLTransfer
#print axioms SMLTransfer.positive_transfer
namespace SMLTransfer
open SpectralWidthBase SIMBase SIMQuotient Filter Classical
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {C : Type v} [MetricSpace C] {ι : Type w}
variable (S : ι → Type v) (m : ∀ j, MetricSpace (S j)) (sample : ∀ j, C → S j)
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem legs_nonzero (B : Finset C) (T : Tensor (k:=k) ↥B) (hT : T.2 ≠ 0) :
    (SML.legs B T).2 ≠ 0 := by
  intro hz
  apply hT
  funext a
  have h := congrFun hz (fun i => a ((Fintype.equivFin ↥B).symm i))
  change T.2 (fun x => Fin.cast (congrArg T.1 ((Fintype.equivFin ↥B).symm_apply_apply x))
    (a ((Fintype.equivFin ↥B).symm (Fintype.equivFin ↥B x)))) = 0 at h
  have he : (fun x => Fin.cast (congrArg T.1 ((Fintype.equivFin ↥B).symm_apply_apply x))
    (a ((Fintype.equivFin ↥B).symm (Fintype.equivFin ↥B x)))) = a := by
    funext x
    apply Fin.ext
    exact congrArg (fun y => (a y).val) ((Fintype.equivFin ↥B).symm_apply_apply x)
  rwa [he] at h

theorem positive_canonical (l : Filter ι) [l.NeBot]
    (H : ∀ j, SIMBase.Values (k:=k) (S j))
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p)))
    (B : Finset C) (hB : 0 < Metric.diam (↑B : Set C))
    (hcanonical : ∀ j (hj : Set.InjOn (sample j) (↑B : Set C)) (T : Tensor (k:=k) ↥B),
      T.2 ≠ 0 → SML.legValue S H sample _ (SML.legs B T) (SML.sites B) j =
        H j (B.image (sample j)) (reindex (sampleEquiv S sample B j hj) T)) :
    0 < SIMBase.width C (SML.limitValues l S H sample) B ∧
    ∃ F : Quot (equivalent (k:=k) ↥B) → NNReal, isSpectral ↥B F ∧
      ∀ T : Tensor (k:=k) ↥B, T.2 ≠ 0 →
        SML.limitValues l S H sample B T =
        SIMBase.width C (SML.limitValues l S H sample) B * Real.log (F (tensorClass ↥B T) : ℝ) := by
  apply positive_transfer S m sample l H hH hd B hB
  intro T hT
  have ht := hlim _ (SML.legs B T) (legs_nonzero B T hT) (SML.sites B)
  apply ht.congr'
  filter_upwards [eventual_inj S m sample l hd B] with j hj
  unfold sampleValue
  rw [dif_pos hj]
  exact hcanonical j hj T hT

end SMLTransfer
#print axioms SMLTransfer.positive_canonical

namespace SMLCanon
open Classical SpectralWidthBase SIMBase SIMGrouping SIMQuotient Filter
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {C D : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
def siteEquiv (f : C → D) (B : Finset C) (hf : Set.InjOn f (↑B : Set C)) : ↥B ≃ ↥(B.image f) :=
  Equiv.ofBijective (fun j : ↥B => ⟨f j.val, Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (hf a.property b.property (congrArg Subtype.val h)), by
      intro c
      obtain ⟨b,hb,hbc⟩ := Finset.mem_image.mp c.property
      exact ⟨⟨b,hb⟩, Subtype.ext hbc⟩⟩
theorem grouped_reindex {n : ℕ} (T : Tensor (k:=k) (Fin n)) (p : Fin n → C)
    (B : Finset C) (hp : ∀ i, p i ∈ B) (f : C → D) (hf : Set.InjOn f (↑B : Set C)) :
    equivalent ↥(B.image f) (reindex (siteEquiv f B hf) (grouped _ n T p B hp))
      (grouped D n T (f ∘ p) (B.image f)
        (fun i => Finset.mem_image.mpr ⟨p i,hp i,rfl⟩)) := by
  let E := siteEquiv f B hf
  let U := grouped _ n T p B hp
  let V := grouped D n T (f ∘ p) (B.image f)
        (fun i => Finset.mem_image.mpr ⟨p i,hp i,rfl⟩)
  have hs (j : ↥(B.image f)) : f (E.symm j).val = j.val :=
    congrArg Subtype.val (E.apply_symm_apply j)
  let e (j : ↥(B.image f)) : FiberCoord T p (E.symm j).val ≃ FiberCoord T (f ∘ p) j.val := {
    toFun := fun x i => x ⟨i.val, hf (hp i.val) (E.symm j).property (i.property.trans (hs j).symm)⟩
    invFun := fun x i => x ⟨i.val, (congrArg (f) i.property).trans (hs j)⟩
    left_inv := fun x => by funext i; rfl
    right_inv := fun x => by funext i; rfl }
  let l (j : ↥(B.image f)) : Fin ((reindex E U).1 j) ≃ Fin (V.1 j) :=
    (Fintype.equivFin (FiberCoord T p (E.symm j).val)).symm.trans
      ((e j).trans (Fintype.equivFin (FiberCoord T (f ∘ p) j.val)))
  refine SWDiagonal.reindex_equivalent (reindex E U) V l ?_
  intro x
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  let j : ↥B := ⟨p i,hp i⟩
  have hj : E.symm (E j) = j := E.symm_apply_apply j
  change (Fintype.equivFin (FiberCoord T (f ∘ p) (f (p i)))).symm
     ((Fintype.equivFin (FiberCoord T (f ∘ p) (f (p i))))
       (e (E j) ((Fintype.equivFin (FiberCoord T p (E.symm (E j)).val)).symm (x (E j))))) ⟨i,rfl⟩ =
    (Fintype.equivFin (FiberCoord T p (p i))).symm (Fin.cast (congrArg U.1 hj) (x (E j))) ⟨i,rfl⟩
  erw [Equiv.symm_apply_apply]
  change (Fintype.equivFin (FiberCoord T p (E.symm (E j)).val)).symm (x (E j)) ⟨i,_⟩ = _
  have hcoh (j' : ↥B) (h : j' = j) (a : Fin (U.1 j')) :
      ((Fintype.equivFin (FiberCoord T p j'.val)).symm a) ⟨i,congrArg Subtype.val h.symm⟩ =
      (Fintype.equivFin (FiberCoord T p (p i))).symm (Fin.cast (congrArg U.1 h) a) ⟨i,rfl⟩ := by
    subst j'
    rfl
  exact hcoh _ hj _
#print axioms grouped_reindex

theorem canonical_equiv (f : C → D) (B : Finset C) (hf : Set.InjOn f (↑B : Set C))
    (X : Tensor (k:=k) ↥B) :
    equivalent ↥(B.image f) (reindex (siteEquiv f B hf) X)
      (grouped D _ (SML.legs B X) (f ∘ SML.sites B) (B.image f)
        (fun i => Finset.mem_image.mpr ⟨SML.sites B i,((Fintype.equivFin ↥B).symm i).property,rfl⟩)) := by
  let E := siteEquiv f B hf
  let e := Fintype.equivFin ↥B
  let T := SML.legs B X
  let p := f ∘ SML.sites B
  let V := grouped D _ T p (B.image f) (fun i => Finset.mem_image.mpr ⟨SML.sites B i,(e.symm i).property,rfl⟩)
  let U := reindex E X
  have hs (j : ↥(B.image f)) : f (E.symm j).val = j.val := congrArg Subtype.val (E.apply_symm_apply j)
  have eqidx (j : ↥(B.image f)) (i : {i : Fin (Fintype.card ↥B) // p i = j.val}) :
      e.symm i.val = E.symm j := Subtype.ext (hf (e.symm i.val).property (E.symm j).property (i.property.trans (hs j).symm))
  let i0 (j : ↥(B.image f)) : {i : Fin (Fintype.card ↥B) // p i = j.val} :=
    ⟨e (E.symm j), by change f (e.symm (e (E.symm j))).val = j.val; rw [e.symm_apply_apply]; exact hs j⟩
  let a (j : ↥(B.image f)) : Fin (U.1 j) ≃ FiberCoord T p j.val := {
    toFun := fun x i => Fin.cast (congrArg X.1 (eqidx j i).symm) x
    invFun := fun x => Fin.cast (congrArg X.1 (eqidx j (i0 j))) (x (i0 j))
    left_inv := fun x => by apply Fin.ext; rfl
    right_inv := fun x => by
      funext i
      apply Fin.ext
      have h : i0 j = i := Subtype.ext ((congrArg e (eqidx j i).symm).trans (e.apply_symm_apply i.val))
      exact congrArg (fun z => (x z).val) h }
  let l (j : ↥(B.image f)) : Fin (U.1 j) ≃ Fin (V.1 j) := (a j).trans (Fintype.equivFin (FiberCoord T p j.val))
  apply SWDiagonal.reindex_equivalent U V l
  intro y
  change X.2 _ = X.2 _
  apply congrArg X.2
  funext i
  apply Fin.ext
  let j : ↥(B.image f) := ⟨p (e i),Finset.mem_image.mpr ⟨SML.sites B (e i),(e.symm (e i)).property,rfl⟩⟩
  have hj : j = E i := Subtype.ext (congrArg (fun z : ↥B => f z.val) (e.symm_apply_apply i))
  change (Fin.cast (congrArg X.1 (e.symm_apply_apply i))
    ((Fintype.equivFin (FiberCoord T p j.val)).symm (l j (y j)) ⟨e i,rfl⟩)).val =
    (Fin.cast (congrArg X.1 (E.symm_apply_apply i)) (y (E i))).val
  change (((Fintype.equivFin (FiberCoord T p j.val)).symm
    ((Fintype.equivFin (FiberCoord T p j.val)) (a j (y j)))) ⟨e i,rfl⟩).val = (y (E i)).val
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun z => (y z).val) hj
#print axioms canonical_equiv

theorem inj_subset (f : C → D) {A B : Finset C} (hf : Set.InjOn f (↑B : Set C)) (h : A ⊆ B) : Set.InjOn f (↑A : Set C) :=
  fun _ hx _ hy he => hf (h hx) (h hy) he

theorem image_mem_iff (f : C → D) (A B : Finset C) (hf : Set.InjOn f (↑B : Set C)) (h : A ⊆ B) (q : ↥B) :
    (siteEquiv f B hf q).val ∈ A.image f ↔ q.val ∈ A := by
  constructor
  · intro hh
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hh
    have heq := hf (h ha) q.property he
    simpa [← heq] using ha
  · intro hq
    exact Finset.mem_image.mpr ⟨q.val,hq,rfl⟩
theorem include_dim (A B : Finset C) (f : C → D) (hf : Set.InjOn f (↑B : Set C))
    (h : A ⊆ B) (X : Tensor (k:=k) ↥A) (j : ↥(B.image f)) :
    (reindex (siteEquiv f B hf) (SIMBase.includeSubset _ A B h X)).1 j =
    (SIMBase.includeSubset _ (A.image f) (B.image f) (Finset.image_subset_image h) (reindex (siteEquiv f A (inj_subset f hf h)) X)).1 j := by
  obtain ⟨q,rfl⟩ := (siteEquiv f B hf).surjective j
  have hq : (siteEquiv f B hf q).val ∈ A.image f ↔ q.val ∈ A := image_mem_iff f A B hf h q
  change (SIMBase.includeSubset _ A B h X).1 ((siteEquiv f B hf).symm (siteEquiv f B hf q)) = _
  rw [Equiv.symm_apply_apply]
  unfold SIMBase.includeSubset SIMBase.adjoinTrivial
  dsimp only
  by_cases hb : q.val ∈ A
  · rw [dif_pos hb, dif_pos (hq.mpr hb)]
    change X.1 ⟨q.val,hb⟩ = X.1 ((siteEquiv f A (inj_subset f hf h)).symm ⟨(siteEquiv f B hf q).val,hq.mpr hb⟩)
    have he : (⟨(siteEquiv f B hf q).val,hq.mpr hb⟩ : ↥(A.image f)) = siteEquiv f A (inj_subset f hf h) ⟨q.val,hb⟩ := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  · rw [dif_neg hb, dif_neg (fun h' => hb (hq.mp h'))]
    rfl

theorem include_transport (A B : Finset C) (f : C → D) (hf : Set.InjOn f (↑B : Set C))
    (h : A ⊆ B) (X : Tensor (k:=k) ↥A) :
    reindex (siteEquiv f B hf) (SIMBase.includeSubset _ A B h X) =
    SIMBase.includeSubset _ (A.image f) (B.image f) (Finset.image_subset_image h) (reindex (siteEquiv f A (inj_subset f hf h)) X) := by
  apply SIMQuotientSpace.tensor_ext _ _ (include_dim A B f hf h X)
  intro a
  unfold reindex SIMBase.includeSubset SIMBase.adjoinTrivial
  dsimp only
  apply congrArg X.2
  funext i
  apply Fin.ext
  have he : siteEquiv f B hf (⟨i.val,h i.property⟩ : ↥B) =
      (⟨(siteEquiv f A (inj_subset f hf h) i).val, Finset.image_subset_image h (siteEquiv f A (inj_subset f hf h) i).property⟩ : ↥(B.image f)) :=
    Subtype.ext rfl
  exact congrArg (fun j => (a j).val) he
theorem legs_nonzero (B : Finset C) (T : Tensor (k:=k) ↥B) (hT : T.2 ≠ 0) :
    (SML.legs B T).2 ≠ 0 := by
  intro hz
  apply hT
  funext a
  have h := congrFun hz (fun i => a ((Fintype.equivFin ↥B).symm i))
  change T.2 (fun x => Fin.cast (congrArg T.1 ((Fintype.equivFin ↥B).symm_apply_apply x))
    (a ((Fintype.equivFin ↥B).symm (Fintype.equivFin ↥B x)))) = 0 at h
  have he : (fun x => Fin.cast (congrArg T.1 ((Fintype.equivFin ↥B).symm_apply_apply x))
    (a ((Fintype.equivFin ↥B).symm (Fintype.equivFin ↥B x)))) = a := by
    funext x
    apply Fin.ext
    exact congrArg (fun y => (a y).val) ((Fintype.equivFin ↥B).symm_apply_apply x)
  rwa [he] at h


theorem sites_image (f : C → D) (B : Finset C) :
    Finset.image (f ∘ SML.sites B) Finset.univ = B.image f := by
  ext y
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨SML.sites B i,((Fintype.equivFin ↥B).symm i).property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Fintype.equivFin ↥B ⟨x,hx⟩,?_⟩
    simp [SML.sites]

theorem grouped_image_eq (H : Values (k:=k) D) {n : ℕ} (T : Tensor (k:=k) (Fin n))
    (p : Fin n → D) (B : Finset D) (hB : B = Finset.image p Finset.univ) (hp : ∀ i,p i∈B) :
    H B (grouped _ n T p B hp) = placement D H n T p := by
  subst B
  rfl

theorem canonical_eq [MetricSpace D] (H : Values (k:=k) D) (hH : isSpace D inferInstance H)
    (f : C → D) (B : Finset C) (hf : Set.InjOn f (↑B : Set C)) (X : Tensor (k:=k) ↥B) (hX : X.2 ≠ 0) :
    placement D H _ (SML.legs B X) (f ∘ SML.sites B) = H (B.image f) (reindex (siteEquiv f B hf) X) := by
  let E := siteEquiv f B hf
  let T := SML.legs B X
  let p := f ∘ SML.sites B
  have hp (i : Fin (Fintype.card ↥B)) : p i ∈ B.image f := Finset.mem_image.mpr ⟨SML.sites B i,((Fintype.equivFin ↥B).symm i).property,rfl⟩
  rw [← grouped_image_eq H T p (B.image f) (sites_image f B).symm hp]
  by_cases hn : (B.image f).Nonempty
  · symm
    exact value_equiv inferInstance H hH (SIMQuotientPlacement.metric_zero H hH) _ hn _ _ (reindex_nonzero E X hX)
      (grouped_nonzero T (legs_nonzero B X hX) p _ hp) (canonical_equiv f B hf X)
  · have hempty : IsEmpty ↥(B.image f) := ⟨fun j => hn ⟨j.val,j.property⟩⟩
    have hBs : IsEmpty ↥B := ⟨fun j => hempty.false (E j)⟩
    congr 1
    apply SIMQuotientSpace.tensor_ext _ _ (fun j => hempty.elim j)
    intro a
    change X.2 _ = X.2 _
    exact congrArg X.2 (funext fun j => hBs.elim j)

#print axioms canonical_eq

theorem grouped_value [MetricSpace D] (H : Values (k:=k) D) (hH : isSpace D inferInstance H)
    (f : C → D) {n : ℕ} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p : Fin n → C)
    (B : Finset C) (hB : B = Finset.image p Finset.univ) (hp : ∀ i,p i∈B) (hf : Set.InjOn f (↑B : Set C)) :
    H (B.image f) (reindex (siteEquiv f B hf) (grouped C n T p B hp)) = placement D H n T (f ∘ p) := by
  let E := siteEquiv f B hf
  have hB' : B.image f = Finset.image (f ∘ p) Finset.univ := by rw [hB,Finset.image_image]
  have hp' (i : Fin n) : (f ∘ p) i ∈ B.image f := Finset.mem_image.mpr ⟨p i,hp i,rfl⟩
  rw [← grouped_image_eq H T (f ∘ p) (B.image f) hB' hp']
  by_cases hn : (B.image f).Nonempty
  · exact value_equiv inferInstance H hH (SIMQuotientPlacement.metric_zero H hH) _ hn _ _
      (reindex_nonzero E _ (grouped_nonzero T hT p B hp)) (grouped_nonzero T hT _ _ _) (grouped_reindex T p B hp f hf)
  · have hempty : IsEmpty ↥(B.image f) := ⟨fun j => hn ⟨j.val,j.property⟩⟩
    have hFin : IsEmpty (Fin n) := ⟨fun i => hempty.false (E ⟨p i,hp i⟩)⟩
    congr 1
    apply SIMQuotientSpace.tensor_ext _ _ (fun j => hempty.elim j)
    intro a
    change T.2 _ = T.2 _
    exact congrArg T.2 (funext fun i => hFin.elim i)
#print axioms grouped_value

variable {ι : Type w} [MetricSpace C] (l : Filter ι) [l.NeBot]
variable (S : ι → Type v) (m : ∀ j, MetricSpace (S j)) (H : ∀ j, Values (k:=k) (S j)) (sample : ∀ j, C → S j)

theorem eventual_inj
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (B : Finset C) : ∀ᶠ j in l, Set.InjOn (sample j) (↑B : Set C) := by
  have hv (x y : C) : ∀ᶠ j in l, x ≠ y → sample j x ≠ sample j y := by
    by_cases hxy : x = y
    · simp [hxy]
    · filter_upwards [(hd x y).eventually_const_lt (dist_pos.mpr hxy)] with j hj
      letI : MetricSpace (S j) := m j
      exact fun _ => dist_pos.mp hj
  have h : ∀ᶠ j in l, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → sample j x ≠ sample j y := by
    rw [Filter.eventually_all_finset B]
    intro x hx
    rw [Filter.eventually_all_finset B]
    exact fun y hy => hv x y
  filter_upwards [h] with j hj
  intro x hx y hy he
  by_contra hn
  exact hj x hx y hy hn he

theorem eventual_canonical (hH : ∀ j,isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (B : Finset C) (X : Tensor (k:=k) ↥B) (hX : X.2 ≠ 0) :
    ∀ᶠ j in l, ∃ h : Set.InjOn (sample j) (↑B : Set C),
      SML.legValue S H sample _ (SML.legs B X) (SML.sites B) j =
        H j (B.image (sample j)) (reindex (siteEquiv (sample j) B h) X) := by
  filter_upwards [eventual_inj l S m sample hd B] with j hj
  letI : MetricSpace (S j) := m j
  exact ⟨hj, canonical_eq (H j) (hH j) (sample j) B hj X hX⟩

theorem limit_include (hH : ∀ j,isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p : Fin n → C,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p)))
    (A B : Finset C) (hAB : A ⊆ B) (X : Tensor (k:=k) ↥A) (hX : X.2 ≠ 0) :
    SML.limitValues l S H sample B (includeSubset C A B hAB X) = SML.limitValues l S H sample A X := by
  let Y := includeSubset C A B hAB X
  have hY : Y.2 ≠ 0 := by
    intro hz
    apply hX
    funext x
    let a : ∀ j, Fin (Y.1 j) := fun j => if hj : j.val ∈ A then Fin.cast (by simp [Y,includeSubset,adjoinTrivial,hj]) (x ⟨j.val,hj⟩) else Fin.cast (by simp [Y,includeSubset,adjoinTrivial,hj]) (0 : Fin 1)
    have hh := congrFun hz a
    change X.2 _ = 0 at hh
    convert hh using 2
    funext j
    apply Fin.ext
    simp [a,Y,includeSubset,adjoinTrivial,j.property]
    rfl
  change SML.legLimit l S H sample _ (SML.legs B Y) (SML.sites B) = _
  apply tendsto_nhds_unique (hlim _ _ (legs_nonzero B Y hY) _)
  apply (hlim _ _ (legs_nonzero A X hX) _).congr'
  filter_upwards [eventual_canonical l S m H sample hH hd B Y hY, eventual_canonical l S m H sample hH hd A X hX] with j hjB hjA
  obtain ⟨hB,hBv⟩ := hjB
  obtain ⟨hA,hAv⟩ := hjA
  rw [hBv,hAv]
  unfold Y
  rw [include_transport A B (sample j) hB hAB X]
  exact ((hH j).1 _ _ _ _ (reindex_nonzero _ X hX)).symm

#print axioms limit_include

theorem limit_pair (hH : ∀ j,isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p : Fin n → C,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p))) (x y : C) :
    dist x y = SIMBase.width C (SML.limitValues l S H sample) (pair C x y) := by
  let B := pair C x y
  let X : Tensor (k:=k) ↥B := SIMBase.diagonal ↥B 2
  have hX : X.2 ≠ 0 := SIMWire.diag_ne ↥B 2 (by decide)
  have ht := (hlim _ _ (legs_nonzero B X hX) (SML.sites B)).div_const (Real.log 2)
  apply tendsto_nhds_unique (hd x y)
  apply ht.congr'
  filter_upwards [eventual_canonical l S m H sample hH hd B X hX] with j hj
  obtain ⟨hinj,hv⟩ := hj
  rw [hv]
  change H j (B.image (sample j)) (reindex (siteEquiv (sample j) B hinj) (SIMBase.diagonal ↥B 2)) / Real.log 2 = _
  rw [SIMQuotientSpace.reindex_diagonal]
  have him : B.image (sample j) = pair (S j) (sample j x) (sample j y) := by simp [B,pair]
  change SIMBase.width (S j) (H j) (B.image (sample j)) = _
  rw [him]
  exact ((hH j).2.2.1 _ _).symm

theorem limit_singleton (hH : ∀ j,isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p : Fin n → C,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p)))
    (x : C) (X : Tensor (k:=k) ↥({x} : Finset C)) (hX : X.2 ≠ 0) :
    SML.limitValues l S H sample {x} X = 0 := by
  let B : Finset C := {x}
  apply tendsto_nhds_unique (hlim _ _ (legs_nonzero B X hX) _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventual_canonical l S m H sample hH hd B X hX] with j hj
  obtain ⟨hinj,hv⟩ := hj
  rw [hv]
  have hB : B.image (sample j) = {sample j x} := by simp [B]
  have hh (A : Finset (S j)) (hA : A = {sample j x}) (T : Tensor (k:=k) ↥A) (hT : T.2 ≠ 0) : H j A T = 0 := by
    subst A
    exact (hH j).2.2.2 _ _ hT
  exact (hh _ hB _ (reindex_nonzero _ X hX)).symm

#print axioms limit_pair
#print axioms limit_singleton

theorem limit_placement (hH : ∀ j,isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p : Fin n → C,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p)))
    (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p : Fin n → C) :
    placement C (SML.limitValues l S H sample) n T p = SML.legLimit l S H sample n T p := by
  let B := Finset.image p Finset.univ
  have hp (i : Fin n) : p i ∈ B := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let X := grouped C n T p B hp
  have hX := grouped_nonzero T hT p B hp
  apply tendsto_nhds_unique (hlim _ _ (legs_nonzero B X hX) _)
  apply (hlim n T hT p).congr'
  filter_upwards [eventual_canonical l S m H sample hH hd B X hX] with j hj
  obtain ⟨hinj,hv⟩ := hj
  rw [hv]
  letI : MetricSpace (S j) := m j
  exact (grouped_value (H j) (hH j) (sample j) T hT p B rfl hp hinj).symm
#print axioms limit_placement
end SMLCanon
set_option maxHeartbeats 2000000
noncomputable section
namespace SMLFinish
open Classical SpectralWidthBase SIMBase Filter UniformSpace
open scoped Topology
universe u v w
variable {k : Type u} [Field k] {C : Type v} [MetricSpace C] {ι : Type w}
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem space (l : Filter ι) [l.NeBot] (S : ι → Type v) (m : ∀ j, MetricSpace (S j))
    (H : ∀ j, Values (k:=k) (S j)) (sample : ∀ j, C → S j)
    (hH : ∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j))
    (hd : ∀ x y, Tendsto (fun j=>@dist (S j) (m j).toPseudoMetricSpace.toDist (sample j x) (sample j y)) l (𝓝 (dist x y)))
    (hlim : ∀ n (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p : Fin n → C,
      Tendsto (SML.legValue S H sample n T p) l (𝓝 (SML.legLimit l S H sample n T p))) :
    isSpace C inferInstance (SML.limitValues l S H sample) := by
  refine ⟨SMLCanon.limit_include l S m H sample hH hd hlim,?_,SMLCanon.limit_pair l S m H sample hH hd hlim,SMLCanon.limit_singleton l S m H sample hH hd hlim⟩
  intro B hB
  apply SMLTransfer.positive_canonical S m sample l H hH hd hlim B hB
  intro j hj T hT
  letI : MetricSpace (S j) := m j
  exact SMLCanon.canonical_eq (H j) (hH j) (sample j) B hj T hT

#print axioms space
end SMLFinish

namespace SMLFinish
open Classical SpectralWidthBase SIMBase Filter UniformSpace
open scoped Topology

theorem finish : ∀ (k : Type*) [_root_.Field k],
  let SiteType := Type*
  letI : ∀ (I : SiteType), _root_.DecidableEq I := _root_.Classical.decEq
  let Tensor (I : SiteType) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let LegTensor (n : _root_.Nat) :=
    Σ dims : _root_.Fin n → _root_.Nat, (∀ i : _root_.Fin n, _root_.Fin (dims i)) → k
  let restricts (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : SiteType) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : SiteType) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : SiteType) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : SiteType) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let isSpectral (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I, F (tensorClass I (directSum I U V)) =
      F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I, F (tensorClass I (tensorProduct I U V)) =
      F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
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
  let diagonal (I : SiteType) (r : _root_.Nat) : Tensor I :=
    ⟨fun _ => r, fun a =>
      @_root_.ite k (∀ i j : I, a i = a j) (_root_.Classical.propDecidable _) 1 0⟩
  let width (S : SiteType) (H : Values S) (B : _root_.Finset S) : _root_.Real :=
    H B (diagonal ↥B 2) / _root_.Real.log 2
  let pair (S : SiteType) (x y : S) : _root_.Finset S :=
    _root_.Insert.insert x (_root_.Insert.insert y ∅)
  let grouped (S : SiteType) (n : _root_.Nat) (T : LegTensor n)
      (p : _root_.Fin n → S) (B : _root_.Finset S) (hp : ∀ i, p i ∈ B) : Tensor ↥B :=
    let Coord (j : ↥B) := (i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)
    letI (j : ↥B) : _root_.Fintype (Coord j) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun j => _root_.Fintype.card (Coord j), fun a =>
      T.2 (fun i =>
        let j : ↥B := ⟨p i, hp i⟩
        (_root_.Fintype.equivFin (Coord j)).symm (a j) ⟨i, _root_.rfl⟩)⟩
  let placement (S : SiteType) (H : Values S) (n : _root_.Nat)
      (T : LegTensor n) (p : _root_.Fin n → S) : _root_.Real :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    H B (grouped S n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let isSpace (S : SiteType) (m : _root_.PseudoMetricSpace S) (H : Values S) : Prop :=
    letI : _root_.PseudoMetricSpace S := m
    (∀ (B C : _root_.Finset S) (hBC : B ⊆ C) (X : Tensor ↥B), X.2 ≠ 0 →
      H C (includeSubset S B C hBC X) = H B X) ∧
    (∀ B : _root_.Finset S, 0 < _root_.Metric.diam (↑B : _root_.Set S) →
      0 < width S H B ∧
        ∃ F : _root_.Quot (equivalent ↥B) → _root_.NNReal, isSpectral ↥B F ∧
          ∀ X : Tensor ↥B, X.2 ≠ 0 →
            H B X = width S H B * _root_.Real.log (F (tensorClass ↥B X) : _root_.Real)) ∧
    (∀ x y : S, _root_.Dist.dist x y = width S H (pair S x y)) ∧
    (∀ (x : S) (X : Tensor ↥({x} : _root_.Finset S)), X.2 ≠ 0 → H {x} X = 0)
  (∀ (S : SiteType) [m : _root_.MetricSpace S] (H : Values S),
    isSpace S m.toPseudoMetricSpace H →
    ∀ (c : _root_.Real), 0 < c →
      let originalDistance := @_root_.Dist.dist S m.toPseudoMetricSpace.toDist
      ∃ scaledMetric : _root_.MetricSpace S,
        letI : _root_.MetricSpace S := scaledMetric
        (∀ x y : S, @_root_.Dist.dist S scaledMetric.toPseudoMetricSpace.toDist x y =
          c * originalDistance x y) ∧
        let C := _root_.UniformSpace.Completion S
        let embed : S → C := fun x => (x : C)
        ∃ Hc : Values C,
          isSpace C (inferInstance : _root_.PseudoMetricSpace C) Hc ∧
          ∀ (n : _root_.Nat) (T : LegTensor n), T.2 ≠ 0 →
            ∀ (p : _root_.Fin n → C) (q : _root_.Nat → _root_.Fin n → S),
              (∀ i : _root_.Fin n,
                _root_.Filter.Tendsto (fun a => embed (q a i)) _root_.Filter.atTop
                  (_root_.nhds (p i))) →
              _root_.Filter.Tendsto (fun a => c * placement S H n T (q a))
                _root_.Filter.atTop (_root_.nhds (placement C Hc n T p))) ∧
  (∀ (ι : SiteType) (u : _root_.Ultrafilter ι) (S : ι → SiteType)
      (m : ∀ j, _root_.MetricSpace (S j)) (base : ∀ j, S j)
      (H : ∀ j, Values (S j)) (c : ι → _root_.Real),
    (∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j)) →
    (∀ j, 0 < c j) →
      letI (j : ι) : _root_.MetricSpace (S j) := m j
      let R := {s : ∀ j, S j //
        ∃ bound : _root_.Real, ∀ j, c j * _root_.Dist.dist (s j) (base j) ≤ bound}
      ∃ ultraDistance : _root_.PseudoMetricSpace R,
        letI : _root_.PseudoMetricSpace R := ultraDistance
        (∀ s t : R,
          _root_.Filter.Tendsto (fun j => c j * _root_.Dist.dist (s.val j) (t.val j))
            u.toFilter (_root_.nhds (_root_.Dist.dist s t))) ∧
        let quotientTopology := ultraDistance.toUniformSpace.toTopologicalSpace
        let U := @_root_.SeparationQuotient R quotientTopology
        ∃ Hu : Values U,
          isSpace U (@_root_.SeparationQuotient.instMetricSpace R ultraDistance).toPseudoMetricSpace Hu ∧
          ∀ (n : _root_.Nat) (T : LegTensor n), T.2 ≠ 0 →
            ∀ p : _root_.Fin n → R,
              _root_.Filter.Tendsto (fun j => c j * placement (S j) (H j) n T
                (fun i => (p i).val j)) u.toFilter
                (_root_.nhds (placement U Hu n T (fun i => @_root_.SeparationQuotient.mk R quotientTopology (p i))))) := by
  intro k _ SiteType Tensor LegTensor restricts equivalent tensorClass zero one directSum tensorProduct isSpectral Values adjoinTrivial includeSubset diagonal width pair grouped placement isSpace
  have e1 : directSum = @SpectralWidthBase.directSum k _ := by rfl
  have e2 : equivalent = @SpectralWidthBase.equivalent k _ := by rfl
  have e3 : isSpectral = @SpectralWidthBase.isSpectral k _ := by rfl
  have e4 : includeSubset = SIMBase.includeSubset (k:=k) := by rfl
  have e5 : diagonal = SIMBase.diagonal (k:=k) := by rfl
  have e6 : width = SIMBase.width (k:=k) := by rfl
  have e7 : pair = SIMBase.pair := by rfl
  have e8 : grouped = SIMBase.grouped (k:=k) := by
    funext S n T p B hp
    dsimp only [grouped,SIMBase.grouped]
  have e9 : placement = SIMBase.placement (k:=k) := by
    funext S H n T p
    dsimp only [placement,SIMBase.placement]
    rw [e8]
  have e10 : isSpace = SIMBase.isSpace (k:=k) := by
    funext S m H
    dsimp only [isSpace,SIMBase.isSpace]
    have e11 : tensorClass = @SpectralWidthBase.tensorClass k _ := by rfl
    rw [e4,e6,e7,e3,e11]
    congr!
    apply SIMMain.exists_hcongr
    · congr!
    · congr!
      all_goals
        try apply iff_of_eq
        apply SIMMain.fun_apply_heq
        all_goals first | assumption | exact SIMMain.spectralDecHEq _ _ | congr!
  rw [e9,e10]
  constructor
  · intro S m H hH c hc originalDistance
    let m' : MetricSpace S := @SML.scaleMetric S m c hc
    let H' := SML.scaleValue c H
    have hH' : SIMBase.isSpace S m'.toPseudoMetricSpace H' := @SML.scale_space k _ S m c hc H hH
    refine ⟨m',?_,?_⟩
    · intro x y
      rfl
    letI : MetricSpace S := m'
    obtain ⟨sample,hs⟩ := SML.completion_sample (S:=S)
    let Hc := SML.limitValues (atTop : Filter Nat) (fun _=>S) (fun _=>H') sample
    have hd := SML.completion_distance sample hs
    have hl := SML.completion_limit H' hH' sample hs
    refine ⟨Hc,SMLFinish.space atTop (fun _=>S) (fun _=>m') (fun _=>H') sample (fun _=>hH') hd hl,?_⟩
    intro n T hT p q hq
    have ht := SML.completion_arbitrary H' hH' sample hs n T hT p q hq
    rw [← SMLCanon.limit_placement atTop (fun _=>S) (fun _=>m') (fun _=>H') sample (fun _=>hH') hd hl n T hT p] at ht
    exact ht
  · intro ι u S m base H c hH hc R
    let m' (j : ι) : MetricSpace (S j) := @SML.scaleMetric (S j) (m j) (c j) (hc j)
    let H' (j : ι) := SML.scaleValue (c j) (H j)
    have hH' (j : ι) : SIMBase.isSpace (S j) (m' j).toPseudoMetricSpace (H' j) :=
      @SML.scale_space k _ (S j) (m j) (c j) (hc j) (H j) (hH j)
    let ultraDistance := SMLUltra.ultraMetric S m' base u
    refine ⟨ultraDistance,?_,?_⟩
    · intro s t
      exact SMLUltra.rawDist_limit S m' base u s t
    let U := SMLUltra.U S m' base u
    letI : MetricSpace U := @SeparationQuotient.instMetricSpace (SMLUltra.Bounded S m' base) ultraDistance
    let sample := SMLUltra.sample S m' base u
    let Hu := SML.limitValues u.toFilter S H' sample
    have hd := SMLUltra.sample_dist S m' base u
    have hl := SMLUltra.sample_limit S m' base u H' hH'
    refine ⟨Hu,SMLFinish.space u.toFilter S m' H' sample hH' hd hl,?_⟩
    intro n T hT p
    have ht := SMLUltra.arbitrary_limit S m' base u H' hH' n T hT p
    rw [← SMLCanon.limit_placement u.toFilter S m' H' sample hH' hd hl n T hT (fun i=>SMLUltra.mk S m' base u (p i))] at ht
    exact ht
#print axioms finish
end SMLFinish


theorem SpectralMetricLimits : (
∀ (k : Type*) [_root_.Field k],
  let SiteType := Type*
  letI : ∀ (I : SiteType), _root_.DecidableEq I := _root_.Classical.decEq
  let Tensor (I : SiteType) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let LegTensor (n : _root_.Nat) :=
    Σ dims : _root_.Fin n → _root_.Nat, (∀ i : _root_.Fin n, _root_.Fin (dims i)) → k
  let restricts (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : SiteType) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : SiteType) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : SiteType) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : SiteType) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let isSpectral (I : SiteType) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I, F (tensorClass I (directSum I U V)) =
      F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I, F (tensorClass I (tensorProduct I U V)) =
      F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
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
  let diagonal (I : SiteType) (r : _root_.Nat) : Tensor I :=
    ⟨fun _ => r, fun a =>
      @_root_.ite k (∀ i j : I, a i = a j) (_root_.Classical.propDecidable _) 1 0⟩
  let width (S : SiteType) (H : Values S) (B : _root_.Finset S) : _root_.Real :=
    H B (diagonal ↥B 2) / _root_.Real.log 2
  let pair (S : SiteType) (x y : S) : _root_.Finset S :=
    _root_.Insert.insert x (_root_.Insert.insert y ∅)
  let grouped (S : SiteType) (n : _root_.Nat) (T : LegTensor n)
      (p : _root_.Fin n → S) (B : _root_.Finset S) (hp : ∀ i, p i ∈ B) : Tensor ↥B :=
    let Coord (j : ↥B) := (i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)
    letI (j : ↥B) : _root_.Fintype (Coord j) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun j => _root_.Fintype.card (Coord j), fun a =>
      T.2 (fun i =>
        let j : ↥B := ⟨p i, hp i⟩
        (_root_.Fintype.equivFin (Coord j)).symm (a j) ⟨i, _root_.rfl⟩)⟩
  let placement (S : SiteType) (H : Values S) (n : _root_.Nat)
      (T : LegTensor n) (p : _root_.Fin n → S) : _root_.Real :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    H B (grouped S n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let isSpace (S : SiteType) (m : _root_.PseudoMetricSpace S) (H : Values S) : Prop :=
    letI : _root_.PseudoMetricSpace S := m
    (∀ (B C : _root_.Finset S) (hBC : B ⊆ C) (X : Tensor ↥B), X.2 ≠ 0 →
      H C (includeSubset S B C hBC X) = H B X) ∧
    (∀ B : _root_.Finset S, 0 < _root_.Metric.diam (↑B : _root_.Set S) →
      0 < width S H B ∧
        ∃ F : _root_.Quot (equivalent ↥B) → _root_.NNReal, isSpectral ↥B F ∧
          ∀ X : Tensor ↥B, X.2 ≠ 0 →
            H B X = width S H B * _root_.Real.log (F (tensorClass ↥B X) : _root_.Real)) ∧
    (∀ x y : S, _root_.Dist.dist x y = width S H (pair S x y)) ∧
    (∀ (x : S) (X : Tensor ↥({x} : _root_.Finset S)), X.2 ≠ 0 → H {x} X = 0)
  (∀ (S : SiteType) [m : _root_.MetricSpace S] (H : Values S),
    isSpace S m.toPseudoMetricSpace H →
    ∀ (c : _root_.Real), 0 < c →
      let originalDistance := @_root_.Dist.dist S m.toPseudoMetricSpace.toDist
      ∃ scaledMetric : _root_.MetricSpace S,
        letI : _root_.MetricSpace S := scaledMetric
        (∀ x y : S, @_root_.Dist.dist S scaledMetric.toPseudoMetricSpace.toDist x y =
          c * originalDistance x y) ∧
        let C := _root_.UniformSpace.Completion S
        let embed : S → C := fun x => (x : C)
        ∃ Hc : Values C,
          isSpace C (inferInstance : _root_.PseudoMetricSpace C) Hc ∧
          ∀ (n : _root_.Nat) (T : LegTensor n), T.2 ≠ 0 →
            ∀ (p : _root_.Fin n → C) (q : _root_.Nat → _root_.Fin n → S),
              (∀ i : _root_.Fin n,
                _root_.Filter.Tendsto (fun a => embed (q a i)) _root_.Filter.atTop
                  (_root_.nhds (p i))) →
              _root_.Filter.Tendsto (fun a => c * placement S H n T (q a))
                _root_.Filter.atTop (_root_.nhds (placement C Hc n T p))) ∧
  (∀ (ι : SiteType) (u : _root_.Ultrafilter ι) (S : ι → SiteType)
      (m : ∀ j, _root_.MetricSpace (S j)) (base : ∀ j, S j)
      (H : ∀ j, Values (S j)) (c : ι → _root_.Real),
    (∀ j, isSpace (S j) (m j).toPseudoMetricSpace (H j)) →
    (∀ j, 0 < c j) →
      letI (j : ι) : _root_.MetricSpace (S j) := m j
      let R := {s : ∀ j, S j //
        ∃ bound : _root_.Real, ∀ j, c j * _root_.Dist.dist (s j) (base j) ≤ bound}
      ∃ ultraDistance : _root_.PseudoMetricSpace R,
        letI : _root_.PseudoMetricSpace R := ultraDistance
        (∀ s t : R,
          _root_.Filter.Tendsto (fun j => c j * _root_.Dist.dist (s.val j) (t.val j))
            u.toFilter (_root_.nhds (_root_.Dist.dist s t))) ∧
        let quotientTopology := ultraDistance.toUniformSpace.toTopologicalSpace
        let U := @_root_.SeparationQuotient R quotientTopology
        ∃ Hu : Values U,
          isSpace U (@_root_.SeparationQuotient.instMetricSpace R ultraDistance).toPseudoMetricSpace Hu ∧
          ∀ (n : _root_.Nat) (T : LegTensor n), T.2 ≠ 0 →
            ∀ p : _root_.Fin n → R,
              _root_.Filter.Tendsto (fun j => c j * placement (S j) (H j) n T
                (fun i => (p i).val j)) u.toFilter
                (_root_.nhds (placement U Hu n T (fun i => @_root_.SeparationQuotient.mk R quotientTopology (p i)))))
) :=
(by exact SMLFinish.finish)
