import Mathlib
import Proofs.CrossingRationalExpansions

set_option maxHeartbeats 2000000

namespace ExteriorGrade
open scoped BigOperators Topology
open Filter MeasureTheory
noncomputable def h (I : Finset Nat) : Real := ∑ j ∈ I, ((j : Real)+1/2)
noncomputable def f (v : Real) : Real := Real.log (1+Real.exp (-v))
noncomputable def A : Real := ∫ v in Set.Ioi (0 : Real), f v
def states (H : Real) : Set (Finset Nat) := {I | h I≤H}
noncomputable def D (H : Real) : Nat := (states H).ncard
noncomputable def maxLayerSize (H : Real) : Nat := sSup (Set.range (fun k : Nat =>
  Set.ncard {I | I∈states H ∧ I.card=k+1}))
noncomputable def Z (lam : Real) : Real := ∑' I : Finset Nat, Real.exp (-lam*h I)
noncomputable def asymptotic (H : Real) : Real := 2*Real.sqrt (A*H)
end ExteriorGrade

namespace ExteriorGrade
open scoped BigOperators Topology
open Filter
noncomputable section

theorem h_nonneg (I : Finset Nat) : 0 ≤ h I := by
  unfold h; exact Finset.sum_nonneg (fun j _ => by positivity)
theorem member_le_h {I : Finset Nat} {j : Nat} (hj : j ∈ I) :
    (j : ℝ)+1/2 ≤ h I := by
  unfold h
  exact Finset.single_le_sum (f := fun k : Nat => (k : ℝ)+1/2) (fun k _ => by positivity) hj

theorem states_finite (H : ℝ) : (states H).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt H
  apply (Finset.range n).powerset.finite_toSet.subset
  intro I hI
  change I ∈ (Finset.range n).powerset
  rw [Finset.mem_powerset]
  intro j hj
  rw [Finset.mem_range]
  have hv := member_le_h hj
  change h I ≤ H at hI
  exact_mod_cast (show (j : ℝ) < (n : ℝ) by linarith)

theorem single_summable {lam : ℝ} (hl : 0 < lam) :
    Summable (fun j : Nat => Real.exp (-lam*((j : ℝ)+1/2))) := by
  have hq : |Real.exp (-lam)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hg := summable_geometric_of_abs_lt_one hq
  apply (hg.mul_left (Real.exp (-lam/2))).congr
  intro j
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem log_summable {lam : ℝ} (hl : 0 < lam) :
    Summable (fun j : Nat => f (lam*((j : ℝ)+1/2))) := by
  have H := Real.summable_log_one_add_of_summable (single_summable hl)
  simpa only [f,neg_mul] using H

theorem weight_prod (lam : ℝ) (I : Finset Nat) :
    Real.exp (-lam*h I) = ∏ j ∈ I, Real.exp (-lam*((j : ℝ)+1/2)) := by
  rw [← Real.exp_sum, h, Finset.mul_sum]

theorem weight_summable {lam : ℝ} (hl : 0 < lam) :
    Summable (fun I : Finset Nat => Real.exp (-lam*h I)) := by
  apply (summable_finsetProd_of_summable_nonneg (fun j : Nat => (Real.exp_pos (-lam*((j : ℝ)+1/2))).le) (single_summable hl)).congr
  intro I; exact (weight_prod lam I).symm

theorem powerset_partition (lam : ℝ) (n : Nat) :
    ∑ I ∈ (Finset.range n).powerset, Real.exp (-lam*h I) =
      ∏ j ∈ Finset.range n, (1+Real.exp (-lam*((j : ℝ)+1/2))) := by
  simp_rw [weight_prod]
  exact (Finset.prod_one_add _).symm

theorem Z_eq_exp {lam : ℝ} (hl : 0 < lam) :
    Z lam = Real.exp (∑' j : Nat, f (lam*((j : ℝ)+1/2))) := by
  have ht := tprod_one_add (summable_finsetProd_of_summable_nonneg
      (fun j : Nat => (Real.exp_pos (-lam*((j : ℝ)+1/2))).le) (single_summable hl))
  have ht' := Real.rexp_tsum_eq_tprod
     (fun j : Nat => show 0 < 1+Real.exp (-lam*((j : ℝ)+1/2)) by positivity)
     (Real.summable_log_one_add_of_summable (single_summable hl))
  unfold Z
  simp_rw [weight_prod]
  rw [← ht, ← ht']
  simp only [f,neg_mul]

theorem Z_pos {lam : ℝ} (hl : 0 < lam) : 0 < Z lam := by
  rw [Z_eq_exp hl]; positivity
theorem logZ_eq {lam : ℝ} (hl : 0 < lam) :
    Real.log (Z lam) = ∑' j : Nat, f (lam*((j : ℝ)+1/2)) := by
  rw [Z_eq_exp hl,Real.log_exp]

theorem weighted_sum_le_Z {lam : ℝ} (hl : 0 < lam) (s : Finset (Finset Nat)) :
    ∑ I ∈ s, Real.exp (-lam*h I) ≤ Z lam :=
  (weight_summable hl).sum_le_tsum s (fun _ _ => (Real.exp_pos _).le)

theorem D_eq_card (H : ℝ) : D H = (states_finite H).toFinset.card := by
  exact Set.ncard_eq_toFinset_card _ (states_finite H)

theorem D_upper {lam : ℝ} (hl : 0 < lam) (H : ℝ) :
    (D H : ℝ) ≤ Z lam * Real.exp (lam*H) := by
  classical
  let s := (states_finite H).toFinset
  have hD : D H = s.card := D_eq_card H
  have hle : (s.card : ℝ) * Real.exp (-lam*H) ≤
      ∑ I ∈ s, Real.exp (-lam*h I) := by
    calc
      _ = ∑ _I ∈ s, Real.exp (-lam*H) := by simp
      _ ≤ _ := ?_
    apply Finset.sum_le_sum
    intro I hI
    have hIH : h I ≤ H := by
      change I ∈ states H
      exact (states_finite H).mem_toFinset.mp hI
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hh := hle.trans (weighted_sum_le_Z hl s)
  rw [hD]
  rw [neg_mul, Real.exp_neg] at hh
  have hp := Real.exp_pos (lam*H)
  exact (mul_inv_le_iff₀ hp).mp hh

end
end ExteriorGrade
namespace ExteriorGrade
open scoped BigOperators
noncomputable section
theorem D_pos {H : ℝ} (hH : 0 ≤ H) : 0 < D H := by
  rw [D_eq_card]
  apply Finset.card_pos.mpr
  refine ⟨∅,?_⟩
  apply (states_finite H).mem_toFinset.mpr
  simpa [states,h] using hH

theorem D_lower_window {lam : ℝ} (hl : 0 < lam) {H a : ℝ}
    (s : Finset (Finset Nat)) (hs : ∀ I ∈ s, a ≤ h I ∧ h I ≤ H) :
    (∑ I ∈ s, Real.exp (-lam*h I)) * Real.exp (lam*a) ≤ (D H : ℝ) := by
  classical
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _I ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro I hI
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [(hs I hI).1])
    _ = (s.card : ℝ) := by simp
    _ ≤ (D H : ℝ) := by
      rw [D_eq_card]
      exact_mod_cast Finset.card_le_card (fun I hI =>
        (states_finite H).mem_toFinset.mpr (hs I hI).2)
end
end ExteriorGrade

namespace ExteriorGrade
open scoped BigOperators Topology
open Filter MeasureTheory Set
noncomputable section

theorem f_pos (x : Real) : 0 < f x := by
  unfold f
  apply Real.log_pos
  have := Real.exp_pos (-x)
  linarith

theorem f_le_exp (x : Real) : f x ≤ Real.exp (-x) := by
  unfold f
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Real.exp (-x))
  linarith

theorem f_continuous : Continuous f := by
  unfold f
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log (fun x => by change 1+Real.exp (-x) ≠ 0; positivity)

theorem f_antitone : Antitone f := by
  intro x y h
  apply Real.log_le_log (by positivity)
  linarith [Real.exp_le_exp.mpr (neg_le_neg h)]

theorem f_integrable : IntegrableOn f (Ioi (0:Real)) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' f_continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (f_pos x).le]; exact f_le_exp x)

theorem A_pos : 0<A := by
  unfold A
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (fun x=> (f_pos x).le)) f_integrable]
  have hs : Function.support f = univ := by
    ext x
    simp [Function.mem_support,(f_pos x).ne']
  rw [hs,univ_inter]
  simp

theorem scaled_antitone {lam : Real} (hl : 0<lam) :
    AntitoneOn (fun x : Real => f (lam*x)) (Ici 0) := by
  intro x _ y _ h
  exact f_antitone (mul_le_mul_of_nonneg_left h hl.le)

theorem scaled_integrable {lam : Real} (hl : 0<lam) :
    IntegrableOn (fun x : Real => f (lam*x)) (Ioi 0) := by
  rw [integrableOn_Ioi_comp_mul_left_iff f 0 hl, mul_zero]
  exact f_integrable

theorem scaled_summable {lam : Real} (hl : 0<lam) :
    Summable (fun j : Nat => f (lam*(j:Real))) :=
  (scaled_antitone hl).summable_of_integrableOn_Ioi_zero (scaled_integrable hl) (fun x _ => (f_pos _).le)

theorem midpoint_summable {lam : Real} (hl : 0<lam) :
    Summable (fun j : Nat => f (lam*((j:Real)+1/2))) := by
  apply Summable.of_nonneg_of_le (fun _ => (f_pos _).le) _ (scaled_summable hl)
  intro j
  apply f_antitone (mul_le_mul_of_nonneg_left (by linarith) hl.le)

theorem midpoint_error {lam : Real} (hl : 0<lam) :
    A-lam*f 0 ≤ lam*(∑' j:Nat, f (lam*((j:Real)+1/2))) ∧
    lam*(∑' j:Nat, f (lam*((j:Real)+1/2))) ≤ A+lam*f 0 := by
  let g : Real → Real := fun x => f (lam*x)
  have hg : AntitoneOn g (Ici 0) := scaled_antitone hl
  have hgi : IntegrableOn g (Ioi 0) := scaled_integrable hl
  have hgn : ∀ x ∈ Ioi (0:Real),0≤g x := fun x _ => (f_pos _).le
  have hgs : Summable (fun j:Nat => g j) := scaled_summable hl
  have hms := midpoint_summable hl
  have hI : lam*(∫ x in Ioi (0:Real), g x)=A := by
    simpa [g,A,smul_eq_mul] using integral_comp_mul_left_Ioi' f 0 hl
  have hleft := hg.integral_le_tsum hgs hgn
  have hright := hg.tsum_le_integral hgi hgn
  have hmidUpper : (∑' j:Nat, f (lam*((j:Real)+1/2)))≤∑' j:Nat,g j :=
    hms.tsum_le_tsum (fun j=> f_antitone (mul_le_mul_of_nonneg_left (by linarith) hl.le)) hgs
  have hshift : Summable (fun j:Nat => g (j+1:Nat)) :=
    (summable_nat_add_iff 1).mpr hgs
  have hmidLower : (∑' j:Nat,g (j+1:Nat))≤∑' j:Nat,f (lam*((j:Real)+1/2)) := by
    apply hshift.tsum_le_tsum _ hms
    intro j
    apply f_antitone
    apply mul_le_mul_of_nonneg_left _ hl.le
    push_cast
    linarith
  have he : (∑' j:Nat,g j)=f 0+(∑' j:Nat,g (j+1:Nat)) := by
    simpa [g] using hgs.tsum_eq_zero_add
  have hlower : (∫ x in Ioi (0:Real), g x)-f 0 ≤ ∑' j:Nat,f (lam*((j:Real)+1/2)) := by
    linarith
  have hupper : (∑' j:Nat,f (lam*((j:Real)+1/2)))≤(∫ x in Ioi (0:Real), g x)+f 0 := by
    have h0 : g 0=f 0 := by simp [g]
    linarith
  constructor
  · have h := mul_le_mul_of_nonneg_left hlower hl.le
    rw [mul_sub,hI] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left hupper hl.le
    rw [mul_add,hI] at h
    exact h

theorem midpoint_tendsto :
    Tendsto (fun lam:Real => lam*(∑' j:Nat,f (lam*((j:Real)+1/2)))) (𝓝[>] 0) (𝓝 A) := by
  have h : Tendsto (fun lam:Real=>lam*f 0) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun lam:Real=>lam) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const (f 0)
  have h₁ : Tendsto (fun lam:Real => A-lam*f 0) (𝓝[>] 0) (𝓝 A) := by
    simpa using tendsto_const_nhds.sub h
  have h₂ : Tendsto (fun lam:Real => A+lam*f 0) (𝓝[>] 0) (𝓝 A) := by
    simpa using tendsto_const_nhds.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (midpoint_error hlam).1
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (midpoint_error hlam).2

end
end ExteriorGrade


namespace ExteriorGrade
open scoped BigOperators Topology
open Filter MeasureTheory
noncomputable section

def wt (lam : ℝ) (I : Finset Nat) := Real.exp (-lam*h I)
def mass (lam : ℝ) (s : Set (Finset Nat)) := ∑' I : Finset Nat, s.indicator (wt lam) I

theorem wt_nonneg (lam : ℝ) (I : Finset Nat) : 0 ≤ wt lam I := Real.exp_nonneg _
theorem mass_summable (lam : ℝ) (s : Set (Finset Nat))
    (hs : Summable (wt lam)) : Summable (s.indicator (wt lam)) := by
  classical
  apply Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
  · by_cases hi : i ∈ s <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hi,wt_nonneg]
  · by_cases hi : i ∈ s <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hi,wt_nonneg]

theorem tail_bound (lam r c : ℝ) (hl : 0<lam)
    (hs : Summable (wt lam)) (ht : Summable (wt ((1-r)*lam))) :
    mass lam {I | r*c ≤ r*(lam^2*h I)} ≤ Real.exp (-r*c/lam)*Z ((1-r)*lam) := by
  classical
  let s : Set (Finset Nat) := {I | r*c ≤ r*(lam^2*h I)}
  have hle (I : Finset Nat) : s.indicator (wt lam) I ≤
      Real.exp (-r*c/lam)*wt ((1-r)*lam) I := by
    by_cases hi : I ∈ s
    · rw [Set.indicator_of_mem hi]
      unfold wt
      rw [← Real.exp_add,Real.exp_le_exp]
      change r*c ≤ r*(lam^2*h I) at hi
      have h := div_le_div_of_nonneg_right hi hl.le
      have he : r*(lam^2*ExteriorGrade.h I)/lam = r*lam*ExteriorGrade.h I := by field_simp <;> ring
      rw [he] at h
      calc
        _ = -(r*lam*ExteriorGrade.h I) + -((1-r)*lam)*ExteriorGrade.h I := by ring
        _ ≤ -(r*c/lam) + -((1-r)*lam)*ExteriorGrade.h I := add_le_add (neg_le_neg h) le_rfl
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hi]
      exact mul_nonneg (Real.exp_nonneg _) (wt_nonneg _ _)
  have hh := (mass_summable lam s hs).tsum_le_tsum hle (ht.mul_left (Real.exp (-r*c/lam)))
  rw [tsum_mul_left] at hh
  exact hh

theorem scale_tendsto (c : ℝ) (hc : 0<c) :
    Tendsto (fun x : ℝ => c*x) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun x : ℝ => c*x) (𝓝[>] (0:ℝ)) (𝓝 (c*0)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hc hx

theorem scaled_log_limit (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (c : ℝ) (hc : 0<c) :
    Tendsto (fun lam => lam*Real.log (Z (c*lam))) (𝓝[>] (0:ℝ)) (𝓝 (A/c)) := by
  have ht := (hlim.comp (scale_tendsto c hc)).div_const c
  have he (x : ℝ) : (c*x*Real.log (Z (c*x)))/c = x*Real.log (Z (c*x)) := by
    field_simp
  simpa only [Function.comp_def,he] using ht

theorem numeric_log_gap (lam r c a b : ℝ) (hl : 0<lam)
    (hh : lam*a-lam*b-r*c+lam*Real.log 4<0) :
    -r*c/lam+a ≤ b-Real.log 4 := by
  apply le_of_lt
  apply lt_of_mul_lt_mul_right _ hl.le
  have hcancel : (-r*c/lam)*lam = -r*c := by field_simp
  rw [add_mul,hcancel,sub_mul]
  linarith only [hh]

theorem tail_ratio_small
    (hpos : ∀ lam > 0, 0 < Z lam)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (r c : ℝ) (hr : r<1) (hgap : A/(1-r)-A-r*c < 0) :
    ∀ᶠ lam in 𝓝[>] (0:ℝ), Real.exp (-r*c/lam)*Z ((1-r)*lam) ≤ Z lam/4 := by
  have ht := (scaled_log_limit hlim (1-r) (by linarith)).sub hlim
  have ht' := ht.sub (tendsto_const_nhds (x := r*c))
  have hz : Tendsto (fun lam : ℝ => lam*Real.log 4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (Real.log 4) :
      Tendsto (fun lam : ℝ => lam*Real.log 4) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ)*Real.log 4)))
  have hfinal : Tendsto (fun lam : ℝ => lam*Real.log (Z ((1-r)*lam)) - lam*Real.log (Z lam) - r*c + lam*Real.log 4)
      (𝓝[>] (0:ℝ)) (𝓝 (A/(1-r)-A-r*c)) := by simpa using ht'.add hz
  filter_upwards [hfinal.eventually_lt_const hgap,self_mem_nhdsWithin] with lam hh hlam
  have hl : 0<lam := hlam
  have hp : 0<Z lam := hpos lam hl
  have hp' : 0<Z ((1-r)*lam) := hpos _ (mul_pos (by linarith) hl)
  have he := numeric_log_gap lam r c (Real.log (Z ((1-r)*lam))) (Real.log (Z lam)) hl hh
  have hm := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_sub,Real.exp_log hp,Real.exp_log hp',Real.exp_log (by norm_num : 0<(4:ℝ))] at hm
  exact hm

end
end ExteriorGrade
namespace ExteriorGrade
open scoped BigOperators Topology
open Filter
noncomputable section

def good (lam eps : ℝ) : Set (Finset Nat) := {I | A-eps ≤ lam^2*h I ∧ lam^2*h I ≤ A+eps}

theorem concentration_half (hA : 0<A)
    (hs : ∀ lam>0,Summable (wt lam)) (hpos : ∀ lam>0,0<Z lam)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (eps : ℝ) (he : 0<eps) (hea : eps<A) :
    ∀ᶠ lam in 𝓝[>] (0:ℝ), Z lam/2 ≤ mass lam (good lam eps) := by
  classical
  let r := eps/(2*(A+eps))
  let s := -eps/(2*A)
  have hr : 0<r := by dsimp [r]; positivity
  have hr' : r<1 := by dsimp [r]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hsr : s<0 := by dsimp [s]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hs' : s<1 := by linarith
  have hg (u c : ℝ) (hu : u<1) : A/(1-u)-A-u*c = u*(A/(1-u)-c) := by
    field_simp [show 1-u≠0 by linarith]; ring
  have hrGap : A/(1-r)-A-r*(A+eps)<0 := by
    rw [hg r (A+eps) hr']
    apply mul_neg_of_pos_of_neg hr
    apply sub_neg.mpr
    apply (div_lt_iff₀ (by linarith)).mpr
    have hh : r*(A+eps)=eps/2 := by dsimp [r]; field_simp <;> ring
    nlinarith
  have hsGap : A/(1-s)-A-s*(A-eps)<0 := by
    rw [hg s (A-eps) hs']
    apply mul_neg_of_neg_of_pos hsr
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by linarith)).mpr
    have hh : s*A = -eps/2 := by dsimp [s]; field_simp <;> ring
    nlinarith [mul_pos (neg_pos.mpr hsr) he]
  filter_upwards [tail_ratio_small hpos hlim r (A+eps) hr' hrGap,
    tail_ratio_small hpos hlim s (A-eps) hs' hsGap,self_mem_nhdsWithin] with lam hrb hsb hlau
  have hl : 0<lam := hlau
  let supr : Set (Finset Nat) := {I | r*(A+eps) ≤ r*(lam^2*h I)}
  let infl : Set (Finset Nat) := {I | s*(A-eps) ≤ s*(lam^2*h I)}
  have hb₁ : mass lam supr ≤ Z lam/4 :=
    (tail_bound lam r (A+eps) hl (hs lam hl) (hs _ (mul_pos (by linarith) hl))).trans hrb
  have hb₂ : mass lam infl ≤ Z lam/4 :=
    (tail_bound lam s (A-eps) hl (hs lam hl) (hs _ (mul_pos (by linarith) hl))).trans hsb
  have hpoint (I : Finset Nat) : wt lam I ≤
      (good lam eps).indicator (wt lam) I + supr.indicator (wt lam) I + infl.indicator (wt lam) I := by
    have hn : 0 ≤ wt lam I := wt_nonneg _ _
    by_cases hG : I ∈ good lam eps
    · rw [Set.indicator_of_mem hG]
      have hn₁ : 0 ≤ supr.indicator (wt lam) I := by
        by_cases hi : I∈supr <;> simp [hi,hn]
      have hn₂ : 0 ≤ infl.indicator (wt lam) I := by
        by_cases hi : I∈infl <;> simp [hi,hn]
      linarith
    · rw [Set.indicator_of_notMem hG,zero_add]
      have hor : I ∈ supr ∨ I ∈ infl := by
        change ¬ (A-eps ≤ lam^2*h I ∧ lam^2*h I ≤ A+eps) at hG
        by_cases hlo : A-eps ≤ lam^2*h I
        · left
          exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun hu => hG ⟨hlo,hu⟩)) hr.le
        · right
          exact mul_le_mul_of_nonpos_left (le_of_not_ge hlo) hsr.le
      rcases hor with ho|ho
      · rw [Set.indicator_of_mem ho]
        have hn₂ : 0 ≤ infl.indicator (wt lam) I := by by_cases hi : I∈infl <;> simp [hi,hn]
        linarith
      · rw [Set.indicator_of_mem ho]
        have hn₁ : 0 ≤ supr.indicator (wt lam) I := by by_cases hi : I∈supr <;> simp [hi,hn]
        linarith
  have hs₁ := mass_summable lam (good lam eps) (hs lam hl)
  have hs₂ := mass_summable lam supr (hs lam hl)
  have hs₃ := mass_summable lam infl (hs lam hl)
  have hts := (hs lam hl).tsum_le_tsum hpoint ((hs₁.add hs₂).add hs₃)
  rw [Summable.tsum_add (hs₁.add hs₂) hs₃, Summable.tsum_add hs₁ hs₂] at hts
  change Z lam ≤ mass lam (good lam eps) + mass lam supr + mass lam infl at hts
  linarith

theorem states_finite_C (H : ℝ) : (states H).Finite := by
  classical
  apply Set.Finite.subset (Finset.finite_toSet ((Finset.range (⌈H⌉₊+1)).powerset))
  intro I hI
  change h I ≤ H at hI
  apply Finset.mem_powerset.mpr
  intro j hj
  apply Finset.mem_range.mpr
  have hh : (j:ℝ)+1/2 ≤ h I :=
    Finset.single_le_sum (f:=fun j : Nat => ((j:ℝ)+1/2)) (fun j _ => by positivity) hj
  have hceil : H ≤ ↑⌈H⌉₊ := Nat.le_ceil H
  have hle : (j:ℝ) ≤ ↑⌈H⌉₊ := by linarith
  exact Nat.lt_succ_of_le (by exact_mod_cast hle)

theorem mass_finite (lam : ℝ) (s : Set (Finset Nat)) (hs : s.Finite) :
    mass lam s = ∑ I ∈ hs.toFinset, wt lam I := by
  classical
  unfold mass
  rw [tsum_eq_sum (s:=hs.toFinset)]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [Set.indicator_of_mem (hs.mem_toFinset.mp hI)]
  · intro I hI
    rw [Set.indicator_of_notMem (fun hh => hI (hs.mem_toFinset.mpr hh))]

theorem count_upper (lam H : ℝ) (hl : 0<lam) (hs : Summable (wt lam)) :
    (D H:ℝ) ≤ Z lam*Real.exp (lam*H) := by
  classical
  let F := (states_finite_C H).toFinset
  have hcard : D H = F.card := Set.ncard_eq_toFinset_card _ _
  have hbound (I : Finset Nat) (hi : I ∈ F) : 1 ≤ wt lam I * Real.exp (lam*H) := by
    have hh : h I ≤ H := (states_finite_C H).mem_toFinset.mp hi
    unfold wt
    rw [← Real.exp_add,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmass : mass lam (states H) ≤ Z lam := by
    apply (mass_summable _ _ hs).tsum_le_tsum _ hs
    intro I
    by_cases hi : I ∈ states H <;> simp [hi,wt_nonneg]
  rw [hcard]
  calc
    _ = ∑ I ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ I ∈ F,wt lam I*Real.exp (lam*H) := Finset.sum_le_sum hbound
    _ = mass lam (states H)*Real.exp (lam*H)  := by rw [mass_finite,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)

theorem good_subset (lam eps : ℝ) (hl : 0<lam) :
    good lam eps ⊆ states ((A+eps)/lam^2) := by
  intro I hi
  exact (le_div_iff₀ (by positivity : 0<lam^2)).mpr (by linarith [hi.2])

theorem count_lower_of_mass (lam eps : ℝ) (hl : 0<lam) (hm : Z lam/2 ≤ mass lam (good lam eps)) :
    Z lam/2 * Real.exp ((A-eps)/lam) ≤ (D ((A+eps)/lam^2):ℝ) := by
  classical
  let H := (A+eps)/lam^2
  have hfinite := (states_finite_C H).subset (good_subset lam eps hl)
  let G := hfinite.toFinset
  have hbound (I : Finset Nat) (hi : I∈G) : wt lam I*Real.exp ((A-eps)/lam) ≤ 1 := by
    have hh := (hfinite.mem_toFinset.mp hi).1
    unfold wt
    rw [← Real.exp_add,← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have he : (A-eps)/lam ≤ lam*h I := (div_le_iff₀ hl).mpr (by nlinarith)
    linarith
  calc
    _ ≤ mass lam (good lam eps)*Real.exp ((A-eps)/lam) := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)
    _ = ∑ I ∈ G,wt lam I*Real.exp ((A-eps)/lam)  := by rw [mass_finite,Finset.sum_mul]
    _ ≤ ∑ I ∈ G,(1:ℝ) := Finset.sum_le_sum hbound
    _ = (G.card:ℝ) := by simp
    _ ≤ _ := by
      exact_mod_cast ((Set.ncard_eq_toFinset_card _ hfinite).symm.le.trans (Set.ncard_le_ncard (good_subset lam eps hl) (states_finite_C H)))

theorem count_lower_eventually (hA : 0<A)
    (hs : ∀ lam>0,Summable (wt lam)) (hpos : ∀ lam>0,0<Z lam)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (eps : ℝ) (he : 0<eps) (hea : eps<A) :
    ∀ᶠ lam in 𝓝[>] (0:ℝ), Z lam/2 * Real.exp ((A-eps)/lam) ≤ (D ((A+eps)/lam^2):ℝ) := by
  filter_upwards [concentration_half hA hs hpos hlim eps he hea,self_mem_nhdsWithin] with lam hm hl
  exact count_lower_of_mass lam eps hl hm

end
end ExteriorGrade

namespace ExteriorGrade
open scoped BigOperators Topology
open Filter MeasureTheory Asymptotics
noncomputable def lamAt (B H : ℝ) := Real.sqrt (B/H)

theorem lamAt_tendsto {B : ℝ} (hB : 0<B) :
    Tendsto (lamAt B) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh : Tendsto (fun H : ℝ => B/H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    change Tendsto (fun H => Real.sqrt (B/H)) atTop (𝓝 0)
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hh)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    exact Real.sqrt_pos.2 (div_pos hB hH)

theorem lamAt_mul_sqrt {B H : ℝ} (hB : 0<B) (hH : 0<H) :
    lamAt B H * Real.sqrt H = Real.sqrt B := by
  rw [lamAt,Real.sqrt_div (le_of_lt hB)]
  exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hH)

theorem logZ_rate {B : ℝ} (hB : 0<B)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A)) :
    Tendsto (fun H => Real.log (Z (lamAt B H))/Real.sqrt H) atTop (𝓝 (A/Real.sqrt B)) := by
  have hh := hlim.comp (lamAt_tendsto hB)
  have h' : Tendsto (fun H => (lamAt B H*Real.log (Z (lamAt B H)))/Real.sqrt B) atTop
      (𝓝 (A/Real.sqrt B)) := hh.div_const _
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  have he := lamAt_mul_sqrt hB hH
  rw [← he]
  have hn : lamAt B H ≠ 0 := Real.sqrt_ne_zero'.2 (div_pos hB hH)
  field_simp [hn,Real.sqrt_ne_zero'.2 hH]

theorem sqrt_tendsto_atTop : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop ((max b 0)^2)] with H hH
  exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hH)).2 hH)

theorem const_sqrt_rate (c : ℝ) : Tendsto (fun H : ℝ => c/Real.sqrt H) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_tendsto_atTop

theorem lam_mul_rate {B : ℝ} (hB : 0<B) :
    (fun H => lamAt B H * H / Real.sqrt H) =ᶠ[atTop] fun _ => Real.sqrt B := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  calc
    lamAt B H * H / Real.sqrt H = lamAt B H * Real.sqrt H := by
      apply (div_eq_iff (Real.sqrt_ne_zero'.2 hH)).2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hH.le]
    _ = _ := lamAt_mul_sqrt hB hH

theorem inv_lam_rate {B : ℝ} (hB : 0<B) (c : ℝ) :
    (fun H => (c / lamAt B H)/Real.sqrt H) =ᶠ[atTop] fun _ => c/Real.sqrt B := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  rw [div_div,lamAt_mul_sqrt hB hH]

theorem sqrtA_ratio {a : ℝ} (ha : 0<a) : a/Real.sqrt a=Real.sqrt a := by
  apply (div_eq_iff (Real.sqrt_ne_zero'.2 ha)).2
  nlinarith [Real.sq_sqrt ha.le]

theorem normalized_rate (hA : 0<A)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (upper : ∀ᶠ H in atTop, Real.log (D H:ℝ) ≤ Real.log (Z (lamAt A H)) + lamAt A H*H)
    (lower : ∀ e : ℝ, 0<e → e<A →
      ∀ᶠ H in atTop, Real.log (1/2:ℝ) + Real.log (Z (lamAt (A+e) H)) +
        (A-e)/lamAt (A+e) H ≤ Real.log (D H:ℝ)) :
    Tendsto (fun H => Real.log (D H:ℝ)/Real.sqrt H) atTop (𝓝 (2*Real.sqrt A)) := by
  have hUp : Tendsto (fun H => Real.log (Z (lamAt A H))/Real.sqrt H + lamAt A H*H/Real.sqrt H)
      atTop (𝓝 (2*Real.sqrt A)) := by
    have h1 := logZ_rate hA hlim
    rw [sqrtA_ratio hA] at h1
    have h2 := tendsto_const_nhds.congr' (lam_mul_rate hA).symm
    simpa [two_mul] using h1.add h2
  have hLower (e : ℝ) (he : 0<e) (heA : e<A) :
      Tendsto (fun H => Real.log (1/2:ℝ)/Real.sqrt H +
        Real.log (Z (lamAt (A+e) H))/Real.sqrt H +
           ((A-e)/lamAt (A+e) H)/Real.sqrt H)
      atTop (𝓝 ((2*A-e)/Real.sqrt (A+e))) := by
    have hB : 0<A+e := by linarith
    have h1 := const_sqrt_rate (Real.log (1/2:ℝ))
    have h2 := logZ_rate hB hlim
    have h3 := tendsto_const_nhds.congr' (inv_lam_rate hB (A-e)).symm
    have hh : 0+A/Real.sqrt (A+e)+(A-e)/Real.sqrt (A+e)=(2*A-e)/Real.sqrt (A+e) := by ring
    simpa only [hh] using (h1.add h2).add h3
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have hc : ContinuousAt (fun e : ℝ => (2*A-e)/Real.sqrt (A+e)) 0 := by
      apply ContinuousAt.div
      · exact continuousAt_const.sub continuousAt_id
      · exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
      · simpa using Real.sqrt_ne_zero'.2 hA
    have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, b < (2*A-e)/Real.sqrt (A+e) := by
      have hct : Tendsto (fun e : ℝ => (2*A-e)/Real.sqrt (A+e)) (𝓝[>]0) (𝓝 (2*Real.sqrt A)) := by
        have ht := hc.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
        simpa [mul_div_assoc,sqrtA_ratio hA] using ht
      exact (tendsto_order.1 hct).1 b hb
    have heA : ∀ᶠ e : ℝ in 𝓝[>] 0, e<A :=
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ e : ℝ in 𝓝[>]0, 0<e := self_mem_nhdsWithin
    obtain ⟨e,he,heA,hbe⟩ : ∃ e : ℝ, 0<e ∧ e<A ∧ b<(2*A-e)/Real.sqrt (A+e) := by
      have hmem : ∀ᶠ e : ℝ in 𝓝[>]0, 0<e ∧ e<A ∧ b<(2*A-e)/Real.sqrt (A+e) :=
        (hpos.and (heA.and hev))
      exact hmem.exists
    filter_upwards [(tendsto_order.1 (hLower e he heA)).1 b hbe,lower e he heA,eventually_gt_atTop (0:ℝ)]
      with H hlow hD hH
    apply hlow.trans_le
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right hD (Real.sqrt_nonneg _)
  · intro b hb
    filter_upwards [(tendsto_order.1 hUp).2 b hb,upper,eventually_gt_atTop (0:ℝ)] with H hB hD hH
    apply lt_of_le_of_lt _ hB
    rw [← add_div]
    exact div_le_div_of_nonneg_right hD (Real.sqrt_nonneg _)

theorem equivalent_of_normalized (hA : 0<A) (g : ℝ → ℝ)
    (hg : Tendsto (fun H => g H / Real.sqrt H) atTop (𝓝 (2*Real.sqrt A))) :
    IsEquivalent atTop g asymptotic := by
  have hn : 2*Real.sqrt A ≠ 0 := by positivity
  have hlim := hg.div_const (2*Real.sqrt A)
  rw [div_self hn] at hlim
  apply (isEquivalent_iff_tendsto_one ?_).2
  · apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    change (g H/Real.sqrt H)/(2*Real.sqrt A)=g H/(2*Real.sqrt (A*H))
    rw [div_div,Real.sqrt_mul hA.le]
    congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    unfold asymptotic
    positivity

theorem layer_states_finite (H : ℝ) : (states H).Finite := by
  classical
  apply (Finset.finite_toSet ((Finset.range (⌊max H 0⌋₊+1)).powerset)).subset
  intro I hI
  change h I≤H at hI
  apply Finset.mem_powerset.mpr
  intro j hj
  apply Finset.mem_range.mpr
  have hle : (j:ℝ)+1/2 ≤ h I := by
    unfold h
    exact Finset.single_le_sum (f:=fun i : Nat => (i:ℝ)+1/2) (fun i _ => by positivity) hj
  have hJ : (j:ℝ) ≤ max H 0 := by linarith [le_max_left H 0]
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (le_max_right H 0)).2 hJ)

theorem layer_card_bound {H : ℝ} {I : Finset Nat} (hI : I ∈ states H) :
    (I.card:ℝ) ≤ 2*H := by
  change h I≤H at hI
  have hh : (I.card:ℝ)*(1/2) ≤ h I := by
    unfold h
    calc
      _ = ∑ j ∈ I, (1/2:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj => by have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j; linarith)
  linarith

def layer (H : ℝ) (k : Nat) : Set (Finset Nat) := {I | I∈states H ∧ I.card=k+1}

theorem finite_layer (H : ℝ) (k : Nat) : (layer H k).Finite :=
  (layer_states_finite H).subset (fun _ h => h.1)

theorem layer_le_D (H : ℝ) (k : Nat) : (layer H k).ncard ≤ D H :=
  Set.ncard_le_ncard (fun _ h => h.1) (layer_states_finite H)

theorem max_le_D (H : ℝ) : maxLayerSize H≤D H := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact layer_le_D H k

theorem layer_le_max (H : ℝ) (k : Nat) : (layer H k).ncard ≤ maxLayerSize H := by
  apply le_csSup
  · exact ⟨D H,by rintro _ ⟨j,rfl⟩; exact layer_le_D H j⟩
  · exact ⟨k,rfl⟩

theorem max_pos {H : ℝ} (hH : 1/2≤H) : 0 < maxLayerSize H := by
  apply lt_of_lt_of_le _ (layer_le_max H 0)
  apply (Set.ncard_pos (finite_layer H 0)).2
  refine ⟨{0},?_,by simp⟩
  change h {0}≤H
  simpa [h] using hH

theorem layer_count {H : ℝ} (hH : 0≤H) :
    D H ≤ 1 + ⌊2*H⌋₊ * maxLayerSize H := by
  classical
  let s := (layer_states_finite H).toFinset
  let t := Finset.range (⌊2*H⌋₊)
  let B := fun k => (finite_layer H k).toFinset
  have hs : s ⊆ {∅} ∪ t.biUnion B := by
    intro I hI
    have hi : I∈states H := (Set.Finite.mem_toFinset _).1 hI
    by_cases hz : I.card=0
    · have he : I=∅ := Finset.card_eq_zero.mp hz
      simp [he]
    · have hk : I.card≤⌊2*H⌋₊ := (Nat.le_floor_iff (by positivity)).2 (layer_card_bound hi)
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨I.card-1,?_,?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · apply (Set.Finite.mem_toFinset _).2
        exact ⟨hi,by omega⟩
  calc
    D H = s.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ ({∅} ∪ t.biUnion B).card := Finset.card_le_card hs
    _ ≤ ({∅}:Finset (Finset ℕ)).card + (t.biUnion B).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ k ∈ t, (B k).card := by
      simp only [Finset.card_singleton]
      exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ 1 + ∑ k ∈ t,maxLayerSize H := by
      gcongr with k hk
      rw [← Set.ncard_eq_toFinset_card _ (finite_layer H k)]
      exact layer_le_max H k
    _ = _ := by simp [t]

theorem log_poly_sqrt_rate :
    Tendsto (fun H : ℝ => Real.log (1+2*H)/Real.sqrt H) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp sqrt_tendsto_atTop
  have h1' : Tendsto (fun H : ℝ => Real.log (Real.sqrt H)/Real.sqrt H) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h1
  have h2 := (const_sqrt_rate (Real.log 3)).add (tendsto_const_nhds.mul h1' :
      Tendsto (fun H : ℝ => 2*(Real.log (Real.sqrt H)/Real.sqrt H)) atTop (𝓝 (2*0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h2) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
    have hHp : 0<H := by linarith
    have hh : Real.log (1+2*H) ≤ Real.log 3+2*Real.log (Real.sqrt H) := by
      calc
        Real.log (1+2*H) ≤ Real.log (3*H) := Real.log_le_log (by linarith) (by linarith)
        _ = _ := by
          rw [Real.log_mul (by norm_num) hHp.ne']
          have h := Real.log_pow (Real.sqrt H) 2
          rw [Real.sq_sqrt hHp.le] at h
          norm_num at h
          rw [h]
    calc
      _ ≤ (Real.log 3+2*Real.log (Real.sqrt H))/Real.sqrt H := div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
      _ = _ := by ring

theorem layer_rate (hA : 0<A)
    (hr : Tendsto (fun H => Real.log (D H:ℝ)/Real.sqrt H) atTop (𝓝 (2*Real.sqrt A))) :
    Tendsto (fun H => Real.log (maxLayerSize H:ℝ)/Real.sqrt H) atTop (𝓝 (2*Real.sqrt A)) := by
  have hl : Tendsto (fun H => Real.log (D H:ℝ)/Real.sqrt H-Real.log (1+2*H)/Real.sqrt H)
      atTop (𝓝 (2*Real.sqrt A)) := by simpa using hr.sub log_poly_sqrt_rate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
    have hp : 0 < maxLayerSize H := max_pos (by linarith)
    have hc : (D H:ℝ) ≤ (1+2*H)*(maxLayerSize H:ℝ) := by
      have h := layer_count (show 0≤H by linarith)
      have hn : 1 ≤ maxLayerSize H := hp
      have hD : D H ≤ (1+⌊2*H⌋₊)*maxLayerSize H := by
        calc
          _ ≤ 1+⌊2*H⌋₊*maxLayerSize H := h
          _ ≤ _ := by rw [Nat.add_mul,one_mul]; omega
      have hDr : (D H:ℝ) ≤ (1+(⌊2*H⌋₊:ℝ))*(maxLayerSize H:ℝ) := by exact_mod_cast hD
      exact hDr.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (show 0≤2*H by linarith)]) (by positivity))
    have hd : 0<(D H:ℝ) := by exact_mod_cast hp.trans_le (max_le_D H)
    have hh := Real.log_le_log hd hc
    rw [Real.log_mul (by linarith) (by exact_mod_cast hp.ne')] at hh
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
    have hp : 0 < maxLayerSize H := max_pos (by linarith)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast max_le_D H)) (Real.sqrt_nonneg _)

theorem exact_rates (hA : 0<A)
    (hlim : Tendsto (fun lam => lam*Real.log (Z lam)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hpos : ∀ lam>0, 0<Z lam)
    (hup : ∀ lam H : ℝ, 0<lam → (D H:ℝ) ≤ Z lam * Real.exp (lam*H))
    (hlow : ∀ e : ℝ, 0<e → e<A → ∀ᶠ lam in 𝓝[>] (0:ℝ),
      Z lam/2 * Real.exp ((A-e)/lam) ≤ (D ((A+e)/lam^2):ℝ)) :
    IsEquivalent atTop (fun H => Real.log (D H:ℝ)) asymptotic ∧
    IsEquivalent atTop (fun H => Real.log (maxLayerSize H:ℝ)) asymptotic := by
  have upper : ∀ᶠ H in atTop, Real.log (D H:ℝ) ≤ Real.log (Z (lamAt A H)) + lamAt A H*H := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
    have hL : 0<lamAt A H := Real.sqrt_pos.2 (div_pos hA (by linarith))
    have hD : 0<(D H:ℝ) := by exact_mod_cast (max_pos (H:=H) (by linarith)).trans_le (max_le_D H)
    have hh := Real.log_le_log hD (hup _ _ hL)
    rw [Real.log_mul (hpos _ hL).ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    exact hh
  have lower : ∀ e : ℝ, 0<e → e<A →
      ∀ᶠ H in atTop, Real.log (1/2:ℝ)+Real.log (Z (lamAt (A+e) H))+
        (A-e)/lamAt (A+e) H ≤ Real.log (D H:ℝ) := by
    intro e he heA
    have hB : 0<A+e := by linarith
    filter_upwards [(lamAt_tendsto hB).eventually (hlow e he heA),eventually_gt_atTop (0:ℝ)] with H hh hH
    change Z (lamAt (A+e) H)/2 * Real.exp ((A-e)/lamAt (A+e) H) ≤
      (D ((A+e)/(lamAt (A+e) H)^2):ℝ) at hh
    have heq : (A+e)/(lamAt (A+e) H)^2 = H := by
      rw [lamAt,Real.sq_sqrt (by positivity)]
      field_simp
    rw [heq] at hh
    have hL : 0<lamAt (A+e) H := Real.sqrt_pos.2 (div_pos hB hH)
    have hp := hpos _ hL
    have hg := Real.log_le_log (mul_pos (by positivity : 0<Z (lamAt (A+e) H)/2) (Real.exp_pos _)) hh
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_div hp.ne' (by norm_num)] at hg
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num),Real.log_one]
    linarith
  have hr := normalized_rate hA hlim upper lower
  exact ⟨equivalent_of_normalized hA _ hr,equivalent_of_normalized hA _ (layer_rate hA hr)⟩
end ExteriorGrade

namespace ExteriorGrade
open scoped Topology
open Filter
theorem partition_rate :
    Tendsto (fun lam : Real => lam * Real.log (Z lam)) (𝓝[>] (0:Real)) (𝓝 A) := by
  apply midpoint_tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [logZ_eq hlam]
end ExteriorGrade

/- Original manuscript §12.2 "The grading count", p.54 https://hexagonmath.org/pdf/2612.02867v1#page=54, paper.tex 4017–4037. The actual partition function over finite subsets is summable by the geometric bound; finite Euler product and limits give the log sum. Midpoint integrals are squeezed with explicit O(lam) error. Signed exponential Markov estimates on actual set-masked series give mass at least Z/2 in the window; no probability assumption. Upper and lower exponential bounds yield exact normalized rate (2A−eps)/sqrt(A+eps)→2sqrt A. Actual layer cardinalities, finite union, and bounded natural supremum yield logarithm difference O(log H). No source mathematical error found. Existing local CrossingRationalExpansions concerns finite algebraic grade, not the rate; it is not used as a proof supplier here. Pinned Mathlib https://github.com/leanprover-community/mathlib4 revision 6174942a3eb82a0cae809731eeda21bf09eece8c Apache-2.0. Actual cited OpenAI inspiration consulted by the repeated native helper: pinned https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf Git blob 6d405a2fb3399f6a47c2b7ce703a712a78b405cd pp.50–51, monotone Riemann-sum comparison for planar density only, not grading count; pinned https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf Git blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e searched for related grading/partition function without matching theorem. Conceptual strategy only; no OpenAI proofs imported or assumed. -/


theorem ExteriorGradingAsymptotic : (
let h (I : _root_.Finset _root_.Nat) : _root_.Real :=
  _root_.Finset.sum I (fun j => (j : _root_.Real) + 1 / 2)
let A : _root_.Real :=
  _root_.MeasureTheory.integral
    (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
      (_root_.Set.Ioi (0 : _root_.Real)))
    (fun v : _root_.Real => _root_.Real.log (1 + _root_.Real.exp (-v)))
let states (H : _root_.Real) : _root_.Set (_root_.Finset _root_.Nat) :=
  {I | h I ≤ H}
let D (H : _root_.Real) : _root_.Nat := _root_.Set.ncard (states H)
let maxLayerSize (H : _root_.Real) : _root_.Nat :=
  _root_.SupSet.sSup (_root_.Set.range (fun k : _root_.Nat =>
    _root_.Set.ncard {I | I ∈ states H ∧ _root_.Finset.card I = k + 1}))
let asymptotic (H : _root_.Real) : _root_.Real := 2 * _root_.Real.sqrt (A * H)
_root_.Asymptotics.IsEquivalent _root_.Filter.atTop
    (fun H => _root_.Real.log (D H : _root_.Real)) asymptotic ∧
  _root_.Asymptotics.IsEquivalent _root_.Filter.atTop
    (fun H => _root_.Real.log (maxLayerSize H : _root_.Real)) asymptotic
) :=
(by
  exact ExteriorGrade.exact_rates ExteriorGrade.A_pos ExteriorGrade.partition_rate
    (fun lam hl => ExteriorGrade.Z_pos hl)
    (fun lam H hl => ExteriorGrade.count_upper lam H hl (ExteriorGrade.weight_summable hl))
    (fun e he hea => ExteriorGrade.count_lower_eventually ExteriorGrade.A_pos
      (fun lam hl => ExteriorGrade.weight_summable hl) (fun lam hl => ExteriorGrade.Z_pos hl)
      ExteriorGrade.partition_rate e he hea))
