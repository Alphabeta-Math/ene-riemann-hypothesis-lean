import Mathlib
import Proofs.SpectralSubsetWidths
import Proofs.SpectralIndexMotion

set_option maxHeartbeats 2000000

/- Source §4.5 pp18–19, equations (4.8),(4.9), paper.tex lines 1350–1365. Exact original endpoint. The proof follows the original motion-by-wire contraction, finite direct sum folding, and maximal entry extraction with inverse-scaled integral column. Explicit 0/1 matrices and finite grouping from checked SpectralIndexMotion and SpectralSubsetWidths; the zero-width empty union is lifted to a singleton by the literal unit extension rule. Decidable and Fintype instance transport uses subsingleton equality for entire dependent families, not additional hypotheses. Original source error not established.
Author-cited OpenAI Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b), Price/Defs.lean (blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc), Price/Sum.lean (blob 79ba1a013461946ce0d7d03dd96eb075600ef01d), and Price/Joint/Convex.lean (blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa), pinned https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0. These inform explicit wire contraction, local kernels, finite soft maximum and layout collapse design only; no proof copied, imported or assumed. Pinned Mathlib 6174942a3eb82a0cae809731eeda21bf09eece8c and independently checked local prerequisites are the only verified suppliers. Native exact endpoint compile EXIT0, [propext, Classical.choice, Quot.sound]. -/

set_option maxHeartbeats 3000000
namespace TMFDiag
open scoped BigOperators
open Classical MeasureTheory Real
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Point := ℝ × ℝ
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


def width (B : Finset Plane) : ℝ :=
  if h : B.Nonempty then (1/2:ℝ)*(∫ θ in (0:ℝ)..2*Real.pi, B.sup' h (fun x=>Real.cos θ*x 0+Real.sin θ*x 1)) else 0
def pairPoint (x : Plane) : Point := (x 0,x 1)
theorem point_dot (x : Plane) (θ : ℝ) : Real.cos θ*x 0+Real.sin θ*x 1=dot (pairPoint x) θ := by
  unfold dot pairPoint
  ring
theorem pair_distance (x y : Plane) : distance (pairPoint x) (pairPoint y)=dist x y := by
  unfold distance
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Complex.norm_def,Fin.sum_univ_two]
  simp only [pairPoint,Complex.normSq_apply,Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  congr 1
  ring
theorem width_empty : width ∅=0 := by simp [width]
theorem width_singleton (x : Plane) : width {x}=0 := by
  unfold width
  rw [dif_pos (by simp)]
  have he : (fun θ : ℝ => ({x}:Finset Plane).sup' (by simp) (fun z=>Real.cos θ*z 0+Real.sin θ*z 1)) =
      dot (pairPoint x) := by
    funext θ
    rw [Finset.sup'_singleton,point_dot]
  rw [he,integral_dot,mul_zero]
theorem width_nonneg (B : Finset Plane) : 0≤width B := by
  unfold width
  split
  · rename_i hn
    let x := hn.choose
    have hx := hn.choose_spec
    have hc : Continuous (fun θ : ℝ => B.sup' hn (fun z=>Real.cos θ*z 0+Real.sin θ*z 1)) :=
      Continuous.finset_sup'_apply _ (fun z _=> (continuous_cos.mul continuous_const).add (continuous_sin.mul continuous_const))
    have hd : Continuous (dot (pairPoint x)) := (continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin)
    have hm := intervalIntegral.integral_mono_on (μ:=volume)
      (by positivity : (0:ℝ)≤2*Real.pi) (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun θ _=>by rw [← point_dot]; exact Finset.le_sup' (fun z : Plane=>Real.cos θ*z 0+Real.sin θ*z 1) hx)
    rw [integral_dot] at hm
    exact mul_nonneg (by norm_num) hm
  · exact le_rfl
theorem width_pair (x y : Plane) : width {x,y}=dist x y := by
  unfold width
  rw [dif_pos (by simp)]
  have he : (fun θ : ℝ => ({x,y}:Finset Plane).sup' (by simp) (fun z=>Real.cos θ*z 0+Real.sin θ*z 1)) =
      fun θ=>max (dot (pairPoint x) θ) (dot (pairPoint y) θ) := by
    funext θ
    apply le_antisymm
    · apply Finset.sup'_le
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · rw [point_dot]; exact le_max_left _ _
      · have hz' := Finset.mem_singleton.mp hz
        subst z
        rw [point_dot]; exact le_max_right _ _
    · apply max_le
      · rw [← point_dot]; exact Finset.le_sup' (fun z : Plane=>Real.cos θ*z 0+Real.sin θ*z 1) (by simp : x∈({x,y}:Finset Plane))
      · rw [← point_dot]; exact Finset.le_sup' (fun z : Plane=>Real.cos θ*z 0+Real.sin θ*z 1) (by simp : y∈({x,y}:Finset Plane))
  rw [he,integral_max_dot,pair_distance]
  ring

variable {k : Type*} [Field k]
abbrev Tensor (I : Type*) := Sigma (fun d : I→Nat=>(∀ i,Fin (d i))→k)
abbrev Values := (B : Finset Plane)→Tensor (k:=k) ↥B→EReal
def unit (I : Type*) : Tensor (k:=k) I := ⟨fun _=>1,fun _=>1⟩
def diagonal (I : Type*) (r : Nat) : Tensor (k:=k) I := ⟨fun _=>r,fun a=>if ∀ i j : I,a i=a j then 1 else 0⟩
def extend (B C : Finset Plane) (h : B⊆C) (T : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥C :=
  let d (x : ↥C) := if hx : x.val∈B then T.1 ⟨x.val,hx⟩ else 1
  ⟨d,fun a=>T.2 (fun x=>Fin.cast (dif_pos x.property) (a ⟨x.val,h x.property⟩))⟩
def directSum (B : Finset Plane) (T U : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥B :=
  ⟨fun i=>T.1 i+U.1 i,fun a=>
    if h : ∀ i : ↥B,(a i).val<T.1 i then T.2 (fun i=>Fin.castLT (a i) (h i))
    else if h : ∀ i : ↥B,T.1 i≤(a i).val then
      U.2 (fun i=>Fin.subNat (T.1 i) (Fin.cast (Nat.add_comm _ _) (a i)) (h i))
    else 0⟩
theorem unit_extend (B : Finset Plane) :
    extend (k:=k) ∅ B (Finset.empty_subset _) (unit ↥(∅:Finset Plane))=unit ↥B := by
  simp [extend,unit]
theorem diag_one (I : Type*) : diagonal (k:=k) I 1=unit I := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext a
  simp [diagonal,unit]
  intro i j
  exact Subsingleton.elim (show Fin 1 from a i) (show Fin 1 from a j)
theorem diag_nonzero (I : Type*) (r : Nat) (hr : 0<r) : (diagonal (k:=k) I r).2≠0 := by
  intro h
  let a : ∀ i : I,Fin r := fun _=>⟨0,hr⟩
  have hh := congrFun h a
  simp [diagonal,a] at hh
  change (1:k)=0 at hh
  exact one_ne_zero hh
theorem diag_succ (B : Finset Plane) (hB : B.Nonempty) (r : Nat) :
    directSum B (diagonal (k:=k) ↥B r) (diagonal ↥B 1)=diagonal ↥B (r+1) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext a
  change (↥B → Fin (r+1)) at a
  unfold directSum diagonal
  dsimp only
  split
  · rename_i h
    have he : (∀ i j : ↥B,Fin.castLT (a i) (h i)=Fin.castLT (a j) (h j)) ↔ ∀ i j : ↥B,a i=a j := by
      constructor
      · intro hh i j
        exact Fin.ext (congrArg (fun x : Fin r=>x.val) (hh i j))
      · intro hh i j
        exact Fin.ext (congrArg (fun x : Fin (r+1)=>x.val) (hh i j))
    rw [he]
  · rename_i h
    split
    · rename_i hn
      have he : ∀ i j : ↥B,a i=a j := by
        intro i j
        apply Fin.ext
        have hi : (a i).val<r+1 := (a i).isLt
        have hj : (a j).val<r+1 := (a j).isLt
        have hi' := hn i
        have hj' := hn j
        omega
      rw [if_pos he]
      split
      · rfl
      · rename_i hne
        exfalso
        apply hne
        intro i j
        apply Fin.ext
        have h1 : (Fin.subNat r (Fin.cast (Nat.add_comm r 1) (a i)) (hn i)).val < 1 := Fin.isLt _
        have h2 : (Fin.subNat r (Fin.cast (Nat.add_comm r 1) (a j)) (hn j)).val < 1 := Fin.isLt _
        omega
    · rename_i hn
      have he : ¬∀ i j : ↥B,a i=a j := by
        intro hEq
        let i : ↥B := ⟨hB.choose,hB.choose_spec⟩
        by_cases hi : (a i).val<r
        · apply h
          intro j
          rw [hEq j i]
          exact hi
        · apply hn
          intro j
          rw [hEq j i]
          omega
      rw [if_neg he]
theorem diag_value (Q : Values (k:=k))
    (h0 : Q ∅ (unit ↥(∅:Finset Plane))=0)
    (hfinite : ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B), T.2≠0 → ∃ a:ℝ,Q B T=(a:EReal))
    (hext : ∀ B C (h : B⊆C) T,Q C (extend B C h T)=Q B T)
    (hsum : ∀ (B : Finset Plane), B.Nonempty → ∀ T U : Tensor (k:=k) ↥B,
      (0<width B → EReal.exp (Q B (directSum B T U)/(width B:EReal))=
        EReal.exp (Q B T/(width B:EReal))+EReal.exp (Q B U/(width B:EReal))) ∧
      (width B=0 → Q B (directSum B T U)=max (Q B T) (Q B U)))
    (B : Finset Plane) (hB:B.Nonempty) (r : Nat) (hr:1≤r) :
    Q B (diagonal ↥B r)=((width B * Real.log (r:ℝ):ℝ):EReal) := by
  have hunit : Q B (diagonal ↥B 1)=0 := by
    rw [diag_one,← unit_extend B,hext,h0]
  rcases eq_or_lt_of_le (width_nonneg B) with hw|hw
  · have hw0 : width B=0 := hw.symm
    have hz : Q B (diagonal ↥B r)=0 := by
      induction r,hr using Nat.le_induction with
      | base => exact hunit
      | @succ n hn ih =>
        rw [← diag_succ B hB n,(hsum _ hB _ _).2 hw0,ih,hunit,max_self]
    rw [hz,hw0,zero_mul,EReal.coe_zero]
  · have hwne : width B≠0 := hw.ne'
    have he : ∀ n : Nat, 1≤n → EReal.exp (Q B (diagonal ↥B n)/(width B:EReal))=(n:ENNReal) := by
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => rw [hunit,← EReal.coe_zero,← EReal.coe_div,zero_div,EReal.coe_zero,EReal.exp_zero]; norm_num
      | @succ n hn ih =>
        rw [← diag_succ B hB n,(hsum _ hB _ _).1 hw,ih,hunit,← EReal.coe_zero,← EReal.coe_div,zero_div,EReal.coe_zero,EReal.exp_zero,Nat.cast_succ]
    obtain ⟨a,ha⟩ := hfinite B (diagonal ↥B r) (diag_nonzero _ r hr)
    have hcalc : EReal.exp (((width B*Real.log (r:ℝ):ℝ):EReal)/(width B:EReal))=(r:ENNReal) := by
      rw [← EReal.coe_div,EReal.exp_coe,mul_comm (width B),mul_div_cancel_right₀ _ hwne,Real.exp_log (by exact_mod_cast (show 0<r by omega))]
      simp
    have hd : Q B (diagonal ↥B r)/(width B:EReal)=
        ((width B*Real.log (r:ℝ):ℝ):EReal)/(width B:EReal) :=
      EReal.exp_strictMono.injective ((he r hr).trans hcalc.symm)
    rw [ha,← EReal.coe_div,← EReal.coe_div] at hd
    have hed : a/width B=(width B*Real.log (r:ℝ))/width B := EReal.coe_eq_coe_iff.mp hd
    rw [ha]
    exact congrArg (fun x : ℝ=>(x:EReal)) ((div_left_inj' hwne).mp hed)
def applyMaps (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (M : (x : ↥B)→Matrix (Fin (d x)) (Fin (T.1 x)) k) : Tensor (k:=k) ↥B :=
  ⟨d,fun b=>∑ a : (x : ↥B)→Fin (T.1 x), T.2 a * ∏ x : ↥B,M x (b x) (a x)⟩
def Mono01 (Q : Values (k:=k)) : Prop :=
  ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (M : (x : ↥B)→Matrix (Fin (d x)) (Fin (T.1 x)) k),
    (∀ x j i,M x j i=0 ∨ M x j i=1) → Q B (applyMaps B T d M)≤Q B T
def permMap (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (e : (x : ↥B)→Fin (T.1 x) ≃ Fin (d x)) (x : ↥B) : Matrix (Fin (d x)) (Fin (T.1 x)) k :=
  fun j i=>if e x i=j then 1 else 0
def reindex (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (e : (x : ↥B)→Fin (T.1 x) ≃ Fin (d x)) : Tensor (k:=k) ↥B :=
  ⟨d,fun b=>T.2 (fun x=>(e x).symm (b x))⟩
theorem reindex_maps (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (e : (x : ↥B)→Fin (T.1 x) ≃ Fin (d x)) :
    applyMaps B T d (permMap B T d e)=reindex B T d e := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext b
  change (∀ x : ↥B,Fin (d x)) at b
  change ∑ a : (x : ↥B)→Fin (T.1 x), T.2 a * ∏ x : ↥B,permMap B T d e x (b x) (a x)=T.2 (fun x=>(e x).symm (b x))
  rw [Finset.sum_eq_single (fun x=>(e x).symm (b x))]
  · simp [permMap]
  · intro a ha hne
    have hx : ∃ x,e x (a x)≠b x := by
      by_contra! h
      apply hne
      funext x
      exact (e x).injective ((h x).trans ((e x).apply_symm_apply (b x)).symm)
    obtain ⟨x,hx⟩ := hx
    have h0 : permMap B T d e x (b x) (a x)=0 := if_neg hx
    rw [Finset.prod_eq_zero (Finset.mem_univ x) h0,mul_zero]
  · simp
theorem reindex_value (Q : Values (k:=k)) (hQ : Mono01 Q)
    (B : Finset Plane) (T : Tensor (k:=k) ↥B) (d : ↥B→Nat)
    (e : (x : ↥B)→Fin (T.1 x) ≃ Fin (d x)) :
    Q B (reindex B T d e)=Q B T := by
  have hle (T : Tensor (k:=k) ↥B) (d : ↥B→Nat) (e : ∀ x : ↥B,Fin (T.1 x) ≃ Fin (d x)) :
      Q B (reindex B T d e)≤Q B T := by
    rw [← reindex_maps]
    apply hQ
    intro x j i
    unfold permMap
    split <;> simp
  refine le_antisymm (hle T d e) ?_
  have hh := hle (reindex B T d e) T.1 (fun x=>(e x).symm)
  have hv : reindex B (reindex B T d e) T.1 (fun x=>(e x).symm)=T := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext a
    change (∀ x : ↥B,Fin (T.1 x)) at a
    unfold reindex
    dsimp only
    apply congrArg T.2
    funext x
    exact (e x).symm_apply_apply _
  rwa [hv] at hh

end
end TMFDiag

noncomputable section
namespace TMFMove
open SpectralWidthBase SIMBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
set_option maxHeartbeats 2000000
abbrev Values := (B : Finset S) → Tensor (k:=k) ↥B → EReal
def applyMaps (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → ℕ)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k) : Tensor (k:=k) ↥B :=
  ⟨d,fun b=> ∑ a, T.2 a * ∏ x, M x (b x) (a x)⟩
def mono (Q : Values (k:=k) (S:=S)) (allowed : k → Prop) : Prop :=
    ∀ B T d M, (∀ x j i,allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
def extRule (Q : Values (k:=k) (S:=S)) : Prop :=
    ∀ (B C : Finset S) (h : B⊆C) (T : Tensor (k:=k) ↥B), Q C (includeSubset S B C h T) = Q B T
def prodRule (Q : Values (k:=k) (S:=S)) : Prop :=
    ∀ (B C : Finset S) (T : Tensor (k:=k) ↥B) (U : Tensor (k:=k) ↥C),
      Q (B∪C) (tensorProduct ↥(B∪C)
        (includeSubset S B (B∪C) Finset.subset_union_left T)
        (includeSubset S C (B∪C) Finset.subset_union_right U)) = Q B T + Q C U
def finiteRule (Q : Values (k:=k) (S:=S)) : Prop :=
    ∀ (B : Finset S) (T : Tensor (k:=k) ↥B), T.2 ≠ 0 → ∃ a : ℝ, Q B T = (a:EReal)
def placed (Q : Values (k:=k) (S:=S)) (n : Nat) (T : Tensor (k:=k) (Fin n))
    (p : Fin n→S) : EReal :=
  let B := Finset.image p (Finset.univ : Finset (Fin n))
  Q B (grouped S n T p B (fun i=> Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
def literalExtend (B C : Finset S) (h : B⊆C) (T : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥C :=
  let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val,hx⟩ else 1
  ⟨d,fun a=>T.2 (fun x=>Fin.cast (dite_eq_left x.property) (a ⟨x.val,h x.property⟩))⟩
theorem literal_include (B C : Finset S) (h : B⊆C) (T : Tensor (k:=k) ↥B) :
    literalExtend B C h T = includeSubset S B C h T := by
  have hd (x : ↥C) : (literalExtend B C h T).1 x = (includeSubset S B C h T).1 x := by
    by_cases hx : x.val ∈ B <;> simp [literalExtend,includeSubset,adjoinTrivial,hx]
  apply SIMQuotientSpace.tensor_ext _ _ hd
  intro a
  change T.2 _ = T.2 _
  congr 1
def literalGroup (n : ℕ) (T : Tensor (k:=k) (Fin n)) (p : Fin n→S) (B : Finset S)
    (h : ∀ i,p i ∈ B) : Tensor (k:=k) ↥B :=
  let coord (x : S) := (i : {i : Fin n // p i=x}) → Fin (T.1 i.val)
  letI (x : ↥B) : Fintype (coord x.val) := inferInstanceAs
    (Fintype ((i : {i : Fin n // p i=x.val}) → Fin (T.1 i.val)))
  ⟨fun x=>Fintype.card (coord x.val),fun a=>T.2 (fun i=>
    (Fintype.equivFin (coord (p i))).symm (a ⟨p i,h i⟩) ⟨i,rfl⟩)⟩
theorem literal_group (n : ℕ) (T : Tensor (k:=k) (Fin n)) (p : Fin n→S) (B : Finset S)
    (h : ∀ i,p i ∈ B) : literalGroup n T p B h = grouped S n T p B h := rfl
theorem group_extend {n : ℕ} (T : Tensor (k:=k) (Fin n))
    (p : Fin n→S) (B C : Finset S) (hBC : B⊆C) (hp : ∀ i, p i∈B) :
    includeSubset S B C hBC (grouped S n T p B hp) =
      grouped S n T p C (fun i=>hBC (hp i)) := by
  have hd := SIMGrouping.grouping_dims T p B C hBC hp
  apply SIMQuotientSpace.tensor_ext _ _ (fun i=>congrFun hd i)
  intro x
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  simp only [grouped,includeSubset,adjoinTrivial]
theorem group_value (Q : Values (k:=k) (S:=S)) (hExt : extRule Q)
    {n : ℕ} (T : Tensor (k:=k) (Fin n)) (p : Fin n→S)
    (C : Finset S) (hp : ∀ i,p i∈C) :
    placed Q n T p = Q C (grouped S n T p C hp) := by
  let B := Finset.image p Finset.univ
  have hBC : B⊆C := by intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx; exact hp i
  have hB : ∀ i,p i∈B := fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  unfold placed
  rw [←group_extend T p B C hBC hB, hExt]
theorem include_self (B : Finset S) (T : Tensor (k:=k) ↥B) :
    includeSubset S B B (Finset.Subset.refl B) T = T := by
  apply SIMQuotientSpace.tensor_ext _ _ (fun i=>by simp [includeSubset,adjoinTrivial,i.property])
  intro a
  unfold includeSubset adjoinTrivial
  congr 1
theorem prod_same (Q : Values (k:=k) (S:=S)) (hProd : prodRule Q)
    (B : Finset S) (T U : Tensor (k:=k) ↥B) :
    Q B (tensorProduct ↥B T U) = Q B T + Q B U := by
  have hs (C : Finset S) (h : B⊆C) (he : C=B) :
      Q C (tensorProduct ↥C (includeSubset S B C h T) (includeSubset S B C h U)) =
      Q B (tensorProduct ↥B T U) := by
    subst C
    rw [include_self,include_self]
  have he := hs (B∪B) Finset.subset_union_left (Finset.union_idempotent B)
  rw [←he]
  exact hProd B B T U
theorem finite_coe (Q : Values (k:=k) (S:=S)) (hFin : finiteRule Q)
    (B : Finset S) (T : Tensor (k:=k) ↥B) (hn : T.2≠0) :
    ((Q B T).toReal : EReal) = Q B T := by
  obtain ⟨a,ha⟩:=hFin B T hn
  rw [ha,EReal.toReal_coe]
theorem le_real_add (x y : EReal) (a : ℝ)
    (hx : ((x.toReal : ℝ) : EReal)=x) (hy : ((y.toReal : ℝ) : EReal)=y)
    (h : x≤y+(a:EReal)) : x.toReal≤y.toReal+a := by
  rw [←hx,←hy,←EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h
section Metric
variable [PseudoMetricSpace S]
theorem directed (Q : Values (k:=k) (S:=S))
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hMono : mono Q allowed)
    (hExt : extRule Q) (hProd : prodRule Q) (hFin : finiteRule Q)
    (hWire : ∀ x y : S, ∀ r : ℕ, 0<r →
      Q (pair S x y) (SIMBase.diagonal (k:=k) ↥(pair S x y) r) = ((dist x y*Real.log (r:ℝ)):EReal))
    {n : ℕ} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0)
    (p q : Fin n→S) (i : Fin n) (hm : ∀ j,j≠i → p j=q j) :
    (placed Q n T q).toReal ≤ (placed Q n T p).toReal + dist (p i) (q i) * Real.log (T.1 i:ℝ) := by
  classical
  let B := Finset.image p Finset.univ ∪ Finset.image q Finset.univ
  have hp : ∀ j,p j∈B := fun j=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hq : ∀ j,q j∈B := fun j=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hb : pair S (p i) (q i)⊆B := by
    intro x hx
    simp [pair] at hx
    rcases hx with rfl|rfl
    · exact hp _
    · exact hq _
  have hr : 0<T.1 i := by
    by_contra! h
    apply hT
    funext a
    exact False.elim (Nat.not_lt_zero _ (show (a i).val<0 by simpa [Nat.eq_zero_of_le_zero h] using (a i).isLt))
  let U := grouped S n T p B hp
  let V := grouped S n T q B hq
  let W := SIMTransferA.W T p q B i hb
  let M := SIMTransferA.map T p q B hp hq i hb
  have hM : ∀ b y x,allowed (M b y x) := by
    intro b y x
    unfold M SIMTransferA.map
    split <;> assumption
  have hmap : V = applyMaps B (tensorProduct ↥B U W) V.1 M := by
    -- Reuse the exact 0/1 wire contraction from SpectralIndexMotion.
    apply SIMQuotientSpace.tensor_ext V (applyMaps B (tensorProduct ↥B U W) V.1 M) (fun _=>rfl)
    intro y
    change V.2 y = ∑ x, (tensorProduct ↥B U W).2 x * ∏ b,M b (y b) (x b)
    have hv : ∏ b : ↥B,M b (y b) (SIMTransferA.witness T p q B hp hq i hb y b)=1 := by
      apply Finset.prod_eq_one
      intro b _
      simp [M,SIMTransferA.map,SIMTransferA.witness_ok]
    rw [Finset.sum_eq_single (SIMTransferA.witness T p q B hp hq i hb y)]
    · rw [hv,mul_one]
      exact (SIMTransferA.witness_value T p q B hp hq i hb y).symm
    · intro x _ hx
      by_cases hg : ∀ b, SIMTransferA.ok T p q B hp hq i hb b (y b) (x b)
      · have hw : W.2 (fun b=>(finProdFinEquiv.symm (x b)).2)=0 := by
          by_contra hn
          exact hx (SIMTransferA.unique_wire T p q B hp hq i hb y x hg hn hm)
        change U.2 _ * W.2 _ * _ =0
        rw [hw,mul_zero,zero_mul]
      · push_neg at hg
        obtain ⟨b,he⟩:=hg
        have hz : M b (y b) (x b)=0 := by simp [M,SIMTransferA.map,he]
        rw [Finset.prod_eq_zero (Finset.mem_univ b) hz,mul_zero]
    · simp
  have hbound : Q B V ≤ Q B U+Q B W := by
    have hh := hMono B (tensorProduct ↥B U W) V.1 M hM
    rw [←hmap,prod_same Q hProd] at hh
    exact hh
  have hW : Q B W = ((dist (p i) (q i)*Real.log (T.1 i:ℝ)):EReal) := by
    change Q B (includeSubset S (pair S (p i) (q i)) B hb (SIMBase.diagonal ↥(pair S (p i) (q i)) (T.1 i)))=_
    rw [hExt,hWire _ _ _ hr]
  rw [group_value Q hExt T p B hp,group_value Q hExt T q B hq]
  change (Q B V).toReal ≤ (Q B U).toReal + _
  apply le_real_add _ _ _
    (finite_coe Q hFin B V (SIMGrouping.grouped_nonzero T hT q B hq))
    (finite_coe Q hFin B U (SIMGrouping.grouped_nonzero T hT p B hp))
  rw [←EReal.coe_mul] at hW
  rw [←hW]
  exact hbound
theorem single (Q : Values (k:=k) (S:=S))
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hMono : mono Q allowed)
    (hExt : extRule Q) (hProd : prodRule Q) (hFin : finiteRule Q)
    (hWire : ∀ x y : S, ∀ r : ℕ, 0<r →
      Q (pair S x y) (SIMBase.diagonal (k:=k) ↥(pair S x y) r) = ((dist x y*Real.log (r:ℝ)):EReal))
    {n : ℕ} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0)
    (p q : Fin n→S) (i : Fin n) (hm : ∀ j,j≠i → p j=q j) :
    |(placed Q n T p).toReal-(placed Q n T q).toReal|≤dist (p i) (q i)*Real.log (T.1 i:ℝ) := by
  have h1' := directed Q allowed h0 h1 hMono hExt hProd hFin hWire T hT p q i hm
  have h2' := directed Q allowed h0 h1 hMono hExt hProd hFin hWire T hT q p i (fun j hj=>(hm j hj).symm)
  rw [dist_comm (q i) (p i)] at h2'
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem motion (Q : Values (k:=k) (S:=S))
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hMono : mono Q allowed)
    (hExt : extRule Q) (hProd : prodRule Q) (hFin : finiteRule Q)
    (hWire : ∀ x y : S, ∀ r : ℕ, 0<r →
      Q (pair S x y) (SIMBase.diagonal (k:=k) ↥(pair S x y) r) = ((dist x y*Real.log (r:ℝ)):EReal))
    (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0) (p q : Fin n→S) :
    |(placed Q n T p).toReal-(placed Q n T q).toReal|≤∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ) := by
  let f (s : Finset (Fin n)) (i : Fin n) := if i∈s then q i else p i
  have h (s : Finset (Fin n)) : |(placed Q n T p).toReal-(placed Q n T (f s)).toReal|≤
    ∑ i∈s, dist (p i) (q i)*Real.log (T.1 i:ℝ) := by
    induction s using Finset.induction_on with
    | empty =>
      have hf : f ∅=p := by funext j; simp [f]
      simp [hf]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hm (j : Fin n) (hj : j≠i) : f s j=f (insert i s) j := by simp [f,Finset.mem_insert,hj]
      have hstep := single Q allowed h0 h1 hMono hExt hProd hFin hWire T hT (f s) (f (insert i s)) i hm
      have hfi : f s i=p i := by simp [f,hi]
      have hfj : f (insert i s) i=q i := by simp [f]
      rw [hfi,hfj] at hstep
      have ht := abs_sub_le (placed Q n T p).toReal (placed Q n T (f s)).toReal (placed Q n T (f (insert i s))).toReal
      linarith
  have hf : f Finset.univ=q := by funext j; simp [f]
  simpa only [hf] using h Finset.univ
end Metric
end TMFMove

noncomputable section
open scoped BigOperators ENNReal
namespace TMFFold
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
local instance : DecidableEq I := Classical.decEq I
abbrev Tensor (I : Type v) := Σ d : I → Nat, ((i : I) → Fin (d i)) → k
def directSum (T U : Tensor (k:=k) I) : Tensor (k:=k) I :=
  ⟨fun i => T.1 i+U.1 i,fun a =>
    if h : ∀ i : I,(a i).val<T.1 i then T.2 (fun i => Fin.castLT (a i) (h i))
    else if h : ∀ i : I,T.1 i≤(a i).val then
      U.2 (fun i=>Fin.subNat (T.1 i) (Fin.cast (Nat.add_comm _ _) (a i)) (h i))
    else 0⟩
def applyMaps (T : Tensor (k:=k) I) (d : I→Nat)
    (M : (i:I)→Matrix (Fin (d i)) (Fin (T.1 i)) k) : Tensor (k:=k) I :=
  ⟨d,fun b=>∑ a, T.2 a * ∏ i,M i (b i) (a i)⟩
def pad (T : Tensor (k:=k) I) (d : I→Nat) (e : (i:I)→ Fin (T.1 i) ↪ Fin (d i))
    (b : (i:I)→Fin (d i)) : k :=
  ∑ a : (i:I)→Fin (T.1 i), if ∀ i,e i (a i)=b i then T.2 a else 0
def padMap (T : Tensor (k:=k) I) (d : I→Nat) (e : (i:I)→ Fin (T.1 i) ↪ Fin (d i)) :
    (i:I)→Matrix (Fin (d i)) (Fin (T.1 i)) k := fun i b a => if e i a=b then 1 else 0
lemma padMap_allowed (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1)
    (T : Tensor (k:=k) I) (d : I→Nat) (e : (i:I)→ Fin (T.1 i) ↪ Fin (d i)) :
    ∀ i b a, allowed (padMap T d e i b a) := by
  intro i b a; unfold padMap; split <;> assumption
lemma padMap_eq (T : Tensor (k:=k) I) (d : I→Nat) (e : (i:I)→ Fin (T.1 i) ↪ Fin (d i)) :
    applyMaps T d (padMap T d e) = (⟨d,pad T d e⟩ : Tensor (k:=k) I) := by
  classical
  unfold applyMaps
  apply congrArg (Sigma.mk d)
  funext b
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : ∀ i,e i (a i)=b i
  · simp [padMap,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [padMap,hi]),mul_zero]
def foldMap (d : I→Nat) : (i:I)→Matrix (Fin (d i)) (Fin (d i+d i)) k :=
  fun i b a => if a=Fin.castAdd (d i) b ∨ a=Fin.natAdd (d i) b then 1 else 0
lemma foldMap_allowed (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (d : I→Nat) :
    ∀ i b a, allowed (foldMap d i b a) := by
  intro i b a; unfold foldMap; split <;> assumption
lemma foldMap_eq [Nonempty I] (d : I→Nat) (U V : ((i:I)→Fin (d i))→k) :
    applyMaps (directSum (⟨d,U⟩ : Tensor (k:=k) I) ⟨d,V⟩) d (foldMap d) = ⟨d,U+V⟩ := by
  classical
  unfold applyMaps
  apply congrArg (Sigma.mk d)
  funext b
  let x₀ : (i:I)→Fin (d i+d i) := fun i=>Fin.castAdd (d i) (b i)
  let x₁ : (i:I)→Fin (d i+d i) := fun i=>Fin.natAdd (d i) (b i)
  have hne : x₀ ≠ x₁ := by
    intro h
    let i : I := Classical.choice inferInstance
    have he := congrArg (fun x => (x i).val) h
    have hi := (b i).isLt
    simp [x₀,x₁] at he
    omega
  have hx₀ : ∀ i, (x₀ i).val < d i := fun i => (b i).isLt
  have hx₁ : ∀ i, d i ≤ (x₁ i).val := by intro i; simp [x₁]
  have he₀ : (directSum (⟨d,U⟩ : Tensor (k:=k) I) ⟨d,V⟩).2 x₀ = U b := by
    dsimp only [directSum]
    rw [dif_pos hx₀]
    rfl
  have he₁ : (directSum (⟨d,U⟩ : Tensor (k:=k) I) ⟨d,V⟩).2 x₁ = V b := by
    have hn : ¬ ∀ i,(x₁ i).val<d i := by
      intro h
      let i : I := Classical.choice inferInstance
      exact (not_lt_of_ge (hx₁ i)) (h i)
    dsimp only [directSum]
    rw [dif_neg hn,dif_pos hx₁]
    congr 1
    funext i
    apply Fin.ext
    simp [x₁]
  change (∑ a : (i:I)→Fin (d i+d i), (directSum (⟨d,U⟩ : Tensor (k:=k) I) ⟨d,V⟩).2 a *
      ∏ i,foldMap d i (b i) (a i)) = U b+V b
  have hterm (a : (i:I)→Fin (d i+d i)) :
      (directSum (⟨d,U⟩ : Tensor (k:=k) I) ⟨d,V⟩).2 a * (∏ i,foldMap d i (b i) (a i)) =
      (if a=x₀ then U b else 0)+(if a=x₁ then V b else 0) := by
    by_cases h0 : a=x₀
    · subst a
      have hp : ∀ i ∈ Finset.univ, foldMap (k:=k) d i (b i) (x₀ i) = 1 := by
        intro i _; exact if_pos (Or.inl rfl)
      rw [he₀,Finset.prod_congr rfl hp,Finset.prod_const_one,mul_one,if_pos rfl,if_neg hne,add_zero]
    · by_cases h1 : a=x₁
      · subst a
        have hp : ∀ i ∈ Finset.univ, foldMap (k:=k) d i (b i) (x₁ i) = 1 := by
          intro i _; exact if_pos (Or.inr rfl)
        rw [he₁,Finset.prod_congr rfl hp,Finset.prod_const_one,mul_one,if_pos rfl,if_neg hne.symm,zero_add]
      · rw [if_neg h0,if_neg h1,add_zero]
        by_cases h : ∀ i,a i=x₀ i ∨ a i=x₁ i
        · by_cases hf : ∀ i,(a i).val<d i
          · exfalso; apply h0; funext i
            rcases h i with hi|hi
            · exact hi
            · exfalso; exact (not_lt_of_ge (hx₁ i)) (hi ▸ hf i)
          · by_cases hs : ∀ i,d i≤(a i).val
            · exfalso; apply h1; funext i
              rcases h i with hi|hi
              · exfalso; exact (not_lt_of_ge (hi ▸ hs i)) (hx₀ i)
              · exact hi
            · simp [directSum,hf,hs]
        · obtain ⟨i,hi⟩ := not_forall.mp h
          have hz : foldMap (k:=k) d i (b i) (a i)=0 := if_neg hi
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp
end TMFFold

namespace TMFFold
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
local instance : DecidableEq I := Classical.decEq I
def MonotoneMaps (Q : Tensor (k:=k) I → EReal) (A : k→Prop) :=
  ∀ (T : Tensor (k:=k) I) (d : I→Nat) (M : (i:I)→Matrix (Fin (d i)) (Fin (T.1 i)) k),
    (∀ i b a, A (M i b a)) → Q (applyMaps T d M) ≤ Q T
lemma pad_le (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A) (T : Tensor (k:=k) I) (d : I→Nat) (e : (i:I)→Fin (T.1 i)↪Fin (d i)) :
    Q ⟨d,pad T d e⟩ ≤ Q T := by
  have hh := hm T d (padMap T d e) (padMap_allowed A h0 h1 T d e)
  rwa [padMap_eq] at hh
lemma fold_le [Nonempty I] (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A) (d : I→Nat) (U V : ((i:I)→Fin (d i))→k) :
    Q ⟨d,U+V⟩ ≤ Q (directSum ⟨d,U⟩ ⟨d,V⟩) := by
  have hh := hm (directSum ⟨d,U⟩ ⟨d,V⟩) d (foldMap d) (foldMap_allowed A h0 h1 d)
  rwa [foldMap_eq] at hh
abbrev sumTensor {m : Nat} (T : Fin m→Tensor (k:=k) I) (d : I→Nat)
    (e : (j : Fin m)→(i:I)→Fin ((T j).1 i)↪Fin (d i)) : Tensor (k:=k) I :=
    ⟨d,fun b=>∑ j, pad (T j) d (e j) b⟩
lemma sumTensor_succ {m : Nat} (T : Fin (m+1)→Tensor (k:=k) I) (d : I→Nat)
    (e : (j : Fin (m+1))→(i:I)→Fin ((T j).1 i)↪Fin (d i)) :
    sumTensor T d e = ⟨d, pad (T 0) d (e 0)+(sumTensor (fun j : Fin m => T j.succ) d (fun j=>e j.succ)).2⟩ := by
  unfold sumTensor
  apply congrArg (Sigma.mk d)
  funext b
  exact Fin.sum_univ_succ _
lemma fold_exp [Nonempty I] (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A) (w : ℝ) (hw : 0<w)
    (hds : ∀ T U : Tensor (k:=k) I,
      EReal.exp (Q (directSum T U)/(w:EReal)) = EReal.exp (Q T/(w:EReal))+EReal.exp (Q U/(w:EReal))) :
    ∀ (m : Nat) (T : Fin (m+1)→Tensor (k:=k) I) (d : I→Nat)
      (e : (j : Fin (m+1))→(i:I)→Fin ((T j).1 i)↪Fin (d i)),
      EReal.exp (Q (sumTensor T d e)/(w:EReal)) ≤ ∑ j,EReal.exp (Q (T j)/(w:EReal)) := by
  have hw' : (0:EReal) ≤ (w:EReal) := by exact_mod_cast hw.le
  have hmono : Monotone (fun x : EReal => EReal.exp (x/(w:EReal))) :=
    fun a b hab => EReal.exp_monotone (EReal.div_le_div_right_of_nonneg hw' hab)
  intro m
  induction m with
  | zero =>
    intro T d e
    have he : sumTensor T d e = ⟨d,pad (T 0) d (e 0)⟩ := by unfold sumTensor; congr 1; funext b; exact Fin.sum_univ_one _
    rw [he,Fin.sum_univ_one]
    exact hmono (pad_le Q A h0 h1 hm _ _ _)
  | succ m ih =>
    intro T d e
    let V := sumTensor (fun j : Fin (m+1)=>T j.succ) d (fun j=>e j.succ)
    have hfold := fold_le Q A h0 h1 hm d (pad (T 0) d (e 0)) V.2
    rw [sumTensor_succ,Fin.sum_univ_succ]
    refine (hmono hfold).trans ?_
    dsimp only
    rw [hds]
    exact add_le_add (hmono (pad_le Q A h0 h1 hm _ _ _)) (ih (fun j=>T j.succ) d (fun j=>e j.succ))
lemma fold_max [Nonempty I] (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A)
    (hds : ∀ T U : Tensor (k:=k) I, Q (directSum T U)=max (Q T) (Q U)) :
    ∀ (m : Nat) (T : Fin (m+1)→Tensor (k:=k) I) (d : I→Nat)
      (e : (j : Fin (m+1))→(i:I)→Fin ((T j).1 i)↪Fin (d i)),
      Q (sumTensor T d e) ≤ Finset.univ.sup (fun j=>Q (T j)) := by
  intro m
  induction m with
  | zero =>
    intro T d e
    have he : sumTensor T d e = ⟨d,pad (T 0) d (e 0)⟩ := by unfold sumTensor; congr 1; funext b; exact Fin.sum_univ_one _
    rw [he]
    exact (pad_le Q A h0 h1 hm _ _ _).trans (Finset.le_sup (f := fun j => Q (T j)) (Finset.mem_univ 0))
  | succ m ih =>
    intro T d e
    let V := sumTensor (fun j : Fin (m+1)=>T j.succ) d (fun j=>e j.succ)
    have hfold := fold_le Q A h0 h1 hm d (pad (T 0) d (e 0)) V.2
    rw [sumTensor_succ]
    refine hfold.trans ?_
    rw [hds]
    apply max_le
    · exact (pad_le Q A h0 h1 hm _ _ _).trans (Finset.le_sup (f := fun j => Q (T j)) (Finset.mem_univ 0))
    · refine (ih (fun j=>T j.succ) d (fun j=>e j.succ)).trans ?_
      exact Finset.sup_le (fun j _ => Finset.le_sup (f := fun j => Q (T j)) (Finset.mem_univ j.succ))
lemma soft_upper {m : Nat} (hm : 0 < m) (w : ℝ) (hw : 0<w) (f : Fin m→EReal) :
    (w:EReal)*ENNReal.log (∑ j, EReal.exp (f j/(w:EReal))) ≤
      Finset.univ.sup f + ((w*Real.log (m:ℝ):ℝ):EReal) := by
  let v := Finset.univ.sup f
  have hw' : (0:EReal)<(w:EReal) := by exact_mod_cast hw
  have hsum : (∑ j,EReal.exp (f j/(w:EReal))) ≤ (m:ℝ≥0∞)*EReal.exp (v/(w:EReal)) := by
    calc
      _ ≤ ∑ j : Fin m,EReal.exp (v/(w:EReal)) :=
        Finset.sum_le_sum fun j _ => EReal.exp_monotone (EReal.div_le_div_right_of_nonneg hw'.le (Finset.le_sup (f := f) (Finset.mem_univ j)))
      _ = _ := by simp
  have h := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum) hw'.le
  refine h.trans_eq ?_
  rw [ENNReal.log_mul_add,EReal.log_exp,EReal.left_distrib_of_nonneg_of_ne_top hw'.le (EReal.coe_ne_top _),
    EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hw'.ne']
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hlog : ENNReal.log (m:ℝ≥0∞) = ((Real.log (m:ℝ)):EReal) := by
    rw [← ENNReal.ofReal_natCast,ENNReal.log_ofReal_of_pos hm']
  rw [hlog,← EReal.coe_mul,add_comm]
lemma soft_lower (w : ℝ) (hw : 0<w) (a : EReal) (b : ℝ≥0∞)
    (h : EReal.exp (a/(w:EReal)) ≤ b) : a ≤ (w:EReal)*ENNReal.log b := by
  have hw' : (0:EReal)<(w:EReal) := by exact_mod_cast hw
  have he := ENNReal.log_monotone h
  rw [EReal.log_exp] at he
  have he' := mul_le_mul_of_nonneg_left he hw'.le
  rwa [EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hw'.ne'] at he'

lemma finite_fold [Nonempty I] (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A) (w : ℝ)
    (hds : ∀ T U : Tensor (k:=k) I,
      (0<w → EReal.exp (Q (directSum T U)/(w:EReal)) = EReal.exp (Q T/(w:EReal))+EReal.exp (Q U/(w:EReal))) ∧
      (w=0 → Q (directSum T U)=max (Q T) (Q U)))
    (m : Nat) (hm' : 0 < m) (T : Fin m→Tensor (k:=k) I) (d : I→Nat)
    (e : (j : Fin m)→(i:I)→Fin ((T j).1 i)↪Fin (d i)) :
    (0<w → Q (sumTensor T d e) ≤ (w:EReal)*ENNReal.log (∑ j,EReal.exp (Q (T j)/(w:EReal))) ∧
      (w:EReal)*ENNReal.log (∑ j,EReal.exp (Q (T j)/(w:EReal))) ≤ Finset.univ.sup (fun j=>Q (T j)) + ((w*Real.log (m:ℝ):ℝ):EReal)) ∧
    (w=0 → Q (sumTensor T d e) ≤ Finset.univ.sup (fun j=>Q (T j))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
  constructor
  · intro hw
    exact ⟨soft_lower w hw _ _ (fold_exp Q A h0 h1 hm w hw (fun T U => (hds T U).1 hw) n T d e),
      soft_upper hm' w hw _⟩
  · intro hw
    exact fold_max Q A h0 h1 hm (fun T U => (hds T U).2 hw) n T d e
end TMFFold

namespace TMFFold
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
local instance : DecidableEq I := Classical.decEq I
lemma fold_union [Nonempty I] (Q : Tensor (k:=k) I→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps Q A) (w : ℝ)
    (hds : ∀ T U : Tensor (k:=k) I,
      (0<w → EReal.exp (Q (directSum T U)/(w:EReal)) = EReal.exp (Q T/(w:EReal))+EReal.exp (Q U/(w:EReal))) ∧
      (w=0 → Q (directSum T U)=max (Q T) (Q U)))
    (m : Nat) (hm' : 0 < m) (T : Fin m→Tensor (k:=k) I) (d : I→Nat)
    (e : (j : Fin m)→(i:I)→Fin ((T j).1 i)↪Fin (d i))
    (orig : Fin m → EReal) (hOrig : ∀ j,Q (T j)=orig j) :
    (0<w → Q (sumTensor T d e) ≤ (w:EReal)*ENNReal.log (∑ j,EReal.exp (orig j/(w:EReal))) ∧
      (w:EReal)*ENNReal.log (∑ j,EReal.exp (orig j/(w:EReal))) ≤ Finset.univ.sup orig + ((w*Real.log (m:ℝ):ℝ):EReal)) ∧
    (w=0 → Q (sumTensor T d e) ≤ Finset.univ.sup orig) := by
  have h := finite_fold Q A h0 h1 hm w hds m hm' T d e
  have he : (fun j => Q (T j)) = orig := funext hOrig
  rw [← he]
  exact h
lemma empty_fold [IsEmpty I] {J : Type v} [Fintype J] [Nonempty J]
    (Q : Tensor (k:=k) I→EReal) (P : Tensor (k:=k) J→EReal) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : MonotoneMaps P A) (hds : ∀ T U : Tensor (k:=k) J, P (directSum T U)=max (P T) (P U))
    (lift : ∀ T : Tensor (k:=k) I, Q T=P ⟨fun _=>1, fun _=>T.2 (fun i=>isEmptyElim i)⟩)
    (m : Nat) (hm' : 0 < m) (T : Fin m→Tensor (k:=k) I) (d : I→Nat)
    (e : (j : Fin m)→(i:I)→Fin ((T j).1 i)↪Fin (d i)) :
    Q (sumTensor T d e) ≤ Finset.univ.sup (fun j => Q (T j)) := by
  classical
  let t (j : Fin m) : Tensor (k:=k) J := ⟨fun _=>1,fun _=> (T j).2 (fun i=>isEmptyElim i)⟩
  let d' : J→Nat := fun _=>1
  let e' (j : Fin m) (i : J) : Fin ((t j).1 i) ↪ Fin (d' i) := Function.Embedding.refl _
  have heq : (⟨fun _ : J=>1,fun _ => (sumTensor T d e).2 (fun i=>isEmptyElim i)⟩ : Tensor (k:=k) J)
      = sumTensor t d' e' := by
    unfold sumTensor
    apply congrArg (Sigma.mk d')
    funext b
    dsimp only
    apply Finset.sum_congr rfl
    intro j hj
    unfold pad
    letI : Unique ((i:I)→Fin ((T j).1 i)) := Pi.uniqueOfIsEmpty _
    letI : Unique ((i:J)→Fin ((t j).1 i)) := by change Unique (J→Fin 1); infer_instance
    rw [Fintype.sum_unique,Fintype.sum_unique]
    have hI : ∀ i : I, e j i ((default : (i:I)→Fin ((T j).1 i)) i)=isEmptyElim i := fun i=>isEmptyElim i
    rw [if_pos hI]
    have hJ : ∀ i : J, e' j i ((default : (i:J)→Fin ((t j).1 i)) i)=b i := fun i=>Subsingleton.elim _ _
    rw [if_pos hJ]
    congr 1
  rw [lift,heq]
  have h : ∀ j, P (t j)=Q (T j) := fun j=>(lift (T j)).symm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
  have he : (fun j=>P (t j))=(fun j=>Q (T j)) := funext h
  rw [← he]
  exact fold_max P A h0 h1 hm hds n t d' e'
end TMFFold

set_option maxHeartbeats 2000000

noncomputable section
open Classical BigOperators
namespace TMFCoinc
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
abbrev Values := (B : Finset S) → Tensor (k:=k) ↥B → EReal
def unit (I : Type v) : Tensor (k:=k) I := ⟨fun _ => 1, fun _ => 1⟩
def applyMaps (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k) : Tensor (k:=k) ↥B :=
  ⟨d, fun b => ∑ a : (x : ↥B) → Fin (T.1 x), T.2 a * ∏ x : ↥B, M x (b x) (a x)⟩
def monotoneMaps (Q : Values (k:=k) (S:=S)) (allowed : k → Prop) : Prop :=
  ∀ (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T

def scale {I : Type v} (T : Tensor (k:=k) I) (c : k) : Tensor (k:=k) I :=
  ⟨T.1, fun a => c * T.2 a⟩

def extend (B C : Finset S) (h : B ⊆ C) (T : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥C :=
  let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val,hx⟩ else 1
  ⟨d, fun a => T.2 (fun x =>
    Fin.cast (dite_eq_left x.property) (a ⟨x.val,h x.property⟩))⟩

theorem extend_empty_unit (B : Finset S) :
    extend ∅ B (Finset.empty_subset B) (unit (k:=k) ↥(∅ : Finset S)) = unit ↥B := by
  unfold extend unit
  simp

theorem unit_value (Q : Values (k:=k) (S:=S))
    (hu : Q ∅ (unit ↥(∅ : Finset S)) = 0)
    (he : ∀ (B C : Finset S) (h : B ⊆ C) (T : Tensor (k:=k) ↥B),
      Q C (extend B C h T) = Q B T) (B : Finset S) : Q B (unit ↥B) = 0 := by
  rw [← extend_empty_unit B, he, hu]

def pickMap {B : Finset S} (T : Tensor (k:=k) ↥B) (a : ∀ x, Fin (T.1 x))
    (x : ↥B) (_ : Fin 1) (i : Fin (T.1 x)) : k := if i = a x then 1 else 0

theorem pick_exact {B : Finset S} (T : Tensor (k:=k) ↥B) (a : ∀ x, Fin (T.1 x)) :
    applyMaps B T (fun _ => 1) (pickMap T a) = scale (unit ↥B) (T.2 a) := by
  unfold applyMaps scale unit
  congr 1
  funext b
  rw [Finset.sum_eq_single a]
  · simp [pickMap]
  · intro z hz hne
    obtain ⟨x,hx⟩ : ∃ x, z x ≠ a x := by
      by_contra hh
      push_neg at hh
      exact hne (funext hh)
    have hp : (∏ y : ↥B, pickMap T a y (b y) (z y)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simp [pickMap,hx])
    rw [hp,mul_zero]
  · simp

def tupleAt {B : Finset S} [Subsingleton ↥B] (T : Tensor (k:=k) ↥B) (x : ↥B)
    (j : Fin (T.1 x)) : ∀ y, Fin (T.1 y) :=
  fun y => cast (congrArg (fun z => Fin (T.1 z)) (Subsingleton.elim x y)) j

theorem tupleAt_eval {B : Finset S} [Subsingleton ↥B] (T : Tensor (k:=k) ↥B)
    (x : ↥B) (b : ∀ y, Fin (T.1 y)) : tupleAt T x (b x) = b := by
  funext y
  have h := Subsingleton.elim x y
  subst y
  rfl

def columnMap {B : Finset S} [Subsingleton ↥B] (T : Tensor (k:=k) ↥B)
    (x : ↥B) (j : Fin (T.1 x)) (_ : Fin 1) : k := T.2 (tupleAt T x j)

theorem column_exact {B : Finset S} [Subsingleton ↥B] (hB : Nonempty ↥B)
    (T : Tensor (k:=k) ↥B) :
    applyMaps B (unit ↥B) T.1 (columnMap T) = T := by
  obtain ⟨x⟩ := hB
  cases T with
  | mk d f =>
    unfold applyMaps
    congr 1
    funext b
    change (∑ a : (x : ↥B) → Fin 1, (1 : k) * ∏ x : ↥B, columnMap ⟨d,f⟩ x (b x) (a x)) = f b
    rw [Finset.sum_eq_single (fun _ : ↥B => (0 : Fin 1))]
    · have hall : (Finset.univ : Finset ↥B) = {x} := by
        ext y
        simp [Subsingleton.elim y x]
      simp [unit, hall, columnMap, tupleAt_eval]
    · intro a ha hne
      exfalso
      apply hne
      exact Subsingleton.elim _ _
    · simp

theorem geometric_singleton {B : Finset S} [Subsingleton ↥B] (hB : Nonempty ↥B)
    (Q : Values (k:=k) (S:=S)) (hm : monotoneMaps Q (fun _ => True))
    (hu : Q B (unit ↥B) = 0) (T : Tensor (k:=k) ↥B)
    (hT : T.2 ≠ 0) : Q B T = 0 := by
  apply le_antisymm
  · have h := hm B (unit ↥B) T.1 (columnMap T) (by intros; trivial)
    rwa [column_exact hB,hu] at h
  · obtain ⟨a,ha⟩ : ∃ a, T.2 a ≠ 0 := by
      by_contra! hh
      exact hT (funext hh)
    let U := scale (unit (k:=k) ↥B) (T.2 a)
    have hp := hm B T (fun _ => 1) (pickMap T a) (by intros; trivial)
    rw [pick_exact] at hp
    have hinv : applyMaps B U (fun _ => 1)
        (columnMap (scale (unit ↥B) (T.2 a)⁻¹)) = unit ↥B := by
      obtain ⟨x⟩ := hB
      unfold applyMaps U scale unit
      congr 1
      funext b
      rw [Finset.sum_eq_single (fun _ => (0 : Fin 1))]
      · have hall : (Finset.univ : Finset ↥B) = {x} := by
          ext y
          simp [Subsingleton.elim y x]
        simp [hall,columnMap,scale,unit,ha]
      · intro a' ha' hne
        exact (hne (Subsingleton.elim _ _)).elim
      · simp
    have h := hm B U (fun _ => 1) (columnMap (scale (unit ↥B) (T.2 a)⁻¹)) (by intros; trivial)
    rw [hinv,hu] at h
    exact h.trans hp

def maxNorm {I : Type v} [Fintype I] (T : Tensor (k:=k) I) (v : AbsoluteValue k ℝ) : NNReal :=
  Finset.univ.sup (fun a : ∀ i, Fin (T.1 i) => Real.toNNReal (v (T.2 a)))

theorem maxNorm_le {I : Type v} [Fintype I] (T : Tensor (k:=k) I) (v : AbsoluteValue k ℝ)
    (a : ∀ i, Fin (T.1 i)) : v (T.2 a) ≤ (maxNorm T v : ℝ) := by
  have h := Finset.le_sup (f := fun a : ∀ i, Fin (T.1 i) => Real.toNNReal (v (T.2 a))) (Finset.mem_univ a)
  have h' : ((Real.toNNReal (v (T.2 a)) : NNReal) : ℝ) ≤ (maxNorm T v : ℝ) := h
  simpa [Real.coe_toNNReal, v.nonneg] using h'

theorem maxNorm_exists {I : Type v} [Fintype I] (T : Tensor (k:=k) I) (v : AbsoluteValue k ℝ)
    (hT : T.2 ≠ 0) : ∃ a, T.2 a ≠ 0 ∧ (maxNorm T v : ℝ) = v (T.2 a) := by
  obtain ⟨b,hb⟩ : ∃ b, T.2 b ≠ 0 := by
    by_contra! hh
    exact hT (funext hh)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (∀ i, Fin (T.1 i)))
    ⟨b,Finset.mem_univ b⟩ (fun a => Real.toNNReal (v (T.2 a)))
  have he : (maxNorm T v : ℝ) = v (T.2 a) := by
    change ((Finset.univ.sup (fun a : ∀ i, Fin (T.1 i) => Real.toNNReal (v (T.2 a))) : NNReal) : ℝ) = _
    rw [ha,Real.coe_toNNReal _ (v.nonneg _)]
  have hv : 0 < v (T.2 b) := v.pos hb
  refine ⟨a,?_,he⟩
  intro h
  rw [h,map_zero] at he
  linarith [maxNorm_le T v b]

theorem local_singleton {B : Finset S} [Subsingleton ↥B] (hB : Nonempty ↥B)
    (v : AbsoluteValue k ℝ) (lam : ℝ)
    (Q : Values (k:=k) (S:=S)) (hm : monotoneMaps Q (fun c => v c ≤ 1))
    (hu : Q B (unit ↥B) = 0)
    (hs : ∀ (B : Finset S) (T : Tensor (k:=k) ↥B) (c : k), c ≠ 0 →
      Q B (scale T c) = Q B T + ((lam * Real.log (v c)) : EReal))
    (T : Tensor (k:=k) ↥B) (hT : T.2 ≠ 0) :
    Q B T = ((lam * Real.log (maxNorm T v : ℝ)) : EReal) := by
  obtain ⟨a,ha,he⟩ := maxNorm_exists T v hT
  let c := T.2 a
  let U := scale T c⁻¹
  have hUa : U.2 a = 1 := inv_mul_cancel₀ ha
  have hbound (b : ∀ x, Fin (U.1 x)) : v (U.2 b) ≤ 1 := by
    change v (c⁻¹ * T.2 b) ≤ 1
    rw [map_mul,map_inv₀]
    have hc : 0 < v c := v.pos ha
    rw [inv_mul_le_iff₀ hc]
    simpa [c,← he] using maxNorm_le T v b
  have hz : Q B U = 0 := by
    apply le_antisymm
    · have h := hm B (unit ↥B) U.1 (columnMap U)
        (fun x j i => hbound (tupleAt U x j))
      rwa [column_exact hB,hu] at h
    · have h := hm B U (fun _ => 1) (pickMap U a) (by
        intro x j i
        simp only [pickMap]
        split <;> simp)
      rw [pick_exact U (show ∀ x, Fin (U.1 x) from a),hUa] at h
      have hunit : scale (unit (k:=k) ↥B) (1 : k) = unit ↥B := by simp [scale,unit]
      rwa [hunit,hu] at h
  have hback : scale U c = T := by
    simp only [U,scale]
    congr 1
    funext b
    rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  calc
    Q B T = Q B (scale U c) := congrArg (Q B) hback.symm
    _ = _ := by rw [hs B U c ha,hz,zero_add,he]

theorem group_norm (n : ℕ) (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (B : Finset S) (hp : ∀ i, p i ∈ B) (v : AbsoluteValue k ℝ) :
    maxNorm (SIMBase.grouped S n T p B hp) v = maxNorm T v := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    change Real.toNNReal (v (T.2 (SIMTransferA.decode T hp a))) ≤ _
    exact Real.toNNReal_le_iff_le_coe.mpr (maxNorm_le T v (SIMTransferA.decode T hp a))
  · apply Finset.sup_le
    intro a ha
    rw [← SIMTransferA.decode_encode T hp a]
    change Real.toNNReal (v ((SIMBase.grouped S n T p B hp).2 (SIMTransferA.encode T hp a))) ≤ _
    exact Real.toNNReal_le_iff_le_coe.mpr (maxNorm_le (SIMBase.grouped S n T p B hp) v (SIMTransferA.encode T hp a))

def emptyScalar (c : k) : Tensor (k:=k) ↥(∅ : Finset S) :=
  ⟨fun _ => 1, fun _ => c⟩

theorem empty_eq_scalar (T : Tensor (k:=k) ↥(∅ : Finset S)) :
    T = emptyScalar (T.2 (fun x => (Finset.notMem_empty x.val x.property).elim)) := by
  cases T with
  | mk d f =>
    have hd : d = fun _ => 1 := by
      funext x
      exact (Finset.notMem_empty x.val x.property).elim
    subst d
    unfold emptyScalar
    congr 1
    funext a
    congr 1
    exact Subsingleton.elim _ _

theorem emptyScalar_scale (c : k) :
    emptyScalar (S:=S) c = scale (unit ↥(∅ : Finset S)) c := by
  simp [emptyScalar,scale,unit]

theorem local_empty_scalar (v : AbsoluteValue k ℝ) (lam : ℝ)
    (Q : Values (k:=k) (S:=S)) (hu : Q ∅ (unit ↥(∅ : Finset S)) = 0)
    (hs : ∀ (B : Finset S) (T : Tensor (k:=k) ↥B) (c : k), c ≠ 0 →
      Q B (scale T c) = Q B T + ((lam * Real.log (v c)) : EReal)) (c : k) (hc : c ≠ 0) :
    Q ∅ (emptyScalar c) = ((lam * Real.log (v c)) : EReal) := by
  rw [emptyScalar_scale,hs _ _ _ hc,hu,zero_add]

theorem local_empty_fold {m : ℕ} (hm : 0 < m) (v : AbsoluteValue k ℝ) (lam : ℝ) (hl : 0 < lam)
    (hv : ∀ a b : k, v (a+b) ≤ max (v a) (v b))
    (Q : Values (k:=k) (S:=S))
    (hu : Q ∅ (unit ↥(∅ : Finset S)) = 0)
    (hz : ∀ T : Tensor (k:=k) ↥(∅ : Finset S), T.2 = 0 → Q ∅ T = ⊥)
    (hs : ∀ (B : Finset S) (T : Tensor (k:=k) ↥B) (c : k), c ≠ 0 →
      Q B (scale T c) = Q B T + ((lam * Real.log (v c)) : EReal))
    (c : Fin m → k) :
    Q ∅ (emptyScalar (∑ j, c j)) ≤ Finset.univ.sup (fun j => Q ∅ (emptyScalar (c j))) := by
  by_cases hh : ∑ j, c j = 0
  · rw [hh,hz _ (by rfl)]
    exact bot_le
  · let M := Finset.univ.sup (fun j => Real.toNNReal (v (c j)))
    have aux (s : Finset (Fin m)) : v (∑ j ∈ s, c j) ≤ (M : ℝ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        apply (hv _ _).trans
        apply max_le
        · have h := Finset.le_sup (f := fun j => Real.toNNReal (v (c j))) (Finset.mem_univ j)
          have h' : ((Real.toNNReal (v (c j)) : NNReal) : ℝ) ≤ (M : ℝ) := h
          simpa [Real.coe_toNNReal, v.nonneg] using h'
        · exact ih
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0,hm⟩⟩) (fun j => Real.toNNReal (v (c j)))
    have hM : (M : ℝ) = v (c j) := by
      change ((Finset.univ.sup (fun j : Fin m => Real.toNNReal (v (c j))) : NNReal) : ℝ) = _
      rw [hj,Real.coe_toNNReal _ (v.nonneg _)]
    have hb := aux Finset.univ
    rw [hM] at hb
    have hpos := v.pos hh
    have hj0 : c j ≠ 0 := by
      intro h
      rw [h,map_zero] at hb
      linarith
    apply le_trans _ (Finset.le_sup (Finset.mem_univ j))
    rw [local_empty_scalar v lam Q hu hs _ hh,local_empty_scalar v lam Q hu hs _ hj0]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hpos hb) hl.le)

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def placed {S : Type v} (Q : Values (k:=k) (S:=S)) (n : Nat)
    (T : Tensor (k:=k) (Fin n)) (p : Fin n → S) : EReal :=
  let B := Finset.image p (Finset.univ : Finset (Fin n))
  Q B (SIMBase.grouped S n T p B (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))

theorem group_empty_scalar (T : Tensor (k:=k) (Fin 0)) (p : Fin 0 → S)
    (hp : ∀ i, p i ∈ (∅ : Finset S)) :
    SIMBase.grouped S 0 T p ∅ hp =
      emptyScalar (T.2 (fun i => Fin.elim0 i)) := by
  rw [empty_eq_scalar (SIMBase.grouped S 0 T p ∅ hp)]
  congr 1
  apply congrArg T.2
  exact Subsingleton.elim _ _

theorem placed_zero (Q : Values (k:=k) (S:=S)) (T : Tensor (k:=k) (Fin 0)) (p : Fin 0 → S) :
    placed Q 0 T p = Q ∅ (emptyScalar (T.2 (fun i => Fin.elim0 i))) := by
  have aux (B : Finset S) (hp : ∀ i, p i ∈ B) (hb : B = ∅) :
      Q B (SIMBase.grouped S 0 T p B hp) = Q ∅ (emptyScalar (T.2 (fun i => Fin.elim0 i))) := by
    subst B
    exact congrArg (Q ∅) (group_empty_scalar T p hp)
  exact aux _ _ (by simp)

theorem geometric_empty_scalar (Q : Values (k:=k) (S:=Plane))
    (hf : ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B), T.2 ≠ 0 → ∃ r : ℝ, Q B T = (r : EReal))
    (hs : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n → Plane) (c : ℝ), 0 < c →
      placed Q n T (fun i => c • p i) = (c : EReal) * placed Q n T p)
    (a : k) (ha : a ≠ 0) : Q ∅ (emptyScalar a) = 0 := by
  let T : Tensor (k:=k) (Fin 0) := ⟨fun _ => 1, fun _ => a⟩
  have h := hs 0 T (fun i => Fin.elim0 i) 2 (by norm_num)
  rw [placed_zero,placed_zero] at h
  obtain ⟨r,hr⟩ := hf ∅ (emptyScalar a) (by
    intro he
    exact ha (congrFun he (fun x => (Finset.notMem_empty x.val x.property).elim)))
  change Q ∅ (emptyScalar a) = (↑(2 : ℝ) : EReal) * Q ∅ (emptyScalar a) at h
  rw [hr,← EReal.coe_mul,EReal.coe_eq_coe_iff] at h
  rw [hr]
  have : r = 0 := by linarith
  simp [this]

theorem geometric_empty_fold {m : ℕ} (hm : 0 < m)
    (Q : Values (k:=k) (S:=Plane))
    (hf : ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B), T.2 ≠ 0 → ∃ r : ℝ, Q B T = (r : EReal))
    (hz : ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B), T.2 = 0 → Q B T = ⊥)
    (hs : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n → Plane) (c : ℝ), 0 < c →
      placed Q n T (fun i => c • p i) = (c : EReal) * placed Q n T p)
    (c : Fin m → k) :
    Q ∅ (emptyScalar (∑ j, c j)) ≤ Finset.univ.sup (fun j => Q ∅ (emptyScalar (c j))) := by
  by_cases hh : ∑ j, c j = 0
  · rw [hh,hz _ _ (by rfl)]
    exact bot_le
  · have hex : ∃ j, c j ≠ 0 := by
      by_contra! h
      exact hh (by simp [h])
    obtain ⟨j,hj⟩ := hex
    apply le_trans _ (Finset.le_sup (Finset.mem_univ j))
    rw [geometric_empty_scalar Q hf hs _ hh, geometric_empty_scalar Q hf hs _ hj]

theorem constant_support_subsingleton (n : ℕ) (x : S) :
    Subsingleton ↥(Finset.image (fun _ : Fin n => x) Finset.univ) := by
  constructor
  intro a b
  apply Subtype.ext
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a.property
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp b.property
  exact hi.symm.trans hj

theorem geometric_coincidence (Q : Values (k:=k) (S:=Plane))
    (hm : monotoneMaps Q (fun _ => True))
    (hu : ∀ B, Q B (unit ↥B) = 0)
    (hf : ∀ (B : Finset Plane) (T : Tensor (k:=k) ↥B), T.2 ≠ 0 → ∃ r : ℝ, Q B T = (r : EReal))
    (hs : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n → Plane) (c : ℝ), 0 < c →
      placed Q n T (fun i => c • p i) = (c : EReal) * placed Q n T p)
    (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (x : Plane) :
    placed Q n T (fun _ => x) = 0 := by
  cases n with
  | zero =>
    rw [placed_zero]
    apply geometric_empty_scalar Q hf hs
    intro h
    apply hT
    funext a
    have he : a = fun i => Fin.elim0 i := Subsingleton.elim _ _
    rw [he]
    exact h
  | succ n =>
    letI : DecidableEq Plane := Classical.decEq Plane
    let B := Finset.image (fun _ : Fin (n+1) => x) Finset.univ
    let hp : ∀ i : Fin (n+1), x ∈ B := fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
    letI : Subsingleton ↥B := by
      change Subsingleton ↥(Finset.image (fun _ : Fin (n+1) => x) Finset.univ)
      exact constant_support_subsingleton (n+1) x
    change Q B (SIMBase.grouped Plane (n+1) T (fun _ => x) B hp) = 0
    exact geometric_singleton ⟨⟨x,hp 0⟩⟩ Q hm (hu B) _ (SIMGrouping.grouped_nonzero T hT _ _ _)

theorem local_coincidence (v : AbsoluteValue k ℝ) (lam : ℝ)
    (Q : Values (k:=k) (S:=S)) (hm : monotoneMaps Q (fun c => v c ≤ 1))
    (hu : ∀ B, Q B (unit ↥B) = 0)
    (hs : ∀ (B : Finset S) (T : Tensor (k:=k) ↥B) (c : k), c ≠ 0 →
      Q B (scale T c) = Q B T + ((lam * Real.log (v c)) : EReal))
    (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (x : S) :
    placed Q n T (fun _ => x) = ((lam * Real.log (maxNorm T v : ℝ)) : EReal) := by
  cases n with
  | zero =>
    rw [placed_zero]
    obtain ⟨a,ha,he⟩ := maxNorm_exists T v hT
    have h : a = fun i => Fin.elim0 i := Subsingleton.elim _ _
    rw [← h,he, local_empty_scalar v lam Q (hu ∅) hs _ ha]
  | succ n =>
    let B := Finset.image (fun _ : Fin (n+1) => x) Finset.univ
    let hp : ∀ i : Fin (n+1), x ∈ B := fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
    letI : Subsingleton ↥B := by
      change Subsingleton ↥(Finset.image (fun _ : Fin (n+1) => x) Finset.univ)
      exact constant_support_subsingleton (n+1) x
    change Q B (SIMBase.grouped S (n+1) T (fun _ => x) B hp) = _
    rw [local_singleton ⟨⟨x,hp 0⟩⟩ v lam Q hm (hu B) hs _ (SIMGrouping.grouped_nonzero T hT _ _ _),
      group_norm]

end TMFCoinc
namespace TMFCoinc
open SpectralWidthBase Classical
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I

def emptyTuple (d : ↥(∅ : Finset S) → Nat) : ∀ i, Fin (d i) :=
  fun i => (Finset.notMem_empty i.val i.property).elim

theorem empty_pad {m : Nat} (T : Fin m → Tensor (k:=k) ↥(∅ : Finset S))
    (d : ↥(∅ : Finset S) → Nat)
    (e : (j : Fin m) → (x : ↥(∅ : Finset S)) → Fin ((T j).1 x) ↪ Fin (d x)) :
    (⟨d, fun b => ∑ j : Fin m, ∑ a : (x : ↥(∅ : Finset S)) → Fin ((T j).1 x),
      if ∀ x, e j x (a x) = b x then (T j).2 a else 0⟩ : Tensor (k:=k) ↥(∅ : Finset S)) =
      emptyScalar (∑ j, (T j).2 (emptyTuple (T j).1)) := by
  rw [empty_eq_scalar ⟨d, _⟩]
  congr 1
  change (∑ j : Fin m, ∑ a : ∀ x : ↥(∅ : Finset S), Fin ((T j).1 x),
    if ∀ x, e j x (a x) = emptyTuple d x then (T j).2 a else 0) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (emptyTuple (T j).1)]
  · split
    · rfl
    · rename_i h
      exact (h (fun x => (Finset.notMem_empty x.val x.property).elim)).elim
  · intro a ha hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro hh
    exact (hh (Finset.mem_univ _)).elim
end TMFCoinc

end
end
end
noncomputable section
open scoped BigOperators ENNReal
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
namespace TMFAdapters
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
def applyWith (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k)
    (f : Fintype ((x : ↥B) → Fin (T.1 x))) : Tensor (k:=k) ↥B :=
  ⟨d,fun b => (@Finset.univ _ f).sum (fun a => T.2 a * ∏ x, M x (b x) (a x))⟩
theorem apply_eq (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k)
    (f : Fintype ((x : ↥B) → Fin (T.1 x))) :
    applyWith B T d M f = TMFMove.applyMaps B T d M := by
  unfold applyWith TMFMove.applyMaps
  congr!
theorem apply_eq_coinc (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k)
    (f : Fintype ((x : ↥B) → Fin (T.1 x))) :
    applyWith B T d M f = TMFCoinc.applyMaps B T d M := by
  unfold applyWith TMFCoinc.applyMaps
  congr!
theorem apply_eq_fold (B : Finset S) (T : Tensor (k:=k) ↥B) (d : ↥B → Nat)
    (M : (x : ↥B) → Matrix (Fin (d x)) (Fin (T.1 x)) k)
    (f : Fintype ((x : ↥B) → Fin (T.1 x))) :
    applyWith B T d M f = TMFFold.applyMaps T d M := by
  unfold applyWith TMFFold.applyMaps
  congr!
def groupWith {n : Nat} (T : Tensor (k:=k) (Fin n)) (p : Fin n → S)
    (B : Finset S) (h : ∀ i, p i ∈ B)
    (f : (x : ↥B) → Fintype ((i : {i : Fin n // p i = x.val}) → Fin (T.1 i.val))) :
    Tensor (k:=k) ↥B :=
  ⟨fun x => @Fintype.card _ (f x), fun a =>
    T.2 (fun i => (@Fintype.equivFin _ (f ⟨p i,h i⟩)).symm (a ⟨p i,h i⟩) ⟨i,rfl⟩)⟩
def defaultFamily {n : Nat} (T : Tensor (k:=k) (Fin n)) (p : Fin n → S)
    (B : Finset S) (x : ↥B) : Fintype ((i : {i : Fin n // p i = x.val}) → Fin (T.1 i.val)) :=
  inferInstanceAs (Fintype ((i : {i : Fin n // p i = x.val}) → Fin (T.1 i.val)))
theorem group_eq {n : Nat} (T : Tensor (k:=k) (Fin n)) (p : Fin n → S)
    (B : Finset S) (h : ∀ i, p i ∈ B)
    (f : (x : ↥B) → Fintype ((i : {i : Fin n // p i = x.val}) → Fin (T.1 i.val))) :
    groupWith T p B h f = SIMBase.grouped S n T p B h := by
  have hf : f = defaultFamily T p B := Subsingleton.elim _ _
  rw [hf]
  rfl
end TMFAdapters
namespace TMFDiag
open Classical MeasureTheory Real
noncomputable section
variable {k : Type*} [Field k]
def extendWith (dec : DecidableEq Plane) (B C : Finset Plane) (h : B ⊆ C)
    (T : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥C :=
  let d (x : ↥C) := @dite Nat (x.val ∈ B)
    (@Finset.decidableMem Plane dec x.val B) (fun hx => T.1 ⟨x.val,hx⟩) (fun _ => 1)
  ⟨d, fun a => T.2 (fun x => Fin.cast (dite_eq_left x.property) (a ⟨x.val,h x.property⟩))⟩

theorem extendWith_eq (dec : DecidableEq Plane) (B C : Finset Plane) (h : B ⊆ C)
    (T : Tensor (k:=k) ↥B) :
    extendWith dec B C h T = extend B C h T := by
  apply SIMQuotientSpace.tensor_ext
  case hd =>
    intro i
    by_cases hi : i.val ∈ B <;> simp [extendWith,extend,hi]
  case hv =>
    intro a
    apply congrArg T.2
    funext x
    apply Fin.ext
    rfl

def widthWith (B : Finset Plane) (dec : Decidable B.Nonempty) : ℝ :=
  @dite ℝ B.Nonempty dec
    (fun h => (1 / 2 : ℝ) * intervalIntegral
      (fun θ : ℝ => B.sup' h (fun x => Real.cos θ * x 0 + Real.sin θ * x 1))
      0 (2 * Real.pi) MeasureTheory.MeasureSpace.volume) (fun _ => 0)

theorem widthWith_eq (B : Finset Plane) (dec : Decidable B.Nonempty) :
    widthWith B dec = width B := by
  by_cases h : B.Nonempty <;> simp [widthWith,width,h]


theorem diagonal_literal (I : Type*) (r : ℕ) :
    (⟨fun _ => r, fun a => @ite k (∀ i j : I, a i = a j) (Classical.propDecidable _) 1 0⟩ :
      Tensor (k:=k) I) = diagonal I r := by
  rfl

def pairWith (d : DecidableEq Plane) (x y : Plane) : Finset Plane :=
  letI : DecidableEq Plane := d
  {x,y}

theorem pair_dec (d d' : DecidableEq Plane) (x y : Plane) :
    pairWith d x y = pairWith d' x y := by
  rw [Subsingleton.elim d d']

end
end TMFDiag
set_option backward.isDefEq.respectTransparency false
namespace TMFMain
theorem decEq_normal (I : Type*) [d : DecidableEq I] : Classical.decEq I = d := Subsingleton.elim _ _
theorem dec_normal (P : Prop) [d : Decidable P] : Classical.propDecidable P = d := Subsingleton.elim _ _
theorem common : ∀ (k : Type*) [_root_.Field k],
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  let width (B : _root_.Finset Plane) : _root_.Real :=
    if h : B.Nonempty then
      (1 / 2 : _root_.Real) * _root_.intervalIntegral
        (fun θ : _root_.Real => B.sup' h (fun x =>
          _root_.Real.cos θ * x 0 + _root_.Real.sin θ * x 1))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let Tensor (I : Type _) := Σ d : I → _root_.Nat, ((i : I) → _root_.Fin (d i)) → k
  let Values := (B : _root_.Finset Plane) → Tensor ↥B → _root_.EReal
  let unit (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let diagonal (I : Type _) (r : _root_.Nat) : Tensor I :=
    ⟨fun _ => r, fun a =>
      @_root_.ite k (∀ i j : I, a i = a j) (_root_.Classical.propDecidable _) 1 0⟩
  let inside (B C : _root_.Finset Plane) (h : B ⊆ C) : ↥B → ↥C :=
    fun x => ⟨x.val, h x.property⟩
  let extend (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B) : Tensor ↥C :=
    let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val, hx⟩ else 1
    ⟨d, fun a => T.2 (fun x =>
      _root_.Fin.cast (_root_.dite_eq_left x.property) (a (inside B C h x)))⟩
  let tensorProduct (I : Type _) (T U : Tensor I) : Tensor I :=
    ⟨fun i => T.1 i * U.1 i, fun a =>
      T.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).1) *
      U.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).2)⟩
  let directSum (B : _root_.Finset Plane) (T U : Tensor ↥B) : Tensor ↥B :=
    ⟨fun i => T.1 i + U.1 i, fun a =>
      if h : ∀ i : ↥B, (a i).val < T.1 i then
        T.2 (fun i => _root_.Fin.castLT (a i) (h i))
      else if h : ∀ i : ↥B, T.1 i ≤ (a i).val then
        U.2 (fun i => _root_.Fin.subNat (T.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (a i)) (h i))
      else 0⟩
  let coord (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (x : Plane) :=
    (i : {i : _root_.Fin n // p i = x}) → _root_.Fin (T.1 i.val)
  let group (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (B : _root_.Finset Plane) (h : ∀ i, p i ∈ B) :
      Tensor ↥B :=
    letI (x : ↥B) : _root_.Fintype (coord n T p x.val) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = x.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun x => _root_.Fintype.card (coord n T p x.val), fun a =>
      T.2 (fun i => (_root_.Fintype.equivFin (coord n T p (p i))).symm
        (a ⟨p i, h i⟩) ⟨i, _root_.rfl⟩)⟩
  let placed (Q : Values) (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) : _root_.EReal :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    Q B (group n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let applyMaps (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k) :
      Tensor ↥B :=
    ⟨d, fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥B) → _root_.Fin (T.1 x) =>
      T.2 a * _root_.Finset.prod _root_.Finset.univ (fun x => M x (b x) (a x)))⟩
  let monotoneMaps (Q : Values) (allowed : k → Prop) : Prop :=
    ∀ (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
  let rules (Q : Values) : Prop :=
    Q ∅ (unit ↥(∅ : _root_.Finset Plane)) = 0 ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor ↥B),
      (T.2 = 0 → Q B T = ⊥) ∧ (T.2 ≠ 0 → ∃ a : _root_.Real, Q B T = (a : _root_.EReal))) ∧
    (∀ (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B),
      Q C (extend B C h T) = Q B T) ∧
    (∀ (B C : _root_.Finset Plane) (T : Tensor ↥B) (U : Tensor ↥C),
      Q (B ∪ C) (tensorProduct ↥(B ∪ C)
        (extend B (B ∪ C) _root_.Finset.subset_union_left T)
        (extend C (B ∪ C) _root_.Finset.subset_union_right U)) = Q B T + Q C U) ∧
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ T U : Tensor ↥B,
      let w := width B
      (0 < w → _root_.EReal.exp (Q B (directSum B T U) / (w : _root_.EReal)) =
        _root_.EReal.exp (Q B T / (w : _root_.EReal)) +
          _root_.EReal.exp (Q B U / (w : _root_.EReal))) ∧
      (w = 0 → Q B (directSum B T U) = _root_.Max.max (Q B T) (Q B U)))
  let placeUnion (m : _root_.Nat) (B : _root_.Fin m → _root_.Finset Plane) :=
    _root_.Finset.biUnion _root_.Finset.univ B
  let onUnion (m : _root_.Nat) (B : _root_.Fin m → _root_.Finset Plane)
      (T : (j : _root_.Fin m) → Tensor ↥(B j)) (j : _root_.Fin m) :
      Tensor ↥(placeUnion m B) :=
    extend (B j) (placeUnion m B)
      (fun _ hx => _root_.Finset.mem_biUnion.mpr ⟨j, _root_.Finset.mem_univ j, hx⟩) (T j)
  let pad (C : _root_.Finset Plane) (T : Tensor ↥C) (d : ↥C → _root_.Nat)
      (e : (x : ↥C) → _root_.Fin (T.1 x) ↪ _root_.Fin (d x)) :
      ((x : ↥C) → _root_.Fin (d x)) → k :=
    fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥C) → _root_.Fin (T.1 x) =>
      if ∀ x, e x (a x) = b x then T.2 a else 0)
  let conclusions (Q : Values) : Prop :=
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ r : _root_.Nat, 1 ≤ r →
      Q B (diagonal ↥B r) = ((width B * _root_.Real.log (r : _root_.Real)) : _root_.EReal)) ∧
    (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 →
      ∀ p q : _root_.Fin n → Plane,
      _root_.abs ((placed Q n T p).toReal - (placed Q n T q).toReal) ≤
        _root_.Finset.sum _root_.Finset.univ (fun i : _root_.Fin n =>
          _root_.Dist.dist (p i) (q i) * _root_.Real.log (T.1 i : _root_.Real))) ∧
    (∀ (m : _root_.Nat), 0 < m →
        ∀ (B : _root_.Fin m → _root_.Finset Plane) (T : (j : _root_.Fin m) → Tensor ↥(B j)),
      let C := placeUnion m B
      ∀ (d : ↥C → _root_.Nat)
        (e : (j : _root_.Fin m) → (x : ↥C) → _root_.Fin ((onUnion m B T j).1 x) ↪ _root_.Fin (d x)),
      let w := width C
      let sumValue := Q C ⟨d, fun b =>
        _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin m => pad C (onUnion m B T j) d (e j) b)⟩
      let maxValue := _root_.Finset.sup (_root_.Finset.univ : _root_.Finset (_root_.Fin m))
        (fun j => Q (B j) (T j))
      (0 < w →
        let soft := (w : _root_.EReal) * _root_.ENNReal.log
          (_root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin m =>
            _root_.EReal.exp (Q (B j) (T j) / (w : _root_.EReal))))
        sumValue ≤ soft ∧ soft ≤ maxValue +
          ((w * _root_.Real.log (m : _root_.Real)) : _root_.EReal)) ∧
      (w = 0 → sumValue ≤ maxValue))
  ∀ Q : Values, rules Q → ∀ allowed : k → Prop, allowed 0 → allowed 1 →
     monotoneMaps Q allowed → conclusions Q := by
  intro k hk
  dsimp only
  intro Q hr allowed h0 h1 hm
  letI : ∀ I : Type, DecidableEq I := Classical.decEq
  have hExtD : ∀ B C (h : B ⊆ C) T, Q C (TMFDiag.extend B C h T) = Q B T := by
    intro B C h T
    have hh := hr.2.2.1 B C h T
    change Q C (TMFDiag.extendWith (Classical.decEq _) B C h T) = Q B T at hh
    rw [TMFDiag.extendWith_eq] at hh
    exact hh
  have hdiag := TMFDiag.diag_value Q hr.1 (fun B T => (hr.2.1 B T).2) hExtD
    (by intro B hB T U
        have hh := hr.2.2.2.2 B hB T U
        convert hh using 1 <;> unfold TMFDiag.width TMFDiag.directSum <;> congr!)
  have he : TMFMove.extRule Q := by
    intro B C h T
    rw [← TMFMove.literal_include B C h T]
    exact hr.2.2.1 B C h T
  have hp : TMFMove.prodRule Q := by
    intro B C T U
    rw [← TMFMove.literal_include, ← TMFMove.literal_include]
    exact hr.2.2.2.1 B C T U
  have hf : TMFMove.finiteRule Q := fun B T => (hr.2.1 B T).2
  have hmM : TMFMove.mono Q allowed := by
    intro B T d M hM
    have hh := hm B T d M hM
    change Q B (TMFAdapters.applyWith B T d M _) ≤ Q B T at hh
    rw [TMFAdapters.apply_eq] at hh
    exact hh
  refine ⟨?_, ?_, ?_⟩
  · intro B hB r hr
    change Q B (TMFDiag.diagonal ↥B r) = ((TMFDiag.widthWith B _) : EReal) * _
    rw [TMFDiag.widthWith_eq, ← EReal.coe_mul]
    exact hdiag B hB r hr
  · have hwire : ∀ x y : TMFDiag.Plane, ∀ r : Nat, 0 < r →
        Q (SIMBase.pair _ x y) (SIMBase.diagonal (k:=k) ↥(SIMBase.pair _ x y) r) =
          ((dist x y * Real.log (r : ℝ)) : EReal) := by
      intro x y r h
      have hd := hdiag (SIMBase.pair _ x y) (by simp [SIMBase.pair]) r h
      have hW : TMFDiag.width (SIMBase.pair TMFDiag.Plane x y) = dist x y := by
        have hh := TMFDiag.width_pair x y
        unfold SIMBase.pair
        convert hh using 2 <;> congr!
      rw [hW] at hd
      simpa only [TMFDiag.diagonal,SIMBase.diagonal,EReal.coe_mul] using hd
    intro n T hT p q
    change |(Q _ (TMFAdapters.groupWith T p _ _ _)).toReal -
      (Q _ (TMFAdapters.groupWith T q _ _ _)).toReal| ≤ _
    rw [TMFAdapters.group_eq,TMFAdapters.group_eq]
    exact TMFMove.motion Q allowed h0 h1 hmM he hp hf hwire n T hT p q
  · intro m hmp B T
    intro d e
    let C := Finset.biUnion Finset.univ B
    let U : Fin m → TMFFold.Tensor (k:=k) ↥C := fun j =>
      TMFMove.literalExtend (B j) C
        (fun _ hx => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hx⟩) (T j)
    have horig (j : Fin m) : Q C (U j) = Q (B j) (T j) := by
      unfold U
      rw [TMFMove.literal_include]
      exact he _ _ _ _
    have hmf (D : Finset TMFDiag.Plane) : TMFFold.MonotoneMaps (Q D) allowed := by
      intro T d M hM
      have hh := hm D T d M hM
      change Q D (TMFAdapters.applyWith D T d M _) ≤ Q D T at hh
      rw [TMFAdapters.apply_eq_fold] at hh
      exact hh
    by_cases hc : C.Nonempty
    · letI : Nonempty ↥C := ⟨⟨hc.choose,hc.choose_spec⟩⟩
      have hds : ∀ V W : TMFFold.Tensor (k:=k) ↥C,
          (0 < TMFDiag.width C → EReal.exp (Q C (TMFFold.directSum V W)/(TMFDiag.width C:EReal)) =
          EReal.exp (Q C V/(TMFDiag.width C:EReal))+EReal.exp (Q C W/(TMFDiag.width C:EReal))) ∧
          (TMFDiag.width C=0 → Q C (TMFFold.directSum V W)=max (Q C V) (Q C W)) := by
        intro V W
        have hh := hr.2.2.2.2 C hc V W
        convert hh using 1 <;> unfold TMFDiag.width TMFFold.directSum <;> congr!
      have hh := TMFFold.fold_union (Q C) allowed h0 h1 (hmf C) (TMFDiag.width C) hds m hmp U d e _ horig
      convert hh using 1 <;> unfold TMFDiag.width TMFFold.sumTensor TMFFold.pad U TMFMove.literalExtend <;> congr!
    · have hc0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      letI : IsEmpty ↥C := ⟨fun x => hc ⟨x.val,x.property⟩⟩
      have hw : TMFDiag.width C = 0 := by rw [hc0,TMFDiag.width_empty]
      change (0 < TMFDiag.widthWith C _ → _) ∧ (TMFDiag.widthWith C _ = 0 → _)
      rw [TMFDiag.widthWith_eq]
      refine ⟨fun h => (h.ne' hw).elim, fun _ => ?_⟩
      let D : Finset TMFDiag.Plane := {0}
      letI : Nonempty ↥D := ⟨⟨0,by simp [D]⟩⟩
      have hlift (V : TMFFold.Tensor (k:=k) ↥C) :
          Q C V = Q D ⟨fun _ => 1,fun _ => V.2 (fun i => isEmptyElim i)⟩ := by
        have hCD : C ⊆ D := by rw [hc0]; exact Finset.empty_subset _
        rw [← hr.2.2.1 C D hCD V]
        congr 1
        apply SIMQuotientSpace.tensor_ext
        case hd =>
          intro i
          change (if hi : i.val ∈ C then V.1 ⟨i.val,hi⟩ else 1) = 1
          simp [hc0]
        case hv =>
          intro a
          apply congrArg V.2
          exact Subsingleton.elim _ _
      have hds (V W : TMFFold.Tensor (k:=k) ↥D) :
          Q D (TMFFold.directSum V W) = max (Q D V) (Q D W) :=
        (hr.2.2.2.2 D (by simp [D]) V W).2 (TMFDiag.width_singleton 0)
      have hh := TMFFold.empty_fold (Q C) (Q D) allowed h0 h1 (hmf D) hds hlift m hmp U d e
      rw [show (fun j => Q C (U j)) = (fun j => Q (B j) (T j)) from funext horig] at hh
      convert hh using 1 <;> unfold TMFFold.sumTensor TMFFold.pad U TMFMove.literalExtend <;> congr!

end TMFMain

set_option maxHeartbeats 4000000


theorem TensorMoveFoldAndCoincidence : (
∀ (k : Type*) [_root_.Field k],
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  let width (B : _root_.Finset Plane) : _root_.Real :=
    if h : B.Nonempty then
      (1 / 2 : _root_.Real) * _root_.intervalIntegral
        (fun θ : _root_.Real => B.sup' h (fun x =>
          _root_.Real.cos θ * x 0 + _root_.Real.sin θ * x 1))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let Tensor (I : Type _) := Σ d : I → _root_.Nat, ((i : I) → _root_.Fin (d i)) → k
  let Values := (B : _root_.Finset Plane) → Tensor ↥B → _root_.EReal
  let unit (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let diagonal (I : Type _) (r : _root_.Nat) : Tensor I :=
    ⟨fun _ => r, fun a =>
      @_root_.ite k (∀ i j : I, a i = a j) (_root_.Classical.propDecidable _) 1 0⟩
  let inside (B C : _root_.Finset Plane) (h : B ⊆ C) : ↥B → ↥C :=
    fun x => ⟨x.val, h x.property⟩
  let extend (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B) : Tensor ↥C :=
    let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val, hx⟩ else 1
    ⟨d, fun a => T.2 (fun x =>
      _root_.Fin.cast (_root_.dite_eq_left x.property) (a (inside B C h x)))⟩
  let tensorProduct (I : Type _) (T U : Tensor I) : Tensor I :=
    ⟨fun i => T.1 i * U.1 i, fun a =>
      T.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).1) *
      U.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).2)⟩
  let directSum (B : _root_.Finset Plane) (T U : Tensor ↥B) : Tensor ↥B :=
    ⟨fun i => T.1 i + U.1 i, fun a =>
      if h : ∀ i : ↥B, (a i).val < T.1 i then
        T.2 (fun i => _root_.Fin.castLT (a i) (h i))
      else if h : ∀ i : ↥B, T.1 i ≤ (a i).val then
        U.2 (fun i => _root_.Fin.subNat (T.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (a i)) (h i))
      else 0⟩
  let coord (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (x : Plane) :=
    (i : {i : _root_.Fin n // p i = x}) → _root_.Fin (T.1 i.val)
  let group (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (B : _root_.Finset Plane) (h : ∀ i, p i ∈ B) :
      Tensor ↥B :=
    letI (x : ↥B) : _root_.Fintype (coord n T p x.val) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = x.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun x => _root_.Fintype.card (coord n T p x.val), fun a =>
      T.2 (fun i => (_root_.Fintype.equivFin (coord n T p (p i))).symm
        (a ⟨p i, h i⟩) ⟨i, _root_.rfl⟩)⟩
  let placed (Q : Values) (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) : _root_.EReal :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    Q B (group n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let applyMaps (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k) :
      Tensor ↥B :=
    ⟨d, fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥B) → _root_.Fin (T.1 x) =>
      T.2 a * _root_.Finset.prod _root_.Finset.univ (fun x => M x (b x) (a x)))⟩
  let monotoneMaps (Q : Values) (allowed : k → Prop) : Prop :=
    ∀ (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
  let rules (Q : Values) : Prop :=
    Q ∅ (unit ↥(∅ : _root_.Finset Plane)) = 0 ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor ↥B),
      (T.2 = 0 → Q B T = ⊥) ∧ (T.2 ≠ 0 → ∃ a : _root_.Real, Q B T = (a : _root_.EReal))) ∧
    (∀ (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B),
      Q C (extend B C h T) = Q B T) ∧
    (∀ (B C : _root_.Finset Plane) (T : Tensor ↥B) (U : Tensor ↥C),
      Q (B ∪ C) (tensorProduct ↥(B ∪ C)
        (extend B (B ∪ C) _root_.Finset.subset_union_left T)
        (extend C (B ∪ C) _root_.Finset.subset_union_right U)) = Q B T + Q C U) ∧
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ T U : Tensor ↥B,
      let w := width B
      (0 < w → _root_.EReal.exp (Q B (directSum B T U) / (w : _root_.EReal)) =
        _root_.EReal.exp (Q B T / (w : _root_.EReal)) +
          _root_.EReal.exp (Q B U / (w : _root_.EReal))) ∧
      (w = 0 → Q B (directSum B T U) = _root_.Max.max (Q B T) (Q B U)))
  let placeUnion (m : _root_.Nat) (B : _root_.Fin m → _root_.Finset Plane) :=
    _root_.Finset.biUnion _root_.Finset.univ B
  let onUnion (m : _root_.Nat) (B : _root_.Fin m → _root_.Finset Plane)
      (T : (j : _root_.Fin m) → Tensor ↥(B j)) (j : _root_.Fin m) :
      Tensor ↥(placeUnion m B) :=
    extend (B j) (placeUnion m B)
      (fun _ hx => _root_.Finset.mem_biUnion.mpr ⟨j, _root_.Finset.mem_univ j, hx⟩) (T j)
  let pad (C : _root_.Finset Plane) (T : Tensor ↥C) (d : ↥C → _root_.Nat)
      (e : (x : ↥C) → _root_.Fin (T.1 x) ↪ _root_.Fin (d x)) :
      ((x : ↥C) → _root_.Fin (d x)) → k :=
    fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥C) → _root_.Fin (T.1 x) =>
      if ∀ x, e x (a x) = b x then T.2 a else 0)
  let conclusions (Q : Values) : Prop :=
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ r : _root_.Nat, 1 ≤ r →
      Q B (diagonal ↥B r) = ((width B * _root_.Real.log (r : _root_.Real)) : _root_.EReal)) ∧
    (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 →
      ∀ p q : _root_.Fin n → Plane,
      _root_.abs ((placed Q n T p).toReal - (placed Q n T q).toReal) ≤
        _root_.Finset.sum _root_.Finset.univ (fun i : _root_.Fin n =>
          _root_.Dist.dist (p i) (q i) * _root_.Real.log (T.1 i : _root_.Real))) ∧
    (∀ (m : _root_.Nat), 0 < m →
        ∀ (B : _root_.Fin m → _root_.Finset Plane) (T : (j : _root_.Fin m) → Tensor ↥(B j)),
      let C := placeUnion m B
      ∀ (d : ↥C → _root_.Nat)
        (e : (j : _root_.Fin m) → (x : ↥C) → _root_.Fin ((onUnion m B T j).1 x) ↪ _root_.Fin (d x)),
      let w := width C
      let sumValue := Q C ⟨d, fun b =>
        _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin m => pad C (onUnion m B T j) d (e j) b)⟩
      let maxValue := _root_.Finset.sup (_root_.Finset.univ : _root_.Finset (_root_.Fin m))
        (fun j => Q (B j) (T j))
      (0 < w →
        let soft := (w : _root_.EReal) * _root_.ENNReal.log
          (_root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin m =>
            _root_.EReal.exp (Q (B j) (T j) / (w : _root_.EReal))))
        sumValue ≤ soft ∧ soft ≤ maxValue +
          ((w * _root_.Real.log (m : _root_.Real)) : _root_.EReal)) ∧
      (w = 0 → sumValue ≤ maxValue))
  (∀ Q : Values, rules Q → monotoneMaps Q (fun _ => _root_.True) →
    (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)) (p : _root_.Fin n → Plane)
        (c : _root_.Real), 0 < c →
      placed Q n T (fun i => c • p i) = (c : _root_.EReal) * placed Q n T p) →
    conclusions Q ∧
      ∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 → ∀ x : Plane,
        placed Q n T (fun _ => x) = 0) ∧
  (∀ [_root_.CharZero k] (p : _root_.Nat), _root_.Nat.Prime p →
    ∀ v : _root_.AbsoluteValue k _root_.Real,
    (∀ a b : k, v (a + b) ≤ _root_.Max.max (v a) (v b)) →
    (∀ q : _root_.Rat, v (q : k) = (_root_.padicNorm p q : _root_.Real)) →
    ∀ (lam : _root_.Real), 0 < lam → ∀ Q : Values, rules Q →
      monotoneMaps Q (fun c => v c ≤ 1) →
      (∀ (B : _root_.Finset Plane) (T : Tensor ↥B) (c : k), c ≠ 0 →
        Q B ⟨T.1, fun a => c * T.2 a⟩ =
          Q B T + ((lam * _root_.Real.log (v c)) : _root_.EReal)) →
      conclusions Q ∧
        ∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 → ∀ x : Plane,
          let A := (i : _root_.Fin n) → _root_.Fin (T.1 i)
          let norm : _root_.NNReal := _root_.Finset.sup (_root_.Finset.univ : _root_.Finset A)
            (fun a => _root_.Real.toNNReal (v (T.2 a)))
          placed Q n T (fun _ => x) = ((lam * _root_.Real.log (norm : _root_.Real)) : _root_.EReal))
) :=
(by
  intro k hk
  dsimp only
  letI : ∀ I : Type, DecidableEq I := Classical.decEq
  constructor
  · intro Q hr hm hs
    refine ⟨TMFMain.common k Q hr (fun _ => True) trivial trivial hm, ?_⟩
    have hmc : TMFCoinc.monotoneMaps Q (fun _ => True) := by
      intro B T d M hM
      have hh := hm B T d M hM
      change Q B (TMFAdapters.applyWith B T d M _) ≤ Q B T at hh
      rw [TMFAdapters.apply_eq_coinc] at hh
      exact hh
    have hsc : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n))
        (p : Fin n → TMFDiag.Plane) (c : ℝ), 0 < c →
        TMFCoinc.placed Q n T (fun i => c • p i) = (c:EReal)*TMFCoinc.placed Q n T p := by
      intro n T p c hc
      have hh := hs n T p c hc
      change Q _ (TMFAdapters.groupWith T (fun i => c • p i) _ _ _) =
        (c:EReal)*Q _ (TMFAdapters.groupWith T p _ _ _) at hh
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq] at hh
      exact hh
    intro n T hT x
    change Q _ (TMFAdapters.groupWith T (fun _ => x) _ _ _) = 0
    rw [TMFAdapters.group_eq]
    exact TMFCoinc.geometric_coincidence Q hmc
      (TMFCoinc.unit_value Q hr.1 (by intro B C h T; exact hr.2.2.1 B C h T))
      (fun B T => (hr.2.1 B T).2) hsc n T hT x
  · intro hc p hp v hv hrat lam hlam Q hr hm hs
    have h0 : v 0 ≤ 1 := by simp
    have h1 : v 1 ≤ 1 := by simp
    refine ⟨TMFMain.common k Q hr (fun c => v c ≤ 1) h0 h1 hm, ?_⟩
    have hmc : TMFCoinc.monotoneMaps Q (fun c => v c ≤ 1) := by
      intro B T d M hM
      have hh := hm B T d M hM
      change Q B (TMFAdapters.applyWith B T d M _) ≤ Q B T at hh
      rw [TMFAdapters.apply_eq_coinc] at hh
      exact hh
    intro n T hT x
    change Q _ (TMFAdapters.groupWith T (fun _ => x) _ _ _) = _
    rw [TMFAdapters.group_eq]
    have hh := TMFCoinc.local_coincidence v lam Q hmc
      (TMFCoinc.unit_value Q hr.1 (by intro B C h T; exact hr.2.2.1 B C h T)) hs n T hT x
    convert hh using 1 <;> (try simp only [TMFCoinc.placed,TMFCoinc.maxNorm]) <;> congr!)
