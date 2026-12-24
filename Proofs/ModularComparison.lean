import Proofs.Separation
import Proofs.StrictComparison

set_option maxHeartbeats 2000000

/- Lemma A.1 (mp:order), original https://hexagonmath.org/pdf/2612.02867v1#page=88, Sources/paper.tex pp.88–89 lines 6638–6755. Exact reviewed endpoint: actual dyadic approximation witnesses, arbitrary integral representative invariance, local restriction extension, transitivity, group/adjoin, rank lower obstruction, full direct-sum primitive/long-word block construction, compact modular spectrum and macro comparison followed by primitive residual construction to absorb copy factors. Four native helper roles A/B/C/D were completed and independently compiled, then integrated and replayed exact original theorem. No unproved dependencies or source weakening. Actual local supplier Proofs.Separation and Proofs.StrictComparison, including their checked earlier flattening/quotient support. Pinned Mathlib only as external supplier. Source has no Alphabeta numbered proof. Strategic inspiration only: actual author-cited OpenAI Arithmetic Tensor Geometry PDF, https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf Git blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e (Definition 5.1 and Lemma 5.2, increased-accuracy and grouped-map argument), actual author-cited Price/Defs.lean https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, FlexPrice/Price/soft explicit dependent layouts, Price/Movement.lean blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, move_leg_left/move_one, Price/Joint/Convex.lean blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa translation_le, pinned Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. These are consulted strategy references only; no OpenAI proof, code, axiom or assumption imported. No original-paper defect established. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace ModOrder
open SpectralCompact
noncomputable section
open Classical
abbrev Tensor (I : Type*) := SpectralCompact.Tensor Rat I
abbrev Coordinates {I : Type*} (d : I→Nat) := ∀ i, Fin (d i)
def applyMaps {I : Type*} [Fintype I] {source target : I→Nat}
    (entries : Coordinates source→Rat)
    (maps : ∀ i, Matrix (Fin (target i)) (Fin (source i)) Rat)
    (y : Coordinates target) :=
  ∑ x : Coordinates source, entries x * ∏ i : I, maps i (y i) (x i)
abbrev tensorPower {I : Type*} [DecidableEq I] (U : Tensor I) (n : Nat) : Tensor I :=
  Nat.rec (SpectralCompact.one : Tensor I) (fun _ power => SpectralCompact.tensorProduct power U) n
def copies {I : Type*} (r : Nat) (U : Tensor I) : Tensor I :=
  ⟨fun i => r * U.1 i, fun x =>
    let labels : ∀ i : I, Fin r × Fin (U.1 i) :=
      fun i => Equiv.symm finProdFinEquiv (x i)
    if ∀ i j : I, (labels i).1 = (labels j).1 then
      U.2 (fun i => (labels i).2)
    else 0⟩
def scale {I : Type*} (a : Rat) (U : Tensor I) : Tensor I :=
  ⟨U.1, fun x => a * U.2 x⟩
def integral {I : Type*} (U : Tensor I) : Prop :=
  ∀ x : Coordinates U.1, ∃ z : Int, U.2 x = (z : Rat)
def dyadicHeight (height : Nat) (q : Rat) : Prop :=
  (∃ d : Nat, Rat.den q = 2 ^ d) ∧ Rat.den q ≤ 2 ^ height ∧ |q| ≤ (2 : Rat) ^ height
def test {I : Type*} [Fintype I] [DecidableEq I] (X Y : Tensor I) : Prop :=
  ∀ (ε : Real), 0 < ε → ∀ c : Nat, 0 < c →
    ∃ C N : Nat, ∀ n : Nat, N ≤ n →
      let Xn := tensorPower X n
      ∃ r : Nat, (r : Real) ≤ Real.rpow 2 (ε * (n : Real)) ∧
        let supply := copies r (tensorPower Y n)
        ∃ A : ∀ i : I, Matrix (Fin (Xn.1 i)) (Fin (supply.1 i)) Rat,
          (∀ i row col, dyadicHeight (C * n) (A i row col)) ∧
          ∃ G L : Coordinates Xn.1 → Rat,
            (∀ x, ∃ z : Int, G x = (2 : Rat) ^ (c*n) * (z : Rat)) ∧
            (∀ x, |L x| ≤ ((2 : Rat) ^ (c*n))⁻¹) ∧
            (∀ x, Xn.2 x = applyMaps supply.2 A x + G x + L x)
def modular {I : Type*} [Fintype I] [DecidableEq I] (X Y : Tensor I) : Prop :=
  ∃ a b : Rat, a≠0 ∧ b≠0 ∧ integral (scale a X) ∧ integral (scale b Y) ∧ test (scale a X) (scale b Y)
def group {J K : Type*} [Fintype J] [DecidableEq K] (g : J→K) (U : Tensor J) : Tensor K :=
  let Fiber (k : K) := ∀ i : {j : J // g j = k}, Fin (U.1 i.val)
  ⟨fun k => Fintype.card (Fiber k), fun x =>
    U.2 (fun j => (Equiv.symm (Fintype.equivFin (Fiber (g j))) (x (g j))) ⟨j,rfl⟩)⟩
def adjoin {J K : Type*} (e : J ↪ K) (U : Tensor J) : Tensor K :=
  let dims (k : K) := if h : ∃ j : J, e j=k then U.1 (Classical.choose h) else 1
  ⟨dims, fun x => U.2 (fun j =>
    have h : ∃ i : J, e i=e j := ⟨j,rfl⟩
    Fin.cast (Eq.trans (dite_eq_left h) (congrArg U.1 (e.injective (Classical.choose_spec h)))) (x (e j)))⟩
def spectrum (J : Type*) [Fintype J] [DecidableEq J] : Set (StrictTensor.Q Rat J → NNReal) :=
  SpectralCompact.spectrum ∩ {F | ∀ X Y : Tensor J, modular X Y → F (cl X) ≤ F (cl Y)}
end
end ModOrder

-- §A.1 Eq. A.1. Author-cited ATG modular comparison is strategic context only; no OpenAI Lean code imported.
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_scale_exists (X : Tensor I) : ∃ a : Rat, a ≠ 0 ∧ integral (scale a X) := by
  let D : Nat := ∏ x : Coordinates X.1, (X.2 x).den
  have hd : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨D,by exact_mod_cast Nat.ne_of_gt hd,?_⟩
  intro x
  have hdiv : (X.2 x).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨(k : Int)*(X.2 x).num,?_⟩
  change (D : Rat)*X.2 x = _
  rw [hk,Nat.cast_mul]
  push_cast
  have hnum : (X.2 x).den * X.2 x = (X.2 x).num := by
    have he := Rat.num_div_den (X.2 x)
    rw [mul_comm]
    exact (eq_div_iff (by exact_mod_cast (X.2 x).den_ne_zero)).mp he.symm
  calc
    _ = (k : Rat)*((X.2 x).den * X.2 x) := by ring
    _ = _ := by rw [hnum]

theorem scale_scale (a b : Rat) (X : Tensor I) : scale a (scale b X) = scale (a*b) X := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext x
    exact (mul_assoc _ _ _).symm

theorem scale_one (X : Tensor I) : scale 1 X = X := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext x
    exact one_mul _

theorem scale_restrict [Nonempty I] (q : Rat) (X : Tensor I) :
    SpectralCompact.restricts X (scale q X) := by
  let j₀ : I := Classical.choice inferInstance
  let A (i : I) : Matrix (Fin (X.1 i)) (Fin (X.1 i)) Rat :=
    fun y x=>if y=x then (if i=j₀ then q else 1) else 0
  refine ⟨A,?_⟩
  change ∀ y : Coordinates X.1, _
  intro y
  change q*X.2 y = ∑ x : Coordinates X.1, X.2 x * ∏ i : I,A i (y i) (x i)
  rw [Finset.sum_eq_single y]
  · have hprod : ∏ i : I,A i (y i) (y i)=q := by
      rw [Finset.prod_eq_single j₀]
      · simp [A]
      · intro i hi hn; simp [A,hn]
      · simp
    rw [hprod,mul_comm]
  · intro x hx hxy
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! h
      exact hxy (funext h).symm
    have hprod : ∏ i : I,A i (y i) (x i)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A,hi])
    rw [hprod,mul_zero]
  · simp

theorem scale_equiv [Nonempty I] (q : Rat) (hq : q≠0) (X : Tensor I) :
    SpectralCompact.equivalent X (scale q X) := by
  refine ⟨scale_restrict q X,?_⟩
  have h := scale_restrict q⁻¹ (scale q X)
  rwa [scale_scale,inv_mul_cancel₀ hq,scale_one] at h

theorem scale_class_eq [Nonempty I] (q : Rat) (hq : q≠0) (X : Tensor I) :
    SpectralCompact.cl (scale q X)=SpectralCompact.cl X :=
  Quot.sound (scale_equiv q hq X).symm

theorem power_dim (X : Tensor I) (n : Nat) (i : I) :
    (tensorPower X n).1 i=(X.1 i)^n := by
  induction n with
  | zero => rfl
  | succ n ih => change (tensorPower X n).1 i * X.1 i = _; rw [ih,pow_succ]

theorem nat_le_pow2 (n : Nat) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < 2^n := by positivity
    rw [pow_succ]
    omega

theorem exists_power_bound (X : Tensor I) :
    ∃ B : Nat, (∀ i, X.1 i≤2^B) ∧ (∀ x, |X.2 x|≤(2:Rat)^B) := by
  choose M hM using (fun x : Coordinates X.1=>exists_nat_ge |X.2 x|)
  let B : Nat := (∑ i : I,X.1 i)+(∑ x : Coordinates X.1,M x)+1
  refine ⟨B,?_,?_⟩
  · intro i
    have h := Finset.single_le_sum (f:=fun i : I=>X.1 i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (show X.1 i≤B by omega).trans (nat_le_pow2 _)
  · intro x
    have h := Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ x)
    have hl : M x ≤ B := by omega
    exact (hM x).trans (by exact_mod_cast hl.trans (nat_le_pow2 _))

theorem power_entry_bound (X : Tensor I) (B : Nat)
    (h : ∀ x, |X.2 x|≤(2:Rat)^B) (n : Nat) (x : Coordinates (tensorPower X n).1) :
    |(tensorPower X n).2 x| ≤ (2:Rat)^(B*n) := by
  induction n with
  | zero => simp [tensorPower,SpectralCompact.one]
  | succ n ih =>
    change |(tensorPower X n).2 (fun i=>(finProdFinEquiv.symm (x i)).1) *
      X.2 (fun i=>(finProdFinEquiv.symm (x i)).2)| ≤ _
    rw [abs_mul,Nat.mul_succ,pow_add]
    gcongr
    · exact ih _
    · exact h _

end
end ModOrder
namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section

def Grid (h : Nat) (q : Rat) : Prop := ∃ z : Int, q = (z:Rat)/(2:Rat)^h

theorem grid_of_den_dvd (h : Nat) (q : Rat) (hd : q.den ∣ 2^h) : Grid h q := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨(q.num*k : Int),?_⟩
  push_cast
  have hp : ((2:Rat)^h) = (q.den:Rat)*k := by exact_mod_cast hk
  rw [hp]
  have hq := Rat.num_div_den q
  have hk0 : (k:Rat) ≠ 0 := by
    intro hz
    have : (2:Rat)^h=0 := by rw [hp,hz,mul_zero]
    exact (pow_ne_zero _ (by norm_num)) this
  calc q = (q.num:Rat)/q.den := hq.symm
       _ = _ := by field_simp

theorem grid_den_dvd {h : Nat} {q : Rat} (hq : Grid h q) : q.den ∣ 2^h := by
  obtain ⟨z,hz⟩ := hq
  have hh : q = Rat.divInt z ((2:Int)^h) := by
    rw [hz,Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hh]
  exact_mod_cast Rat.den_dvd z ((2:Int)^h)

theorem height_grid {h : Nat} {q : Rat} (hq : dyadicHeight h q) : Grid h q := by
  obtain ⟨⟨k,hk⟩,hden,hab⟩ := hq
  apply grid_of_den_dvd
  rw [hk]
  have hk' : k≤h := by
    rw [hk] at hden
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp hden
  exact pow_dvd_pow 2 hk'

theorem grid_height {h : Nat} {q : Rat} (hq : Grid h q) (ha : |q|≤(2:Rat)^h) : dyadicHeight h q := by
  have hd := grid_den_dvd hq
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨⟨k,he⟩,Nat.le_of_dvd (by positivity) hd,ha⟩

theorem grid_mono {h k : Nat} {q : Rat} (h₁ : h≤k) (hq : Grid h q) : Grid k q :=
  grid_of_den_dvd k q ((grid_den_dvd hq).trans (pow_dvd_pow 2 h₁))

theorem grid_add {h : Nat} {x y : Rat} (hx : Grid h x) (hy : Grid h y) : Grid h (x+y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  refine ⟨a+b,?_⟩
  push_cast
  rw [add_div]

theorem grid_zero (h : Nat) : Grid h 0 := ⟨0,by simp⟩

theorem grid_mul {h k : Nat} {x y : Rat} (hx : Grid h x) (hy : Grid k y) : Grid (h+k) (x*y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  refine ⟨a*b,?_⟩
  push_cast
  rw [pow_add,mul_div_mul_comm]

theorem grid_sum {α : Type*} (s : Finset α) {h : Nat} (f : α→Rat) (hf : ∀ i∈s, Grid h (f i)) : Grid h (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using grid_zero h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact grid_add (hf i (by simp)) (ih (fun j hj=>hf j (by simp [hj])))

theorem grid_prod {α : Type*} (s : Finset α) {h : Nat} (f : α→Rat) (hf : ∀ i∈s, Grid h (f i)) :
    Grid (s.card*h) (∏ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact grid_mul (hf i (by simp)) (ih (fun j hj=>hf j (by simp [hj])))

def roundDyadic (k : Nat) (q : Rat) : Rat := ((⌊q*(2:Rat)^k⌋ : Int):Rat)/(2:Rat)^k

theorem round_grid (k : Nat) (q : Rat) : Grid k (roundDyadic k q) := ⟨_,rfl⟩

theorem round_error (k : Nat) (q : Rat) : |q-roundDyadic k q| ≤ ((2:Rat)^k)⁻¹ := by
  have hp : (0:Rat)<2^k := by positivity
  have h1 := Int.floor_le (q*(2:Rat)^k)
  have h2 := Int.lt_floor_add_one (q*(2:Rat)^k)
  unfold roundDyadic
  have hn : 0 ≤ q-((⌊q*(2:Rat)^k⌋ : Int):Rat)/(2:Rat)^k :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr h1)
  rw [abs_of_nonneg hn,← one_div]
  apply (le_div_iff₀ hp).mpr
  field_simp [ne_of_gt hp]
  linarith

theorem round_abs (k : Nat) (q : Rat) : |roundDyadic k q| ≤ |q|+1 := by
  have he := round_error k q
  have hb : ((2:Rat)^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:Rat)≤2))
  calc
    |roundDyadic k q| = |q+(roundDyadic k q-q)| := by congr 1; ring
    _ ≤ |q|+|roundDyadic k q-q| := abs_add_le _ _
    _ ≤ |q|+1 := by rw [abs_sub_comm]; linarith

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem prod_difference_bound {α : Type*} (s : Finset α) (f g : α→Rat) (H δ : Rat)
    (hH : 1≤H) (hδ : 0≤δ)
    (hf : ∀ i∈s, |f i|≤H) (hg : ∀ i∈s, |g i|≤H) (hd : ∀ i∈s, |f i-g i|≤δ) :
    |(∏ i∈s,f i)-(∏ i∈s,g i)| ≤ (s.card:Rat)*H^s.card*δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j∈s, |f j|≤H := fun j hj=>hf j (by simp [hj])
    have hgs : ∀ j∈s, |g j|≤H := fun j hj=>hg j (by simp [hj])
    have hds : ∀ j∈s, |f j-g j|≤δ := fun j hj=>hd j (by simp [hj])
    have hprod : |∏ j∈s,g j|≤H^s.card := by
      rw [Finset.abs_prod,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) hgs
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    calc
      _ = |f i*((∏ j∈s,f j)-(∏ j∈s,g j))+(f i-g i)*(∏ j∈s,g j)| := by congr 1; ring
      _ ≤ |f i*((∏ j∈s,f j)-(∏ j∈s,g j))|+|(f i-g i)*(∏ j∈s,g j)| := abs_add_le _ _
      _ ≤ H*((s.card:Rat)*H^s.card*δ)+δ*H^s.card := by
        rw [abs_mul,abs_mul]
        gcongr
        · exact hf i (by simp)
        · exact ih hfs hgs hds
        · exact hd i (by simp)
      _ ≤ (↑(s.card+1):Rat)*H^(s.card+1)*δ := by
        rw [Nat.cast_add,Nat.cast_one,pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hH) (mul_nonneg hδ (pow_nonneg (by linarith : 0 ≤ H) s.card))]

theorem applyMaps_round_bound {d e : I→Nat} (u : Coordinates d→Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (k : Nat) (H M : Rat) (hH : 1≤H) (hM : 0≤M)
    (hu : ∀ x, |u x|≤M) (hA : ∀ i x y, |A i y x|+1≤H) (y : Coordinates e) :
    |applyMaps u A y - applyMaps u (fun i row col=>roundDyadic k (A i row col)) y| ≤
      (Fintype.card (Coordinates d):Rat) * M * (Fintype.card I:Rat) * H^(Fintype.card I)*((2:Rat)^k)⁻¹ := by
  unfold applyMaps
  rw [← Finset.sum_sub_distrib (s:=Finset.univ)]
  calc
    _ ≤ ∑ x : Coordinates d, |u x * (∏ i : I, A i (y i) (x i)) -
      u x * (∏ i : I, roundDyadic k (A i (y i) (x i)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Coordinates d, M*((Fintype.card I:Rat)*H^(Fintype.card I)*((2:Rat)^k)⁻¹) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← mul_sub,abs_mul]
      gcongr
      · exact hu x
      · simpa using prod_difference_bound Finset.univ (fun i=>A i (y i) (x i)) (fun i=>roundDyadic k (A i (y i) (x i))) H ((2:Rat)^k)⁻¹ hH (by positivity)
          (fun i _=>le_trans (le_add_of_nonneg_right (by norm_num)) (hA i (x i) (y i)))
          (fun i _=> (round_abs k (A i (y i) (x i))).trans (hA i (x i) (y i)))
          (fun i _=>round_error k (A i (y i) (x i)))
    _ = _ := by simp; ring

theorem applyMaps_abs_bound {d e : I→Nat} (u : Coordinates d→Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (H M : Rat) (hH : 0≤H) (hM : 0≤M)
    (hu : ∀ x, |u x|≤M) (hA : ∀ i x y, |A i y x|≤H) (y : Coordinates e) :
    |applyMaps u A y| ≤ (Fintype.card (Coordinates d):Rat)*M*H^(Fintype.card I) := by
  unfold applyMaps
  calc
    _ ≤ ∑ x : Coordinates d, |u x*(∏ i : I, A i (y i) (x i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Coordinates d, M*H^(Fintype.card I) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul,Finset.abs_prod]
      gcongr
      · exact hu x
      · rw [← Finset.card_univ,← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>hA i (x i) (y i))
    _ = _ := by simp; ring

theorem applyMaps_high {d e : I→Nat} (u : Coordinates d→Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (k c : Nat)
    (hu : ∀ x, ∃ z : Int, u x=(2:Rat)^(c+Fintype.card I*k)*(z:Rat))
    (hA : ∀ i x y,Grid k (A i y x)) (y : Coordinates e) :
    ∃ z : Int, applyMaps u A y=(2:Rat)^c*(z:Rat) := by
  have hterm (x : Coordinates d) : ∃ z : Int, u x*(∏ i : I,A i (y i) (x i))=(2:Rat)^c*(z:Rat) := by
    obtain ⟨z,hz⟩ := hu x
    have hP : Grid (Fintype.card I*k) (∏ i : I,A i (y i) (x i)) := by
      simpa using grid_prod Finset.univ (fun i=>A i (y i) (x i)) (fun i _=>hA i (x i) (y i))
    obtain ⟨b,hb⟩ := hP
    refine ⟨z*b,?_⟩
    rw [hz,hb,pow_add,Int.cast_mul]
    field_simp
  choose z hz using hterm
  refine ⟨∑ x,z x,?_⟩
  unfold applyMaps
  simp only [hz,Int.cast_sum,Finset.mul_sum]

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def insertOne (X : Tensor I) (y : Coordinates X.1) : Coordinates (copies 1 X).1 :=
  fun i=>finProdFinEquiv ((0:Fin 1),y i)

theorem insertOne_val (X : Tensor I) (y : Coordinates X.1) :
    (copies 1 X).2 (insertOne X y)=X.2 y := by
  unfold copies insertOne
  simp only [Equiv.symm_apply_apply]
  simp

theorem one_copy_map (X : Tensor I) :
    ∃ A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies 1 X).1 i)) Rat,
      (∀ i x y,A i x y=0 ∨ A i x y=1) ∧
      ∀ y, X.2 y=applyMaps (copies 1 X).2 A y := by
  let A (i : I) : Matrix (Fin (X.1 i)) (Fin ((copies 1 X).1 i)) Rat :=
    fun y x=>if x=finProdFinEquiv ((0:Fin 1),y) then 1 else 0
  refine ⟨A,fun i x y=>by unfold A; split <;> simp,?_⟩
  intro y
  unfold applyMaps
  rw [Finset.sum_eq_single (insertOne X y)]
  · simp [A,insertOne,insertOne_val]
  · intro x hx hn
    have H : ∃ i,x i≠insertOne X y i := by
      by_contra! h; exact hn (funext h)
    obtain ⟨i,hi⟩ := H
    have hp : ∏ i : I,A i (y i) (x i)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp [hp]
  · simp

theorem test_refl (X : Tensor I) : test X X := by
  intro ε hε c hc
  refine ⟨0,0,?_⟩
  intro n hn
  obtain ⟨A,hA,h⟩ := one_copy_map (tensorPower X n)
  refine ⟨1,?_ ,A,?_ ,(fun _=>0),(fun _=>0),?_ ,?_ ,?_⟩
  · simpa using Real.one_le_rpow (by norm_num : (1:Real)≤2) (by positivity : 0≤ε*(n:Real))
  · intro i x y
    rcases hA i x y with ht|ht <;> simp [ht,dyadicHeight] <;> exact ⟨0,by simp⟩
  · intro x; exact ⟨0,by simp⟩
  · intro x; simp
  · intro x; simpa using h x

theorem modular_refl (X : Tensor I) : modular X X := by
  obtain ⟨a,ha,hi⟩ := integral_scale_exists X
  exact ⟨a,a,ha,ha,hi,hi,test_refl _⟩

theorem power_restriction (X Y : Tensor I) (h : SpectralCompact.restricts Y X) (n : Nat) :
    SpectralCompact.restricts (tensorPower Y n) (tensorPower X n) := by
  induction n with
  | zero => exact SeparationTensorBridge.restrict_refl _
  | succ n ih =>
    exact SeparationTensorBridge.restrict_tp _ _ _ _ ih h

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem tensor_map_exact (U V U' V' : Tensor I)
    (A : ∀ i, Matrix (Fin (U'.1 i)) (Fin (U.1 i)) Rat)
    (B : ∀ i, Matrix (Fin (V'.1 i)) (Fin (V.1 i)) Rat)
    (hA : ∀ y, U'.2 y=applyMaps U.2 A y) (hB : ∀ y, V'.2 y=applyMaps V.2 B y) :
    ∀ z : Coordinates (SpectralCompact.tensorProduct U' V').1,
      (SpectralCompact.tensorProduct U' V').2 z =
      applyMaps (SpectralCompact.tensorProduct U V).2
        (fun i y x=> A i (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 *
          B i (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2) z := by
  intro z
  let z1 := fun j => (finProdFinEquiv.symm (z j)).1
  let z2 := fun j => (finProdFinEquiv.symm (z j)).2
  change U'.2 z1 * V'.2 z2 = _
  rw [hA,hB]
  unfold applyMaps
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let e : Coordinates U.1 × Coordinates V.1 ≃ Coordinates (SpectralCompact.tensorProduct U V).1 :=
    { toFun := fun p j => finProdFinEquiv (p.1 j,p.2 j)
      invFun := fun x => (fun j => (finProdFinEquiv.symm (x j)).1,fun j => (finProdFinEquiv.symm (x j)).2)
      left_inv := by intro p; apply Prod.ext <;> funext j <;> simp
      right_inv := by intro x; funext j; exact finProdFinEquiv.apply_symm_apply (x j) }
  let f := fun p : Coordinates U.1 × Coordinates V.1 => (U.2 p.1 * ∏ j, A j (z1 j) (p.1 j)) * (V.2 p.2 * ∏ j, B j (z2 j) (p.2 j))
  change (∑ x, ∑ y, f (x,y)) = _
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv e
  intro p
  change _ = (U.2 (fun j => (finProdFinEquiv.symm (e p j)).1) *
      V.2 (fun j => (finProdFinEquiv.symm (e p j)).2)) *
      ∏ j, (A j (z1 j) (finProdFinEquiv.symm (e p j)).1 *
        B j (z2 j) (finProdFinEquiv.symm (e p j)).2)
  simp only [f,e,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Finset.prod_mul_distrib]
  ring

theorem maps_bound_exists {X Y : Tensor I}
    (A : ∀ i, Matrix (Fin (X.1 i)) (Fin (Y.1 i)) Rat) :
    ∃ B : Nat, ∀ i row col, |A i row col|≤(2:Rat)^B := by
  let α := Σ i : I, Fin (X.1 i) × Fin (Y.1 i)
  choose M hM using (fun x : α=>exists_nat_ge |A x.1 x.2.1 x.2.2|)
  let B := ∑ x : α,M x
  refine ⟨B,?_⟩
  intro i row col
  have hh := Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (⟨i,row,col⟩ : α))
  exact (hM ⟨i,row,col⟩).trans (by exact_mod_cast hh.trans (nat_le_pow2 B))

theorem power_restrict_bound (X Y : Tensor I) (h : SpectralCompact.restricts Y X) :
    ∃ B : Nat, ∀ n, ∃ A : ∀ i, Matrix (Fin ((tensorPower X n).1 i)) (Fin ((tensorPower Y n).1 i)) Rat,
      (∀ i row col, |A i row col|≤(2:Rat)^(B*n)) ∧
      ∀ y, (tensorPower X n).2 y=applyMaps (tensorPower Y n).2 A y := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := maps_bound_exists A
  refine ⟨B,?_⟩
  intro n
  induction n with
  | zero =>
    let R : ∀ i, Matrix (Fin ((tensorPower X 0).1 i)) (Fin ((tensorPower Y 0).1 i)) Rat := fun i _ _=>1
    refine ⟨R,by simp [R],?_⟩
    intro y
    simp [applyMaps,R,tensorPower,SpectralCompact.one]
  | succ n ih =>
    obtain ⟨R,hR,hR'⟩ := ih
    refine ⟨fun i y x=>R i (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 * A i (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2,?_,?_⟩
    · intro i row col
      rw [abs_mul,Nat.mul_succ,pow_add]
      gcongr
      · exact hR _ _ _
      · exact hB _ _ _
    · exact tensor_map_exact _ _ _ _ R A hR' hA

def copyOne_equiv (Y : Tensor I) :
    Coordinates Y.1 ≃ Coordinates (copies 1 Y).1 :=
  { toFun := insertOne Y
    invFun := fun x i=>(finProdFinEquiv.symm (x i)).2
    left_inv := by intro x; funext i; simp [insertOne]
    right_inv := by intro x; funext i; unfold insertOne
                    have he : ((0:Fin 1),(finProdFinEquiv.symm (x i)).2) = finProdFinEquiv.symm (x i) := Prod.ext (Subsingleton.elim _ _) rfl
                    rw [he,Equiv.apply_symm_apply] }

theorem apply_copies_one {X Y : Tensor I}
    (A : ∀ i, Matrix (Fin (X.1 i)) (Fin (Y.1 i)) Rat) (y : Coordinates X.1) :
    applyMaps (copies 1 Y).2 (fun i row col=> A i row (finProdFinEquiv.symm col).2) y =
      applyMaps Y.2 A y := by
  unfold applyMaps
  symm
  apply Fintype.sum_equiv (copyOne_equiv Y)
  intro x
  change _=(copies 1 Y).2 (insertOne Y x) * ∏ i, A i (y i) (finProdFinEquiv.symm (insertOne Y x i)).2
  rw [insertOne_val]
  simp [insertOne]

theorem card_power_bound (X : Tensor I) (B n : Nat) (h : ∀ i,X.1 i≤2^B) :
    Fintype.card (Coordinates (tensorPower X n).1) ≤ 2^(B*n*Fintype.card I) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,power_dim]
  rw [pow_mul,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod' (fun i _=> by rw [pow_mul]; exact Nat.pow_le_pow_left (h i) _)

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]
theorem restrict_test (X Y : Tensor I) (h : SpectralCompact.restricts Y X) : test X Y := by
  obtain ⟨B,hB⟩ := power_restrict_bound X Y h
  obtain ⟨D,hD,hD'⟩ := exists_power_bound Y
  intro ε hε c hc
  let d := Fintype.card I
  let C := D*d + D + (B+1)*d + d + c + B+1
  refine ⟨C,1,?_⟩
  intro n hn
  obtain ⟨A,hA,hExact⟩ := hB n
  let Apr (i : I) : Matrix (Fin ((tensorPower X n).1 i)) (Fin ((tensorPower Y n).1 i)) Rat :=
    fun row col=>roundDyadic (C*n) (A i row col)
  have hpow (i : I) (row : Fin ((tensorPower X n).1 i)) (col : Fin ((tensorPower Y n).1 i)) :
      |A i row col|+1 ≤ (2:Rat)^((B+1)*n) := by
    have h₁ : 1 ≤ (2:Rat)^(B*n) := one_le_pow₀ (by norm_num)
    have h₂ : (2:Rat) ≤ (2:Rat)^n := by
      calc (2:Rat) = 2^1 := by simp
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
    calc |A i row col|+1 ≤ (2:Rat)^(B*n)+1 := by gcongr; exact hA i row col
      _ ≤ (2:Rat)^(B*n)*2 := by linarith
      _ ≤ (2:Rat)^(B*n)*(2:Rat)^n := by gcongr
      _ = _ := by rw [← pow_add,Nat.add_mul,Nat.one_mul]
  have hcap : ∀ (y : Coordinates (tensorPower X n).1),
      |(tensorPower X n).2 y-applyMaps (tensorPower Y n).2 Apr y|≤((2:Rat)^(c*n))⁻¹ := by
    intro y
    rw [hExact]
    have hh := applyMaps_round_bound (tensorPower Y n).2 A (C*n)
      ((2:Rat)^((B+1)*n)) ((2:Rat)^(D*n)) (one_le_pow₀ (by norm_num)) (by positivity)
      (power_entry_bound Y D hD' n) (fun i row col=>hpow i col row) y
    change |applyMaps (tensorPower Y n).2 A y-applyMaps (tensorPower Y n).2 Apr y|≤_ at hh
    apply hh.trans
    have hcard : (Fintype.card (Coordinates (tensorPower Y n).1):Rat) ≤ (2:Rat)^(D*n*d) := by exact_mod_cast card_power_bound Y D n hD
    have hd : (Fintype.card I:Rat) ≤ (2:Rat)^(d*n) := by
      calc (Fintype.card I:Rat) ≤ (2:Rat)^d := by exact_mod_cast nat_le_pow2 d
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simpa using Nat.mul_le_mul_left d hn)
    calc _ ≤ (2:Rat)^(D*n*d)*(2:Rat)^(D*n)*(2:Rat)^(d*n)*((2:Rat)^((B+1)*n))^d*((2:Rat)^(C*n))⁻¹ := by gcongr
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,← pow_add,← pow_add]
        let R := D*d+D+d+(B+1)*d
        have he : D*n*d+D*n+d*n+(B+1)*n*d = R*n := by unfold R; ring
        rw [he]
        have hc' : R*n+c*n≤C*n := by
          rw [← Nat.add_mul]
          apply Nat.mul_le_mul_right n
          unfold C R
          omega
        have hp : (2:Rat)^(R*n+c*n) ≤ (2:Rat)^(C*n) := pow_le_pow_right₀ (by norm_num) hc'
        rw [← div_eq_mul_inv]
        rw [← one_div ((2:Rat)^(c*n))]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        simpa only [one_mul,← pow_add] using hp
  refine ⟨1,?_,(fun i row col=>Apr i row (finProdFinEquiv.symm col).2),?_,
    (fun _=>0), (fun y=>(tensorPower X n).2 y-applyMaps (tensorPower Y n).2 Apr y),?_,hcap,?_⟩
  · simpa using Real.one_le_rpow (by norm_num : (1:Real)≤2) (by positivity : 0≤ε*(n:Real))
  · intro i row col
    apply grid_height (round_grid _ _)
    exact (round_abs _ _).trans ((hpow i row _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by unfold C; omega))))
  · intro x; exact ⟨0,by simp⟩
  · intro y
    rw [apply_copies_one]
    ring

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem applyMaps_comp {d e f : I→Nat} (u : Coordinates d → Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (B : ∀ i, Matrix (Fin (f i)) (Fin (e i)) Rat) (z : Coordinates f) :
    applyMaps (applyMaps u A) B z = applyMaps u (fun i=>B i*A i) z := by
  unfold applyMaps
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [mul_assoc,← Finset.prod_mul_distrib,← Finset.mul_sum,Matrix.mul_apply,Fintype.prod_sum]
  apply congrArg (fun t : Rat=>u x*t)
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.prod_congr rfl
  intro j hj
  ring

theorem applyMaps_add {d e : I→Nat} (u v : Coordinates d → Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (y : Coordinates e) :
    applyMaps (fun x=>u x+v x) A y=applyMaps u A y+applyMaps v A y := by
  unfold applyMaps
  simp only [add_mul,Finset.sum_add_distrib]

theorem compose_grid {d e f : I→Nat}
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (B : ∀ i, Matrix (Fin (f i)) (Fin (e i)) Rat) (h k : Nat)
    (hA : ∀ i row col,Grid h (A i row col)) (hB : ∀ i row col,Grid k (B i row col)) :
    ∀ i row col, Grid (k+h) ((B i*A i) row col) := by
  intro i row col
  rw [Matrix.mul_apply]
  exact grid_sum Finset.univ _ (fun j _=>grid_mul (hB i row j) (hA i j col))

theorem compose_abs {d e f : I→Nat}
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (B : ∀ i, Matrix (Fin (f i)) (Fin (e i)) Rat) (H K : Rat) (hH : 0≤H) (hK : 0≤K)
    (hA : ∀ i row col,|A i row col|≤H) (hB : ∀ i row col,|B i row col|≤K) :
    ∀ i row col, |(B i*A i) row col|≤(e i:Rat)*K*H := by
  intro i row col
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ j : Fin (e i),|B i row j*A i j col| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j : Fin (e i), K*H := by
         apply Finset.sum_le_sum; intro j hj
         rw [abs_mul]
         gcongr
         · exact hB i row j
         · exact hA i j col
       _ = _ := by simp; ring

def copyEntry {d : I→Nat} (m : Nat) (u : Coordinates d→Rat) (x : Coordinates (fun i=>m*d i)) : Rat :=
  if ∀ i j : I, (finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1
  then u (fun i=>(finProdFinEquiv.symm (x i)).2) else 0

theorem copies_entries (m : Nat) (X : Tensor I) : (copies m X).2=copyEntry m X.2 := by
  funext x
  unfold copies copyEntry
  dsimp only
  exact congrArg (fun inst : Decidable (∀ i j : I,(finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1) => @ite Rat _ inst (X.2 (fun i=>(finProdFinEquiv.symm (x i)).2)) 0) (Subsingleton.elim _ _)

theorem copyEntry_add {d : I→Nat} (m : Nat) (u v : Coordinates d→Rat) (x : Coordinates (fun i=>m*d i)) :
    copyEntry m (fun x=>u x+v x) x=copyEntry m u x+copyEntry m v x := by
  unfold copyEntry
  split <;> simp_all

theorem copyEntry_abs {d : I→Nat} (m : Nat) (u : Coordinates d→Rat) (H : Rat) (h : 0≤H)
    (hu : ∀ x,|u x|≤H) (x : Coordinates (fun i=>m*d i)) : |copyEntry m u x|≤H := by
  unfold copyEntry
  split
  · exact hu _
  · simpa

theorem copyEntry_high {d : I→Nat} (m k : Nat) (u : Coordinates d→Rat)
    (hu : ∀ x,∃ z : Int,u x=(2:Rat)^k*(z:Rat)) (x : Coordinates (fun i=>m*d i)) :
    ∃ z : Int,copyEntry m u x=(2:Rat)^k*(z:Rat) := by
  unfold copyEntry
  split
  · exact hu _
  · exact ⟨0,by simp⟩

def copyMap {d e : I→Nat} (m : Nat) (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (i : I) :
    Matrix (Fin (m*e i)) (Fin (m*d i)) Rat := fun y x=>
  if (finProdFinEquiv.symm y).1=(finProdFinEquiv.symm x).1 then
    A i (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2 else 0

theorem copyMap_grid {d e : I→Nat} (m k : Nat) (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (hA : ∀ i row col,Grid k (A i row col)) (i : I) (row : Fin (m*e i)) (col : Fin (m*d i)) :
    Grid k (copyMap m A i row col) := by
  unfold copyMap
  split
  · exact hA _ _ _
  · exact grid_zero _

theorem copyMap_abs {d e : I→Nat} (m : Nat) (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (H : Rat) (hH : 0≤H) (hA : ∀ i row col,|A i row col|≤H) (i : I) (row : Fin (m*e i)) (col : Fin (m*d i)) :
    |copyMap m A i row col|≤H := by
  unfold copyMap
  split
  · exact hA _ _ _
  · simpa

def labelInsert {d : I→Nat} {m : Nat} (b : I→Fin m) (x : Coordinates d) :
    Coordinates (fun i=>m*d i) := fun i=>finProdFinEquiv (b i,x i)

theorem copyMap_exact {d e : I→Nat} (m : Nat) (u : Coordinates d→Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (y : Coordinates (fun i=>m*e i)) :
    applyMaps (copyEntry m u) (copyMap m A) y = copyEntry m (applyMaps u A) y := by
  let b : I→Fin m := fun i=>(finProdFinEquiv.symm (y i)).1
  let z : Coordinates e := fun i=>(finProdFinEquiv.symm (y i)).2
  let emb : Coordinates d ↪ Coordinates (fun i=>m*d i) := ⟨labelInsert b,by
    intro x x' hx
    funext i
    have h := congrArg (fun t : Coordinates (fun i=>m*d i)=>(finProdFinEquiv.symm (t i)).2) hx
    simpa only [labelInsert,Equiv.symm_apply_apply] using h⟩
  unfold applyMaps copyEntry
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image emb.injective.injOn]
    simp only [emb,Function.Embedding.coeFn_mk,labelInsert,Equiv.symm_apply_apply,b,z,copyMap,if_pos rfl]
    split <;> simp_all
  · intro x hx hnot
    have he : ∃ i, (finProdFinEquiv.symm (x i)).1 ≠ b i := by
      by_contra! he
      apply hnot
      refine Finset.mem_image.mpr ⟨fun i=>(finProdFinEquiv.symm (x i)).2,Finset.mem_univ _,?_⟩
      funext i
      change finProdFinEquiv (b i,(finProdFinEquiv.symm (x i)).2)=x i
      rw [← he i]
      exact finProdFinEquiv.apply_symm_apply (x i)
    obtain ⟨i,hi⟩ := he
    have hp : ∏ j : I,copyMap m A j (y j) (x j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi))
    rw [hp,mul_zero]

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

def flattenLabel (r s d : Nat) : Fin ((r*s)*d) ≃ Fin (r*(s*d)) :=
  (finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
   (Equiv.prodAssoc _ _ _))).trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

theorem flattenLabel_mk {r s d : Nat} (i : Fin r) (j : Fin s) (k : Fin d) :
    flattenLabel r s d (finProdFinEquiv (finProdFinEquiv (i,j),k)) =
      finProdFinEquiv (i,finProdFinEquiv (j,k)) := by
  simp [flattenLabel]

theorem copies_mul_entries (r s : Nat) (X : Tensor I) (x : Coordinates (copies (r*s) X).1) :
    (copies (r*s) X).2 x = (copies r (copies s X)).2 (fun i=>flattenLabel r s (X.1 i) (x i)) := by
  let a (i : I) : Fin r × Fin s := finProdFinEquiv.symm ((finProdFinEquiv.symm (x i)).1)
  let b (i : I) : Fin (X.1 i) := (finProdFinEquiv.symm (x i)).2
  have hx (i : I) : x i=finProdFinEquiv (finProdFinEquiv (a i), b i) := by
    unfold a b
    rw [Equiv.apply_symm_apply]
    exact (finProdFinEquiv.apply_symm_apply (x i)).symm
  have hEq : (∀ i j : I,(finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1) ↔
      (∀ i j : I,(a i).1=(a j).1) ∧ (∀ i j : I,(a i).2=(a j).2) := by
    constructor
    · intro h; exact ⟨fun i j=>congrArg Prod.fst (congrArg finProdFinEquiv.symm (h i j)),
      fun i j=>congrArg Prod.snd (congrArg finProdFinEquiv.symm (h i j))⟩
    · rintro ⟨h1,h2⟩ i j
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (h1 i j) (h2 i j)
  have HF (i : I) : flattenLabel r s (X.1 i) (x i)=finProdFinEquiv ((a i).1,finProdFinEquiv ((a i).2,b i)) := by
    rw [hx i]
    exact flattenLabel_mk _ _ _
  unfold copies
  simp only [HF,Equiv.symm_apply_apply,hEq,b]
  by_cases h1 : ∀ i j : I,(a i).1=(a j).1
  · by_cases h2 : ∀ i j : I,(a i).2=(a j).2
    · rw [if_pos ⟨h1,h2⟩,if_pos h1,if_pos h2]
    · rw [if_neg (fun h=>h2 h.2),if_pos h1,if_neg h2]
  · rw [if_neg (fun h=>h1 h.1),if_neg h1]

theorem flatten_map {r s : Nat} (Z X : Tensor I)
    (A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r (copies s Z)).1 i)) Rat) (y : Coordinates X.1) :
    applyMaps (copies r (copies s Z)).2 A y =
      applyMaps (copies (r*s) Z).2 (fun i row col=>A i row (flattenLabel r s (Z.1 i) col)) y := by
  symm
  unfold applyMaps
  let e : Coordinates (copies (r*s) Z).1 ≃ Coordinates (copies r (copies s Z)).1 :=
    Equiv.piCongrRight fun i=>flattenLabel r s (Z.1 i)
  apply Fintype.sum_equiv e
  intro x
  change (copies (r*s) Z).2 x * (∏ i,A i (y i) (flattenLabel r s (Z.1 i) (x i))) =
    (copies r (copies s Z)).2 (fun i=>flattenLabel r s (Z.1 i) (x i)) *
      (∏ i,A i (y i) (flattenLabel r s (Z.1 i) (x i)))
  rw [copies_mul_entries]

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem compose_test_identity (X Y Z : Tensor I) (r s : Nat)
    (A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r Y).1 i)) Rat)
    (B : ∀ i, Matrix (Fin (Y.1 i)) (Fin ((copies s Z).1 i)) Rat)
    (G L : Coordinates X.1→Rat) (G' L' : Coordinates Y.1→Rat)
    (hX : ∀ x,X.2 x=applyMaps (copies r Y).2 A x+G x+L x)
    (hY : ∀ y,Y.2 y=applyMaps (copies s Z).2 B y+G' y+L' y) :
    ∀ x, X.2 x=
      applyMaps (copies (r*s) Z).2
        (fun i row col=>((show Matrix (Fin (X.1 i)) (Fin (r*Y.1 i)) Rat from A i)*copyMap r B i) row (flattenLabel r s (Z.1 i) col)) x+
        (G x+applyMaps (copyEntry r G') A x)+
        (L x+applyMaps (copyEntry r L') A x) := by
  intro x
  rw [hX]
  have he : (copies r Y).2 = fun y=>
      (applyMaps (copies r (copies s Z)).2 (copyMap r B) y+copyEntry r G' y)+copyEntry r L' y := by
    funext y
    rw [copies_entries]
    have hfun : Y.2=fun y=>(applyMaps (copies s Z).2 B y+G' y)+L' y := funext hY
    rw [hfun,copyEntry_add,copyEntry_add,← copyMap_exact,← copies_entries]
  rw [he]
  let A' : ∀ i, Matrix (Fin (X.1 i)) (Fin (r*Y.1 i)) Rat := A
  have hAdd := applyMaps_add
    (fun y=>applyMaps (copies r (copies s Z)).2 (copyMap r B) y+copyEntry r G' y)
    (copyEntry r L') A' x
  have hAdd' := applyMaps_add (applyMaps (copies r (copies s Z)).2 (copyMap r B))
    (copyEntry r G') A' x
  rw [hAdd,hAdd',applyMaps_comp,flatten_map]
  dsimp only [A']
  ring

theorem high_add (h k : Nat) (hk : k≤h) (a b : Rat)
    (ha : ∃ z : Int,a=(2:Rat)^h*(z:Rat))
    (hb : ∃ z : Int,b=(2:Rat)^k*(z:Rat)) :
    ∃ z : Int,a+b=(2:Rat)^k*(z:Rat) := by
  obtain ⟨a',ha'⟩ := ha
  obtain ⟨b',hb'⟩ := hb
  refine ⟨(2:Int)^(h-k)*a'+b',?_⟩
  rw [ha',hb',Int.cast_add,Int.cast_mul,Int.cast_pow]
  norm_num
  rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

theorem card_copies_power_bound (X : Tensor I) (B n m E : Nat)
    (hX : ∀ i,X.1 i≤2^B) (hm : m≤2^(E*n)) :
    Fintype.card (Coordinates (copies m (tensorPower X n)).1) ≤ 2^((E+B)*n*Fintype.card I) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,copies,power_dim]
  rw [pow_mul,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro i hi
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul hm (by rw [pow_mul]; exact Nat.pow_le_pow_left (hX i) _)

theorem copies_dim_bound (X : Tensor I) (B n m E : Nat)
    (hX : ∀ i,X.1 i≤2^B) (hm : m≤2^(E*n)) (i : I) :
    (copies m (tensorPower X n)).1 i ≤ 2^((E+B)*n) := by
  change m*(tensorPower X n).1 i ≤ _
  rw [power_dim,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul hm (by rw [pow_mul]; exact Nat.pow_le_pow_left (hX i) _)

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem test_trans (X Y Z : Tensor I) (hXY : test X Y) (hYZ : test Y Z) : test X Z := by
  obtain ⟨D,hD,_⟩ := exists_power_bound Y
  intro ε hε c hc
  let δ : Real := min (ε/2) 1
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : δ≤ε/2 := min_le_left _ _
  obtain ⟨C,N,hC⟩ := hXY δ hδ (c+1) (by omega)
  let R := ((D+1)+C)*Fintype.card I
  obtain ⟨K,M,hK⟩ := hYZ δ hδ (c+R+2) (by omega)
  let T := D+1+C+K
  refine ⟨T,max (max N M) 1,?_⟩
  intro n hn
  have hnN : N≤n := by omega
  have hnM : M≤n := by omega
  have hn1 : 1≤n := by omega
  obtain ⟨r,hr,A,hA,G,L,hG,hL,hX⟩ := hC n hnN
  obtain ⟨s,hs,B,hB,G',L',hG',hL',hY⟩ := hK n hnM
  let Xn := tensorPower X n
  let Yn := tensorPower Y n
  let Zn := tensorPower Z n
  have hrn : r≤2^n := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:Real)≤2) (mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg n))
    have h' : (r:Real)≤(2:Real)^n := hr.trans (by simpa using h)
    exact_mod_cast h'
  have hcount : ((r*s:Nat):Real)≤Real.rpow 2 (ε*(n:Real)) := by
    rw [Nat.cast_mul]
    calc _ ≤ Real.rpow 2 (δ*(n:Real))*Real.rpow 2 (δ*(n:Real)) :=
          mul_le_mul hr hs (Nat.cast_nonneg s) (Real.rpow_nonneg (by norm_num) _)
         _ = Real.rpow 2 (δ*(n:Real)+δ*(n:Real)) := (Real.rpow_add (by norm_num : (0:Real)<2) _ _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg n)])
  have hAgrid (i : I) (row col) : Grid (C*n) (A i row col) := height_grid (hA i row col)
  have hBgrid (i : I) (row col) : Grid (K*n) (B i row col) := height_grid (hB i row col)
  let AA (i : I) (row : Fin (Xn.1 i)) (col : Fin ((copies (r*s) Zn).1 i)) :=
    ((show Matrix (Fin (Xn.1 i)) (Fin (r*Yn.1 i)) Rat from A i)*copyMap r B i) row (flattenLabel r s (Zn.1 i) col)
  refine ⟨r*s,hcount,AA,?_,(fun x=>G x+applyMaps (copyEntry r G') A x),
    (fun x=>L x+applyMaps (copyEntry r L') A x),?_,?_,?_⟩
  · intro i row col
    apply grid_height
    · apply grid_mono (h:=C*n+K*n)
      · unfold T; nlinarith
      · exact compose_grid (copyMap r B) A _ _ (fun j x y=>copyMap_grid r _ B hBgrid j x y) hAgrid i row _
    · have h := compose_abs (copyMap r B) A ((2:Rat)^(K*n)) ((2:Rat)^(C*n)) (by positivity) (by positivity)
        (fun j x y=>copyMap_abs r B _ (by positivity) (fun i row col=>(hB i row col).2.2) j x y)
        (fun i row col=>(hA i row col).2.2) i row (flattenLabel r s (Zn.1 i) col)
      apply h.trans
      have hdim : (((copies r Yn).1 i):Rat)≤(2:Rat)^((1+D)*n) := by exact_mod_cast copies_dim_bound Y D n r 1 hD (by simpa using hrn) i
      calc _ ≤ (2:Rat)^((1+D)*n)*(2:Rat)^(C*n)*(2:Rat)^(K*n) := by gcongr; exact hdim
        _ = _ := by rw [← pow_add,← pow_add]; congr 1; unfold T; ring
  · intro x
    apply high_add ((c+1)*n) (c*n) (by nlinarith) _ _ (hG x)
    apply applyMaps_high _ A (C*n) (c*n) _ (fun i x y=>hAgrid i y x)
    intro y
    have H := copyEntry_high r ((c+R+2)*n) G' hG' y
    obtain ⟨z,hz⟩ := H
    have hex : c*n+Fintype.card I*(C*n)≤(c+R+2)*n := by
      have hR : Fintype.card I*C≤R := by
        unfold R
        rw [Nat.mul_comm (Fintype.card I) C]
        exact Nat.mul_le_mul_right _ (by omega)
      calc _ = (c+Fintype.card I*C)*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right n (by omega)
    refine ⟨(2:Int)^((c+R+2)*n-(c*n+Fintype.card I*(C*n)))*z,?_⟩
    rw [hz,Int.cast_mul,Int.cast_pow]
    norm_num
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hex]
  · intro x
    have hfirst := hL x
    have hsecond := applyMaps_abs_bound (copyEntry r L') A ((2:Rat)^(C*n))
      (((2:Rat)^((c+R+2)*n))⁻¹) (by positivity) (by positivity)
      (copyEntry_abs r L' _ (by positivity) hL') (fun i x y=>(hA i y x).2.2) x
    have hcard : (Fintype.card (Coordinates (copies r Yn).1):Rat)≤(2:Rat)^((1+D)*n*Fintype.card I) := by
      exact_mod_cast card_copies_power_bound Y D n r 1 hD (by simpa using hrn)
    have hb : |applyMaps (copyEntry r L') A x|≤((2:Rat)^((c+1)*n))⁻¹ := by
      apply hsecond.trans
      calc _ ≤ (2:Rat)^((1+D)*n*Fintype.card I)*((2:Rat)^((c+R+2)*n))⁻¹*((2:Rat)^(C*n))^(Fintype.card I) := by gcongr; exact hcard
        _ ≤ _ := by
          rw [← pow_mul,mul_right_comm,← pow_add]
          have he : (1+D)*n*Fintype.card I+C*n*Fintype.card I=R*n := by unfold R; ring
          rw [he,← div_eq_mul_inv,← one_div ((2:Rat)^((c+1)*n))]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          rw [← pow_add,one_mul]
          apply pow_le_pow_right₀ (by norm_num)
          nlinarith
    calc |L x+applyMaps (copyEntry r L') A x|≤|L x|+|applyMaps (copyEntry r L') A x| := abs_add_le _ _
      _ ≤ ((2:Rat)^((c+1)*n))⁻¹+((2:Rat)^((c+1)*n))⁻¹ := add_le_add hfirst hb
      _ ≤ ((2:Rat)^(c*n))⁻¹ := by
        rw [Nat.add_mul,Nat.one_mul,pow_add,← two_mul]
        have hp : (2:Rat)≤(2:Rat)^n := by
          calc (2:Rat)=2^1 := by simp
               _≤_ := pow_le_pow_right₀ (by norm_num) hn1
        rw [← one_div,← one_div]
        simp only [mul_one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (by norm_num : (0:Rat)≤2) (c*n))]
  · exact compose_test_identity Xn Yn Zn r s A B G L G' L' hX hY

end
end ModOrder

namespace ModOrder
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

theorem scale_pair_equiv (a b : Rat) (ha : a≠0) (hb : b≠0) (X : Tensor I) :
    SpectralCompact.equivalent (scale a X) (scale b X) := by
  exact ⟨SeparationTensorBridge.restrict_trans _ _ _ (scale_equiv a ha X).2 (scale_equiv b hb X).1,
    SeparationTensorBridge.restrict_trans _ _ _ (scale_equiv b hb X).2 (scale_equiv a ha X).1⟩

theorem test_representative (X Y : Tensor I) (a b a' b' : Rat)
    (ha : a≠0) (hb : b≠0) (ha' : a'≠0) (hb' : b'≠0) :
    test (scale a X) (scale b Y) ↔ test (scale a' X) (scale b' Y) := by
  constructor
  · intro h
    exact test_trans _ _ _ (restrict_test _ _ (scale_pair_equiv a a' ha ha' X).1)
      (test_trans _ _ _ h (restrict_test _ _ (scale_pair_equiv b b' hb hb' Y).2))
  · intro h
    exact test_trans _ _ _ (restrict_test _ _ (scale_pair_equiv a' a ha' ha X).1)
      (test_trans _ _ _ h (restrict_test _ _ (scale_pair_equiv b' b hb' hb Y).2))

theorem modular_iff_test (X Y : Tensor I) (a b : Rat) (ha : a≠0) (hb : b≠0)
    (hA : integral (scale a X)) (hB : integral (scale b Y)) :
    modular X Y ↔ test (scale a X) (scale b Y) := by
  constructor
  · rintro ⟨c,d,hc,hd,_,_,hh⟩
    exact (test_representative X Y c d a b hc hd ha hb).mp hh
  · intro hh
    exact ⟨a,b,ha,hb,hA,hB,hh⟩

theorem modular_ordinary_test (X Y : Tensor I) : modular X Y ↔ test X Y := by
  obtain ⟨a,ha,hA⟩ := integral_scale_exists X
  obtain ⟨b,hb,hB⟩ := integral_scale_exists Y
  rw [modular_iff_test X Y a b ha hb hA hB,
    test_representative X Y a b 1 1 ha hb one_ne_zero one_ne_zero,scale_one,scale_one]

theorem modular_trans (X Y Z : Tensor I) (h : modular X Y) (h' : modular Y Z) : modular X Z :=
  (modular_ordinary_test X Z).mpr (test_trans _ _ _ ((modular_ordinary_test X Y).mp h) ((modular_ordinary_test Y Z).mp h'))

theorem modular_extends (X Y : Tensor I) (h : SpectralCompact.restricts Y X) : modular X Y :=
  (modular_ordinary_test X Y).mpr (restrict_test X Y h)

theorem modular_class (X Y X' Y' : Tensor I) (hX : SpectralCompact.cl X=SpectralCompact.cl X') (hY : SpectralCompact.cl Y=SpectralCompact.cl Y') :
    modular X Y ↔ modular X' Y' := by
  have hx := (StrictTensor.class_eq_iff X X').mp hX
  have hy := (StrictTensor.class_eq_iff Y Y').mp hY
  constructor
  · intro h
    exact modular_trans _ _ _ (modular_extends _ _ hx.1) (modular_trans _ _ _ h (modular_extends _ _ hy.2))
  · intro h
    exact modular_trans _ _ _ (modular_extends _ _ hx.2) (modular_trans _ _ _ h (modular_extends _ _ hy.1))

end
end ModOrder


set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
section ProductProof
namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]
abbrev tp (X Y : Tensor I) := SpectralCompact.tensorProduct X Y
abbrev one : Tensor I := SpectralCompact.one

def Reindex (X Y : Tensor I) : Prop :=
  ∃ e : ∀ i, Fin (X.1 i) ≃ Fin (Y.1 i), ∀ x,X.2 x=Y.2 (fun i=>e i (x i))

theorem reindex_refl (X : Tensor I) : Reindex X X := ⟨fun _=>Equiv.refl _,fun _=>rfl⟩
theorem reindex_symm {X Y : Tensor I} (h : Reindex X Y) : Reindex Y X := by
  obtain ⟨e,h⟩ := h
  refine ⟨fun i=>(e i).symm,?_⟩
  intro x
  rw [h]
  simp

theorem reindex_trans {X Y Z : Tensor I} (h : Reindex X Y) (h' : Reindex Y Z) : Reindex X Z := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,h'⟩ := h'
  refine ⟨fun i=>(e i).trans (f i),?_⟩
  intro x
  rw [h,h']
  rfl

theorem reindex_tp {X X' Y Y' : Tensor I} (h : Reindex X X') (h' : Reindex Y Y') :
    Reindex (tp X Y) (tp X' Y') := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  refine ⟨fun i=>finProdFinEquiv.symm.trans ((Equiv.prodCongr (e i) (f i)).trans finProdFinEquiv),?_⟩
  intro x
  change X.2 (fun i=>(finProdFinEquiv.symm (x i)).1)*Y.2 (fun i=>(finProdFinEquiv.symm (x i)).2) = _
  rw [he,hf]
  change _ = X'.2 (fun i=>(finProdFinEquiv.symm (finProdFinEquiv (e i (finProdFinEquiv.symm (x i)).1,f i (finProdFinEquiv.symm (x i)).2))).1) *
    Y'.2 (fun i=>(finProdFinEquiv.symm (finProdFinEquiv (e i (finProdFinEquiv.symm (x i)).1,f i (finProdFinEquiv.symm (x i)).2))).2)
  simp only [Equiv.symm_apply_apply]

theorem reindex_copies (r : Nat) {X Y : Tensor I} (h : Reindex X Y) : Reindex (copies r X) (copies r Y) := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun i=>finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (e i)).trans finProdFinEquiv),?_⟩
  intro x
  simp only [copies, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_apply_apply, Equiv.refl_apply,Prod.map_fst,Prod.map_snd]
  split <;> simp_all only [if_pos,if_neg,he]

theorem reindex_power {X Y : Tensor I} (h : Reindex X Y) (n : Nat) :
    Reindex (tensorPower X n) (tensorPower Y n) := by
  induction n with
  | zero => exact reindex_refl _
  | succ n ih => exact reindex_tp ih h

theorem reindex_assoc (X Y Z : Tensor I) : Reindex (tp (tp X Y) Z) (tp X (tp Y Z)) := by
  refine ⟨fun i=>flattenLabel (X.1 i) (Y.1 i) (Z.1 i),?_⟩
  intro x
  have he (i : I) : x i=finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (x i)).1).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm (x i)).1).2),(finProdFinEquiv.symm (x i)).2) := by
    rw [Prod.mk.eta,Equiv.apply_symm_apply,Prod.mk.eta]
    exact (finProdFinEquiv.apply_symm_apply (x i)).symm
  let a (i : I) := (finProdFinEquiv.symm (finProdFinEquiv.symm (x i)).1).1
  let b (i : I) := (finProdFinEquiv.symm (finProdFinEquiv.symm (x i)).1).2
  let c (i : I) := (finProdFinEquiv.symm (x i)).2
  have hF (i : I) : flattenLabel (X.1 i) (Y.1 i) (Z.1 i) (x i)=finProdFinEquiv (a i,finProdFinEquiv (b i,c i)) := by
    rw [he i]
    exact flattenLabel_mk _ _ _
  simp only [tp,SpectralCompact.tensorProduct,hF,Equiv.symm_apply_apply]
  change X.2 a*Y.2 b*Z.2 c=X.2 a*(Y.2 b*Z.2 c)
  ring

theorem reindex_comm (X Y : Tensor I) : Reindex (tp X Y) (tp Y X) := by
  refine ⟨fun i=>finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),?_⟩
  intro x
  simp only [tp,SpectralCompact.tensorProduct,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodComm_apply]
  exact mul_comm _ _

theorem reindex_one (X : Tensor I) : Reindex (tp X one) X := by
  refine ⟨fun i=>finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin (X.1 i)) (Fin 1)),?_⟩
  intro x
  change X.2 (fun i=>(finProdFinEquiv.symm (x i)).1)*1 = _
  rw [mul_one]
  rfl

theorem reindex_one_left (X : Tensor I) : Reindex (tp one X) X :=
  reindex_trans (reindex_comm _ _) (reindex_one _)

theorem reindex_swap (X Y U V : Tensor I) :
    Reindex (tp (tp X Y) (tp U V)) (tp (tp X U) (tp Y V)) := by
  apply reindex_trans (reindex_assoc X Y (tp U V))
  apply reindex_trans (reindex_tp (reindex_refl X) (reindex_symm (reindex_assoc Y U V)))
  apply reindex_trans (reindex_tp (reindex_refl X) (reindex_tp (reindex_comm Y U) (reindex_refl V)))
  apply reindex_trans (reindex_tp (reindex_refl X) (reindex_assoc U Y V))
  exact reindex_symm (reindex_assoc X U (tp Y V))

theorem reindex_pow_product (X Y : Tensor I) (n : Nat) :
    Reindex (tensorPower (tp X Y) n) (tp (tensorPower X n) (tensorPower Y n)) := by
  induction n with
  | zero => exact reindex_symm (reindex_one one)
  | succ n ih =>
    exact reindex_trans (reindex_tp ih (reindex_refl _)) (reindex_swap _ _ _ _)

theorem reindex_pow_add (X : Tensor I) (n m : Nat) :
    Reindex (tensorPower X (n+m)) (tp (tensorPower X n) (tensorPower X m)) := by
  induction m with
  | zero => exact reindex_symm (reindex_one _)
  | succ m ih =>
    exact reindex_trans (reindex_tp ih (reindex_refl _)) (reindex_assoc _ _ _)

theorem reindex_pow_mul (X : Tensor I) (n m : Nat) :
    Reindex (tensorPower X (n*m)) (tensorPower (tensorPower X n) m) := by
  induction m with
  | zero => exact reindex_refl _
  | succ m ih =>
    rw [Nat.mul_succ]
    exact reindex_trans (reindex_pow_add _ _ _) (reindex_tp ih (reindex_refl _))

theorem copies_eq_tp_D (r : Nat) (X : Tensor I) :
    copies r X = tp (SpectralCompact.D (k:=Rat) (J:=I) r) X := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext x
    unfold copies tp SpectralCompact.tensorProduct SpectralCompact.D
    dsimp only
    split <;> simp_all

theorem reindex_copies_product (r : Nat) (X U : Tensor I) :
    Reindex (copies r (tp X U)) (tp (copies r X) U) := by
  rw [copies_eq_tp_D,copies_eq_tp_D]
  exact reindex_symm (reindex_assoc _ _ _)

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem apply_reindex {d d' e e' : I→Nat} (u : Coordinates d→Rat)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat)
    (sd : ∀ i, Fin (d' i) ≃ Fin (d i)) (se : ∀ i, Fin (e' i) ≃ Fin (e i))
    (y : Coordinates e') :
    applyMaps (fun x : Coordinates d'=>u (fun i=>sd i (x i)))
      (fun i row col=>A i (se i row) (sd i col)) y =
    applyMaps u A (fun i=>se i (y i)) := by
  unfold applyMaps
  apply Fintype.sum_equiv (Equiv.piCongrRight sd)
  intro x
  rfl

theorem test_reindex {X Y X' Y' : Tensor I} (hX : Reindex X' X) (hY : Reindex Y' Y)
    (h : test X Y) : test X' Y' := by
  intro ε he c hc
  obtain ⟨C,N,hC⟩ := h ε he c hc
  refine ⟨C,N,?_⟩
  intro n hn
  obtain ⟨r,hr,A,hA,G,L,hG,hL,hEq⟩ := hC n hn
  obtain ⟨se,hse⟩ := reindex_power hX n
  obtain ⟨sd,hsd⟩ := reindex_copies r (reindex_power hY n)
  refine ⟨r,hr,(fun i row col=>A i (se i row) (sd i col)),(fun i row col=>hA i _ _),
    (fun x=>G (fun i=>se i (x i))),(fun x=>L (fun i=>se i (x i))),?_,?_,?_⟩
  · intro x; exact hG _
  · intro x; exact hL _
  · intro x
    rw [hse,hEq]
    have he : (copies r (tensorPower Y' n)).2=fun x=>(copies r (tensorPower Y n)).2 (fun i=>sd i (x i)) := funext hsd
    rw [he,apply_reindex]

theorem integral_one : integral (one : Tensor I) := by
  intro x
  exact ⟨1,by rfl⟩

theorem integral_tp {U V : Tensor I} (hu : integral U) (hv : integral V) : integral (tp U V) := by
  intro x
  obtain ⟨a,ha⟩ := hu (fun i=>(finProdFinEquiv.symm (x i)).1)
  obtain ⟨b,hb⟩ := hv (fun i=>(finProdFinEquiv.symm (x i)).2)
  refine ⟨a*b,?_⟩
  change U.2 _*V.2 _=_
  rw [ha,hb,Int.cast_mul]

theorem integral_power {U : Tensor I} (hu : integral U) (n : Nat) : integral (tensorPower U n) := by
  induction n with
  | zero => exact integral_one
  | succ n ih => exact integral_tp ih hu

def tpMaps {d e : I→Nat} (U : Tensor I)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (i : I) :
    Matrix (Fin (e i*U.1 i)) (Fin (d i*U.1 i)) Rat := fun y x =>
  if (finProdFinEquiv.symm y).2=(finProdFinEquiv.symm x).2 then
    A i (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 else 0

theorem height_zero (C : Nat) : dyadicHeight C 0 := by
  refine ⟨⟨0,by simp⟩,?_,?_⟩
  · simp only [Rat.den_zero]; exact Nat.succ_le_of_lt (by positivity)
  · simp

theorem tpMaps_height {d e : I→Nat} (U : Tensor I)
    (A : ∀ i, Matrix (Fin (e i)) (Fin (d i)) Rat) (C : Nat)
    (h : ∀ i row col,dyadicHeight C (A i row col)) (i : I) (row col) :
    dyadicHeight C (tpMaps U A i row col) := by
  unfold tpMaps
  split
  · exact h _ _ _
  · exact height_zero _

theorem tpMaps_exact (V X U : Tensor I)
    (A : ∀ i, Matrix (Fin (X.1 i)) (Fin (V.1 i)) Rat)
    (u : Coordinates V.1→Rat) (y : Coordinates (tp X U).1) :
    applyMaps (fun z : Coordinates (tp V U).1=>u (fun i=>(finProdFinEquiv.symm (z i)).1)*
      U.2 (fun i=>(finProdFinEquiv.symm (z i)).2)) (tpMaps U A) y =
      applyMaps u A (fun i=>(finProdFinEquiv.symm (y i)).1) * U.2 (fun i=>(finProdFinEquiv.symm (y i)).2) := by
  let b : Coordinates U.1 := fun i=>(finProdFinEquiv.symm (y i)).2
  let emb : Coordinates V.1 ↪ Coordinates (tp V U).1 := ⟨fun x i=>finProdFinEquiv (x i,b i),by
    intro a b h
    funext i
    have he := congrArg (fun x : Coordinates (tp V U).1=>(finProdFinEquiv.symm (x i)).1) h
    simpa only [Equiv.symm_apply_apply] using he⟩
  unfold applyMaps
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image emb.injective.injOn]
    simp only [emb,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,tpMaps,b,if_pos rfl,ite_true,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  · intro x hx hn
    have he : ∃ i,(finProdFinEquiv.symm (x i)).2≠b i := by
      by_contra! h
      apply hn
      refine Finset.mem_image.mpr ⟨fun i=>(finProdFinEquiv.symm (x i)).1,Finset.mem_univ _,?_⟩
      funext i
      change finProdFinEquiv ((finProdFinEquiv.symm (x i)).1,b i)=x i
      rw [← h i,Prod.mk.eta,Equiv.apply_symm_apply]
    obtain ⟨i,hi⟩ := he
    have hp : ∏ j : I,tpMaps U A j (y j) (x j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi))
    rw [hp,mul_zero]

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

def Witness (X Y : Tensor I) (r H q : Nat) : Prop :=
  ∃ A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r Y).1 i)) Rat,
    (∀ i row col,dyadicHeight H (A i row col)) ∧
    ∃ G L : Coordinates X.1→Rat,
      (∀ x,∃ z : Int,G x=(2:Rat)^q*(z:Rat)) ∧
      (∀ x,|L x|≤((2:Rat)^q)⁻¹) ∧
      (∀ x,X.2 x=applyMaps (copies r Y).2 A x+G x+L x)

theorem witness_reindex {X Y X' Y' : Tensor I} {r H q : Nat} (hX : Reindex X' X) (hY : Reindex Y' Y)
    (h : Witness X Y r H q) : Witness X' Y' r H q := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := h
  obtain ⟨se,hse⟩ := hX
  obtain ⟨sd,hsd⟩ := reindex_copies r hY
  refine ⟨fun i row col=>A i (se i row) (sd i col),fun i row col=>hA i _ _,
    fun x=>G (fun i=>se i (x i)),fun x=>L (fun i=>se i (x i)),?_,?_,?_⟩
  · intro x; exact hG _
  · intro x; exact hL _
  · intro x
    rw [hse,hEq]
    have he : (copies r Y').2=fun x=>(copies r Y).2 (fun i=>sd i (x i)) := funext hsd
    rw [he,apply_reindex]

theorem witness_product {X Y U : Tensor I} {r H q k : Nat}
    (h : Witness X Y r H (q+k)) (hi : integral U) (hb : ∀ z,|U.2 z|≤(2:Rat)^k) :
    Witness (tp X U) (tp Y U) r H q := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := h
  obtain ⟨es,hes⟩ := reindex_copies_product r Y U
  let B (i : I) : Matrix (Fin ((tp X U).1 i)) (Fin ((copies r (tp Y U)).1 i)) Rat :=
    fun y x=>tpMaps U A i y (es i x)
  let g (z : Coordinates (tp X U).1) :=
    G (fun i=>(finProdFinEquiv.symm (z i)).1)*U.2 (fun i=>(finProdFinEquiv.symm (z i)).2)
  let l (z : Coordinates (tp X U).1) :=
    L (fun i=>(finProdFinEquiv.symm (z i)).1)*U.2 (fun i=>(finProdFinEquiv.symm (z i)).2)
  refine ⟨B,fun i x y=>tpMaps_height U A H hA i x _,g,l,?_,?_,?_⟩
  · intro z
    obtain ⟨a,ha⟩ := hG (fun i=>(finProdFinEquiv.symm (z i)).1)
    obtain ⟨b,hb'⟩ := hi (fun i=>(finProdFinEquiv.symm (z i)).2)
    refine ⟨(2:Int)^k*a*b,?_⟩
    unfold g
    rw [ha,hb',pow_add]
    push_cast
    ring
  · intro z
    unfold l
    rw [abs_mul]
    calc _ ≤ ((2:Rat)^(q+k))⁻¹*(2:Rat)^k := mul_le_mul (hL _) (hb _) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  · intro z
    change X.2 _*U.2 _ = _
    rw [hEq]
    have he : (copies r (tp Y U)).2 = fun x=>(tp (copies r Y) U).2 (fun i=>es i (x i)) := funext hes
    have hmap : applyMaps (copies r (tp Y U)).2 B z =
        applyMaps (tp (copies r Y) U).2 (tpMaps U A) z := by
      rw [he]
      exact apply_reindex (tp (copies r Y) U).2 (tpMaps U A) es (fun _=>Equiv.refl _) z
    rw [hmap]
    have Hexact : applyMaps (tp (copies r Y) U).2 (tpMaps U A) z = applyMaps (copies r Y).2 A (fun i=>(finProdFinEquiv.symm (z i)).1)*U.2 (fun i=>(finProdFinEquiv.symm (z i)).2) := tpMaps_exact (copies r Y) X U A (copies r Y).2 z
    rw [Hexact]
    unfold g l
    ring

theorem test_fixed_product (X Y U : Tensor I) (h : test X Y) (hi : integral U) :
    test (tp X U) (tp Y U) := by
  obtain ⟨B,_,hB⟩ := exists_power_bound U
  intro ε he c hc
  obtain ⟨C,N,hC⟩ := h ε he (c+B) (by omega)
  refine ⟨C,N,?_⟩
  intro n hn
  obtain ⟨r,hr,h⟩ := hC n hn
  have hw : Witness (tensorPower X n) (tensorPower Y n) r (C*n) (c*n+B*n) := by
    rw [← Nat.add_mul]
    exact h
  have H := witness_product hw (integral_power hi n) (power_entry_bound U B hB n)
  have H' := witness_reindex (reindex_pow_product X U n) (reindex_pow_product Y U n) H
  exact ⟨r,hr,H'⟩

theorem modular_fixed_product [Nonempty I] (X Y U : Tensor I) (h : modular X Y) :
    modular (tp X U) (tp Y U) := by
  obtain ⟨a,ha,hi⟩ := integral_scale_exists U
  have ht := test_fixed_product X Y (scale a U) ((modular_ordinary_test X Y).mp h) hi
  have hm := (modular_ordinary_test _ _).mpr ht
  have h1 := SeparationTensorBridge.equiv_tp _ _ _ _
    ⟨SeparationTensorBridge.restrict_refl X,SeparationTensorBridge.restrict_refl X⟩ (scale_equiv a ha U)
  have h2 := SeparationTensorBridge.equiv_tp _ _ _ _
    ⟨SeparationTensorBridge.restrict_refl Y,SeparationTensorBridge.restrict_refl Y⟩ (scale_equiv a ha U)
  exact (modular_class _ _ _ _ (Quot.sound h1).symm (Quot.sound h2).symm).mp hm

theorem modular_product [Nonempty I] (X Y U V : Tensor I) (h : modular X Y) (h' : modular U V) :
    modular (tp X U) (tp Y V) := by
  have h1 := modular_fixed_product X Y U h
  have h2 := modular_fixed_product U V Y h'
  have h2' := (modular_class _ _ _ _ (Quot.sound (StrictTensor.tp_comm_equiv U Y)) (Quot.sound (StrictTensor.tp_comm_equiv V Y))).mp h2
  exact modular_trans _ _ _ h1 h2'

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem D_product (r s : Nat) :
    tp (SpectralCompact.D (k:=Rat) (J:=I) r) (SpectralCompact.D (k:=Rat) (J:=I) s) = SpectralCompact.D (r*s) := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext x
    change (if h : ∀ i j : I,(finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1 then (1:Rat) else 0) *
      (if h : ∀ i j : I,(finProdFinEquiv.symm (x i)).2=(finProdFinEquiv.symm (x j)).2 then (1:Rat) else 0) =
      if h : ∀ i j : I,x i=x j then 1 else 0
    have he : (∀ i j : I,x i=x j) ↔
        (∀ i j : I,(finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1) ∧
        (∀ i j : I,(finProdFinEquiv.symm (x i)).2=(finProdFinEquiv.symm (x j)).2) := by
      constructor
      · intro h; exact ⟨fun i j=>congrArg (fun a=>(finProdFinEquiv.symm a).1) (h i j),fun i j=>congrArg (fun a=>(finProdFinEquiv.symm a).2) (h i j)⟩
      · rintro ⟨h,h'⟩ i j
        apply finProdFinEquiv.symm.injective
        exact Prod.ext (h i j) (h' i j)
    by_cases h1 : ∀ i j : I,(finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1
    · by_cases h2 : ∀ i j : I,(finProdFinEquiv.symm (x i)).2=(finProdFinEquiv.symm (x j)).2
      · rw [dif_pos h1,dif_pos h2,dif_pos (he.mpr ⟨h1,h2⟩)]; norm_num
      · rw [dif_pos h1,dif_neg h2,dif_neg (fun h=>h2 (he.mp h).2)]; norm_num
    · rw [dif_neg h1,dif_neg (fun h=>h1 (he.mp h).1)]; norm_num

theorem reindex_product_copies (r s : Nat) (X Y : Tensor I) :
    Reindex (tp (copies r X) (copies s Y)) (copies (r*s) (tp X Y)) := by
  rw [copies_eq_tp_D,copies_eq_tp_D,copies_eq_tp_D,← D_product r s]
  exact reindex_swap _ _ _ _

theorem reindex_power_copies (r : Nat) (Y : Tensor I) (n : Nat) :
    Reindex (tensorPower (copies r Y) n) (copies (r^n) (tensorPower Y n)) := by
  induction n with
  | zero =>
    change Reindex one (copies 1 one)
    rw [copies_eq_tp_D]
    have hD : (SpectralCompact.D (k:=Rat) (J:=I) 1) = one := by
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        funext x
        simp only [SpectralCompact.D,one,SpectralCompact.one]
        have h : ∀ i j : I,x i=x j := fun i j=>Subsingleton.elim (α:=Fin 1) (x i) (x j)
        rw [if_pos h]
    rw [hD]
    exact reindex_symm (reindex_one _)
  | succ n ih =>
    rw [pow_succ]
    exact reindex_trans (reindex_tp ih (reindex_refl _)) (reindex_product_copies _ _ _ _)

theorem reindex_copies_mul (r s : Nat) (Y : Tensor I) :
    Reindex (copies r (copies s Y)) (copies (r*s) Y) :=
  reindex_symm ⟨fun i=>flattenLabel r s (Y.1 i),copies_mul_entries r s Y⟩

def ExactWitness (X Y : Tensor I) (r H : Nat) : Prop :=
  ∃ A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r Y).1 i)) Rat,
    (∀ i row col,dyadicHeight H (A i row col)) ∧
    ∀ x,X.2 x=applyMaps (copies r Y).2 A x

theorem exactWitness_reindex {X Y X' Y' : Tensor I} {r H : Nat}
    (hX : Reindex X' X) (hY : Reindex Y' Y) (h : ExactWitness X Y r H) :
    ExactWitness X' Y' r H := by
  obtain ⟨A,hA,hEq⟩ := h
  obtain ⟨se,hse⟩ := hX
  obtain ⟨sd,hsd⟩ := reindex_copies r hY
  refine ⟨fun i row col=>A i (se i row) (sd i col),fun i row col=>hA i _ _,?_⟩
  intro x
  rw [hse,hEq]
  have he : (copies r Y').2=fun x=>(copies r Y).2 (fun i=>sd i (x i)) := funext hsd
  rw [he,apply_reindex]

theorem dyadic_mul {h k : Nat} {x y : Rat} (hx : dyadicHeight h x) (hy : dyadicHeight k y) :
    dyadicHeight (h+k) (x*y) := by
  apply grid_height (grid_mul (height_grid hx) (height_grid hy))
  rw [abs_mul,pow_add]
  exact mul_le_mul hx.2.2 hy.2.2 (abs_nonneg _) (by positivity)

theorem exactWitness_power {X Y : Tensor I} {r H : Nat}
    (h : ExactWitness X Y r H) (n : Nat) :
    ExactWitness (tensorPower X n) (tensorPower Y n) (r^n) (H*n) := by
  obtain ⟨A,hA,hEq⟩ := h
  have hp : ∀ n, ∃ B : ∀ i, Matrix (Fin ((tensorPower X n).1 i)) (Fin ((tensorPower (copies r Y) n).1 i)) Rat,
    (∀ i row col,dyadicHeight (H*n) (B i row col)) ∧
    ∀ x,(tensorPower X n).2 x=applyMaps (tensorPower (copies r Y) n).2 B x := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i _ _=>1,?_,?_⟩
      · intro i x y; refine ⟨⟨0,by simp⟩,by simp,by simp⟩
      · intro x; simp [applyMaps,SpectralCompact.one,tensorPower]
    | succ n ih =>
      obtain ⟨B,hB,hEqB⟩ := ih
      refine ⟨fun i row col=>B i (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1 *
          A i (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2,?_,?_⟩
      · intro i x y
        rw [Nat.mul_succ]
        exact dyadic_mul (hB _ _ _) (hA _ _ _)
      · exact tensor_map_exact _ _ _ _ B A hEqB hEq
  obtain ⟨B,hB,hEqB⟩ := hp n
  obtain ⟨e,he⟩ := reindex_symm (reindex_power_copies r Y n)
  refine ⟨fun i row col=>B i row (e i col),fun i row col=>hB i _ _,?_⟩
  intro x
  rw [hEqB]
  have he' : (copies (r^n) (tensorPower Y n)).2=fun y=>(tensorPower (copies r Y) n).2 (fun i=>e i (y i)) := funext he
  rw [he']
  exact (apply_reindex (tensorPower (copies r Y) n).2 B e (fun _=>Equiv.refl _) x).symm

theorem witness_macro_reindex {X Y : Tensor I} {m v r H q : Nat}
    (h : Witness (tensorPower X v) (tensorPower (copies m Y) v) r H q) :
    Witness (tensorPower X v) (tensorPower Y v) (r*m^v) H q := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := h
  have hRe : Reindex (copies (r*m^v) (tensorPower Y v)) (copies r (tensorPower (copies m Y) v)) :=
    reindex_trans (reindex_symm (reindex_copies_mul r (m^v) (tensorPower Y v)))
      (reindex_copies r (reindex_symm (reindex_power_copies m Y v)))
  obtain ⟨e,he⟩ := hRe
  refine ⟨fun i row col=>A i row (e i col),fun i row col=>hA i _ _,G,L,hG,hL,?_⟩
  intro x
  rw [hEq]
  have he' := funext he
  rw [he']
  have H := apply_reindex (copies r (tensorPower (copies m Y) v)).2 A e (fun _=>Equiv.refl _) x
  exact congrArg (fun z=>z+G x+L x) H.symm

end
end ModOrder

namespace ModOrder
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem witness_mono {X Y : Tensor I} {r H H' q q' : Nat} (hH : H≤H') (hq : q'≤q)
    (h : Witness X Y r H q) : Witness X Y r H' q' := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := h
  refine ⟨A,?_,G,L,?_,?_,hEq⟩
  · intro i row col
    have hh := hA i row col
    exact grid_height (grid_mono hH (height_grid hh)) (hh.2.2.trans (pow_le_pow_right₀ (by norm_num) hH))
  · intro x
    obtain ⟨z,hz⟩ := hG x
    refine ⟨(2:Int)^(q-q')*z,?_⟩
    rw [hz,Int.cast_mul,Int.cast_pow]
    norm_num
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hq]
  · intro x
    exact (hL x).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hq))

theorem witness_exact_product {X Y U V : Tensor I} {r s H K q k : Nat}
    (h : Witness X Y r H (q+k)) (h' : ExactWitness U V s K)
    (hi : integral U) (hb : ∀ z,|U.2 z|≤(2:Rat)^k) :
    Witness (tp X U) (tp Y V) (r*s) (H+K) q := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := h
  obtain ⟨B,hB,hU⟩ := h'
  obtain ⟨es,hes⟩ := reindex_symm (reindex_product_copies r s Y V)
  let C (i : I) : Matrix (Fin ((tp X U).1 i)) (Fin ((tp (copies r Y) (copies s V)).1 i)) Rat :=
    fun y x=>A i (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 *
      B i (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2
  let D (i : I) : Matrix (Fin ((tp X U).1 i)) (Fin ((copies (r*s) (tp Y V)).1 i)) Rat :=
    fun y x=>C i y (es i x)
  let g (z : Coordinates (tp X U).1) :=
    G (fun i=>(finProdFinEquiv.symm (z i)).1)*U.2 (fun i=>(finProdFinEquiv.symm (z i)).2)
  let l (z : Coordinates (tp X U).1) :=
    L (fun i=>(finProdFinEquiv.symm (z i)).1)*U.2 (fun i=>(finProdFinEquiv.symm (z i)).2)
  refine ⟨D,fun i y x=>dyadic_mul (hA _ _ _) (hB _ _ _),g,l,?_,?_,?_⟩
  · intro z
    obtain ⟨a,ha⟩ := hG (fun i=>(finProdFinEquiv.symm (z i)).1)
    obtain ⟨b,hb'⟩ := hi (fun i=>(finProdFinEquiv.symm (z i)).2)
    refine ⟨(2:Int)^k*a*b,?_⟩
    unfold g
    rw [ha,hb',pow_add]
    push_cast
    ring
  · intro z
    unfold l
    rw [abs_mul]
    calc _ ≤ ((2:Rat)^(q+k))⁻¹*(2:Rat)^k := mul_le_mul (hL _) (hb _) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  · intro z
    let X0 : Tensor I := ⟨X.1,applyMaps (copies r Y).2 A⟩
    have H0 := tensor_map_exact (copies r Y) (copies s V) X0 U A B (fun _=>rfl) hU z
    have he : (copies (r*s) (tp Y V)).2=fun x=>(tp (copies r Y) (copies s V)).2 (fun i=>es i (x i)) := funext hes
    have hm : applyMaps (copies (r*s) (tp Y V)).2 D z=applyMaps (tp (copies r Y) (copies s V)).2 C z := by
      rw [he]
      exact apply_reindex _ C es (fun _=>Equiv.refl _) z
    change X.2 _*U.2 _=_
    rw [hEq,hm]
    change (tp X0 U).2 z=applyMaps (tp (copies r Y) (copies s V)).2 C z at H0
    rw [← H0]
    unfold X0 g l tp SpectralCompact.tensorProduct
    ring

theorem macro_absorb (X Y : Tensor I) (hX : integral X)
    (hmacro : ∀ ε : Real, 0 < ε → ∃ s m : Nat, 0 < s ∧ 0 < m ∧
      (m:Real)≤Real.rpow 2 (ε*(s:Real)/3) ∧
      test (tensorPower X s) (copies m (tensorPower Y s)))
    (residual : ∃ R H : Nat,0 < R ∧ ExactWitness X Y R H) :
    test X Y := by
  obtain ⟨R,H,hR,hRes⟩ := residual
  obtain ⟨B,_,hB⟩ := exists_power_bound X
  intro ε hε c hc
  obtain ⟨s,m,hs,hm,hmb,hblock⟩ := hmacro ε hε
  let δ : Real := ε*(s:Real)/3
  have hδ : 0 < δ := by positivity
  let q' := 2*c*s+B*s+1
  obtain ⟨C,N,hCN⟩ := hblock δ hδ q' (by unfold q'; omega)
  obtain ⟨T,hT⟩ := exists_nat_ge ((3:Real)*(R*s:Nat)/ε)
  let N' := max (s*(N+1)) (T+s)
  refine ⟨C+H*s,N',?_⟩
  intro n hn
  let v := n/s
  let j := n%s
  have hj : j < s := Nat.mod_lt n hs
  have hnEq : n=s*v+j := (Nat.mod_add_div n s).symm.trans (Nat.add_comm _ _)
  have hv : N+1≤v := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    have h : s*(N+1)≤n := le_trans (le_max_left _ _) hn
    simpa [Nat.mul_comm] using h
  have hv1 : 1≤v := by omega
  obtain ⟨t,ht,h⟩ := hCN v (by omega)
  have hw : Witness (tensorPower (tensorPower X s) v)
      (tensorPower (copies m (tensorPower Y s)) v) t (C*v) (q'*v) := h
  have hw1 := witness_macro_reindex hw
  have hw2 := witness_reindex (reindex_pow_mul X s v) (reindex_pow_mul Y s v) hw1
  have hq : c*n+B*j≤q'*v := by
    rw [hnEq]
    unfold q'
    have h1 : c*j≤c*s*v := (Nat.mul_le_mul_left c hj.le).trans (by simpa using Nat.mul_le_mul_left (c*s) hv1)
    have h2 : B*j≤B*s*v := (Nat.mul_le_mul_left B hj.le).trans (by simpa using Nat.mul_le_mul_left (B*s) hv1)
    nlinarith
  have hw3 := witness_mono (le_refl (C*v)) hq hw2
  have hw4 := witness_exact_product hw3 (exactWitness_power hRes j)
    (integral_power hX j) (power_entry_bound X B hB j)
  have hw5 := witness_reindex (reindex_pow_add X (s*v) j) (reindex_pow_add Y (s*v) j) hw4
  have hw6 : Witness (tensorPower X n) (tensorPower Y n) (t*m^v*R^j) (C*v+H*j) (c*n) := by
    simpa only [← hnEq] using hw5
  have hheight : C*v+H*j≤(C+H*s)*n := by
    have hvn : v≤n := Nat.div_le_self _ _
    have hns : 1≤n := by omega
    nlinarith [Nat.mul_le_mul_left C hvn,Nat.mul_le_mul_left H hj.le,Nat.mul_le_mul_left (H*s) hns]
  have hw7 := witness_mono hheight (le_refl (c*n)) hw6
  refine ⟨t*m^v*R^j,?_,hw7⟩
  have hpart : ((s*v:Nat):Real)≤n := by exact_mod_cast (show s*v≤n by omega)
  have htv : (t:Real)≤Real.rpow 2 (δ*(v:Real)) := ht
  have hmv : ((m^v:Nat):Real)≤Real.rpow 2 (δ*(v:Real)) := by
    rw [Nat.cast_pow]
    calc _ ≤ (Real.rpow 2 δ)^v := pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa [δ] using hmb) _
      _ = _ := (Real.rpow_mul_natCast (x:=2) (by norm_num) δ v).symm
  have hRj : ((R^j:Nat):Real)≤Real.rpow 2 (ε*(n:Real)/3) := by
    have H1 : R^j≤2^(R*s) := by
      calc _≤(2^R)^j := Nat.pow_le_pow_left (nat_le_pow2 R) _
        _ = 2^(R*j) := by rw [pow_mul]
        _≤_ := pow_le_pow_right₀ (by norm_num : (1:Nat)≤2) (Nat.mul_le_mul_left R hj.le)
    have H2 : (R*s:Nat)≤ ε*(n:Real)/3 := by
      have ht' : (T:Real)≤n := by exact_mod_cast (show T≤n by omega)
      have ht'' := (div_le_iff₀ hε).mp (hT.trans ht')
      linarith
    calc ((R^j:Nat):Real) ≤ (2:Real)^(R*s) := by exact_mod_cast H1
      _ = Real.rpow 2 (R*s:Nat) := (Real.rpow_natCast _ _).symm
      _≤_ := Real.rpow_le_rpow_of_exponent_le (by norm_num) H2
  rw [Nat.cast_mul,Nat.cast_mul]
  have hp : 0≤Real.rpow 2 (δ*(v:Real)) := Real.rpow_nonneg (by norm_num) _
  have hpair := mul_le_mul htv hmv (Nat.cast_nonneg _) hp
  have htotal := mul_le_mul hpair hRj (Nat.cast_nonneg _) (mul_nonneg hp hp)
  calc _ ≤ (Real.rpow 2 (δ*(v:Real)) *Real.rpow 2 (δ*(v:Real)))*Real.rpow 2 (ε*(n:Real)/3) := htotal
       _ = Real.rpow 2 (δ*(v:Real)+δ*(v:Real)+ε*(n:Real)/3) := by
         have h1 := (Real.rpow_add (x:=2) (by norm_num) (δ*(v:Real)) (δ*(v:Real))).symm
         change Real.rpow 2 (δ*(v:Real))*Real.rpow 2 (δ*(v:Real))=Real.rpow 2 (δ*(v:Real)+δ*(v:Real)) at h1
         rw [h1]
         exact (Real.rpow_add (x:=2) (by norm_num) _ _).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by unfold δ; push_cast at hpart; nlinarith [mul_le_mul_of_nonneg_left hpart hε.le])

end
end ModOrder

end ProductProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace ModPrimitive
open ModOrder
open scoped BigOperators
noncomputable section
open Classical
variable {I : Type*} [Fintype I] [Nonempty I]
def Primitive (Y : Tensor I) : Prop :=
  ∃ z : Coordinates Y.1 → ℤ, (∀ x, Y.2 x=(z x:ℚ)) ∧ (Finset.univ.gcd z)=1
theorem primitive_bezout (Y : Tensor I) (h : Primitive Y) :
    ∃ b : Coordinates Y.1→ℤ, ∑ z, Y.2 z * (b z:ℚ)=1 := by
  obtain ⟨v,hv,hg⟩ := h
  obtain ⟨b,hb⟩ := Finset.gcd_eq_sum_mul Finset.univ v
  refine ⟨b,?_⟩
  rw [hg] at hb
  simp only [hv,← Int.cast_mul,← Int.cast_sum]
  rw [← hb]
  norm_num

variable (X Y : Tensor I)
abbrev Labels := (Coordinates X.1 × Coordinates Y.1) ⊕ Unit
abbrev R := Fintype.card (Labels X Y)
def E : Labels X Y ≃ Fin (R X Y) := Fintype.equivFin _
def part : I := Classical.choice ‹Nonempty I›
def decode (i : I) (col : Fin ((copies (R X Y) Y).1 i)) : Labels X Y × Fin (Y.1 i) :=
  ((E X Y).symm (finProdFinEquiv.symm col).1,(finProdFinEquiv.symm col).2)
def maps (b : Coordinates Y.1 → ℤ) (i : I) :
    Matrix (Fin (X.1 i)) (Fin ((copies (R X Y) Y).1 i)) ℚ :=
  fun row col =>
    match (decode X Y i col).1 with
    | .inl (q,z) =>
      if row = q i ∧ (decode X Y i col).2=z i then
        if i=part then X.2 q * (b z:ℚ) else 1
      else 0
    | .inr _ => 0
def encode (y : Coordinates X.1) (z : Coordinates Y.1) : Coordinates (copies (R X Y) Y).1 :=
  fun i => finProdFinEquiv (E X Y (.inl (y,z)),z i)
theorem encode_decode (y : Coordinates X.1) (z : Coordinates Y.1) (i : I) :
    decode X Y i (encode X Y y z i)=(.inl (y,z),z i) := by simp [decode,encode]
theorem encode_inj (y : Coordinates X.1) : Function.Injective (encode X Y y) := by
  intro z z' h
  funext i
  have hh := congrArg (fun x => (decode X Y i (x i)).2) h
  simpa only [encode_decode] using hh
theorem maps_integral (hX : integral X) (b : Coordinates Y.1→ℤ) :
    ∀ i row col, ∃ n : ℤ, maps X Y b i row col=(n:ℚ) := by
  intro i row col
  unfold maps
  split
  · rename_i q z h
    split
    · split
      · obtain ⟨n,hn⟩ := hX q
        exact ⟨n*b z,by simp [hn]⟩
      · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  · exact ⟨0,by norm_num⟩
theorem maps_eval (b : Coordinates Y.1→ℤ) (hb : ∑ z, Y.2 z * (b z:ℚ)=1)
    (y : Coordinates X.1) : applyMaps (copies (R X Y) Y).2 (maps X Y b) y=X.2 y := by
  classical
  let emb : Coordinates Y.1 ↪ Coordinates (copies (R X Y) Y).1 := ⟨encode X Y y, encode_inj X Y y⟩
  unfold applyMaps
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image emb.injective.injOn]
    have hterm (z : Coordinates Y.1) :
        (copies (R X Y) Y).2 (emb z) * ∏ i, maps X Y b i (y i) (emb z i) =
          X.2 y * (Y.2 z * (b z:ℚ)) := by
      have hcopy : (copies (R X Y) Y).2 (emb z)=Y.2 z := by
        rw [copies_entries]
        change copyEntry (R X Y) Y.2 (encode X Y y z)=Y.2 z
        unfold copyEntry
        simp only [encode,Equiv.symm_apply_apply]
        simp
      rw [hcopy]
      have hmap (i : I) : maps X Y b i (y i) (emb z i) = if i=part then X.2 y * (b z:ℚ) else 1 := by
        unfold maps
        change (match (decode X Y i (encode X Y y z i)).1 with
          | .inl (q,z') => if y i=q i ∧ (decode X Y i (encode X Y y z i)).2=z' i then
              if i=part then X.2 q * (b z':ℚ) else 1
            else 0
          | .inr _ => 0) = _
        rw [encode_decode]
        simp
      simp_rw [hmap]
      rw [Finset.prod_ite_eq',if_pos (Finset.mem_univ _)]
      ring
    simp_rw [hterm,← Finset.mul_sum,hb,mul_one]
  · intro v hv hnot
    by_cases hs : ∀ i j : I, (finProdFinEquiv.symm (v i)).1 = (finProdFinEquiv.symm (v j)).1
    · let p := part (I:=I)
      have hl : ∀ i, (decode X Y i (v i)).1=(decode X Y p (v p)).1 := fun i=> congrArg (E X Y).symm (hs i p)
      cases hq : (decode X Y p (v p)).1 with
      | inr u =>
        have hp : maps X Y b p (y p) (v p)=0 := by unfold maps; rw [hq]
        rw [Finset.prod_eq_zero (Finset.mem_univ p) hp,mul_zero]
      | inl q =>
        rcases q with ⟨out,z⟩
        have hc : ∃ i, ¬ (y i=out i ∧ (decode X Y i (v i)).2=z i) := by
          by_contra! hh
          apply hnot
          refine Finset.mem_image.mpr ⟨z, Finset.mem_univ _,?_⟩
          have hy : y=out := funext (fun i=>(hh i).1)
          funext i
          change encode X Y y z i=v i
          apply finProdFinEquiv.symm.injective
          simp only [encode,Equiv.symm_apply_apply]
          apply Prod.ext
          · have he := congrArg (E X Y) ((hl i).trans hq)
            simpa [decode,← hy] using he.symm
          · exact (hh i).2.symm
        obtain ⟨i,hi⟩ := hc
        have hz : maps X Y b i (y i) (v i)=0 := by
          unfold maps
          rw [(hl i).trans hq]
          exact if_neg hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
    · have hz : (copies (R X Y) Y).2 v=0 := if_neg hs
      rw [hz,zero_mul]
theorem construct_integral (hX : integral X) (hY : Primitive Y) :
    ∃ r : Nat, 0<r ∧ ∃ A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r Y).1 i)) ℚ,
      (∀ i row col, ∃ n : ℤ, A i row col=(n:ℚ)) ∧
      ∀ x, X.2 x=applyMaps (copies r Y).2 A x := by
  obtain ⟨b,hb⟩ := primitive_bezout Y hY
  exact ⟨R X Y, Fintype.card_pos_iff.mpr ⟨Sum.inr ()⟩,maps X Y b,maps_integral X Y hX b,
    fun x=>(maps_eval X Y b hb x).symm⟩
theorem primitive_scale (Y : Tensor I) (hY : Y.2 ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ Primitive (scale q Y) := by
  obtain ⟨a,ha,hint⟩ := integral_scale_exists Y
  choose v hv using hint
  have hv' : ∃ x, x ∈ Finset.univ ∧ v x ≠ 0 := by
    by_contra! hh
    apply hY
    funext x
    have hz := hv x
    rw [hh x (Finset.mem_univ x),Int.cast_zero] at hz
    change a*Y.2 x=0 at hz
    exact (mul_eq_zero.mp hz).resolve_left ha
  let g : ℤ := Finset.univ.gcd v
  have hg : g ≠ 0 := by
    intro hh
    obtain ⟨x,hx,hvx⟩ := hv'
    exact hvx ((Finset.gcd_eq_zero_iff.mp hh) x hx)
  have hd (x : Coordinates Y.1) : g ∣ v x := Finset.gcd_dvd (Finset.mem_univ x)
  choose z hz using hd
  have hgcd : Finset.univ.gcd z=1 := Finset.extract_gcd' _ _ hv' (fun x _=>hz x)
  have hgq : (g:ℚ) ≠ 0 := by exact_mod_cast hg
  refine ⟨a/(g:ℚ),div_ne_zero ha hgq,z,?_,hgcd⟩
  intro x
  have hvx := hv x
  change a*Y.2 x=(v x:ℚ) at hvx
  have hzx : (v x:ℚ)=(g:ℚ)*(z x:ℚ) := by exact_mod_cast hz x
  change a/(g:ℚ)*Y.2 x=_
  rw [div_mul_eq_mul_div,hvx,hzx,mul_div_cancel_left₀ _ hgq]
theorem construct_height (hX : integral X) (hY : Primitive Y) :
    ∃ r H : Nat, 0<r ∧ ∃ A : ∀ i, Matrix (Fin (X.1 i)) (Fin ((copies r Y).1 i)) ℚ,
      (∀ i row col, dyadicHeight H (A i row col)) ∧
      ∀ x, X.2 x=applyMaps (copies r Y).2 A x := by
  obtain ⟨r,hr,A,hi,he⟩ := construct_integral X Y hX hY
  obtain ⟨H,hH⟩ := maps_bound_exists A
  refine ⟨r,H,hr,A,?_,he⟩
  intro i row col
  apply grid_height _ (hH i row col)
  apply grid_mono (Nat.zero_le H)
  obtain ⟨n,hn⟩ := hi i row col
  exact ⟨n,by simpa using hn⟩
end
end ModPrimitive

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace ModWords
open SpectralCompact ModOrder
open scoped BigOperators
noncomputable section
open Classical
variable {I : Type*} [Fintype I] [Nonempty I]
def powerLocal (U : Tensor I) (i : I) : (n : Nat) →
    Fin ((tensorPower U n).1 i) ≃ (Fin n→Fin (U.1 i))
  | 0 => ⟨fun _ t=>Fin.elim0 t,fun _=> (show Fin 1 from 0),fun x=>by change (0:Fin 1)=x; exact Subsingleton.elim _ _,fun f=>by funext t; exact Fin.elim0 t⟩
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (powerLocal U i n) (Equiv.refl _)).trans
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _=>Fin (U.1 i)))))
theorem powerLocal_succ_cast (U : Tensor I) (i : I) (n : Nat)
    (x : Fin ((tensorPower U (n+1)).1 i)) (t : Fin n) :
    powerLocal U i (n+1) x t.castSucc = powerLocal U i n (finProdFinEquiv.symm x).1 t := by
  change Fin.snoc (α:=fun _ : Fin (n+1)=>Fin (U.1 i)) (powerLocal U i n (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 t.castSucc = _
  simp
theorem powerLocal_succ_last (U : Tensor I) (i : I) (n : Nat)
    (x : Fin ((tensorPower U (n+1)).1 i)) :
    powerLocal U i (n+1) x (Fin.last n) = (finProdFinEquiv.symm x).2 := by
  change Fin.snoc (α:=fun _ : Fin (n+1)=>Fin (U.1 i)) (powerLocal U i n (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (Fin.last n) = _
  simp
theorem power_entry (U : Tensor I) (n : Nat) (x : Coordinates (tensorPower U n).1) :
    (tensorPower U n).2 x = ∏ t : Fin n, U.2 (fun i=>powerLocal U i n (x i) t) := by
  induction n with
  | zero => simp [tensorPower,SpectralCompact.one]
  | succ n ih =>
    change (tensorPower U n).2 (fun i=>(finProdFinEquiv.symm (x i)).1) *
      U.2 (fun i=>(finProdFinEquiv.symm (x i)).2)=_
    rw [ih,Fin.prod_univ_castSucc]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro t ht
      apply congrArg U.2
      funext i
      exact (powerLocal_succ_cast U i n (x i) t).symm
    · apply congrArg U.2
      funext i
      exact (powerLocal_succ_last U i n (x i)).symm
def wordLocal (X U : Tensor I) (i : I) (n : Nat) :
    Fin ((tensorPower (directSum X U) n).1 i) ≃ (Fin n → Fin (X.1 i) ⊕ Fin (U.1 i)) :=
  (powerLocal (directSum X U) i n).trans (Equiv.piCongrRight (fun _=>finSumFinEquiv.symm))
def side {A B : Type*} : A⊕B → Bool
  | .inl _ => true
  | .inr _ => false
def word (X U : Tensor I) (i : I) (n : Nat) (x : Fin ((tensorPower (directSum X U) n).1 i)) :
    Fin n→Bool := fun t=>side (wordLocal X U i n x t)
theorem direct_entry_left (X U : Tensor I) (z : Coordinates X.1) :
    (directSum X U).2 (fun i=>finSumFinEquiv (.inl (z i)))=X.2 z := by
  unfold directSum
  dsimp only
  have h : ∀ i : I, ((finSumFinEquiv (.inl (z i)):Fin (X.1 i+U.1 i))).val < X.1 i := fun i=>(z i).isLt
  rw [dif_pos h]
  rfl
theorem direct_entry_right (X U : Tensor I) (z : Coordinates U.1) :
    (directSum X U).2 (fun i=>finSumFinEquiv (.inr (z i)))=U.2 z := by
  unfold directSum
  dsimp only
  have hfirst : ¬ ∀ i : I, ((finSumFinEquiv (.inr (z i)):Fin (X.1 i+U.1 i))).val < X.1 i := by
    intro hh
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := hh i
    rw [finSumFinEquiv_apply_right] at h
    simp at h
  rw [dif_neg hfirst,dif_pos (fun i=>by rw [finSumFinEquiv_apply_right]; simp)]
  apply congrArg U.2
  funext i
  apply Fin.ext
  simp [finSumFinEquiv_apply_right,Fin.subNat]
theorem direct_entry_mixed (X U : Tensor I) (z : ∀ i, Fin (X.1 i) ⊕ Fin (U.1 i))
    (i j : I) (hi : side (z i)=true) (hj : side (z j)=false) :
    (directSum X U).2 (fun i=>finSumFinEquiv (z i))=0 := by
  obtain ⟨a,ha⟩ : ∃ a, z i=.inl a := by cases h:z i <;> simp_all [side]
  obtain ⟨b,hb⟩ : ∃ b, z j=.inr b := by cases h:z j <;> simp_all [side]
  unfold directSum
  dsimp only
  have h1 : ¬∀ j : I, (finSumFinEquiv (z j)).val<X.1 j := by
    intro h
    have hh := h j
    rw [hb,finSumFinEquiv_apply_right] at hh
    simp at hh
  have h2 : ¬∀ j : I, X.1 j≤(finSumFinEquiv (z j)).val := by
    intro h
    have hh := h i
    rw [ha,finSumFinEquiv_apply_left] at hh
    exact (not_le_of_gt a.isLt) hh
  rw [dif_neg h1,dif_neg h2]
theorem power_mixed_word (X U : Tensor I) (n : Nat) (x : Coordinates (tensorPower (directSum X U) n).1)
    (i j : I) (h : word X U i n (x i) ≠ word X U j n (x j)) :
    (tensorPower (directSum X U) n).2 x=0 := by
  rw [power_entry]
  have ht : ∃ t, word X U i n (x i) t ≠ word X U j n (x j) t := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨t,ht⟩ := ht
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  let z : ∀ i, Fin (X.1 i) ⊕ Fin (U.1 i) := fun i=>wordLocal X U i n (x i) t
  have hZ : (fun i=>powerLocal (directSum X U) i n (x i) t) = fun i=>finSumFinEquiv (z i) := by
    funext i
    exact (finSumFinEquiv.apply_symm_apply _).symm
  rw [hZ]
  change side (z i) ≠ side (z j) at ht
  cases hi : side (z i) <;> cases hj : side (z j)
  · exact (ht (hi.trans hj.symm)).elim
  · exact direct_entry_mixed X U z j i hj hi
  · exact direct_entry_mixed X U z i j hi hj
  · exact (ht (hi.trans hj.symm)).elim
def WordFiber (X U : Tensor I) (i : I) (n : Nat) (b : Fin n→Bool) :=
  {z : Fin n→Fin (X.1 i) ⊕ Fin (U.1 i) // (fun t=>side (z t))=b}
def partition (X U : Tensor I) (i : I) (n : Nat) :
    Fin ((tensorPower (directSum X U) n).1 i) ≃ Σ b : Fin n→Bool, WordFiber X U i n b :=
  (wordLocal X U i n).trans (Equiv.sigmaFiberEquiv (fun z : Fin n→Fin (X.1 i) ⊕ Fin (U.1 i) => fun t=>side (z t))).symm
theorem partition_word (X U : Tensor I) (i : I) (n : Nat) (x : Fin ((tensorPower (directSum X U) n).1 i)) :
    (partition X U i n x).1=word X U i n x := rfl
def trueCoord (X U : Tensor I) (i : I) {n : Nat} (b : Fin n→Bool) (t : {t : Fin n // b t=true}) (z : WordFiber X U i n b) :
    Fin (X.1 i) :=
  match h : z.val t with
  | .inl y => y
  | .inr _ => False.elim (by have he := congrFun z.property t; rw [h] at he; simp [side,t.property] at he)
def falseCoord (X U : Tensor I) (i : I) {n : Nat} (b : Fin n→Bool) (t : {t : Fin n // b t=false}) (z : WordFiber X U i n b) :
    Fin (U.1 i) :=
  match h : z.val t with
  | .inr y => y
  | .inl _ => False.elim (by have he := congrFun z.property t; rw [h] at he; simp [side,t.property] at he)

theorem trueCoord_eq (X U : Tensor I) (i : I) {n : Nat} (b : Fin n→Bool)
    (t : {t : Fin n // b t=true}) (z : WordFiber X U i n b) :
    z.val t = .inl (trueCoord X U i b t z) := by
  have he := congrFun z.property t
  cases ht : z.val t with
  | inl x =>
    unfold trueCoord
    split <;> simp_all
  | inr x => simp [ht,side,t.property] at he
theorem falseCoord_eq (X U : Tensor I) (i : I) {n : Nat} (b : Fin n→Bool)
    (t : {t : Fin n // b t=false}) (z : WordFiber X U i n b) :
    z.val t = .inr (falseCoord X U i b t z) := by
  have he := congrFun z.property t
  cases ht : z.val t with
  | inr x =>
    unfold falseCoord
    split <;> simp_all
  | inl x => simp [ht,side,t.property] at he
theorem matched_word (X U : Tensor I) (n : Nat) (x : Coordinates (tensorPower (directSum X U) n).1)
    (b : Fin n→Bool) (h : ∀ i,word X U i n (x i)=b) :
    let z (i : I) : WordFiber X U i n b := ⟨wordLocal X U i n (x i),h i⟩
    (tensorPower (directSum X U) n).2 x =
      ∏ t : Fin n, if ht : b t=true then X.2 (fun i=>trueCoord X U i b ⟨t,ht⟩ (z i))
        else U.2 (fun i=>falseCoord X U i b ⟨t,Bool.eq_false_iff.mpr ht⟩ (z i)) := by
  let z (i : I) : WordFiber X U i n b := ⟨wordLocal X U i n (x i),h i⟩
  dsimp only
  rw [power_entry]
  apply Finset.prod_congr rfl
  intro t ht
  have hh : (fun i=>powerLocal (directSum X U) i n (x i) t) = fun i=>finSumFinEquiv ((z i).val t) := by
    funext i
    exact (finSumFinEquiv.apply_symm_apply _).symm
  rw [hh]
  split
  · rename_i htrue
    simp_rw [trueCoord_eq X U _ b ⟨t,htrue⟩]
    exact direct_entry_left _ _ _
  · rename_i hfalse
    simp_rw [falseCoord_eq X U _ b ⟨t,Bool.eq_false_iff.mpr hfalse⟩]
    exact direct_entry_right _ _ _
end
end ModWords

set_option maxHeartbeats 4000000
namespace ModWordBlocks
open scoped BigOperators
noncomputable section
open Classical
variable {I B : Type*} [Fintype I] [Nonempty I] [Fintype B]
variable (X Y : B→I→Type*) [∀ b i, Fintype (X b i)] [∀ b i, Fintype (Y b i)]
abbrev Coord (Z : B→I→Type*) := ∀ i, Sigma (fun b=>Z b i)
def emb (Z : B→I→Type*) (b : B) : (∀ i, Z b i) ↪ Coord Z :=
  ⟨fun x i=>⟨b,x i⟩,by intro x y h; funext i; have he := congrFun h i; exact eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩
def selected (Z : B→I→Type*) (b : B) (z : Coord Z) (h : ∀ i, (z i).1=b) : ∀ i, Z b i :=
  fun i => cast (congrArg (fun b=>Z b i) (h i)) (z i).2
theorem emb_selected (Z : B→I→Type*) (b : B) (z : Coord Z) (h : ∀ i, (z i).1=b) :
    emb Z b (selected Z b z h)=z := by
  funext i
  change Sigma.mk b (selected Z b z h i)=z i
  have hh (v : Sigma (fun b=>Z b i)) (hv:v.1=b) : Sigma.mk b (cast (congrArg (fun b=>Z b i) hv) v.2)=v := by
    cases v with
    | mk t v => cases hv; rfl
  exact hh (z i) (h i)
def blockEntry (Z : B→I→Type*) (f : ∀ b, (∀ i, Z b i)→ℚ) (z : Coord Z) : ℚ :=
  ∑ b : B, if h : ∀ i, (z i).1=b then f b (selected Z b z h) else 0
theorem blockEntry_emb (Z : B→I→Type*) (f : ∀ b, (∀ i, Z b i)→ℚ)
    (b : B) (z : ∀ i, Z b i) : blockEntry Z f (emb Z b z)=f b z := by
  unfold blockEntry
  rw [Finset.sum_eq_single b]
  · have hp : ∀ i : I, (emb Z b z i).1=b := fun i=>rfl
    rw [dif_pos hp]
    rfl
  · intro b' hb' hne
    apply dif_neg
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact hne ((h i).symm)
  · simp
def blockMap (A : ∀ b i, X b i→Y b i→ℚ) (i : I) (x : Σ b, X b i) (y : Σ b, Y b i) : ℚ :=
  if h : y.1=x.1 then A x.1 i x.2 (cast (congrArg (fun b=>Y b i) h) y.2) else 0
theorem blockMap_emb (A : ∀ b i, X b i→Y b i→ℚ) (b : B) (x : ∀ i,X b i) (y : ∀ i,Y b i) (i : I) :
    blockMap X Y A i (emb X b x i) (emb Y b y i)=A b i (x i) (y i)  := by
  unfold blockMap
  have hp : (emb Y b y i).1=(emb X b x i).1 := rfl
  rw [dif_pos hp]
  rfl
def evaluate (f : Coord Y→ℚ) (A : ∀ i, (Σ b, X b i)→(Σ b, Y b i)→ℚ) (x : Coord X) : ℚ :=
  ∑ y : Coord Y, f y * ∏ i, A i (x i) (y i)
theorem evaluate_emb (f : ∀ b, (∀ i,Y b i)→ℚ) (A : ∀ b i, X b i→Y b i→ℚ)
    (b : B) (x : ∀ i,X b i) :
    evaluate X Y (blockEntry Y f) (blockMap X Y A) (emb X b x)=
      ∑ y : (∀ i,Y b i), f b y * ∏ i, A b i (x i) (y i) := by
  unfold evaluate
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb Y b)))]
  · rw [Finset.sum_image (emb Y b).injective.injOn]
    simp_rw [blockEntry_emb,blockMap_emb]
  · intro y hy hn
    have hbad : ∃ i, (y i).1≠b := by
      by_contra! h
      apply hn
      exact Finset.mem_image.mpr ⟨selected Y b y h,Finset.mem_univ _,emb_selected Y b y h⟩
    obtain ⟨i,hi⟩ := hbad
    have hz : blockMap X Y A i (emb X b x i) (y i)=0 := by
      unfold blockMap
      exact dif_neg hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
theorem evaluate_mixed (f : ∀ b, (∀ i,Y b i)→ℚ) (A : ∀ b i, X b i→Y b i→ℚ)
    (x : Coord X) (i j : I) (h : (x i).1≠(x j).1) :
    evaluate X Y (blockEntry Y f) (blockMap X Y A) x=0 := by
  unfold evaluate
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hy' : ∃ b : B, ∀ i, (y i).1=b
  · obtain ⟨b,hb⟩ := hy'
    have hh : (y i).1 ≠ (x i).1 ∨ (y j).1 ≠ (x j).1 := by
      by_contra! hh
      exact h (hh.1.symm.trans ((hb i).trans ((hb j).symm.trans hh.2)))
    obtain hi | hj := hh
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (dif_neg hi),mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (dif_neg hj),mul_zero]
  · have hz : blockEntry Y f y=0 := by
      unfold blockEntry
      apply Finset.sum_eq_zero
      intro b hb
      exact dif_neg (fun h=>hy' ⟨b,h⟩)
    rw [hz,zero_mul]
end
end ModWordBlocks

/- Source §A.1 Full direct sums Sources/paper.tex 6709–6728; exact finite word grouping, short-word primitive Bézout construction and long-word test, common copy upper bound and actual block-diagonal local maps. Author-cited OpenAI Arithmetic Tensor Geometry source strategic inspiration (fixed 25d68c071b4859f800ddbe07a3d51f37830104d2, PDF blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64), no code or proof imports. Mathlib and independently checked local support only. Actual modular_sum uses the already verified ModRank.zero_supply to discharge hzero and hzero' at any nonempty proper flattening cut. -/
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace ModWords
open SpectralCompact ModOrder Classical
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]
abbrev TrueSites {n : Nat} (b : Fin n→Bool) := {t : Fin n // b t=true}
abbrev FalseSites {n : Nat} (b : Fin n→Bool) := {t : Fin n // b t=false}
abbrev j {n : Nat} (b : Fin n→Bool) := Fintype.card (TrueSites b)
abbrev l {n : Nat} (b : Fin n→Bool) := Fintype.card (FalseSites b)
theorem j_le {n : Nat} (b : Fin n→Bool) : j b≤n := by
  simpa using Fintype.card_le_of_injective (fun t : TrueSites b=>t.val) Subtype.val_injective
theorem l_le {n : Nat} (b : Fin n→Bool) : l b≤n := by
  simpa using Fintype.card_le_of_injective (fun t : FalseSites b=>t.val) Subtype.val_injective
def fiberJoin (X U : Tensor I) (i : I) (n : Nat) (b : Fin n→Bool)
    (q : (TrueSites b→Fin (X.1 i)) × (FalseSites b→Fin (U.1 i))) : WordFiber X U i n b :=
  ⟨fun t=>if h : b t=true then .inl (q.1 ⟨t,h⟩) else .inr (q.2 ⟨t,Bool.eq_false_iff.mpr h⟩),by
    funext t
    dsimp only
    split
    · rename_i ht; simp [side,ht]
    · rename_i ht; simp [side,Bool.eq_false_iff.mpr ht]⟩
def fiberSplit (X U : Tensor I) (i : I) (n : Nat) (b : Fin n→Bool) :
    WordFiber X U i n b ≃
      ((TrueSites b → Fin (X.1 i)) × (FalseSites b→Fin (U.1 i))) where
  toFun z := (fun t=>trueCoord X U i b t z,fun t=>falseCoord X U i b t z)
  invFun := fiberJoin X U i n b
  left_inv z := by
    apply Subtype.ext
    funext t
    change (if h : b t=true then Sum.inl (trueCoord X U i b ⟨t,h⟩ z)
      else Sum.inr (falseCoord X U i b ⟨t,Bool.eq_false_iff.mpr h⟩ z)) = z.val t
    split
    · exact (trueCoord_eq X U i b _ z).symm
    · exact (falseCoord_eq X U i b _ z).symm
  right_inv q := by
    apply Prod.ext <;> funext t
    · change trueCoord X U i b t (fiberJoin X U i n b q) = q.1 t
      have he := trueCoord_eq X U i b t (fiberJoin X U i n b q)
      change (if ht : b t.val=true then Sum.inl (q.1 ⟨t.val,ht⟩) else Sum.inr (q.2 ⟨t.val,Bool.eq_false_iff.mpr ht⟩)) = _ at he
      rw [dif_pos t.property] at he
      exact (Sum.inl.inj he).symm
    · change falseCoord X U i b t (fiberJoin X U i n b q) = q.2 t
      have ht : ¬ b t.val=true := by simp [t.property]
      have he := falseCoord_eq X U i b t (fiberJoin X U i n b q)
      change (if ht : b t.val=true then Sum.inl (q.1 ⟨t.val,ht⟩) else Sum.inr (q.2 ⟨t.val,Bool.eq_false_iff.mpr ht⟩)) = _ at he
      rw [dif_neg ht] at he
      exact (Sum.inr.inj he).symm
def block (X U : Tensor I) {n : Nat} (b : Fin n→Bool) :=
  tp (tensorPower X (j b)) (tensorPower U (l b))
def fiberToBlock (X U : Tensor I) (i : I) (n : Nat) (b : Fin n→Bool) :
    WordFiber X U i n b ≃ Fin ((block X U b).1 i) :=
  (fiberSplit X U i n b).trans ((Equiv.prodCongr
    ((Equiv.piCongrLeft' (fun _ : TrueSites b=>Fin (X.1 i)) (Fintype.equivFin (TrueSites b))).trans (powerLocal X i (j b)).symm)
    ((Equiv.piCongrLeft' (fun _ : FalseSites b=>Fin (U.1 i)) (Fintype.equivFin (FalseSites b))).trans (powerLocal U i (l b)).symm)).trans finProdFinEquiv)
def blockLocal (X U : Tensor I) (i : I) (n : Nat) :
    Fin ((tensorPower (directSum X U) n).1 i) ≃ Σ b : Fin n→Bool, Fin ((block X U b).1 i) :=
  (partition X U i n).trans (Equiv.sigmaCongrRight (fun b=>fiberToBlock X U i n b))
theorem blockLocal_word (X U : Tensor I) (i : I) (n : Nat) (x : Fin ((tensorPower (directSum X U) n).1 i)) :
    (blockLocal X U i n x).1 = word X U i n x := rfl
theorem block_match (X U : Tensor I) (n : Nat) (x : Coordinates (tensorPower (directSum X U) n).1)
    (b : Fin n→Bool) (h : ∀ i,word X U i n (x i)=b) :
    (tensorPower (directSum X U) n).2 x =
      (block X U b).2 (fun i=>fiberToBlock X U i n b ⟨wordLocal X U i n (x i),h i⟩) := by
  let z (i : I) : WordFiber X U i n b := ⟨wordLocal X U i n (x i),h i⟩
  rw [matched_word X U n x b h]
  change (∏ t:Fin n,_) = (tensorPower X (j b)).2 _ * (tensorPower U (l b)).2 _
  rw [power_entry,power_entry]
  have he : (∏ t : Fin n, if ht : b t=true then X.2 (fun i=>trueCoord X U i b ⟨t,ht⟩ (z i))
    else U.2 (fun i=>falseCoord X U i b ⟨t,Bool.eq_false_iff.mpr ht⟩ (z i))) =
    (∏ t : TrueSites b, X.2 (fun i=>trueCoord X U i b t (z i))) *
    (∏ t : FalseSites b, U.2 (fun i=>falseCoord X U i b t (z i))) := by
      -- split the product via the disjoint sum of true and false time indices
      let E : Fin n ≃ TrueSites b ⊕ FalseSites b :=
        {toFun:=fun t=>if ht:b t=true then .inl ⟨t,ht⟩ else .inr ⟨t,Bool.eq_false_iff.mpr ht⟩
         invFun:=fun x=>Sum.elim Subtype.val Subtype.val x
         left_inv:=by intro t; dsimp only; split <;> rfl
         right_inv:=by intro x; cases x with | inl x=>simp [x.property] | inr x=>simp [x.property]}
      rw [←E.symm.prod_comp,Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro t _
        simp [E,t.property]
      · apply Finset.prod_congr rfl
        intro t _
        simp [E,t.property]
  rw [he]
  congr 1
  · rw [←(Fintype.equivFin (TrueSites b)).prod_comp]
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg _
    funext i
    change _ = powerLocal X i (j b) (finProdFinEquiv.symm (finProdFinEquiv
      ((powerLocal X i (j b)).symm (fun t=>trueCoord X U i b ((Fintype.equivFin _).symm t) (z i)),
       (powerLocal U i (l b)).symm (fun t=>falseCoord X U i b ((Fintype.equivFin _).symm t) (z i))))).1 ((Fintype.equivFin _) t)
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    simp only [Equiv.symm_apply_apply]
  · rw [←(Fintype.equivFin (FalseSites b)).prod_comp]
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg _
    funext i
    change _ = powerLocal U i (l b) (finProdFinEquiv.symm (finProdFinEquiv
      ((powerLocal X i (j b)).symm (fun t=>trueCoord X U i b ((Fintype.equivFin _).symm t) (z i)),
       (powerLocal U i (l b)).symm (fun t=>falseCoord X U i b ((Fintype.equivFin _).symm t) (z i))))).2 ((Fintype.equivFin _) t)
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    simp only [Equiv.symm_apply_apply]
end
end ModWords

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace ModSumUniform
open ModOrder SpectralCompact Classical
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]
def embedCopy (Y : Tensor I) {r R : Nat} (h : r≤R) (i : I) :
    Fin ((copies r Y).1 i) ↪ Fin ((copies R Y).1 i) :=
  ⟨fun x=>finProdFinEquiv (Fin.castLE h (finProdFinEquiv.symm x).1,(finProdFinEquiv.symm x).2),by
    intro x y he
    have hp := finProdFinEquiv.injective he
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (Fin.castLE_injective h (congrArg Prod.fst hp)) (show (finProdFinEquiv.symm x).2=(finProdFinEquiv.symm y).2 from congrArg (fun z : Fin R × Fin (Y.1 i)=>z.2) hp)⟩
theorem copy_entry (Y : Tensor I) {r R : Nat} (h : r≤R) (x : Coordinates (copies r Y).1) :
    (copies R Y).2 (fun i=>embedCopy Y h i (x i)) = (copies r Y).2 x := by
  rw [copies_entries,copies_entries]
  unfold copyEntry
  have hs (i : I) : (finProdFinEquiv.symm (embedCopy Y h i (x i))) =
      (Fin.castLE h (finProdFinEquiv.symm (x i)).1,(finProdFinEquiv.symm (x i)).2) := by
    change finProdFinEquiv.symm (finProdFinEquiv _) = _
    exact Equiv.symm_apply_apply _ _
  simp only [hs]
  have he : (∀ i j : I, Fin.castLE h (finProdFinEquiv.symm (x i)).1 =
      Fin.castLE h (finProdFinEquiv.symm (x j)).1) ↔
      (∀ i j : I, (finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1) := by
    constructor
    · intro h' i j; exact Fin.castLE_injective h (h' i j)
    · intro h' i j; rw [h' i j]
  simp [he]
theorem witness_grow {X Y : Tensor I} {r R H q : Nat} (h : r≤R) (hw : Witness X Y r H q) :
    Witness X Y R H q := by
  obtain ⟨A,hA,G,L,hG,hL,hEq⟩ := hw
  let e (i : I) := embedCopy Y h i
  let B (i : I) (y : Fin (X.1 i)) (x : Fin ((copies R Y).1 i)) : Rat :=
    if hx : ∃ z,e i z=x then A i y (Classical.choose hx) else 0
  have hB (i : I) (y) (x) : dyadicHeight H (B i y x) := by
    unfold B
    split
    · exact hA i y _
    · exact height_zero H
  refine ⟨B,hB,G,L,hG,hL,?_⟩
  intro y
  rw [hEq]
  congr 1
  congr 1
  unfold applyMaps
  let E : Coordinates (copies r Y).1 ↪ Coordinates (copies R Y).1 :=
    ⟨fun x i=>e i (x i),by intro x z hz; funext i; exact (e i).injective (congrFun hz i)⟩
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image E))]
  · rw [Finset.sum_image E.injective.injOn]
    apply Finset.sum_congr rfl
    intro x _
    rw [show (copies R Y).2 (E x)=(copies r Y).2 x from copy_entry Y h x]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hh : ∃ z,e i z=e i (x i) := ⟨x i,rfl⟩
    have he : Classical.choose hh=x i := (e i).injective (Classical.choose_spec hh)
    simp [B,E,hh,he]
  · intro x hx hn
    have hbad : ∃ i,¬∃ z,e i z=x i := by
      by_contra! hh
      apply hn
      exact Finset.mem_image.mpr ⟨fun i=>Classical.choose (hh i),Finset.mem_univ _,funext fun i=>Classical.choose_spec (hh i)⟩
    obtain ⟨i,hi⟩:=hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [B,hi]
theorem exact_to_witness {X Y : Tensor I} {r H q : Nat} (h : ExactWitness X Y r H) : Witness X Y r H q := by
  obtain ⟨A,hA,hEq⟩:=h
  exact ⟨A,hA,0,0,fun _=>⟨0,by simp⟩,fun _=>by simp,fun x=>by simp [hEq x]⟩
theorem uniform_blocks (X Y U : Tensor I) (h : test X Y) (hX : integral X)
    (hU : integral U) (hY : ModPrimitive.Primitive Y) :
    ∀ ε : ℝ, 0<ε → ∀ c : ℕ, 0<c → ∃ H N : ℕ, ∀ n, N≤n →
      ∀ j l : Nat, j≤n → l≤n → ∃ r : Nat, (r:ℝ)≤Real.rpow 2 (ε*(n:ℝ)) ∧
      Witness (tp (tensorPower X j) (tensorPower U l)) (tp (tensorPower Y j) (tensorPower U l)) r (H*n) (c*n) := by
  intro ε hε c hc
  obtain ⟨R,H,hR,A,hA,hAB⟩:=ModPrimitive.construct_height X Y hX hY
  have hex : ExactWitness X Y R H := ⟨A,hA,hAB⟩
  obtain ⟨B,_,hB⟩:=exists_power_bound U
  let θ : ℝ := ε/(R+1:ℕ)
  have hθ : 0<θ := by unfold θ; positivity
  obtain ⟨d,hd⟩:=exists_nat_ge (((c+B+1:ℕ):ℝ)/θ)
  -- choose d sufficiently large, uniformly in the long-word power j
  have hdpos : 0<d := by
    by_contra! hh
    have hz : d=0 := by omega
    rw [hz,Nat.cast_zero] at hd
    have hp : 0< ((c+B+1:ℕ):ℝ)/θ := by positivity
    linarith
  obtain ⟨C,N,hCN⟩:=h ε hε d hdpos
  obtain ⟨N',hN'⟩:=exists_nat_ge ((N:ℝ)/θ)
  refine ⟨max H C,N',?_⟩
  intro n hn j l hj hl
  have hq : c*n+B*l≤(c+B)*n := by nlinarith [Nat.mul_le_mul_left B hl]
  have hwidth : H*j≤ max H C*n := (Nat.mul_le_mul_right j (le_max_left H C)).trans (Nat.mul_le_mul_left _ hj)
  by_cases hs : (j:ℝ)≤θ*n
  · have hp : Witness (tensorPower X j) (tensorPower Y j) (R^j) (H*j) (c*n+B*l) :=
      exact_to_witness (exactWitness_power hex j)
    refine ⟨R^j,?_,witness_mono hwidth (le_refl _) (witness_product hp (integral_power hU l) (power_entry_bound U B hB l))⟩
    have h1 : R^j≤2^(R*j) := by
      simpa only [←pow_mul] using Nat.pow_le_pow_left (nat_le_pow2 R) j
    have h2 : ((R*j:Nat):ℝ)≤ε*n := by
      have ht : (R:ℝ)*θ≤ε := by
        unfold θ
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0<((R+1:ℕ):ℝ))).mpr
        push_cast
        nlinarith
      push_cast
      calc (R:ℝ)*j ≤ (R:ℝ)*(θ*n) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R)
        _ = ((R:ℝ)*θ)*n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)
    calc ((R^j:Nat):ℝ)≤(2:ℝ)^(R*j) := by exact_mod_cast h1
      _ = Real.rpow 2 (R*j:Nat) := (Real.rpow_natCast _ _).symm
      _≤_ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  · have hNj : N≤j := by
      have hNn : (N:ℝ)/θ≤n := hN'.trans (by exact_mod_cast hn)
      have hh := (div_le_iff₀ hθ).mp hNn
      exact_mod_cast (show (N:ℝ)≤j from hh.trans (by nlinarith))
    obtain ⟨r,hr,hw⟩:=hCN j hNj
    have hq' : c*n+B*l≤d*j := by
      have hdt := (div_le_iff₀ hθ).mp hd
      have hh1 := mul_le_mul_of_nonneg_right hdt (Nat.cast_nonneg n)
      have hh2 := mul_le_mul_of_nonneg_left (le_of_not_ge hs) (Nat.cast_nonneg d)
      push_cast at hh1
      exact_mod_cast (show (c:ℝ)*n+(B:ℝ)*l≤(d:ℝ)*j by nlinarith [mul_le_mul_of_nonneg_left (show (l:ℝ)≤n by exact_mod_cast hl) (Nat.cast_nonneg B)])
    have hp : Witness (tensorPower X j) (tensorPower Y j) r (C*j) (c*n+B*l) := witness_mono (le_refl _) hq' hw
    have hh : C*j≤ max H C*n := (Nat.mul_le_mul_right j (le_max_right H C)).trans (Nat.mul_le_mul_left _ hj)
    exact ⟨r,hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)),witness_mono hh (le_refl _) (witness_product hp (integral_power hU l) (power_entry_bound U B hB l))⟩
end
end ModSumUniform

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace ModSumAssembly
open SpectralCompact ModOrder ModWords Classical
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]
abbrev Words (n : Nat) := Fin n→Bool
abbrev BCoord (X U : Tensor I) (n : Nat) (b : Words n) (i : I) := Fin ((block X U b).1 i)
abbrev CCoord (Y U : Tensor I) (n R : Nat) (b : Words n) (i : I) := Fin ((copies R (block Y U b)).1 i)
def copyBlockLocal (Y U : Tensor I) (n R : Nat) (i : I) :
    Fin ((copies R (tensorPower (directSum Y U) n)).1 i) ≃ Σ b : Words n, CCoord Y U n R b i :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (blockLocal Y U i n)).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaProdDistrib _ _).trans
      (Equiv.sigmaCongrRight (fun _=>(Equiv.prodComm _ _).trans finProdFinEquiv)))))
theorem copyBlockLocal_apply (Y U : Tensor I) (n R : Nat) (i : I)
    (x : Fin ((copies R (tensorPower (directSum Y U) n)).1 i)) :
    copyBlockLocal Y U n R i x =
      ⟨(blockLocal Y U i n (finProdFinEquiv.symm x).2).1,
       finProdFinEquiv ((finProdFinEquiv.symm x).1,(blockLocal Y U i n (finProdFinEquiv.symm x).2).2)⟩ := rfl
theorem block_match_local (X U : Tensor I) (n : Nat) (x : Coordinates (tensorPower (directSum X U) n).1)
    (b : Words n) (h : ∀ i,(blockLocal X U i n (x i)).1=b) :
    (tensorPower (directSum X U) n).2 x =
      (block X U b).2 (ModWordBlocks.selected (BCoord X U n) b (fun i=>blockLocal X U i n (x i)) h) := by
  have hw : ∀ i,word X U i n (x i)=b := h
  rw [block_match X U n x b hw]
  apply congrArg _
  funext i
  have aux (v : Σ w : Words n, WordFiber X U i n w) (hv : v.1=b) :
      cast (congrArg (fun w=>BCoord X U n w i) hv) (fiberToBlock X U i n v.1 v.2) =
        fiberToBlock X U i n b (cast (congrArg (fun w=>WordFiber X U i n w) hv) v.2) := by
    obtain ⟨w,z⟩:=v
    cases hv
    rfl
  change _ = cast (congrArg (fun w=>BCoord X U n w i) (h i))
    (fiberToBlock X U i n (partition X U i n (x i)).1 (partition X U i n (x i)).2)
  calc
    _ = fiberToBlock X U i n b (cast (congrArg (fun w=>WordFiber X U i n w) (h i)) (partition X U i n (x i)).2) := by
      apply congrArg _
      apply Subtype.ext
      have hcast (w : Words n) (v : WordFiber X U i n w) (he : w=b) :
          (cast (congrArg (fun w=>WordFiber X U i n w) he) v).val = v.val := by
        cases he
        rfl
      exact (hcast _ (partition X U i n (x i)).2 (h i)).symm
    _ = _ := (aux (partition X U i n (x i)) (h i)).symm
theorem block_entry (X U : Tensor I) (n : Nat) (x : Coordinates (tensorPower (directSum X U) n).1) :
    (tensorPower (directSum X U) n).2 x =
      ModWordBlocks.blockEntry (BCoord X U n) (fun b=>(block X U b).2)
        (fun i=>blockLocal X U i n (x i)) := by
  classical
  by_cases hm : ∃ b : Words n, ∀ i,(blockLocal X U i n (x i)).1=b
  · obtain ⟨b,hb⟩:=hm
    rw [block_match_local X U n x b hb]
    have hh := congrArg (ModWordBlocks.blockEntry (BCoord X U n) (fun b=>(block X U b).2))
      (ModWordBlocks.emb_selected (BCoord X U n) b _ hb)
    rw [ModWordBlocks.blockEntry_emb] at hh
    exact hh
  · have hbad : ∃ i j : I, word X U i n (x i) ≠ word X U j n (x j) := by
      by_contra! hh
      obtain ⟨i⟩:=‹Nonempty I›
      exact hm ⟨word X U i n (x i),fun j=>hh j i⟩
    obtain ⟨i,j,hij⟩:=hbad
    have hz := power_mixed_word X U n x i j hij
    rw [hz]
    unfold ModWordBlocks.blockEntry
    symm
    apply Finset.sum_eq_zero
    intro b hb
    exact dif_neg (fun h=>hm ⟨b,h⟩)
theorem copy_block_entry (Y U : Tensor I) (n R : Nat)
    (x : Coordinates (copies R (tensorPower (directSum Y U) n)).1) :
    (copies R (tensorPower (directSum Y U) n)).2 x =
      ModWordBlocks.blockEntry (CCoord Y U n R) (fun b=>(copies R (block Y U b)).2)
        (fun i=>copyBlockLocal Y U n R i (x i)) := by
  classical
  let y : Coordinates (tensorPower (directSum Y U) n).1 := fun i=>(finProdFinEquiv.symm (x i)).2
  let lab : I→Fin R := fun i=>(finProdFinEquiv.symm (x i)).1
  let z := fun i=>copyBlockLocal Y U n R i (x i)
  have hz1 (i : I) : (z i).1=(blockLocal Y U i n (y i)).1 := rfl
  by_cases hm : ∃ b : Words n, ∀ i,(z i).1=b
  · obtain ⟨b,hb⟩:=hm
    have hb' : ∀ i,(blockLocal Y U i n (y i)).1=b := hb
    have hv (i : I) : ModWordBlocks.selected (CCoord Y U n R) b z hb i =
      finProdFinEquiv (lab i, ModWordBlocks.selected (BCoord Y U n) b (fun i=>blockLocal Y U i n (y i)) hb' i) := by
      have aux (v : Σ w : Words n, BCoord Y U n w i) (hh : v.1=b) (t : Fin R) :
          cast (congrArg (fun w=>CCoord Y U n R w i) hh) (finProdFinEquiv (t,v.2)) =
            finProdFinEquiv (t,cast (congrArg (fun w=>BCoord Y U n w i) hh) v.2) := by
        obtain ⟨w,v⟩:=v
        cases hh
        rfl
      exact aux (blockLocal Y U i n (y i)) (hb' i) (lab i)
    change _ = ModWordBlocks.blockEntry (CCoord Y U n R) (fun b=>(copies R (block Y U b)).2) z
    have hh := congrArg (ModWordBlocks.blockEntry (CCoord Y U n R) (fun b=>(copies R (block Y U b)).2))
      (ModWordBlocks.emb_selected (CCoord Y U n R) b z hb)
    rw [ModWordBlocks.blockEntry_emb] at hh
    rw [←hh,copies_entries,copies_entries]
    unfold copyEntry
    change (if ∀ i j : I,lab i=lab j then (tensorPower (directSum Y U) n).2 y else 0)=_
    simp only [hv,Equiv.symm_apply_apply]
    rw [block_match_local Y U n y b hb']
  · have hy : ¬∃ b : Words n,∀ i,(blockLocal Y U i n (y i)).1=b := hm
    have hbad : ∃ i j : I, word Y U i n (y i)≠word Y U j n (y j) := by
      by_contra! hh
      obtain ⟨i⟩:=‹Nonempty I›
      exact hy ⟨word Y U i n (y i),fun j=>hh j i⟩
    obtain ⟨i,j,hij⟩:=hbad
    rw [copies_entries]
    unfold copyEntry
    change (if ∀ i j : I,lab i=lab j then (tensorPower (directSum Y U) n).2 y else 0)=_
    rw [power_mixed_word Y U n y i j hij,ite_self]
    unfold ModWordBlocks.blockEntry
    symm
    apply Finset.sum_eq_zero
    intro b _
    exact dif_neg (fun h=>hm ⟨b,h⟩)
theorem combine (X Y U : Tensor I) (n R H q : Nat)
    (hb : ∀ b : Words n, Witness (block X U b) (block Y U b) R H q) :
    Witness (tensorPower (directSum X U) n) (tensorPower (directSum Y U) n) R H q := by
  classical
  choose A hA G L hG hL hEq using hb
  let f := fun i=>blockLocal X U i n
  let e := fun i=>copyBlockLocal Y U n R i
  let B := BCoord X U n
  let C := CCoord Y U n R
  let M (i : I) (row : Fin ((tensorPower (directSum X U) n).1 i))
    (col : Fin ((copies R (tensorPower (directSum Y U) n)).1 i)) : ℚ :=
    ModWordBlocks.blockMap B C A i (f i row) (e i col)
  let g (x : Coordinates (tensorPower (directSum X U) n).1) :=
    if h : ∃ b : Words n,∀ i,(f i (x i)).1=b then
      G (Classical.choose h) (ModWordBlocks.selected B (Classical.choose h) (fun i=>f i (x i)) (Classical.choose_spec h)) else 0
  let low (x : Coordinates (tensorPower (directSum X U) n).1) :=
    if h : ∃ b : Words n,∀ i,(f i (x i)).1=b then
      L (Classical.choose h) (ModWordBlocks.selected B (Classical.choose h) (fun i=>f i (x i)) (Classical.choose_spec h)) else 0
  refine ⟨M,?_,g,low,?_,?_,?_⟩
  · intro i row col
    unfold M ModWordBlocks.blockMap
    split
    · exact hA _ _ _ _
    · exact height_zero H
  · intro x
    unfold g
    split
    · exact hG _ _
    · exact ⟨0,by simp⟩
  · intro x
    unfold low
    split
    · exact hL _ _
    · simp
  · intro x
    have heval : applyMaps (copies R (tensorPower (directSum Y U) n)).2 M x =
      ModWordBlocks.evaluate B C (ModWordBlocks.blockEntry C (fun b=>(copies R (block Y U b)).2))
        (ModWordBlocks.blockMap B C A) (fun i=>f i (x i)) := by
      unfold applyMaps ModWordBlocks.evaluate
      let E := Equiv.piCongrRight e
      rw [←E.sum_comp]
      apply Finset.sum_congr rfl
      intro y _
      rw [copy_block_entry Y U n R]
      rfl
    rw [heval,block_entry X U n]
    by_cases hm : ∃ b : Words n,∀ i,(f i (x i)).1=b
    · let b := Classical.choose hm
      let a := ModWordBlocks.selected B b (fun i=>f i (x i)) (Classical.choose_spec hm)
      have ha : ModWordBlocks.emb B b a=(fun i=>f i (x i)) := ModWordBlocks.emb_selected B b _ _
      rw [←ha,ModWordBlocks.blockEntry_emb,ModWordBlocks.evaluate_emb]
      unfold g low
      rw [dif_pos hm,dif_pos hm]
      exact hEq b a
    · have hbad : ∃ i j : I,(f i (x i)).1≠(f j (x j)).1 := by
        by_contra! hh
        obtain ⟨i⟩:=‹Nonempty I›
        exact hm ⟨(f i (x i)).1,fun j=>hh j i⟩
      obtain ⟨i,j,hij⟩:=hbad
      rw [ModWordBlocks.evaluate_mixed B C _ _ _ i j hij]
      unfold g low
      rw [dif_neg hm,dif_neg hm,zero_add,add_zero]
      unfold ModWordBlocks.blockEntry
      apply Finset.sum_eq_zero
      intro b _
      exact dif_neg (fun h=>hm ⟨b,h⟩)
theorem test_fixed_sum (X Y U : Tensor I) (h : test X Y) (hX : integral X)
    (hY : ModPrimitive.Primitive Y) (hU : integral U) : test (directSum X U) (directSum Y U) := by
  intro ε hε c hc
  obtain ⟨H,N,hN⟩:=ModSumUniform.uniform_blocks X Y U h hX hU hY ε hε c hc
  refine ⟨H,N,?_⟩
  intro n hn
  have hblock : ∀ b : Words n, ∃ r : Nat,(r:ℝ)≤Real.rpow 2 (ε*(n:ℝ)) ∧
    Witness (block X U b) (block Y U b) r (H*n) (c*n) :=
      fun b=>hN n hn (j b) (l b) (j_le b) (l_le b)
  choose r hr hw using hblock
  let R := Finset.univ.sup r
  have hR : ∀ b,r b≤R := fun b=>Finset.le_sup (f:=r) (Finset.mem_univ b)
  refine ⟨R,?_,combine X Y U n R (H*n) (c*n) (fun b=>ModSumUniform.witness_grow (hR b) (hw b))⟩
  obtain ⟨b,hbm,hbe⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) (by simp) r
  have hEq : R=r b := by simpa [R,Finset.sup'_eq_sup] using hbe
  rw [hEq]
  exact hr b
end
end ModSumAssembly
namespace ModSumAssembly
open SpectralCompact ModOrder ModWords Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]
theorem sum_integral (X U : Tensor I) (hX : integral X) (hU : integral U) : integral (directSum X U) := by
  intro x
  unfold directSum
  dsimp only
  split
  · exact hX _
  · split
    · exact hU _
    · exact ⟨0,by simp⟩
theorem sum_scale_class (X U : Tensor I) (a b : Rat) (ha : a≠0) (hb : b≠0) :
    SpectralCompact.cl (directSum (scale a X) (scale b U))=SpectralCompact.cl (directSum X U) := by
  rw [←StrictTensor.actualAdd_cl,←StrictTensor.actualAdd_cl,scale_class_eq a ha,scale_class_eq b hb]
theorem zero_restrict (X Y : Tensor I) (hX : X.2=0) (hY : Y.2=0) : SpectralCompact.equivalent X Y := by
  constructor
  · refine ⟨fun _ _ _=>0,?_⟩
    intro y
    rw [hY,hX]
    simp
  · refine ⟨fun _ _ _=>0,?_⟩
    intro x
    rw [hX,hY]
    simp
theorem modular_fixed_sum (X Y U : Tensor I) (h : modular X Y)
    (hzero : Y.2=0 → X.2=0) : modular (directSum X U) (directSum Y U) := by
  by_cases hz : Y.2=0
  · apply modular_extends
    exact StrictTensor.restrict_ds Y U X U (zero_restrict X Y (hzero hz) hz).2 (SeparationTensorBridge.restrict_refl _)
  · obtain ⟨a,ha,hX⟩:=integral_scale_exists X
    obtain ⟨b,hb,hY⟩:=ModPrimitive.primitive_scale Y hz
    obtain ⟨u,hu,hU⟩:=integral_scale_exists U
    have hY' : integral (scale b Y) := by
      obtain ⟨v,hv,_⟩:=hY
      exact fun x=>⟨v x,hv x⟩
    have ht := (modular_iff_test X Y a b ha hb hX hY').mp h
    have hm := (modular_ordinary_test _ _).mpr (test_fixed_sum (scale a X) (scale b Y) (scale u U) ht hX hY hU)
    exact (modular_class _ _ _ _ (sum_scale_class X U a u ha hu) (sum_scale_class Y U b u hb hu)).mp hm
theorem modular_sum (X Y U V : Tensor I) (h : modular X Y) (h' : modular U V)
    (hzero : Y.2=0 → X.2=0) (hzero' : V.2=0 → U.2=0) :
    modular (directSum X U) (directSum Y V) := by
  have h1 := modular_fixed_sum X Y U h hzero
  have h2 := modular_fixed_sum U V Y h' hzero'
  have h3 := (modular_class _ _ _ _ (Quot.sound (StrictTensor.ds_comm_equiv U Y)) (Quot.sound (StrictTensor.ds_comm_equiv V Y))).mp h2
  exact modular_trans _ _ _ h1 h3
end
end ModSumAssembly

section ModBScoped
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option allowUnsafeReducibility true
attribute [local reducible] ModOrder.copies ModOrder.group ModOrder.adjoin SpectralCompact.tensorProduct SpectralCompact.one
namespace ModOrderB
open ModOrder Classical
noncomputable section
open scoped BigOperators
theorem height_mul {a b : Rat} {h k : Nat} (ha : dyadicHeight h a) (hb : dyadicHeight k b) :
    dyadicHeight (h+k) (a*b) := by
  obtain ⟨⟨d,hd⟩,had,haa⟩ := ha
  obtain ⟨⟨e,he⟩,hbd,hba⟩ := hb
  have hh := Rat.mul_den_dvd a b
  rw [hd,he,←pow_add] at hh
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.dvd_prime_pow Nat.prime_two).mp hh |>.imp (fun _ h => h.2)
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)).trans (Nat.mul_le_mul had hbd)
  · rw [abs_mul,pow_add]
    exact mul_le_mul haa hba (abs_nonneg _) (by positivity)
theorem height_one : dyadicHeight 0 1 := by
  refine ⟨⟨0, by norm_num⟩, by norm_num, by norm_num⟩
theorem height_prod {α : Type*} (s : Finset α) (f : α → Rat) (h : Nat)
    (hf : ∀ i ∈ s, dyadicHeight h (f i)) : dyadicHeight (s.card*h) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using height_one
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul,Finset.prod_insert hi]
    rw [Nat.add_comm]
    exact height_mul (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem integral_mul_error (z : Int) (G L M : Rat) (a b : Nat) (hab : a ≤ b)
    (hg : G = (2:Rat)^b*M) (hm : ∃ m : Int, M = m)
    (hl : |L| ≤ ((2:Rat)^b)⁻¹)
    (hz : |(z:Rat)| ≤ (2:Rat)^(b-a)) :
    (∃ q : Int, (z:Rat)*G = (2:Rat)^a*(q:Rat)) ∧
    |(z:Rat)*L| ≤ ((2:Rat)^a)⁻¹ := by
  obtain ⟨m,rfl⟩ := hm
  constructor
  · refine ⟨z * 2^(b-a) * m, ?_⟩
    rw [hg,Int.cast_mul,Int.cast_mul,Int.cast_pow]
    have hp : (2:Rat)^b = 2^a*2^(b-a) := by rw [←pow_add, Nat.add_sub_of_le hab]
    rw [hp]; push_cast; ring
  · rw [abs_mul]
    calc
      _ ≤ (2:Rat)^(b-a)*((2:Rat)^b)⁻¹ := mul_le_mul hz hl (abs_nonneg _) (by positivity)
      _ = ((2:Rat)^a)⁻¹ := by
        have hp : (2:Rat)^b = 2^a*2^(b-a) := by rw [←pow_add, Nat.add_sub_of_le hab]
        rw [hp]; field_simp

variable {J K : Type*} [Fintype J] [Fintype K]
def fiberEquiv (g : J → K) :
    (Σ k : K, {j : J // g j = k}) ≃ J where
  toFun x := x.2.val
  invFun j := ⟨g j, ⟨j,rfl⟩⟩
  left_inv := by rintro ⟨k,j,hj⟩; subst k; rfl
  right_inv _ := rfl
def fiberCoords (g : J → K) (d : J → Nat) :
    (∀ k : K, Fin (Fintype.card (∀ j : {j : J // g j = k}, Fin (d j.val)))) ≃ Coordinates d where
  toFun x j := ((Fintype.equivFin _).symm (x (g j))) ⟨j,rfl⟩
  invFun y k := Fintype.equivFin _ (fun j => y j.val)
  left_inv x := by
    funext k
    apply (Fintype.equivFin _).symm.injective
    simp only [Equiv.symm_apply_apply]
    funext j
    obtain ⟨j,hj⟩ := j
    subst k
    rfl
  right_inv y := by funext j; simp
def groupMap (g : J → K) {S T : J → Nat}
    (A : ∀ j, Matrix (Fin (T j)) (Fin (S j)) Rat) :
    ∀ k, Matrix (Fin (Fintype.card (∀ j : {j : J // g j = k}, Fin (T j.val))))
      (Fin (Fintype.card (∀ j : {j : J // g j = k}, Fin (S j.val)))) Rat :=
  fun k y x => ∏ j : {j : J // g j = k},
    A j.val ((Fintype.equivFin _).symm y j) ((Fintype.equivFin _).symm x j)
theorem groupMap_prod (g : J → K) {S T : J → Nat}
    (A : ∀ j, Matrix (Fin (T j)) (Fin (S j)) Rat)
    (y : Coordinates (fun k => Fintype.card (∀ j : {j : J // g j = k}, Fin (T j.val))))
    (x : Coordinates (fun k => Fintype.card (∀ j : {j : J // g j = k}, Fin (S j.val)))) :
    (∏ k, groupMap g A k (y k) (x k)) =
      ∏ j, A j (fiberCoords g T y j) (fiberCoords g S x j) := by
  unfold groupMap
  let f : (Σ k : K, {j : J // g j = k}) → Rat := fun z =>
    A z.2.val ((Fintype.equivFin _).symm (y z.1) z.2) ((Fintype.equivFin _).symm (x z.1) z.2)
  calc
    _ = ∏ z, f z := (Fintype.prod_sigma f).symm
    _ = _ := ?_
  apply Fintype.prod_equiv (fiberEquiv g)
  rintro ⟨k,j,hj⟩
  subst k
  rfl
theorem groupMap_apply (g : J → K) {S T : J → Nat} (u : Coordinates S → Rat)
    (A : ∀ j, Matrix (Fin (T j)) (Fin (S j)) Rat)
    (y : Coordinates (fun k => Fintype.card (∀ j : {j : J // g j = k}, Fin (T j.val)))) :
    applyMaps (fun x => u (fiberCoords g S x)) (groupMap g A) y =
      applyMaps u A (fiberCoords g T y) := by
  unfold applyMaps
  have hh := Fintype.sum_equiv (fiberCoords g S)
    (fun x => u (fiberCoords g S x) * ∏ k, groupMap g A k (y k) (x k))
    (fun x => u x * ∏ j, A j (fiberCoords g T y j) (x j)) (fun x => by
      congr 1
      exact groupMap_prod g A y x)
  exact hh
theorem groupMap_height (g : J → K) {S T : J → Nat}
    (A : ∀ j, Matrix (Fin (T j)) (Fin (S j)) Rat)
    (h : Nat) (hA : ∀ j row col, dyadicHeight h (A j row col)) :
    ∀ k row col, dyadicHeight (Fintype.card {j : J // g j = k} * h) (groupMap g A k row col) := by
  intro k row col
  unfold groupMap
  simpa using height_prod Finset.univ
    (fun j : {j : J // g j = k} => A j.val ((Fintype.equivFin _).symm row j) ((Fintype.equivFin _).symm col j))
    h (fun j _ => hA _ _ _)
end
end ModOrderB

namespace ModOrderGroup
open ModOrder ModOrderB Classical
open SpectralCompact (tensorProduct one)
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K]
abbrev Fiber (g : J → K) (d : J → Nat) (k : K) := ∀ j : {j : J // g j = k}, Fin (d j.val)
def fiberProd (g : J → K) (d e : J → Nat) (k : K) :
    Fiber g (fun j => d j * e j) k ≃ Fiber g d k × Fiber g e k where
  toFun x := (fun j => (finProdFinEquiv.symm (x j)).1, fun j => (finProdFinEquiv.symm (x j)).2)
  invFun x j := finProdFinEquiv (x.1 j, x.2 j)
  left_inv x := by funext j; exact finProdFinEquiv.apply_symm_apply (x j)
  right_inv x := by rcases x with ⟨a,b⟩; simp only; congr <;> funext j <;> simp
def prodEquiv (g : J → K) (U V : Tensor J) (k : K) :
    Fin ((group g (tensorProduct U V)).1 k) ≃ Fin ((tensorProduct (group g U) (group g V)).1 k) :=
  (Fintype.equivFin (Fiber g (fun j => U.1 j * V.1 j) k)).symm.trans
    ((fiberProd g U.1 V.1 k).trans
      ((Equiv.prodCongr (Fintype.equivFin (Fiber g U.1 k)) (Fintype.equivFin (Fiber g V.1 k))).trans finProdFinEquiv))
theorem prod_entries (g : J → K) (U V : Tensor J)
    (x : Coordinates (group g (tensorProduct U V)).1) :
    (group g (tensorProduct U V)).2 x =
      (tensorProduct (group g U) (group g V)).2 (fun k => prodEquiv g U V k (x k)) := by
  have h1 (k : K) (q : Fiber g (fun j => U.1 j * V.1 j) k) :
      (Fintype.equivFin (Fiber g U.1 k)).symm
        (((Fintype.equivFin (Fiber g U.1 k)).prodCongr (Fintype.equivFin (Fiber g V.1 k))) (fiberProd g U.1 V.1 k q)).1 =
        (fiberProd g U.1 V.1 k q).1 := by
    change (Fintype.equivFin (Fiber g U.1 k)).symm ((Fintype.equivFin (Fiber g U.1 k)) _) = _
    exact Equiv.symm_apply_apply _ _
  have h2 (k : K) (q : Fiber g (fun j => U.1 j * V.1 j) k) :
      (Fintype.equivFin (Fiber g V.1 k)).symm
        (((Fintype.equivFin (Fiber g U.1 k)).prodCongr (Fintype.equivFin (Fiber g V.1 k))) (fiberProd g U.1 V.1 k q)).2 =
        (fiberProd g U.1 V.1 k q).2 := by
    change (Fintype.equivFin (Fiber g V.1 k)).symm ((Fintype.equivFin (Fiber g V.1 k)) _) = _
    exact Equiv.symm_apply_apply _ _
  unfold group tensorProduct prodEquiv
  dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply]
  simp only [Equiv.symm_apply_apply,h1,h2]
  rfl
def oneEquiv (g : J → K) (k : K) :
    Fin ((group g (SpectralCompact.one : Tensor J)).1 k) ≃ Fin ((SpectralCompact.one : Tensor K).1 k) := by
  change Fin (Fintype.card (∀ j : {j : J // g j = k}, Fin 1)) ≃ Fin 1
  exact (Fintype.equivFin _).symm.trans
    { toFun := fun _ => 0
      invFun := fun _ _ => 0
      left_inv := fun x => funext fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
def tpEquiv {A B C D : Tensor K} (e : ∀ k, Fin (A.1 k) ≃ Fin (B.1 k))
    (f : ∀ k, Fin (C.1 k) ≃ Fin (D.1 k)) (k : K) :
    Fin ((tensorProduct A C).1 k) ≃ Fin ((tensorProduct B D).1 k) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (e k) (f k)).trans finProdFinEquiv)
theorem tp_entries {A B C D : Tensor K} (e : ∀ k, Fin (A.1 k) ≃ Fin (B.1 k))
    (f : ∀ k, Fin (C.1 k) ≃ Fin (D.1 k))
    (he : ∀ x, A.2 x = B.2 (fun k => e k (x k))) (hf : ∀ x, C.2 x = D.2 (fun k => f k (x k)))
    (x : Coordinates (tensorProduct A C).1) :
    (tensorProduct A C).2 x = (tensorProduct B D).2 (fun k => tpEquiv e f k (x k)) := by
  change A.2 (fun k => (finProdFinEquiv.symm (x k)).1) * C.2 (fun k => (finProdFinEquiv.symm (x k)).2) = _
  rw [he,hf]
  unfold tensorProduct tpEquiv
  dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply]
  simp only [Equiv.symm_apply_apply]
  rfl
def powEquiv (g : J → K) (U : Tensor J) :
    (n : Nat) → ∀ k, Fin ((group g (tensorPower U n)).1 k) ≃ Fin ((tensorPower (group g U) n).1 k)
  | 0 => oneEquiv g
  | n+1 => fun k => (prodEquiv g (tensorPower U n) U k).trans
      (tpEquiv (powEquiv g U n) (fun j => Equiv.refl (Fin ((group g U).1 j))) k)
theorem pow_entries (g : J → K) (U : Tensor J) (n : Nat)
    (x : Coordinates (group g (tensorPower U n)).1) :
    (group g (tensorPower U n)).2 x =
      (tensorPower (group g U) n).2 (fun k => powEquiv g U n k (x k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (group g (tensorProduct (tensorPower U n) U)).2 x =
      (tensorProduct (tensorPower (group g U) n) (group g U)).2 _
    rw [prod_entries]
    exact tp_entries (powEquiv g U n) (fun j => Equiv.refl _) ih (fun _ => rfl) _
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K]
def diagEmb [Nonempty J] (d : J → Nat) (r : Nat) : (Fin r × Coordinates d) ↪ Coordinates (fun j => r*d j) where
  toFun z j := finProdFinEquiv (z.1,z.2 j)
  inj' := by
    intro a b h
    have h' (j : J) := congrArg (fun z : Coordinates (fun j => r*d j) => finProdFinEquiv.symm (z j)) h
    simp only [Equiv.symm_apply_apply] at h'
    exact Prod.ext (congrArg (fun z : Fin r × Fin (d (Classical.arbitrary J)) => z.1) (h' (Classical.arbitrary J))) (funext fun j => congrArg (fun z : Fin r × Fin (d j) => z.2) (h' j))
theorem diagEmb_entry [Nonempty J] (U : Tensor J) (r : Nat) (v : Fin r × Coordinates U.1) :
    (copies r U).2 (diagEmb U.1 r v) = U.2 v.2 := by
  have he (j : J) : finProdFinEquiv.symm (diagEmb U.1 r v j) = (v.1,v.2 j) := finProdFinEquiv.symm_apply_apply _
  unfold copies
  simp only [he,forall_const,if_true]
theorem copySum [Nonempty J] (U : Tensor J) (r : Nat)
    (f : Coordinates (copies r U).1 → Rat) :
    (∑ x, (copies r U).2 x * f x) = ∑ z : Fin r × Coordinates U.1, U.2 z.2 * f (diagEmb U.1 r z) := by
  let emb := diagEmb U.1 r
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image emb.injective.injOn]
    apply Finset.sum_congr rfl
    intro z hz
    rw [diagEmb_entry]
  · intro x hx hnot
    have hh : ¬∀ i j : J, (finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1 := by
      intro h
      apply hnot
      refine Finset.mem_image.mpr ⟨((finProdFinEquiv.symm (x (Classical.arbitrary J))).1, fun j => (finProdFinEquiv.symm (x j)).2),Finset.mem_univ _,?_⟩
      funext j
      change finProdFinEquiv ((finProdFinEquiv.symm (x (Classical.arbitrary J))).1,(finProdFinEquiv.symm (x j)).2)=x j
      rw [h (Classical.arbitrary J) j]
      exact finProdFinEquiv.apply_symm_apply _
    have hz : (copies r U).2 x = 0 := by unfold copies; exact if_neg hh
    rw [hz,zero_mul]
def groupCopyMap (g : J → K) {T : J → Nat}
    (U : Tensor J) (r : Nat) (A : ∀ j, Matrix (Fin (T j)) (Fin (r*U.1 j)) Rat) :
    ∀ k, Matrix (Fin (Fintype.card (Fiber g T k))) (Fin ((copies r (group g U)).1 k)) Rat :=
  fun k y x =>
    let lab := finProdFinEquiv.symm x
    ∏ j : {j : J // g j = k}, A j.val ((Fintype.equivFin (Fiber g T k)).symm y j)
      (finProdFinEquiv (lab.1, (Fintype.equivFin (Fiber g U.1 k)).symm lab.2 j))
theorem groupCopyMap_prod [Nonempty J] [Nonempty K] (g : J → K) {T : J → Nat}
    (U : Tensor J) (r : Nat) (A : ∀ j, Matrix (Fin (T j)) (Fin (r*U.1 j)) Rat)
    (y : Coordinates (fun k => Fintype.card (Fiber g T k)))
    (z : Fin r × Coordinates (group g U).1) :
    (∏ k, groupCopyMap g U r A k (y k) (diagEmb (group g U).1 r z k)) =
      ∏ j, A j (fiberCoords g T y j) (diagEmb U.1 r (z.1,fiberCoords g U.1 z.2) j) := by
  let f : (Σ k : K, {j : J // g j = k}) → Rat := fun p =>
    A p.2.val ((Fintype.equivFin (Fiber g T p.1)).symm (y p.1) p.2)
      (finProdFinEquiv (z.1, (Fintype.equivFin (Fiber g U.1 p.1)).symm (z.2 p.1) p.2))
  calc
    _ = ∏ k, ∏ j : {j : J // g j = k}, f ⟨k,j⟩ := by
      have he (k : K) : finProdFinEquiv.symm (diagEmb (group g U).1 r z k) = (z.1,z.2 k) := finProdFinEquiv.symm_apply_apply _
      unfold groupCopyMap
      dsimp only
      simp only [he]
      rfl
    _ = ∏ p, f p := (Fintype.prod_sigma f).symm
    _ = _ := by
      apply Fintype.prod_equiv (fiberEquiv g)
      rintro ⟨k,j,hj⟩
      subst k
      rfl
theorem groupCopyMap_exact [Nonempty J] [Nonempty K] (g : J → K) {T : J → Nat}
    (U : Tensor J) (r : Nat) (A : ∀ j, Matrix (Fin (T j)) (Fin (r*U.1 j)) Rat)
    (y : Coordinates (fun k => Fintype.card (Fiber g T k))) :
    applyMaps (copies r (group g U)).2 (groupCopyMap g U r A) y =
      applyMaps (copies r U).2 A (fiberCoords g T y) := by
  unfold applyMaps
  rw [copySum,copySum]
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin r)) (fiberCoords g U.1))
  intro z
  congr 1
  exact groupCopyMap_prod g U r A y z
theorem groupCopyMap_height (g : J → K) {T : J → Nat} (U : Tensor J) (r h : Nat)
    (A : ∀ j, Matrix (Fin (T j)) (Fin (r*U.1 j)) Rat)
    (hA : ∀ j row col, dyadicHeight h (A j row col)) :
    ∀ k row col, dyadicHeight (Fintype.card {j : J // g j = k}*h) (groupCopyMap g U r A k row col) := by
  intro k row col
  unfold groupCopyMap
  dsimp only
  exact height_prod Finset.univ _ h (fun j _ => hA _ _ _)
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K]
def copyEquiv {d e : K→Nat} (r : Nat) (E : ∀ k, Fin (d k) ≃ Fin (e k)) (k : K) :
    Fin (r*d k) ≃ Fin (r*e k) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin r)) (E k)).trans finProdFinEquiv)
theorem copyEquiv_entries {U V : Tensor K} (r : Nat) (E : ∀ k, Fin (U.1 k) ≃ Fin (V.1 k))
    (h : ∀ x, U.2 x = V.2 (fun k => E k (x k))) (x : Coordinates (copies r U).1) :
    (copies r U).2 x = (copies r V).2 (fun k => copyEquiv r E k (x k)) := by
  unfold copies copyEquiv
  dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply]
  simp only [Equiv.symm_apply_apply,Equiv.refl_apply]
  have hd (k : K) : (((Equiv.refl (Fin r)).prodCongr (E k)) (finProdFinEquiv.symm (x k))) =
      ((finProdFinEquiv.symm (x k)).1, E k (finProdFinEquiv.symm (x k)).2) := rfl
  simp only [hd]
  rw [h]
  by_cases hC : ∀ i j : K, (finProdFinEquiv.symm (x i)).1=(finProdFinEquiv.symm (x j)).1
  · rw [if_pos hC,if_pos hC]
  · rw [if_neg hC,if_neg hC]
theorem reindex_apply {d d' e e' : K → Nat} (S : ∀ k, Fin (d k) ≃ Fin (d' k))
    (T : ∀ k, Fin (e k) ≃ Fin (e' k)) (u : Coordinates d → Rat) (v : Coordinates d' → Rat)
    (h : ∀ x, u x = v (fun k => S k (x k))) (A : ∀ k, Matrix (Fin (e k)) (Fin (d k)) Rat)
    (y : Coordinates e) :
    applyMaps u A y = applyMaps v (fun k row col => A k ((T k).symm row) ((S k).symm col))
      (fun k => T k (y k)) := by
  unfold applyMaps
  apply Fintype.sum_equiv (Equiv.piCongrRight S)
  intro x
  simp only [Equiv.piCongrRight_apply,Equiv.symm_apply_apply]
  rw [h]
  change v (fun k => S k (x k)) * (∏ k, A k (y k) (x k)) =
    v (fun k => S k (x k)) * (∏ k, A k (y k) ((S k).symm (S k (x k))))
  simp only [Equiv.symm_apply_apply]
theorem height_mono {h k : Nat} (hk : h ≤ k) {a : Rat} (ha : dyadicHeight h a) : dyadicHeight k a :=
  ⟨ha.1,ha.2.1.trans (Nat.pow_le_pow_right (by decide) hk), ha.2.2.trans (pow_le_pow_right₀ (by norm_num) hk)⟩
theorem test_group [Nonempty J] [Nonempty K] (g : J → K) (X Y : Tensor J) (ht : test X Y) :
    test (group g X) (group g Y) := by
  intro eps he c hc
  obtain ⟨C,N,hN⟩ := ht eps he c hc
  refine ⟨Fintype.card J*C,N,?_⟩
  intro n hn
  obtain ⟨r,hr,A,hA,G,L,hG,hL,hE⟩ := hN n hn
  let Xn := tensorPower X n
  let Yn := tensorPower Y n
  let E := powEquiv g X n
  let F := copyEquiv r (powEquiv g Y n)
  let B := groupCopyMap g Yn r A
  refine ⟨r,hr,(fun k row col => B k ((E k).symm row) ((F k).symm col)),?_,?_,?_,?_,?_,?_⟩
  · intro k row col
    have hcard : Fintype.card {j : J // g j = k} ≤ Fintype.card J := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hhh := groupCopyMap_height g Yn r (C*n) A hA k ((E k).symm row) ((F k).symm col)
    apply height_mono _ hhh
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcard
  · exact fun y => G (fiberCoords g Xn.1 (fun k => (E k).symm (y k)))
  · exact fun y => L (fiberCoords g Xn.1 (fun k => (E k).symm (y k)))
  · intro y; exact hG _
  · intro y; exact hL _
  · intro y
    let z : Coordinates (group g Xn).1 := fun k => (E k).symm (y k)
    have hz : (fun k => E k (z k)) = y := by funext k; simp [z]
    have h0 := hE (fiberCoords g Xn.1 z)
    have h1 := pow_entries g X n z
    have h2 := groupCopyMap_exact g Yn r A z
    have h3 := reindex_apply F E (copies r (group g Yn)).2 (copies r (tensorPower (group g Y) n)).2
      (copyEquiv_entries r (powEquiv g Y n) (pow_entries g Y n)) B z
    rw [hz] at h1 h3
    change (group g Xn).2 z = _ at h0
    rw [h1,←h2] at h0
    change _ = applyMaps (copies r (group g Yn)).2 B z + _ + _ at h0
    rw [h3] at h0
    exact h0
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K]
def adjoinFiberEquiv (e : J ↪ K) (U : Tensor J) (k : K) :
    Fiber e U.1 k ≃ Fin ((adjoin e U).1 k) := by
  by_cases h : ∃ j : J, e j = k
  · let j0 : {j : J // e j = k} := ⟨Classical.choose h,Classical.choose_spec h⟩
    have hd : U.1 j0.val = (adjoin e U).1 k := by unfold adjoin; dsimp only; rw [dif_pos h]
    have hj (j : {j : J // e j = k}) : j = j0 := Subtype.ext (e.injective (j.property.trans j0.property.symm))
    refine { toFun := fun x => Fin.cast hd (x j0)
             invFun := fun x j => Fin.cast (hd.symm.trans (congrArg (fun j : {j : J // e j = k} => U.1 j.val) (hj j).symm)) x
             left_inv := ?_, right_inv := ?_ }
    · intro x
      funext j
      apply Fin.ext
      exact (congrArg (fun t : {j : J // e j = k} => (x t).val) (hj j)).symm
    · intro x
      exact Fin.ext rfl
  · have hd : (adjoin e U).1 k = 1 := by unfold adjoin; dsimp only; exact dif_neg h
    refine { toFun := fun _ => Fin.cast hd.symm (0 : Fin 1)
             invFun := fun _ j => (h ⟨j.val,j.property⟩).elim
             left_inv := ?_, right_inv := ?_ }
    · intro x
      funext j
      exact (h ⟨j.val,j.property⟩).elim
    · intro x
      apply (Fin.castOrderIso hd).injective
      exact Subsingleton.elim _ _
def adjoinEquiv (e : J ↪ K) (U : Tensor J) (k : K) :
    Fin ((group e U).1 k) ≃ Fin ((adjoin e U).1 k) :=
  (Fintype.equivFin (Fiber e U.1 k)).symm.trans (adjoinFiberEquiv e U k)
theorem adjoinFiber_apply (e : J ↪ K) (U : Tensor J) (j : J) (x : Fiber e U.1 (e j)) :
    Fin.cast (Eq.trans (dite_eq_left (show ∃ i : J,e i=e j from ⟨j,rfl⟩))
      (congrArg U.1 (e.injective (Classical.choose_spec (show ∃ i : J,e i=e j from ⟨j,rfl⟩)))))
      (adjoinFiberEquiv e U (e j) x) = x ⟨j,rfl⟩ := by
  unfold adjoinFiberEquiv
  split
  · rename_i h
    apply Fin.ext
    have hj : (⟨Classical.choose h,Classical.choose_spec h⟩ : {i : J // e i=e j})=⟨j,rfl⟩ :=
      Subtype.ext (e.injective (Classical.choose_spec h))
    exact congrArg (fun t : {i : J // e i=e j} => (x t).val) hj
  · rename_i h
    exact (h ⟨j,rfl⟩).elim
theorem adjoin_entries (e : J ↪ K) (U : Tensor J) (x : Coordinates (group e U).1) :
    (group e U).2 x = (adjoin e U).2 (fun k => adjoinEquiv e U k (x k)) := by
  unfold group adjoin
  dsimp only
  apply congrArg U.2
  funext j
  exact (adjoinFiber_apply e U j _).symm
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
theorem modular_group (g : J → K) (X Y : Tensor J) (h : modular X Y) :
    modular (group g X) (group g Y) :=
  (modular_ordinary_test _ _).mpr (test_group g X Y ((modular_ordinary_test _ _).mp h))
theorem modular_adjoin (e : J ↪ K) (X Y : Tensor J) (h : modular X Y) :
    modular (adjoin e X) (adjoin e Y) := by
  apply (modular_class (group e X) (group e Y) (adjoin e X) (adjoin e Y) ?_ ?_).mp (modular_group e X Y h)
  · exact Quot.sound (StrictTensor.reindex_equiv (adjoin e X) (group e X) (adjoinEquiv e X) (adjoin_entries e X)).symm
  · exact Quot.sound (StrictTensor.reindex_equiv (adjoin e Y) (group e Y) (adjoinEquiv e Y) (adjoin_entries e Y)).symm
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {K : Type*} [Fintype K] [Unique K]
def singletonCoord (d : K → Nat) (k : K) (a : Fin (d k)) : Coordinates d :=
  fun i => Fin.cast (congrArg d (Subsingleton.elim k i)) a
theorem singletonCoord_eq (d : K → Nat) (k : K) (x : Coordinates d) :
    singletonCoord d k (x k) = x := by
  funext i
  obtain rfl := Subsingleton.elim k i
  rfl
theorem oneparty_nonzero (U V : Tensor K) (h : ∃ x, U.2 x ≠ 0) :
    SpectralCompact.restricts U V := by
  obtain ⟨x0,hx0⟩ := h
  let A : ∀ k, Matrix (Fin (V.1 k)) (Fin (U.1 k)) Rat :=
    fun k y x => if x=x0 k then V.2 (singletonCoord V.1 k y) / U.2 x0 else 0
  refine ⟨A,?_⟩
  intro y
  rw [Finset.sum_eq_single x0]
  · simp [A,singletonCoord_eq]
    field_simp
  · intro x hx hne
    have hi : x default ≠ x0 default := by
      intro he
      apply hne
      rw [← singletonCoord_eq U.1 default x, ← singletonCoord_eq U.1 default x0,he]
    have hp : (∏ k : K, A k (y k) (x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ default) (by simp [A,hi])
    rw [hp,mul_zero]
  · simp
theorem oneparty_zero_target (U V : Tensor K) (hV : ∀ x, V.2 x = 0) :
    SpectralCompact.restricts U V := by
  refine ⟨fun k _ _ => 0,?_⟩
  intro y
  simp [hV]
end
end ModOrderGroup
namespace ModOrderGroup
open ModOrder ModOrderB Classical
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty J]
theorem group_oneparty (g : J → K) (X Y : Tensor J) (hK : ¬2 ≤ Fintype.card K)
    (hz : (∀ y, Y.2 y = 0) → ∀ x, X.2 x = 0) :
    SpectralCompact.restricts (group g Y) (group g X) := by
  letI : Nonempty K := ⟨g (Classical.arbitrary J)⟩
  letI : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  letI : Unique K := ⟨⟨g (Classical.arbitrary J)⟩,fun _ => Subsingleton.elim _ _⟩
  by_cases hh : ∃ x, (group g Y).2 x ≠ 0
  · exact oneparty_nonzero _ _ hh
  · apply oneparty_zero_target
    push_neg at hh
    have hY (y : Coordinates Y.1) : Y.2 y = 0 := by
      have hn := hh ((fiberCoords g Y.1).symm y)
      change Y.2 (fiberCoords g Y.1 ((fiberCoords g Y.1).symm y)) = 0 at hn
      simpa only [Equiv.apply_symm_apply] using hn
    intro x
    exact hz hY _
end
end ModOrderGroup
end ModBScoped

namespace ModularLattice

theorem mixed_det_zero {r : Nat} (Z G : Matrix (Fin r) (Fin r) ℚ)
    (s : Finset (Fin r)) (h : Z.rank < s.card) :
    (Matrix.of (s.piecewise Z G)).det = 0 := by
  classical
  by_contra hn
  let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of (s.piecewise Z G)
  have hM : M.det ≠ 0 := hn
  have hm := Matrix.linearIndependent_rows_of_det_ne_zero hM
  let Zs := Z.submatrix (fun i : s => i.1) id
  have hzs : LinearIndependent ℚ Zs.row := by
    convert hm.comp (fun i : s => i.1) Subtype.val_injective using 1
    ext i j
    change Z i.val j = s.piecewise Z G i.val j
    simp [Finset.piecewise, i.2]
  have heq := hzs.rank_matrix
  have hle := Matrix.rank_submatrix_le_of_finite_width Z (fun i : s => i.1) id
  rw [heq, Fintype.card_coe] at hle
  exact (Nat.not_lt_of_ge hle) h

end ModularLattice

-- §A.1 Eq. A.1. Author-cited ATG modular comparison is strategic context only; no OpenAI Lean code imported.
set_option maxHeartbeats 600000
open scoped BigOperators
namespace ModularFlatten
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
def wordPower {R : Type*} [CommSemiring R] (A : Matrix α α R) (n : Nat) :
    Matrix (Fin n→α) (Fin n→α) R :=
  Matrix.of fun i j => ∏ k : Fin n, A (i k) (j k)

theorem wordPower_mul {R : Type*} [CommSemiring R] (A B : Matrix α α R) (n : Nat) :
    wordPower A n * wordPower B n = wordPower (A*B) n := by
  ext i j
  simp only [Matrix.mul_apply,wordPower,Matrix.of_apply]
  rw [Fintype.prod_sum]
  congr 1
  funext k
  rw [Finset.prod_mul_distrib]

theorem wordPower_diag {R : Type*} [CommSemiring R] (d : R) (n : Nat) :
    wordPower (d • (1 : Matrix α α R)) n = d^n • (1 : Matrix (Fin n→α) (Fin n→α) R) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [wordPower,Matrix.one_apply]
  · obtain ⟨k,hk⟩ : ∃ k, i k≠j k := by
      by_contra hh
      apply h
      funext k
      simpa using not_exists.mp hh k
    simp only [wordPower,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_neg h,mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

theorem odd_det_factor (d : ℤ) (hd : d≠0) : ∃ e : Nat, ∃ u : ℤ, Odd u ∧ d=2^e*u := by
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (n:=d.natAbs) (by omega)
  by_cases h : 0≤d
  · refine ⟨e,m,by exact_mod_cast hm,?_⟩
    exact_mod_cast (show d.natAbs=2^e*m from he) ▸ (Int.natAbs_of_nonneg h).symm
  · refine ⟨e,-(m:ℤ),?_,?_⟩
    · exact (by exact_mod_cast hm : Odd (m:ℤ)).neg
    · have hh : (d.natAbs:ℤ)=2^e*(m:ℤ) := by exact_mod_cast he
      have hh' : (d.natAbs:ℤ) = -d := by omega
      rw [hh'] at hh
      linarith

theorem odd_diag_nonzero (d : ℤ) (hd : Odd d) (B : Matrix α α ℤ) :
    (d • (1 : Matrix α α ℤ) + 2 • B).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  intro h
  have hmap := congrArg f h
  rw [f.map_det] at hmap
  have hd' : f d=1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk]
    have ht : f 2 = 0 := by decide
    rw [map_add,map_mul,ht,zero_mul,map_one,zero_add]
  have hm : f.mapMatrix (d • (1 : Matrix α α ℤ) + 2 • B) = 1 := by
    ext i j
    change f (d * (1 : Matrix α α ℤ) i j + 2 * B i j) = (1 : Matrix α α (ZMod 2)) i j
    have ht : f 2 = 0 := by decide
    rw [map_add,map_mul,map_mul,hd',ht,one_mul,zero_mul,add_zero]
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  rw [hm,Matrix.det_one,map_zero] at hmap
  exact one_ne_zero hmap

theorem wordPower_high_nonzero (A : Matrix α α ℤ) (e : Nat) (u : ℤ)
    (hu : Odd u) (hA : A.det=2^e*u) (n c : Nat) (hn : 0<n) (hc : e<c)
    (N : Matrix (Fin n→α) (Fin n→α) ℤ) :
    (wordPower A n + (2:ℤ)^(c*n) • N).det≠0 := by
  let B := wordPower A.adjugate n
  let t := c*n-e*n-1
  have hpow : (2:ℤ)^(c*n) = 2^(e*n)*2*2^t := by
    have h : e*n<c*n := Nat.mul_lt_mul_of_pos_right hc hn
    rw [← pow_succ,← pow_add] 
    congr 1
    dsimp [t]
    omega
  have hm : B*(wordPower A n + (2:ℤ)^(c*n) • N) =
      (2:ℤ)^(e*n) • (u^n • (1 : Matrix (Fin n→α) (Fin n→α) ℤ) +
        2 • ((2:ℤ)^t • (B*N))) := by
    rw [Matrix.mul_add,Matrix.mul_smul,show B*wordPower A n=wordPower (A.adjugate*A) n from wordPower_mul _ _ _,Matrix.adjugate_mul,wordPower_diag,hA,mul_pow,← pow_mul,hpow]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  intro h
  have hM := congrArg Matrix.det hm
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_smul] at hM
  have hh := odd_diag_nonzero (u^n) (hu.pow) ((2:ℤ)^t • (B*N))
  exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by decide : (2:ℤ)≠0))) hh) hM.symm
end
end ModularFlatten

namespace ModularFlatten
open scoped BigOperators
noncomputable section
theorem det_row_bound {D : Nat} (A : Matrix (Fin D) (Fin D) ℚ) (v : Fin D→ℚ)
    (hv : ∀ i, 0<v i) (ha : ∀ i j, |A i j|≤v i) :
    |A.det|≤(D.factorial:ℚ)*∏ i, v i := by
  classical
  let B : Matrix (Fin D) (Fin D) ℚ := Matrix.of fun i j=>A i j/v i
  have hB : ∀ i j, |B i j|≤1 := by
    intro i j
    change |A i j/v i|≤1
    rw [abs_div,abs_of_pos (hv i)]
    exact (div_le_iff₀ (hv i)).mpr (by simpa using ha i j)
  have hd : |B.det|≤(D.factorial:ℚ) := by
    simpa [AbsoluteValue.abs,nsmul_eq_mul] using (Matrix.det_le (abv:=AbsoluteValue.abs) hB)
  have he : A = Matrix.of (fun i j=>v i * B i j) := by
    ext i j
    change A i j=v i*(A i j/v i)
    field_simp [ne_of_gt (hv i)]
  have hd' : A.det = (∏ i,v i)*B.det := by rw [he,Matrix.det_mul_column]
  rw [hd',abs_mul,abs_of_nonneg (Finset.prod_nonneg fun i _=>(hv i).le),mul_comm]
  exact mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun i _=>(hv i).le)

theorem det_mixed_bound {D : Nat} (Z L : Matrix (Fin D) (Fin D) ℚ)
    (p q : ℚ) (hq : 0<q) (hpq : q≤p) (hZ : ∀ i j, |Z i j|≤p)
    (hL : ∀ i j, |L i j|≤q) :
    |(Z+L).det|≤2^D*(D.factorial:ℚ)*p^Z.rank*q^(D-Z.rank) := by
  classical
  have hR : Z.rank≤D := by simpa using Matrix.rank_le_card_width Z
  have hP : 0<p := lt_of_lt_of_le hq hpq
  have hterm (s : Finset (Fin D)) : |(Matrix.of (s.piecewise Z L)).det|≤
      (D.factorial:ℚ)*p^Z.rank*q^(D-Z.rank) := by
    by_cases hs : s.card≤Z.rank
    · let v := fun i : Fin D => if i∈s then p else q
      have hv : ∀ i, 0<v i := by intro i; unfold v; split <;> assumption
      have H := det_row_bound (Matrix.of (s.piecewise Z L)) v hv (by
        intro i j; by_cases hi : i∈s <;> simp [v,Finset.piecewise,hi,hZ,hL])
      have hprod : ∏ i, v i=p^s.card*q^(D-s.card) := by
        simp only [v,Finset.prod_ite,Finset.prod_const,Finset.filter_mem_eq_inter,Finset.univ_inter]
        congr 2
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D))) (p := fun i=>i∈s)
        simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at h
        omega
      rw [hprod] at H
      apply H.trans
      have he : D-s.card = (D-Z.rank)+(Z.rank-s.card) := by omega
      have he' : Z.rank = s.card+(Z.rank-s.card) := by omega
      calc
        _ = (D.factorial:ℚ)*p^s.card*q^(D-Z.rank)*q^(Z.rank-s.card) := by rw [he,pow_add]; ring
        _ ≤ (D.factorial:ℚ)*p^s.card*q^(D-Z.rank)*p^(Z.rank-s.card) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hpq _) (by positivity)
        _ = _ := by
          conv_rhs => rw [he',pow_add,← he']
          ring
    · rw [ModularLattice.mixed_det_zero Z L s (Nat.lt_of_not_ge hs),abs_zero]
      positivity
  have hh := (Matrix.detRowAlternating : (Fin D → ℚ) [⋀^Fin D]→ₗ[ℚ] ℚ).toMultilinearMap.map_add_univ Z L
  change (Z+L).det = ∑ s : Finset (Fin D), (Matrix.of (s.piecewise Z L)).det at hh
  rw [hh]
  calc
    _ ≤ ∑ s : Finset (Fin D), |(Matrix.of (s.piecewise Z L)).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset (Fin D), (D.factorial:ℚ)*p^Z.rank*q^(D-Z.rank) := Finset.sum_le_sum fun s _=>hterm s
    _ = _ := by simp [Fintype.card_finset]; ring
end
end ModularFlatten

namespace ModularFlatten
open scoped BigOperators
noncomputable section
theorem mixed_small {r n D k B b c : Nat}
    (hn : 0<n) (hr : 0<r) (hD : D=r^n) (hk : k≤D)
    (hrb : r≤2^b) (hc : b+3≤c)
    (hsmall : (B+c)*k≤D) :
    (2:ℚ)^D*(D.factorial:ℚ)*((2:ℚ)^(B*n))^k*
      ((2:ℚ)^(-(c*n:Nat):ℤ))^(D-k) < 1 := by
  have hDb : D ≤ 2^(b*n) := by rw [hD,pow_mul]; exact Nat.pow_le_pow_left hrb n
  have hfac : (D.factorial:ℚ)≤(2:ℚ)^(b*n*D) := by
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow D).trans (Nat.pow_le_pow_left hDb D)
  have hp : (0:ℚ)≤(2:ℚ)^D := by positivity
  have hbound : (2:ℚ)^D*(D.factorial:ℚ)*((2:ℚ)^(B*n))^k*((2:ℚ)^(-(c*n:Nat):ℤ))^(D-k) ≤
      (2:ℚ)^D*(2:ℚ)^(b*n*D)*((2:ℚ)^(B*n))^k*((2:ℚ)^(-(c*n:Nat):ℤ))^(D-k) := by
    gcongr
  apply hbound.trans_lt
  have hE : (2:ℚ)^D*(2:ℚ)^(b*n*D)*((2:ℚ)^(B*n))^k*((2:ℚ)^(-(c*n:Nat):ℤ))^(D-k) =
      (2:ℚ)^((D:ℤ)+(b*n*D:Nat)+(B*n*k:Nat)-(c*n*(D-k):Nat)) := by
    rw [← pow_mul]
    simp only [← zpow_natCast]
    rw [← zpow_mul,← zpow_add₀ (by norm_num : (2:ℚ)≠0),← zpow_add₀ (by norm_num : (2:ℚ)≠0),← zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    congr 1
    push_cast
    ring
  rw [hE,← show (2:ℚ)^((0:ℤ))=1 by simp]
  apply zpow_lt_zpow_right₀ (by norm_num : (1:ℚ)<2)
  push_cast [Nat.cast_sub hk]
  have hpD : 0<D := by rw [hD]; positivity
  have h1 : (B:ℤ)*k+(c:ℤ)*k≤D := by exact_mod_cast (show B*k+c*k≤D by nlinarith)
  have h2 : (b:ℤ)+3≤c := by exact_mod_cast hc
  have hn' : (1:ℤ)≤n := by exact_mod_cast hn
  have hd' : (0:ℤ)<D := by exact_mod_cast hpD
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0:ℤ)≤n by positivity),
    mul_le_mul_of_nonneg_right h2 (show (0:ℤ)≤(n:ℤ)*D by positivity),
    mul_le_mul_of_nonneg_right hn' (show (0:ℤ)≤D by positivity)]
end
end ModularFlatten

namespace ModularFlatten
open Filter Topology
theorem eventually_rank_small (r K : Nat) (s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s < r) :
    ∀ᶠ n : Nat in atTop, ∀ k : Nat, (k:ℝ) ≤ s^n → K*k ≤ r^n := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hq : s/(r:ℝ) < 1 := (div_lt_one hr').mpr hsr
  have hq0 : 0 ≤ s/(r:ℝ) := div_nonneg hs hr'.le
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have hK : Tendsto (fun n : Nat=>(K:ℝ)*(s/(r:ℝ))^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht
  filter_upwards [hK.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn k hk
  have hpos : (0:ℝ) < (r:ℝ)^n := pow_pos hr' _
  have hmul : (K:ℝ)*s^n < (r:ℝ)^n := by
    rw [div_pow,← mul_div_assoc] at hn
    exact (div_lt_one hpos).mp hn
  exact_mod_cast ((mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ K)).trans hmul.le)
end ModularFlatten

namespace ModularFlatten
open scoped BigOperators
noncomputable section
theorem integer_det_lower {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ)
    (hM : M.det≠0) : (1:ℚ)≤|((Int.castRingHom ℚ).mapMatrix M).det| := by
  rw [← (Int.castRingHom ℚ).map_det]
  change (1:ℚ)≤|(M.det:ℚ)|
  exact_mod_cast (show (1:ℤ)≤|M.det| by have h := abs_pos.mpr hM; omega)

theorem power_minor_obstruction {r n B b c e : Nat} (A : Matrix (Fin r) (Fin r) ℤ) (u : ℤ)
    (hu : Odd u) (hA : A.det=2^e*u) (hn : 0<n) (hr : 0<r)
    (hc : e<c) (hrb : r≤2^b) (hcb : b+3≤c)
    (N : Matrix (Fin n→Fin r) (Fin n→Fin r) ℤ)
    (Z L : Matrix (Fin n→Fin r) (Fin n→Fin r) ℚ)
    (hM : (Int.castRingHom ℚ).mapMatrix (wordPower A n+ (2:ℤ)^(c*n) • N)=Z+L)
    (hZ : ∀ i j, |Z i j|≤(2:ℚ)^(B*n))
    (hL : ∀ i j, |L i j|≤(2:ℚ)^(-(c*n:Nat):ℤ))
    (hsmall : (B+c)*Z.rank≤r^n) : False := by
  classical
  let M := wordPower A n + (2:ℤ)^(c*n) • N
  let E : (Fin n→Fin r) ≃ Fin (r^n) := (Fintype.equivFin _).trans (finCongr (by simp))
  let Z' := Z.submatrix E.symm E.symm
  let L' := L.submatrix E.symm E.symm
  have hR : Z'.rank=Z.rank := Matrix.rank_submatrix _ _ _
  have hd : (Z'+L').det = (Z+L).det := by
    change ((Z+L).submatrix E.symm E.symm).det = _
    exact Matrix.det_submatrix_equiv_self E.symm _
  have hlow := integer_det_lower M (wordPower_high_nonzero A e u hu hA n c hn hc N)
  rw [hM,← hd] at hlow
  have hq : (0:ℚ)<(2:ℚ)^(-(c*n:Nat):ℤ) := by positivity
  have hpq : (2:ℚ)^(-(c*n:Nat):ℤ)≤(2:ℚ)^(B*n) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hhigh := det_mixed_bound Z' L' _ _ hq hpq (fun i j=>hZ _ _) (fun i j=>hL _ _)
  rw [hR] at hhigh
  have hZR : Z.rank ≤ r^n := by
    have hh := Matrix.rank_le_card_width Z
    simpa using hh
  have hs := mixed_small hn hr rfl hZR hrb hcb hsmall
  exact (not_lt_of_ge hlow) (hhigh.trans_lt hs)
end
end ModularFlatten

namespace ModularFlatten
open scoped BigOperators
noncomputable section
theorem rank_scale {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℚ) (q : ℚ) (hq : q≠0) :
    (q • A).rank=A.rank := Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hq)
theorem rank_zero_eq_zero {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℚ) (h : A.rank=0) : A=0 := by
  classical
  ext i j
  have hminor := Matrix.rank_submatrix_le_of_finite_width A (fun _ : Unit=>i) (fun _ : Unit=>j)
  have hh : (A.submatrix (fun _ : Unit=>i) (fun _ : Unit=>j)).rank=0 := by omega
  by_contra hne
  have hdet : (A.submatrix (fun _ : Unit=>i) (fun _ : Unit=>j)).det≠0 := by
    simpa [Matrix.det_unique] using hne
  have hr := Matrix.rank_of_det_ne_zero hdet
  simp at hr
  omega
end
end ModularFlatten


namespace ModRank
noncomputable section
open scoped BigOperators Matrix
theorem exists_minor {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℚ) :
    ∃ (i : Fin A.rank→R) (j : Fin A.rank→C), (A.submatrix i j).det≠0 := by
  classical
  have h : ∃ f : Fin A.rank→C→ℚ, (∀ i, f i∈Set.range A.row) ∧ LinearIndependent ℚ f := by
    rw [← A.finrank_span_range_row]
    obtain ⟨f,hf,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.row)
    exact ⟨f,hf,hl⟩
  obtain ⟨f,hf,hlin⟩ := h
  choose i hi using hf
  let B := A.submatrix i id
  have hb : LinearIndependent ℚ B.row := by
    convert hlin using 1
    funext x
    exact hi x
  have hbr : B.rank=A.rank := by simpa using hb.rank_matrix
  have h : ∃ g : Fin A.rank→(Fin A.rank→ℚ), (∀ i, g i∈Set.range B.col) ∧ LinearIndependent ℚ g := by
    have he : Module.finrank ℚ (Submodule.span ℚ (Set.range B.col))=A.rank := B.finrank_span_range_col.trans hbr
    obtain ⟨g,hg,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range B.col)
    refine ⟨g ∘ (finCongr he.symm),fun i=>hg _,hl.comp _ (finCongr he.symm).injective⟩
  obtain ⟨g,hg,hgl⟩ := h
  choose j hj using hg
  let M := B.submatrix id j
  have hm : LinearIndependent ℚ Mᵀ.row := by
    convert hgl using 1
    funext x
    exact hj x
  have hr : M.rank=A.rank := by
    rw [← Matrix.rank_transpose M,hm.rank_matrix,Fintype.card_fin]
  have hu : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr))
  exact ⟨i,j, ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero⟩
end
end ModRank
namespace ModRank
open ModOrder SpectralCompact
open scoped BigOperators Matrix
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
def powerEncode (X : ModOrder.Tensor I) (i : I) : (n : Nat) → (Fin n→Fin (X.1 i))→Fin ((tensorPower X n).1 i)
  | 0,_ => ⟨0,by change 0<1; decide⟩
  | n+1,v => finProdFinEquiv (powerEncode X i n (fun k=>v k.castSucc), v (Fin.last n))

theorem power_entries (X : ModOrder.Tensor I) (n : Nat) (v : Fin n→ModOrder.Coordinates X.1) :
    (tensorPower X n).2 (fun j=>powerEncode X j n (fun k=>v k j)) = ∏ k : Fin n,X.2 (v k) := by
  induction n with
  | zero => simp [tensorPower,SpectralCompact.one]
  | succ n ih =>
    change (tensorPower X n).2 (fun j=>(finProdFinEquiv.symm (powerEncode X j (n+1) (fun k=>v k j))).1) *
      X.2 (fun j=>(finProdFinEquiv.symm (powerEncode X j (n+1) (fun k=>v k j))).2) = _
    simp only [powerEncode,Equiv.symm_apply_apply]
    rw [ih (fun k=>v k.castSucc),Fin.prod_univ_castSucc]

variable (B : Set I) [DecidablePred (fun i : I=>i∈B)]
abbrev RowIndex (X : ModOrder.Tensor I) := SpectralRestrict.Row B X.1
abbrev RhsIndex (X : ModOrder.Tensor I) := SpectralRestrict.Col B X.1
abbrev flatMatrix (X : ModOrder.Tensor I) := SpectralRestrict.flatten B X.2

def minorRows (X : ModOrder.Tensor I) (n r : Nat) (i : Fin r→RowIndex B X)
    (v : Fin n→Fin r) : RowIndex B (tensorPower X n) :=
  fun j=>powerEncode X j.val n (fun k=>i (v k) j)

def minorCols (X : ModOrder.Tensor I) (n r : Nat) (i : Fin r→RhsIndex B X)
    (v : Fin n→Fin r) : RhsIndex B (tensorPower X n) :=
  fun j=>powerEncode X j.val n (fun k=>i (v k) j)

theorem minorPower_eq (X : ModOrder.Tensor I) (n r : Nat)
    (i : Fin r→RowIndex B X) (j : Fin r→RhsIndex B X) :
    (flatMatrix B (tensorPower X n)).submatrix (minorRows B X n r i) (minorCols B X n r j) =
      ModularFlatten.wordPower ((flatMatrix B X).submatrix i j) n := by
  ext x y
  change (tensorPower X n).2 (SpectralRestrict.merge B (minorRows B X n r i x) (minorCols B X n r j y)) = _
  have he : SpectralRestrict.merge B (minorRows B X n r i x) (minorCols B X n r j y) =
      fun s=>powerEncode X s n (fun k=>SpectralRestrict.merge B (i (x k)) (j (y k)) s) := by
    funext s
    by_cases hs : s∈B <;> simp [SpectralRestrict.merge,minorRows,minorCols,hs]
  rw [he,power_entries]
  rfl

theorem rank_power (X : ModOrder.Tensor I) (n : Nat) :
    (flatMatrix B (tensorPower X n)).rank = (flatMatrix B X).rank^n := by
  induction n with
  | zero =>
    change (flatMatrix B (SpectralCompact.one : ModOrder.Tensor I)).rank=1
    haveI : Unique (RowIndex B (SpectralCompact.one : ModOrder.Tensor I)) := by
      change Unique (∀ _ : {i : I // i∈B}, Fin 1)
      infer_instance
    haveI : Unique (RhsIndex B (SpectralCompact.one : ModOrder.Tensor I)) := by
      change Unique (∀ _ : {i : I // i∉B}, Fin 1)
      infer_instance
    let e := Equiv.ofUnique (RowIndex B (SpectralCompact.one : ModOrder.Tensor I)) (Fin 1)
    let d := Equiv.ofUnique (RhsIndex B (SpectralCompact.one : ModOrder.Tensor I)) (Fin 1)
    have he : (flatMatrix B (SpectralCompact.one : ModOrder.Tensor I)).submatrix e.symm d.symm = (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
      ext i j
      have hij : i=j := Subsingleton.elim _ _
      change (1:ℚ)=(1 : Matrix (Fin 1) (Fin 1) ℚ) i j
      simp [Matrix.one_apply,hij]
    rw [← Matrix.rank_submatrix _ e.symm d.symm,he,Matrix.rank_one,Fintype.card_fin]
  | succ n ih =>
    rw [pow_succ,← ih]
    exact SpectralKron.flatten_tensorProduct_rank B (tensorPower X n).1 X.1 (tensorPower X n).2 X.2

end
end ModRank
namespace ModRank
set_option backward.isDefEq.respectTransparency false
open ModOrder
open scoped BigOperators Matrix Kronecker
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (B : Set I) [DecidablePred (fun i : I=>i∈B)]
def copyRow (X : ModOrder.Tensor I) (m : Nat) (hB : B.Nonempty) : Fin m×RowIndex B X ↪ RowIndex B (copies m X) where
  toFun p := fun i=> finProdFinEquiv (p.1,p.2 i)
  inj' := by
    intro p q h
    have hh (i : {i : I // i∈B}) := finProdFinEquiv.injective (congrFun h i)
    obtain ⟨i,hi⟩ := hB
    have h1 : p.1=q.1 := congrArg (fun z : Fin m × Fin (X.1 i)=>z.1) (hh ⟨i,hi⟩)
    apply Prod.ext h1
    funext j
    exact congrArg (fun z : Fin m × Fin (X.1 j.val)=>z.2) (hh j)

def copyCol (X : ModOrder.Tensor I) (m : Nat) (hc : Bᶜ.Nonempty) : Fin m×RhsIndex B X ↪ RhsIndex B (copies m X) where
  toFun p := fun i=> finProdFinEquiv (p.1,p.2 i)
  inj' := by
    intro p q h
    have hh (i : {i : I // i∉B}) := finProdFinEquiv.injective (congrFun h i)
    obtain ⟨i,hi⟩ := hc
    have h1 : p.1=q.1 := congrArg (fun z : Fin m × Fin (X.1 i)=>z.1) (hh ⟨i,hi⟩)
    apply Prod.ext h1
    funext j
    exact congrArg (fun z : Fin m × Fin (X.1 j.val)=>z.2) (hh j)

theorem rank_copies (X : ModOrder.Tensor I) (m : Nat) (hB : B.Nonempty) (hc : Bᶜ.Nonempty) :
    (flatMatrix B (copies m X)).rank = m*(flatMatrix B X).rank := by
  let e := copyRow B X m hB
  let d := copyCol B X m hc
  have hrow (i : RowIndex B (copies m X)) (hi : i∉Set.range e) (j : RhsIndex B (copies m X)) :
      flatMatrix B (copies m X) i j=0 := by
    change (copies m X).2 (SpectralRestrict.merge B i j)=0
    unfold copies
    dsimp only
    split
    · rename_i h
      exfalso
      apply hi
      obtain ⟨s,hs⟩ := hB
      refine ⟨((finProdFinEquiv.symm (i ⟨s,hs⟩)).1,fun t=>(finProdFinEquiv.symm (i t)).2),?_⟩
      funext t
      change finProdFinEquiv ((finProdFinEquiv.symm (i ⟨s,hs⟩)).1,(finProdFinEquiv.symm (i t)).2)=i t
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext (by simpa [SpectralRestrict.merge,hs,t.property] using h s t.val) rfl
    · rfl
  have hcol (j : RhsIndex B (copies m X)) (hj : j∉Set.range d) (i : RowIndex B (copies m X)) :
      flatMatrix B (copies m X) i j=0 := by
    change (copies m X).2 (SpectralRestrict.merge B i j)=0
    unfold copies
    dsimp only
    split
    · rename_i h
      exfalso
      apply hj
      obtain ⟨s,hs⟩ := hc
      refine ⟨((finProdFinEquiv.symm (j ⟨s,hs⟩)).1,fun t=>(finProdFinEquiv.symm (j t)).2),?_⟩
      funext t
      change finProdFinEquiv ((finProdFinEquiv.symm (j ⟨s,hs⟩)).1,(finProdFinEquiv.symm (j t)).2)=j t
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      have hs' : s∉B := hs
      exact Prod.ext (by simpa [SpectralRestrict.merge,hs',t.property] using h s t.val) rfl
    · rfl
  rw [SpectralBlock.rank_of_supported _ e d hrow hcol]
  have he : (flatMatrix B (copies m X)).submatrix e d = (1 : Matrix (Fin m) (Fin m) ℚ) ⊗ₖ flatMatrix B X := by
    ext i j
    change (copies m X).2 (SpectralRestrict.merge B (e i) (d j)) = _
    have hR (s : I) (hs : s∈B) : finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s) = (i.1,i.2 ⟨s,hs⟩) := by
      simp only [SpectralRestrict.merge, dif_pos hs]
      change finProdFinEquiv.symm (finProdFinEquiv (i.1,i.2 ⟨s,hs⟩)) = _
      exact Equiv.symm_apply_apply _ _
    have hC (s : I) (hs : s∉B) : finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s) = (j.1,j.2 ⟨s,hs⟩) := by
      simp only [SpectralRestrict.merge, dif_neg hs]
      change finProdFinEquiv.symm (finProdFinEquiv (j.1,j.2 ⟨s,hs⟩)) = _
      exact Equiv.symm_apply_apply _ _
    unfold copies
    dsimp only
    rw [Matrix.kronecker_apply,Matrix.one_apply]
    by_cases hh : i.1=j.1
    · have hlabel (s : I) : (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s)).1=i.1 := by
        by_cases hs : s∈B
        · rw [hR s hs]
        · rw [hC s hs,hh]
      have hentry : (fun s=> (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s)).2) =
          SpectralRestrict.merge B i.2 j.2 := by
        funext s
        by_cases hs : s∈B
        · rw [hR s hs]; simp [SpectralRestrict.merge,hs]
        · rw [hC s hs]; simp [SpectralRestrict.merge,hs]
      have hall : ∀ s t, (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s)).1=
        (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) t)).1 := by simp only [hlabel, implies_true]
      split
      · simp only [one_mul]
        exact congrArg X.2 hentry
      · rename_i hn
        exact False.elim (hn hall)
    · have hn : ¬ ∀ s t, (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) s)).1=
        (finProdFinEquiv.symm (SpectralRestrict.merge B (e i) (d j) t)).1 := by
        intro h
        obtain ⟨s,hs⟩ := hB
        obtain ⟨t,ht⟩ := hc
        have hh' := h s t
        rw [hR s hs,hC t ht] at hh'
        exact hh hh'
      split
      · rename_i ht
        exact False.elim (hn ht)
      · simp only [zero_mul]
  rw [he,SpectralKron.rank_kron,Matrix.rank_one,Fintype.card_fin]
end
end ModRank
namespace ModRank
set_option backward.isDefEq.respectTransparency false
open ModOrder SpectralCompact
open scoped BigOperators Matrix
open Classical Filter Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (B : Set I) [DecidablePred (fun i : I=>i∈B)]

theorem exists_eps (r s : Nat) (h : s < r) :
    ∃ ε : ℝ, 0 < ε ∧ Real.rpow 2 ε*(s:ℝ) < r := by
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  by_cases hs : s=0
  · exact ⟨1,by norm_num,by simpa [hs] using hr⟩
  have hs' : (0:ℝ) < s := by exact_mod_cast (Nat.pos_of_ne_zero hs)
  have hratio : 1 < (r:ℝ)/s := (one_lt_div hs').mpr (by exact_mod_cast h)
  let ε := Real.logb 2 ((r:ℝ)/s)/2
  have hl : 0 < Real.logb 2 ((r:ℝ)/s) := Real.logb_pos (by norm_num) hratio
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  have he : Real.rpow 2 ε < Real.rpow 2 (Real.logb 2 ((r:ℝ)/s)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by dsimp [ε]; linarith)
  change (2:ℝ)^ε < (2:ℝ)^Real.logb 2 ((r:ℝ)/s) at he
  rw [Real.rpow_logb (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ)≠1) (by positivity : 0 < (r:ℝ)/s)] at he
  exact (lt_div_iff₀ hs').mp he

theorem test_rank (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    (X Y : ModOrder.Tensor I) (hX : integral X) (ht : test X Y) :
    (flatMatrix B X).rank ≤ (flatMatrix B Y).rank := by
  by_contra hn
  let r := (flatMatrix B X).rank
  let s := (flatMatrix B Y).rank
  have hsr : s < r := Nat.lt_of_not_ge hn
  have hr : 0 < r := by omega
  obtain ⟨i,j,hminor⟩ := exists_minor (flatMatrix B X)
  choose m hm using (fun x y : Fin r => hX (SpectralRestrict.merge B (i x) (j y)))
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of m
  have hA : (Int.castRingHom ℚ).mapMatrix A=(flatMatrix B X).submatrix i j := by
    ext x y
    exact (hm x y).symm
  have hdet : A.det≠0 := by
    intro he
    apply hminor
    rw [← hA,← (Int.castRingHom ℚ).map_det,he,map_zero]
  obtain ⟨e,u,hu,hdu⟩ := ModularFlatten.odd_det_factor _ hdet
  obtain ⟨ε,hε,hεs⟩ := exists_eps r s hsr
  obtain ⟨E,hE⟩ := exists_nat_ge ε
  obtain ⟨b,hb⟩ := exists_power_bound Y
  let c := e+r+3
  have hc : 0 < c := by dsimp [c]; omega
  obtain ⟨C,N,hcheck⟩ := ht ε hε c hc
  let W := (E+b)*Fintype.card I+b+C*Fintype.card I
  have hs0 : 0 ≤ Real.rpow 2 ε*(s:ℝ) := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hev := ModularFlatten.eventually_rank_small r (W+c) (Real.rpow 2 ε*(s:ℝ)) hr hs0 hεs
  obtain ⟨n,hn⟩ : ∃ n : Nat, 0 < n ∧ N ≤ n ∧
      ∀ k : Nat, (k:ℝ) ≤ (Real.rpow 2 ε*(s:ℝ))^n → (W+c)*k ≤ r^n := by
    have he' := hev.and ((eventually_ge_atTop (1:Nat)).and (eventually_ge_atTop N))
    obtain ⟨n,hn⟩ := he'.exists
    exact ⟨n,by omega,hn.2.2,hn.1⟩
  obtain ⟨m,hmr,Map,hMap,G,L,hG,hL,hEq⟩ := hcheck n hn.2.1
  let Xn := tensorPower X n
  let supply := copies m (tensorPower Y n)
  let ri := minorRows B X n r i
  let cj := minorCols B X n r j
  let Z := (SpectralRestrict.flatten B (applyMaps supply.2 Map)).submatrix ri cj
  let Low := (SpectralRestrict.flatten B L).submatrix ri cj
  choose High hHigh using hG
  let NN : Matrix (Fin n→Fin r) (Fin n→Fin r) ℤ :=
    Matrix.of fun x y=>-High (SpectralRestrict.merge B (ri x) (cj y))
  have hPowerCast : (Int.castRingHom ℚ).mapMatrix (ModularFlatten.wordPower A n) =
      ModularFlatten.wordPower ((Int.castRingHom ℚ).mapMatrix A) n := by
    ext x y
    simp [ModularFlatten.wordPower,Int.cast_prod]
  have hPower := minorPower_eq B X n r i j
  rw [← hA,← hPowerCast] at hPower
  have hmat : (Int.castRingHom ℚ).mapMatrix (ModularFlatten.wordPower A n+ (2:ℤ)^(c*n) • NN)=Z+Low := by
    ext x y
    have hh := congrArg (fun M : Matrix (Fin n→Fin r) (Fin n→Fin r) ℚ=>M x y) hPower
    change Xn.2 (SpectralRestrict.merge B (ri x) (cj y)) =
      ((ModularFlatten.wordPower A n x y : ℤ):ℚ) at hh
    change (((ModularFlatten.wordPower A n+(2:ℤ)^(c*n) • NN) x y : ℤ):ℚ)=_
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    change (((ModularFlatten.wordPower A n) x y : ℤ):ℚ)+(2:ℚ)^(c*n)*(NN x y:ℚ)=
       applyMaps supply.2 Map (SpectralRestrict.merge B (ri x) (cj y))+L (SpectralRestrict.merge B (ri x) (cj y))
    rw [← hh,hEq,hHigh]
    simp [NN]
    ring
  have hRank : Z.rank ≤ m*s^n := by
    calc
      _ ≤ (SpectralRestrict.flatten B (applyMaps supply.2 Map)).rank := Matrix.rank_submatrix_le_of_finite_width _ _ _
      _ ≤ (flatMatrix B supply).rank := SpectralRestrict.rank_restrict B supply.2 _ Map (fun _=>by
        simp only [ModOrder.applyMaps]
        apply Finset.sum_congr (by ext; simp)
        intro x _
        congr 1)
      _ = _ := by rw [rank_copies B _ _ hB hBc,rank_power B]
  have hRankR : (Z.rank:ℝ) ≤ (Real.rpow 2 ε*(s:ℝ))^n := by
    calc
      _ ≤ (m:ℝ)*(s:ℝ)^n := by exact_mod_cast hRank
      _ ≤ Real.rpow 2 (ε*(n:ℝ))*(s:ℝ)^n := mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = _ := by
        change (2:ℝ)^(ε*(n:ℝ))*(s:ℝ)^n=((2:ℝ)^ε*(s:ℝ))^n
        rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,mul_pow]
  have hm2 : m ≤ 2^(E*n) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right hE (by positivity : (0:ℝ) ≤ n))
    rw [← Nat.cast_mul,Real.rpow_natCast] at h
    exact_mod_cast hmr.trans h
  have hz (x y) : |Z x y| ≤ (2:ℚ)^(W*n) := by
    have hAbs : ∀ v, |supply.2 v| ≤ (2:ℚ)^(b*n) := by
      intro v
      unfold supply copies
      dsimp only
      split
      · exact power_entry_bound Y b hb.2 n _
      · simp
    have hCard := card_copies_power_bound Y b n m E hb.1 hm2
    have h := applyMaps_abs_bound supply.2 Map ((2:ℚ)^(C*n)) ((2:ℚ)^(b*n)) (by positivity) (by positivity)
      hAbs (fun i x y=>(hMap i y x).2.2) (SpectralRestrict.merge B (ri x) (cj y))
    apply h.trans
    calc
      _ ≤ (2:ℚ)^((E+b)*n*Fintype.card I)*(2:ℚ)^(b*n)*((2:ℚ)^(C*n))^(Fintype.card I) := by gcongr; exact_mod_cast hCard
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; dsimp [W]; ring
  have hlow (x y) : |Low x y| ≤ (2:ℚ)^(-(c*n:Nat):ℤ) := by
    rw [zpow_neg,zpow_natCast]
    exact hL _
  exact ModularFlatten.power_minor_obstruction A u hu hdu hn.1 hr (by dsimp [c]; omega)
    (ModOrder.nat_le_pow2 r) (by dsimp [c]; omega) NN Z Low hmat hz hlow (hn.2.2 _ hRankR)

end
end ModRank
namespace ModRank
open ModOrder SpectralCompact Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (B : Set I) [DecidablePred (fun i : I=>i∈B)]
theorem modular_rank (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    (X Y : ModOrder.Tensor I) (h : ModOrder.modular X Y) :
    (flatMatrix B X).rank ≤ (flatMatrix B Y).rank := by
  obtain ⟨a,b,ha,hb,hX,hY,ht⟩ := h
  have hh := test_rank B hB hBc (scale a X) (scale b Y) hX ht
  change (a • flatMatrix B X).rank ≤ (b • flatMatrix B Y).rank at hh
  rwa [ModularFlatten.rank_scale _ _ ha,ModularFlatten.rank_scale _ _ hb] at hh
end
end ModRank
namespace ModRank
open ModOrder Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (B : Set I) [DecidablePred (fun i : I=>i∈B)]
theorem zero_supply (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    (X Y : ModOrder.Tensor I) (h : ModOrder.modular X Y) (hz : ∀ y, Y.2 y=0) : ∀ x,X.2 x=0 := by
  have hY : flatMatrix B Y=0 := by ext i j; exact hz _
  have hX := modular_rank B hB hBc X Y h
  rw [hY,Matrix.rank_zero] at hX
  have hm := ModularFlatten.rank_zero_eq_zero (flatMatrix B X) (by omega)
  intro x
  let i : RowIndex B X := fun j=>x j.val
  let j : RhsIndex B X := fun k=>x k.val
  have he : SpectralRestrict.merge B i j=x := by
    funext s
    by_cases hs : s∈B <;> simp [SpectralRestrict.merge,hs,i,j]
  have hh := congrArg (fun m=>m i j) hm
  change X.2 (SpectralRestrict.merge B i j)=0 at hh
  rwa [he] at hh
end
end ModRank

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
namespace ModularCone
open SpectralCompact SeparationCone SeparationJoin
open scoped BigOperators
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [Nonempty J]
noncomputable local instance : DecidableEq J := Classical.decEq J
variable (R : Tensor k J → Tensor k J → Prop)
def spec : Set (Quot (@equivalent k J _ _ _) → NNReal) :=
  {F | F ∈ SpectralCompact.spectrum ∧ ∀ U V, R U V → F (cl V) ≤ F (cl U)}
theorem spec_compact : IsCompact (spec R) := by
  have hc : IsClosed {F : Quot (@equivalent k J _ _ _) → NNReal | ∀ U V, R U V → F (cl V) ≤ F (cl U)} := by
    have hclosed (U V : Tensor k J) : IsClosed {F : Quot (@equivalent k J _ _ _) → NNReal | F (cl V) ≤ F (cl U)} := isClosed_le (continuous_apply (cl V)) (continuous_apply (cl U))
    convert isClosed_iInter (fun U : Tensor k J => isClosed_iInter (fun V : Tensor k J => isClosed_iInter (fun _ : R U V => hclosed U V))) using 1
    ext F
    simp
  exact SpectralCompact.compact.inter_right hc
def cone : Set (A (k:=k) (J:=J)) :=
  {z | ∃ n : Nat, ∃ U V : Fin n → Tensor k J, ∃ S : Fin n → NZ (k:=k) (J:=J),
      (∀ i, R (U i) (V i)) ∧ z = ∑ i, Localization.mk (image (U i) - image (V i)) (denom (S i))}
local notation "P" => cone R
variable (hext : ∀ U V, restricts U V → R U V)
include hext in
theorem old_subset : SeparationCone.P ⊆ P := by
  rintro z ⟨n,U,V,S,h,rfl⟩
  exact ⟨n,U,V,S,fun i=>hext _ _ (h i),rfl⟩

theorem eval_nonneg [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hR : ∀ U V, R U V → F (cl V) ≤ F (cl U))
    (z : A (k:=k) (J:=J)) (hz : z ∈ P) : 0 ≤ evalLocalized F hF z := by
  obtain ⟨n,U,V,S,hrs,rfl⟩ := hz
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [eval_mk, map_sub (evalCompletion F hF),eval_image,eval_image]
  apply div_nonneg
  · exact sub_nonneg.mpr (by exact_mod_cast hR _ _ (hrs i))
  · exact (eval_denominator_pos F hF _).le

theorem neg_one_not_mem [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum) (hR : ∀ U V, R U V → F (cl V) ≤ F (cl U)) :
    (-1 : A (k:=k) (J:=J)) ∉ P := by
  intro h
  have hh := eval_nonneg R F hF hR _ h
  norm_num at hh

theorem zero_mem : (0 : A (k:=k) (J:=J)) ∈ P := by
  refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · simp

theorem add_mem (x y : A (k:=k) (J:=J)) (hx : x ∈ P) (hy : y ∈ P) :
    x+y ∈ P := by
  obtain ⟨n,U,V,S,hr,rfl⟩ := hx
  obtain ⟨m,U',V',S',hr',rfl⟩ := hy
  refine ⟨n+m,Fin.addCases U U',Fin.addCases V V',Fin.addCases S S',?_,?_⟩
  · intro i; refine Fin.addCases ?_ ?_ i
    · intro j; simpa using hr j
    · intro j; simpa using hr' j
  · rw [Fin.sum_univ_add]
    simp

theorem fraction_mul_mem [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hprod : ∀ U V T : Tensor k J, R U V → R (tensorProduct T U) (tensorProduct T V))
    (T : Tensor k J) (D0 : NZ (k:=k) (J:=J)) (z : A (k:=k) (J:=J)) (hz : z ∈ P) :
    Localization.mk (image T) (denom D0) * z ∈ P := by
  classical
  obtain ⟨n,U,V,S,hrs,rfl⟩ := hz
  choose S' hS' using fun i : Fin n => denominator_single F hF (denom D0 * denom (S i))
  refine ⟨n,fun i => tensorProduct T (U i),fun i => tensorProduct T (V i),S',fun i => hprod _ _ _ (hrs i),?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Localization.mk_mul,hS',image_product,image_product,mul_sub]

theorem nonneg_rational_scale [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hprod : ∀ U V T : Tensor k J, R U V → R (tensorProduct T U) (tensorProduct T V))
    (q : ℚ) (hq : 0 ≤ q) (x : A (k:=k) (J:=J)) (hx : x ∈ P) :
    rationalMap F hF q * x ∈ P := by
  obtain ⟨T,S,he⟩ := rational_tensor_fraction F hF q hq
  rw [he]
  exact fraction_mul_mem R F hF hprod T S x hx

include hext in
theorem separateModular (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (hR : ∀ U V, R U V → F (cl V) ≤ F (cl U))
    (hprodR : ∀ U V T, R U V → R (tensorProduct T U) (tensorProduct T V))
    (z : A (k:=k) (J:=J)) (hz : z ∉ P) :
    ∃ e : A (k:=k) (J:=J) →+* ℝ, (∃ G ∈ spec R, ∀ U : Tensor k J, e (g U) = (G (cl U) : ℝ)) ∧ e z ≤ 0 := by
  letI := rationalAlgebra F hF
  have h0 : (0 : A (k:=k) (J:=J)) ∈ P := zero_mem R
  have h1 : (1 : A (k:=k) (J:=J)) ∈ P := old_subset R hext (one_mem F hF)
  have hd (n : Nat) : (n : A (k:=k) (J:=J)) ∈ P := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [Nat.cast_succ] using ModularCone.add_mem R _ _ ih h1
  have hb (x : A (k:=k) (J:=J)) : ∃ n : Nat, (n : A)-x ∈ P ∧ (n : A)+x ∈ P := by
    obtain ⟨n,m,hn,hm⟩ := archimedean_bounds F hF hbound x
    refine ⟨n+m,?_,?_⟩
    · convert ModularCone.add_mem R _ _ (hd n) (old_subset R hext hm) using 1 <;> push_cast <;> ring
    · convert ModularCone.add_mem R _ _ (hd m) (old_subset R hext hn) using 1 <;> push_cast <;> ring
  have hs (r : ℚ) (x : A (k:=k) (J:=J)) (hr : 0 ≤ r) (hx : x ∈ P) : r • x ∈ P := by
    change rationalMap F hF r * x ∈ P
    exact nonneg_rational_scale R F hF hprodR r hr x hx
  obtain ⟨l0,hl0,hp0,hz0⟩ := SeparationExtreme.separate P h0 h1 (neg_one_not_mem R F hF hR) (ModularCone.add_mem R) hs hb z hz
  obtain ⟨l,hl,hp,hneg,he⟩ := SeparationExtreme.extreme_min P hb z l0 hl0 hp0 hz0
  have hExtreme : SeparationMultiplicative.Extreme P l := by
    intro l1 l2 hL1 hL2
    exact he l1 l2 hL1.1 hL2.1 hL1.2 hL2.2
  have hgen (U : Tensor k J) : ∀ h, l (g U * h) = l (g U) * l h := by
    by_cases hU : U.2 = 0
    · have hcz : cl U = cl (zero : Tensor k J) := (SeparationTensorBridge.zero_iff U).mpr hU
      have heq : g U = 0 := by
        unfold g SeparationCone.image
        rw [hcz]
        exact g_zero (k:=k) (J:=J)
      simp [heq]
    have hU1 := SeparationTensorBridge.restrict_one U hU
    let C : Tensor k J := directSum U one
    let S : NZ (k:=k) (J:=J) := ⟨C,fun hc => SeparationTensorBridge.ds_nonzero_left U one hU ((SeparationTensorBridge.zero_iff C).mp hc)⟩
    let s := g U
    let t : A (k:=k) (J:=J) := Localization.mk (SeparationCone.image one) (denom S)
    have ht : t * (1+s) = 1 := by
      have hC : g C = 1+s := by
        rw [show C = directSum U one from rfl,g_sum,g_one,add_comm]
      rw [← hC]
      unfold t g
      rw [SeparationCone.image_one,Localization.mk_mul,mul_one,one_mul]
      exact Localization.mk_self (denom S)
    have hPv : ∀ x ∈ P, t*x ∈ P := fun x hx => fraction_mul_mem R F hF hprodR one S x hx
    have hPu : ∀ x ∈ P, (t*s)*x ∈ P := by
      intro x hx
      have htS : t*s = Localization.mk (SeparationCone.image U) (denom S) := by
        unfold t s g
        rw [SeparationCone.image_one,Localization.mk_mul,mul_one,one_mul]
      rw [htS]
      exact fraction_mul_mem R F hF hprodR U S x hx
    obtain ⟨n,hn,_⟩ := hb (g C)
    have hn' := hPv ((n : A) - g C) hn
    have htC : t*g C = 1 := by
      rw [show C = directSum U one from rfl,g_sum,g_one,add_comm]; exact ht
    have hh : (n : A)*t - 1 ∈ P := by
      convert hn' using 1
      rw [mul_sub,htC,mul_comm (n:A) t]
    have hhn := hp _ hh
    have hv : 0 < l t := by
      rw [map_sub, hl] at hhn
      have hlin : l ((n : A)*t) = (n : ℝ)*l t := by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [hlin] at hhn
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) h
      linarith
    have hsp : s-1 ∈ P := by simpa [s,g_one] using old_subset R hext (g_diff_mem F hF U one hU1)
    have hpU := hPv (s-1) hsp
    have htU : t*s-t ∈ P := by simpa [mul_sub] using hpU
    have hu := hp _ htU
    rw [map_sub] at hu
    exact SeparationMultiplicative.extreme_multiplier P l ⟨hl,hp⟩ hExtreme s t ht (by linarith) hv hPu hPv
  have hmul := SeparationMultiplicative.localized_generated (ideal (k:=k) (J:=J)) denominators l hl (by
    intro i
    induction i using Quot.inductionOn with
    | _ U =>
      change ∀ h, l (g U * h) = l (g U) * l h
      exact hgen U)
  let e : A (k:=k) (J:=J) →+* ℝ := { toFun := l, map_zero' := l.map_zero, map_one' := hl, map_add' := l.map_add, map_mul' := hmul }
  have hnonneg (U : Tensor k J) : 0 ≤ l (g U) := by
    have h := hp _ (old_subset R hext (g_diff_mem F hF U zero (restrict_zero U)))
    simpa [g_zero] using h
  let G : Quot (@equivalent k J _ _ _) → NNReal := Quot.lift (fun U => ⟨l (g U), hnonneg U⟩)
    (fun U V h => by
      have heq : g U = g V := by unfold g SeparationCone.image; rw [show cl U = cl V from Quot.sound h]
      apply NNReal.eq
      exact congrArg l heq)
  refine ⟨e, ⟨G,?_,fun U => rfl⟩,hneg⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply NNReal.eq; change l (g (zero : Tensor k J)) = 0; simp [g_zero]
  · apply NNReal.eq; change l (g (one : Tensor k J)) = 1; simp [g_one,hl]
  · intro U V; apply NNReal.eq; change l (g (directSum U V)) = l (g U) + l (g V); rw [g_sum,map_add]
  · intro U V; apply NNReal.eq; change l (g (tensorProduct U V)) = l (g U) * l (g V); rw [g_mul,hmul]
  · intro U V h; change l (g V) ≤ l (g U)
    have hh := hp _ (old_subset R hext (g_diff_mem F hF U V h))
    rw [map_sub] at hh
    linarith
  · intro U V h
    change l (g V) ≤ l (g U)
    have hdiff : g U - g V ∈ P := by
      let S : NZ (k:=k) (J:=J) := ⟨one,oneNZ F hF⟩
      have hd : denom S = 1 := Subtype.ext SeparationCone.image_one
      refine ⟨1,fun _ => U,fun _ => V,fun _ => S,fun _ => h,?_⟩
      simp [g,hd,Localization.mk_eq_mk',IsLocalization.mk'_one]
    have hh := hp _ hdiff
    rw [map_sub] at hh
    linarith


theorem uniformGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ spec R) (U L : Tensor k J)
    (h : ∀ F ∈ spec R, F (cl L) < F (cl U)) :
    ∃ b : Nat, 1 ≤ b ∧ ∀ F ∈ spec R,
      (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ) := by
  let f : (Quot (@equivalent k J _ _ _) → NNReal) → ℝ :=
    fun F => (F (cl U) : ℝ) - (F (cl L) : ℝ)
  have hc : Continuous f := (NNReal.continuous_coe.comp (continuous_apply _)).sub
    (NNReal.continuous_coe.comp (continuous_apply _))
  obtain ⟨F₁,h₁,hmin⟩ := (spec_compact R).exists_isMinOn ⟨F₀,h₀⟩ hc.continuousOn
  have hp : 0 < f F₁ := sub_pos.mpr (by exact_mod_cast h F₁ h₁)
  obtain ⟨C,hC⟩ := spectrum_bound (k:=k) (J:=J)
  obtain ⟨b,hb⟩ := exists_nat_gt ((C (cl L) : ℝ) / f F₁)
  have hbc : (C (cl L) : ℝ) < (b : ℝ) * f F₁ := (div_lt_iff₀ hp).mp hb
  have hbpos : 1 ≤ b := by
    by_contra! hh
    have : b = 0 := by omega
    simp [this] at hbc
  refine ⟨b,hbpos,?_⟩
  intro F hF
  have hl : (F (cl L) : ℝ) ≤ (C (cl L) : ℝ) := by exact_mod_cast hC F hF.1 (cl L)
  have hm : f F₁ ≤ f F := hmin hF
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ (b : ℝ) by positivity)
  have hlt := hl.trans_lt (hbc.trans_le hmul)
  dsimp [f] at hlt
  nlinarith

include hext in
theorem coneGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ spec R) (hprodR : ∀ U V T, R U V → R (tensorProduct T U) (tensorProduct T V))
    (U L : Tensor k J) (b : Nat)
    (h : ∀ F ∈ spec R, (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ)) :
    ((b : A (k:=k) (J:=J)) * g U - ((b : A)+1) * g L) ∈ P := by
  by_contra hn
  obtain ⟨e,⟨F,hF,he⟩,hneg⟩ := separateModular R hext F₀ h₀.1 h₀.2 hprodR _ hn
  rw [map_sub,map_mul,map_mul,map_add,map_one,map_natCast,he U,he L] at hneg
  linarith [h F hF]

/- Collapse the actual finite cone sum. The only supplied lemma is the
   concrete coordinate direct-sum monotonicity, proved separately. -/

include hext in
theorem collapse (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ SpectralCompact.spectrum)
    (hprodR : ∀ U V T, R U V → R (tensorProduct T U) (tensorProduct T V))
    (sumMono : ∀ U V U' V' : Tensor k J, R U V → R U' V' →
      R (directSum U U') (directSum V V'))
    (z : A (k:=k) (J:=J)) (hz : z ∈ P) :
    ∃ S : NZ (k:=k) (J:=J), ∃ Q Q' : Tensor k J, R Q Q' ∧
      z = Localization.mk (image Q - image Q') (denom S) := by
  obtain ⟨n,U,V,S,hUV,rfl⟩ := hz
  have aux (I : Finset (Fin n)) : ∃ T : NZ (k:=k) (J:=J), ∃ Q Q' : Tensor k J,
      R Q Q' ∧
        (∑ i ∈ I, Localization.mk (image (U i) - image (V i)) (denom (S i))) =
          Localization.mk (image Q - image Q') (denom T) := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨⟨one,oneNZ F₀ h₀⟩,zero,zero,hext _ _ (SeparationTensorBridge.restrict_refl _),?_⟩
      simp [Localization.mk_zero]
    | @insert i I hi ih =>
      obtain ⟨T,Q,Q',hRR,he⟩ := ih
      obtain ⟨T',hT'⟩ := denominator_single F₀ h₀ (denom (S i) * denom T)
      refine ⟨T',directSum (tensorProduct (S i).val Q) (tensorProduct T.val (U i)),
        directSum (tensorProduct (S i).val Q') (tensorProduct T.val (V i)),
        sumMono _ _ _ _ (hprodR _ _ _ hRR) (hprodR _ _ _ (hUV i)),?_⟩
      rw [Finset.sum_insert hi,he,Localization.add_mk,hT',image_sum,image_sum]
      simp only [image_product,denom]
      congr 1
      ring
  exact aux Finset.univ

include hext in
theorem clearGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ spec R)
    (hprodR : ∀ U V T, R U V → R (tensorProduct T U) (tensorProduct T V))
    (sumMono : ∀ U V U' V' : Tensor k J, R U V → R U' V' →
      R (directSum U U') (directSum V V'))
    (U L : Tensor k J) (b : Nat)
    (h : ∀ F ∈ spec R, (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ)) :
    ∃ T : NZ (k:=k) (J:=J), ∃ Q Q' : Tensor k J, R Q Q' ∧
      (b : Completion (k:=k) (J:=J)) * image T.val * image U -
        ((b : Completion)+1) * image T.val * image L = image Q - image Q' := by
  obtain ⟨S,Q,Q',hRR,he⟩ := collapse R hext F₀ h₀.1 hprodR sumMono _ (coneGap R hext F₀ h₀ hprodR U L b h)
  rw [eq_comm,Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul] at he
  let f : Completion (k:=k) (J:=J) →+* A (k:=k) (J:=J) := algebraMap _ _
  have hg (X : Tensor k J) : g X = f (image X) := by
    simp [g,f,Localization.mk_eq_mk',IsLocalization.mk'_one]
  rw [hg U,hg L] at he
  change f (image Q - image Q') = ((b : A) * f (image U) -
    ((b : A)+1) * f (image L)) * f (image S.val) at he
  have he' : f (image Q - image Q') =
      f (((b : Completion) * image U - ((b : Completion)+1) * image L) * image S.val) := by
    simpa only [map_mul,map_sub,map_natCast,map_add,map_one] using he
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists (denominators (k:=k) (J:=J)) (A (k:=k) (J:=J))).mp he'
  obtain ⟨C,hC⟩ := denominator_single F₀ h₀.1 c
  obtain ⟨T,hT⟩ := denominator_single F₀ h₀.1 (c * denom S)
  have hcv : image C.val = c.val := congrArg Subtype.val hC
  have htv : image T.val = c.val * image S.val := congrArg Subtype.val hT
  refine ⟨T,tensorProduct C.val Q,tensorProduct C.val Q',hprodR _ _ _ hRR,?_⟩
  rw [image_product,image_product,hcv,htv]
  linear_combination -hc

variable (hinv : ∀ U V U' V' : Tensor k J, cl U=cl U' → cl V=cl V' → (R U V ↔ R U' V'))
def modLe (x y : StrictTensor.Q k J) : Prop :=
  Quot.liftOn₂ x y (fun U V => R V U)
    (fun A B C h => propext (hinv B A C A (Quot.sound h) rfl))
    (fun A B C h => propext (hinv C A C B rfl (Quot.sound h)))
def modPreorder (hrefl : ∀ U, R U U) (htrans : ∀ U V W, R U V → R V W → R U W) :
    Preorder (StrictTensor.Q k J) where
  le := modLe R hinv
  le_refl := by intro a; induction a using Quot.inductionOn with | _ U => exact hrefl U
  le_trans := by
    intro a b c
    induction a using Quot.inductionOn with | _ U =>
      induction b using Quot.inductionOn with | _ V =>
        induction c using Quot.inductionOn with | _ W => exact fun h1 h2 => htrans W V U h2 h1

include hext hinv in
theorem strict_modular (hrefl : ∀ U, R U U) (htrans : ∀ U V W, R U V → R V W → R U W)
    (sumMono : ∀ U V U' V', R U V → R U' V' → R (directSum U U') (directSum V V'))
    (prodMono : ∀ U V U' V', R U V → R U' V' → R (tensorProduct U U') (tensorProduct V V'))
    (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ spec R)
    (U L : Tensor k J) (hu : cl U ≠ cl (zero : Tensor k J))
    (h : ∀ F ∈ spec R, F (cl L) < F (cl U)) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ j : Nat, 1 ≤ j →
      R (tensorProduct (D C) (StrictTensor.power U j)) (StrictTensor.power L j) := by
  letI : CommSemiring (StrictTensor.Q k J) := StrictTensor.tensorSemiring k J
  letI : Preorder (StrictTensor.Q k J) := modPreorder R hinv hrefl htrans
  have hq : ∀ U V : Tensor k J, cl V ≤ cl U ↔ R U V := fun _ _ => Iff.rfl
  have le_ext (x y : StrictTensor.Q k J) (h : StrictTensor.actualOrder x y) : x ≤ y := by
    induction x using Quot.inductionOn with | _ U =>
      induction y using Quot.inductionOn with | _ V => exact hext _ _ h
  have add_mono : ∀ {x y z : StrictTensor.Q k J}, x ≤ y → x+z ≤ y+z := by
    intro x y z h
    induction x using Quot.inductionOn with | _ X =>
      induction y using Quot.inductionOn with | _ Y =>
        induction z using Quot.inductionOn with | _ Z => exact sumMono _ _ _ _ h (hrefl Z)
  have mul_mono : ∀ {x y z : StrictTensor.Q k J}, x ≤ y → x*z ≤ y*z := by
    intro x y z h
    induction x using Quot.inductionOn with | _ X =>
      induction y using Quot.inductionOn with | _ Y =>
        induction z using Quot.inductionOn with | _ Z => exact prodMono _ _ _ _ h (hrefl Z)
  obtain ⟨b,hb,hgap⟩ := uniformGap R F hF U L h
  obtain ⟨T,Q,Q',hQQ,hE⟩ := clearGap R hext F hF (fun U V T h => prodMono _ _ _ _ (hrefl T) h) sumMono U L b hgap
  let X := directSum (tensorProduct (tensorProduct (D b) T.val) U) Q'
  let Y := directSum (tensorProduct (tensorProduct (D (b+1)) T.val) L) Q
  have hXY : image X = image Y := by
    dsimp [X,Y]
    rw [image_sum,image_sum,image_product,image_product,image_product,image_product,image_D,image_D,Nat.cast_add,Nat.cast_one]
    linear_combination hE
  obtain ⟨V,hV⟩ := StrictTensor.stable_eq_of_image
    (StrictTensor.class_zero k J) (StrictTensor.class_one k J)
    (fun a b => ((StrictTensor.class_add k J) a b).symm)
    (fun a b => ((StrictTensor.class_mul k J) a b).symm) hXY
  have he := (StrictTensor.class_eq_iff _ _).mpr hV
  simp only [X,Y,← (StrictTensor.class_add k J),← (StrictTensor.class_mul k J),(StrictTensor.class_D k J)] at he
  let M : StrictTensor.Q k J := cl Q' + cl V
  have hineq : ((b+1:Nat):StrictTensor.Q k J)*cl T.val*cl L+M ≤
      (b:StrictTensor.Q k J)*cl T.val*cl U+M := by
    have hQQ' : cl Q' ≤ cl Q := (hq _ _).mpr hQQ
    have hi := add_mono (z:=((b+1:Nat):StrictTensor.Q k J)*cl T.val*cl L) hQQ'
    have hi' := add_mono (z:=cl V) (by simpa only [add_comm (cl Q'),add_comm (cl Q)] using hi)
    dsimp [M]
    rw [← add_assoc,← add_assoc,he]
    exact hi'
  obtain ⟨C,hC,hcomp⟩ := StrictAmplify.amplify add_mono mul_mono
    (fun x => le_ext _ _ (StrictTensor.actualOrder_zero x))
    (fun x hx => le_ext _ _ (StrictTensor.actualOrder_one x hx))
    (fun x => by obtain ⟨n,hn⟩ := StrictTensor.actualOrder_D x; exact ⟨n,le_ext _ _ hn⟩)
    b hb (cl T.val) (cl U) (cl L) M T.property hu hineq
  refine ⟨C,hC,?_⟩
  intro j hj
  apply (hq _ _).mp
  simpa only [← StrictTensor.class_mul k J, ← StrictTensor.class_D k J, ← StrictTensor.class_power k J] using hcomp j hj

theorem eval_power (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (U : Tensor k J) (j : Nat) : F (cl (StrictTensor.power U j))=F (cl U)^j := by
  induction j with
  | zero => exact hF.2.1
  | succ j ih =>
    change F (cl (tensorProduct (StrictTensor.power U j) U)) = _
    rw [hF.2.2.2.1,ih,pow_succ]
include hext hinv in
theorem macro_comparison (hrefl : ∀ U, R U U) (htrans : ∀ U V W, R U V → R V W → R U W)
    (sumMono : ∀ U V U' V', R U V → R U' V' → R (directSum U U') (directSum V V'))
    (prodMono : ∀ U V U' V', R U V → R U' V' → R (tensorProduct U U') (tensorProduct V V'))
    (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ spec R)
    (X Y : Tensor k J) (hy : cl Y ≠ cl (zero : Tensor k J))
    (h : ∀ F ∈ spec R, F (cl X) ≤ F (cl Y)) (b : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ j : Nat, 1 ≤ j →
      R (tensorProduct (D (C*2^j)) (StrictTensor.power Y (b*j))) (StrictTensor.power X (b*j)) := by
  let U := tensorProduct (D 2) (StrictTensor.power Y b)
  let L := StrictTensor.power X b
  have hstrict (G : Quot (@equivalent k J _ _ _) → NNReal) (hG : G ∈ spec R) :
      G (cl L) < G (cl U) := by
    dsimp [U,L]
    rw [hG.1.2.2.2.1,D_eval hG.1,eval_power G hG.1,eval_power G hG.1]
    have hpos : 0 < G (cl Y)^b := pow_pos (zero_lt_one.trans_le (spectral_pos G hG.1 ⟨Y,hy⟩)) _
    have hle : G (cl X)^b ≤ G (cl Y)^b := pow_le_pow_left' (h G hG) _
    exact hle.trans_lt (by linarith)
  have hu : cl U ≠ cl (zero : Tensor k J) := by
    intro hzero
    have hh := hstrict F hF
    rw [hzero,hF.1.1] at hh
    exact (not_lt_of_ge (show 0 ≤ F (cl L) from zero_le)) hh
  obtain ⟨C,hC,hcomp⟩ := strict_modular R hext hinv hrefl htrans sumMono prodMono F hF U L hu hstrict
  letI : CommSemiring (StrictTensor.Q k J) := StrictTensor.tensorSemiring k J
  refine ⟨C,hC,?_⟩
  intro j hj
  apply (hinv _ _ _ _ ?_ ?_).mp (hcomp j hj)
  · simp only [U,← StrictTensor.class_mul k J,StrictTensor.class_power k J,StrictTensor.class_D k J,mul_pow,← pow_mul,Nat.cast_mul,Nat.cast_pow]
    norm_num
    ring
  · simp only [L,StrictTensor.class_power k J,pow_mul]

end
end ModularCone

namespace ModularRates
theorem select_b (eps : ℝ) (he : 0 < eps) :
    ∃ b : Nat, 1 ≤ b ∧ 2 ≤ eps * b / 3 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (6/eps)
  have h := (div_lt_iff₀ he).mp hb
  have hbpos : 1≤b := by
    by_contra! ht
    have : b=0 := by omega
    norm_num [this] at h
  exact ⟨b,hbpos,by nlinarith⟩
theorem select_j (eps : ℝ) (b C : Nat) (hb : 1 ≤ b) (h : 2 ≤ eps * b / 3) :
    ∃ j : Nat, 1≤j ∧ ((C*2^j : Nat):ℝ) ≤ Real.rpow 2 (eps * (b*j:Nat) / 3) := by
  let j := C+1
  have hp (n : Nat) : n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < 2^n := by positivity
      omega
  have hc : C≤2^j := (Nat.le_succ _).trans (hp j)
  have hc' : C*2^j ≤ 2^(j+j) := by calc
    C*2^j ≤ 2^j*2^j := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_add _ _ _).symm
  refine ⟨j,by dsimp [j]; omega,?_⟩
  calc
    ((C*2^j : Nat):ℝ) ≤ ((2^(j+j):Nat):ℝ) := by exact_mod_cast hc'
    _ = Real.rpow 2 ((j+j:Nat):ℝ) := by
      change ((2^(j+j):Nat):ℝ) = (2:ℝ)^((j+j:Nat):ℝ)
      rw [Real.rpow_natCast]; push_cast; norm_num
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ (j:ℝ) by positivity)
      nlinarith
theorem select_macro (Q : Nat → Nat → Prop) (hQ : ∀ b : Nat, 1 ≤ b →
    ∃ C : Nat, 1 ≤ C ∧ ∀ j : Nat, 1 ≤ j → Q (b*j) (C*2^j))
    (eps : ℝ) (he : 0<eps) :
    ∃ s m : Nat, 1 ≤ s ∧ 1 ≤ m ∧ Q s m ∧ (m:ℝ) ≤ Real.rpow 2 (eps*s/3) := by
  obtain ⟨b,hb,hbr⟩ := select_b eps he
  obtain ⟨C,hC,hCQ⟩ := hQ b hb
  obtain ⟨j,hj,hjr⟩ := select_j eps b C hb hbr
  exact ⟨b*j,C*2^j,Nat.mul_pos hb hj,Nat.mul_pos hC (by positivity),hCQ j hj,hjr⟩

end ModularRates

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace ModFull
open ModOrder SpectralCompact
open Classical
noncomputable section
variable {J : Type*} [Fintype J]
local instance : DecidableEq J := Classical.decEq J
universe w z
theorem dep_apply_heq {α : Type w} {β γ : α→Type z} (h : β=γ)
    (f : ∀ a, β a) (g : ∀ a, γ a) (hg : HEq f g) (a : α) : HEq (f a) (g a) := by
  subst γ
  cases hg
  rfl
theorem cut_exists (hJ : 2≤Fintype.card J) : ∃ B : Set J, B.Nonempty ∧ Bᶜ.Nonempty := by
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩:=exists_pair_ne J
  exact ⟨{a},⟨a,by simp⟩,⟨b,by simp [hab.symm]⟩⟩
theorem zero_supply_of_card (hJ : 2≤Fintype.card J) (X Y : Tensor J)
    (h : modular X Y) (hz : Y.2=0) : X.2=0 := by
  obtain ⟨B,hB,hBc⟩:=cut_exists hJ
  exact funext (ModRank.zero_supply B hB hBc X Y h (fun y=>congrFun hz y))
theorem sum_closed [Nonempty J] (hJ : 2≤Fintype.card J)
    (X Y U V : Tensor J) (h : modular X Y) (h' : modular U V) :
    modular (directSum X U) (directSum Y V) :=
  ModSumAssembly.modular_sum X Y U V h h' (zero_supply_of_card hJ X Y h) (zero_supply_of_card hJ U V h')
theorem group_closed [Nonempty J] (hJ : 2≤Fintype.card J) {K : Type*} [Fintype K]
    (g : J→K) (X Y : Tensor J) (h : modular X Y) :
    if 2≤Fintype.card K then modular (group g X) (group g Y) else SpectralCompact.restricts (group g Y) (group g X) := by
  letI : Nonempty K := ⟨g (Classical.arbitrary J)⟩
  split
  · exact ModOrderGroup.modular_group g X Y h
  · rename_i hK
    exact ModOrderGroup.group_oneparty g X Y hK
      (fun hz x=>congrFun (zero_supply_of_card hJ X Y h (funext hz)) x)
theorem adjoin_closed [Nonempty J] {K : Type*} [Fintype K] (e : J↪K)
    (X Y : Tensor J) (h : modular X Y) : modular (adjoin e X) (adjoin e Y) := by
  letI : Nonempty K := ⟨e (Classical.arbitrary J)⟩
  exact ModOrderGroup.modular_adjoin e X Y h
abbrev R : Tensor J→Tensor J→Prop := fun U V=>modular V U
theorem spec_eq [Nonempty J] : ModularCone.spec (R (J:=J)) = ModOrder.spectrum J := by
  ext F
  change (F ∈ SpectralCompact.spectrum ∧ ∀ U V,modular V U → F (cl V)≤F (cl U)) ↔
    (F ∈ SpectralCompact.spectrum ∧ ∀ U V,modular U V → F (cl U)≤F (cl V))
  exact ⟨fun ⟨h,h'⟩=>⟨h,fun U V hh=>h' V U hh⟩,fun ⟨h,h'⟩=>⟨h,fun U V hh=>h' V U hh⟩⟩
theorem compact_spectrum [Nonempty J] : IsCompact (ModOrder.spectrum J) := by
  rw [←spec_eq]
  exact ModularCone.spec_compact _
theorem rank_spectrum (B : Set J) (hB : B.Nonempty) (hBc : Bᶜ.Nonempty) :
    SpectralJoin.F (k:=Rat) B ∈ ModOrder.spectrum J := by
  refine ⟨SpectralJoin.F_mem B hB hBc,?_⟩
  intro X Y h
  change (SpectralJoin.rk B X:NNReal)≤(SpectralJoin.rk B Y:NNReal)
  exact_mod_cast ModRank.modular_rank B hB hBc X Y h
theorem flatten_zero (B : Set J) (X : Tensor J) (h : SpectralJoin.rk B X=0) : X.2=0 := by
  have hm := ModularFlatten.rank_zero_eq_zero (ModRank.flatMatrix B X) h
  funext x
  let i : ModRank.RowIndex B X := fun j=>x j.val
  let j : ModRank.RhsIndex B X := fun k=>x k.val
  have he : SpectralRestrict.merge B i j=x := by
    funext s
    by_cases hs : s∈B <;> simp [SpectralRestrict.merge,hs,i,j]
  have hh := congrArg (fun m=>m i j) hm
  change X.2 (SpectralRestrict.merge B i j)=0 at hh
  rwa [he] at hh
theorem nonzero_class [Nonempty J] (X : Tensor J) (h : X.2≠0) :
    cl X ≠ cl (zero : Tensor Rat J) := by
  intro hc
  have he := (StrictTensor.class_eq_iff X (zero : Tensor Rat J)).mp hc
  obtain ⟨A,hA⟩:=he.2
  apply h
  funext x
  rw [hA]
  simp [SpectralCompact.zero]
theorem zero_class_order [Nonempty J] (X Y : Tensor J) (h : X.2=0) : modular X Y := by
  apply modular_extends
  refine ⟨fun _ _ _=>0,?_⟩
  intro x
  rw [h]
  -- Nonempty party set ensures the zero map product vanishes even if all input spaces are one-dimensional.
  have hz (y : Coordinates Y.1) : (∏ i : J, (0:Rat))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary J)) rfl
  simp [hz]
theorem full_compare [Nonempty J] (hJ : 2≤Fintype.card J) (X Y : Tensor J) :
    modular X Y ↔ ∀ F ∈ ModOrder.spectrum J,F (cl X)≤F (cl Y) := by
  constructor
  · intro h F hF
    exact hF.2 X Y h
  · intro h
    obtain ⟨B,hB,hBc⟩:=cut_exists hJ
    let F := SpectralJoin.F (k:=Rat) B
    have hF : F ∈ ModOrder.spectrum J := rank_spectrum B hB hBc
    by_cases hy : Y.2=0
    · have hY0 : SpectralJoin.rk B Y=0 := by
        unfold SpectralJoin.rk
        rw [hy]
        change (0 : Matrix _ _ Rat).rank=0
        exact Matrix.rank_zero
      have hle := h F hF
      change (SpectralJoin.rk B X:NNReal)≤(SpectralJoin.rk B Y:NNReal) at hle
      rw [hY0] at hle
      have hX0 : SpectralJoin.rk B X=0 := by
        exact_mod_cast (show (SpectralJoin.rk B X:NNReal)=0 by exact le_antisymm hle zero_le)
      exact zero_class_order X Y (flatten_zero B X hX0)
    · obtain ⟨a,ha,hX⟩:=integral_scale_exists X
      obtain ⟨b,hb,hY⟩:=ModPrimitive.primitive_scale Y hy
      let X' := scale a X
      let Y' := scale b Y
      have hY' : integral Y' := by
        obtain ⟨v,hv,_⟩:=hY
        exact fun x=>⟨v x,hv x⟩
      have hy' : cl Y'≠cl (zero : Tensor Rat J) := by
        rw [show cl Y'=cl Y from scale_class_eq b hb Y]
        exact nonzero_class Y hy
      have hspec : ∀ F ∈ ModularCone.spec (R (J:=J)), F (cl X')≤F (cl Y') := by
        intro G hG
        change G (cl (scale a X)) ≤ G (cl (scale b Y))
        rw [scale_class_eq a ha X,scale_class_eq b hb Y]
        exact h G ((spec_eq (J:=J)) ▸ hG)
      have hF' : F∈ModularCone.spec (R (J:=J)) := (spec_eq (J:=J)).symm ▸ hF
      let Q (s m : Nat) := test (tensorPower X' s) (copies m (tensorPower Y' s))
      have hQ : ∀ d : Nat,1≤d → ∃ C : Nat,1≤C ∧ ∀ j : Nat,1≤j → Q (d*j) (C*2^j) := by
        intro d hd
        obtain ⟨C,hC,hcomp⟩ := ModularCone.macro_comparison (R (J:=J))
          (fun U V hr=>modular_extends V U hr)
          (fun U V U' V' hU hV=>modular_class V U V' U' hV hU)
          (fun U=>modular_refl U)
          (fun U V W hUV hVW=>modular_trans W V U hVW hUV)
          (fun U V U' V' hUV hU'V'=>sum_closed hJ V U V' U' hUV hU'V')
          (fun U V U' V' hUV hU'V'=>modular_product V U V' U' hUV hU'V')
          F hF' X' Y' hy' hspec d
        refine ⟨C,hC,?_⟩
        intro j hj
        have hh := hcomp j hj
        change modular (tensorPower X' (d*j)) (tp (SpectralCompact.D (k:=Rat) (J:=J) (C*2^j)) (tensorPower Y' (d*j))) at hh
        rw [←copies_eq_tp_D] at hh
        exact (modular_ordinary_test _ _).mp hh
      have hmacro : ∀ ε : ℝ,0<ε → ∃ s m : Nat,0 < s ∧ 0 < m ∧
          (m:ℝ)≤Real.rpow 2 (ε*(s:ℝ)/3) ∧ Q s m := by
        intro ε hε
        obtain ⟨s,m,hs,hm,hq,hr⟩:=ModularRates.select_macro Q hQ ε hε
        exact ⟨s,m,hs,hm,hr,hq⟩
      have hres : ∃ r H : Nat,0 < r ∧ ExactWitness X' Y' r H := by
        obtain ⟨r,H,hr,A,hA,hEq⟩:=ModPrimitive.construct_height X' Y' hX hY
        exact ⟨r,H,hr,A,hA,hEq⟩
      exact (modular_iff_test X Y a b ha hb hX hY').mpr (macro_absorb X' Y' hX hmacro hres)
end
end ModFull

theorem ModularComparison : (
∀ (J : Type*) [_root_.Fintype J], 2 ≤ _root_.Fintype.card J →
  letI (p : Prop) : _root_.Decidable p := _root_.Classical.propDecidable p
  letI (I : Type _) : _root_.DecidableEq I := _root_.Classical.decEq I
  let Coordinates {I : Type _} (dims : I → _root_.Nat) :=
    ∀ i : I, _root_.Fin (dims i)
  let Tensor (I : Type _) := Σ dims : I → _root_.Nat, Coordinates dims → _root_.Rat
  let applyMaps {I : Type _} [_root_.Fintype I] {source target : I → _root_.Nat}
      (entries : Coordinates source → _root_.Rat)
      (maps : ∀ i : I, _root_.Matrix (_root_.Fin (target i)) (_root_.Fin (source i)) _root_.Rat)
      (y : Coordinates target) :=
    _root_.Finset.sum _root_.Finset.univ (fun x : Coordinates source =>
      entries x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let restricts {I : Type _} [_root_.Fintype I] (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) _root_.Rat,
      ∀ y : Coordinates V.1, V.2 y = applyMaps U.2 maps y
  let equivalent {I : Type _} [_root_.Fintype I] (U V : Tensor I) :=
    restricts U V ∧ restricts V U
  let tensorClass := _root_.Quot.mk (equivalent (I := J))
  let zero (I : Type _) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum {I : Type _} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct {I : Type _} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower {I : Type _} (U : Tensor I) (n : _root_.Nat) :=
    _root_.Nat.rec (one I) (fun _ power => tensorProduct power U) n
  let copies {I : Type _} (r : _root_.Nat) (U : Tensor I) : Tensor I :=
    ⟨fun i => r * U.1 i, fun x =>
      let labels : ∀ i : I, _root_.Fin r × _root_.Fin (U.1 i) :=
        fun i => _root_.Equiv.symm _root_.finProdFinEquiv (x i)
      if ∀ i j : I, (labels i).1 = (labels j).1 then
        U.2 (fun i => (labels i).2)
      else 0⟩
  let scale {I : Type _} (a : _root_.Rat) (U : Tensor I) : Tensor I :=
    ⟨U.1, fun x => a * U.2 x⟩
  let integral {I : Type _} (U : Tensor I) : Prop :=
    ∀ x : Coordinates U.1, ∃ z : _root_.Int, U.2 x = (z : _root_.Rat)
  let dyadicHeight (height : _root_.Nat) (q : _root_.Rat) : Prop :=
    (∃ d : _root_.Nat, _root_.Rat.den q = 2 ^ d) ∧
      _root_.Rat.den q ≤ 2 ^ height ∧ |q| ≤ (2 : _root_.Rat) ^ height
  let test {I : Type _} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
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
              (∀ x, |L x| ≤ ((2 : _root_.Rat) ^ (c * n))⁻¹) ∧
              (∀ x, Xn.2 x = applyMaps supply.2 A x + G x + L x)
  let modular {I : Type _} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
    ∃ a b : _root_.Rat, a ≠ 0 ∧ b ≠ 0 ∧ integral (scale a X) ∧
      integral (scale b Y) ∧ test (scale a X) (scale b Y)
  let group {K : Type _} (g : J → K) (U : Tensor J) : Tensor K :=
    let Fiber (k : K) := ∀ i : {j : J // g j = k}, _root_.Fin (U.1 i.val)
    ⟨fun k => _root_.Fintype.card (Fiber k), fun x =>
      U.2 (fun j => (_root_.Equiv.symm (_root_.Fintype.equivFin (Fiber (g j))) (x (g j)))
        ⟨j, rfl⟩)⟩
  let adjoin {K : Type _} (e : J ↪ K) (U : Tensor J) : Tensor K :=
    let dims (k : K) := if h : ∃ j : J, e j = k then U.1 (_root_.Classical.choose h) else 1
    ⟨dims, fun x => U.2 (fun j =>
      have h : ∃ i : J, e i = e j := ⟨j, rfl⟩
      _root_.Fin.cast
        (_root_.Eq.trans (_root_.dite_eq_left h)
          (_root_.congrArg U.1 (e.injective (_root_.Classical.choose_spec h))))
        (x (e j)))⟩
  let spectrum : _root_.Set (_root_.Quot (equivalent (I := J)) → _root_.NNReal) :=
    { F | F (tensorClass (zero J)) = 0 ∧ F (tensorClass (one J)) = 1 ∧
          (∀ U V : Tensor J, F (tensorClass (directSum U V)) =
            F (tensorClass U) + F (tensorClass V)) ∧
          (∀ U V : Tensor J, F (tensorClass (tensorProduct U V)) =
            F (tensorClass U) * F (tensorClass V)) ∧
          (∀ U V : Tensor J, restricts U V → F (tensorClass V) ≤ F (tensorClass U)) ∧
          (∀ X Y : Tensor J, modular X Y → F (tensorClass X) ≤ F (tensorClass Y)) }
  (∀ X Y : Tensor J, ∀ a b : _root_.Rat, a ≠ 0 → b ≠ 0 →
    integral (scale a X) → integral (scale b Y) →
      (modular X Y ↔ test (scale a X) (scale b Y))) ∧
  (∀ X Y X' Y' : Tensor J, tensorClass X = tensorClass X' →
    tensorClass Y = tensorClass Y' → (modular X Y ↔ modular X' Y')) ∧
  (∀ X : Tensor J, modular X X) ∧
  (∀ X Y Z : Tensor J, modular X Y → modular Y Z → modular X Z) ∧
  (∀ X Y : Tensor J, restricts Y X → modular X Y) ∧
  (∀ X Y U V : Tensor J, modular X Y → modular U V →
    modular (directSum X U) (directSum Y V) ∧
    modular (tensorProduct X U) (tensorProduct Y V)) ∧
  (∀ (K : Type _) [_root_.Fintype K] (g : J → K), _root_.Function.Surjective g →
    ∀ X Y : Tensor J, modular X Y →
      if 2 ≤ _root_.Fintype.card K then modular (group g X) (group g Y)
      else restricts (group g Y) (group g X)) ∧
  (∀ (K : Type _) [_root_.Fintype K] (e : J ↪ K),
    ∀ X Y : Tensor J, modular X Y → modular (adjoin e X) (adjoin e Y)) ∧
  _root_.IsCompact spectrum ∧
  (∀ B : _root_.Set J, _root_.Set.Nonempty B → _root_.Set.Nonempty Bᶜ →
    ∃ F ∈ spectrum, ∀ U : Tensor J,
      F (tensorClass U) = (_root_.Matrix.rank (_root_.Matrix.of
        (fun (row : ∀ j : {j : J // j ∈ B}, _root_.Fin (U.1 j.val))
             (col : ∀ j : {j : J // j ∉ B}, _root_.Fin (U.1 j.val)) =>
          U.2 (fun j => if h : j ∈ B then row ⟨j, h⟩ else col ⟨j, h⟩))) : _root_.NNReal)) ∧
  (∀ X Y : Tensor J, modular X Y ↔
    ∀ F ∈ spectrum, F (tensorClass X) ≤ F (tensorClass Y))
) :=
(by
  intro J _ hJ Coordinates Tensor applyMaps restricts equivalent tensorClass zero one directSum tensorProduct tensorPower copies scale integral dyadicHeight test modular group adjoin spectrum
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  classical
  have dsEq (U V : ModOrder.Tensor J) : directSum U V = SpectralCompact.directSum U V := by
    dsimp only [directSum,SpectralCompact.directSum]
    congr!
  have spEq : spectrum = ModOrder.spectrum J := by
    ext F
    dsimp only [spectrum,ModOrder.spectrum,SpectralCompact.spectrum]
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    simp only [dsEq,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0,h1,h2,h3,h4,h5⟩
      exact ⟨⟨h0,h1,h2,h3,h4⟩,h5⟩
    · rintro ⟨⟨h0,h1,h2,h3,h4⟩,h5⟩
      exact ⟨h0,h1,h2,h3,h4,h5⟩
  have geq {K : Type _} [Fintype K] (g : J→K) (U : ModOrder.Tensor J) :
      group g U = ModOrder.group g U := by
    dsimp only [group,ModOrder.group]
    congr!
    rename_i hd a a' ha j hj
    exact ModFull.dep_apply_heq (congrArg (fun d : K→Nat => fun k=>Fin (d k)) hd) a a' ha (g j)
  rw [spEq]
  refine ⟨ModOrder.modular_iff_test,ModOrder.modular_class,ModOrder.modular_refl,ModOrder.modular_trans,ModOrder.modular_extends,?_,?_,?_,?_,?_,?_⟩
  · intro X Y U V h h'
    rw [dsEq,dsEq]
    exact ⟨ModFull.sum_closed hJ X Y U V h h',ModOrder.modular_product X Y U V h h'⟩
  · intro K _ g _ X Y h
    rw [geq,geq]
    split
    · letI : Nonempty K := ⟨g (Classical.arbitrary J)⟩
      exact ModOrderGroup.modular_group g X Y h
    · rename_i hK
      exact ModOrderGroup.group_oneparty g X Y hK
        (fun hz x=>congrFun (ModFull.zero_supply_of_card hJ X Y h (funext hz)) x)
  · intro K _ e X Y h
    exact ModFull.adjoin_closed e X Y h
  · exact ModFull.compact_spectrum
  · intro B hB hBc
    refine ⟨SpectralJoin.F (k:=Rat) B,ModFull.rank_spectrum B hB hBc,?_⟩
    intro U
    rfl
  · exact ModFull.full_compare hJ)
