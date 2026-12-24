import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Group.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

set_option maxHeartbeats 2000000

open Finset
open scoped BigOperators
/- Proof strategy: Le Blanc §A.3, Lemma A.4, determinant expansion.
Independently consulted OpenAI Arithmetic tensor geometry, pinned revision
25d68c071b4859f800ddbe07a3d51f37830104d2, §2 Theorem 2.1, p.6:
rowwise minor expansion and common dyadic divisibility. We reproduce this elementary
idea using Mathlib determinant multilinearity, rank and ring-hom API only.
No external proof code imported or assumed. -/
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

theorem scale_det {r : Nat} (Z G : Matrix (Fin r) (Fin r) ℚ)
    (a b : Nat) (s : Finset (Fin r))
    (hz : ∀ i j, ∃ z : ℤ, Z i j = (2 : ℚ)^(-(b:ℤ)) * z)
    (hg : ∀ i j, ∃ g : ℤ, G i j = (2 : ℚ)^(a:ℤ) * g) :
    ∃ z : ℤ, (Matrix.of (s.piecewise Z G)).det =
      (2 : ℚ)^((a:ℤ)*(r-s.card:Nat)-(b:ℤ)*s.card) * z := by
  classical
  choose z hz using hz
  choose g hg using hg
  let N : Matrix (Fin r) (Fin r) ℤ := Matrix.of (s.piecewise z g)
  let v (i : Fin r) : ℚ := if i ∈ s then (2:ℚ)^(-(b:ℤ)) else (2:ℚ)^(a:ℤ)
  refine ⟨N.det, ?_⟩
  have hcast : (N.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix N).det :=
    (Int.castRingHom ℚ).map_det N
  have hm : Matrix.of (s.piecewise Z G) =
    Matrix.of (fun i j => v i * ((Int.castRingHom ℚ).mapMatrix N) i j) := by
    ext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi, v, N, hz]
    · simp [Finset.piecewise, hi, v, N, hg]
  rw [hm, Matrix.det_mul_column, hcast]
  congr 1
  simp only [v, Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have he : (univ.filter (fun i : Fin r => i ∉ s)).card = r-s.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (p := fun i => i ∈ s)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [he]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  congr 1
  ring

theorem det_lattice {r : Nat} (Z G : Matrix (Fin r) (Fin r) ℚ)
    (a b : Nat) (hR : Z.rank ≤ r)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = (2 : ℚ)^(-(b:ℤ)) * z)
    (hg : ∀ i j, ∃ g : ℤ, G i j = (2 : ℚ)^(a:ℤ) * g) :
    ∃ z : ℤ, (Z+G).det =
      (2 : ℚ)^((a:ℤ)*(r-Z.rank:Nat)-(b:ℤ)*Z.rank) * z := by
  classical
  let e : ℤ := (a:ℤ)*(r-Z.rank:Nat)-(b:ℤ)*Z.rank
  have hterm (s : Finset (Fin r)) : ∃ z : ℤ,
      (Matrix.of (s.piecewise Z G)).det = (2:ℚ)^e * z := by
    by_cases hs : s.card ≤ Z.rank
    · obtain ⟨z, hz⟩ := scale_det Z G a b s hz hg
      let d : Nat := (a+b)*(Z.rank-s.card)
      refine ⟨(2:ℤ)^d*z, ?_⟩
      have hc : s.card ≤ r := hs.trans hR
      have hd : (a:ℤ)*(r-s.card:Nat)-(b:ℤ)*s.card = e + (d:ℤ) := by
        simp only [e, d, Int.natCast_mul, Int.natCast_add,
          Int.ofNat_sub hR, Int.ofNat_sub hs, Int.ofNat_sub hc]
        ring
      rw [hz,hd,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
      push_cast
      rw [zpow_natCast]
      ring
    · refine ⟨0, ?_⟩
      rw [mixed_det_zero Z G s (Nat.lt_of_not_ge hs)]
      simp
  choose k hk using hterm
  refine ⟨∑ s : Finset (Fin r), k s, ?_⟩
  have hh := (Matrix.detRowAlternating : (Fin r → ℚ) [⋀^Fin r]→ₗ[ℚ] ℚ).toMultilinearMap.map_add_univ Z G
  change (Z+G).det = ∑ s : Finset (Fin r), (Matrix.of (s.piecewise Z G)).det at hh
  rw [hh]
  simp only [hk, ← Finset.mul_sum, Int.cast_sum]
  rfl

theorem clamp_dyadic (B : ℤ) (x : ℚ)
    (hx : ∃ z : ℤ, x = (2 : ℚ)^(-B) * z) :
    ∃ z : ℤ, x = (2 : ℚ)^(-(B.toNat:ℤ)) * z := by
  obtain ⟨z, rfl⟩ := hx
  by_cases h : 0 ≤ B
  · exact ⟨z, by rw [Int.toNat_of_nonneg h]⟩
  · have hB : B ≤ 0 := le_of_lt (lt_of_not_ge h)
    refine ⟨(2:ℤ)^(-B).toNat*z, ?_⟩
    have he : ((-B).toNat : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have h0 : B.toNat = 0 := Int.toNat_eq_zero.mpr hB
    rw [h0]
    push_cast
    rw [← zpow_natCast, he]
    simp

theorem det_lattice_abs {r : Nat} (Z G : Matrix (Fin r) (Fin r) ℚ)
    (a b : Nat) (hR : Z.rank ≤ r)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = (2 : ℚ)^(-(b:ℤ)) * z)
    (hg : ∀ i j, ∃ g : ℤ, G i j = (2 : ℚ)^(a:ℤ) * g)
    (hn : (Z+G).det ≠ 0) :
    (2 : ℚ)^((a:ℤ)*(r-Z.rank:Nat)-(b:ℤ)*Z.rank) ≤ |(Z+G).det| := by
  obtain ⟨z, hz⟩ := det_lattice Z G a b hR hz hg
  have hzne : z ≠ 0 := by
    intro h
    apply hn
    simp [hz, h]
  have hpos : (0:ℚ) < (2:ℚ)^((a:ℤ)*(r-Z.rank:Nat)-(b:ℤ)*Z.rank) := by positivity
  rw [hz, abs_mul, abs_of_pos hpos]
  have h1 : (1:ℚ) ≤ |(z:ℚ)| := by
    have hz1 : (1:ℤ) ≤ |z| := by
      rcases le_or_gt 0 z with hp | hn
      · rw [abs_of_nonneg hp]; omega
      · rw [abs_of_neg hn]; omega
    exact_mod_cast hz1
  calc
    _ = _ * (1:ℚ) := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos.le
end ModularLattice


open scoped BigOperators
namespace ModularDetBounds

theorem abs_approx_identity {r : Nat} (L : Matrix (Fin r) (Fin r) ℚ)
    (δ : ℚ) (hδ : δ ≤ 1) (hL : ∀ i j, |L i j| ≤ δ) :
    ∀ i j, |((1 : Matrix (Fin r) (Fin r) ℚ) - L) i j| ≤ 2 := by
  intro i j
  rw [Matrix.sub_apply]
  calc
    |(1 : Matrix (Fin r) (Fin r) ℚ) i j - L i j| ≤
        |(1 : Matrix (Fin r) (Fin r) ℚ) i j| + |L i j| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ 2 := by
      have hone : |(1 : Matrix (Fin r) (Fin r) ℚ) i j| ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      linarith [hL i j]

theorem approx_det_ne_zero {r : Nat} (L : Matrix (Fin r) (Fin r) ℚ)
    (δ : ℚ) (hδ : 0 ≤ δ) (hsmall : ((r : ℚ) + 1) * δ < 1)
    (hL : ∀ i j, |L i j| ≤ δ) :
    ((1 : Matrix (Fin r) (Fin r) ℚ) - L).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro k
  have habs (q : ℚ) : ‖q‖ = (|q| : ℚ) := by rw [← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_abs]
  have hLr : ∀ i j, ‖L i j‖ ≤ (δ : ℝ) := by
    intro i j
    rw [habs]
    exact_mod_cast hL i j
  have hsmallr : ((r : ℝ) + 1) * (δ : ℝ) < 1 := by exact_mod_cast hsmall
  have hδr : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  calc
    ∑ j ∈ Finset.univ.erase k, ‖((1 : Matrix (Fin r) (Fin r) ℚ) - L) k j‖
        ≤ ∑ _j ∈ Finset.univ.erase k, (δ : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hne : k ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simpa [Matrix.sub_apply, Matrix.one_apply, hne] using hLr k j
    _ ≤ (r : ℝ) * (δ : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hδr
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset k (Finset.univ : Finset (Fin r)))).trans_eq (by simp)
    _ < 1 - (δ : ℝ) := by nlinarith
    _ ≤ ‖((1 : Matrix (Fin r) (Fin r) ℚ) - L) k k‖ := by
      rw [habs, Matrix.sub_apply, Matrix.one_apply_eq]
      have hq : 1 - δ ≤ |1 - L k k| := by
        have huv := (abs_le.mp (hL k k)).2
        exact (by linarith : 1 - δ ≤ 1 - L k k).trans (le_abs_self _)
      exact_mod_cast hq

theorem approx_det_upper {E : Nat} (L : Matrix (Fin (2 ^ E)) (Fin (2 ^ E)) ℚ)
    (δ : ℚ) (hδ : δ ≤ 1) (hL : ∀ i j, |L i j| ≤ δ) :
    |((1 : Matrix (Fin (2 ^ E)) (Fin (2 ^ E)) ℚ) - L).det| ≤ (2 : ℚ) ^ ((E + 1) * 2 ^ E) := by
  let r : Nat := 2 ^ E
  change |((1 : Matrix (Fin r) (Fin r) ℚ) - L).det| ≤ (2 : ℚ) ^ ((E + 1) * r)
  have h : |((1 : Matrix (Fin r) (Fin r) ℚ) - L).det| ≤ (r.factorial : ℚ) * 2 ^ r := by
    simpa [AbsoluteValue.abs, nsmul_eq_mul] using
      (Matrix.det_le (abv := AbsoluteValue.abs) (abs_approx_identity L δ hδ hL))
  calc
    _ ≤ (r.factorial : ℚ) * 2 ^ r := h
    _ ≤ (r : ℚ) ^ r * 2 ^ r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.factorial_le_pow r
    _ = (2 : ℚ) ^ ((E + 1) * r) := by
      rw [show (r : ℚ) = (2 : ℚ)^E by simp [r], ← mul_pow, ← pow_succ, ← pow_mul]

theorem small_delta (E : Nat) (hE : 1 ≤ E) :
    0 ≤ (2 : ℚ) ^ (-(4 * (E : Int))) ∧
      ((2 ^ E : Nat) + 1 : ℚ) * (2 : ℚ) ^ (-(4 * (E : Int))) < 1 ∧
      (2 : ℚ) ^ (-(4 * (E : Int))) ≤ 1 := by
  have hbound : (2 : ℚ) ^ (-(4 * (E : Int))) ≤ (2 : ℚ) ^ (-((E : Int) + 2)) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  have hpos : (0 : ℚ) < 2 ^ E := by positivity
  have hpow : (2 : ℚ) ^ (-( (E : Int) + 2)) = (2 ^ E * 4)⁻¹ := by
    rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast]
    norm_num
  rw [hpow] at hbound
  have hdpos : 0 < (2 : ℚ) ^ (-(4 * (E : Int))) := by positivity
  have hr : (1 : ℚ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  refine ⟨hdpos.le, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ ((2 : ℚ)^E + 1) * ((2 : ℚ)^E * 4)⁻¹ :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ < 1 := by
        rw [mul_inv_lt_iff₀ (by positivity)]
        linarith
  · apply hbound.trans
    rw [inv_le_one₀ (by positivity)]
    linarith

theorem approx_identity_det_bounds (E : Nat) (hE : 1 ≤ E)
    (L : Matrix (Fin (2 ^ E)) (Fin (2 ^ E)) ℚ)
    (hL : ∀ i j, |L i j| ≤ (2 : ℚ) ^ (-(4 * (E : Int)))) :
    ((1 : Matrix (Fin (2 ^ E)) (Fin (2 ^ E)) ℚ) - L).det ≠ 0 ∧
    |((1 : Matrix (Fin (2 ^ E)) (Fin (2 ^ E)) ℚ) - L).det| ≤ (2 : ℚ) ^ ((E + 1) * 2 ^ E) := by
  obtain ⟨hδ, hs, hδ'⟩ := small_delta E hE
  exact ⟨approx_det_ne_zero L _ hδ hs hL, approx_det_upper L _ hδ' hL⟩

end ModularDetBounds


open Filter Asymptotics
open scoped Topology
namespace ModularRankAsymptotic
theorem lower_log_bound
    (E R : ℕ) (B : ℤ) (hE : 1 ≤ E)
    (hB : (B : ℝ) ≤ (E : ℝ)^2)
    (h : (2*E) * 2^E ≤ (4*E + (max B 0).toNat) * R) :
    0 < R ∧ (E : ℝ) - (3 + Real.logb 2 E) ≤ Real.logb 2 R := by
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hEpos : (0 : ℝ) < E := by linarith
  have hR : 0 < R := by
    by_contra hh
    have hr : R = 0 := Nat.eq_zero_of_not_pos hh
    rw [hr, Nat.mul_zero] at h
    have hp : 0 < (2*E) * 2^E := by positivity
    omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hcast : ((max B 0).toNat : ℝ) = max (B : ℝ) 0 := by
    have hz : 0 ≤ max B 0 := le_max_right _ _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz, Int.cast_max, Int.cast_zero]
  have hbpos : ((max B 0).toNat : ℝ) ≤ (E : ℝ)^2 := by
    rw [hcast]
    exact max_le hB (sq_nonneg _)
  have hh : (2*(E : ℝ)) * (2 : ℝ)^E ≤
      (4*(E : ℝ) + ((max B 0).toNat : ℝ)) * (R : ℝ) := by
    exact_mod_cast h
  have hcoeff : 4*(E:ℝ) + ((max B 0).toNat : ℝ) ≤ 16 * (E:ℝ)^2 := by
    nlinarith
  have hmid : (2*(E : ℝ)) * (2 : ℝ)^E ≤
      (2*(E : ℝ)) * (8 * (E : ℝ) * (R : ℝ)) := calc
    _ ≤ _ := hh
    _ ≤ (16*(E:ℝ)^2)*R := mul_le_mul_of_nonneg_right hcoeff hR'.le
    _ = _ := by ring
  have hp : (2:ℝ)^E ≤ 8 * (E:ℝ) * (R:ℝ) :=
    le_of_mul_le_mul_left hmid (by positivity : (0:ℝ)<2*(E:ℝ))
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<2^E) hp
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one, Real.logb_mul (by positivity : (8*(E:ℝ)) ≠ 0) hR'.ne',
    Real.logb_mul (by norm_num : (8:ℝ) ≠ 0) hEpos.ne'] at hl
  have h8 : Real.logb 2 8 = 3 := by
    have hx : (8:ℝ) = (2:ℝ)^3 := by norm_num
    rw [hx, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    norm_num
  rw [h8] at hl
  exact ⟨hR, by linarith⟩

theorem asymptotic
    (E R : ℕ → ℕ) (B : ℕ → ℤ)
    (hE : Tendsto E atTop atTop)
    (hB : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (B n : ℝ) ≤ Real.rpow (E n : ℝ) (1+ε n))
    (hrank : ∀ᶠ n in atTop,
      (2*E n) * 2^(E n) ≤ (4*E n + (max (B n) 0).toNat) * R n) :
    ∃ loss : ℕ → ℝ, IsLittleO atTop loss (fun n => (E n : ℝ)) ∧
      ∀ᶠ n in atTop, 0 < R n ∧ (E n : ℝ) - loss n ≤ Real.logb 2 (R n : ℝ) := by
  let loss : ℕ → ℝ := fun n => 3 + Real.logb 2 (E n : ℝ)
  refine ⟨loss, ?_, ?_⟩
  · have hEr : Tendsto (fun n => (E n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hE
    have ho := (isLittleO_const_id_atTop (3:ℝ)).add (Real.isLittleO_logb_id_atTop (b:=2))
    simpa [loss, Function.comp_def, id] using ho.comp_tendsto hEr
  · obtain ⟨ε, hε, hB'⟩ := hB
    have hE1 : ∀ᶠ n in atTop, 1 ≤ E n := hE.eventually (eventually_ge_atTop 1)
    have he1 : ∀ᶠ n in atTop, ε n < 1 := hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hE1, he1, hB', hrank] with n hEn hen hBn hrn
    have hEn' : (1:ℝ) ≤ E n := by exact_mod_cast hEn
    have hab : (B n : ℝ) ≤ (E n : ℝ)^2 := calc
      _ ≤ _ := hBn
      _ ≤ (E n : ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hEn' (by linarith)
      _ = _ := by norm_num
    exact lower_log_bound (E n) (R n) (B n) hEn hab hrn
end ModularRankAsymptotic

/- Source Lemma A.4; use strict diagonal dominance and the coarse factorial bound
instead of operator norm, enough for the same logarithmic endpoint.
OpenAI Arithmetic tensor geometry, pinned 25d68c071b4859f800ddbe07a3d51f37830104d2,
§2 Thm 2.1 and §8.4 Cor 8.5, inspires rowwise dyadic divisibility and
logarithmic loss from polynomial denominators. Actual cited PDF verified SHA256
532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68,
Git blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e;
Lean Apache-2.0 LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
No OpenAI code or theorem imported, adapted, or assumed; all supporting lemmas
independently constructed and checked against pinned Mathlib. -/


theorem ModularIdentityRankObstruction : (
∀ (E : _root_.Nat → _root_.Nat) (B : _root_.Nat → _root_.Int),
  _root_.Filter.Tendsto E _root_.Filter.atTop _root_.Filter.atTop →
  let r (n : _root_.Nat) : _root_.Nat := 2 ^ E n
  let M (n : _root_.Nat) := _root_.Matrix (_root_.Fin (r n)) (_root_.Fin (r n)) _root_.Rat
  ∀ (Z G L : (n : _root_.Nat) → M n),
    (∃ ε : _root_.Nat → _root_.Real,
      _root_.Filter.Tendsto ε _root_.Filter.atTop (_root_.nhds 0) ∧
      _root_.Filter.Eventually
        (fun n => (B n : _root_.Real) ≤ _root_.Real.rpow (E n : _root_.Real) (1 + ε n))
        _root_.Filter.atTop) →
    _root_.Filter.Eventually (fun n =>
      (1 : M n) = Z n + G n + L n ∧
      ∀ i j : _root_.Fin (r n),
        (∃ z : _root_.Int, Z n i j = (2 : _root_.Rat) ^ (-B n) * (z : _root_.Rat)) ∧
        (∃ g : _root_.Int, G n i j = (2 : _root_.Rat) ^ (4 * E n) * (g : _root_.Rat)) ∧
        _root_.abs (L n i j) ≤ (2 : _root_.Rat) ^ (-(4 * (E n : _root_.Int))))
      _root_.Filter.atTop →
    ∃ loss : _root_.Nat → _root_.Real,
      _root_.Asymptotics.IsLittleO _root_.Filter.atTop loss (fun n => (E n : _root_.Real)) ∧
      _root_.Filter.Eventually
        (fun n => 0 < _root_.Matrix.rank (Z n) ∧ (E n : _root_.Real) - loss n ≤
          _root_.Real.logb 2 (_root_.Matrix.rank (Z n) : _root_.Real))
        _root_.Filter.atTop
) :=
(by
  intro E B hE
  dsimp only
  intro Z G L hB hdec
  have hE1 : ∀ᶠ n in Filter.atTop, 1 ≤ E n :=
    hE.eventually (Filter.eventually_ge_atTop 1)
  apply ModularRankAsymptotic.asymptotic E (fun n => (Z n).rank) B hE hB
  filter_upwards [hE1, hdec] with n hEn hd
  obtain ⟨heq, hentries⟩ := hd
  have hL := fun i j => (hentries i j).2.2
  have hZ := fun i j => ModularLattice.clamp_dyadic (B n) _ (hentries i j).1
  have hG : ∀ i j, ∃ g : ℤ, G n i j = (2:ℚ)^((4*E n : ℕ):ℤ) * g := by
    intro i j
    exact (hentries i j).2.1
  have hm : (1 : Matrix (Fin (2 ^ E n)) (Fin (2 ^ E n)) ℚ) - L n = Z n + G n := by
    rw [heq, add_sub_cancel_right]
  obtain ⟨hn, hu⟩ := ModularDetBounds.approx_identity_det_bounds (E n) hEn (L n) hL
  rw [hm] at hn hu
  have hR : (Z n).rank ≤ 2 ^ E n := by
    simpa using Matrix.rank_le_card_width (Z n)
  have hl := ModularLattice.det_lattice_abs (Z n) (G n) (4*E n) (B n).toNat hR hZ hG hn
  have hcomp := hl.trans hu
  rw [← zpow_natCast] at hcomp
  have hI := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp hcomp
  have hBclamp : (max (B n) 0).toNat = (B n).toNat := by
    by_cases hh : 0 ≤ B n
    · rw [max_eq_left hh]
    · rw [max_eq_right (by omega : B n ≤ 0), Int.toNat_eq_zero.mpr (by omega : B n ≤ 0)]
      rfl
  rw [hBclamp]
  have hr : (0:ℤ) ≤ (2^E n:ℕ) := by positivity
  have he : (1:ℤ) ≤ E n := by exact_mod_cast hEn
  have hs : (0:ℤ) ≤ ((E n:ℤ)-1) * ((2^E n:ℕ):ℤ) := mul_nonneg (by omega) hr
  push_cast [Nat.cast_sub hR] at hI
  exact_mod_cast (show (2:ℤ) * E n * ((2^E n:ℕ):ℤ) ≤
    (4*(E n:ℤ) + ((B n).toNat:ℤ)) * (Z n).rank by
    push_cast at hs ⊢
    nlinarith)
)
