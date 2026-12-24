import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000

open scoped BigOperators

/- Source Le Blanc Appendix B.1 paper.tex 9372–9415. Consulted author-cited OpenAI ACH §A2 PDF (pin 25d68c071b4859f800ddbe07a3d51f37830104d2, blob f0c06d5cc92f3feba11e4b48a36d86a559be1d62) for separating clearing and rounding; Price/Joint/Convex.lean (bf03c23f0bbf9fe9718256afbefc1f4dc73319fa) and Movement.lean (7982d21b9c5d3a14d17ac613a61b0957db43401b) inspected for layout accounting only. Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. All proofs independently authored using Mathlib only. -/
namespace BlockedClear

open scoped BigOperators

theorem common_denominator (entries : Finset ℚ) :
    ∃ (d : ℕ) (f : ℚ → ℤ) (integralEntries : Finset ℤ),
      0 < d ∧ ∀ q ∈ entries, f q ∈ integralEntries ∧
        (f q : ℚ) = (d : ℚ) * q := by
  classical
  let d : ℕ := ∏ q ∈ entries, q.den
  have hd : 0 < d := by
    dsimp [d]
    exact Finset.prod_pos fun q _ => q.den_pos
  have hdiv (q : ℚ) (hq : q ∈ entries) : q.den ∣ d :=
    Finset.dvd_prod_of_mem _ hq
  let f : ℚ → ℤ := fun q => Int.ofNat (Nat.div d q.den) * q.num
  refine ⟨d, f, entries.image f, hd, ?_⟩
  intro q hq
  refine ⟨Finset.mem_image_of_mem f hq, ?_⟩
  have hmul : Nat.div d q.den * q.den = d := Nat.div_mul_cancel (hdiv q hq)
  have hmulQ : ((Nat.div d q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
    exact_mod_cast hmul
  have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  change ((Int.ofNat (Nat.div d q.den) * q.num : ℤ) : ℚ) = _
  rw [Int.cast_mul]
  change ((Nat.div d q.den : ℕ) : ℚ) * (q.num : ℚ) = _
  conv_rhs => rw [← Rat.num_div_den q]
  rw [← mul_div_assoc, eq_div_iff hqden]
  calc
    _ = (((Nat.div d q.den : ℕ) : ℚ) * (q.den : ℚ)) * (q.num : ℚ) := by ring
    _ = _ := by rw [hmulQ]

abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
abbrev Output {J : Type*} (xdim : J → ℕ) (n : ℕ) := ∀ v : J, Fin n → Fin (xdim v)
abbrev Input {J : Type*} (ydim : J → ℕ) {n : ℕ} (D : Finset (Fin n)) :=
    ∀ v : J, ↥D → Fin (ydim v)
abbrev Maps {J : Type*} (xdim ydim : J → ℕ) {n N : ℕ}
    (blocks : Fin N → Blocks n) (R : Type) :=
    ∀ ν : Fin N, ∀ D : ↥(blocks ν), ∀ v : J,
      Matrix (↥(D.val) → Fin (xdim v)) (↥(D.val) → Fin (ydim v)) R

noncomputable def term {J : Type*} [Fintype J] (xdim ydim : J → ℕ)
    (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n N : ℕ} {R : Type} [CommRing R]
    (blocks : Fin N → Blocks n) (A : Maps xdim ydim blocks R)
    (ν : Fin N) (i : Output xdim n) : R := by
  classical
  exact ∏ D : ↥(blocks ν), ∑ u : Input ydim D.val,
    (∏ j : ↥(D.val), (Y (fun v => u v j) : R)) *
      ∏ v : J, A ν D v (fun j => i v j.val) (u v)

theorem term_clear {J : Type*} [Fintype J] (xdim ydim : J → ℕ)
    (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n N : ℕ} (blocks : Fin N → Blocks n)
    (A : Maps xdim ydim blocks ℚ) (Aint : Maps xdim ydim blocks ℤ)
    (d : ℕ)
    (h : ∀ ν D v row col, (Aint ν D v row col : ℚ) = (d : ℚ) * A ν D v row col)
    (ν : Fin N) (i : Output xdim n) :
    (term (R := ℤ) xdim ydim Y blocks Aint ν i : ℚ) =
      (d : ℚ) ^ (Fintype.card J * (blocks ν).card) * term (R := ℚ) xdim ydim Y blocks A ν i := by
  classical
  unfold term
  push_cast
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hb (D : ↥(blocks ν)) :
      (∑ u : Input ydim D.val,
        (∏ j : ↥(D.val), (Y (fun v => u v j) : ℚ)) *
          ((d : ℚ) ^ Fintype.card J *
            ∏ v : J, A ν D v (fun j => i v j.val) (u v))) =
      (d : ℚ) ^ Fintype.card J *
        ∑ u : Input ydim D.val,
          (∏ j : ↥(D.val), (Y (fun v => u v j) : ℚ)) *
            ∏ v : J, A ν D v (fun j => i v j.val) (u v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp_rw [hb]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]

theorem weighted_clear {J : Type*} [Fintype J] (xdim ydim : J → ℕ)
    (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n N : ℕ} (blocks : Fin N → Blocks n)
    (A : Maps xdim ydim blocks ℚ) (Aint : Maps xdim ydim blocks ℤ)
    (d : ℕ) (hd : 0 < d)
    (h : ∀ ν D v row col, (Aint ν D v row col : ℚ) = (d : ℚ) * A ν D v row col)
    (scalar : Fin N → ℝ)
    (ν : Fin N) (i : Output xdim n) :
    scalar ν * (term (R := ℚ) xdim ydim Y blocks A ν i : ℝ) =
      (scalar ν / (d : ℝ) ^ (Fintype.card J * (blocks ν).card)) *
      (term (R := ℤ) xdim ydim Y blocks Aint ν i : ℝ) := by
  have hR : (term (R := ℤ) xdim ydim Y blocks Aint ν i : ℝ) =
      (d : ℝ) ^ (Fintype.card J * (blocks ν).card) * (term (R := ℚ) xdim ydim Y blocks A ν i : ℝ) := by
    exact_mod_cast term_clear xdim ydim Y blocks A Aint d h ν i
  rw [hR]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem weighted_sum_clear {J : Type*} [Fintype J] (xdim ydim : J → ℕ)
    (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n N : ℕ} (blocks : Fin N → Blocks n)
    (A : Maps xdim ydim blocks ℚ) (Aint : Maps xdim ydim blocks ℤ)
    (d : ℕ) (hd : 0 < d)
    (h : ∀ ν D v row col, (Aint ν D v row col : ℚ) = (d : ℚ) * A ν D v row col)
    (scalar : Fin N → ℝ) (i : Output xdim n) :
    (∑ ν, scalar ν * (term (R := ℚ) xdim ydim Y blocks A ν i : ℝ)) =
      ∑ ν, (scalar ν / (d : ℝ) ^ (Fintype.card J * (blocks ν).card)) *
        (term (R := ℤ) xdim ydim Y blocks Aint ν i : ℝ) := by
  apply Finset.sum_congr rfl
  intro ν _
  exact weighted_clear xdim ydim Y blocks A Aint d hd h scalar ν i

theorem choose_maps {J : Type*} (xdim ydim : J → ℕ)
    {n N : ℕ} (blocks : Fin N → Blocks n)
    (A : Maps xdim ydim blocks ℚ) (d : ℕ) (f : ℚ → ℤ)
    (entries : Finset ℚ) (integralEntries : Finset ℤ)
    (hf : ∀ q ∈ entries, f q ∈ integralEntries ∧ (f q : ℚ) = (d : ℚ) * q)
    (hA : ∀ ν D v row col, A ν D v row col ∈ entries) :
    ∃ Aint : Maps xdim ydim blocks ℤ,
      ∀ ν D v row col, Aint ν D v row col ∈ integralEntries ∧
        (Aint ν D v row col : ℚ) = (d : ℚ) * A ν D v row col := by
  refine ⟨fun ν D v row col => f (A ν D v row col), ?_⟩
  intro ν D v row col
  exact hf _ (hA ν D v row col)

end BlockedClear

namespace BlockedUniform
noncomputable section

lemma prod_bound {α : Type*} [Fintype α] (f : α → ℝ) {M : ℝ}
    (h : ∀ i, |f i| ≤ M) :
    |∏ i, f i| ≤ M ^ Fintype.card α := by
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ (Finset.univ : Finset α)) => abs_nonneg (f i)) (fun i _ => h i)

lemma part_card {n : ℕ} (hn : 0 < n) (blocks : Finset (Finset (Fin n)))
    (hne : ∀ D ∈ blocks, D.Nonempty)
    (hp : ∀ j : Fin n, ∃! D : Finset (Fin n), D ∈ blocks ∧ j ∈ D) :
    blocks.card ≤ n := by
  classical
  let f : Finset (Fin n) → Fin n := fun D =>
    if hh : D ∈ blocks then Classical.choose (hne D hh) else ⟨0, hn⟩
  have hf : ∀ D ∈ blocks, f D ∈ D := by
    intro D hD
    simp only [f, dif_pos hD]
    exact Classical.choose_spec (hne D hD)
  have hh := Finset.card_le_card_of_injOn (s := blocks) (t := Finset.univ) f
    (fun _ _ => Finset.mem_univ _) (by
      intro A hA B hB hAB
      obtain ⟨E, hE, huniq⟩ := hp (f A)
      exact (huniq A ⟨hA,hf A hA⟩).trans
        (huniq B ⟨hB,hAB ▸ hf B hB⟩).symm)
  simpa using hh

lemma real_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  have aux : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
  exact ⟨k, by linarith [aux k]⟩

lemma card_input_bound {J : Type*} [Fintype J] [DecidableEq J] (ydim : J → ℕ)
    {n B k : ℕ} (D : Finset (Fin n)) (hD : D.card ≤ B)
    (hDim : ∀ j, (ydim j : ℝ) ≤ (2:ℝ)^k) :
    (Fintype.card (∀ v : J, ↥D → Fin (ydim v)) : ℝ) ≤ (2:ℝ)^(k*B*Fintype.card J) := by
  classical
  rw [Fintype.card_pi, Nat.cast_prod, pow_mul]
  calc
    ∏ j : J, (Fintype.card (↥D → Fin (ydim j)) : ℝ)
      ≤ ∏ _j : J, (2:ℝ)^(k*B) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro j hj
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, pow_mul]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDim j) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hD)
    _ = ((2:ℝ)^(k*B))^(Fintype.card J) := by simp

lemma finite_sum_bound {α : Type*} [Fintype α] (f : α → ℝ) {M : ℝ}
    (h : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ (Fintype.card α : ℝ) * M := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : α, M := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

def blockTerm {J : Type*} [Fintype J] [DecidableEq J]
    (xdim ydim : J → ℕ) (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n : ℕ} (D : Finset (Fin n))
    (A : ∀ v : J, Matrix (↥D → Fin (xdim v)) (↥D → Fin (ydim v)) ℤ)
    (i : ∀ v : J, Fin n → Fin (xdim v)) : ℤ :=
  ∑ u : (∀ v : J, ↥D → Fin (ydim v)),
    (∏ j : ↥D, Y (fun v => u v j)) *
    ∏ v : J, A v (fun j => i v j.val) (u v)

lemma block_bound {J : Type*} [Fintype J] [DecidableEq J]
    (xdim ydim : J → ℕ) (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    {n B k : ℕ} (D : Finset (Fin n)) (hD : D.card ≤ B)
    (A : ∀ v : J, Matrix (↥D → Fin (xdim v)) (↥D → Fin (ydim v)) ℤ)
    (i : ∀ v : J, Fin n → Fin (xdim v))
    (hDim : ∀ j, (ydim j : ℝ) ≤ (2:ℝ)^k)
    (hY : ∀ u, |(Y u : ℝ)| ≤ (2:ℝ)^k)
    (hA : ∀ v r c, |(A v r c : ℝ)| ≤ (2:ℝ)^k) :
    |(blockTerm xdim ydim Y D A i : ℝ)| ≤
      (2:ℝ)^(k*B*Fintype.card J + k*B + k*Fintype.card J) := by
  let count := Fintype.card (∀ v : J, ↥D → Fin (ydim v))
  let M : ℝ := (2:ℝ)^(k*B+k*Fintype.card J)
  unfold blockTerm
  push_cast
  have hb : ∀ u : (∀ v : J, ↥D → Fin (ydim v)),
      |(∏ j : ↥D, (Y (fun v => u v j) : ℝ)) *
        ∏ v : J, (A v (fun j => i v j.val) (u v) : ℝ)| ≤ M := by
    intro u
    rw [abs_mul]
    have hy := prod_bound (fun j : ↥D => (Y (fun v => u v j) : ℝ)) (fun j => hY _)
    rw [Fintype.card_coe, ← pow_mul] at hy
    have hy' := hy.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left k hD))
    have ha := prod_bound (fun v : J => (A v (fun j => i v j.val) (u v) : ℝ)) (fun v => hA _ _ _)
    rw [← pow_mul] at ha
    dsimp [M]
    rw [pow_add]
    exact mul_le_mul hy' ha (abs_nonneg _) (by positivity)
  have hc := card_input_bound ydim D hD hDim
  have hs := finite_sum_bound _ hb
  calc
    _ ≤ (count : ℝ) * M := hs
    _ ≤ (2:ℝ)^(k*B*Fintype.card J) * M := mul_le_mul_of_nonneg_right hc (by dsimp [M]; positivity)
    _ = _ := by simp [M, ← pow_add, Nat.add_assoc]

lemma uniform_bound {J : Type*} [Fintype J] [DecidableEq J]
    (xdim ydim : J → ℕ) (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    (entries : Finset ℤ) (B : ℕ) (ε : ℝ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ N : ℕ,
      (N : ℝ) ≤ Real.exp (ε * (n : ℝ)) →
      ∀ blocks : Fin N → Finset (Finset (Fin n)),
      (∀ ν, (∀ D ∈ blocks ν, D.Nonempty) ∧
        (∀ j : Fin n, ∃! D : Finset (Fin n), D ∈ blocks ν ∧ j ∈ D) ∧
        (∀ D ∈ blocks ν, D.card ≤ B)) →
      ∀ (A : ∀ ν : Fin N, ∀ D : ↥(blocks ν), ∀ v : J,
        Matrix (↥D.val → Fin (xdim v)) (↥D.val → Fin (ydim v)) ℤ)
      (i : ∀ v : J, Fin n → Fin (xdim v)),
      (∀ ν D v row col, A ν D v row col ∈ entries) →
      (∑ ν : Fin N, |(((∏ D : ↥(blocks ν),
        blockTerm xdim ydim Y D.val (A ν D) i) : ℤ) : ℝ)|) ≤ (2:ℝ)^(K*n) := by
  classical
  let Sdim : ℝ := ∑ j : J, (ydim j : ℝ)
  let Sy : ℝ := ∑ u : (∀ j : J, Fin (ydim j)), |(Y u : ℝ)|
  let Sa : ℝ := ∑ z ∈ entries, |(z : ℝ)|
  have hd0 : 0 ≤ Sdim := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hy0 : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha0 : 0 ≤ Sa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he0 : 0 ≤ Real.exp ε := (Real.exp_pos _).le
  obtain ⟨k,hk⟩ := real_two_pow_ge (Sdim+Sy+Sa+Real.exp ε)
  have hd : ∀ j, (ydim j : ℝ) ≤ (2:ℝ)^k := by
    intro j
    have hj : (ydim j : ℝ) ≤ Sdim := Finset.single_le_sum (fun a _ => Nat.cast_nonneg (ydim a)) (Finset.mem_univ j)
    linarith
  have hy : ∀ u, |(Y u : ℝ)| ≤ (2:ℝ)^k := by
    intro u
    have hu : |(Y u : ℝ)| ≤ Sy := Finset.single_le_sum (fun a _ => abs_nonneg (Y a : ℝ)) (Finset.mem_univ u)
    linarith
  have ha : ∀ z ∈ entries, |(z : ℝ)| ≤ (2:ℝ)^k := by
    intro z hz
    have hz' : |(z : ℝ)| ≤ Sa := Finset.single_le_sum (f := fun a : ℤ => |(a : ℝ)|) (fun a _ => abs_nonneg (a : ℝ)) hz
    linarith
  have he : Real.exp ε ≤ (2:ℝ)^k := by linarith
  let Kblock := k*B*Fintype.card J+k*B+k*Fintype.card J
  refine ⟨k+Kblock, ?_⟩
  intro n hn N hN blocks hparts A i hA
  have ht : ∀ ν : Fin N, |(((∏ D : ↥(blocks ν),
        blockTerm xdim ydim Y D.val (A ν D) i) : ℤ) : ℝ)| ≤ (2:ℝ)^(Kblock*n) := by
    intro ν
    push_cast
    have h := prod_bound (fun D : ↥(blocks ν) => (blockTerm xdim ydim Y D.val (A ν D) i : ℝ))
      (M := (2:ℝ)^Kblock) (fun D => block_bound xdim ydim Y D.val
        ((hparts ν).2.2 D.val D.property) (A ν D) i hd hy (fun v r c => ha _ (hA ν D v r c)))
    rw [Fintype.card_coe, ← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul_left Kblock (part_card hn _ (hparts ν).1 (hparts ν).2.1)))
  have hnexp : (N:ℝ) ≤ (2:ℝ)^(k*n) := by
    apply hN.trans
    rw [mul_comm ε, Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ he0 he n
  calc
    _ ≤ ∑ _ν : Fin N, (2:ℝ)^(Kblock*n) := Finset.sum_le_sum fun ν _ => ht ν
    _ = (N:ℝ) * (2:ℝ)^(Kblock*n) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℝ)^(k*n) * (2:ℝ)^(Kblock*n) := mul_le_mul_of_nonneg_right hnexp (by positivity)
    _ = _ := by
      rw [← pow_add]
      congr 1
      dsimp [Kblock]
      ring

/-- Exact inline endpoint specialization, with the reviewed partition and coarsening shape. -/
lemma uniform_bound_inline {J : Type*} [Fintype J] [DecidableEq J]
    (xdim ydim : J → ℕ) (Y : (∀ v : J, Fin (ydim v)) → ℤ)
    (entries : Finset ℤ) (B : ℕ) (ε : ℝ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ seeds : Finset (Finset (Fin n)),
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (ε * (n : ℝ)) →
      ∀ blocks : Fin N → Finset (Finset (Fin n)),
      (∀ ν, ((∀ D ∈ blocks ν, D.Nonempty) ∧
        (∀ j : Fin n, ∃! D : Finset (Fin n), D ∈ blocks ν ∧ j ∈ D)) ∧
        (∀ D ∈ blocks ν, D.card ≤ B) ∧
        (∀ S ∈ seeds, ∃ D ∈ blocks ν, S ⊆ D)) →
      ∀ (A : ∀ ν : Fin N, ∀ D : ↥(blocks ν), ∀ v : J,
        Matrix (↥D.val → Fin (xdim v)) (↥D.val → Fin (ydim v)) ℤ),
      (∀ ν D v row col, A ν D v row col ∈ entries) →
      ∀ (i : ∀ v : J, Fin n → Fin (xdim v)),
      (∑ ν : Fin N, |(((∏ D : ↥(blocks ν),
        ∑ u : (∀ v : J, ↥D.val → Fin (ydim v)),
        (∏ j : ↥D.val, Y (fun v => u v j)) *
        (∏ v : J, A ν D v (fun j => i v j.val) (u v))) : ℤ) : ℝ)|) ≤ (2:ℝ)^(K*n) := by
  obtain ⟨K,hK⟩ := uniform_bound xdim ydim Y entries B ε
  refine ⟨K, ?_⟩
  intro n hn seeds N hN blocks hparts A hA i
  exact hK n hn N hN blocks (fun ν => ⟨(hparts ν).1.1, (hparts ν).1.2, (hparts ν).2.1⟩) A i hA

end
end BlockedUniform

namespace BlockedDyadic

def scale (c n : ℕ) : ℝ := (2 : ℝ) ^ (c * n)

theorem scale_pos (c n : ℕ) : 0 < scale c n := by
  unfold scale
  positivity

theorem scale_ge_one (c n : ℕ) : 1 ≤ scale c n := by
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem scale_mono {a b n : ℕ} (h : a ≤ b) : scale a n ≤ scale b n := by
  unfold scale
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_right n h)

theorem scale_add (a b n : ℕ) : scale (a + b) n = scale a n * scale b n := by
  simp [scale, Nat.add_mul, pow_add]

theorem scale_div_bound (K r : ℕ) : ∃ a₀ : ℕ, 0 < a₀ ∧
    ∀ a n : ℕ, a₀ ≤ a → 0 < n → scale K n / scale a n ≤ (scale r n)⁻¹ := by
  refine ⟨K + r + 1, by omega, ?_⟩
  intro a n ha hn
  have h : scale K n * scale r n ≤ scale a n := by
    rw [← scale_add]
    exact scale_mono (show K + r ≤ a by omega)
  apply (div_le_iff₀ (scale_pos a n)).2
  simpa [div_eq_inv_mul] using (le_div_iff₀ (scale_pos r n)).2 h

theorem floor_error (s q : ℝ) (hq : 0 < q) :
    |(⌊s * q⌋ : ℝ) / q - s| ≤ q⁻¹ := by
  have h₁ : (⌊s*q⌋ : ℝ) ≤ s*q := Int.floor_le _
  have h₂ : s*q < (⌊s*q⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h₃ : (⌊s*q⌋ : ℝ) / q ≤ s := (div_le_iff₀ hq).2 h₁
  rw [abs_of_nonpos (sub_nonpos.mpr h₃)]
  rw [neg_sub]
  rw [← one_div]
  apply (le_div_iff₀ hq).2
  have he : (⌊s*q⌋ : ℝ) / q * q = (⌊s*q⌋ : ℝ) := div_mul_cancel₀ _ (ne_of_gt hq)
  rw [sub_mul, he]
  linarith

noncomputable def rounded (a n : ℕ) (s : ℝ) : ℝ := (⌊s * scale a n⌋ : ℝ) / scale a n

theorem rounded_error (a n : ℕ) (s : ℝ) :
    |rounded a n s - s| ≤ (scale a n)⁻¹ :=
  floor_error _ _ (scale_pos a n)

theorem rounded_bound (a n C : ℕ) (s : ℝ) (hn : 0 < n) (hs : |s| ≤ scale C n) :
    |rounded a n s| ≤ scale (C + 1) n := by
  have hb : |rounded a n s - s| ≤ (scale a n)⁻¹ := rounded_error a n s
  have hi : (scale a n)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (scale_pos a n)).2 (by simpa using scale_ge_one a n)
  have ht : |rounded a n s| ≤ |rounded a n s - s| + |s| := by
    simpa [sub_add_cancel] using abs_add_le (rounded a n s - s) s
  have hn2 : (2 : ℝ) ≤ scale 1 n := by
    unfold scale
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n by omega)
  have hp : scale C n * 2 ≤ scale C n * scale 1 n :=
    mul_le_mul_of_nonneg_left hn2 (le_of_lt (scale_pos C n))
  rw [scale_add]
  have hC := scale_ge_one C n
  linarith

theorem cleared_scalar_bound {scalar d : ℝ} {C n m : ℕ}
    (hd : 1 ≤ d) (h : |scalar| ≤ scale C n) :
    |scalar / d^m| ≤ scale C n := by
  rw [abs_div, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ d) m)]
  have hpow : 1 ≤ d^m := one_le_pow₀ hd
  calc
    |scalar| / d^m ≤ |scalar| := (div_le_iff₀ (by positivity : 0 < d^m)).2
      (by simpa using mul_le_mul_of_nonneg_left hpow (abs_nonneg scalar))
    _ ≤ scale C n := h

theorem rounded_sum_error {ι : Type*} [Fintype ι] (a n K : ℕ) (s t : ι → ℝ)
    (ht : (∑ i, |t i|) ≤ scale K n) :
    |(∑ i, rounded a n (s i) * t i) - ∑ i, s i * t i| ≤ scale K n / scale a n := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (rounded a n (s i) * t i - s i * t i)| ≤
        ∑ i, |rounded a n (s i) * t i - s i * t i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (scale a n)⁻¹ * |t i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (rounded_error a n (s i)) (abs_nonneg _)
    _ = (scale a n)⁻¹ * ∑ i, |t i| := by rw [Finset.mul_sum]
    _ ≤ scale K n / scale a n := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ht (le_of_lt (inv_pos.mpr (scale_pos a n)))

theorem decomposition_remainder {x P Pnew G L : ℝ}
    (h : x = P + G + L) :
    x = Pnew + G + (L + (P - Pnew)) := by
  rw [h]
  ring

theorem low_error {P Pnew L bound threshold : ℝ}
    (herr : |Pnew - P| ≤ bound) (hlow : |L| + bound ≤ threshold) :
    |L + (P - Pnew)| ≤ threshold := by
  calc
    |L + (P - Pnew)| ≤ |L| + |P - Pnew| := abs_add_le _ _
    _ = |L| + |Pnew - P| := by rw [abs_sub_comm P Pnew]
    _ ≤ |L| + bound := by linarith
    _ ≤ threshold := hlow

theorem finite_slack {ι : Type*} [Fintype ι] (L : ι → ℝ) (T : ℝ)
    (h : ∀ i, |L i| < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, |L i| + δ ≤ T := by
  classical
  have aux : ∀ u : Finset ι, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ u, |L i| + δ ≤ T := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert j u hj ih =>
      obtain ⟨δ, hδ, hδu⟩ := ih
      refine ⟨min δ (T - |L j|), lt_min hδ (sub_pos.mpr (h j)), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hle := min_le_right δ (T - |L i|)
        linarith
      · have hle := min_le_left δ (T - |L j|)
        linarith [hδu i hi]
  obtain ⟨δ, hδ, hδu⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun i => hδu i (Finset.mem_univ _)⟩

theorem scale_error_small (K n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → scale K n / scale a n ≤ δ := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨a₀, ha₀, ha⟩ := scale_div_bound K r
  refine ⟨a₀, ha₀, fun a haa => (ha a n haa hn).trans ?_⟩
  have hp : (2 : ℝ) ^ r ≤ scale r n := by
    unfold scale
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    calc
      r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * n := Nat.mul_le_mul_left r (by omega)
  have hi : (scale r n)⁻¹ ≤ ((2 : ℝ)^r)⁻¹ :=
    (inv_le_inv₀ (scale_pos r n) (by positivity)).2 hp
  exact hi.trans (le_of_lt (by simpa only [inv_pow] using hr))

theorem remainder_small {ι : Type*} [Fintype ι] (K c n : ℕ) (hn : 0 < n)
    (P L : ι → ℝ) (Pnew : ℕ → ι → ℝ)
    (herror : ∀ a : ℕ, 0 < a → ∀ i, |Pnew a i - P i| ≤ scale K n / scale a n)
    (hL : ∀ i, |L i| < (scale c n)⁻¹) :
    ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → ∀ i,
      |L i + (P i - Pnew a i)| ≤ (scale c n)⁻¹ := by
  obtain ⟨δ, hδ, hslack⟩ := finite_slack L _ hL
  obtain ⟨a₀, ha₀, hsmall⟩ := scale_error_small K n hn hδ
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha i
  exact low_error ((herror a (lt_of_lt_of_le ha₀ ha) i).trans (hsmall a ha)) (hslack i)

/-- All rounding clauses from B.1, once denominator clearing and term bound are supplied. -/
theorem round_package {ι O : Type*} [Fintype ι] [Fintype O]
    (C K c n : ℕ) (hn : 0 < n) (hCK : C + 1 ≤ K)
    (s : ι → ℝ) (terms : ι → O → ℝ)
    (P Xpower : O → ℝ) (g : O → ℤ) (L : O → ℝ)
    (hscalar : ∀ ν, |s ν| ≤ scale C n)
    (hP : ∀ i, P i = ∑ ν, s ν * terms ν i)
    (hterms : ∀ i, (∑ ν, |terms ν i|) ≤ scale K n)
    (hdecomp : ∀ i, Xpower i = P i + scale c n * (g i : ℝ) + L i) :
    ∃ z : ℕ → ι → ℤ,
      let roundedScalar := fun a ν => (z a ν : ℝ) / scale a n
      let Pnew := fun a i => ∑ ν, roundedScalar a ν * terms ν i
      let Lnew := fun a i => L i + (P i - Pnew a i)
      (∀ a : ℕ, 0 < a →
        (∀ ν, |roundedScalar a ν - s ν| ≤ (scale a n)⁻¹ ∧
          |roundedScalar a ν| ≤ scale K n) ∧
        (∀ i, |Pnew a i - P i| ≤ scale K n / scale a n) ∧
        (∀ i, Xpower i = Pnew a i + scale c n * (g i : ℝ) + Lnew a i) ∧
        (∀ i, |L i| + scale K n / scale a n ≤ (scale c n)⁻¹ →
          |Lnew a i| ≤ (scale c n)⁻¹)) ∧
      ((∀ i, |L i| < (scale c n)⁻¹) →
        ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → ∀ i,
          |Lnew a i| ≤ (scale c n)⁻¹) := by
  refine ⟨fun a ν => ⌊s ν * scale a n⌋, ?_⟩
  dsimp only
  let Pnew : ℕ → O → ℝ := fun a i => ∑ ν, rounded a n (s ν) * terms ν i
  have herror : ∀ a : ℕ, 0 < a → ∀ i, |Pnew a i - P i| ≤ scale K n / scale a n := by
    intro a ha i
    rw [hP i]
    exact rounded_sum_error a n K s (fun ν => terms ν i) (hterms i)
  change (∀ a : ℕ, 0 < a →
        (∀ ν, |rounded a n (s ν) - s ν| ≤ (scale a n)⁻¹ ∧
          |rounded a n (s ν)| ≤ scale K n) ∧
        (∀ i, |Pnew a i - P i| ≤ scale K n / scale a n) ∧
        (∀ i, Xpower i = Pnew a i + scale c n * (g i : ℝ) + (L i + (P i - Pnew a i))) ∧
        (∀ i, |L i| + scale K n / scale a n ≤ (scale c n)⁻¹ →
          |L i + (P i - Pnew a i)| ≤ (scale c n)⁻¹)) ∧
      ((∀ i, |L i| < (scale c n)⁻¹) →
        ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → ∀ i,
          |L i + (P i - Pnew a i)| ≤ (scale c n)⁻¹)
  constructor
  · intro a ha
    refine ⟨?_, herror a ha, ?_, ?_⟩
    · intro ν
      exact ⟨rounded_error a n (s ν), (rounded_bound a n C (s ν) hn (hscalar ν)).trans (scale_mono hCK)⟩
    · intro i
      exact decomposition_remainder (hdecomp i)
    · intro i hi
      exact low_error (herror a ha i) hi
  · exact remainder_small K c n hn P L Pnew herror

end BlockedDyadic

namespace BlockedBridge
set_option maxHeartbeats 2000000
theorem transfer : ∀ (J : Type*) [_root_.Fintype J], 2 ≤ _root_.Fintype.card J →
  letI (I : Type _) : _root_.DecidableEq I := _root_.Classical.decEq I
  ∀ (xdim ydim : J → _root_.Nat)
    (X : (∀ v : J, _root_.Fin (xdim v)) → _root_.Int)
    (Y : (∀ v : J, _root_.Fin (ydim v)) → _root_.Int),
  let Blocks (n : _root_.Nat) := _root_.Finset (_root_.Finset (_root_.Fin n))
  let Partition {n : _root_.Nat} (blocks : Blocks n) : Prop :=
    (∀ D ∈ blocks, _root_.Finset.Nonempty D) ∧
      (∀ j : _root_.Fin n, ∃! D : _root_.Finset (_root_.Fin n), D ∈ blocks ∧ j ∈ D)
  let Coarsening {n : _root_.Nat} (seeds blocks : Blocks n) (B : _root_.Nat) : Prop :=
    Partition blocks ∧ (∀ D ∈ blocks, _root_.Finset.card D ≤ B) ∧
      (∀ S ∈ seeds, ∃ D ∈ blocks, S ⊆ D)
  let Output (n : _root_.Nat) := ∀ v : J, _root_.Fin n → _root_.Fin (xdim v)
  let Input {n : _root_.Nat} (D : _root_.Finset (_root_.Fin n)) :=
    ∀ v : J, (↥D) → _root_.Fin (ydim v)
  let Maps {n N : _root_.Nat} (blocks : _root_.Fin N → Blocks n) (R : Type) :=
    ∀ ν : _root_.Fin N, ∀ D : ↥(blocks ν), ∀ v : J,
      _root_.Matrix (↥(D.val) → _root_.Fin (xdim v))
        (↥(D.val) → _root_.Fin (ydim v)) R
  let Term {n N : _root_.Nat} {R : Type} [_root_.CommRing R]
      (blocks : _root_.Fin N → Blocks n) (A : Maps blocks R)
      (ν : _root_.Fin N) (i : Output n) : R :=
    _root_.Finset.prod _root_.Finset.univ (fun D : ↥(blocks ν) =>
      _root_.Finset.sum _root_.Finset.univ (fun u : Input D.val =>
        (_root_.Finset.prod _root_.Finset.univ (fun j : ↥(D.val) => (Y (fun v => u v j) : R))) *
          _root_.Finset.prod _root_.Finset.univ (fun v : J =>
            A ν D v (fun j => i v j.val) (u v))))
  let WeightedSum {n N : _root_.Nat} {R : Type} [_root_.CommRing R]
      (toReal : R → _root_.Real) (blocks : _root_.Fin N → Blocks n)
      (A : Maps blocks R) (scalar : _root_.Fin N → _root_.Real)
      (i : Output n) : _root_.Real :=
    _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N => scalar ν * toReal (Term blocks A ν i))
  let Xpower {n : _root_.Nat} (i : Output n) : _root_.Real :=
    _root_.Finset.prod _root_.Finset.univ (fun j : _root_.Fin n =>
      (X (fun v => i v j) : _root_.Real))
  let Scale (c n : _root_.Nat) : _root_.Real := (2 : _root_.Real) ^ (c * n)
  let Decomposition {n : _root_.Nat} (c : _root_.Nat)
      (P : Output n → _root_.Real) (g : Output n → _root_.Int)
      (L : Output n → _root_.Real) : Prop :=
    ∀ i, Xpower i = P i + Scale c n * (g i : _root_.Real) + L i
  let Test (R : Type) [_root_.CommRing R] (toReal : R → _root_.Real)
      (scalarFormat : _root_.Nat → _root_.Nat → _root_.Real → Prop)
      (lowBound : _root_.Real → _root_.Real → Prop) : Prop :=
    ∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
      ∃ (B C a n₀ : _root_.Nat) (entries : _root_.Finset R),
        0 < n₀ ∧
        ∀ n : _root_.Nat, n₀ ≤ n →
        ∀ seeds : Blocks n, Partition seeds → (∀ D ∈ seeds, _root_.Finset.card D ≤ s) →
        ∃ (N : _root_.Nat) (blocks : _root_.Fin N → Blocks n) (A : Maps blocks R)
          (scalar : _root_.Fin N → _root_.Real) (g : Output n → _root_.Int)
          (L : Output n → _root_.Real),
          (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) ∧
          (∀ ν, Coarsening seeds (blocks ν) B) ∧
          (∀ ν D v row col, A ν D v row col ∈ entries) ∧
          (∀ ν, |scalar ν| ≤ Scale C n ∧ scalarFormat a n (scalar ν)) ∧
          Decomposition c (WeightedSum toReal blocks A scalar) g L ∧
          (∀ i, lowBound (|L i|) (Scale c n)⁻¹)
  let ofRat (q : _root_.Rat) : _root_.Real := (q : _root_.Real)
  let ofInt (z : _root_.Int) : _root_.Real := (z : _root_.Real)
  (∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
    ∀ (B C : _root_.Nat) (entries : _root_.Finset _root_.Rat),
      ∃ (d K : _root_.Nat) (integralEntries : _root_.Finset _root_.Int),
        0 < d ∧
        (∀ r : _root_.Nat, ∃ a₀ : _root_.Nat, 0 < a₀ ∧
          ∀ (a n : _root_.Nat), a₀ ≤ a → 0 < n →
            Scale K n / Scale a n ≤ (Scale r n)⁻¹) ∧
        ∀ n : _root_.Nat, 0 < n →
        ∀ seeds : Blocks n, Partition seeds → (∀ D ∈ seeds, _root_.Finset.card D ≤ s) →
        ∀ N : _root_.Nat, (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) →
        ∀ blocks : _root_.Fin N → Blocks n, (∀ ν, Coarsening seeds (blocks ν) B) →
        ∀ (A : Maps blocks _root_.Rat) (scalar : _root_.Fin N → _root_.Real),
          (∀ ν D v row col, A ν D v row col ∈ entries) →
          (∀ ν, |scalar ν| ≤ Scale C n) →
        let P := WeightedSum ofRat blocks A scalar
        ∀ (g : Output n → _root_.Int) (L : Output n → _root_.Real),
          Decomposition c P g L →
          ∃ (Aint : Maps blocks _root_.Int) (z : _root_.Nat → _root_.Fin N → _root_.Int),
            let clearedScalar (ν : _root_.Fin N) : _root_.Real :=
              scalar ν / (d : _root_.Real) ^ (_root_.Fintype.card J * _root_.Finset.card (blocks ν))
            let roundedScalar (a : _root_.Nat) (ν : _root_.Fin N) : _root_.Real :=
              (z a ν : _root_.Real) / Scale a n
            let Pnew (a : _root_.Nat) := WeightedSum ofInt blocks Aint (roundedScalar a)
            let Lnew (a : _root_.Nat) (i : Output n) := L i + (P i - Pnew a i)
            (∀ ν D v row col, Aint ν D v row col ∈ integralEntries ∧
              (Aint ν D v row col : _root_.Rat) = (d : _root_.Rat) * A ν D v row col) ∧
            (∀ ν i, scalar ν * ofRat (Term blocks A ν i) =
              clearedScalar ν * ofInt (Term blocks Aint ν i)) ∧
            (∀ i, P i = WeightedSum ofInt blocks Aint clearedScalar i) ∧
            (∀ i, _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N =>
              |ofInt (Term blocks Aint ν i)|) ≤ Scale K n) ∧
            (∀ a : _root_.Nat, 0 < a →
              (∀ ν, |roundedScalar a ν - clearedScalar ν| ≤ (Scale a n)⁻¹ ∧
                |roundedScalar a ν| ≤ Scale K n) ∧
              (∀ i, |Pnew a i - P i| ≤ Scale K n / Scale a n) ∧
              Decomposition c (Pnew a) g (Lnew a) ∧
              (∀ i, |L i| + Scale K n / Scale a n ≤ (Scale c n)⁻¹ →
                |Lnew a i| ≤ (Scale c n)⁻¹)) ∧
            ((∀ i, |L i| < (Scale c n)⁻¹) →
              ∃ a₀ : _root_.Nat, 0 < a₀ ∧
                ∀ a : _root_.Nat, a₀ ≤ a → ∀ i, |Lnew a i| ≤ (Scale c n)⁻¹)) →
  (Test _root_.Rat ofRat (fun _ _ _ => _root_.True) (fun x y => x < y) →
    Test _root_.Int ofInt
      (fun a n scalar => ∃ z : _root_.Int, scalar = (z : _root_.Real) / Scale a n)
      (fun x y => x ≤ y)) := by
  intro J inst hJ xdim ydim X Y Blocks Partition Coarsening Output Input Maps Term WeightedSum Xpower Scale Decomposition Test ofRat ofInt hClear hRat
  intro ε hε c s hc hs
  have hc1 : 1 ≤ c + 1 := by omega
  obtain ⟨B, C, aOld, n₀, entries, hn₀, hOld⟩ := hRat ε hε (c+1) s hc1 hs
  obtain ⟨d, K, integralEntries, hd, hUniform, hClearApply⟩ := hClear ε hε (c+1) s hc1 hs B C entries
  obtain ⟨a, ha, hA⟩ := hUniform (c+1)
  refine ⟨B, K, a, n₀, integralEntries, hn₀, ?_⟩
  intro n hn seeds hPart hSize
  have hnPos : 0 < n := lt_of_lt_of_le hn₀ hn
  obtain ⟨N, blocks, A, scalar, g, L, hN, hCoarse, hEntries, hscl, hDecomp, hLow⟩ :=
    hOld n hn seeds hPart hSize
  obtain ⟨Aint, z, hIntEntries, hTerm, hWeighted, hBound, hRound, hSlack⟩ :=
    hClearApply n hnPos seeds hPart hSize N hN blocks hCoarse A scalar hEntries
      (fun ν => (hscl ν).1) g L hDecomp
  obtain ⟨hz, hPerr, hNewDecomp, hNewLE⟩ := hRound a ha
  let scalarNew (ν : Fin N) : ℝ := (z a ν : ℝ) / Scale a n
  let gNew (i : Output n) := (2 : ℤ)^n * g i
  let LNew (i : Output n) := L i + (WeightedSum ofRat blocks A scalar i -
    WeightedSum ofInt blocks Aint scalarNew i)
  refine ⟨N, blocks, Aint, scalarNew, gNew, LNew, hN, hCoarse,
    (fun ν D v row col => (hIntEntries ν D v row col).1), ?_, ?_, ?_⟩
  · intro ν
    exact ⟨(hz ν).2, z a ν, rfl⟩
  · intro i
    have hh := hNewDecomp i
    have hscale : Scale (c + 1) n = Scale c n * (2 : ℝ)^n := by
      change (2 : ℝ)^((c+1)*n) = (2 : ℝ)^(c*n) * (2 : ℝ)^n
      rw [Nat.add_mul, one_mul, pow_add]
    change Xpower i = WeightedSum ofInt blocks Aint scalarNew i +
      Scale c n * ((gNew i : ℤ) : ℝ) + LNew i
    change Xpower i = WeightedSum ofInt blocks Aint scalarNew i +
      Scale (c+1) n * (g i : ℝ) + LNew i at hh
    rw [hh, hscale]
    simp only [gNew, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · intro i
    have hscl : Scale (c + 1) n = Scale c n * (2 : ℝ)^n := by
      change (2 : ℝ)^((c+1)*n) = (2 : ℝ)^(c*n) * (2 : ℝ)^n
      rw [Nat.add_mul, one_mul, pow_add]
    have hpow : (2 : ℝ) ≤ (2 : ℝ)^n := by
      have h : (1 : ℕ) ≤ n := by omega
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
    have hcpos : 0 < Scale c n := by
      change 0 < (2 : ℝ)^(c*n)
      positivity
    have hnpos : 0 < (2 : ℝ)^n := by positivity
    have hle : (Scale (c + 1) n)⁻¹ + (Scale (c+1) n)⁻¹ ≤ (Scale c n)⁻¹ := by
      rw [hscl]
      field_simp
      nlinarith
    have hPabs :
        |WeightedSum ofRat blocks A scalar i -
          WeightedSum ofInt blocks Aint scalarNew i| ≤ Scale K n / Scale a n := by
      rw [abs_sub_comm]
      exact hPerr i
    change |LNew i| ≤ (Scale c n)⁻¹
    exact (abs_add_le _ _).trans ((add_le_add (le_of_lt (hLow i))
      (hPabs.trans (hA a n le_rfl hnPos))).trans hle)
end BlockedBridge


theorem BlockedComparisonRationalMapRounding : (
∀ (J : Type*) [_root_.Fintype J], 2 ≤ _root_.Fintype.card J →
  letI (I : Type _) : _root_.DecidableEq I := _root_.Classical.decEq I
  ∀ (xdim ydim : J → _root_.Nat)
    (X : (∀ v : J, _root_.Fin (xdim v)) → _root_.Int)
    (Y : (∀ v : J, _root_.Fin (ydim v)) → _root_.Int),
  let Blocks (n : _root_.Nat) := _root_.Finset (_root_.Finset (_root_.Fin n))
  let Partition {n : _root_.Nat} (blocks : Blocks n) : Prop :=
    (∀ D ∈ blocks, _root_.Finset.Nonempty D) ∧
      (∀ j : _root_.Fin n, ∃! D : _root_.Finset (_root_.Fin n), D ∈ blocks ∧ j ∈ D)
  let Coarsening {n : _root_.Nat} (seeds blocks : Blocks n) (B : _root_.Nat) : Prop :=
    Partition blocks ∧ (∀ D ∈ blocks, _root_.Finset.card D ≤ B) ∧
      (∀ S ∈ seeds, ∃ D ∈ blocks, S ⊆ D)
  let Output (n : _root_.Nat) := ∀ v : J, _root_.Fin n → _root_.Fin (xdim v)
  let Input {n : _root_.Nat} (D : _root_.Finset (_root_.Fin n)) :=
    ∀ v : J, (↥D) → _root_.Fin (ydim v)
  let Maps {n N : _root_.Nat} (blocks : _root_.Fin N → Blocks n) (R : Type) :=
    ∀ ν : _root_.Fin N, ∀ D : ↥(blocks ν), ∀ v : J,
      _root_.Matrix (↥(D.val) → _root_.Fin (xdim v))
        (↥(D.val) → _root_.Fin (ydim v)) R
  let Term {n N : _root_.Nat} {R : Type} [_root_.CommRing R]
      (blocks : _root_.Fin N → Blocks n) (A : Maps blocks R)
      (ν : _root_.Fin N) (i : Output n) : R :=
    _root_.Finset.prod _root_.Finset.univ (fun D : ↥(blocks ν) =>
      _root_.Finset.sum _root_.Finset.univ (fun u : Input D.val =>
        (_root_.Finset.prod _root_.Finset.univ (fun j : ↥(D.val) => (Y (fun v => u v j) : R))) *
          _root_.Finset.prod _root_.Finset.univ (fun v : J =>
            A ν D v (fun j => i v j.val) (u v))))
  let WeightedSum {n N : _root_.Nat} {R : Type} [_root_.CommRing R]
      (toReal : R → _root_.Real) (blocks : _root_.Fin N → Blocks n)
      (A : Maps blocks R) (scalar : _root_.Fin N → _root_.Real)
      (i : Output n) : _root_.Real :=
    _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N => scalar ν * toReal (Term blocks A ν i))
  let Xpower {n : _root_.Nat} (i : Output n) : _root_.Real :=
    _root_.Finset.prod _root_.Finset.univ (fun j : _root_.Fin n =>
      (X (fun v => i v j) : _root_.Real))
  let Scale (c n : _root_.Nat) : _root_.Real := (2 : _root_.Real) ^ (c * n)
  let Decomposition {n : _root_.Nat} (c : _root_.Nat)
      (P : Output n → _root_.Real) (g : Output n → _root_.Int)
      (L : Output n → _root_.Real) : Prop :=
    ∀ i, Xpower i = P i + Scale c n * (g i : _root_.Real) + L i
  let Test (R : Type) [_root_.CommRing R] (toReal : R → _root_.Real)
      (scalarFormat : _root_.Nat → _root_.Nat → _root_.Real → Prop)
      (lowBound : _root_.Real → _root_.Real → Prop) : Prop :=
    ∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
      ∃ (B C a n₀ : _root_.Nat) (entries : _root_.Finset R),
        0 < n₀ ∧
        ∀ n : _root_.Nat, n₀ ≤ n →
        ∀ seeds : Blocks n, Partition seeds → (∀ D ∈ seeds, _root_.Finset.card D ≤ s) →
        ∃ (N : _root_.Nat) (blocks : _root_.Fin N → Blocks n) (A : Maps blocks R)
          (scalar : _root_.Fin N → _root_.Real) (g : Output n → _root_.Int)
          (L : Output n → _root_.Real),
          (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) ∧
          (∀ ν, Coarsening seeds (blocks ν) B) ∧
          (∀ ν D v row col, A ν D v row col ∈ entries) ∧
          (∀ ν, |scalar ν| ≤ Scale C n ∧ scalarFormat a n (scalar ν)) ∧
          Decomposition c (WeightedSum toReal blocks A scalar) g L ∧
          (∀ i, lowBound (|L i|) (Scale c n)⁻¹)
  let ofRat (q : _root_.Rat) : _root_.Real := (q : _root_.Real)
  let ofInt (z : _root_.Int) : _root_.Real := (z : _root_.Real)
  (∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
    ∀ (B C : _root_.Nat) (entries : _root_.Finset _root_.Rat),
      ∃ (d K : _root_.Nat) (integralEntries : _root_.Finset _root_.Int),
        0 < d ∧
        (∀ r : _root_.Nat, ∃ a₀ : _root_.Nat, 0 < a₀ ∧
          ∀ (a n : _root_.Nat), a₀ ≤ a → 0 < n →
            Scale K n / Scale a n ≤ (Scale r n)⁻¹) ∧
        ∀ n : _root_.Nat, 0 < n →
        ∀ seeds : Blocks n, Partition seeds → (∀ D ∈ seeds, _root_.Finset.card D ≤ s) →
        ∀ N : _root_.Nat, (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) →
        ∀ blocks : _root_.Fin N → Blocks n, (∀ ν, Coarsening seeds (blocks ν) B) →
        ∀ (A : Maps blocks _root_.Rat) (scalar : _root_.Fin N → _root_.Real),
          (∀ ν D v row col, A ν D v row col ∈ entries) →
          (∀ ν, |scalar ν| ≤ Scale C n) →
        let P := WeightedSum ofRat blocks A scalar
        ∀ (g : Output n → _root_.Int) (L : Output n → _root_.Real),
          Decomposition c P g L →
          ∃ (Aint : Maps blocks _root_.Int) (z : _root_.Nat → _root_.Fin N → _root_.Int),
            let clearedScalar (ν : _root_.Fin N) : _root_.Real :=
              scalar ν / (d : _root_.Real) ^ (_root_.Fintype.card J * _root_.Finset.card (blocks ν))
            let roundedScalar (a : _root_.Nat) (ν : _root_.Fin N) : _root_.Real :=
              (z a ν : _root_.Real) / Scale a n
            let Pnew (a : _root_.Nat) := WeightedSum ofInt blocks Aint (roundedScalar a)
            let Lnew (a : _root_.Nat) (i : Output n) := L i + (P i - Pnew a i)
            (∀ ν D v row col, Aint ν D v row col ∈ integralEntries ∧
              (Aint ν D v row col : _root_.Rat) = (d : _root_.Rat) * A ν D v row col) ∧
            (∀ ν i, scalar ν * ofRat (Term blocks A ν i) =
              clearedScalar ν * ofInt (Term blocks Aint ν i)) ∧
            (∀ i, P i = WeightedSum ofInt blocks Aint clearedScalar i) ∧
            (∀ i, _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N =>
              |ofInt (Term blocks Aint ν i)|) ≤ Scale K n) ∧
            (∀ a : _root_.Nat, 0 < a →
              (∀ ν, |roundedScalar a ν - clearedScalar ν| ≤ (Scale a n)⁻¹ ∧
                |roundedScalar a ν| ≤ Scale K n) ∧
              (∀ i, |Pnew a i - P i| ≤ Scale K n / Scale a n) ∧
              Decomposition c (Pnew a) g (Lnew a) ∧
              (∀ i, |L i| + Scale K n / Scale a n ≤ (Scale c n)⁻¹ →
                |Lnew a i| ≤ (Scale c n)⁻¹)) ∧
            ((∀ i, |L i| < (Scale c n)⁻¹) →
              ∃ a₀ : _root_.Nat, 0 < a₀ ∧
                ∀ a : _root_.Nat, a₀ ≤ a → ∀ i, |Lnew a i| ≤ (Scale c n)⁻¹)) ∧
  (Test _root_.Rat ofRat (fun _ _ _ => _root_.True) (fun x y => x < y) →
    Test _root_.Int ofInt
      (fun a n scalar => ∃ z : _root_.Int, scalar = (z : _root_.Real) / Scale a n)
      (fun x y => x ≤ y))
) :=
(by
  intro J inst hJ xdim ydim X Y Blocks Partition Coarsening Output Input Maps Term WeightedSum Xpower Scale Decomposition Test ofRat ofInt
  classical
  have hClear : (∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
    ∀ (B C : _root_.Nat) (entries : _root_.Finset _root_.Rat),
      ∃ (d K : _root_.Nat) (integralEntries : _root_.Finset _root_.Int),
        0 < d ∧
        (∀ r : _root_.Nat, ∃ a₀ : _root_.Nat, 0 < a₀ ∧
          ∀ (a n : _root_.Nat), a₀ ≤ a → 0 < n →
            Scale K n / Scale a n ≤ (Scale r n)⁻¹) ∧
        ∀ n : _root_.Nat, 0 < n →
        ∀ seeds : Blocks n, Partition seeds → (∀ D ∈ seeds, _root_.Finset.card D ≤ s) →
        ∀ N : _root_.Nat, (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) →
        ∀ blocks : _root_.Fin N → Blocks n, (∀ ν, Coarsening seeds (blocks ν) B) →
        ∀ (A : Maps blocks _root_.Rat) (scalar : _root_.Fin N → _root_.Real),
          (∀ ν D v row col, A ν D v row col ∈ entries) →
          (∀ ν, |scalar ν| ≤ Scale C n) →
        let P := WeightedSum ofRat blocks A scalar
        ∀ (g : Output n → _root_.Int) (L : Output n → _root_.Real),
          Decomposition c P g L →
          ∃ (Aint : Maps blocks _root_.Int) (z : _root_.Nat → _root_.Fin N → _root_.Int),
            let clearedScalar (ν : _root_.Fin N) : _root_.Real :=
              scalar ν / (d : _root_.Real) ^ (_root_.Fintype.card J * _root_.Finset.card (blocks ν))
            let roundedScalar (a : _root_.Nat) (ν : _root_.Fin N) : _root_.Real :=
              (z a ν : _root_.Real) / Scale a n
            let Pnew (a : _root_.Nat) := WeightedSum ofInt blocks Aint (roundedScalar a)
            let Lnew (a : _root_.Nat) (i : Output n) := L i + (P i - Pnew a i)
            (∀ ν D v row col, Aint ν D v row col ∈ integralEntries ∧
              (Aint ν D v row col : _root_.Rat) = (d : _root_.Rat) * A ν D v row col) ∧
            (∀ ν i, scalar ν * ofRat (Term blocks A ν i) =
              clearedScalar ν * ofInt (Term blocks Aint ν i)) ∧
            (∀ i, P i = WeightedSum ofInt blocks Aint clearedScalar i) ∧
            (∀ i, _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N =>
              |ofInt (Term blocks Aint ν i)|) ≤ Scale K n) ∧
            (∀ a : _root_.Nat, 0 < a →
              (∀ ν, |roundedScalar a ν - clearedScalar ν| ≤ (Scale a n)⁻¹ ∧
                |roundedScalar a ν| ≤ Scale K n) ∧
              (∀ i, |Pnew a i - P i| ≤ Scale K n / Scale a n) ∧
              Decomposition c (Pnew a) g (Lnew a) ∧
              (∀ i, |L i| + Scale K n / Scale a n ≤ (Scale c n)⁻¹ →
                |Lnew a i| ≤ (Scale c n)⁻¹)) ∧
            ((∀ i, |L i| < (Scale c n)⁻¹) →
              ∃ a₀ : _root_.Nat, 0 < a₀ ∧
                ∀ a : _root_.Nat, a₀ ≤ a → ∀ i, |Lnew a i| ≤ (Scale c n)⁻¹)) := by
    intro ε hε c s hc hs B C entries
    obtain ⟨d,f,integralEntries,hd,hf⟩ := BlockedClear.common_denominator entries
    obtain ⟨K₀,hK₀⟩ := BlockedUniform.uniform_bound_inline xdim ydim Y integralEntries B ε
    let K := max K₀ (C+1)
    refine ⟨d,K,integralEntries,hd,?_,?_⟩
    · exact BlockedDyadic.scale_div_bound K
    intro n hn seeds hPart hSize N hN blocks hcoarse A scalar hA hscalar P g L hdecomp
    obtain ⟨Aint,hAint⟩ := BlockedClear.choose_maps xdim ydim blocks A d f entries integralEntries hf hA
    let clearedScalar := fun ν : Fin N => scalar ν / (d : ℝ) ^ (Fintype.card J * (blocks ν).card)
    have hcast := fun ν D v row col => (hAint ν D v row col).2
    have hweighted : ∀ ν i, scalar ν * ofRat (Term blocks A ν i) = clearedScalar ν * ofInt (Term blocks Aint ν i) := by
      intro ν i
      exact BlockedClear.weighted_clear xdim ydim Y blocks A Aint d hd hcast scalar ν i
    have hsum : ∀ i, P i = WeightedSum ofInt blocks Aint clearedScalar i := by
      intro i
      exact BlockedClear.weighted_sum_clear xdim ydim Y blocks A Aint d hd hcast scalar i
    have hterms : ∀ i, ∑ ν, |ofInt (Term blocks Aint ν i)| ≤ Scale K n := by
      intro i
      exact (hK₀ n hn seeds N hN blocks hcoarse Aint (fun ν D v row col => (hAint ν D v row col).1) i).trans (BlockedDyadic.scale_mono (le_max_left K₀ (C+1)))
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hcleared : ∀ ν, |clearedScalar ν| ≤ Scale C n := fun ν =>
      BlockedDyadic.cleared_scalar_bound hdR (hscalar ν)
    obtain ⟨z,hround,hsmall⟩ := BlockedDyadic.round_package C K c n hn (le_max_right K₀ (C+1)) clearedScalar
      (fun ν i => ofInt (Term blocks Aint ν i)) P Xpower g L hcleared hsum hterms hdecomp
    exact ⟨Aint,z,hAint,hweighted,hsum,hterms,hround,hsmall⟩
  exact ⟨hClear, BlockedBridge.transfer J hJ xdim ydim X Y hClear⟩)
