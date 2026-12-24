import Mathlib
open scoped BigOperators
set_option maxHeartbeats 2000000
namespace DirectSumsCounterexample
noncomputable def Endpoint : Prop :=
∀ (K : Type*) [Field K] (J : Type*) [Fintype J] [DecidableEq J],
  2 ≤ Fintype.card J →
  ∀ (B : Finset J), B.Nonempty →
  let Coordinates := fun (d : J → Nat) => (j : J) → Fin (d j)
  let Tensor := fun (d : J → Nat) => Coordinates d → K
  let coordinateInclusion := fun {a b : J → Nat}
      (e : (j : J) → Fin (a j) → Fin (b j)) (X : Tensor a) =>
    Function.extend (fun i : Coordinates a => fun j => e j (i j))
      X (fun _ : Coordinates b => (0 : K))
  let productFormat := fun (a b : J → Nat) j => a j * b j
  let tensorProduct := fun {a b : J → Nat} (X : Tensor a) (Y : Tensor b)
      (i : Coordinates (productFormat a b)) =>
    X (fun j => (finProdFinEquiv.symm (i j)).1) *
      Y (fun j => (finProdFinEquiv.symm (i j)).2)
  let diagonalFormat := fun (r : Nat) j => if j ∈ B then r else 1
  let diagonal := fun (r : Nat) (i : Coordinates (diagonalFormat r)) =>
    @ite K (∀ j k : {j : J // j ∈ B}, (i j.val).val = (i k.val).val)
      (Classical.propDecidable _) 1 0
  ∀ (Q : (d : J → Nat) → Tensor d → EReal) (W σ : Real),
    0 ≤ σ →
    (∀ (d : J → Nat) (X : Tensor d), X ≠ 0 → Q d X ≠ ⊤ ∧ Q d X ≠ ⊥) →
    (∀ (a b : J → Nat) (X : Tensor a) (Y : Tensor b),
      Q (productFormat a b) (tensorProduct X Y) = Q a X + Q b Y) →
    (∀ (a b : J → Nat) (e : (j : J) → Fin (a j) ↪ Fin (b j)),
      (∀ X : Tensor a, Q a X ≤ Q b (coordinateInclusion (fun j => e j) X)) ∧
      (∀ Y : Tensor b, Q a (fun i => Y (fun j => e j (i j))) ≤ Q b Y)) →
    (∀ (a b : J → Nat) (e : (j : J) → Fin (a j) ≃ Fin (b j)) (Y : Tensor b),
      Q a (fun i => Y (fun j => e j (i j))) = Q b Y) →
    (∀ (d : J → Nat) (r : Nat), 0 < r → ∀ X : Fin r → Tensor d,
      ∃ m : Fin r, (∀ i : Fin r, Q d (X i) ≤ Q d (X m)) ∧
        Q d (Finset.sum Finset.univ X) ≤ Q d (X m) + ↑(W * Real.log (r : Real))) →
    (∀ r : Nat, 0 < r → Q (diagonalFormat r) (diagonal r) = ↑(σ * Real.log (r : Real))) →
    ∀ (a b : J → Nat) (X : Tensor a) (Y : Tensor b),
      (∀ j : J, j ∉ B → a j = 1) → (∀ j : J, j ∉ B → b j = 1) →
      X ≠ 0 → Y ≠ 0 →
      let sumFormat := fun j : J => if j ∈ B then a j + b j else 1
      let firstBlock (j : J) (i : Fin (a j)) : Fin (sumFormat j) :=
        if h : j ∈ B then
          Fin.cast (ite_eq_left h).symm (Fin.castAdd (b j) i)
        else Fin.cast (ite_eq_right h).symm (0 : Fin 1)
      let secondBlock (j : J) (i : Fin (b j)) : Fin (sumFormat j) :=
        if h : j ∈ B then
          Fin.cast (ite_eq_left h).symm (Fin.natAdd (a j) i)
        else Fin.cast (ite_eq_right h).symm (0 : Fin 1)
      let S : Tensor sumFormat :=
        coordinateInclusion (b := sumFormat) firstBlock X +
          coordinateInclusion (b := sumFormat) secondBlock Y
      (σ = 0 → Q sumFormat S = max (Q a X) (Q b Y)) ∧
      (0 < σ →
        Real.exp ((Q sumFormat S).toReal / σ) =
          Real.exp ((Q a X).toReal / σ) + Real.exp ((Q b Y).toReal / σ))

abbrev Coord (d : Fin 2 → Nat) := (j : Fin 2) → Fin (d j)
abbrev N (d : Fin 2 → Nat) := d 0 * d 1
noncomputable def v (n : ℕ) : EReal :=
  if n = 0 then ⊥ else ↑(Real.log (n : ℝ))
noncomputable def Q (d : Fin 2 → Nat) (_ : Coord d → ℚ) : EReal := v (N d)
lemma v_mul (a b : ℕ) : v (a*b) = v a + v b := by
  by_cases ha : a = 0
  · subst a
    simp [v]
  by_cases hb : b = 0
  · subst b
    simp [v]
  simp only [v, Nat.mul_eq_zero, ha, hb, or_self, if_false, Nat.cast_mul]
  rw [Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), EReal.coe_add]
lemma v_mono {a b : ℕ} (h : a ≤ b) : v a ≤ v b := by
  by_cases ha : a = 0
  · simp [v, ha]
  have hb : b ≠ 0 := by omega
  simp only [v, ha, hb, if_false, EReal.coe_le_coe_iff]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)
lemma card_le {a b : Fin 2 → Nat} (e : (j : Fin 2) → Fin (a j) ↪ Fin (b j)) :
    N a ≤ N b := by
  apply Nat.mul_le_mul
  · simpa using Fintype.card_le_of_injective _ (e 0).injective
  · simpa using Fintype.card_le_of_injective _ (e 1).injective
lemma q_finite (d : Fin 2 → Nat) (X : Coord d → ℚ) (hx : X ≠ 0) :
    Q d X ≠ ⊤ ∧ Q d X ≠ ⊥ := by
  have hd (j : Fin 2) : d j ≠ 0 := by
    intro hz
    apply hx
    funext i
    have hi := (i j).isLt
    omega
  simp [Q, v, hd]
lemma Q_diag (r : ℕ) (hr : 0 < r) (D : Coord (fun _ => r) → ℚ) :
    Q (fun _ => r) D = ↑((2 : ℝ) * Real.log (r : ℝ)) := by
  simp [Q, v, hr.ne', Real.log_mul (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)
      (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0), two_mul]
lemma card_eq {a b : Fin 2 → Nat} (e : (j : Fin 2) → Fin (a j) ≃ Fin (b j)) :
    N a = N b := by
  apply le_antisymm
  · exact card_le (fun j => (e j).toEmbedding)
  · exact card_le (fun j => (e j).symm.toEmbedding)
theorem not_endpoint : ¬ Endpoint.{0,0} := by
  intro h
  let B : Finset (Fin 2) := Finset.univ
  have hB : B.Nonempty := by simp [B]
  have hh := h ℚ (Fin 2) (by decide) B hB Q 0 2 (by norm_num)
    q_finite
    (by intro a b X Y; exact (by simpa [Q, mul_mul_mul_comm] using v_mul (N a) (N b)))
    (by
      intro a b e
      constructor <;> intro Z
      all_goals exact v_mono (card_le e))
    (by intro a b e Y; exact congrArg v (card_eq e))
    (by
      intro d r hr X
      refine ⟨⟨0,hr⟩, ?_, ?_⟩
      · intro i; exact le_rfl
      · change v (N d) ≤ v (N d) + ↑((0 : ℝ) * Real.log (r : ℝ))
        simp)
    (by
      intro r hr
      simp [Q, v, B, hr.ne', Real.log_mul (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)
        (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0), two_mul])
  let a : Fin 2 → ℕ := ![1,2]
  let b : Fin 2 → ℕ := ![2,1]
  have hna : (fun _ : Coord a => (1 : ℚ)) ≠ 0 := by
    intro hz
    let i : Coord a := fun j => ⟨0, by fin_cases j <;> decide⟩
    have he := congrFun hz i
    norm_num at he
  have hnb : (fun _ : Coord b => (1 : ℚ)) ≠ 0 := by
    intro hz
    let i : Coord b := fun j => ⟨0, by fin_cases j <;> decide⟩
    have he := congrFun hz i
    norm_num at he
  have hc := (hh a b (fun _ => 1) (fun _ => 1)
    (by simp [B]) (by simp [B]) hna hnb).2 (by norm_num)
  -- Q ignores the tensors after projection, and its finite values reduce to logarithms.
  change Real.exp ((v (N (fun j => if j ∈ B then a j + b j else 1))).toReal / 2) =
    Real.exp ((v (N a)).toReal / 2) + Real.exp ((v (N b)).toReal / 2) at hc
  norm_num [B, a, b, v, EReal.toReal_coe] at hc
  have h9 : Real.exp (Real.log 9 / 2) = 3 := by
    have hlog : Real.log (9 : ℝ) = Real.log 3 + Real.log 3 := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [show Real.log (9 : ℝ) / 2 = Real.log 3 by linarith, Real.exp_log (by norm_num)]
  have h2 : (Real.exp (Real.log (2 : ℝ) / 2)) ^ 2 = 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    rw [show 2 * (Real.log (2 : ℝ) / 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  rw [h9] at hc
  nlinarith
#print axioms not_endpoint
end DirectSumsCounterexample
