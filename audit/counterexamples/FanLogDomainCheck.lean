import Mathlib

/- Root's source-review calculation for §5.1 and Lemma13.3.
This verifies only the zero-signal log-width condition and Q=0.
It is not a proof or full formal refutation of the fan-splitting theorem. -/

def fanSourceLogWidth {I : Type} (x : I → Int) (h : Real) : Prop :=
  ∀ i, |(x i : Real)| ≤ Real.exp h

noncomputable def fanSourceQ (h : Real) (b : Nat) (D epsilon : Real) : Real :=
  (2 + h) * b * D / epsilon

theorem zeroSignalHasNegativeLogWidth :
    fanSourceLogWidth (fun _ : Fin 1 => (0 : Int)) (-2) := by
  intro i
  simpa using (le_of_lt (Real.exp_pos (-2 : Real)))

theorem zeroSignalParametersGiveZeroQ :
    fanSourceQ (-2) 2 1 1 = 0 := by
  norm_num [fanSourceQ]

#print axioms zeroSignalHasNegativeLogWidth
#print axioms zeroSignalParametersGiveZeroQ

/- Arithmetic check for the approved hypothesis, not the splitting theorem. -/
theorem correctedParametersGiveQAtLeastFour
    (h D epsilon : Real) (b : Nat)
    (hh : 0 ≤ h) (hb : 2 ≤ b) (hD : 1 ≤ D)
    (he : 0 < epsilon) (he1 : epsilon ≤ 1) :
    4 ≤ fanSourceQ h b D epsilon := by
  have hbR : (2 : Real) ≤ (b : Real) := by exact_mod_cast hb
  have productLower : (4 : Real) ≤ (2 + h) * (b : Real) * D := by
    calc
      (4 : Real) = 2 * 2 * 1 := by norm_num
      _ ≤ (2 + h) * (b : Real) * D := by gcongr <;> linarith
  unfold fanSourceQ
  apply (le_div_iff₀ he).2
  nlinarith

#print axioms correctedParametersGiveQAtLeastFour
