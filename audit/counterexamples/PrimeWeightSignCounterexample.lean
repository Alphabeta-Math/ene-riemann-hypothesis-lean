import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open Set
namespace CFPError
def bump : ContDiffBump (-1 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def W (v : ℝ) : ℂ := (Real.exp (-(1/4:ℝ)*v) * bump v : ℝ)
def values := Set.range (fun v : ℝ => Real.exp ((1/4:ℝ)*v) * ‖W v‖)
lemma bump_one : bump (-1) = 1 := bump.one_of_mem_closedBall (by simp [bump])
lemma smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) W := by
  unfold W
  exact Complex.ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul bump.contDiff)
lemma compact : HasCompactSupport W := by
  unfold W
  apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall (-1:ℝ) 2) (isCompact_closedBall _ _)
  intro x hx
  have h : bump x ≠ 0 := by intro h; exact hx (by simp [h])
  have hm : x ∈ Function.support bump := h
  rw [ContDiffBump.support_eq] at hm
  exact Metric.ball_subset_closedBall hm
lemma value_eq (v : ℝ) : Real.exp ((1/4:ℝ)*v) * ‖W v‖ = bump v := by
  rw [W, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (bump.nonneg))]
  rw [← mul_assoc,← Real.exp_add,show (1/4:ℝ)*v+ -(1/4:ℝ)*v = 0 by ring,Real.exp_zero,one_mul]
lemma sup_eq : sSup values = 1 := by
  apply le_antisymm
  · apply csSup_le ⟨_,Set.mem_range_self (-1:ℝ)⟩
    rintro _ ⟨v,rfl⟩
    change Real.exp ((1/4:ℝ)*v)*‖W v‖ ≤ 1
    rw [value_eq]
    exact bump.le_one
  · apply le_csSup
    · refine ⟨1,?_⟩
      rintro _ ⟨v,rfl⟩
      change Real.exp ((1/4:ℝ)*v)*‖W v‖ ≤ 1
      rw [value_eq]
      exact bump.le_one
    · exact ⟨-1, by change Real.exp ((1/4:ℝ)*(-1))*‖W (-1)‖ = 1; rw [value_eq,bump_one]⟩
lemma counterexample :
    let α : ℝ := 1/4
    let t := Real.log 4 + 1
    0 < α ∧ α < 1/2 ∧ 0 ≤ t ∧
    ‖W (Real.log ((2:ℝ)^2)-t)‖ >
      Real.exp (-α*t) * (2:ℝ)^(α*(2:ℝ)) * sSup values := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by linarith [Real.log_nonneg (show 1 ≤ (4:ℝ) by norm_num)], ?_⟩
  rw [show (2:ℝ)^2 = 4 by norm_num, show Real.log 4-(Real.log 4+1) = -1 by ring, W,bump_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sup_eq,mul_one,
    Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
  push_cast
  linarith
#print axioms smooth
#print axioms compact
#print axioms sup_eq
#print axioms counterexample
end CFPError
