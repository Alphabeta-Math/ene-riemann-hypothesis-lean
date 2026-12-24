import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Proofs.WittProductAndGhostLaws

set_option maxHeartbeats 2000000

/- Original manuscript §1.3 p.4, Sources/paper.tex lines 264–271.
The source's finite-list ghost formula follows from the actual verified local
WittBridge.ghost_list. The lower bound uses an attained list maximum and
the upper bound uses length including duplicates; logarithms and the eventual
squeeze preserve positive indices. No original-paper error found.
Author-cited OpenAI source inspiration: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean,
blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa, inspected actual translation_le:
select finite maximum and pass an inequality to the limit. This broadly
inspires explicit maximum attainment and limit bounding, but proves a different
statement; no OpenAI proof imported or assumed. -/
namespace LBWG
open PowerSeries Filter
open scoped Topology
lemma rawGhost (w : List ℝ) (n : ℕ) (hn : 0 < n) :
    coeff n (-X * derivative ((w.map (fun a => 1 - C (Real.exp a)*X)).prod) *
      invOfUnit ((w.map (fun a => 1 - C (Real.exp a)*X)).prod) 1) =
    (w.map (fun a => Real.exp ((n : ℝ)*a))).sum := by
  have h := WittBridge.ghost_list n hn (w.map Real.exp)
  unfold EneDescent.ghost EneDescent.logD WittBridge.ofList at h
  simpa only [List.map_map, Function.comp_def, Real.exp_natCast_mul] using h

lemma bounds (w : List ℝ) (hw : w ≠ []) (n : ℕ) (hn : 0<n) :
    let s := (w.map (fun a => Real.exp ((n:ℝ)*a))).sum
    w.max hw ≤ Real.log s / (n:ℝ) ∧
    Real.log s / (n:ℝ) ≤ w.max hw + Real.log (w.length:ℝ) / (n:ℝ) := by
  intro s
  let m := w.max hw
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < (w.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hw
  have hm : m ∈ w := List.max_mem hw
  have hlo : Real.exp ((n:ℝ)*m) ≤ s := by
    apply List.single_le_sum
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      positivity
    · exact List.mem_map.mpr ⟨m,hm,rfl⟩
  have hhi : s ≤ (w.length:ℝ) * Real.exp ((n:ℝ)*m) := by
    have h := List.sum_le_length_nsmul (w.map (fun a => Real.exp ((n:ℝ)*a))) (Real.exp ((n:ℝ)*m)) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (List.le_max_of_mem ha) hn'.le))
    simpa only [List.length_map, nsmul_eq_mul] using h
  have hs : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hlo
  have h1 := Real.log_le_log (Real.exp_pos _) hlo
  have h2 := Real.log_le_log hs hhi
  rw [Real.log_exp] at h1
  rw [Real.log_mul (ne_of_gt hl) (Real.exp_ne_zero _), Real.log_exp] at h2
  constructor
  · apply (le_div_iff₀ hn').mpr
    change m * (n:ℝ) ≤ Real.log s; rw [mul_comm]; exact h1
  · apply (div_le_iff₀ hn').mpr
    calc
      Real.log s ≤ Real.log (w.length:ℝ) + (n:ℝ)*m := h2
      _ = (m + Real.log (w.length:ℝ)/(n:ℝ))*(n:ℝ) := by field_simp; ring
end LBWG

open Filter
open scoped Topology


theorem LargestBasisWeightFromGhosts : (
∀ (weights : List Real) (hne : weights ≠ []),
  let B : PowerSeries Real :=
    List.prod (List.map (fun a => 1 - PowerSeries.C (Real.exp a) * PowerSeries.X) weights)
  let ghost (n : Nat) : Real :=
    PowerSeries.coeff n
      (-PowerSeries.X (R := Real) * PowerSeries.derivative B * PowerSeries.invOfUnit B 1)
  let scaledGhost (n : Nat) : Real := Real.log (ghost n) / (n : Real)
  (∀ (n : Nat), 0 < n →
    scaledGhost n =
      Real.log (List.sum (List.map (fun a => Real.exp ((n : Real) * a)) weights)) / (n : Real)) ∧
  Filter.Tendsto scaledGhost Filter.atTop (nhds (List.max weights hne))
) :=
(by
  intro weights hne B ghost scaledGhost
  have he (n : ℕ) (hn : 0<n) :
      scaledGhost n = Real.log (List.sum (List.map (fun a => Real.exp ((n:ℝ)*a)) weights)) / (n:ℝ) := by
    change Real.log (PowerSeries.coeff n (-PowerSeries.X * PowerSeries.derivative B * PowerSeries.invOfUnit B 1)) / (n:ℝ) = _
    rw [LBWG.rawGhost weights n hn]
  refine ⟨he, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => weights.max hne)
    (h := fun n : ℕ => weights.max hne + Real.log (weights.length:ℝ)/(n:ℝ))
  · exact tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := weights.max hne)).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (weights.length:ℝ)))
  · filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
    rw [he n hn]
    exact (LBWG.bounds weights hne n hn).1
  · filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
    rw [he n hn]
    exact (LBWG.bounds weights hne n hn).2
)
