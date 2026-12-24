import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Proofs.WittProductAndGhostLaws

set_option maxHeartbeats 2000000

/- Original article §1.3 p.4, Sources/paper.tex lines 277–285.
The actual prior WittBridge.ghost_list evaluates the two-factor ghost. The
absolute exponent is the larger of the two signed exponents, so the average
lies between half the larger exponential and the larger exponential itself.
The logarithm inequalities preserve the uniform bound for every positive
index. No source error identified.
Author-cited OpenAI source inspiration: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean,
blob 7982d21b9c5d3a14d17ac613a61b0957db43401b; inspected source
of the two-sided absolute difference bounds and squeeze in continuous_real_map.
The analogous structural choice is to bound both signed exponents directly.
This is a different result; no external OpenAI proofs imported or assumed. -/
namespace UGD
open PowerSeries
lemma ghost_pair (x y : ℝ) (n : ℕ) (hn : 0<n) :
    coeff n (-X * derivative ((1-C (Real.exp x)*X)*(1-C (Real.exp y)*X)) *
      invOfUnit ((1-C (Real.exp x)*X)*(1-C (Real.exp y)*X)) 1) =
    Real.exp ((n:ℝ)*x) + Real.exp ((n:ℝ)*y) := by
  have h := WittBridge.ghost_list n hn [Real.exp x,Real.exp y]
  simpa [EneDescent.ghost,EneDescent.logD,WittBridge.ofList,Real.exp_natCast_mul] using h
lemma logbounds (a b : ℝ) (n : ℕ) (hn : 0<n) :
    let s := (Real.exp ((n:ℝ)*((a-b)/2)) + Real.exp ((n:ℝ)*((b-a)/2)))/2
    let t := (n:ℝ)*|a-b|/2
    t - Real.log 2 ≤ Real.log s ∧ Real.log s ≤ t := by
  intro s t
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : (n:ℝ)*((a-b)/2) ≤ t := by
    dsimp [t]
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (a-b)) hn'.le
    linarith
  have hy : (n:ℝ)*((b-a)/2) ≤ t := by
    dsimp [t]
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) hn'.le
    rw [show -(a-b)=b-a by ring] at hh
    linarith
  have hs : 0<s := by dsimp [s]; positivity
  have hhi : s ≤ Real.exp t := by
    have h1 := Real.exp_le_exp.mpr hx
    have h2 := Real.exp_le_exp.mpr hy
    dsimp [s]
    linarith
  have hlo : Real.exp t / 2 ≤ s := by
    rcases le_total b a with h | h
    · have ht : t = (n:ℝ)*((a-b)/2) := by dsimp [t]; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      dsimp [s]; rw [ht]; have := Real.exp_pos ((n:ℝ)*((b-a)/2)); linarith
    · have ht : t = (n:ℝ)*((b-a)/2) := by dsimp [t]; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      dsimp [s]; rw [ht]; have := Real.exp_pos ((n:ℝ)*((a-b)/2)); linarith
  have h1 := Real.log_le_log (show 0 < Real.exp t / 2 by positivity) hlo
  have h2 := Real.log_le_log hs hhi
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at h1
  rw [Real.log_exp] at h2
  exact ⟨h1,h2⟩
end UGD


theorem UniformGhostDistanceBound : (
∀ (a b : Real) (n : Nat), 0 < n →
  let factor (x : Real) : PowerSeries Real :=
    1 - PowerSeries.C x * PowerSeries.X (R := Real)
  let F := factor (Real.exp ((a - b) / 2)) * factor (Real.exp ((b - a) / 2))
  let ghost := PowerSeries.coeff n
    (-PowerSeries.X (R := Real) * PowerSeries.derivative F * PowerSeries.invOfUnit F 1)
  let error := abs (a - b) - (2 / (n : Real)) * Real.log (ghost / 2)
  0 ≤ error ∧ error ≤ (2 * Real.log 2) / (n : Real)
) :=
(by
  intro a b n hn factor F ghost error
  have hg : ghost = Real.exp ((n:ℝ)*((a-b)/2)) + Real.exp ((n:ℝ)*((b-a)/2)) :=
    UGD.ghost_pair _ _ n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := UGD.logbounds a b n hn
  dsimp only at hb
  have hpos : 0 < 2 / (n:ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hb.1 hpos.le
  have h2 := mul_le_mul_of_nonneg_left hb.2 hpos.le
  change 0 ≤ |a-b| - (2/(n:ℝ))*Real.log (ghost/2) ∧
    |a-b| - (2/(n:ℝ))*Real.log (ghost/2) ≤ 2*Real.log 2/(n:ℝ)
  rw [hg]
  constructor <;> (field_simp [ne_of_gt hn'] at *; nlinarith)
)
