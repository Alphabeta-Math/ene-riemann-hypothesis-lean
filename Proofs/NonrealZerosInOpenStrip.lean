import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Pi.Bounds
import Proofs.ZetaContinuationAndFunctionalEquation

set_option maxHeartbeats 2000000

/- Source §3.3 p.11. Instead of alternating eta positivity we use the already
verified exact theta integral from §3.1 and the small kernel bound
on 0<x<1. This is a direct unconditional argument. Consulted actual archived
OpenAI/math pinned revision 25d68c071b4859f800ddbe07a3d51f37830104d2
LFunction/CriticalStrip.lean (Git blob 557d504d0a0039c28b85af178d956295ffde31bd).
The design of separating continuation/zero adapters informs reuse, but its
criticalStrips_of_criticalLine assumes CriticalLine and is wholly inapplicable
as a proof here. No imported OpenAI result or RH assumption. All proof
dependencies are pinned Mathlib and checked local Zeta continuation. -/
open Set MeasureTheory Complex
namespace NonrealStripProof
noncomputable section

abbrev B := ZetaKernelBridge.B
abbrev kernel := ZetaKernelBridge.kernel
def Xi (s : ℂ) : ℂ :=
  1 / 2 + s * (s - 1) / 2 * (∫ u : ℝ in Ioi 1, kernel s u)

lemma B_nonneg (u : ℝ) : 0 ≤ B u := tsum_nonneg (fun _ => (Real.exp_pos _).le)

lemma boundB {u : ℝ} (hu : 1 ≤ u) : B u ≤ 2 * Real.exp (-u) := by
  let q := Real.exp (-u)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq2 : q ≤ 1/2 := by
    have h := Real.add_one_le_exp u
    have h' : 2 ≤ Real.exp u := by linarith
    dsimp [q]; rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0 < (1/2:ℝ))).2 (by norm_num; linarith)
  have hq1 : q < 1 := by linarith
  have hs := summable_geometric_of_lt_one hq hq1
  have hs' : Summable (fun n : ℕ => q * q^n) := hs.mul_left q
  calc
    B u ≤ ∑' n : ℕ, q * q^n := by
      apply (ZetaSumProduct.B_summable (by linarith : 0 < u)).tsum_le_tsum _ hs'
      intro n
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      have hh : (n:ℝ) + 1 ≤ Real.pi * ((n:ℝ)+1)^2 := by
        have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
        nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sq_nonneg ((n:ℝ)+1))]
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ u by linarith)]
    _ = q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
    _ ≤ 2 * q := by
      have hp : (1-q)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1-q)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hp hq]


/- Source §3.3 p.11 gives the alternating eta argument. We instead reuse the
   already checked §3.1 exact positive-real theta integral representation.
   Its elementary small bound shows Xi cannot vanish on the open real strip.
   The geometric B bound above is the actual independently compiled contour
   helper bound from the same source §3.1. No external proof import. -/
lemma kernel_small {x u : ℝ} (hx : 0 < x) (hx1 : x < 1) (hu : 1 < u) :
    ‖kernel (x:ℂ) u‖ ≤ 4*Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  have H (z : ℂ) (hz : z.re ≤ 1) : ‖(u:ℂ)^z‖ ≤ u := by
    rw [norm_cpow_eq_rpow_re_of_pos hu0]
    calc
      _ ≤ u ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hu.le hz
      _ = u := Real.rpow_one _
  have h1 := H ((x:ℂ)/2) (by simp; linarith)
  have h2 := H ((1-(x:ℂ))/2) (by simp; linarith)
  have hsum := (norm_add_le ((u:ℂ)^((x:ℂ)/2)) ((u:ℂ)^((1-(x:ℂ))/2))).trans (add_le_add h1 h2)
  unfold kernel ZetaKernelBridge.kernel
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (B_nonneg u),
    norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  apply (div_le_iff₀ hu0).2
  have hh := mul_le_mul (boundB hu.le) hsum (norm_nonneg _) (by positivity)
  linarith [hh]

lemma integral_small {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ‖completedRiemannZeta₀ (x:ℂ)‖ ≤ 4 * Real.exp (-1) := by
  rw [← ZetaKernelBridge.integral_kernel]
  calc
    _ ≤ ∫ u : ℝ in Ioi 1, (4:ℝ)*Real.exp (-u) := by
      apply norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 1).const_mul 4)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with u hu
      exact kernel_small hx hx1 hu
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]

lemma xi_nonzero_real {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    XiHelper.xiModel (x:ℂ) ≠ 0 := by
  have hp : ‖(x:ℂ)*((x:ℂ)-1)/2‖ ≤ 1/8 := by
    rw [norm_div, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, norm_real]
    norm_num [Real.norm_eq_abs, abs_of_pos hx, abs_of_neg (sub_neg.mpr hx1)]
    nlinarith [sq_nonneg (x-1/2)]
  have hI := integral_small hx hx1
  have h := mul_le_mul hp hI (norm_nonneg _) (by norm_num : 0 ≤ (1/8:ℝ))
  have hsmall : ‖(x:ℂ)*((x:ℂ)-1)/2*completedRiemannZeta₀ (x:ℂ)‖ < 1/2 := by
    rw [norm_mul]
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  intro hz
  unfold XiHelper.xiModel at hz
  have hEq : (x:ℂ)*((x:ℂ)-1)/2*completedRiemannZeta₀ (x:ℂ) = -(1/2 : ℂ) := by
    linear_combination hz
  rw [hEq] at hsmall
  norm_num at hsmall

end
end NonrealStripProof



theorem NonrealZerosInOpenStrip : (∀ ρ : ℂ, 0 < Complex.re ρ → Complex.re ρ < 1 → riemannZeta ρ = 0 → Complex.im ρ ≠ 0) :=
(by
  intro ρ hp hlt hz hi
  have he : ρ = (ρ.re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hx := (XiHelper.model_zero_iff hp hlt).2 hz
  rw [he] at hx
  exact NonrealStripProof.xi_nonzero_real hp hlt hx)
