import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Proofs.ZetaContinuationAndFunctionalEquation

set_option maxHeartbeats 2000000

set_option maxHeartbeats 2000000
open Set MeasureTheory Complex
namespace ZetaContourGrowth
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

lemma powBound {u R : ℝ} (hu : 1 ≤ u) (hR : 2 ≤ R) (z : ℂ) (hz : z.re ≤ 4*R) :
    ‖(u:ℂ)^z‖ ≤ Real.exp (32*R^2 + u/2) := by
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu0)
  rw [Real.log_sqrt hu0.le] at hs
  have hlog2 : Real.log u ≤ 2 * Real.sqrt u := by linarith
  rw [norm_cpow_eq_rpow_re_of_pos hu0, Real.rpow_def_of_pos hu0]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right hz hlog
  have h2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 4*R)
  nlinarith [Real.sq_sqrt hu0.le, sq_nonneg (Real.sqrt u - 8*R)]

lemma kernelBound {u R : ℝ} (hu : 1 < u) (hR : 2 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ 6*R) :
    ‖kernel s u‖ ≤ (4 * Real.exp (32*R^2)) * Real.exp (-1/2*u) := by
  have hs1 : (s/2).re ≤ 4*R := by
    rw [div_ofNat_re]
    linarith [re_le_norm s]
  have hs2 : ((1-s)/2).re ≤ 4*R := by
    rw [div_ofNat_re, sub_re, one_re]
    linarith [(abs_le.mp (abs_re_le_norm s)).1]
  have hp := powBound hu.le hR _ hs1
  have hq := powBound hu.le hR _ hs2
  have hsum := (norm_add_le ((u:ℂ)^(s/2)) ((u:ℂ)^((1-s)/2))).trans (add_le_add hp hq)
  unfold kernel ZetaKernelBridge.kernel
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (B_nonneg u),
    norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < u)]
  apply le_trans (div_le_self (mul_nonneg (B_nonneg u) (norm_nonneg _)) hu.le)
  calc
    _ ≤ (2 * Real.exp (-u)) * (Real.exp (32*R^2+u/2)+Real.exp (32*R^2+u/2)) :=
      mul_le_mul (boundB hu.le) hsum (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      have H : Real.exp (-u) * Real.exp (u/2) = Real.exp (-1/2*u) := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = 4 * Real.exp (32*R^2) * (Real.exp (-u) * Real.exp (u/2)) := by ring
        _ = _ := by rw [H]

lemma Xi_zero : Xi 0 = 1/2 := by simp [Xi]

lemma kernelConj (s : ℂ) {u : ℝ} (hu : 1 < u) :
    kernel (starRingEnd ℂ s) u = starRingEnd ℂ (kernel s u) := by
  have ha : (u:ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (by linarith : 0 ≤ u)]
    exact Real.pi_pos.ne
  unfold kernel ZetaKernelBridge.kernel
  simp only [map_div₀, map_mul, map_add, map_sub, map_one, map_ofNat, conj_ofReal]
  have H (z : ℂ) : (u:ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((u:ℂ)^z) := by
    simpa only [conj_ofReal] using cpow_conj (u:ℂ) z ha
  rw [← H (s/2), ← H ((1-s)/2)]
  have htwo : starRingEnd ℂ (2:ℂ) = 2 := by exact map_ofNat (starRingEnd ℂ) 2
  rw [show starRingEnd ℂ (s/2) = starRingEnd ℂ s / 2 by rw [map_div₀, htwo],
    show starRingEnd ℂ ((1-s)/2) = (1-starRingEnd ℂ s)/2 by rw [map_div₀, map_sub, map_one, htwo]]

lemma Xi_conj (s : ℂ) : Xi (starRingEnd ℂ s) = starRingEnd ℂ (Xi s) := by
  unfold Xi
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat]
  have H : (∫ u : ℝ in Ioi 1, kernel (starRingEnd ℂ s) u) = starRingEnd ℂ (∫ u : ℝ in Ioi 1, kernel s u) := by
    rw [← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact kernelConj s hu
  rw [H]


lemma integralBound {R : ℝ} (hR : 2 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ 6*R) :
    ‖∫ u : ℝ in Ioi 1, kernel s u‖ ≤ 8 * Real.exp (32*R^2) := by
  have hi := (integrableOn_exp_mul_Ioi (a := (-1/2 : ℝ)) (by norm_num) 1).const_mul
    (4 * Real.exp (32*R^2))
  calc
    _ ≤ ∫ u : ℝ in Ioi 1, (4 * Real.exp (32*R^2)) * Real.exp (-1/2*u) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with u hu
      exact kernelBound hu hR hs
    _ = (4 * Real.exp (32*R^2)) * (-Real.exp ((-1/2:ℝ)*1) / (-1/2:ℝ)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    _ ≤ _ := by
      have h : Real.exp ((-1/2:ℝ)*1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (32*R^2)).le]

lemma Xi_growth {R : ℝ} (hR : 2 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ 6*R) :
    ‖Xi s‖ ≤ Real.exp (500*R^2) := by
  have h1 : ‖s-1‖ ≤ 7*R := by
    have h := norm_sub_le s (1:ℂ)
    simp at h
    linarith
  have h2 := integralBound hR hs
  have h3 : ‖s*(s-1)/2‖ ≤ 21*R^2 := by
    rw [norm_div, norm_mul]
    norm_num
    have h := mul_le_mul hs h1 (norm_nonneg _) (by linarith : 0 ≤ 6*R)
    linarith
  have hex : 1 ≤ Real.exp (32*R^2) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ ‖(1/2:ℂ)‖ + ‖s*(s-1)/2‖ * ‖∫ u : ℝ in Ioi 1, kernel s u‖ := by
      unfold Xi
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ 1/2 + (21*R^2)*(8*Real.exp (32*R^2)) := by
      have H := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      norm_num at H ⊢
      exact H
    _ ≤ Real.exp (468*R^2) * Real.exp (32*R^2) := by
      have hb := Real.add_one_le_exp (468*R^2)
      nlinarith [mul_le_mul_of_nonneg_right hb (Real.exp_pos (32*R^2)).le, mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hex)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end ZetaContourGrowth

/- Article ZetaContourBounds: Jensen, disk factorization, BC and Schwarz derivative estimate
using pinned Mathlib. OpenAI source inspiration Zeta/Continuation.lean, revision
25d68c071b4859f800ddbe07a3d51f37830104d2, blob 38d2ec12f07d7a31703a6b8e23204f201d5a601c,
Apache-2.0. Its Dedekind continuation and reflection design informs modular separation;
no code or proof is imported or copied. -/
open Metric Set MeromorphicOn
open scoped BigOperators

namespace EneContourJensen

theorem order_finite {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (h0 : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro hz
  exact h0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z) (analyticOrderAt_eq_top.mp hz) (mem_univ 0))

theorem zero_count {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (h0 : f 0 ≠ 0) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2*r → ‖f z‖ ≤ M) :
    ∃ zeros : Finset ℂ,
      (∀ z : ℂ, z ∈ zeros ↔ f z = 0 ∧ ‖z‖ ≤ r) ∧
      ((∑ z ∈ zeros, ENat.toNat (analyticOrderAt f z) : ℕ) : ℝ)
       ≤ Real.log (M / ‖f 0‖) / Real.log 2 := by
  classical
  let D := divisor f (closedBall 0 r)
  have hs := D.finiteSupport (isCompact_closedBall ..)
  have ha : AnalyticOnNhd ℂ f (closedBall 0 r) := hf.mono (subset_univ _)
  have heq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      D z = (ENat.toNat (analyticOrderAt f z) : ℤ) := by
    dsimp [D]
    rw [ha.divisor_apply hz, ← ENat.natCast_toNat (order_finite hf h0 z)]
    simp
  have hm (z : ℂ) : z ∈ hs.toFinset ↔ f z = 0 ∧ ‖z‖ ≤ r := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · rw [heq z hz, Int.natCast_ne_zero, ← ENat.natCast_toNat (order_finite hf h0 z)] 
      simp [order_finite hf h0 z, (hf z (mem_univ z)).analyticOrderAt_eq_zero, mem_closedBall_zero_iff.mp hz]
    · have hz' : D z = 0 := by
        by_contra hh
        exact hz (D.supportWithinDomain hh)
      simp [hz', not_le.mpr (lt_of_not_ge (by simpa [mem_closedBall_zero_iff] using hz))]
  refine ⟨hs.toFinset, hm, ?_⟩
  have h := AnalyticOnNhd.sum_divisor_le (f := f) (c := 0) (r := r) (R := 2*r)
    (by simpa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos (by positivity)]; linarith)
    hM (hf.mono (subset_univ _)) h0 (fun z hz => hb z (by have hh := mem_sphere.mp hz; rw [dist_zero_right, abs_of_pos (show 0 < 2*r by positivity)] at hh; exact hh.le))
  rw [abs_of_pos hr, show 2*r/r=2 by field_simp] at h
  change ((∑ᶠ u, D u : ℤ) : ℝ) ≤ _ at h
  rw [finsum_eq_sum _ hs] at h
  have H : ∑ z ∈ hs.toFinset, D z = ((∑ z ∈ hs.toFinset, ENat.toNat (analyticOrderAt f z) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun z hz => heq z (mem_closedBall_zero_iff.mpr ((hm z).mp hz).2)
  rw [H] at h
  exact_mod_cast h

theorem zero_free_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (zeros : Finset ℂ)
    (hzeros : ∀ z : ℂ, z ∈ zeros ↔ f z = 0 ∧ ‖z‖ ≤ 3 * R) :
    ∃ b : ℝ, 2 * R < b ∧ b < 3 * R ∧ ∀ z : ℂ, ‖z‖ = b → f z ≠ 0 := by
  classical
  let norms := zeros.image (fun z => ‖z‖)
  obtain ⟨b, hb, hbn⟩ := ((Set.Ioo_infinite (show 2*R < 3*R by linarith)).sdiff
    norms.finite_toSet).nonempty
  refine ⟨b, hb.1, hb.2, ?_⟩
  intro z hz hf
  apply hbn
  change b ∈ norms
  exact Finset.mem_image.mpr ⟨z, (hzeros z).mpr ⟨hf, by rw [hz]; exact hb.2.le⟩, hz⟩

theorem denominator_bound {R b : ℝ} {s z : ℂ} (hR : 0 < R) (hb : 2 * R < b)
    (hs : ‖s‖ ≤ R) (hz : ‖z‖ < b) :
    ‖star z / ((b : ℂ)^2 - star z * s)‖ ≤ 1 / R := by
  have hb0 : 0 < b := by linarith
  have h1 : ‖star z * s‖ ≤ b * R := by
    rw [norm_mul, norm_star]
    exact mul_le_mul hz.le hs (norm_nonneg _) hb0.le
  have h2 : b * R ≤ ‖(b : ℂ)^2 - star z * s‖ := by
    have H := norm_sub_norm_le ((b : ℂ)^2) (star z * s)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0] at H
    nlinarith
  have hp : 0 < ‖(b : ℂ)^2 - star z * s‖ :=
    (mul_pos hb0 hR).trans_le h2
  rw [norm_div, norm_star, div_le_div_iff₀ hp hR]
  nlinarith

theorem normalized_zero_count {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (h0 : f 0 = 1/2) {A R : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 6*R → ‖f z‖ ≤ Real.exp (A*R^2)) :
    ∃ zeros : Finset ℂ,
      (∀ z : ℂ, z ∈ zeros ↔ f z = 0 ∧ ‖z‖ ≤ 3*R) ∧
      ((∑ z ∈ zeros, ENat.toNat (analyticOrderAt f z) : ℕ) : ℝ)
        ≤ (A / Real.log 2 + 1) * R^2 ∧
      (∃ b : ℝ, 2*R < b ∧ b < 3*R ∧ ∀ z : ℂ, ‖z‖ = b → f z ≠ 0) := by
  have hr : 0 < 3*R := by linarith
  obtain ⟨zeros, hz, hcount⟩ :=
    zero_count hf (show f 0 ≠ 0 by rw [h0]; norm_num) hr
      (Real.one_le_exp (by positivity : 0 ≤ A*R^2))
      (fun z hz => hg z (by linarith))
  refine ⟨zeros, hz, ?_, zero_free_radius (by linarith) zeros hz⟩
  apply hcount.trans
  have hnorm : ‖f 0‖ = 1/2 := by rw [h0]; norm_num
  rw [hnorm, Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hlog, sub_neg_eq_add]
  calc
    _ = A / Real.log 2 * R^2 + 1 := by field_simp
    _ ≤ _ := by nlinarith [sq_nonneg (R-1)]

end EneContourJensen
open Metric Set Filter
open scoped Topology
namespace EneContourJensen
theorem disc_derivative {F : ℂ → ℂ} {R b M : ℝ} (hR : 0 < R)
    (hb : 2*R ≤ b) (hM : 0 < M) (hF0 : F 0 = 0)
    (hF : DifferentiableOn ℂ F (ball 0 b))
    (hRe : ∀ z ∈ ball (0 : ℂ) b, (F z).re ≤ M)
    {s : ℂ} (hs : ‖s‖ ≤ R) :
    ‖deriv F s‖ ≤ 24*M/R := by
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 3*R/2) : ‖F z‖ ≤ 6*M := by
    have hzb : z ∈ ball (0 : ℂ) b := mem_ball_zero_iff.mpr (by linarith)
    have h := Complex.borelCaratheodory_zero hM hF hRe (by linarith : 0 < b) hzb hF0
    have hd : 0 < b - ‖z‖ := by linarith
    apply h.trans
    rw [div_le_iff₀ hd]
    nlinarith
  have hs' : ‖F s‖ ≤ 6*M := hbound s (by linarith)
  have hsmall : ball s (R/2) ⊆ ball (0 : ℂ) b := by
    intro z hz
    have hzs := mem_ball.mp hz
    rw [dist_eq_norm] at hzs
    have hn : ‖z‖ ≤ ‖z-s‖ + ‖s‖ := by simpa using norm_add_le (z-s) s
    exact mem_ball_zero_iff.mpr (by linarith)
  have hm : MapsTo F (ball s (R/2)) (closedBall (F s) (12*M)) := by
    intro z hz
    have hzs := mem_ball.mp hz
    rw [dist_eq_norm] at hzs
    have hn : ‖z‖ ≤ ‖z-s‖ + ‖s‖ := by simpa using norm_add_le (z-s) s
    have hfz := hbound z (by linarith)
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (F z) (F s)]
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hF.mono hsmall) hm (by positivity)
  convert h using 1 <;> ring

theorem log_derivative_bound {g : ℂ → ℂ} {R b M : ℝ} (hR : 0 < R)
    (hb : 2*R ≤ b) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 b))
    (hnz : ∀ z ∈ ball (0 : ℂ) b, g z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) b, ‖g z‖ ≤ Real.exp M * ‖g 0‖)
    {s : ℂ} (hs : ‖s‖ ≤ R) :
    ‖logDeriv g s‖ ≤ 24*M/R := by
  have hb0 : 0 < b := by linarith
  letI := Metric.contractibleSpace_ball (x := (0 : ℂ)) hb0
  have hc : IsSimplyConnected (ball (0 : ℂ) b) := by
    change SimplyConnectedSpace (ball (0 : ℂ) b)
    infer_instance
  obtain ⟨F, hFcont, hFexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hc isOpen_ball
    hg.continuousOn (by rintro ⟨z, hz, he⟩; exact hnz z hz he)
  have hder (z : ℂ) (hz : z ∈ ball (0 : ℂ) b) :
      HasDerivAt F (logDeriv g z) z := by
    have hd := (hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcont := (hFcont z hz).continuousAt (isOpen_ball.mem_nhds hz)
    have hcomp : Complex.exp ∘ F =ᶠ[𝓝 z] g :=
      by
        filter_upwards [isOpen_ball.mem_nhds hz] with x hx
        exact hFexp hx
    have hx := HasDerivAt.of_comp_left hcont (Complex.hasDerivAt_exp (F z))
      hd.hasDerivAt (Complex.exp_ne_zero _) hcomp
    simpa [logDeriv_apply, show Complex.exp (F z) = g z from hFexp hz] using hx
  have hRe (z : ℂ) (hz : z ∈ ball (0 : ℂ) b) : ((F z - F 0)).re ≤ M := by
    have H := hbound z hz
    rw [← show Complex.exp (F z) = g z from hFexp hz,
        ← show Complex.exp (F 0) = g 0 from hFexp (mem_ball_self hb0),
        Complex.norm_exp, Complex.norm_exp, ← Real.exp_add] at H
    have := Real.exp_le_exp.mp H
    simp only [Complex.sub_re]
    linarith
  have hDF : DifferentiableOn ℂ F (ball 0 b) := fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have hdF : DifferentiableOn ℂ (fun z => F z - F 0) (ball 0 b) := hDF.sub_const _
  have h := disc_derivative hR hb hM (show F 0 - F 0 = 0 by simp) hdF hRe hs
  have hs' : s ∈ ball (0 : ℂ) b := mem_ball_zero_iff.mpr (by linarith)
  rw [((hder s hs').sub_const (F 0)).deriv] at h
  exact h

end EneContourJensen

open Metric Set Filter
open scoped BigOperators Topology

namespace EneContourJensen

noncomputable def blaschke (b : ℝ) (z s : ℂ) : ℂ :=
  (b : ℂ) * (s-z) / ((b : ℂ)^2 - star z * s)

theorem blaschke_derivative {b : ℝ} {z s : ℂ} (hb : b ≠ 0)
    (hs : s ≠ z) (hd : (b : ℂ)^2 - star z*s ≠ 0) :
    logDeriv (blaschke b z) s = 1/(s-z) + star z / ((b : ℂ)^2 - star z*s) := by
  have hbn : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hnum : (fun t : ℂ => (b : ℂ)*(t-z)) s ≠ 0 := mul_ne_zero hbn (sub_ne_zero.mpr hs)
  unfold blaschke
  rw [logDeriv_fun_div s hnum hd (by fun_prop) (by fun_prop)]
  have hn : HasDerivAt (fun t : ℂ => (b : ℂ)*(t-z)) (b : ℂ) s := by
    simpa using ((hasDerivAt_id s).sub_const z).const_mul (b : ℂ)
  have hden : HasDerivAt (fun t : ℂ => (b : ℂ)^2 - star z*t) (-star z) s := by
    simpa using (hasDerivAt_const s ((b : ℂ)^2)).fun_sub ((hasDerivAt_id s).const_mul (star z))
  rw [logDeriv_apply, logDeriv_apply, hn.deriv, hden.deriv]
  field_simp
  ring

end EneContourJensen
open Metric Set MeromorphicOn Complex

namespace EneContourJensen
theorem canonical_bounds {f h : ℂ → ℂ} {b M : ℝ}
    (D : ECanonicalDecomp f h b) (hb : 0 < b)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 b))
    (h0 : f 0 ≠ 0)
    (hnd : ∀ z ∈ sphere (0 : ℂ) b, f z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) b, ‖f z‖ ≤ M) :
    (∀ z ∈ closedBall (0 : ℂ) b, f z ≠ 0 →
      h z = (∏ᶠ i, canonicalFactor b i z ^ (divisor f (ball 0 b) i)) * f z) ∧
    ‖f 0‖ ≤ ‖h 0‖ ∧ ∀ z ∈ ball (0 : ℂ) b, ‖h z‖ ≤ M := by
  classical
  have hsd : divisor f (sphere (0 : ℂ) b) = 0 := by
    ext z
    by_cases hz : z ∈ sphere (0 : ℂ) b
    · rw [(hf.mono sphere_subset_closedBall).divisor_apply hz,
        (hf z (sphere_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr (hnd z hz)]
      simp
    · by_contra H
      exact hz ((divisor f (sphere (0 : ℂ) b)).supportWithinDomain (by simpa using H))
  have hpoint (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) b) (hnz : f z ≠ 0) :
      h z = (∏ᶠ i, canonicalFactor b i z ^ (divisor f (ball 0 b) i)) * f z := by
    have ho : meromorphicOrderAt f z = 0 := by
      rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.mpr hnz]
      simp
    rw [D.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt hz ho hb, hsd,
       (hf z hz).meromorphicTrailingCoeffAt_of_ne_zero hnz]
    simp
  refine ⟨hpoint, ?_, ?_⟩
  · rw [hpoint 0 (mem_closedBall_self hb.le) h0, norm_mul]
    let d := divisor f (ball 0 b)
    have hfinit := hf.meromorphicOn.divisor_ball_support_finite
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfinit.toFinset) _
      (fun x hx => by
        change x ∈ hfinit.toFinset
        rw [Set.Finite.mem_toFinset]
        by_contra hh
        simp only [Function.mem_support, ne_eq, not_not] at hh
        simp [hh] at hx)]
    rw [norm_prod]
    have H : 1 ≤ ∏ i ∈ hfinit.toFinset, ‖canonicalFactor b i 0 ^ (d i)‖ := by
      calc
        1 = ∏ i ∈ hfinit.toFinset, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) ?_
      intro i hi
      have hmem : i ∈ ball (0 : ℂ) b := d.supportWithinDomain ((Set.Finite.mem_toFinset _).mp hi)
      have hinz : i ≠ 0 := by
        intro hh
        subst i
        have hd : d 0 = 0 := by
          rw [(hf.mono ball_subset_closedBall).divisor_apply (mem_ball_self hb),
            (hf 0 (mem_closedBall_self hb.le)).analyticOrderAt_eq_zero.mpr h0]
          simp
        exact ((Set.Finite.mem_toFinset _).mp hi) hd
      have hni : 0 < ‖i‖ := norm_pos_iff.mpr hinz
      have Hnorm : 1 ≤ ‖canonicalFactor b i 0‖ := by
        simp [canonicalFactor_apply, norm_div, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hb, div_le_iff₀ (mul_pos hb hni)]
        rw [le_div_iff₀ (mul_pos hb hni)]
        nlinarith [mem_ball_zero_iff.mp hmem]
      have hpos : 0 ≤ d i := by
        rw [(hf.mono ball_subset_closedBall).divisor_apply hmem]
        generalize analyticOrderAt f i = n
        cases n using ENat.recTopCoe <;> simp
      rw [norm_zpow]
      exact one_le_zpow₀ Hnorm hpos
    simpa using mul_le_mul_of_nonneg_right H (norm_nonneg (f 0))
  · intro z hz
    apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (D.analyticOnNhd.differentiableOn.diffContOnCl_ball subset_rfl) _ (subset_closure hz)
    intro w hw
    rw [frontier_ball (0 : ℂ) hb.ne'] at hw
    rw [hpoint w (sphere_subset_closedBall hw) (hnd w hw), norm_mul]
    have H : ‖∏ᶠ i, canonicalFactor b i w ^ (divisor f (ball 0 b) i)‖ = 1 := by
      let d := divisor f (ball 0 b)
      have hfin := hf.meromorphicOn.divisor_ball_support_finite
      rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset) _ (fun x hx => by
        change x ∈ hfin.toFinset
        rw [Set.Finite.mem_toFinset]
        by_contra hh
        simp only [Function.mem_support, ne_eq, not_not] at hh
        simp [hh] at hx), norm_prod]
      apply Finset.prod_eq_one
      intro i hi
      rw [norm_zpow, norm_canonicalFactor_eval_circle_eq_one
        (d.supportWithinDomain ((Set.Finite.mem_toFinset _).mp hi)) hw, one_zpow]
    rw [H, one_mul]
    exact hbound w hw
end EneContourJensen

open scoped Topology BigOperators
open Metric Set Filter Complex MeromorphicOn
namespace EneContourJensen

theorem canonical_derivative {b : ℝ} {z s : ℂ} (hb : b ≠ 0)
    (hs : s ≠ z) (hd : (b : ℂ)^2 - star z*s ≠ 0) :
    logDeriv (canonicalFactor b z) s =
      -(1/(s-z) + star z / ((b : ℂ)^2 - star z*s)) := by
  have hbn : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hnum : (fun t : ℂ => (b : ℂ)*(t-z)) s ≠ 0 := mul_ne_zero hbn (sub_ne_zero.mpr hs)
  rw [canonicalFactor_def, logDeriv_fun_div s hd hnum (by fun_prop) (by fun_prop)]
  have hn : HasDerivAt (fun t : ℂ => (b : ℂ)*(t-z)) (b : ℂ) s := by
    simpa using ((hasDerivAt_id s).sub_const z).const_mul (b : ℂ)
  have hden : HasDerivAt (fun t : ℂ => (b : ℂ)^2 - star z*t) (-star z) s := by
    simpa using (hasDerivAt_const s ((b : ℂ)^2)).fun_sub ((hasDerivAt_id s).const_mul (star z))
  rw [logDeriv_apply, logDeriv_apply, hn.deriv]
  change deriv (fun t : ℂ => (b : ℂ)^2 - star z*t) s / ((b : ℂ)^2 - star z*s) -
    (b : ℂ)/((b : ℂ)*(s-z)) = _
  rw [hden.deriv]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem local_canonical_sum {f h : ℂ → ℂ} {b R M : ℝ}
    (hf : AnalyticOnNhd ℂ f univ) (h0 : f 0 ≠ 0)
    (D : ECanonicalDecomp f h b)
    (hR : 0 < R) (hb : 2*R < b)
    (hnd : ∀ z ∈ sphere (0 : ℂ) b, f z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) b, ‖f z‖ ≤ M)
    (zeros : Finset ℂ) (hzs : ∀ z, z ∈ zeros ↔ f z = 0 ∧ ‖z‖ < b)
    {s : ℂ} (hs : ‖s‖ ≤ R) (hsn : f s ≠ 0) :
    logDeriv h s = logDeriv f s -
      ∑ z ∈ zeros, (ENat.toNat (analyticOrderAt f z) : ℂ) *
        (1/(s-z) + star z/((b : ℂ)^2-star z*s)) := by
  classical
  have hb0 : 0 < b := by linarith
  let d := divisor f (ball 0 b)
  have hmem (z : ℂ) : z ∈ zeros ↔ z ∈ d.support := by
    rw [hzs, Function.mem_support]
    by_cases hz : z ∈ ball (0 : ℂ) b
    · have he : d z = (ENat.toNat (analyticOrderAt f z) : ℤ) := by
        dsimp [d]
        rw [(hf.mono (subset_univ _)).divisor_apply hz,
          ← ENat.natCast_toNat (order_finite hf h0 z)]
        simp
      rw [he, Int.natCast_ne_zero]
      simp [order_finite hf h0 z, (hf z (mem_univ z)).analyticOrderAt_eq_zero,
        mem_ball_zero_iff.mp hz]
    · have hd : d z = 0 := by
        by_contra H
        exact hz (d.supportWithinDomain H)
      simp [hd, (not_lt.mp (by simpa [mem_ball_zero_iff] using hz))]
  have hsball : s ∈ ball (0 : ℂ) b := mem_ball_zero_iff.mpr (by linarith)
  have hpoint := (canonical_bounds D hb0 (hf.mono (subset_univ _)) h0 hnd hbound).1
  let P : ℂ → ℂ := fun t => ∏ z ∈ zeros, canonicalFactor b z t ^ (d z)
  have hlocal : h =ᶠ[𝓝 s] (fun t => P t * f t) := by
    have hnon : ∀ᶠ t in 𝓝 s, f t ≠ 0 :=
      (hf s (mem_univ s)).continuousAt.eventually_ne hsn
    filter_upwards [isOpen_ball.mem_nhds hsball, hnon] with t ht htn
    rw [hpoint t (ball_subset_closedBall ht) htn]
    congr 1
    rw [finprod_eq_prod_of_mulSupport_subset (s := zeros) _ (fun z hz => by
      change z ∈ zeros
      rw [hmem]
      by_contra H
      simp only [Function.mem_support, ne_eq, not_not] at H
      simp [d, H] at hz)]
  have hzi (z : ℂ) (hz : z ∈ zeros) : s ≠ z := by
    intro h; subst z
    exact hsn ((hzs s).mp hz).1
  have hzb (z : ℂ) (hz : z ∈ zeros) : z ∈ ball (0 : ℂ) b :=
    mem_ball_zero_iff.mpr ((hzs z).mp hz).2
  have hden (z : ℂ) (hz : z ∈ zeros) : (b : ℂ)^2 - star z*s ≠ 0 := by
    have H := norm_sub_norm_le ((b:ℂ)^2) (star z*s)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0, norm_mul, norm_star] at H
    intro h
    rw [h,norm_zero] at H
    have h1 := mul_le_mul (mem_ball_zero_iff.mp (hzb z hz)).le hs (norm_nonneg _) hb0.le
    nlinarith
  have hcanD (z : ℂ) (hz : z ∈ zeros) : DifferentiableAt ℂ (canonicalFactor b z) s :=
    (analyticOnNhd_canonicalFactor b z s (hzi z hz)).differentiableAt
  have hcanN (z : ℂ) (hz : z ∈ zeros) : canonicalFactor b z s ≠ 0 :=
    canonicalFactor_ne_zero (hzb z hz) (ball_subset_closedBall hsball) (hzi z hz)
  have hpN : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun z hz => zpow_ne_zero _ (hcanN z hz))
  have hpD : DifferentiableAt ℂ P s := by
    unfold P
    exact DifferentiableAt.fun_finsetProd (fun z hz => (hcanD z hz).zpow (Or.inl (hcanN z hz)))
  have hl := (logDeriv_congr_nhds hlocal).eq_of_nhds
  rw [hl, logDeriv_fun_mul s hpN hsn hpD (hf s (mem_univ s)).differentiableAt]
  have H := logDeriv_fun_prod (s := zeros) (f := fun z t => canonicalFactor b z t ^ (d z))
      (fun z hz => zpow_ne_zero _ (hcanN z hz))
      (fun z hz => (hcanD z hz).zpow (Or.inl (hcanN z hz)))
  change logDeriv P s = _ at H
  rw [H]
  have HH : ∑ i ∈ zeros, logDeriv (fun t => canonicalFactor b i t ^ d i) s =
    - ∑ z ∈ zeros, (ENat.toNat (analyticOrderAt f z) : ℂ) *
        (1/(s-z) + star z/((b : ℂ)^2-star z*s)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [logDeriv_fun_zpow (hcanD z hz), canonical_derivative hb0.ne' (hzi z hz) (hden z hz)]
    have he : d z = (ENat.toNat (analyticOrderAt f z) : ℤ) := by
      dsimp [d]
      rw [(hf.mono (subset_univ _)).divisor_apply (hzb z hz),
        ← ENat.natCast_toNat (order_finite hf h0 z)]
      simp
    rw [he]
    push_cast
    ring
  rw [HH]
  ring

end EneContourJensen

namespace EneContourJensen
set_option maxHeartbeats 1000000 in
theorem entire_local_bounds {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (h0 : f 0 = 1/2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∀ s : ℂ, ‖s‖ ≤ 6*R → ‖f s‖ ≤ Real.exp (A*R^2)) →
      ∃ zeros : Finset ℂ,
      (∀ z : ℂ, z ∈ zeros ↔ f z = 0 ∧ ‖z‖ ≤ 3*R) ∧
      ((∑ z ∈ zeros, ENat.toNat (analyticOrderAt f z) : ℕ) : ℝ) ≤ C*R^2 ∧
      (∃ b : ℝ, 2*R < b ∧ b < 3*R ∧ ∀ z : ℂ, ‖z‖ = b → f z ≠ 0) ∧
      (∀ b : ℝ, 2*R < b → b < 3*R →
        (∀ z : ℂ, ‖z‖ = b → f z ≠ 0) →
        ∀ s : ℂ, ‖s‖ ≤ R → f s ≠ 0 →
        ‖logDeriv f s - ∑ z ∈ zeros.filter (fun z => ‖z‖ < b),
          (ENat.toNat (analyticOrderAt f z) : ℂ)/(s-z)‖ ≤ C*R) := by
  classical
  let K := A / Real.log 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let C := 24*(A+1)+K
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC, ?_⟩
  intro R hR hg
  have hR0 : 0 < R := by linarith
  have h00 : f 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨zeros,hzs,hcnt,hgood⟩ := normalized_zero_count hf h0 hA hR hg
  refine ⟨zeros,hzs, hcnt.trans ?_,hgood,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
    dsimp [C]; linarith
  intro b hb hb' hbn s hs hsn
  have hb0 : 0 < b := by linarith
  have hclosed : AnalyticOnNhd ℂ f (closedBall 0 b) := hf.mono (subset_univ _)
  obtain ⟨h,D⟩ := hclosed.meromorphicOn.exists_ecanonicalDecomp
    (fun z => by rw [(hf z (mem_univ _)).meromorphicOrderAt_eq]; simpa using order_finite hf h00 z)
  have hbd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) b) : ‖f z‖ ≤ Real.exp (A*R^2) := by
    apply hg
    have hh := mem_sphere.mp hz
    rw [dist_zero_right] at hh
    linarith
  have hnd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) b) : f z ≠ 0 := by
    apply hbn
    simpa [mem_sphere, dist_zero_right] using hz
  obtain ⟨_,hcenter,hmax⟩ := canonical_bounds D hb0 hclosed h00 hnd hbd
  have hcenter' : 1/2 ≤ ‖h 0‖ := by rw [h0] at hcenter; simpa using hcenter
  have hratio (z : ℂ) (hz : z ∈ ball (0 : ℂ) b) :
      ‖h z‖ ≤ Real.exp ((A+1)*R^2)*‖h 0‖ := by
    apply (hmax z hz).trans
    have hh2 : 2 ≤ Real.exp (R^2) := by linarith [Real.add_one_le_exp (R^2), sq_nonneg (R-1)]
    rw [show (A+1)*R^2 = A*R^2 + R^2 by ring, Real.exp_add, mul_assoc]
    have hh3 : 1 ≤ Real.exp (R^2)*‖h 0‖ := by
      nlinarith [mul_le_mul hh2 hcenter' (by norm_num : (0:ℝ) ≤ 1/2)
        (Real.exp_nonneg (R^2))]
    simpa using mul_le_mul_of_nonneg_left hh3 (Real.exp_nonneg (A*R^2))
  have hlog := log_derivative_bound (g := h) hR0 hb.le
    (show 0 < (A+1)*R^2 by positivity)
    (D.analyticOnNhd.differentiableOn.mono ball_subset_closedBall)
    (fun z hz => D.ne_zero z (ball_subset_closedBall hz)) hratio hs
  let inside := zeros.filter (fun z => ‖z‖ < b)
  have hi (z : ℂ) : z ∈ inside ↔ f z = 0 ∧ ‖z‖ < b := by
    dsimp [inside]
    rw [Finset.mem_filter,hzs]
    constructor
    · tauto
    · intro hz
      exact ⟨⟨hz.1, by linarith [hz.2]⟩,hz.2⟩
  have hsum := local_canonical_sum hf h00 D hR0 hb hnd hbd inside hi hs hsn
  let m := fun z : ℂ => ENat.toNat (analyticOrderAt f z)
  have heq : logDeriv f s - (∑ z ∈ inside, (m z : ℂ)/(s-z)) =
      logDeriv h s + ∑ z ∈ inside, (m z : ℂ)*(star z/((b : ℂ)^2-star z*s)) := by
    change logDeriv h s = logDeriv f s -
      ∑ z ∈ inside, (m z : ℂ)*(1/(s-z)+star z/((b : ℂ)^2-star z*s)) at hsum
    -- expand pointwise multiplication over the addition before cancelling
    simp only [mul_add] at hsum
    rw [Finset.sum_add_distrib] at hsum
    rw [hsum]
    simp only [div_eq_mul_inv, one_mul] 
    ring
  have hcnt2 : ((∑ z ∈ inside, m z : ℕ) : ℝ) ≤ K*R^2 := by
    apply le_trans _ hcnt
    exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hcorr : ‖∑ z ∈ inside, (m z : ℂ)*(star z/((b : ℂ)^2-star z*s))‖ ≤ K*R := by
    calc
      _ ≤ ∑ z ∈ inside, ‖(m z : ℂ)*(star z/((b : ℂ)^2-star z*s))‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ inside, (m z : ℝ)*(1/R) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (denominator_bound hR0 hb hs ((hi z).mp hz).2) (Nat.cast_nonneg _)
      _ = ((∑ z ∈ inside, m z : ℕ) : ℝ)*(1/R) := by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ K*R := by
        have := mul_le_mul_of_nonneg_right hcnt2 (by positivity : 0 ≤ 1/R)
        convert this using 1 <;> field_simp
  change ‖logDeriv f s - ∑ z ∈ inside, (m z : ℂ)/(s-z)‖ ≤ C*R
  rw [heq]
  have hlog' : ‖logDeriv h s‖ ≤ 24*(A+1)*R := by
    convert hlog using 1 <;> field_simp
  dsimp [C]
  calc
    _ ≤ ‖logDeriv h s‖ + ‖∑ z ∈ inside, (m z : ℂ)*(star z/((b : ℂ)^2-star z*s))‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith

end EneContourJensen

open Set MeasureTheory Complex
open scoped ENNReal BigOperators
namespace ContourHelper
theorem avoid_finite (Z : Finset ℂ) (T d : ℝ) (hd : 0 < d)
    (hs : (Z.card : ℝ) * (2*d) < 1) :
    ∃ h ∈ Icc T (T+1), ∀ z ∈ Z, d ≤ |h - z.im| := by
  classical
  let bad := ⋃ z ∈ Z, Ioo (z.im-d) (z.im+d)
  have hb : volume bad ≤ ENNReal.ofReal ((Z.card : ℝ)*(2*d)) := by
    apply (measure_biUnion_finset_le Z (fun z => Ioo (z.im-d) (z.im+d))).trans
    simp only [Real.volume_Ioo, add_sub_sub_cancel, Finset.sum_const, nsmul_eq_mul]
    rw [← two_mul d, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  have hlt : volume bad < volume (Icc T (T+1)) := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hs)
  have hns : ¬ Icc T (T+1) ⊆ bad := fun h => (not_le_of_gt hlt) (measure_mono h)
  obtain ⟨h,hh,hnot⟩ := Set.not_subset.mp hns
  refine ⟨h,hh,?_⟩
  intro z hz
  by_contra! hdist
  apply hnot
  exact mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hz,by
    have := abs_lt.mp hdist
    constructor <;> linarith⟩⟩
theorem vertical_dist (s z : ℂ) (hs : s.re = -(1/2 : ℝ)) (hz : 0 ≤ z.re) :
    (1/2 : ℝ) ≤ ‖s-z‖ := by
  have h := Complex.abs_re_le_norm (s-z)
  rw [Complex.sub_re, hs] at h
  rw [abs_of_nonpos (by linarith)] at h
  linarith
theorem horizontal_dist (f : ℂ → ℂ) (T h : ℝ) (d : ℝ)
    (sym : ∀ z, f (1-z) = f z)
    (good : ∀ z, f z = 0 → |z.im| ≤ 6*T → d ≤ |h-z.im|)
    (s z : ℂ) (hz : f z = 0) (hzbound : ‖z‖ ≤ 6*T)
    (hs : s.im=h ∨ s.im= -h) : d ≤ ‖s-z‖ := by
  have hb := (Complex.abs_im_le_norm z).trans hzbound
  have hnorm := Complex.abs_im_le_norm (s-z)
  rw [Complex.sub_im] at hnorm
  rcases hs with he | he
  · rw [he] at hnorm
    exact (good z hz hb).trans hnorm
  · have hflip := good (1-z) ((sym z).trans hz) (by simpa using hb)
    rw [he] at hnorm
    have heq : |-h-z.im| = |h-(1-z).im| := by
      simp only [sub_im, one_im, zero_sub]
      rw [← abs_neg]
      congr 1
      ring
    rw [heq] at hnorm
    exact hflip.trans hnorm
theorem log_bound (f : ℂ → ℂ) (m : ℂ → ℕ) (Z : Finset ℂ) (s : ℂ)
    (A d M : ℝ) (hd : 0 < d)
    (happrox : ‖logDeriv f s - ∑ z ∈ Z, (m z : ℂ)/(s-z)‖ ≤ A)
    (hm : ((∑ z ∈ Z, m z : ℕ) : ℝ) ≤ M)
    (hdist : ∀ z ∈ Z, d ≤ ‖s-z‖) :
    ‖logDeriv f s‖ ≤ A + M/d := by
  have hb : ‖∑ z ∈ Z, (m z : ℂ)/(s-z)‖ ≤ M/d := by
    calc
      _ ≤ ∑ z ∈ Z, ‖(m z : ℂ)/(s-z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, (m z : ℝ)/d := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (hdist z hz)
      _ = ((∑ z ∈ Z, m z : ℕ) : ℝ)/d := by rw [← Finset.sum_div, Nat.cast_sum]
      _ ≤ M/d := div_le_div_of_nonneg_right hm hd.le
  calc
    _ = ‖(logDeriv f s - ∑ z ∈ Z, (m z : ℂ)/(s-z)) + ∑ z ∈ Z, (m z : ℂ)/(s-z)‖ := by rw [sub_add_cancel]
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := add_le_add happrox hb

theorem good_height (f : ℂ → ℂ) (C : ℝ) (hC : 0 < C)
    (strip : ∀ z, f z = 0 → 0 ≤ z.re ∧ z.re ≤ 1)
    (count : ∀ R : ℝ, 2 ≤ R → ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ f z = 0 ∧ ‖z‖ ≤ 3*R) ∧ (Z.card : ℝ) ≤ C*R^2) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ h : ℝ,
      h ∈ Icc T (T+1) ∧ ∀ z : ℂ, f z = 0 → |z.im| ≤ 6*T →
        (T^3)⁻¹ ≤ |h-z.im| := by
  refine ⟨max 2 (18*C+1), le_max_left _ _, ?_⟩
  intro T hT
  have h2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hpos : 0 < T := by linarith
  have hlarge : 18*C+1 ≤ T := (le_max_right _ _).trans hT
  obtain ⟨Z,hZ,hcard⟩ := count (3*T) (by linarith)
  have hmul : (Z.card : ℝ)*(2*(T^3)⁻¹) < 1 := by
    calc
      _ ≤ C*(3*T)^2*(2*(T^3)⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 18*C/T := by field_simp; ring
      _ < 1 := (div_lt_iff₀ hpos).2 (by linarith)
  obtain ⟨h,hm,havoid⟩ := avoid_finite Z T ((T^3)⁻¹) (by positivity) hmul
  refine ⟨h,hm,?_⟩
  intro z hz hzIm
  apply havoid z ((hZ z).2 ⟨hz,?_⟩)
  have hb := Complex.norm_le_abs_re_add_abs_im z
  obtain ⟨hlo,hhi⟩ := strip z hz
  rw [abs_of_nonneg hlo] at hb
  linarith

end ContourHelper

open Complex Filter Set
open scoped Topology
namespace ZetaContourGamma

theorem gamma_analytic {s : ℂ} (hg : Gammaℝ s ≠ 0) : AnalyticAt ℂ Gammaℝ s := by
  have ha := differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd
    (isOpen_univ : IsOpen (Set.univ : Set ℂ)) s (mem_univ _)
  have hin := ha.inv (inv_ne_zero hg)
  have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by ext z; simp
  rw [he] at hin
  exact hin

theorem model_product {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hg : Gammaℝ s ≠ 0) :
    XiHelper.xiModel s = s * (s-1)/2 * Gammaℝ s * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, XiHelper.xiModel]
  field_simp [hg, h0, sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  <;> ring

theorem zeta_nonzero {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hg : Gammaℝ s ≠ 0) (hx : XiHelper.xiModel s ≠ 0) :
    riemannZeta s ≠ 0 := by
  intro hz
  apply hx
  rw [model_product h0 h1 hg, hz, mul_zero]

theorem horizontal_safe {s : ℂ} (hi : s.im ≠ 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ Gammaℝ s ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst s; simp at hi
  · intro h; subst s; simp at hi
  · rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    apply hi
    rw [hn]
    simp

theorem left_safe {s : ℂ} (hr : s.re = -(1/2 : ℝ)) :
    s ≠ 0 ∧ s ≠ 1 ∧ Gammaℝ s ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst s; norm_num at hr
  · intro h; subst s; norm_num at hr
  · rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    rw [hn] at hr
    simp at hr
    have h : (n : ℝ) = 1/4 := by linarith
    have hn' : n = 0 := by
      by_contra! hn'
      have hh : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
      linarith
    simp [hn'] at h

theorem model_logDeriv {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hg : Gammaℝ s ≠ 0) (hx : XiHelper.xiModel s ≠ 0) :
    logDeriv XiHelper.xiModel s =
      1/s + 1/(s-1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hz := zeta_nonzero h0 h1 hg hx
  have hgd := (gamma_analytic hg).differentiableAt
  have hzd := (analyticOn_riemannZeta s h1).differentiableAt
  have hg' : ∀ᶠ z in 𝓝 s, Gammaℝ z ≠ 0 := hgd.continuousAt.eventually_ne hg
  have he : XiHelper.xiModel =ᶠ[𝓝 s] (fun z => (z * (z-1)/2 * Gammaℝ z) * riemannZeta z) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1, hg'] with z hz₀ hz₁ hzG
    exact model_product hz₀ hz₁ hzG
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_fun_mul (f := fun z : ℂ => z * (z-1)/2 * Gammaℝ z) (g := riemannZeta) s
    (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero) hg) hz
    (by fun_prop) hzd]
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z-1)/2) (g := Gammaℝ) s (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero) hg
    (by fun_prop) hgd]
  rw [show (fun z : ℂ => z * (z-1)/2) = fun z => (z * (z-1)) * (2:ℂ)⁻¹ by ext z; ring]
  rw [logDeriv_mul_const _ _ (inv_ne_zero two_ne_zero), logDeriv_fun_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z-1) s h0
    (sub_ne_zero.mpr h1) (by fun_prop) (by fun_prop)]
  simp [logDeriv_apply]

theorem gamma_logDeriv {s : ℂ} (hg : Gammaℝ s ≠ 0) :
    logDeriv Gammaℝ s = -(Complex.log (Real.pi : ℂ))/2 + digamma (s/2)/2 := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : ∀ m : ℕ, s/2 ≠ -(m : ℂ) := by
    intro m hm
    apply hg
    rw [Gammaℝ_eq_zero_iff]
    refine ⟨m, ?_⟩
    linear_combination 2*hm
  have hdir : HasDerivAt (fun z : ℂ => z/2) (1/2) s := (hasDerivAt_id' s).div_const 2
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ)^(-z/2)) s := (show DifferentiableAt ℂ (fun z : ℂ => -z/2) s by fun_prop).const_cpow (Or.inl hp)
  have hgz : Complex.Gamma (s/2) ≠ 0 := Gamma_ne_zero hn
  rw [show Gammaℝ = (fun z : ℂ => (Real.pi : ℂ)^(-z/2) * Complex.Gamma (z/2)) by ext z; exact Gammaℝ_def z,
    logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ)^(-z/2)) (g := fun z : ℂ => Complex.Gamma (z/2))
       s (cpow_ne_zero_iff.mpr (Or.inl hp)) hgz hpow (by fun_prop),
    hdir.logDeriv_Gamma hn]
  rw [logDeriv_apply, Complex.deriv_const_cpow (by fun_prop)]
  have hd : deriv (fun z : ℂ => -z/2) s = -(1/2) := by
    convert ((hasDerivAt_id' s).neg.div_const 2).deriv using 1 <;> ring
  rw [hd]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl hp)]
  <;> ring
theorem norm_gamma_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      norm_cpow_eq_rpow_re_of_pos hx']
  simp
end ZetaContourGamma

set_option maxHeartbeats 2000000
open Complex Set
namespace ZetaGammaBounds

theorem norm_gamma_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  open MeasureTheory in
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem gamma_upper (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ K := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    intro x hx
    exact (Real.hasDerivAt_Gamma_of_pos (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz hz'
  exact (norm_gamma_le (ha.trans_le hz)).trans ((le_abs_self _).trans ((hK z.re ⟨hz,hz'⟩).trans (le_max_right _ _)))

lemma shift_bound (z : ℂ) (hz : 1 ≤ |z.im|) (n : ℕ) :
    ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z+n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 ≤ ‖z + (n:ℂ)‖ := by
      apply hz.trans
      simpa using abs_im_le_norm (z+(n:ℂ))
    simpa only [Nat.cast_succ, add_assoc] using ih.trans (norm_Gamma_le_norm_Gamma_add_one h)

theorem gamma_upper_nonreal (a b : ℝ) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
        1 ≤ |z.im| → ‖Complex.Gamma z‖ ≤ K := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have hp : 0 < a + (n:ℝ) := by linarith
  obtain ⟨K, hK, hbound⟩ := gamma_upper (a+n) (b+n) hp (by linarith)
  refine ⟨K,hK,?_⟩
  intro z hz hz' hi
  apply (shift_bound z hi n).trans
  apply hbound <;> simp <;> linarith

lemma sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  unfold Complex.sin
  rw [norm_div, norm_mul, norm_I]
  norm_num
  have h := norm_sub_le (Complex.exp (-z*I)) (Complex.exp (z*I))
  rw [norm_exp_mul_I, norm_exp_mul_I, neg_im, neg_neg] at h
  have h1 := Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs z.im)
  rw [neg_mul] at h
  linarith

lemma gamma_ne_of_im {z : ℂ} (hi : 1 ≤ |z.im|) : Complex.Gamma z ≠ 0 := by
  apply Gamma_ne_zero
  intro n h
  rw [h] at hi
  norm_num at hi

theorem gamma_lower (a b : ℝ) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      1 ≤ |z.im| → K⁻¹ * Real.exp (-Real.pi * |z.im|) ≤ ‖Complex.Gamma z‖ := by
  obtain ⟨M,hM,hupper⟩ := gamma_upper_nonreal (1-b) (1-a) (by linarith)
  refine ⟨M / Real.pi, div_pos hM Real.pi_pos, ?_⟩
  intro z hz hz' hi
  have hi' : 1 ≤ |(1-z).im| := by simpa using hi
  have hU := hupper (1-z) (by simp; linarith) (by simp; linarith) hi'
  have hne : Complex.sin ((Real.pi:ℂ)*z) ≠ 0 := by
    intro h
    have hh := Gamma_mul_Gamma_one_sub z
    rw [h, div_zero, mul_eq_zero] at hh
    exact hh.elim (gamma_ne_of_im hi) (gamma_ne_of_im hi')
  have hEq := congrArg norm (Gamma_mul_Gamma_one_sub z)
  rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hEq
  have hp := norm_pos_iff.mpr hne
  have hs := sin_bound ((Real.pi:ℂ)*z)
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos] at hs
  have hb : Real.pi ≤ ‖Complex.Gamma z‖ * M * Real.exp (Real.pi * |z.im|) := by
    have h := (eq_div_iff hp.ne').mp hEq
    calc
      Real.pi = ‖Complex.Gamma z‖ * ‖Complex.Gamma (1-z)‖ * ‖Complex.sin ((Real.pi:ℂ)*z)‖ := h.symm
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hU (norm_nonneg _)) hs (norm_nonneg _) (by positivity)
  rw [inv_div, show -Real.pi * |z.im| = -(Real.pi * |z.im|) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  apply (div_le_iff₀ hM).2
  nlinarith only [hb]
theorem gamma_lower_exp (a b : ℝ) (hab : a ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      1 ≤ |z.im| → Real.exp (-L * (1+|z.im|)) ≤ ‖Complex.Gamma z‖ := by
  obtain ⟨K,hK,hb⟩ := gamma_lower a b hab
  refine ⟨Real.pi + |Real.log K|, by positivity, ?_⟩
  intro z hz hz' hi
  apply le_trans _ (hb z hz hz' hi)
  rw [show K⁻¹ = Real.exp (-Real.log K) by rw [Real.exp_neg, Real.exp_log hK], ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos, le_abs_self (Real.log K), abs_nonneg (Real.log K),
    mul_nonneg (abs_nonneg (Real.log K)) (abs_nonneg z.im)]
end ZetaGammaBounds

open Complex Set Metric
/- Zeta contour source: replace direct Complex.Gamma product differentiation estimate
by a zero-free disk logarithm derivative estimate using explicit Complex.Gamma
norm bounds. Only pinned Mathlib and prior independently compiled local
EneContourJensen.log_derivative_bound. Author-cited OpenAI Zeta/Continuation.lean
at revision 25d68c071b4859f800ddbe07a3d51f37830104d2, blob
38d2ec12f07d7a31703a6b8e23204f201d5a601c, Apache-2.0, consulted for
modular separation of analytic continuation and zero/derivative bounds.
No OpenAI proof imported or assumed. -/
namespace ZetaContourGamma
theorem digamma_pos_strip_of_gamma_bounds {a d U L : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hu : ∀ w : ℂ, a/2 ≤ w.re → w.re ≤ d+a/2 → ‖Complex.Gamma w‖ ≤ U)
    (hl : ∀ z : ℂ, a ≤ z.re → z.re ≤ d → 1 ≤ |z.im| →
      Real.exp (-L*(1+|z.im|)) ≤ ‖Complex.Gamma z‖)
    {z : ℂ} (hz₁ : a ≤ z.re) (hz₂ : z.re ≤ d) (hzi : 1 ≤ |z.im|) :
    ‖digamma z‖ ≤ (96*(U+L+1)/a)*(1+|z.im|) := by
  let M : ℝ := (U+L+1)*(1+|z.im|)
  have hM : 0 < M := by dsimp [M]; positivity
  have hre (w : ℂ) (hw : w ∈ ball (0:ℂ) (a/2)) :
      a/2 ≤ (z+w).re ∧ (z+w).re ≤ d+a/2 := by
    have hn := mem_ball_zero_iff.mp hw
    have h1 := abs_re_le_norm w
    have h2 := abs_le.mp (h1.trans hn.le)
    simp only [add_re]
    constructor <;> linarith
  have hnonneg (w : ℂ) (hw : w ∈ ball (0:ℂ) (a/2)) :
      ∀ m : ℕ, z+w ≠ -(m : ℂ) := by
    intro m hm
    have hh := (hre w hw).1
    rw [hm, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gamma (z+w)) (ball 0 (a/2)) := by
    intro w hw
    exact ((differentiableAt_Gamma _ (hnonneg w hw)).comp w (by fun_prop)).differentiableWithinAt
  have hn : ∀ w ∈ ball (0:ℂ) (a/2), Complex.Gamma (z+w) ≠ 0 := by
    intro w hw
    exact Gamma_ne_zero (hnonneg w hw)
  have he : ∀ w ∈ ball (0:ℂ) (a/2), ‖Complex.Gamma (z+w)‖ ≤ Real.exp M * ‖Complex.Gamma (z+0)‖ := by
    intro w hw
    have h1 := hu (z+w) (hre w hw).1 (hre w hw).2
    have h2 := hl z hz₁ hz₂ hzi
    rw [add_zero]
    calc
      _ ≤ U := h1
      _ ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
      _ ≤ Real.exp (M+(-L*(1+|z.im|))) := by
        apply Real.exp_le_exp.mpr
        dsimp [M]
        nlinarith [abs_nonneg z.im]
      _ = Real.exp M * Real.exp (-L*(1+|z.im|)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg M)
  have h := EneContourJensen.log_derivative_bound (R := a/4) (b := a/2) (M := M)
    (g := fun w => Complex.Gamma (z+w)) (by positivity) (by linarith) hM hd hn he (s := 0) (by simpa using (show 0 ≤ a/4 by positivity))
  have hdir : HasDerivAt (fun w : ℂ => z+w) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_add z
  have hne : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    simpa using hnonneg 0 (mem_ball_self (by positivity))
  rw [hdir.logDeriv_Gamma (by simpa using hne), add_zero, one_mul] at h
  dsimp [M] at h
  convert h using 1 <;> field_simp <;> ring
end ZetaContourGamma

open Complex Set Filter
open scoped Topology BigOperators
namespace ContourDigammaShift
def PositiveBound : Prop := ∀ a b : ℝ, 0 < a → a ≤ b →
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
    ‖digamma z‖ ≤ C*(1+|z.im|)
theorem reciprocal_im_le_one {z : ℂ} (hi : 1 ≤ |z.im|) : ‖z⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have h := hi.trans (Complex.abs_im_le_norm z)
  exact inv_le_one₀ (by positivity) |>.mpr h
theorem shift_bound (H : PositiveBound) (a b : ℝ) (hab : a ≤ b) :
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
    ‖digamma z‖ ≤ C*(1+|z.im|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  obtain ⟨C,hC,hbound⟩ := H (a+n) (b+n) (by linarith) (by linarith)
  refine ⟨C+n,by positivity,?_⟩
  intro z hz hi
  have hshift := hbound (z+n) (by simp; exact hz) (by simpa using hi)
  have hnp : ∀ m : ℕ, z ≠ -(m:ℂ) := by
    intro m hm
    rw [hm] at hi
    norm_num at hi
  have he := digamma_apply_add_nat hnp n
  have hr : digamma z = digamma (z+n) - ∑ k ∈ Finset.range n, (z+k)⁻¹ := by rw [he, add_sub_cancel_right]
  have ht : ‖∑ k ∈ Finset.range n, (z+k)⁻¹‖ ≤ n := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖(z+k)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun k hk => reciprocal_im_le_one (by simpa using hi))
      _ = n := by simp
  rw [hr]
  calc
    _ ≤ ‖digamma (z+n)‖ + ‖∑ k ∈ Finset.range n, (z+k)⁻¹‖ := norm_sub_le _ _
    _ ≤ C*(1+|z.im|)+n := by simpa using add_le_add hshift ht
    _ ≤ (C+n)*(1+|z.im|) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (abs_nonneg z.im)]
theorem digamma_continuous {z : ℂ} (hn : ∀ n : ℕ, z ≠ -(n:ℂ)) :
  ContinuousAt digamma z := by
  have hne := Gamma_ne_zero hn
  have ha := differentiable_one_div_Gamma.differentiableOn.analyticOnNhd
    (isOpen_univ : IsOpen (univ : Set ℂ)) z (mem_univ _)
  have hh := ha.inv (inv_ne_zero hne)
  have he : (fun w : ℂ => (Complex.Gamma w)⁻¹)⁻¹ = Complex.Gamma := by ext w; simp
  rw [he] at hh
  rw [digamma_def]
  exact hh.deriv.continuousAt.div hh.continuousAt hne
theorem compact_left : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = -(1/4 : ℝ) →
  |z.im| ≤ 1 → ‖digamma z‖ ≤ C := by
  let line : ℝ → ℂ := fun t => (-(1/4 : ℝ) : ℂ) + (t : ℂ)*I
  have hline : Continuous line := by unfold line; fun_prop
  have hc : Continuous (fun t => ‖digamma (line t)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hnp : ∀ n : ℕ, line t ≠ -(n:ℂ) := by
      intro n hn
      have hr := congrArg Complex.re hn
      simp [line] at hr
      have he : (n:ℝ) = 1/4 := by linarith
      have hn' : n = 0 := by
        by_contra! hh
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
        linarith
      simp [hn'] at he
    exact ((digamma_continuous hnp).comp hline.continuousAt).norm
  have hcpt : IsCompact (Icc (-1:ℝ) 1) := isCompact_Icc
  obtain ⟨B,hB⟩ := hcpt.bddAbove_image (f:=fun t => ‖digamma (line t)‖) hc.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz hi
  have he : line z.im = z := by apply Complex.ext <;> simp [line,hz]
  exact (hB ⟨z.im,abs_le.mp hi,by change ‖digamma (line z.im)‖ = ‖digamma z‖; rw [he]⟩).trans (le_max_right _ _)
theorem left_bound (H : PositiveBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = -(1/4 : ℝ) →
      ‖digamma z‖ ≤ C*(1+|z.im|) := by
  obtain ⟨A,hA,hbig⟩ := shift_bound H (-1/4) (-1/4) le_rfl
  obtain ⟨B,hB,hsmall⟩ := compact_left
  refine ⟨A+B,by positivity,?_⟩
  intro z hz
  by_cases h : 1 ≤ |z.im|
  · exact (hbig z (by rw [hz]; constructor <;> norm_num) h).trans (by gcongr; linarith)
  · exact (hsmall z hz (le_of_lt (lt_of_not_ge h))).trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ A+B) (abs_nonneg z.im)])
end ContourDigammaShift
namespace ContourDigammaShift
theorem zeta_bound {s : ℂ} {d : ℝ} (hd : 0 < d)
    (h0 : s ≠ 0) (h1 : s ≠ 1) (hg : Gammaℝ s ≠ 0) (hx : XiHelper.xiModel s ≠ 0)
    (hs : d ≤ ‖s‖) (hs1 : d ≤ ‖s-1‖) :
    ‖logDeriv riemannZeta s‖ ≤ ‖logDeriv XiHelper.xiModel s‖ +
      2/d + ‖Complex.log (Real.pi : ℂ)‖/2 + ‖digamma (s/2)‖/2 := by
  have he := ZetaContourGamma.model_logDeriv h0 h1 hg hx
  rw [ZetaContourGamma.gamma_logDeriv hg] at he
  have hEq : logDeriv riemannZeta s = logDeriv XiHelper.xiModel s -
      1/s - 1/(s-1) + Complex.log (Real.pi : ℂ)/2 - digamma (s/2)/2 := by linear_combination -he
  rw [hEq]
  have hrec : ‖1/s‖ ≤ 1/d := by rw [norm_div,norm_one]; exact div_le_div_of_nonneg_left zero_le_one hd hs
  have hrec1 : ‖1/(s-1)‖ ≤ 1/d := by rw [norm_div,norm_one]; exact div_le_div_of_nonneg_left zero_le_one hd hs1
  have hnorm := norm_sub_le (logDeriv XiHelper.xiModel s) (1/s)
  have hnorm2 := norm_sub_le (logDeriv XiHelper.xiModel s - 1/s) (1/(s-1))
  have hnorm3 := norm_add_le (logDeriv XiHelper.xiModel s - 1/s - 1/(s-1)) (Complex.log (Real.pi : ℂ)/2)
  have hnorm4 := norm_sub_le (logDeriv XiHelper.xiModel s - 1/s - 1/(s-1) + Complex.log (Real.pi : ℂ)/2) (digamma (s/2)/2)
  simp only [norm_div, Complex.norm_ofNat] at hnorm3 hnorm4
  rw [show (2:ℝ)/d = 1/d + 1/d by ring]
  linarith
theorem horiz_recip {s : ℂ} (hs : 2 ≤ |s.im|) :
    (2:ℝ) ≤ ‖s‖ ∧ (2:ℝ) ≤ ‖s-1‖ := by
  refine ⟨hs.trans (abs_im_le_norm s),?_⟩
  have h := abs_im_le_norm (s-1)
  simpa using hs.trans (by simpa using h : |s.im| ≤ ‖s-1‖)
theorem left_recip {s : ℂ} (hs : s.re = -(1/2 : ℝ)) :
    (1/2:ℝ) ≤ ‖s‖ ∧ (1/2:ℝ) ≤ ‖s-1‖ := by
  have h := abs_re_le_norm s
  have h' := abs_re_le_norm (s-1)
  rw [hs] at h
  rw [sub_re,one_re,hs] at h'
  norm_num at h h'
  exact ⟨h,by linarith⟩
end ContourDigammaShift
namespace ContourDigammaShift
theorem horizontal_zeta (H : PositiveBound) (a b : ℝ) (hab : a ≤ b) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T s, 2 ≤ T → s.re ∈ Icc a b →
      T ≤ |s.im| → |s.im| ≤ T+1 → XiHelper.xiModel s ≠ 0 →
      ‖logDeriv XiHelper.xiModel s‖ ≤ K*(1+T)^5 →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ C*(1+T)^5 := by
  obtain ⟨D,hD,hbound⟩ := shift_bound H (a/2) (b/2) (by linarith)
  refine ⟨K + 1 + ‖Complex.log (Real.pi : ℂ)‖/2 + D, by positivity, ?_⟩
  intro T s hT hs hlow hhigh hx hxi
  have hsi : s.im ≠ 0 := by intro he; rw [he,abs_zero] at hlow; linarith
  obtain ⟨h0,h1,hg⟩ := ZetaContourGamma.horizontal_safe hsi
  obtain ⟨hr0,hr1⟩ := horiz_recip (hT.trans hlow)
  refine ⟨ZetaContourGamma.zeta_nonzero h0 h1 hg hx,?_⟩
  have hb := zeta_bound (by norm_num : (0:ℝ) < 2) h0 h1 hg hx hr0 hr1
  have hs2 : (s/2).re ∈ Icc (a/2) (b/2) := by rw [div_ofNat_re]; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hi2 : |(s/2).im| = |s.im|/2 := by rw [div_ofNat_im,abs_div]; norm_num
  have hdg := hbound (s/2) hs2 (by rw [hi2]; linarith)
  rw [hi2] at hdg
  have hpow : 1+T ≤ (1+T)^5 := by nlinarith [pow_nonneg (by linarith : 0 ≤ T) 5,pow_nonneg (by linarith : 0 ≤ T) 4,pow_nonneg (by linarith : 0 ≤ T) 3,sq_nonneg T]
  have hc : 1 ≤ (1+T)^5 := by linarith
  have hdgle : ‖digamma (s/2)‖ / 2 ≤ D*(1+T)^5 := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hhigh),mul_nonneg hD.le (sub_nonneg.mpr hpow)]
  have hlog : ‖Complex.log (Real.pi : ℂ)‖/2 ≤ (‖Complex.log (Real.pi : ℂ)‖/2)*(1+T)^5 := by nlinarith [mul_nonneg (norm_nonneg (Complex.log (Real.pi : ℂ))) (sub_nonneg.mpr hc)]
  nlinarith
theorem vertical_zeta (H : PositiveBound) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, s.re = -(1/2 : ℝ) → XiHelper.xiModel s ≠ 0 →
      ‖logDeriv XiHelper.xiModel s‖ ≤ K*(1+|s.im|)^2 →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ C*(1+|s.im|)^2 := by
  obtain ⟨D,hD,hbound⟩ := left_bound H
  refine ⟨K+4+‖Complex.log (Real.pi : ℂ)‖/2+D,by positivity,?_⟩
  intro s hs hx hxi
  obtain ⟨h0,h1,hg⟩ := ZetaContourGamma.left_safe hs
  obtain ⟨hr0,hr1⟩ := left_recip hs
  refine ⟨ZetaContourGamma.zeta_nonzero h0 h1 hg hx,?_⟩
  have hb := zeta_bound (by norm_num : (0:ℝ)<1/2) h0 h1 hg hx hr0 hr1
  have hs2 : (s/2).re = -(1/4 : ℝ) := by rw [div_ofNat_re,hs]; ring
  have hi2 : |(s/2).im| = |s.im|/2 := by rw [div_ofNat_im,abs_div]; norm_num
  have hdg := hbound (s/2) hs2
  rw [hi2] at hdg
  have hpow : 1+|s.im| ≤ (1+|s.im|)^2 := by nlinarith [abs_nonneg s.im,sq_nonneg |s.im|]
  have hc : 1 ≤ (1+|s.im|)^2 := by linarith [abs_nonneg s.im]
  have hdgle : ‖digamma (s/2)‖/2 ≤ D*(1+|s.im|)^2 := by nlinarith [mul_nonneg hD.le (abs_nonneg s.im),mul_nonneg hD.le (sub_nonneg.mpr hpow)]
  have hlog : ‖Complex.log (Real.pi : ℂ)‖/2 ≤ (‖Complex.log (Real.pi : ℂ)‖/2)*(1+|s.im|)^2 := by nlinarith [mul_nonneg (norm_nonneg (Complex.log (Real.pi : ℂ))) (sub_nonneg.mpr hc)]
  nlinarith
end ContourDigammaShift

namespace XiContourAssembly
open Complex Set MeasureTheory
open scoped BigOperators
noncomputable section
abbrev Xi := ZetaContourGrowth.Xi
abbrev mult (z : ℂ) : ℕ := ENat.toNat (analyticOrderAt Xi z)
def good (T h : ℝ) : Prop := h ∈ Icc T (T+1) ∧
  ∀ z : ℂ, Xi z = 0 → |z.im| ≤ 6*T → (T^3)⁻¹ ≤ |h-z.im|

theorem Xi_eq_model : Xi = XiHelper.xiModel := by
  funext s
  change 1/2 + s*(s-1)/2 * (∫ u : ℝ in Ioi 1, ZetaKernelBridge.kernel s u) = _
  rw [ZetaKernelBridge.integral_kernel]
  rfl

theorem entire : AnalyticOnNhd ℂ Xi univ := Xi_eq_model ▸ XiHelper.model_entire

theorem symm (z : ℂ) : Xi (1-z) = Xi z := by
  rw [Xi_eq_model]; exact XiHelper.model_symmetric z

theorem strip (z : ℂ) (hz : Xi z = 0) : 0 ≤ z.re ∧ z.re ≤ 1 := by
  rw [Xi_eq_model] at hz
  exact XiHelper.model_zero_strip hz

def Local (C : ℝ) : Prop := ∀ R : ℝ, 2 ≤ R →
  (∀ s : ℂ, ‖s‖ ≤ 6*R → ‖Xi s‖ ≤ Real.exp (C*R^2)) ∧
  ∃ Z : Finset ℂ,
    (∀ z : ℂ, z ∈ Z ↔ Xi z = 0 ∧ ‖z‖ ≤ 3*R) ∧
    ((∑ z ∈ Z, mult z : ℕ) : ℝ) ≤ C*R^2 ∧
    (∃ b : ℝ, 2*R < b ∧ b < 3*R ∧ ∀ z : ℂ, ‖z‖ = b → Xi z ≠ 0) ∧
    ∀ b : ℝ, 2*R < b → b < 3*R → (∀ z : ℂ, ‖z‖ = b → Xi z ≠ 0) →
      ∀ s : ℂ, ‖s‖ ≤ R → Xi s ≠ 0 →
        ‖logDeriv Xi s - ∑ z ∈ Z.filter (fun z => ‖z‖ < b), (mult z : ℂ)/(s-z)‖ ≤ C*R

theorem local_exists : ∃ C : ℝ, 0 < C ∧ Local C := by
  classical
  obtain ⟨C,hC,h⟩ := EneContourJensen.entire_local_bounds entire ZetaContourGrowth.Xi_zero (by norm_num : (0:ℝ) ≤ 500)
  refine ⟨max 500 C, lt_of_lt_of_le hC (le_max_right _ _), ?_⟩
  intro R hR
  have hg : ∀ s : ℂ, ‖s‖ ≤ 6*R → ‖Xi s‖ ≤ Real.exp (500*R^2) := fun _ hs => ZetaContourGrowth.Xi_growth hR hs
  obtain ⟨Z,hZ,hcnt,hb,happrox⟩ := h R hR hg
  refine ⟨fun s hs => (hg s hs).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R))),
    Z,hZ,hcnt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)),hb,?_⟩
  intro b hb hb' hn s hs hsn
  exact (happrox b hb hb' hn s hs hsn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

theorem heights {C : ℝ} (hC : 0 < C) (hL : Local C) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ h : ℝ, good T h := by
  apply ContourHelper.good_height Xi C hC strip
  intro R hR
  obtain ⟨_,Z,hZ,hcnt,_,_⟩ := hL R hR
  refine ⟨Z,hZ,le_trans ?_ hcnt⟩
  have H : Z.card ≤ ∑ z ∈ Z, mult z := by
    calc
      Z.card = ∑ z ∈ Z, (1:ℕ) := by simp
      _ ≤ ∑ z ∈ Z, mult z := ?_
    apply Finset.sum_le_sum
    intro z hz
    apply Nat.one_le_iff_ne_zero.mpr
    exact (ENat.toNat_pos ((entire z (mem_univ _)).analyticOrderAt_ne_zero.mpr ((hZ z).mp hz).1)
      (EneContourJensen.order_finite entire (by change ZetaContourGrowth.Xi 0 ≠ 0; rw [ZetaContourGrowth.Xi_zero]; norm_num) z)).ne'
  exact_mod_cast H

theorem bounded_log {C R d : ℝ} (hL : Local C) (hR : 2 ≤ R) (hd : 0 < d) (s : ℂ)
    (hs : ‖s‖ ≤ R) (hn : Xi s ≠ 0)
    (hDist : ∀ z : ℂ, Xi z = 0 → ‖z‖ ≤ 3*R → d ≤ ‖s-z‖) :
    ‖logDeriv Xi s‖ ≤ C*R + C*R^2/d := by
  classical
  obtain ⟨_,Z,hZ,hcnt,⟨b,hb,hb',hbn⟩,happ⟩ := hL R hR
  apply ContourHelper.log_bound Xi mult (Z.filter (fun z => ‖z‖ < b)) s (C*R) d (C*R^2) hd (happ b hb hb' hbn s hs hn)
  · apply le_trans _ hcnt
    exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  · intro z hz
    have hz' := (hZ z).mp (Finset.mem_filter.mp hz).1
    exact hDist z hz'.1 hz'.2

theorem horizontal {C : ℝ} (hC : 0 < C) (hL : Local C) (a b : ℝ) (hab : a ≤ b) :
    ∃ K : ℝ, ∃ T₀ : ℝ, 0 < K ∧ 2 ≤ T₀ ∧
      ∀ T h : ℝ, T₀ ≤ T → good T h → ∀ s : ℂ, s.re ∈ Icc a b →
        (s.im = h ∨ s.im = -h) → Xi s ≠ 0 ∧ ‖logDeriv Xi s‖ ≤ K*(1+T)^5 := by
  refine ⟨6*C,max 2 (|a|+|b|+1),by positivity,le_max_left _ _,?_⟩
  intro T h hT hh s hs him
  have h2 : 2 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hr : |s.re| ≤ |a|+|b| := by
    have h1 := neg_abs_le a
    have h3 := le_abs_self b
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2,abs_nonneg a,abs_nonneg b]
  have hlarge := (le_max_right 2 (|a|+|b|+1)).trans hT
  have hi : |s.im| ≤ T+1 := by
    have hp : 0 ≤ h := by linarith [hh.1.1]
    rcases him with he|he
    · rw [he,abs_of_nonneg hp]; exact hh.1.2
    · rw [he,abs_neg,abs_of_nonneg hp]; exact hh.1.2
  have hnorm : ‖s‖ ≤ 2*T := by linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hd : 0 < (T^3)⁻¹ := by positivity
  have hdist (z : ℂ) (hz : Xi z=0) (hzn : ‖z‖ ≤ 6*T) :
      (T^3)⁻¹ ≤ ‖s-z‖ := ContourHelper.horizontal_dist Xi T h _ symm hh.2 s z hz hzn him
  have hn : Xi s ≠ 0 := by
    intro hz
    have h := hdist s hz (by linarith)
    have hzero : ‖s-s‖ = 0 := by simp
    rw [hzero] at h
    exact (not_le_of_gt hd) h
  refine ⟨hn,?_⟩
  have H := bounded_log hL (show 2 ≤ 2*T by linarith) hd s hnorm hn
    (fun z hz hzn => hdist z hz (by linarith))
  apply H.trans
  rw [div_inv_eq_mul]
  have h1 : T ≤ (1+T)^5 := by
    calc
      T ≤ 1+T := by linarith
      _ ≤ (1+T)^5 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1+T by linarith) (show 1 ≤ 5 by omega)
  have h5 : T^5 ≤ (1+T)^5 := by gcongr <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hC.le, mul_le_mul_of_nonneg_left h5 hC.le]

theorem distance (s z : ℂ) (hs : s.re = -(1/2 : ℝ)) (hz : Xi z = 0) :
    (1/2 : ℝ) ≤ ‖s-z‖ := ContourHelper.vertical_dist s z hs (strip z hz).1

theorem vertical {C : ℝ} (hC : 0 < C) (hL : Local C) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re = -(1/2 : ℝ) →
      Xi s ≠ 0 ∧ ‖logDeriv Xi s‖ ≤ K*(1+|s.im|)^2 := by
  refine ⟨10*C,by positivity,?_⟩
  intro s hs
  have hn : Xi s ≠ 0 := by
    intro hz
    have h := distance s s hs hz
    norm_num at h
  refine ⟨hn,?_⟩
  let R := 2+|s.im|
  have hR : 2 ≤ R := by dsimp [R]; linarith [abs_nonneg s.im]
  have hnorm : ‖s‖ ≤ R := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hs] at h
    norm_num at h
    dsimp [R]
    linarith
  have H := bounded_log hL hR (by norm_num : 0 < (1/2:ℝ)) s hnorm hn
    (fun z hz _ => distance s z hs hz)
  apply H.trans
  dsimp [R]
  have ht := abs_nonneg s.im
  have h := mul_nonneg hC.le ht
  have h' := mul_nonneg hC.le (sq_nonneg |s.im|)
  nlinarith
end
end XiContourAssembly
namespace ZetaContourFinal
open Complex Set

theorem posBound : ContourDigammaShift.PositiveBound := by
  intro a b ha hab
  obtain ⟨U,hU,hu⟩ := ZetaGammaBounds.gamma_upper (a/2) (b+a/2) (by positivity) (by linarith)
  obtain ⟨L,hL,hl⟩ := ZetaGammaBounds.gamma_lower_exp a b hab
  refine ⟨96*(U+L+1)/a, by positivity, ?_⟩
  intro z hz hi
  exact ZetaContourGamma.digamma_pos_strip_of_gamma_bounds ha hU.le hL hu hl hz.1 hz.2 hi
end ZetaContourFinal


theorem ZetaContourBounds : (
let B : ℝ → ℝ := fun u =>
  tsum (fun j : ℕ => Real.exp (-Real.pi * ((j + 1 : ℕ) : ℝ)^2 * u))
let kernel : ℂ → ℝ → ℂ := fun s u =>
  (B u : ℂ) * ((u : ℂ) ^ (s / 2) + (u : ℂ) ^ ((1 - s) / 2)) / (u : ℂ)
let Xi : ℂ → ℂ := fun s =>
  1 / 2 + s * (s - 1) / 2 *
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ))) (kernel s)
let mult : ℂ → ℕ := fun ρ => ENat.toNat (analyticOrderAt Xi ρ)
let goodHeight : ℝ → ℝ → Prop := fun T h =>
  h ∈ Set.Icc T (T + 1) ∧
  ∀ ρ : ℂ, Xi ρ = 0 → |Complex.im ρ| ≤ 6 * T →
    (T ^ (3 : ℕ))⁻¹ ≤ |h - Complex.im ρ|
(∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
  (∀ s : ℂ, ‖s‖ ≤ 6 * R → ‖Xi s‖ ≤ Real.exp (C * R ^ 2)) ∧
  ∃ zeros : Finset ℂ,
    (∀ ρ : ℂ, ρ ∈ zeros ↔ Xi ρ = 0 ∧ ‖ρ‖ ≤ 3 * R) ∧
    ((Finset.sum zeros mult : ℕ) : ℝ) ≤ C * R ^ 2 ∧
    (∃ b : ℝ, 2 * R < b ∧ b < 3 * R ∧
      ∀ ρ : ℂ, ‖ρ‖ = b → Xi ρ ≠ 0) ∧
    (∀ b : ℝ, 2 * R < b → b < 3 * R →
      (∀ ρ : ℂ, ‖ρ‖ = b → Xi ρ ≠ 0) →
      ∀ s : ℂ, ‖s‖ ≤ R → Xi s ≠ 0 →
        ‖logDeriv Xi s -
          Finset.sum (Finset.filter (fun ρ : ℂ => ‖ρ‖ < b) zeros)
            (fun ρ => (mult ρ : ℂ) / (s - ρ))‖ ≤ C * R)) ∧
(∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ h : ℝ, goodHeight T h) ∧
(∀ a b : ℝ, a ≤ b →
  ∃ C : ℝ, ∃ N : ℕ, ∃ T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧
    ∀ T h : ℝ, T₀ ≤ T → goodHeight T h →
      ∀ s : ℂ, Complex.re s ∈ Set.Icc a b →
        (Complex.im s = h ∨ Complex.im s = -h) →
        Xi s ≠ 0 ∧ riemannZeta s ≠ 0 ∧
        ‖logDeriv Xi s‖ ≤ C * (1 + T) ^ N ∧
        ‖logDeriv riemannZeta s‖ ≤ C * (1 + T) ^ N) ∧
(∀ s ρ : ℂ, Complex.re s = -(1 / 2 : ℝ) → Xi ρ = 0 →
  (1 / 2 : ℝ) ≤ ‖s - ρ‖) ∧
(∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
  ∀ s : ℂ, Complex.re s = -(1 / 2 : ℝ) →
    Xi s ≠ 0 ∧ riemannZeta s ≠ 0 ∧
    ‖logDeriv Xi s‖ ≤ C * (1 + |Complex.im s|) ^ N ∧
    ‖logDeriv riemannZeta s‖ ≤ C * (1 + |Complex.im s|) ^ N)
) :=
(by
  classical
  dsimp only
  obtain ⟨C,hC,hL⟩ := XiContourAssembly.local_exists
  refine ⟨⟨C,hC,hL⟩, XiContourAssembly.heights hC hL, ?_,
    XiContourAssembly.distance, ?_⟩
  · intro a b hab
    obtain ⟨K,T₀,hK,hT₀,hX⟩ := XiContourAssembly.horizontal hC hL a b hab
    obtain ⟨D,hD,hZ⟩ := ContourDigammaShift.horizontal_zeta ZetaContourFinal.posBound a b hab K hK
    refine ⟨max K D,5,T₀,lt_of_lt_of_le hK (le_max_left _ _),hT₀,?_⟩
    intro T h hT hg s hs hi
    have hh : XiContourAssembly.good T h := hg
    obtain ⟨hn,hb⟩ := hX T h hT hh s hs hi
    have h2 := hT₀.trans hT
    have hpos : 0 ≤ h := by linarith [hh.1.1]
    have him : |s.im| = h := by rcases hi with hi|hi <;> rw [hi] <;> simp [abs_of_nonneg hpos]
    have hn' : XiHelper.xiModel s ≠ 0 := by rw [← XiContourAssembly.Xi_eq_model]; exact hn
    have hb' : ‖logDeriv XiHelper.xiModel s‖ ≤ K*(1+T)^5 := by rw [← XiContourAssembly.Xi_eq_model]; exact hb
    obtain ⟨hz,hzb⟩ := hZ T s h2 hs (by rw [him]; exact hh.1.1) (by rw [him]; exact hh.1.2) hn' hb'
    exact ⟨hn,hz,hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hzb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · obtain ⟨K,hK,hX⟩ := XiContourAssembly.vertical hC hL
    obtain ⟨D,hD,hZ⟩ := ContourDigammaShift.vertical_zeta ZetaContourFinal.posBound K hK
    refine ⟨max K D,2,lt_of_lt_of_le hK (le_max_left _ _),?_⟩
    intro s hs
    obtain ⟨hn,hb⟩ := hX s hs
    have hn' : XiHelper.xiModel s ≠ 0 := by rw [← XiContourAssembly.Xi_eq_model]; exact hn
    have hb' : ‖logDeriv XiHelper.xiModel s‖ ≤ K*(1+|s.im|)^2 := by rw [← XiContourAssembly.Xi_eq_model]; exact hb
    obtain ⟨hz,hzb⟩ := hZ s hs hn' hb'
    exact ⟨hn,hz,hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hzb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩)
