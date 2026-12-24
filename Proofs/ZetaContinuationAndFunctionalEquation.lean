import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 2000000

/- Source: article § 3.1. The proof follows the Mellin theta kernel and
Euler product; Mathlib supplies the pole-subtracted entire function, so the
local bridge checks the actual integral normalization before using it.
Consulted OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean blob
647e16bc70d89ee5466093b564b7050b7d869db9 and LFunction/CriticalStrip.lean
blob 557d504d0a0039c28b85af178d956295ffde31bd, Apache-2.0 license blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Their analytic-unit adapter
approach motivates separating zeros away from poles; no OpenAI proof
or critical-line assumption is imported or used. -/
open Set MeasureTheory Complex
open HurwitzZeta

namespace ZetaKernelBridge

noncomputable section

def B (u : ℝ) : ℝ := ∑' j : ℕ, Real.exp (-Real.pi * ((j + 1 : ℕ) : ℝ)^2 * u)

def kernel (s : ℂ) (u : ℝ) : ℂ :=
  (B u : ℂ) * ((u : ℂ) ^ (s / 2) + (u : ℂ) ^ ((1 - s) / 2)) / (u : ℂ)

def P : WeakFEPair ℂ := hurwitzEvenFEPair 0

lemma thetaB (u : ℝ) (hu : 0 < u) : evenKernel 0 u = 1 + 2 * B u := by
  have h : HasSum (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2 * u)) (evenKernel 0 u) := by
    simpa using hasSum_int_evenKernel (0 : ℝ) hu
  have he : Function.Even (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2 * u)) := by
    intro n
    push_cast
    rw [neg_sq]
  rw [← h.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat he h.summable]
  simp only [Int.cast_zero, zero_pow,  mul_zero,
    neg_zero, zero_mul, Real.exp_zero, two_nsmul, Int.cast_natCast]
  have hPN := tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => Real.exp (-Real.pi * (n : ℝ)^2 * u))
  simp only [B, ← two_mul, hPN]
  norm_num


lemma P_large (u : ℝ) (hu : 1 < u) : P.f_modif u = 2 * (B u : ℂ) := by
  simp only [P, WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hu),
    indicator_of_notMem (notMem_Ioo_of_ge hu.le), add_zero, hurwitzEvenFEPair, Function.comp_apply,
    thetaB u (zero_lt_one.trans hu), ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat]
  simp

def F : ℝ → ℂ := (Ioi (1 : ℝ)).indicator P.f_modif
def G : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator P.f_modif

lemma p_at1 : P.f_modif 1 = 0 := by simp [P, WeakFEPair.f_modif]

lemma split_modif (u : ℝ) (hu : 0 < u) : P.f_modif u = F u + G u := by
  rcases lt_trichotomy u 1 with h|rfl|h
  · simp [F, G, indicator_of_notMem (notMem_Ioi.mpr h.le), indicator_of_mem (mem_Ioo.mpr ⟨hu,h⟩)]
  · simp [F,G,p_at1]
  · simp [F,G, indicator_of_mem (mem_Ioi.mpr h), indicator_of_notMem (notMem_Ioo_of_ge h.le)]

lemma conv (z : ℂ) : MellinConvergent P.f_modif z :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin z).1

lemma convF (z : ℂ) : MellinConvergent F z := by
  unfold MellinConvergent F
  simpa only [← indicator_smul] using (conv z).indicator measurableSet_Ioi

lemma convG (z : ℂ) : MellinConvergent G z := by
  unfold MellinConvergent G
  simpa only [← indicator_smul] using (conv z).indicator measurableSet_Ioo

lemma mellinF (z : ℂ) : mellin F z =
    ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (z - 1) * P.f_modif u := by
  simp_rw [mellin,F, ← indicator_smul, setIntegral_indicator measurableSet_Ioi, smul_eq_mul]
  rw [inter_eq_right.mpr (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]

lemma p_inv (u : ℝ) (hu : 0 < u) :
    P.f_modif u = (u : ℂ) ^ (-(1/2 : ℂ)) * P.f_modif u⁻¹ := by
  have h := P.hf_modif_FE u⁻¹ (inv_pos.mpr hu)
  have hs : P.symm = P := hurwitzEvenFEPair_zero_symm
  have hm : P.g_modif = P.f_modif := by
    change P.symm.f_modif = P.f_modif
    rw [hs]
  rw [hm] at h
  simp only [one_div, inv_inv] at h
  change P.f_modif u = (1 * (((u⁻¹)^ (1/2 : ℝ) : ℝ) : ℂ)) • P.f_modif u⁻¹ at h
  rw [one_mul, smul_eq_mul, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le,
    ofReal_cpow hu.le] at h
  simpa using h

lemma G_inv (u : ℝ) (hu : 0 < u) :
    G u = (u : ℂ) ^ (-(1/2 : ℂ)) * F u⁻¹ := by
  by_cases h : u < 1
  · have hinv : 1 < u⁻¹ := by rwa [one_lt_inv₀ hu]
    simp only [F,G, indicator_of_mem (mem_Ioo.mpr ⟨hu,h⟩), indicator_of_mem (mem_Ioi.mpr hinv)]
    exact p_inv u hu
  · have hinv : u⁻¹ ≤ 1 := by exact (inv_le_one₀ hu).2 (le_of_not_gt h)
    simp only [F,G, indicator_of_notMem (notMem_Ioo_of_ge (le_of_not_gt h)),
      indicator_of_notMem (notMem_Ioi.mpr hinv), mul_zero]

lemma mellinG (z : ℂ) : mellin G z = mellin F (1/2-z) := by
  calc
    mellin G z = mellin (fun u : ℝ => (u : ℂ) ^ (-(1/2 : ℂ)) • F u⁻¹) z := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change (u : ℂ) ^ (z - 1) • G u = _
      rw [G_inv u hu, smul_eq_mul]
      rfl
    _ = mellin (fun u : ℝ => F u⁻¹) (z + -(1/2 : ℂ)) := mellin_cpow_smul _ _ _
    _ = _ := by rw [mellin_comp_inv]; congr 1; ring

lemma mellin_split (z : ℂ) : mellin P.f_modif z = mellin F z + mellin F (1/2-z) := by
  calc
    mellin P.f_modif z = mellin (fun u => F u + G u) z := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change (u : ℂ) ^ (z - 1) • P.f_modif u = _
      rw [split_modif u hu]
    _ = mellin F z + mellin G z := (hasMellin_add (convF z) (convG z)).2
    _ = _ := by rw [mellinG]


lemma large_integrable (z : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * P.f_modif u) (Ioi 1) volume := by
  simpa only [smul_eq_mul] using (conv z).mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))

lemma power_eq (z : ℂ) (u : ℝ) (hu : 1 < u) :
    (u : ℂ) ^ (z - 1) * P.f_modif u = 2 * ((B u : ℂ) * (u : ℂ)^z / (u : ℂ)) := by
  have hn : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans hu))
  rw [P_large u hu, cpow_sub z 1 hn, cpow_one]
  ring

lemma term_integrable (z : ℂ) : IntegrableOn
    (fun u : ℝ => (B u : ℂ) * (u : ℂ)^z / (u : ℂ)) (Ioi 1) volume := by
  have h := (large_integrable z).const_mul (1/2 : ℂ)
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with u hu
  change (1/2 : ℂ) * ((u : ℂ) ^ (z - 1) * P.f_modif u) = _
  rw [power_eq z u hu]
  ring

lemma kernel_add (s : ℂ) (u : ℝ) :
    kernel s u = (B u : ℂ) * (u : ℂ) ^ (s / 2) / (u : ℂ) +
      (B u : ℂ) * (u : ℂ) ^ ((1 - s) / 2) / (u : ℂ) := by
  unfold kernel
  ring

theorem kernel_integrable (s : ℂ) : IntegrableOn (kernel s) (Ioi 1) volume := by
  rw [funext (kernel_add s)]
  exact (term_integrable (s/2)).add (term_integrable ((1-s)/2))

lemma mellinF_eq (z : ℂ) :
    mellin F z = 2 * ∫ u : ℝ in Ioi (1 : ℝ), (B u : ℂ) * (u : ℂ)^z / (u : ℂ) := by
  rw [mellinF, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact power_eq z u hu

theorem integral_kernel (s : ℂ) :
    (∫ u : ℝ in Ioi (1 : ℝ), kernel s u) = completedRiemannZeta₀ s := by
  unfold completedRiemannZeta₀ completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  change _ = mellin P.f_modif (s / 2) / 2
  rw [mellin_split, mellinF_eq, mellinF_eq, show (1/2 : ℂ) - s/2 = (1-s)/2 by ring]
  simp_rw [kernel_add]
  rw [integral_add (term_integrable (s/2)) (term_integrable ((1-s)/2))]
  ring

end
end ZetaKernelBridge

open ArithmeticFunction

/-
Article §3.1: absolute convergence and unique factorization justify the
Euler-product logarithmic derivative. Prime powers are reindexed by the
Mathlib equivalence; no external non-Mathlib proof or theorem is assumed.
Consulted OpenAI Math pinned 25d68c071b4859f800ddbe07a3d51f37830104d2,
Primes/Zeta.lean (zeta_hasResidues) and Primes/Dirichlet.lean (dLog),
Apache-2.0. They motivate separation of the analytic prime series from
downstream residue statements, but their degree-one Dedekind prime weight
is different; no code or proof is adapted from them.
-/
namespace EneZetaPrimePower
set_option maxHeartbeats 1000000

theorem term_eq (s : ℂ) (p : Nat.Primes) (j : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s (p.val ^ (j + 1)) =
      (Real.log (p.val : ℝ) : ℂ) /
        ((p.val : ℕ) : ℂ) ^ (((j + 1 : ℕ) : ℂ) * s) := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero)]
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime p.prop]
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]

theorem prime_power_sum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pair : Nat.Primes × ℕ =>
      ‖(Real.log (pair.1.val : ℝ) : ℂ) /
         ((pair.1.val : ℕ) : ℂ) ^ (((pair.2 + 1 : ℕ) : ℂ) * s)‖) ∧
    -logDeriv riemannZeta s = ∑' p : Nat.Primes, ∑' j : ℕ,
      (Real.log (p.val : ℝ) : ℂ) /
         ((p.val : ℕ) : ℂ) ^ (((j + 1 : ℕ) : ℂ) * s) := by
  let f : ℕ → ℂ := LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s
  have hf : Summable f := LSeriesSummable_vonMangoldt hs
  have  hi : Function.Injective (fun pair : Nat.Primes × ℕ => pair.1.val ^ (pair.2 + 1)) :=
    Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective
  constructor
  · have h := hf.norm.comp_injective hi
    exact h.congr fun x => congrArg norm (term_eq s x.1 x.2)
  · rw [logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    change ∑' n : ℕ, f n = _
    have hsupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} := by
      intro n hn
      by_contra h
      have hz : ArithmeticFunction.vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr h
      exact hn (by simp [f, LSeries.term, hz])
    rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsupport]
    exact tsum_congr fun p => tsum_congr fun j => term_eq s p j

end EneZetaPrimePower

open Complex Set Filter
open scoped Topology
namespace XiHelper
noncomputable def xiModel (s : ℂ) : ℂ := 1 / 2 + s * (s - 1) / 2 * completedRiemannZeta₀ s
theorem pos_ne_zero {s : ℂ} (h : 0 < s.re) : s ≠ 0 := by
  intro hs
  subst s
  simp at h
theorem pos_ne_one {s : ℂ} (h : s.re < 1) : s ≠ 1 := by
  intro hs
  subst s
  simp at h
theorem gt_ne_one {s : ℂ} (h : 1 < s.re) : s ≠ 1 := by
  intro hs
  subst s
  simp at h
theorem model_product {s : ℂ} (hp : 0 < s.re) (hs : s ≠ 1) :
    xiModel s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s := by
  have h0 := pos_ne_zero hp
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, xiModel]
  field_simp [Gammaℝ_ne_zero_of_re_pos hp, h0, sub_ne_zero.mpr hs, sub_ne_zero.mpr (Ne.symm hs)]
  <;> ring
theorem model_entire : AnalyticOnNhd ℂ xiModel Set.univ := by
  have h : Differentiable ℂ xiModel := by
    unfold xiModel
    have hpoly : Differentiable ℂ (fun s : ℂ => s * (s - 1) / 2) := by fun_prop
    exact (differentiable_const (c := (1 : ℂ) / 2)).add (hpoly.mul differentiable_completedZeta₀)
  exact h.differentiableOn.analyticOnNhd isOpen_univ
theorem model_symmetric (s : ℂ) : xiModel (1 - s) = xiModel s := by
  unfold xiModel
  rw [completedRiemannZeta₀_one_sub]
  ring
theorem gamma_analytic {s : ℂ} (hp : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have ha := differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd (isOpen_univ : IsOpen (Set.univ : Set ℂ)) s (mem_univ _)
  have hin := ha.inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp))
  have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by
    ext z
    simp
  rw [he] at hin
  exact hin
theorem zeta_analytic {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  analyticOn_riemannZeta s hs
noncomputable def zetaRegular (s : ℂ) : ℂ := xiModel s * 2 / s / Gammaℝ s
theorem zetaRegular_analytic : AnalyticAt ℂ zetaRegular 1 := by
  unfold zetaRegular
  have hx := model_entire 1 (mem_univ _)
  have hd : AnalyticAt ℂ (fun s : ℂ => xiModel s * 2 / s) 1 :=
    (hx.mul analyticAt_const).div analyticAt_id (by simp)
  exact hd.div (gamma_analytic (by simp)) (Gammaℝ_ne_zero_of_re_pos (by simp))
theorem zetaRegular_ne_zero : zetaRegular 1 ≠ 0 := by
  simp [zetaRegular, xiModel, Gammaℝ_ne_zero_of_re_pos (by simp : 0 < re (1 : ℂ))]
theorem zetaRegular_eventually :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s = (s - 1) ^ (-1 : ℤ) • zetaRegular s := by
  have hpos : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds (continuous_re.continuousAt.eventually (lt_mem_nhds (by simp : 0 < re (1 : ℂ))))
  filter_upwards [hpos, self_mem_nhdsWithin] with s hs hn
  have h1 : s ≠ 1 := hn
  rw [zetaRegular, model_product hs h1, zpow_neg_one, smul_eq_mul]
  field_simp [pos_ne_zero hs, Gammaℝ_ne_zero_of_re_pos hs, sub_ne_zero.mpr h1]
theorem zeta_meromorphic : Meromorphic riemannZeta := by
  intro s
  by_cases hs : s = 1
  · subst s
    rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt]
    exact ⟨-1, zetaRegular, zetaRegular_analytic, zetaRegular_eventually⟩
  · exact (zeta_analytic hs).meromorphicAt
theorem zeta_order_one : meromorphicOrderAt riemannZeta (1 : ℂ) = (-1 : WithTop ℤ) := by
  change meromorphicOrderAt riemannZeta (1 : ℂ) = ((-1 : ℤ) : WithTop ℤ)
  exact (meromorphicOrderAt_eq_int_iff (zeta_meromorphic 1)).2
    ⟨zetaRegular, zetaRegular_analytic, zetaRegular_ne_zero, zetaRegular_eventually⟩
theorem model_nonzero_right {s : ℂ} (hs : 1 < s.re) : xiModel s ≠ 0 := by
  have hp : 0 < s.re := lt_trans zero_lt_one hs
  rw [model_product hp (gt_ne_one hs)]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (pos_ne_zero hp) (sub_ne_zero.mpr (gt_ne_one hs))) two_ne_zero)
    (Gammaℝ_ne_zero_of_re_pos hp)) (riemannZeta_ne_zero_of_one_lt_re hs)
theorem model_zero_strip {s : ℂ} (hz : xiModel s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  constructor
  · by_contra! h
    have h' : 1 < (1 - s).re := by simp; linarith
    exact model_nonzero_right h' ((model_symmetric s).trans hz)
  · by_contra! h
    exact model_nonzero_right h hz
noncomputable def prefactor (s : ℂ) : ℂ := s * (s - 1) / 2 * Gammaℝ s
theorem prefactor_ne_zero {s : ℂ} (hp : 0 < s.re) (hs : s ≠ 1) : prefactor s ≠ 0 :=
  mul_ne_zero (div_ne_zero (mul_ne_zero (pos_ne_zero hp) (sub_ne_zero.mpr hs)) two_ne_zero)
    (Gammaℝ_ne_zero_of_re_pos hp)
theorem prefactor_analytic {s : ℂ} (hp : 0 < s.re) : AnalyticAt ℂ prefactor s := by
  unfold prefactor
  have hpoly : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) / 2) s := by fun_prop
  exact hpoly.mul (gamma_analytic hp)
theorem model_zero_iff {s : ℂ} (hp : 0 < s.re) (hs : s.re < 1) :
    xiModel s = 0 ↔ riemannZeta s = 0 := by
  rw [model_product hp (pos_ne_one hs)]
  exact mul_eq_zero_iff_left (prefactor_ne_zero hp (pos_ne_one hs))
theorem model_order {s : ℂ} (hp : 0 < s.re) (hs : s.re < 1) :
    analyticOrderAt xiModel s = analyticOrderAt riemannZeta s := by
  have hpos : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds hp)
  have he : xiModel =ᶠ[𝓝 s] (fun z => prefactor z * riemannZeta z) := by
    filter_upwards [hpos, eventually_ne_nhds (pos_ne_one hs)] with z hz hn
    exact model_product hz hn
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (prefactor * riemannZeta) s = _
  rw [analyticOrderAt_mul (prefactor_analytic hp) (zeta_analytic (pos_ne_one hs)),
    (prefactor_analytic hp).analyticOrderAt_eq_zero.mpr (prefactor_ne_zero hp (pos_ne_one hs)), zero_add]
theorem endpoint_analytic (Xi : ℂ → ℂ) (hXi : Xi = xiModel) :
    (∀ s : ℂ, 1 < Complex.re s →
      Xi s = s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
        Complex.Gamma (s / 2) * riemannZeta s) ∧
    AnalyticOnNhd ℂ Xi Set.univ ∧
    (∀ s : ℂ, Xi (1 - s) = Xi s) ∧
    Meromorphic riemannZeta ∧
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ riemannZeta s) ∧
    meromorphicOrderAt riemannZeta (1 : ℂ) = (-1 : WithTop ℤ) ∧
    Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
      (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) (nhds (1 : ℂ)) ∧
    riemannZeta 0 = (-1 : ℂ) / 2 ∧
    (∀ s : ℂ, Xi s = 0 → 0 ≤ Complex.re s ∧ Complex.re s ≤ 1) ∧
    (∀ s : ℂ, 0 < Complex.re s → Complex.re s < 1 →
      (Xi s = 0 ↔ riemannZeta s = 0) ∧
      (Xi s = 0 → analyticOrderAt Xi s = analyticOrderAt riemannZeta s)) := by
  subst Xi
  refine ⟨?_, model_entire, model_symmetric, zeta_meromorphic,
    fun _ hs => zeta_analytic hs, zeta_order_one, riemannZeta_residue_one,
    riemannZeta_zero, fun _ hz => model_zero_strip hz, ?_⟩
  · intro s hs
    rw [model_product (lt_trans zero_lt_one hs) (gt_ne_one hs), Gammaℝ_def]
    ring
  · intro s hp hs
    exact ⟨model_zero_iff hp hs, fun _ => model_order hp hs⟩
end XiHelper

namespace ZetaSumProduct
open Complex

theorem shifted_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (-s))) (riemannZeta s) := by
  have h := summable_riemannZetaSummand hs
  have h' := h.of_norm
  have h₁ := (summable_nat_add_iff 1).mpr h'
  have ht := h.tsum_eq_zero_add
  have := tsum_riemannZetaSummand hs
  rw [h'.tsum_eq_zero_add, _root_.map_zero, zero_add] at this
  exact this ▸ h₁.hasSum

theorem product_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - ((p.val : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

theorem product_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖(1 - ((p.val : ℕ) : ℂ) ^ (-s))⁻¹ - 1‖) := by
  have h := (summable_riemannZetaSummand hs).subtype Nat.Prime
  have hp : Summable (fun p : Nat.Primes => ‖((p.val : ℕ) : ℂ) ^ (-s)‖) := h
  refine (hp.mul_left (2 : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro p
  let z : ℂ := ((p.val : ℕ) : ℂ) ^ (-s)
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hp1 : (1 : ℝ) ≤ p.val := by linarith
  have hz : ‖z‖ ≤ 1 / 2 := by
    dsimp [z]
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg p.val)
      (re_neg_ne_zero_of_one_lt_re hs), neg_re]
    calc
      (p.val : ℝ) ^ (-s.re) ≤ (p.val : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = (p.val : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        exact hp2
  have hn : 1 / 2 ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at h
    linarith
  have hne : 1 - z ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hn
    linarith
  change ‖(1 - z)⁻¹ - 1‖ ≤ 2 * ‖z‖
  have heq : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp; ring
  rw [heq, norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖1-z‖)).2
  nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hn)]

theorem B_summable {u : ℝ} (hu : 0 < u) :
    Summable (fun j : ℕ => Real.exp (-Real.pi * ((j + 1 : ℕ) : ℝ)^2 * u)) := by
  have hc : -Real.pi * u < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hu
  have hs := Real.summable_exp_nat_mul_of_ge (f := fun j : ℕ => ((j+1:ℕ):ℝ)^2) hc (by
    intro j
    push_cast
    nlinarith [sq_nonneg (j:ℝ)] )
  convert hs using 1
  ext j
  congr 1
  ring

end ZetaSumProduct

theorem ZetaContinuationAndFunctionalEquation : (
let B : ℝ → ℝ := fun u =>
  tsum (fun j : ℕ => Real.exp (-Real.pi * ((j + 1 : ℕ) : ℝ)^2 * u))
let kernel : ℂ → ℝ → ℂ := fun s u =>
  (B u : ℂ) * ((u : ℂ) ^ (s / 2) + (u : ℂ) ^ ((1 - s) / 2)) / (u : ℂ)
let Xi : ℂ → ℂ := fun s =>
  1 / 2 + s * (s - 1) / 2 *
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ))) (kernel s)
(∀ s : ℂ, 1 < Complex.re s →
  let factor : Nat.Primes → ℂ := fun p => (1 - ((p.val : ℕ) : ℂ) ^ (-s))⁻¹
  let term : Nat.Primes → ℕ → ℂ := fun p j =>
    (Real.log (p.val : ℝ) : ℂ) / ((p.val : ℕ) : ℂ) ^ (((j + 1 : ℕ) : ℂ) * s)
  HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (-s))) (riemannZeta s) ∧
  Summable (fun p : Nat.Primes => ‖factor p - 1‖) ∧
  HasProd factor (riemannZeta s) ∧
  Summable (fun pair : Nat.Primes × ℕ => ‖term pair.1 pair.2‖) ∧
  -logDeriv riemannZeta s = tsum (fun p : Nat.Primes => tsum (term p)) ∧
  Xi s = s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
    Complex.Gamma (s / 2) * riemannZeta s) ∧
(∀ u : ℝ, 0 < u →
  Summable (fun j : ℕ => Real.exp (-Real.pi * ((j + 1 : ℕ) : ℝ)^2 * u))) ∧
(∀ s : ℂ, MeasureTheory.IntegrableOn (kernel s) (Set.Ioi (1 : ℝ)) MeasureTheory.volume) ∧
AnalyticOnNhd ℂ Xi Set.univ ∧
(∀ s : ℂ, Xi (1 - s) = Xi s) ∧
Meromorphic riemannZeta ∧
(∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ riemannZeta s) ∧
meromorphicOrderAt riemannZeta (1 : ℂ) = (-1 : WithTop ℤ) ∧
Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
  (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) (nhds (1 : ℂ)) ∧
riemannZeta 0 = (-1 : ℂ) / 2 ∧
(∀ s : ℂ, Xi s = 0 → 0 ≤ Complex.re s ∧ Complex.re s ≤ 1) ∧
(∀ s : ℂ, 0 < Complex.re s → Complex.re s < 1 →
  (Xi s = 0 ↔ riemannZeta s = 0) ∧
  (Xi s = 0 → analyticOrderAt Xi s = analyticOrderAt riemannZeta s))
) :=
(by
  dsimp only
  let Xi : ℂ → ℂ := fun s =>
    1 / 2 + s * (s - 1) / 2 *
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ)))
        (ZetaKernelBridge.kernel s)
  have hXi : Xi = XiHelper.xiModel := by
    funext s
    change 1 / 2 + s * (s - 1) / 2 *
      (∫ u : ℝ in Set.Ioi (1 : ℝ), ZetaKernelBridge.kernel s u) = _
    rw [ZetaKernelBridge.integral_kernel]
    rfl
  obtain ⟨hProduct, hEntire, hSymm, hMero, hAnalytic, hOrder, hResidue,
    hZero, hStrip, hMultiplicity⟩ := XiHelper.endpoint_analytic Xi hXi
  refine ⟨?_, ?_, ?_, hEntire, hSymm, hMero, hAnalytic, hOrder, hResidue,
    hZero, hStrip, hMultiplicity⟩
  · intro s hs
    obtain ⟨hAbs, hLog⟩ := EneZetaPrimePower.prime_power_sum hs
    exact ⟨ZetaSumProduct.shifted_hasSum hs, ZetaSumProduct.product_summable hs,
      ZetaSumProduct.product_hasProd hs, hAbs, hLog, hProduct s hs⟩
  · exact fun _ hu => ZetaSumProduct.B_summable hu
  · exact ZetaKernelBridge.kernel_integrable)
