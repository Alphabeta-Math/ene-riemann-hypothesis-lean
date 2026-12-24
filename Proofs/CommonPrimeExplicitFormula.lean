import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Proofs.ZetaContinuationAndFunctionalEquation
import Proofs.ZetaContourBounds
import Proofs.PrimeDirichletSeriesContinuation

set_option maxHeartbeats 2000000

/- CommonPrimeExplicitFormula, original manuscript §3.2 p.10 eq. (3.4), paper.tex lines 723–749, https://hexagonmath.org/pdf/2612.02867v1#page=10.
PE-002 owner-amendment request f8717bbde90c7f2b4b279805954c8bec7fbcae9c5fffdaad279414dc593b41b1, approved and independently reviewed native Step 3; revised exact type SHA dc22fcc44e77af067272658ab22f2927378cf92636419b1181fd65f54f7e4f67. The original positive weighted-supremum theorem is false, preserving its exact Lean disproof in audit/counterexamples/PrimeFormulaUniformRefute/FullRefute2.lean; no altered assumptions to repair it. This proof follows actual source contour: Mellin inversion on Re z=1, absolute geometric prime-power summation, finite rectangle residues incl. 0 and exact zero multiplicities, good-height exhaustion and left-line bound. The sole sign correction in the weighted supremum makes the actual CFPPower.omitted tail estimate applicable; sum splitting and triangle bound yield the uniform C=max 1 (K/(2π)), fixed before weights and t. All literal admissibility, integrability, summability and quantifier conditions are retained. Exact corrected scratch theorem compiled EXIT0 with only propext, Classical.choice, Quot.sound; native engine owns final exact compilation/audit. All proofs derived from pinned Mathlib and already accepted local dependencies. ZetaContinuationAndFunctionalEquation is used through compiled ZetaContourBounds (Xi-model and functional equation), and PrimeDirichletSeriesContinuation through PDCLocal/PDCNormal/PDCSplit. No new external supplier. Source-cited OpenAI inspiration only: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean (Apache-2.0, actual HasResidues design inspected); no imported OpenAI proofs. -/
set_option maxHeartbeats 1500000
noncomputable section
open Complex Set Filter
open scoped Topology BigOperators
namespace CPFZeros
abbrev Xi := XiContourAssembly.Xi
abbrev Zero := {ρ : ℂ // Xi ρ = 0}
abbrev mult := XiContourAssembly.mult
lemma Xi_one : Xi 1 ≠ 0 := by
  rw [Xi, XiContourAssembly.Xi_eq_model]
  norm_num [XiHelper.xiModel]
lemma no_zero_right {ρ : ℂ} (h : 1 ≤ ρ.re) : Xi ρ ≠ 0 := by
  by_cases h1 : ρ = 1
  · simpa [h1] using Xi_one
  rw [Xi, XiContourAssembly.Xi_eq_model, XiHelper.model_product (zero_lt_one.trans_le h) h1]
  exact mul_ne_zero (XiHelper.prefactor_ne_zero (zero_lt_one.trans_le h) h1) (riemannZeta_ne_zero_of_one_le_re h)
lemma strip_open {ρ : ℂ} (h : Xi ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra! hr
    have h1 : 1 ≤ (1-ρ).re := by simp; linarith
    exact no_zero_right h1 ((XiContourAssembly.symm ρ).trans h)
  · by_contra! hr
    exact no_zero_right hr h
lemma zeta_zero (ρ : Zero) : riemannZeta ρ.val = 0 :=
  (XiHelper.model_zero_iff (strip_open ρ.property).1 (strip_open ρ.property).2).mp
    (by simpa [XiContourAssembly.Xi_eq_model] using ρ.property)
lemma zeta_ne_one (ρ : Zero) : ρ.val ≠ 1 :=
  XiHelper.pos_ne_one (strip_open ρ.property).2
lemma mult_eq (ρ : Zero) : analyticOrderAt Xi ρ.val = analyticOrderAt riemannZeta ρ.val := by
  change analyticOrderAt XiContourAssembly.Xi ρ.val = _
  rw [XiContourAssembly.Xi_eq_model]
  exact XiHelper.model_order (strip_open ρ.property).1 (strip_open ρ.property).2
lemma mult_pos (ρ : Zero) : 0 < mult ρ.val ∧ analyticOrderAt Xi ρ.val = (mult ρ.val : ENat) := by
  obtain ⟨m,hm,ho,_⟩ := PDCLocal.positive_order ρ.val (zeta_ne_one ρ) (zeta_zero ρ)
  have he := (mult_eq ρ).trans ho
  have hnat : mult ρ.val = m := by change (analyticOrderAt Xi ρ.val).toNat = m; rw [he]; simp
  rw [hnat]
  exact ⟨hm,he⟩
lemma zeta_iff {s : ℂ} (hs : -(1/2:ℝ) ≤ s.re) (h1 : s ≠ 1) :
    riemannZeta s = 0 ↔ Xi s = 0 := by
  constructor
  · intro h
    have hp : 0 < s.re := by
      by_contra! hn
      obtain ⟨n,hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hn).mp h
      rw [hn] at hs
      simp at hs
      linarith [show (0:ℝ) ≤ n by positivity]
    have hlt : s.re < 1 := by
      by_contra! hn
      exact riemannZeta_ne_zero_of_one_le_re hn h
    rw [Xi, XiContourAssembly.Xi_eq_model]
    exact (XiHelper.model_zero_iff hp hlt).mpr h
  · intro h
    exact zeta_zero ⟨s,h⟩
lemma shifted_zero (ρ : Zero) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (ρ.val-1) ∧
      ∀ᶠ z in 𝓝[≠] (ρ.val-1), PDCLocal.shifted z = -(mult ρ.val:ℂ)/(z-(ρ.val-1)) + g z := by
  obtain ⟨m,hm,ho,g,hg,he⟩ := PDCLocal.at_zeta_zero ρ.val (zeta_ne_one ρ) (zeta_zero ρ)
  have hnat : mult ρ.val=m := by
    change (analyticOrderAt Xi ρ.val).toNat = m
    rw [mult_eq,ho]
    simp
  rw [hnat]
  exact ⟨g,hg,he⟩
lemma residue_mul {f g w : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a) (hw : AnalyticAt ℂ w a)
    (h : ∀ᶠ z in 𝓝[≠] a, f z = c/(z-a)+g z) :
    PDCContour.Residue (fun z => f z*w z) a (c*w a) := by
  let A (z : ℂ) := (c+(z-a)*g z)*w z
  have ha : AnalyticAt ℂ A a := ((analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hg)).mul hw)
  obtain ⟨R,hR,hAn⟩ := ha.exists_ball_analyticOnNhd
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨min R δ,lt_min hR hδ,?_⟩
  intro r hr hrmin
  have hrR := lt_of_lt_of_le hrmin (min_le_left R δ)
  have hrδ := lt_of_lt_of_le hrmin (min_le_right R δ)
  have hDiff : DifferentiableOn ℂ A (Metric.closedBall a r) := by
    intro z hz
    exact (hAn z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrR))).differentiableAt.differentiableWithinAt
  calc
    circleIntegral (fun z => f z*w z) a r = circleIntegral (fun z => (z-a)⁻¹ • A z) a r := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hd := Metric.mem_sphere.mp hz
      have hne : z ≠ a := by intro h; subst z; simp at hd; linarith
      have heq := hBall (show z ∈ Metric.ball a δ ∩ {a}ᶜ from ⟨Metric.mem_ball.mpr (hd.trans_lt hrδ), by simpa⟩)
      change f z*w z = (z-a)⁻¹ • A z
      change f z = c/(z-a)+g z at heq
      rw [heq]
      simp only [A,smul_eq_mul,div_eq_mul_inv]
      field_simp [sub_ne_zero.mpr hne]
      <;> ring
    _ = (2*(Real.pi:ℂ)*Complex.I)*(c*w a) := by
      simpa [A,smul_eq_mul] using hDiff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
lemma residue_zero (w : ℂ→ℂ) (hw : AnalyticAt ℂ w 0) :
    PDCContour.Residue (fun z=>PDCLocal.shifted z*w z) 0 (w 0) := by
  obtain ⟨g,hg,he⟩ := PDCLocal.at_zero
  simpa using residue_mul hg hw (a:=0) (c:=1) (by simpa using he)
lemma residue_Xi (ρ : Zero) (w : ℂ→ℂ) (hw : AnalyticAt ℂ w (ρ.val-1)) :
    PDCContour.Residue (fun z=>PDCLocal.shifted z*w z) (ρ.val-1) (-(mult ρ.val:ℂ)*w (ρ.val-1)) := by
  obtain ⟨g,hg,he⟩ := shifted_zero ρ
  exact residue_mul hg hw he
end CPFZeros

namespace CPFZeros
def band (ρ : Zero) : ℕ := ⌊‖ρ.val‖⌋₊
lemma band_le (ρ : Zero) : (band ρ : ℝ) ≤ ‖ρ.val‖ := Nat.floor_le (norm_nonneg _)
lemma band_lt (ρ : Zero) : ‖ρ.val‖ < (band ρ : ℝ)+1 := Nat.lt_floor_add_one _
lemma fiber_mult_bound (C : ℝ) (hC : 0 < C) (hL : XiContourAssembly.Local C)
    (s : Finset Zero) (n : ℕ) :
    ∑ ρ ∈ s.filter (fun ρ => band ρ=n), (mult ρ.val : ℝ) ≤ C*((n:ℝ)+2)^2 := by
  classical
  obtain ⟨_,Z,hZ,hcnt,_,_⟩ := hL ((n:ℝ)+2) (by linarith [show (0:ℝ) ≤ n by positivity])
  let sf := s.filter (fun ρ => band ρ=n)
  have hsub : sf.image Subtype.val ⊆ Z := by
    intro x hx
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hx
    have hbn := (Finset.mem_filter.mp hρ).2
    exact (hZ _).2 ⟨ρ.property, by have h := band_lt ρ; rw [hbn] at h; linarith [show 0 ≤ (n:ℝ) by positivity]⟩
  calc
    _ = ∑ ρ ∈ sf.image Subtype.val, (mult ρ:ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ ≤ ∑ ρ ∈ Z, (mult ρ:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by exact_mod_cast hcnt

lemma weighted_summable (f : Zero → ℝ) (hf : ∀ ρ, 0 ≤ f ρ)
    (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ ρ, f ρ ≤ (mult ρ.val:ℝ)*K/((1+‖ρ.val‖)^4)) :
    Summable f := by
  classical
  obtain ⟨C,hC,hL⟩ := XiContourAssembly.local_exists
  let major (n : ℕ) : ℝ := (4*C*K)/((n:ℝ)+1)^2
  have hmajor : Summable major := by
    have hbase : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) := by
      simpa [one_div] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ)))
    have hs : Summable (fun n : ℕ => (1:ℝ)/((n+1:ℕ):ℝ)^2) := hbase.comp_injective Nat.succ_injective
    simpa [major,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_assoc] using hs.mul_left (4*C*K)
  apply summable_of_sum_le (c := ∑' n, major n) hf
  intro s
  let J := s.image band
  have hmap : ∀ ρ ∈ s, band ρ ∈ J := fun ρ hρ => Finset.mem_image_of_mem _ hρ
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  calc
    _ ≤ ∑ n ∈ J, major n := by
      apply Finset.sum_le_sum
      intro n hn
      let sf := s.filter (fun ρ => band ρ=n)
      have hden : (0:ℝ) < (n:ℝ)+1 := by positivity
      have hco : ∀ ρ ∈ sf, f ρ ≤ (mult ρ.val:ℝ)*(K/((n:ℝ)+1)^4) := by
        intro ρ hρ
        have he := (Finset.mem_filter.mp hρ).2
        have hb := band_le ρ
        rw [he] at hb
        have hpos : (0:ℝ) < (n:ℝ)+1 := by positivity
        have hnum : 0 ≤ (mult ρ.val:ℝ)*K := mul_nonneg (by positivity) hK
        calc
          _ ≤ (mult ρ.val:ℝ)*K/((1+‖ρ.val‖)^4) := h ρ
          _ ≤ (mult ρ.val:ℝ)*K/((n:ℝ)+1)^4 := div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
          _ = _ := by ring
      calc
        _ ≤ ∑ ρ ∈ sf, (mult ρ.val:ℝ)*(K/((n:ℝ)+1)^4) := Finset.sum_le_sum hco
        _ = (∑ ρ ∈ sf, (mult ρ.val:ℝ))*(K/((n:ℝ)+1)^4) := by rw [Finset.sum_mul]
        _ ≤ (C*((n:ℝ)+2)^2)*(K/((n:ℝ)+1)^4) :=
          mul_le_mul_of_nonneg_right (fiber_mult_bound C hC hL s n) (by positivity)
        _ ≤ major n := by
          unfold major
          have hn0 : (0:ℝ) ≤ n := by positivity
          have hsq : ((n:ℝ)+2)^2 ≤ 4*((n:ℝ)+1)^2 := by nlinarith
          apply (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).2
          have he : C*((n:ℝ)+2)^2*(K/((n:ℝ)+1)^4)*((n:ℝ)+1)^2 =
              C*K*((n:ℝ)+2)^2/((n:ℝ)+1)^2 := by field_simp <;> ring
          rw [he]
          apply (div_le_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).2
          nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hK)]
    _ ≤ _ := hmajor.sum_le_tsum J (fun _ _ => by unfold major; positivity)
end CPFZeros
noncomputable section
namespace CPEWeight
open MeasureTheory Complex Set Filter Real
open scoped Topology

def transformIntegrand (W : ℝ→ℂ) (z : ℂ) (v : ℝ) : ℂ := W v * Complex.exp (z*(v:ℂ))
def WT (W : ℝ→ℂ) (z : ℂ) : ℂ := ∫ v, transformIntegrand W z v

theorem mellin_exp_point (W : ℝ→ℂ) (s : ℂ) (v : ℝ) :
    Real.exp v • ((Real.exp v:ℂ)^(s-1) • W (Real.log (Real.exp v))) = transformIntegrand W s v := by
  rw [Real.log_exp,Complex.real_smul,smul_eq_mul,cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),←Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp,Complex.ofReal_exp,←mul_assoc,←Complex.exp_add]
  unfold transformIntegrand
  rw [mul_comm]
  congr 1
  ring

theorem mellin_eq (W : ℝ→ℂ) (s : ℂ) : mellin (fun x=>W (Real.log x)) s=WT W s := by
  unfold mellin WT
  rw [←integral_comp_exp]
  apply integral_congr_ae
  exact ae_of_all _ (mellin_exp_point W s)
theorem mellin_conv (W : ℝ→ℂ) (s : ℂ) (hs : Integrable (transformIntegrand W s)) : MellinConvergent (fun x=>W (Real.log x)) s := by
  unfold MellinConvergent
  rw [←integrable_comp_exp]
  exact hs.congr (ae_of_all _ (fun v=>(mellin_exp_point W s v).symm))

theorem inversion (W : ℝ→ℂ) (hW : Continuous W) (σ t : ℝ)
    (hconv : Integrable (transformIntegrand W (σ:ℂ))) (hvert : Complex.VerticalIntegrable (WT W) σ) :
    W t = (1/(2*Real.pi):ℝ) • ∫ y : ℝ, WT W ((σ:ℂ)+(y:ℂ)*I) * Complex.exp (-((σ:ℂ)+(y:ℂ)*I)*(t:ℂ)) := by
  have hv : Complex.VerticalIntegrable (mellin (fun x=>W (Real.log x))) σ := by
    rwa [show mellin (fun x=>W (Real.log x))=WT W from funext (mellin_eq W)]
  have hc : ContinuousAt (fun x=>W (Real.log x)) (Real.exp t) := hW.continuousAt.comp (Real.continuousAt_log (Real.exp_pos t).ne')
  have h := mellinInv_mellin_eq σ (fun x=>W (Real.log x)) (Real.exp_pos t) (mellin_conv W σ hconv) hv hc
  rw [Real.log_exp] at h
  rw [show mellin (fun x=>W (Real.log x))=WT W from funext (mellin_eq W)] at h
  rw [←h]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),←Complex.ofReal_log (Real.exp_pos t).le,Real.log_exp,mul_comm]
  congr 1
  ring

theorem exp_int_compact (W : ℝ→ℂ) (hW : Continuous W) (hC : HasCompactSupport W) (z : ℂ) : Integrable (transformIntegrand W z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold transformIntegrand; fun_prop
  · change HasCompactSupport (fun v=>W v*Complex.exp (z*(v:ℂ)))
    exact hC.mul_right

theorem compact_weight_bound (W : ℝ→ℂ) (hW : Continuous W) (hC : HasCompactSupport W) (α : ℝ) : BddAbove (Set.range fun v=>Real.exp (α*v)*‖W v‖) := by
  have hcont : Continuous (fun v=>Real.exp (α*v)*‖W v‖) := by fun_prop
  have hc : HasCompactSupport (fun v=>Real.exp (α*v)*‖W v‖) := hC.norm.mul_left
  obtain ⟨C,hC⟩ := (hc.image hcont).bddAbove
  refine ⟨max C 0,?_⟩
  rintro _ ⟨v,rfl⟩
  by_cases hv : v∈tsupport (fun v=>Real.exp (α*v)*‖W v‖)
  · exact (hC ⟨v,hv,rfl⟩).trans (le_max_left ..)
  · have hh := image_eq_zero_of_notMem_tsupport hv
    change Real.exp (α*v)*‖W v‖≤max C 0
    rw [hh]; exact le_max_right ..

theorem compact_deriv (W : ℝ→ℂ) (hW : ContDiff ℝ 1 W) (hC : HasCompactSupport W) (z : ℂ) : WT (deriv W) z = -z*WT W z := by
  let e (v:ℝ) := Complex.exp (z*(v:ℂ))
  have he (v:ℝ) : HasDerivAt e (z*e v) v := by
    unfold e
    have hh : HasDerivAt (fun v:ℝ=>z*(v:ℂ)) z v := by simpa using (Complex.ofRealCLM.hasDerivAt.const_mul z)
    simpa [mul_comm] using hh.cexp
  have hW' : Continuous (deriv W) := hW.continuous_deriv (by norm_num)
  have h1 : Integrable (W * fun v=>z*e v) := by
    convert (exp_int_compact W hW.continuous hC z).const_mul z using 1
    ext v; change W v*(z*e v)=z*(W v*e v); ring
  have h2 : Integrable (deriv W * e) := exp_int_compact _ hW' hC.deriv z
  have h3 : Integrable (W*e) := exp_int_compact W hW.continuous hC z
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=W) (v:=e) (u':=deriv W) (v':=fun v=>z*e v)
    (fun v _=>(hW.differentiable (by norm_num) v).hasDerivAt) (fun v _=>he v) h1 h2 h3
  have heq : (fun v=>W v*(z*e v)) = fun v=>z * transformIntegrand W z v := by funext v; unfold transformIntegrand e; ring
  change (∫ v,W v*(z*e v))= -WT (deriv W) z at h
  rw [heq,integral_const_mul,←WT] at h
  simpa only [neg_mul] using (neg_eq_iff_eq_neg.mp h.symm)
theorem compact_uniform (W : ℝ→ℂ) (hW : Continuous W) (hC : HasCompactSupport W) (A : ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖WT W z‖≤C := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hC.isBounded
  let c := Real.exp (|A| * |R|)
  have hI : Integrable W := hW.integrable_of_hasCompactSupport hC
  refine ⟨c*∫ v, ‖W v‖,mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _=>norm_nonneg _)),?_⟩
  intro z hz
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono (exp_int_compact W hW hC z).norm (hI.norm.const_mul c)
  intro v
  by_cases hv : v∈tsupport W
  · have hvR : |v|≤|R| := by
      have hh := hR hv
      have hh' : |v|≤R := by simpa [Metric.mem_closedBall,Real.dist_eq] using hh
      exact hh'.trans (le_abs_self R)
    change ‖W v * Complex.exp (z*(v:ℂ))‖ ≤ Real.exp (|A| * |R|)*‖W v‖
    rw [norm_mul,Complex.norm_exp,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    calc
      z.re*v ≤ |z.re*v| := le_abs_self _
      _ = |z.re| * |v| := abs_mul _ _
      _ ≤ |A| * |R| := mul_le_mul (hz.trans (le_abs_self _)) hvR (abs_nonneg _) (abs_nonneg _)
  · have hzero := image_eq_zero_of_notMem_tsupport hv
    simp [transformIntegrand,hzero]

theorem compact_rapid (W : ℝ→ℂ) (hW : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) W) (hC : HasCompactSupport W) (A : ℝ) (N : Nat) : ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖z‖^N*‖WT W z‖≤C := by
  induction N generalizing W with
  | zero => obtain ⟨C,hC0,h⟩ := compact_uniform W hW.continuous hC A; exact ⟨C,hC0,by simpa using h⟩
  | succ N ih =>
    have hd : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (deriv W) := (contDiff_infty_iff_deriv.mp hW).2
    obtain ⟨C,hC0,h⟩:=ih (deriv W) hd hC.deriv
    refine ⟨C,hC0,?_⟩
    intro z hz
    have hh := h z hz
    rw [compact_deriv W (hW.of_le (by simp)) hC z,norm_mul,norm_neg] at hh
    simpa [pow_succ,mul_assoc] using hh
theorem analytic_of_exp_int (W : ℝ→ℂ) (hW : Continuous W) (hI : ∀ z : ℂ, Integrable (transformIntegrand W z))
    (hbound : ∀ A : ℝ, Integrable (fun v=>‖W v‖ * |v| * Real.exp (A * |v|))) : AnalyticOnNhd ℂ (WT W) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z hz
  let F (z : ℂ) (v:ℝ) := transformIntegrand W z v
  let F' (z : ℂ) (v:ℝ) := W v*(v:ℂ)*Complex.exp (z*(v:ℂ))
  let A := |z.re|+1
  have h : HasDerivAt (WT W) (∫ v,F' z v) z := by
    have hd (v:ℝ) (w:ℂ) : HasDerivAt (F · v) (F' w v) w := by
      unfold F F' transformIntegrand
      have hh := ((hasDerivAt_id w).mul_const (v:ℂ)).cexp
      convert hh.const_mul (W v) using 1 <;> simp [mul_assoc,mul_left_comm,mul_comm]
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Metric.ball z 1) (bound:=fun v=>‖W v‖ * |v| * Real.exp (A * |v|)) (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun w => (hI w).aestronglyMeasurable) (hI z) ?_ ?_ (hbound A) (ae_of_all _ (fun v w _=>hd v w))).2
    · exact (show Continuous (F' z) from by dsimp [F']; fun_prop).aestronglyMeasurable
    · apply ae_of_all
      intro v w hw
      have hw' : ‖w-z‖<1 := by simpa [Metric.mem_ball,dist_eq_norm] using hw
      have hwr : |w.re|≤A := by
        have hre : |w.re-z.re|≤‖w-z‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w-z)
        dsimp [A]
        have := abs_add_le (w.re-z.re) z.re
        rw [sub_add_cancel] at this
        linarith
      unfold F' A
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      calc
        w.re*v ≤ |w.re*v| := le_abs_self _
        _ = |w.re| * |v| := abs_mul _ _
        _ ≤ (|z.re|+1) * |v| := mul_le_mul_of_nonneg_right hwr (abs_nonneg _)
  exact h.differentiableAt.differentiableWithinAt

theorem compact_analytic (W : ℝ→ℂ) (hW : Continuous W) (hC : HasCompactSupport W) : AnalyticOnNhd ℂ (WT W) univ := by
  apply analytic_of_exp_int W hW (exp_int_compact W hW hC)
  intro A
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact (hC.norm.mul_right).mul_right
open ProbabilityTheory

def G (a b μ : ℝ) (variance : NNReal) (v:ℝ) : ℂ := (∫ u in Icc a b, gaussianPDFReal μ variance (v-u) : ℝ)
theorem G_shift (μ u v : ℝ) (variance : NNReal) : gaussianPDFReal μ variance (v-u) = gaussianPDFReal (μ+u) variance v := by
  unfold gaussianPDFReal
  congr 2 <;> ring

theorem gpdf_int (μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) : Integrable (fun v : ℝ => (gaussianPDFReal μ variance v:ℂ)*Complex.exp (z*v)) := by
  have h := integrable_exp_mul_gaussianReal (μ:=μ) (v:=variance) z.re
  have h1 : Integrable (fun v : ℝ=>Complex.exp (z*v)) (gaussianReal μ variance) := by
    refine h.mono' (by fun_prop) (ae_of_all _ fun v=>?_)
    rw [Complex.norm_exp,Complex.mul_re]
    simp
  rw [gaussianReal_of_var_ne_zero _ hv.ne'] at h1
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ variance) (ae_of_all _ fun _=>gaussianPDF_lt_top)).mp h1
  simpa only [toReal_gaussianPDF,Complex.real_smul] using hh

theorem gpdf_transform (μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) :
    (∫ v : ℝ,(gaussianPDFReal μ variance v:ℂ)*Complex.exp (z*v)) = Complex.exp (z*μ+(variance:ℂ)*z^2/2) := by
  rw [←complexMGF_id_gaussianReal]
  unfold complexMGF
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp [Complex.real_smul]

theorem gpdf_norm (μ : ℝ) (variance : NNReal) (z : ℂ) (v : ℝ) :
    ‖(gaussianPDFReal μ variance v:ℂ)*Complex.exp (z*v)‖ = gaussianPDFReal μ variance v * Real.exp (z.re*v) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),Complex.norm_exp,Complex.mul_re]
  simp

theorem gpdf_norm_integral (μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) :
    (∫ v : ℝ, ‖(gaussianPDFReal μ variance v:ℂ)*Complex.exp (z*v)‖) = Real.exp (z.re*μ+(variance:ℝ)*z.re^2/2) := by
  simp_rw [gpdf_norm]
  have h := gpdf_transform μ variance hv (z.re:ℂ)
  have he (v : ℝ) : (gaussianPDFReal μ variance v:ℂ)*Complex.exp ((z.re:ℂ)*v) = ((gaussianPDFReal μ variance v * Real.exp (z.re*v):ℝ):ℂ) := by push_cast; rfl
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  apply_fun Complex.re at h
  simpa [Complex.exp_re,Complex.mul_re,Complex.mul_im,pow_two] using h

theorem G_prod_integrable (a b μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) :
    Integrable (fun w : ℝ × ℝ => (gaussianPDFReal μ variance (w.2-w.1):ℂ)*Complex.exp (z*w.2)) ((volume.restrict (Icc a b)).prod volume) := by
  apply (integrable_prod_iff (by fun_prop : AEStronglyMeasurable _ _)).mpr
  constructor
  · exact ae_of_all _ (fun u=>by simp_rw [G_shift]; exact gpdf_int (μ+u) variance hv z)
  · simp_rw [G_shift,gpdf_norm_integral _ _ hv]
    exact (show Continuous (fun u : ℝ=>Real.exp (z.re*(μ+u)+(variance:ℝ)*z.re^2/2)) from by fun_prop).continuousOn.integrableOn_Icc

theorem G_int (a b μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) : Integrable (transformIntegrand (G a b μ variance) z) := by
  have h := (G_prod_integrable a b μ variance hv z).integral_prod_right
  convert h using 1
  funext v
  unfold transformIntegrand G
  rw [←integral_complex_ofReal,←integral_mul_const]

theorem G_transform (a b μ : ℝ) (variance : NNReal) (hv : 0<variance) (z : ℂ) :
    WT (G a b μ variance) z = Complex.exp (z*μ+(variance:ℂ)*z^2/2) * ∫ u in Icc a b, Complex.exp (z*u) := by
  unfold WT transformIntegrand G
  simp_rw [←integral_complex_ofReal,←integral_mul_const]
  rw [← integral_integral_swap (G_prod_integrable a b μ variance hv z)]
  simp_rw [G_shift,gpdf_transform _ _ hv]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem vertical_integrable_of_rapid (W : ℝ→ℂ) (hA : AnalyticOnNhd ℂ (WT W) univ)
    (hR : ∀ A : ℝ, ∀ N : Nat, ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖z‖^N*‖WT W z‖≤C) (σ : ℝ) (N : Nat) :
    Integrable (fun y : ℝ=>(1+|y|)^N*‖WT W ((σ:ℂ)+(y:ℂ)*I)‖) := by
  obtain ⟨C₀,hC₀,h₀⟩:=hR |σ| 0
  obtain ⟨C₂,hC₂,h₂⟩:=hR |σ| (N+2)
  have hcont : Continuous (WT W) := continuous_iff_continuousAt.mpr (fun z=>(hA z (mem_univ _)).continuousAt)
  let C := (2:ℝ)^N*(2*C₀+2*C₂)
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (ae_of_all _ (fun y=>?_))
  let z : ℂ := σ+(y:ℂ)*I
  have hz : |z.re|≤|σ| := by simp [z,Complex.mul_re]
  have hyz : |y|≤‖z‖ := by simpa [z,Complex.mul_im] using Complex.abs_im_le_norm z
  have h₀' : ‖WT W z‖≤C₀ := by simpa using h₀ z hz
  have h₂' : |y|^(N+2)*‖WT W z‖≤C₂ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hyz _) (norm_nonneg _)).trans (h₂ z hz)
  have hp₀ : 0≤(1+|y|)^N := by positivity
  change ‖(1+|y|)^N*‖WT W z‖‖≤C*(1+y^2)⁻¹
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp₀ (norm_nonneg _)),←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+y^2)).2
  by_cases hy : |y|≤1
  · have hpow : (1+|y|)^N≤(2:ℝ)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hsq : 1+y^2≤2 := by nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr hy) (abs_nonneg y)]
    have hb := mul_le_mul (mul_le_mul hpow h₀' (norm_nonneg _) (by positivity)) hsq (by positivity) (by positivity)
    dsimp [C]
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : 0≤(2:ℝ)) N) hC₂]
  · have hy' : 1≤|y| := (lt_of_not_ge hy).le
    have hpow : (1+|y|)^N≤(2* |y|)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hsq : 1+y^2≤2* |y|^2 := by nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr hy') (abs_nonneg y)]
    have hb := mul_le_mul (mul_le_mul_of_nonneg_right hpow (norm_nonneg (WT W z))) hsq (by positivity) (by positivity)
    rw [mul_pow] at hb
    have hh : (2:ℝ)^N* |y|^N*‖WT W z‖*(2* |y|^2) = 2*(2:ℝ)^N*(|y|^(N+2)*‖WT W z‖) := by rw [pow_add]; ring
    rw [hh] at hb
    have hh2 := mul_le_mul_of_nonneg_left h₂' (by positivity : 0≤2*(2:ℝ)^N)
    dsimp [C]
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : 0≤(2:ℝ)) N) hC₀]
theorem G_cont (a b μ : ℝ) (variance : NNReal) : Continuous (G a b μ variance) := by
  let F (v u : ℝ) := gaussianPDFReal μ variance (v-u)
  have h : Continuous (fun v=>∫ u in Icc a b,F v u) := by
    apply continuous_of_dominated (bound:=fun _=> (Real.sqrt (2*Real.pi*(variance:ℝ)))⁻¹)
    · intro v; exact (show Continuous (F v) from by unfold F gaussianPDFReal; fun_prop).aestronglyMeasurable
    · intro v; apply ae_of_all; intro u
      unfold F gaussianPDFReal
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    · exact integrable_const _
    · exact ae_of_all _ (fun u=>by unfold F gaussianPDFReal; fun_prop)
  exact Complex.continuous_ofReal.comp h

theorem G_weight_bound (a b μ : ℝ) (variance : NNReal) (hab : a≤b) (hv : 0<variance) (α : ℝ) : BddAbove (Set.range fun v=>Real.exp (α*v)*‖G a b μ variance v‖) := by
  let C := Real.exp (|α| *(|a|+|b|+|μ|)+(variance:ℝ)*α^2/2)*(Real.sqrt (2*Real.pi*(variance:ℝ)))⁻¹
  refine ⟨(b-a)*C,?_⟩
  rintro _ ⟨v,rfl⟩
  have hGnonneg : 0≤∫ u in Icc a b,gaussianPDFReal μ variance (v-u) := integral_nonneg (fun _=>gaussianPDFReal_nonneg _ _ _)
  change Real.exp (α*v)*‖((∫ u in Icc a b, gaussianPDFReal μ variance (v-u):ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hGnonneg,←integral_const_mul]
  have hI : Integrable (fun u=>Real.exp (α*v)*gaussianPDFReal μ variance (v-u)) (volume.restrict (Icc a b)) := (show Continuous (fun u=>Real.exp (α*v)*gaussianPDFReal μ variance (v-u)) from by unfold gaussianPDFReal; fun_prop).continuousOn.integrableOn_Icc
  have hM := integral_mono_ae hI (integrable_const C) (show ∀ᵐ u ∂volume.restrict (Icc a b), Real.exp (α*v)*gaussianPDFReal μ variance (v-u)≤C from (ae_restrict_mem measurableSet_Icc).mono fun u hu=>by
    have huabs : |u|≤|a|+|b| := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
    have hαu : α*(μ+u)≤|α| *(|a|+|b|+|μ|) := by
      calc
        α*(μ+u) ≤ |α*(μ+u)| := le_abs_self _
        _ = |α| * |μ+u| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    have hv' : (0:ℝ)<variance := by exact_mod_cast hv
    have hsq : α*(v-u-μ) - (v-u-μ)^2/(2*(variance:ℝ)) ≤ (variance:ℝ)*α^2/2 := by
      have hsq0 := sq_nonneg (v-u-μ-(variance:ℝ)*α)
      have hden : (0:ℝ)<2*(variance:ℝ) := by positivity
      have hh : α*(v-u-μ) ≤ (variance:ℝ)*α^2/2 + (v-u-μ)^2/(2*(variance:ℝ)) := by
        apply le_of_mul_le_mul_right _ hden
        field_simp [ne_of_gt hv']
        nlinarith [hsq0]
      linarith
    unfold C gaussianPDFReal
    rw [mul_left_comm,←Real.exp_add,mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    calc
      _ = α*(μ+u)+(α*(v-u-μ)-(v-u-μ)^2/(2*(variance:ℝ))) := by ring
      _ ≤ _ := add_le_add hαu hsq)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at hM
  exact hM
theorem exp_bound_from_all (W : ℝ→ℂ) (hW : Continuous W) (hI : ∀ z : ℂ, Integrable (transformIntegrand W z)) (A : ℝ) : Integrable (fun v=>‖W v‖ * |v| * Real.exp (A* |v|)) := by
  have hpos : Integrable (fun v => ‖W v‖*Real.exp ((A+1)*v)) := by
    convert (hI ((A+1:ℝ):ℂ)).norm using 1
    ext v
    simp [transformIntegrand,Complex.norm_exp,Complex.mul_re]
  have hneg : Integrable (fun v => ‖W v‖*Real.exp (-(A+1)*v)) := by
    convert (hI ((-(A+1):ℝ):ℂ)).norm using 1
    ext v
    simp [transformIntegrand,Complex.norm_exp,Complex.mul_re]
  refine (hpos.add hneg).mono' (by fun_prop) (ae_of_all _ fun v=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h : |v|≤Real.exp |v| := by linarith [Real.add_one_le_exp |v|]
  have hb : ‖W v‖ * |v| * Real.exp (A * |v|) ≤ ‖W v‖ * Real.exp ((A+1)* |v|) := by
    calc
      _ ≤ ‖W v‖*Real.exp |v| *Real.exp (A * |v|) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
  apply hb.trans
  change _ ≤ ‖W v‖*Real.exp ((A+1)*v)+‖W v‖*Real.exp (-(A+1)*v)
  by_cases hv : 0≤v
  · rw [abs_of_nonneg hv]; exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_neg (lt_of_not_ge hv)]
    rw [mul_neg,←neg_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem G_analytic (a b μ : ℝ) (variance : NNReal) (hv : 0<variance) : AnalyticOnNhd ℂ (WT (G a b μ variance)) univ :=
  analytic_of_exp_int _ (G_cont a b μ variance) (G_int a b μ variance hv) (exp_bound_from_all _ (G_cont a b μ variance) (G_int a b μ variance hv))
theorem G_rapid (a b μ : ℝ) (variance : NNReal) (hab : a≤b) (hv : 0<variance) (A : ℝ) (N : Nat) : ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖z‖^N*‖WT (G a b μ variance) z‖≤C := by
  let c : ℝ := (variance:ℝ)/2
  have hc : 0<c := by dsimp [c]; positivity
  let B : ℝ := (b-a)*Real.exp (|A| *(|a|+|b|))*Real.exp (|A| * |μ|+(variance:ℝ)*A^2)
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B*Real.exp c*(N.factorial:ℝ)/c^N,by positivity,?_⟩
  intro z hz
  have hzA : |z.re|≤|A| := hz.trans (le_abs_self A)
  have hI : ‖∫ u in Icc a b,Complex.exp (z*(u:ℂ))‖ ≤ (b-a)*Real.exp (|A| *(|a|+|b|)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono := integral_mono_ae (μ:=volume.restrict (Icc a b)) (show Integrable (fun u : ℝ=>‖Complex.exp (z*(u:ℂ))‖) (volume.restrict (Icc a b)) from (show Continuous (fun u : ℝ=>Complex.exp (z*(u:ℂ))) from by fun_prop).continuousOn.integrableOn_Icc.norm) (integrable_const _) (show ∀ᵐ (u : ℝ) ∂volume.restrict (Icc a b), ‖Complex.exp (z*(u:ℂ))‖≤Real.exp (|A| *(|a|+|b|)) from (ae_restrict_mem measurableSet_Icc).mono fun u hu=>by
      have huabs : |u|≤|a|+|b| := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
      rw [Complex.norm_exp,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      apply Real.exp_le_exp.mpr
      calc
        z.re*u ≤ |z.re*u| := le_abs_self _
        _ = |z.re| * |u| := abs_mul _ _
        _ ≤ _ := mul_le_mul hzA huabs (abs_nonneg _) (abs_nonneg _))
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at hmono
    exact hmono
  have hf : ‖Complex.exp (z*μ+(variance:ℂ)*z^2/2)‖ ≤ Real.exp (|A| * |μ|+(variance:ℝ)*A^2) * Real.exp (-c*‖z‖^2) := by
    rw [Complex.norm_exp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnr : ‖z‖^2=z.re^2+z.im^2 := by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
    have hzr : z.re^2≤A^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) hzA 2
    have hm : z.re*μ ≤ |A| * |μ| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hzA (abs_nonneg _))
    rw [hnr]
    simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.div_re,c]
    nlinarith [mul_le_mul_of_nonneg_left hzr (NNReal.coe_nonneg variance)]
  have hG : ‖WT (G a b μ variance) z‖≤B*Real.exp (-c*‖z‖^2) := by
    rw [G_transform a b μ variance hv,norm_mul]
    have hh := mul_le_mul hf hI (norm_nonneg _) (by positivity)
    dsimp [B]
    convert hh using 1 <;> ring
  apply (mul_le_mul_of_nonneg_left hG (by positivity)).trans
  have hpow : ‖z‖^N≤(1+‖z‖^2)^N := pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖z‖-1)]) _
  have hEx := Real.pow_div_factorial_le_exp (c*(1+‖z‖^2)) (by positivity) N
  have hEx' : c^N*(1+‖z‖^2)^N≤Real.exp (c*(1+‖z‖^2))*(N.factorial:ℝ) := by
    rw [←mul_pow]
    exact (div_le_iff₀ (by positivity)).mp hEx
  have he : (1+‖z‖^2)^N≤Real.exp (c*(1+‖z‖^2))*(N.factorial:ℝ)/c^N := by
    apply (le_div_iff₀ (pow_pos hc _)).2
    simpa [mul_comm] using hEx'
  calc
    _ ≤ (1+‖z‖^2)^N*(B*Real.exp (-c*‖z‖^2)) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ (Real.exp (c*(1+‖z‖^2))*(N.factorial:ℝ)/c^N)*(B*Real.exp (-c*‖z‖^2)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      have hh : Real.exp (c*(1+‖z‖^2))*Real.exp (-c*‖z‖^2)=Real.exp c := by rw [←Real.exp_add]; congr 1; ring
      linear_combination (B*(N.factorial:ℝ)/c^N)*hh
theorem vertical0 (W : ℝ→ℂ) (hA : AnalyticOnNhd ℂ (WT W) univ)
    (hR : ∀ A : ℝ, ∀ N : Nat, ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖z‖^N*‖WT W z‖≤C) (σ : ℝ) : Complex.VerticalIntegrable (WT W) σ := by
  unfold Complex.VerticalIntegrable
  apply (integrable_norm_iff _).mp
  · simpa using vertical_integrable_of_rapid W hA hR σ 0
  · exact (show Continuous (fun y : ℝ=>WT W ((σ:ℂ)+(y:ℂ)*I)) from (continuous_iff_continuousAt.mpr (fun z=>(hA z (mem_univ _)).continuousAt)).comp (by fun_prop)).aestronglyMeasurable
def admissible (W : ℝ→ℂ) : Prop := (ContDiff ℝ ((⊤:ENat):WithTop ENat) W ∧ HasCompactSupport W) ∨ ∃ a b μ : ℝ, ∃ variance : NNReal, a≤b ∧ 0<variance ∧ ∀ v,W v = G a b μ variance v

theorem regular (W : ℝ→ℂ) (hW : admissible W) :
    Continuous W ∧ (∀ z, Integrable (transformIntegrand W z)) ∧ AnalyticOnNhd ℂ (WT W) univ ∧
    (∀ A : ℝ, ∀ N : Nat, ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖z‖^N*‖WT W z‖≤C) ∧
    (∀ α : ℝ, BddAbove (Set.range fun v=>Real.exp (α*v)*‖W v‖)) := by
  rcases hW with ⟨hs,hC⟩|⟨a,b,μ,variance,hab,hv,h⟩
  · exact ⟨hs.continuous,exp_int_compact W hs.continuous hC,compact_analytic W hs.continuous hC,compact_rapid W hs hC,compact_weight_bound W hs.continuous hC⟩
  · have he : W = G a b μ variance := funext h
    subst W
    exact ⟨G_cont a b μ variance,G_int a b μ variance hv,G_analytic a b μ variance hv,G_rapid a b μ variance hab hv,G_weight_bound a b μ variance hab hv⟩

theorem regular_vertical (W : ℝ→ℂ) (hW : admissible W) (σ : ℝ) (N : Nat) : Integrable (fun y : ℝ=>(1+|y|)^N*‖WT W ((σ:ℂ)+(y:ℂ)*I)‖) :=
  vertical_integrable_of_rapid W (regular W hW).2.2.1 (regular W hW).2.2.2.1 σ N

theorem regular_inversion (W : ℝ→ℂ) (hW : admissible W) (σ t : ℝ) : W t = (1/(2*Real.pi):ℝ) • ∫ y : ℝ, WT W ((σ:ℂ)+(y:ℂ)*I) * Complex.exp (-((σ:ℂ)+(y:ℂ)*I)*(t:ℂ)) :=
  inversion W (regular W hW).1 σ t ((regular W hW).2.1 (σ:ℂ)) (vertical0 W (regular W hW).2.2.1 (regular W hW).2.2.2.1 σ)
end CPEWeight
noncomputable section
open MeasureTheory Complex Set
namespace CFPPower

def ell (p : Nat.Primes) : ℝ := Real.log (p.val:ℝ)
def v (p : Nat.Primes) (j : Nat) : ℝ := ((j+1:Nat):ℝ)*ell p
def rTerm (z : ℝ) (p : Nat.Primes) : ℝ :=
  ell p * (p.val:ℝ)^(-2*(1+z)) / (1-(p.val:ℝ)^(-(1+z)))
def ratio (α : ℝ) (p : Nat.Primes) : ℝ := (p.val:ℝ)^(-(1-α))
def major (α : ℝ) (p : Nat.Primes) (j : Nat) : ℝ := ell p * ratio α p^(j+1)
def weight (W : ℝ → ℂ) (t : ℝ) (p : Nat.Primes) (j : Nat) : ℂ :=
  (ell p * Real.exp (-v p j) : ℝ) * W (v p j-t)
def weightedValues (W : ℝ → ℂ) (α : ℝ) := Set.range (fun v : ℝ => Real.exp (-α*v)*‖W v‖)

lemma ell_nonneg (p : Nat.Primes) : 0 ≤ ell p := Real.log_nonneg (by linarith [PDCNormal.prime_ge p])
lemma ratio_pos (α : ℝ) (p : Nat.Primes) : 0 < ratio α p := Real.rpow_pos_of_pos (by linarith [PDCNormal.prime_ge p]) _
lemma ratio_lt (α : ℝ) (hα : α < 1) (p : Nat.Primes) : ratio α p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by linarith [PDCNormal.prime_ge p]) (by linarith)
lemma major_nonneg (α : ℝ) (p : Nat.Primes) (j : Nat) : 0 ≤ major α p j :=
  mul_nonneg (ell_nonneg p) (pow_nonneg (ratio_pos α p).le _)
lemma major_exp (α : ℝ) (p : Nat.Primes) (j : Nat) :
    major α p j = ell p * Real.exp (-(1-α)*v p j) := by
  unfold major ratio v ell
  rw [← Real.rpow_mul_natCast (by positivity), Real.rpow_def_of_pos (by linarith [PDCNormal.prime_ge p])]
  congr 2
  ring

lemma rTerm_sum (α : ℝ) (hα : α < 1) (p : Nat.Primes) :
    HasSum (fun j : Nat => major α p (j+1)) (rTerm (-α) p) := by
  have h := (hasSum_geometric_of_lt_one (ratio_pos α p).le (ratio_lt α hα p)).mul_left (ell p * ratio α p^2)
  convert h using 1
  · funext j
    unfold major
    rw [show j+1+1 = 2+j by omega,pow_add]
    ring
  · have hp : ratio α p ^ 2 = (p.val:ℝ)^(-2*(1+ -α)) := by
      unfold ratio
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (p.val:ℝ)) _ 2]
      congr 1
      push_cast
      ring
    unfold rTerm
    rw [hp, show 1+ -α = 1-α by ring]
    rfl

lemma rTerm_summable (α : ℝ) (hα : α < 1/2) : Summable (rTerm (-α)) := by
  have hs : 1/2 < 1-α := by linarith
  apply (PDCNormal.majorant_summable (1-α) hs).of_nonneg_of_le
  · intro p
    unfold rTerm
    have h := ratio_lt α (by linarith) p
    unfold ratio at h
    rw [show 1 + -α = 1-α by ring]
    exact div_nonneg (mul_nonneg (ell_nonneg _) (Real.rpow_nonneg (by positivity) _)) (sub_nonneg.mpr h.le)
  · intro p
    unfold rTerm PDCNormal.majorant ell
    rw [show 1 + -α = 1-α by ring]
    apply div_le_div_of_nonneg_left
    · exact mul_nonneg (Real.log_nonneg (by linarith [PDCNormal.prime_ge p])) (Real.rpow_nonneg (by positivity) _)
    · exact PDCNormal.denom_pos _ (by linarith)
    · have h := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (2:ℝ)) (PDCNormal.prime_ge p) (by linarith : -(1-α) ≤ 0)
      linarith

lemma tail_summable (α : ℝ) (hα : α < 1/2) :
    Summable (fun x : Nat.Primes × Nat => major α x.1 (x.2+1)) ∧
    (∑' x : Nat.Primes × Nat, major α x.1 (x.2+1)) = ∑' p, rTerm (-α) p := by
  have h (p : Nat.Primes) := rTerm_sum α (by linarith) p
  have ht : Summable (fun x : Nat.Primes × Nat => major α x.1 (x.2+1)) :=
    (summable_prod_of_nonneg (fun x => major_nonneg α x.1 _)).2
      ⟨fun p => (h p).summable, by simpa only [funext (fun p => (h p).tsum_eq)] using rTerm_summable α hα⟩
  exact ⟨ht, (ht.tsum_prod' (fun p => (h p).summable)).trans (tsum_congr (fun p => (h p).tsum_eq))⟩

lemma weight_bound (W : ℝ → ℂ) (t α : ℝ) (hb : BddAbove (weightedValues W α))
    (p : Nat.Primes) (j : Nat) :
    ‖weight W t p j‖ ≤ Real.exp (-α*t) * sSup (weightedValues W α) * major α p j := by
  have h := le_csSup hb (Set.mem_range_self (f := fun x => Real.exp (-α*x)*‖W x‖) (v p j-t))
  have hp : 0 < Real.exp (-α*(v p j-t)) := Real.exp_pos _
  have hW : ‖W (v p j-t)‖ ≤ sSup (weightedValues W α) / Real.exp (-α*(v p j-t)) :=
    (le_div_iff₀ hp).2 (by rw [mul_comm]; exact h)
  unfold weight
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ell_nonneg _) (Real.exp_pos _).le), major_exp]
  calc
    _ ≤ (ell p * Real.exp (-v p j)) * (sSup (weightedValues W α) / Real.exp (-α*(v p j-t))) :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg (ell_nonneg _) (Real.exp_pos _).le)
    _ = (ell p * sSup (weightedValues W α)) * (Real.exp (-v p j) * Real.exp (α*(v p j-t))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      rw [show -(-α*(v p j-t)) = α*(v p j-t) by ring]
      ring
    _ = _ := by
      rw [← Real.exp_add, show -v p j+α*(v p j-t) = -α*t+(-(1-α)*v p j) by ring, Real.exp_add]
      ring

set_option maxHeartbeats 2000000 in
lemma omitted (W : ℝ → ℂ) (t α : ℝ) (hα : α < 1/2) (hb : BddAbove (weightedValues W α)) :
    Summable (fun x : Nat.Primes × Nat => ‖weight W t x.1 (x.2+1)‖) ∧
      ‖∑' x : Nat.Primes × Nat, weight W t x.1 (x.2+1)‖ ≤
        Real.exp (-α*t) * (∑' p, rTerm (-α) p) * sSup (weightedValues W α) := by
  obtain ⟨hs,he⟩ := tail_summable α hα
  let C := Real.exp (-α*t)*sSup (weightedValues W α)
  have hmajor : Summable (fun x : Nat.Primes × Nat => C * major α x.1 (x.2+1)) := hs.mul_left C
  have hle (x : Nat.Primes × Nat) : ‖weight W t x.1 (x.2+1)‖ ≤ C * major α x.1 (x.2+1) := weight_bound W t α hb _ _
  have hsum : Summable (fun x : Nat.Primes × Nat => ‖weight W t x.1 (x.2+1)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  have h := hsum.tsum_le_tsum hle hmajor
  rw [tsum_mul_left,he] at h
  exact h.trans_eq (by dsimp [C]; ring)

end CFPPower

namespace CFPPower
open MeasureTheory Complex Set

def line (y : ℝ) : ℂ := 1+(y:ℂ)*Complex.I
def pp (s : ℂ) (x : Nat.Primes × Nat) : ℂ := PDCSplit.powerTerm s x.1 x.2
def invTerm (T : ℂ → ℂ) (t y : ℝ) (x : Nat.Primes × Nat) : ℂ :=
  pp (1+line y) x * T (line y) * Complex.exp (line y * (t:ℂ))

lemma pp_exp (s : ℂ) (p : Nat.Primes) (j : Nat) :
    pp s (p,j) = (ell p:ℂ) * Complex.exp (-(s * (v p j:ℂ))) := by
  have hp : 0 < (p.val:ℝ) := by linarith [PDCNormal.prime_ge p]
  unfold pp PDCSplit.powerTerm PDCSplit.logPrime ell v
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    div_eq_mul_inv, ← Complex.exp_neg, ← Complex.ofReal_log hp.le]
  simp only [ell]
  congr 2 <;> push_cast <;> ring

lemma pp_sum (s : ℂ) (hs : 1 < s.re) :
    Summable (fun x : Nat.Primes × Nat => ‖pp s x‖) ∧
      (∑' x : Nat.Primes × Nat, pp s x) = -logDeriv riemannZeta s := by
  obtain ⟨ha,hb⟩ := EneZetaPrimePower.prime_power_sum hs
  change Summable (fun x : Nat.Primes × Nat => ‖pp s x‖) at ha
  refine ⟨ha,?_⟩
  have hf : Summable (pp s) := ha.of_norm
  have hrow (p : Nat.Primes) : Summable (fun j : Nat => pp s (p,j)) := by
    exact hf.comp_injective (show Function.Injective (fun j : Nat => (p,j)) from fun a b hab => congrArg Prod.snd hab)
  rw [hf.tsum_prod' hrow]
  exact hb.symm

lemma pp_norm (s : ℂ) (p : Nat.Primes) (j : Nat) :
    ‖pp s (p,j)‖ = ell p * Real.exp (-s.re * v p j) := by
  rw [pp_exp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ell_nonneg p),Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

lemma pp_norm_line (y : ℝ) (x : Nat.Primes × Nat) :
    ‖pp (1+line y) x‖ = ‖pp 2 x‖ := by
  obtain ⟨p,j⟩ := x
  rw [pp_norm,pp_norm]
  norm_num [line,Complex.mul_re] <;> ring_nf <;> simp

lemma invTerm_split (T : ℂ → ℂ) (t y : ℝ) (p : Nat.Primes) (j : Nat) :
    invTerm T t y (p,j) = (↑(ell p * Real.exp (-v p j)) : ℂ) *
      (T (line y) * Complex.exp (-(line y * ((v p j-t:ℝ):ℂ)))) := by
  rw [invTerm,pp_exp,Complex.ofReal_mul,Complex.ofReal_exp]
  calc
    _ = (ell p:ℂ) * T (line y) * (Complex.exp (-((1+line y)*(v p j:ℂ))) * Complex.exp (line y*(t:ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      have h : -((1+line y)*(v p j:ℂ)) + line y*(t:ℂ) =
          (↑(-v p j) : ℂ) + -(line y * ((v p j-t:ℝ):ℂ)) := by push_cast; ring
      rw [h, Complex.exp_add]
      ring

lemma exp_line_norm (t y : ℝ) : ‖Complex.exp (line y * (t:ℂ))‖ = Real.exp t := by
  rw [Complex.norm_exp]
  simp [line,Complex.mul_re]

lemma invTerm_norm (T : ℂ → ℂ) (t y : ℝ) (x : Nat.Primes × Nat) :
    ‖invTerm T t y x‖ = ‖pp 2 x‖ * Real.exp t * ‖T (line y)‖ := by
  rw [invTerm,norm_mul,norm_mul,pp_norm_line,exp_line_norm]
  ring

set_option maxHeartbeats 1000000 in
lemma inversion (W : ℝ → ℂ) (T : ℂ → ℂ) (t : ℝ)
    (hT : Integrable (fun y : ℝ => T (line y)))
    (hi : ∀ u : ℝ, (∫ y : ℝ, T (line y) * Complex.exp (-(line y*(u:ℂ)))) =
      (2*(Real.pi:ℂ))*W u) :
    Summable (fun x : Nat.Primes × Nat => ‖weight W t x.1 x.2‖) ∧
    (∫ y : ℝ, (-logDeriv riemannZeta (1+line y)) * T (line y) * Complex.exp (line y*(t:ℂ))) =
      (2*(Real.pi:ℂ)) * (∑' x : Nat.Primes × Nat, weight W t x.1 x.2) := by
  have hs : Summable (fun x : Nat.Primes × Nat => ‖pp 2 x‖) := (pp_sum 2 (by norm_num)).1
  have hInt (x : Nat.Primes × Nat) : Integrable (invTerm T t · x) := by
    apply Integrable.mono' (hT.norm.const_mul (‖pp 2 x‖*Real.exp t))
    · unfold invTerm
      have hcont : Continuous (fun y : ℝ => pp (1+line y) x) := by
        obtain ⟨p,j⟩ := x
        simp_rw [pp_exp]
        unfold line
        fun_prop
      apply (hcont.aestronglyMeasurable.mul hT.aestronglyMeasurable).mul
      unfold line
      fun_prop
    · exact Filter.Eventually.of_forall (fun y => le_of_eq (invTerm_norm T t y x))
  have hNormInt (x : Nat.Primes × Nat) :
      (∫ y : ℝ, ‖invTerm T t y x‖) = (‖pp 2 x‖ * Real.exp t) * (∫ y : ℝ, ‖T (line y)‖) := by
    simp_rw [invTerm_norm]
    exact integral_const_mul _ _
  have hSumInt : Summable (fun x : Nat.Primes × Nat => ∫ y : ℝ, ‖invTerm T t y x‖) := by
    simp_rw [hNormInt]
    exact (hs.mul_right _).mul_right _
  have hFixed (x : Nat.Primes × Nat) :
      (∫ y : ℝ, invTerm T t y x) = (2*(Real.pi:ℂ))*weight W t x.1 x.2 := by
    obtain ⟨p,j⟩ := x
    simp_rw [invTerm_split]
    rw [integral_const_mul,hi,weight]
    ring
  have hSumWeight : Summable (fun x : Nat.Primes × Nat => ‖weight W t x.1 x.2‖) := by
    apply ((hSumInt.of_nonneg_of_le (fun x => norm_nonneg (∫ y,invTerm T t y x)) (fun x => norm_integral_le_integral_norm _)).mul_left (‖(2*(Real.pi:ℂ))‖⁻¹)).congr
    intro x
    simp only [hFixed,norm_mul]
    rw [← mul_assoc,inv_mul_cancel₀ (by simp [Real.pi_ne_zero]),one_mul]
  refine ⟨hSumWeight,?_⟩
  have he : ∀ y : ℝ, (∑' x : Nat.Primes × Nat, invTerm T t y x) =
      (-logDeriv riemannZeta (1+line y))*T (line y)*Complex.exp (line y*(t:ℂ)) := by
    intro y
    simp_rw [invTerm,tsum_mul_right]
    rw [(pp_sum _ (by simp [line,Complex.mul_re])).2]
  rw [← integral_congr_ae (Filter.Eventually.of_forall he), ← integral_tsum_of_summable_integral_norm hInt hSumInt]
  simp_rw [hFixed,tsum_mul_left]

end CFPPower
set_option maxHeartbeats 1500000
noncomputable section
namespace CPFRect
open Complex MeasureTheory Filter Set
open scoped Topology Interval
def rect (f : ℂ → ℂ) (l r b t : ℝ) : ℂ :=
  (∫ x in l..r, f (x+b*I)) - (∫ x in l..r, f (x+t*I)) +
    I * (∫ y in b..t, f (r+y*I)) - I * (∫ y in b..t, f (l+y*I))
theorem log_neg_low {z : ℂ} (hz : z.im < 0) : log (-z) = log z + (Real.pi:ℂ)*I := by
  rw [Complex.log,Complex.log,norm_neg,arg_neg_eq_arg_add_pi_of_im_neg hz]
  push_cast
  ring
theorem log_neg_high {z : ℂ} (hz : 0 < z.im) : log (-z) = log z - (Real.pi:ℂ)*I := by
  rw [Complex.log,Complex.log,norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

theorem affine_log (a c : ℂ) (b t : ℝ)
    (h : ∀ x ∈ uIcc b t, a*(x:ℂ)+c ∈ slitPlane) :
    (∫ x in b..t, a/(a*(x:ℂ)+c)) =
      log (a*(t:ℂ)+c)-log (a*(b:ℂ)+c) := by
  have hd (x : ℝ) (hx : x ∈ uIcc b t) :
      HasDerivAt (fun x : ℝ => log (a*(x:ℂ)+c)) (a/(a*(x:ℂ)+c)) x := by
    have hh : HasDerivAt (fun x : ℝ => a*(x:ℂ)+c) a x := by
      simpa using (ofRealCLM.hasDerivAt.const_mul a).add_const c
    exact hh.clog_real (h x hx)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
  have hc : ContinuousOn (fun x : ℝ => a/(a*(x:ℂ)+c)) (uIcc b t) :=
    continuousOn_const.div (by fun_prop) (fun x hx => slitPlane_ne_zero (h x hx))
  exact hc.intervalIntegrable

theorem rect_inv (l r b t : ℝ) (a : ℂ) (hl : l<a.re) (hr : a.re<r)
    (hb : b<a.im) (ht : a.im<t) :
    rect (fun z => (z-a)⁻¹) l r b t = 2*(Real.pi:ℂ)*I := by
  have hbottom := affine_log 1 ((b:ℂ)*I-a) l r (by
    intro x hx
    apply mem_slitPlane_iff.mpr
    right
    simp
    linarith)
  have htop := affine_log 1 ((t:ℂ)*I-a) l r (by
    intro x hx
    apply mem_slitPlane_iff.mpr
    right
    simp
    linarith)
  have hright := affine_log I ((r:ℂ)-a) b t (by
    intro x hx
    apply mem_slitPlane_iff.mpr
    left
    simp
    linarith)
  have hleft := affine_log (-I) (a-(l:ℂ)) b t (by
    intro x hx
    apply mem_slitPlane_iff.mpr
    left
    simp
    linarith)
  have hb' : (∫ x in l..r, ((x:ℂ)+b*I-a)⁻¹) = log ((r:ℂ)+b*I-a)-log ((l:ℂ)+b*I-a) := by
    simpa only [one_mul,one_div,← add_sub_assoc] using hbottom
  have ht' : (∫ x in l..r, ((x:ℂ)+t*I-a)⁻¹) = log ((r:ℂ)+t*I-a)-log ((l:ℂ)+t*I-a) := by
    simpa only [one_mul,one_div,← add_sub_assoc] using htop
  have hr' : I*(∫ y in b..t, ((r:ℂ)+y*I-a)⁻¹) = log ((r:ℂ)+t*I-a)-log ((r:ℂ)+b*I-a) := by
    rw [← intervalIntegral.integral_const_mul]
    convert hright using 2 <;> ring
  have hl' : I*(∫ y in b..t, ((l:ℂ)+y*I-a)⁻¹) = log (-((l:ℂ)+t*I-a))-log (-((l:ℂ)+b*I-a)) := by
    rw [← intervalIntegral.integral_const_mul]
    have he (y : ℝ) : I*((l:ℂ)+y*I-a)⁻¹ = -I/(-I*(y:ℂ)+(a-l)) := by
      rw [div_eq_mul_inv,show -I*(y:ℂ)+(a-l) = -((l:ℂ)+y*I-a) by ring, inv_neg,neg_mul_neg]
    simp_rw [he]
    convert hleft using 2 <;> ring
  unfold rect
  rw [hb',ht',hr',hl',log_neg_high (by simp; linarith),log_neg_low (by simp; linarith)]
  ring

end CPFRect
namespace CPFRect
open Complex MeasureTheory Filter Set
open scoped Topology Interval
def EdgeIntegral (f : ℂ → ℂ) (l r b t : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x+b*I)) volume l r ∧
  IntervalIntegrable (fun x : ℝ => f (x+t*I)) volume l r ∧
  IntervalIntegrable (fun y : ℝ => f (r+y*I)) volume b t ∧
  IntervalIntegrable (fun y : ℝ => f (l+y*I)) volume b t

theorem analytic_edge (g : ℂ → ℂ) (l r b t : ℝ)
    (hg : ∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → AnalyticAt ℂ g z) :
    EdgeIntegral g l r b t := by
  have hc : ContinuousOn g (uIcc l r ×ℂ uIcc b t) := fun z hz => (hg z hz.1 hz.2).continuousAt.continuousWithinAt
  have hb0 : b ∈ uIcc b t := left_mem_uIcc
  have ht0 : t ∈ uIcc b t := right_mem_uIcc
  have hl0 : l ∈ uIcc l r := left_mem_uIcc
  have hr0 : r ∈ uIcc l r := right_mem_uIcc
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    exact ⟨by simpa using hx,by simpa using hb0⟩
  · apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    exact ⟨by simpa using hx,by simpa using ht0⟩
  · apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    exact ⟨by simpa using hr0,by simpa using hx⟩
  · apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    exact ⟨by simpa using hl0,by simpa using hx⟩

theorem inv_edge (a : ℂ) (l r b t : ℝ) (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t) :
    EdgeIntegral (fun z => (z-a)⁻¹) l r b t := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    apply ContinuousOn.inv₀ (by fun_prop)
  · intro x hx
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro x hx
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro x hx
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro x hx
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem edge_add {f g : ℂ → ℂ} {l r b t : ℝ} (hf : EdgeIntegral f l r b t) (hg : EdgeIntegral g l r b t) :
    EdgeIntegral (fun z => f z+g z) l r b t :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.1.add hg.2.2.1,hf.2.2.2.add hg.2.2.2⟩
theorem edge_mul {f : ℂ → ℂ} {l r b t : ℝ} (c : ℂ) (hf : EdgeIntegral f l r b t) :
    EdgeIntegral (fun z => c*f z) l r b t :=
  ⟨hf.1.const_mul c,hf.2.1.const_mul c,hf.2.2.1.const_mul c,hf.2.2.2.const_mul c⟩
theorem rect_add {f g : ℂ → ℂ} {l r b t : ℝ} (hf : EdgeIntegral f l r b t) (hg : EdgeIntegral g l r b t) :
    rect (fun z => f z+g z) l r b t = rect f l r b t + rect g l r b t := by
  unfold rect
  rw [intervalIntegral.integral_add hf.1 hg.1,intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring
theorem rect_mul (c : ℂ) (f : ℂ → ℂ) (l r b t : ℝ) :
    rect (fun z => c*f z) l r b t = c*rect f l r b t := by
  unfold rect
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem rect_analytic (g : ℂ → ℂ) (l r b t : ℝ)
    (hg : ∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → AnalyticAt ℂ g z) :
    rect g l r b t = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ((l:ℂ)+b*I) ((r:ℂ)+t*I)
  simpa [rect,smul_eq_mul] using h (by
    intro z hz
    apply (hg z ?_ ?_).differentiableAt.differentiableWithinAt
    · simpa using hz.1
    · simpa using hz.2)

theorem finite_principal (g : ℂ → ℂ) (P : Finset ℂ) (c : ℂ → ℂ) (l r b t : ℝ)
    (hg : ∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → AnalyticAt ℂ g z)
    (hP : ∀ a ∈ P, l<a.re ∧ a.re<r ∧ b<a.im ∧ a.im<t) :
    EdgeIntegral (fun z => g z + ∑ a ∈ P, c a*(z-a)⁻¹) l r b t ∧
      rect (fun z => g z + ∑ a ∈ P, c a*(z-a)⁻¹) l r b t =
        (2*(Real.pi:ℂ)*I)*∑ a ∈ P, c a := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simpa using And.intro (analytic_edge g l r b t hg) (rect_analytic g l r b t hg)
  | @insert a P ha ih =>
    obtain ⟨hi,hr⟩ := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
    obtain ⟨h1,h2,h3,h4⟩ := hP a (Finset.mem_insert_self _ _)
    have he := edge_mul (c a) (inv_edge a l r b t h1 h2 h3 h4)
    have hf : (fun z => g z + ∑ x ∈ insert a P,c x*(z-x)⁻¹) =
      (fun z => (g z + ∑ x ∈ P,c x*(z-x)⁻¹)+ c a*(z-a)⁻¹) := by
      funext z
      rw [Finset.sum_insert ha]
      ring
    rw [hf]
    refine ⟨edge_add hi he,?_⟩
    rw [rect_add hi he,hr,rect_mul,rect_inv l r b t a h1 h2 h3 h4,Finset.sum_insert ha]
    ring

end CPFRect
namespace CPFRect
open Complex MeasureTheory Filter Set
open scoped Topology Interval

theorem regularize (F : ℂ → ℂ) (P : Finset ℂ) (c : ℂ → ℂ) (l r b t : ℝ)
    (hP : ∀ a ∈ P, l<a.re ∧ a.re<r ∧ b<a.im ∧ a.im<t)
    (hReg : ∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → z ∉ P → AnalyticAt ℂ F z)
    (hLoc : ∀ a ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a*(z-a)⁻¹+g z) :
    ∃ g : ℂ → ℂ, (∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → AnalyticAt ℂ g z) ∧
      ∀ z : ℂ, z ∉ P → F z = g z + ∑ a ∈ P,c a*(z-a)⁻¹ := by
  classical
  choose G hGa hGe using hLoc
  let g : ℂ → ℂ := fun z => if hz : z∈P then
    G z hz z - ∑ a ∈ P.erase z,c a*(z-a)⁻¹
    else F z - ∑ a ∈ P,c a*(z-a)⁻¹
  have ha (S : Finset ℂ) (z : ℂ) (hz : z∉S) :
      AnalyticAt ℂ (fun w => ∑ a ∈ S,c a*(w-a)⁻¹) z := by
    refine Finset.analyticAt_fun_sum S (fun a ha => ?_)
    have hne : z-a≠0 := sub_ne_zero.mpr fun e => hz (e ▸ ha)
    exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hne)
  refine ⟨g,?_,?_⟩
  · intro z hz1 hz2
    by_cases hz : z∈P
    · have hA := (hGa z hz).sub (ha (P.erase z) z (by simp))
      apply hA.congr
      have hnear : ∀ᶠ w in 𝓝 z, w ∉ P.erase z := by
        exact (P.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hE := eventually_nhdsWithin_iff.mp (hGe z hz)
      filter_upwards [hnear,hE] with w hw hwe
      by_cases h : w=z
      · subst w
        simp [g,hz]
      · have hwP : w∉P := fun hwp => hw (Finset.mem_erase.mpr ⟨h,hwp⟩)
        have hf := hwe (show w∈({z}:Set ℂ)ᶜ by simpa using h)
        have hsum : ∑ a ∈ P,c a*(w-a)⁻¹ = c z*(w-z)⁻¹ + ∑ a ∈ P.erase z,c a*(w-a)⁻¹ := by
          calc
            _ = ∑ a ∈ insert z (P.erase z),c a*(w-a)⁻¹ := by rw [Finset.insert_erase hz]
            _ = _ := Finset.sum_insert (by simp)
        change G z hz w - (∑ a ∈ P.erase z,c a*(w-a)⁻¹) = g w
        simp only [g, dif_neg hwP,hf,hsum]
        ring
    · apply ((hReg z hz1 hz2 hz).sub (ha P z hz)).congr
      have hnear : ∀ᶠ w in 𝓝 z, w∉P := P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
      filter_upwards [hnear] with w hw
      simp [g,hw]
  · intro z hz
    simp [g,hz]

theorem finite_residue (F : ℂ → ℂ) (P : Finset ℂ) (c : ℂ → ℂ) (l r b t : ℝ)
    (hlr : l≤r) (hbt : b≤t)
    (hP : ∀ a ∈ P, l<a.re ∧ a.re<r ∧ b<a.im ∧ a.im<t)
    (hReg : ∀ z : ℂ, z.re ∈ uIcc l r → z.im ∈ uIcc b t → z ∉ P → AnalyticAt ℂ F z)
    (hLoc : ∀ a ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a*(z-a)⁻¹+g z) :
    rect F l r b t = (2*(Real.pi:ℂ)*I)*∑ a ∈ P,c a := by
  obtain ⟨g,hg,he⟩ := regularize F P c l r b t hP hReg hLoc
  obtain ⟨hi,hrect⟩ := finite_principal g P c l r b t hg hP
  have h1 (x : ℝ) : (x+b*I:ℂ)∉P := by
    intro h
    have := (hP _ h).2.2.1
    simp at this
  have h2 (x : ℝ) : (x+t*I:ℂ)∉P := by
    intro h
    have := (hP _ h).2.2.2
    simp at this
  have h3 (y : ℝ) : (r+y*I:ℂ)∉P := by
    intro h
    have := (hP _ h).2.1
    simp at this
  have h4 (y : ℝ) : (l+y*I:ℂ)∉P := by
    intro h
    have := (hP _ h).1
    simp at this
  unfold rect at *
  have hh1 := funext (fun x : ℝ => he _ (h1 x))
  have hh2 := funext (fun x : ℝ => he _ (h2 x))
  have hh3 := funext (fun y : ℝ => he _ (h3 y))
  have hh4 := funext (fun y : ℝ => he _ (h4 y))
  rw [hh1,hh2,hh3,hh4]
  exact hrect
end CPFRect
noncomputable section
namespace CPFShift
open Complex MeasureTheory Filter Set
open scoped Topology Interval

def F (W : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  -logDeriv riemannZeta (1+z) * W z * exp (z*(t:ℂ))

theorem horizontal_zero (G : ℂ → ℂ) (l r : ℝ) (hlr : l≤r) (h : ℕ→ℝ) (δ : ℕ→ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, ∀ x ∈ Icc l r, ‖G (x+h i*I)‖ ≤ δ i) :
    Tendsto (fun i => ∫ x in l..r, G (x+h i*I)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a:=fun i => δ i*(r-l)) ?_ ?_
  · filter_upwards [hb] with i hi
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=l) (b:=r) (f:=fun x => G (x+h i*I)) (C:=δ i) (fun x hx => hi x (by
      rw [uIoc_of_le hlr] at hx
      exact ⟨hx.1.le,hx.2⟩))
    simpa [abs_of_nonneg (sub_nonneg.mpr hlr)] using hh
  · simpa using hδ.mul tendsto_const_nhds

theorem vertical_limit (G : ℂ → ℂ) (a : ℝ) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hi : Integrable (fun y : ℝ => G (a+y*I))) :
    Tendsto (fun i => ∫ y in -h i..h i, G (a+y*I)) atTop (𝓝 (∫ y : ℝ, G (a+y*I))) :=
  intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp hh) hh

theorem shift_limit (G : ℂ → ℂ) (l r : ℝ) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hl : Integrable (fun y : ℝ => G (l+y*I))) (hr : Integrable (fun y : ℝ => G (r+y*I)))
    (hb : Tendsto (fun i => ∫ x in l..r, G (x+(-h i:ℝ)*I)) atTop (𝓝 0))
    (ht : Tendsto (fun i => ∫ x in l..r, G (x+h i*I)) atTop (𝓝 0))
    (s : ℕ → ℂ) (S : ℂ) (hs : Tendsto s atTop (𝓝 S))
    (he : ∀ᶠ i in atTop,
      (∫ x in l..r, G (x+(-h i:ℝ)*I)) - (∫ x in l..r, G (x+h i*I)) +
        I*(∫ y in -h i..h i, G (r+y*I)) - I*(∫ y in -h i..h i, G (l+y*I)) =
          2*(Real.pi:ℂ)*I*s i) :
    (∫ y : ℝ, G (r+y*I))/(2*(Real.pi:ℂ)) =
      S + (∫ y : ℝ, G (l+y*I))/(2*(Real.pi:ℂ)) := by
  have hleft := ((hb.sub ht).add ((vertical_limit G r h hh hr).const_mul I)).sub ((vertical_limit G l h hh hl).const_mul I)
  have hright := hs.const_mul (2*(Real.pi:ℂ)*I)
  have hEq := tendsto_nhds_unique_of_eventuallyEq hleft hright he
  simp only [sub_self,zero_add] at hEq
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  let R := ∫ y : ℝ, G (r+y*I)
  let L := ∫ y : ℝ, G (l+y*I)
  change I*R-I*L=2*(Real.pi:ℂ)*I*S at hEq
  have h' : I*(R-L)=I*(2*(Real.pi:ℂ)*S) := by rw [mul_sub,hEq]; ring
  have heq := mul_left_cancel₀ hI h'
  change R/(2*(Real.pi:ℂ)) = S+L/(2*(Real.pi:ℂ))
  have hp2 : (2:ℂ)*(Real.pi:ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp
  apply (div_eq_iff hp2).mpr
  rw [add_mul,div_mul_cancel₀ _ hp2]
  linear_combination heq

theorem left_bound (W : ℂ → ℂ) (t K : ℝ) (A : Nat) (hK : 0<K)
    (hbound : ∀ y : ℝ, ‖logDeriv riemannZeta (-(1/2:ℂ)+y*I)‖ ≤ K*(1+|y|)^A)
    (hi : Integrable (fun y : ℝ => (1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖)) :
    ‖(∫ y : ℝ, F W t (-(3/2:ℂ)+y*I))/(2*(Real.pi:ℂ))‖ ≤
      (K/(2*Real.pi))*Real.exp (-3*t/2)*(∫ y : ℝ, (1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖) := by
  have hb : ∀ y : ℝ, ‖F W t (-(3/2:ℂ)+y*I)‖ ≤
      K*Real.exp (-3*t/2)*((1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖) := by
    intro y
    unfold F
    rw [show 1+(-(3/2:ℂ)+y*I)=-(1/2:ℂ)+y*I by ring]
    simp only [norm_mul,norm_neg,norm_exp]
    have he : ((-(3/2:ℂ)+y*I)*(t:ℂ)).re = -3*t/2 := by norm_num [Complex.mul_re,Complex.div_re]; ring
    rw [he]
    calc
      _ ≤ K*(1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖*Real.exp (-3*t/2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)) (Real.exp_pos _).le
      _ = _ := by ring
  have h := MeasureTheory.norm_integral_le_of_norm_le (hi.const_mul (K*Real.exp (-3*t/2))) (Eventually.of_forall hb)
  rw [integral_const_mul] at h
  rw [norm_div, norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hp : 0<2*Real.pi := by positivity
  apply (div_le_iff₀ hp).mpr
  let M : ℝ := ∫ y : ℝ, (1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖
  change ‖∫ y : ℝ, F W t (-(3/2:ℂ)+y*I)‖ ≤ K*Real.exp (-3*t/2)*M at h
  change ‖∫ y : ℝ, F W t (-(3/2:ℂ)+y*I)‖ ≤ (K/(2*Real.pi)*Real.exp (-3*t/2)*M)*(2*Real.pi)
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

end CPFShift
namespace CPFShift
open Complex MeasureTheory Filter Set
open scoped Topology Interval
theorem horizontal_F_bound (W : ℂ → ℂ) (t C D : ℝ) (N : Nat) (ht : 0≤t) (hC : 0≤C) (hD : 0≤D)
    (x y : ℝ) (hx : x≤1)
    (hζ : ‖logDeriv riemannZeta (1+(x+y*I))‖≤C*(1+|y|)^N)
    (hW : ‖W (x+y*I)‖≤D/(1+|y|)^(N+1)) :
    ‖F W t (x+y*I)‖≤C*D*Real.exp t/(1+|y|) := by
  have hp : 0 < 1+|y| := by positivity
  have he : ((x+y*I)*(t:ℂ)).re = x*t := by simp [Complex.mul_re]
  unfold F
  simp only [norm_mul,norm_neg,norm_exp]
  rw [he]
  calc
    _ ≤ (C*(1+|y|)^N)*(D/(1+|y|)^(N+1))*Real.exp (x*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hζ hW (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
    _ ≤ (C*(1+|y|)^N)*(D/(1+|y|)^(N+1))*Real.exp t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp
theorem horizontal_F_zero (W : ℂ → ℂ) (t C D : ℝ) (N : Nat) (ht : 0≤t) (hC : 0≤C) (hD : 0≤D)
    (h : Nat → ℝ) (hh : Tendsto (fun i => |h i|) atTop atTop)
    (hζ : ∀ᶠ i in atTop, ∀ x ∈ Icc (-(3/2:ℝ)) 1,
      ‖logDeriv riemannZeta (1+(x+h i*I))‖≤C*(1+|h i|)^N)
    (hW : ∀ x ∈ Icc (-(3/2:ℝ)) 1, ∀ y : ℝ, ‖W (x+y*I)‖≤D/(1+|y|)^(N+1)) :
    Tendsto (fun i => ∫ x in -(3/2:ℝ)..1, F W t (x+h i*I)) atTop (𝓝 0) := by
  let δ : Nat→ℝ := fun i => C*D*Real.exp t/(1+|h i|)
  have hden : Tendsto (fun i => 1+|h i|) atTop atTop := tendsto_atTop_mono (fun i => by linarith) hh
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  apply horizontal_zero _ _ _ (by norm_num) h δ hδ
  filter_upwards [hζ] with i hi x hx
  exact horizontal_F_bound W t C D N ht hC hD x (h i) hx.2 (hi x hx) (hW x hx (h i))
end CPFShift
namespace CPFShift
open Complex MeasureTheory Filter Set
open scoped Topology Interval
theorem good_sequence :
    ∃ (C : ℝ) (N : Nat) (h : Nat → ℝ), 0<C ∧
      Tendsto h atTop atTop ∧ (∀ i, 0<h i) ∧
      ∀ i, ∀ x ∈ Icc (-(3/2:ℝ)) 1, ∀ y : ℝ, y=h i ∨ y= -h i →
        riemannZeta (1+(x+y*I)) ≠ 0 ∧
        ‖logDeriv riemannZeta (1+(x+y*I))‖ ≤ C*(1+|y|)^N := by
  obtain ⟨_,⟨T₀,hT₀,hgood⟩,horiz,_,_⟩ := ZetaContourBounds
  obtain ⟨C,N,T₁,hC,hT₁,hhor⟩ := horiz (-(1/2:ℝ)) 2 (by norm_num)
  let T : Nat → ℝ := fun i => (i:ℝ)+max T₀ T₁
  have hT (i : Nat) : T₀≤T i := by dsimp [T]; linarith [le_max_left T₀ T₁, Nat.cast_nonneg (α:=ℝ) i]
  have hT' (i : Nat) : T₁≤T i := by dsimp [T]; linarith [le_max_right T₀ T₁, Nat.cast_nonneg (α:=ℝ) i]
  choose h hg using fun i => hgood (T i) (hT i)
  have htend : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (f:=fun i : Nat => (i:ℝ)) (fun i => ?_) tendsto_natCast_atTop_atTop
    dsimp [T]
    linarith [le_max_left T₀ T₁,hT₀]
  have hh : Tendsto h atTop atTop := tendsto_atTop_mono (fun i => (hg i).1.1) htend
  have hp (i : Nat) : 0<h i := by linarith [(hg i).1.1,hT i,hT₀]
  refine ⟨C,N,h,hC,hh,hp,?_⟩
  intro i x hx y hy
  let s : ℂ := 1+(x+y*I)
  have hs : s.re ∈ Icc (-(1/2:ℝ)) 2 := by
    change (-(1/2:ℝ)) ≤ s.re ∧ s.re≤2
    simp [s]
    constructor <;> linarith [hx.1,hx.2]
  have him : s.im=h i ∨ s.im= -h i := by simpa [s] using hy
  obtain ⟨_,hn,_,hb⟩ := hhor (T i) (h i) (hT' i) (hg i) s hs him
  refine ⟨hn,hb.trans ?_⟩
  have he : |y|=h i := by rcases hy with h'|h' <;> rw [h'] <;> simp [abs_of_pos (hp i)]
  rw [he]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hT i,hT₀]) (by linarith [(hg i).1.1]) _) hC.le
end CPFShift
namespace CPFShift
open Complex Filter Set
open scoped Topology
theorem weighted_local {f w g : ℂ → ℂ} {a c : ℂ}
    (hw : AnalyticAt ℂ w a) (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ z in 𝓝[≠] a, f z = c/(z-a)+g z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧
      ∀ᶠ z in 𝓝[≠] a, f z*w z = (c*w a)*(z-a)⁻¹+G z := by
  refine ⟨fun z => c*dslope w a z+g z*w z, (analyticAt_const.mul (hw.dslope a)).add (hg.mul hw),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with z hz hne
  rw [hz,dslope_of_ne _ hne,slope_def_field,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem at_zero (W : ℂ → ℂ) (hW : AnalyticAt ℂ W 0) (t : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      F W t z = W 0 * (z-0)⁻¹+G z := by
  obtain ⟨g,hg,he⟩ := PDCLocal.at_zero
  have hw : AnalyticAt ℂ (fun z => W z*exp (z*(t:ℂ))) 0 := hW.mul (by fun_prop)
  obtain ⟨G,hG,hE⟩ := weighted_local hw hg (a:=0) (c:=1) (by simpa using he)
  refine ⟨G,hG,?_⟩
  filter_upwards [hE] with z hz
  simpa [F,PDCLocal.shifted,mul_assoc] using hz

theorem at_zeta_zero (W : ℂ → ℂ) (t : ℝ) (ρ : ℂ) (hρ : ρ≠1)
    (hz : riemannZeta ρ=0) (hW : AnalyticAt ℂ W (ρ-1)) :
    ∃ m : Nat, 0<m ∧ analyticOrderAt riemannZeta ρ = (m:ENat) ∧
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G (ρ-1) ∧ ∀ᶠ z in 𝓝[≠] (ρ-1),
      F W t z = (-(m:ℂ)*W (ρ-1)*exp ((ρ-1)*(t:ℂ))) * (z-(ρ-1))⁻¹+G z := by
  obtain ⟨m,hm,ha,g,hg,he⟩ := PDCLocal.at_zeta_zero ρ hρ hz
  have hw : AnalyticAt ℂ (fun z => W z*exp (z*(t:ℂ))) (ρ-1) := hW.mul (by fun_prop)
  obtain ⟨G,hG,hE⟩ := weighted_local hw hg he
  exact ⟨m,hm,ha,G,hG,by filter_upwards [hE] with z hz using by simpa [F,PDCLocal.shifted,mul_assoc] using hz⟩
end CPFShift
namespace CPFShift
open Complex MeasureTheory Filter Set
open scoped Topology Interval
theorem all_power_bound (W : ℂ → ℂ) (t K : ℝ) (A : Nat) (hK : 0<K)
    (hbound : ∀ y : ℝ, ‖logDeriv riemannZeta (-(1/2:ℂ)+y*I)‖ ≤ K*(1+|y|)^A)
    (hi : Integrable (fun y : ℝ => (1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖))
    (Powers S : ℂ)
    (hshift : (∫ y : ℝ, F W t (1+y*I))/(2*(Real.pi:ℂ)) =
      S + (∫ y : ℝ, F W t (-(3/2:ℂ)+y*I))/(2*(Real.pi:ℂ)))
    (hinv : Powers = (∫ y : ℝ, F W t (1+y*I))/(2*(Real.pi:ℂ))) :
    ‖Powers-S‖ ≤ (K/(2*Real.pi))*Real.exp (-3*t/2)*
        (∫ y : ℝ, (1+|y|)^A*‖W (-(3/2:ℂ)+y*I)‖) := by
  rw [hinv,hshift,add_sub_cancel_left]
  exact left_bound W t K A hK hbound hi
end CPFShift

noncomputable section
set_option maxHeartbeats 2500000
namespace CPFAssembly
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators Interval
abbrev Zero := CPFZeros.Zero
abbrev Xi := CPFZeros.Xi
def zeroTerm (W : ℝ→ℂ) (t : ℝ) (ρ : Zero) := (CPFZeros.mult ρ.val : ℂ)*CPEWeight.WT W (ρ.val-1)*Complex.exp ((ρ.val-1)*(t:ℂ))
def M (A : Nat) (W : ℝ→ℂ) := ∫ y : ℝ, (1+|y|)^A*‖CPEWeight.WT W (-(3/2:ℂ)+y*I)‖

theorem rapid (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (A : ℝ) (N : Nat) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, |z.re|≤A → ‖CPEWeight.WT W z‖ ≤ C/(1+‖z‖)^N := by
  obtain ⟨B,hB,hb⟩ := (CPEWeight.regular W hW).2.2.2.1 A 0
  obtain ⟨D,hD,hd⟩ := (CPEWeight.regular W hW).2.2.2.1 A N
  refine ⟨2^N*max B D,by positivity,?_⟩
  intro z hz
  have hp : 0 < (1+‖z‖)^N := by positivity
  apply (le_div_iff₀ hp).mpr
  by_cases h : ‖z‖≤1
  · have hh : (1+‖z‖)^N≤2^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hW' : ‖CPEWeight.WT W z‖≤max B D := (by simpa using (hb z hz).trans (le_max_left B D))
    calc
      _ ≤ max B D*2^N := mul_le_mul hW' hh (by positivity) (by positivity)
      _ = _ := by ring
  · have hz1 : 1≤‖z‖ := le_of_lt (lt_of_not_ge h)
    have hh : (1+‖z‖)^N≤(2*‖z‖)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖CPEWeight.WT W z‖*(2*‖z‖)^N := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2^N*(‖z‖^N*‖CPEWeight.WT W z‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hd z hz).trans (le_max_right B D)) (by positivity)

theorem zero_summable (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) (ht : 0≤t) :
    Summable (fun ρ : Zero => ‖zeroTerm W t ρ‖) := by
  obtain ⟨C,hC,hc⟩ := rapid W hW 1 4
  apply CPFZeros.weighted_summable _ (fun _ => norm_nonneg _) (16*C) (by positivity)
  intro ρ
  have hstrip := CPFZeros.strip_open ρ.property
  have hre : |(ρ.val-1).re|≤1 := by simp only [sub_re,one_re]; rw [abs_le]; constructor <;> linarith [hstrip.1,hstrip.2]
  have hh := hc (ρ.val-1) hre
  have hnorm : 1+‖ρ.val‖ ≤ 2*(1+‖ρ.val-1‖) := by
    have h := norm_add_le (ρ.val-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith [norm_nonneg (ρ.val-1)]
  have he : ‖exp ((ρ.val-1)*(t:ℂ))‖ ≤ 1 := by
    rw [norm_exp,Real.exp_le_one_iff]
    simp [Complex.mul_re]
    nlinarith [hstrip.2]
  unfold zeroTerm
  simp only [norm_mul,Complex.norm_natCast]
  have hz : ‖CPEWeight.WT W (ρ.val-1)‖≤(16*C)/(1+‖ρ.val‖)^4 := by
    apply hh.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hpow := pow_le_pow_left₀ (show 0≤1+‖ρ.val‖ by positivity) hnorm 4
    rw [mul_pow] at hpow
    norm_num at hpow
    nlinarith [mul_le_mul_of_nonneg_left hpow hC]
  calc
    _ ≤ (CPFZeros.mult ρ.val:ℝ)*((16*C)/(1+‖ρ.val‖)^4)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity)) he (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem cut_finite (h : ℝ) : {ρ : Zero | |ρ.val.im|<h}.Finite := by
  classical
  obtain ⟨C,hC,hL⟩ := XiContourAssembly.local_exists
  let R := max 2 (1+|h|)
  obtain ⟨_,Z,hZ,_,_,_⟩ := hL R (le_max_left _ _)
  apply Set.Finite.of_injOn (t:=↑Z) ?_ (fun _ _ _ _ hh => Subtype.ext hh) Z.finite_toSet
  intro ρ hρ
  apply (hZ ρ.val).2
  refine ⟨ρ.property,?_⟩
  have hs := CPFZeros.strip_open ρ.property
  have hn := norm_le_abs_re_add_abs_im ρ.val
  have hR := le_max_right 2 (1+|h|)
  rw [abs_of_pos hs.1] at hn
  change |ρ.val.im|<h at hρ
  linarith [le_abs_self h,le_max_left (2:ℝ) (1+|h|)]

def cut (h : ℝ) : Finset Zero := (cut_finite h).toFinset
theorem mem_cut (h : ℝ) (ρ : Zero) : ρ∈cut h ↔ |ρ.val.im|<h := Set.Finite.mem_toFinset _

theorem cut_tendsto (h : Nat→ℝ) (hh : Tendsto h atTop atTop) : Tendsto (fun i=>cut (h i)) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  have h1 : ∀ᶠ i in atTop, ∀ ρ ∈ S, |ρ.val.im|<h i := by
    rw [Filter.eventually_all_finset]
    intro ρ hρ
    exact hh.eventually (eventually_gt_atTop _)
  filter_upwards [h1] with i hi
  intro ρ hρ
  exact (mem_cut _ _).2 (hi ρ hρ)

def poles (h : ℝ) : Finset ℂ := insert 0 ((cut h).image (fun ρ => ρ.val-1))
def coeff (W : ℝ→ℂ) (t : ℝ) (a : ℂ) : ℂ :=
  if a=0 then CPEWeight.WT W 0 else
    -(CPFZeros.mult (a+1):ℂ)*CPEWeight.WT W a*exp (a*(t:ℂ))

theorem sum_poles (W : ℝ→ℂ) (t h : ℝ) :
    ∑ a ∈ poles h, coeff W t a = CPEWeight.WT W 0 - ∑ ρ ∈ cut h, zeroTerm W t ρ := by
  classical
  have hzero : (0:ℂ)∉(cut h).image (fun ρ=>ρ.val-1) := by
    intro hh
    obtain ⟨ρ,_,he⟩ := Finset.mem_image.mp hh
    exact CPFZeros.zeta_ne_one ρ (sub_eq_zero.mp he)
  rw [poles,Finset.sum_insert hzero,Finset.sum_image (fun ρ _ σ _ hs => Subtype.ext (sub_left_inj.mp hs))]
  simp only [coeff,if_pos rfl]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have he : ρ.val-1≠0 := sub_ne_zero.mpr (CPFZeros.zeta_ne_one ρ)
  unfold zeroTerm
  simp [he,sub_add_cancel,mul_assoc]

end CPFAssembly
namespace CPFAssembly
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators Interval
theorem finite_contour (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t h : ℝ) (hh : 0<h)
    (horiz : ∀ x ∈ Icc (-(3/2:ℝ)) 1, ∀ y : ℝ, y=h ∨ y= -h → riemannZeta (1+(x+y*I))≠0) :
    CPFRect.rect (CPFShift.F (CPEWeight.WT W) t) (-(3/2:ℝ)) 1 (-h) h =
      (2*(Real.pi:ℂ)*I)*(CPEWeight.WT W 0 - ∑ ρ ∈ cut h,zeroTerm W t ρ) := by
  classical
  rw [← sum_poles W t h]
  apply CPFRect.finite_residue _ _ _ _ _ _ _ (by norm_num) (by linarith)
  · intro a ha
    rw [poles,Finset.mem_insert] at ha
    rcases ha with rfl|ha
    · simp; linarith
    · obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ha
      have hs := CPFZeros.strip_open ρ.property
      have hc := (mem_cut h ρ).mp hρ
      rw [abs_lt] at hc
      simp only [sub_re,sub_im,one_re,one_im,sub_zero]
      exact ⟨by linarith [hs.1],by linarith [hs.2],hc.1,hc.2⟩
  · intro z hzr hzi hz
    have hz0 : z≠0 := fun h => hz (by simp [poles,h])
    have hn : 1+z≠1 := by intro h; apply hz0; linear_combination h
    rw [uIcc_of_le (by norm_num : -(3/2:ℝ)≤1)] at hzr
    rw [uIcc_of_le (by linarith : -h≤h)] at hzi
    have hζ : riemannZeta (1+z)≠0 := by
      intro hζ
      have hXi := (CPFZeros.zeta_iff (s:=1+z) (by simp; linarith [hzr.1]) hn).mp hζ
      have hband : |z.im|<h := by
        rw [abs_lt]
        constructor
        · by_contra! hn'
          have he : z.im = -h := le_antisymm hn' hzi.1
          have hbad := horiz z.re hzr z.im (Or.inr he)
          rw [Complex.re_add_im] at hbad
          exact hbad hζ
        · by_contra! hn'
          have he : z.im = h := le_antisymm hzi.2 hn'
          have hbad := horiz z.re hzr z.im (Or.inl he)
          rw [Complex.re_add_im] at hbad
          exact hbad hζ
      let ρ : Zero := ⟨1+z,hXi⟩
      have hm : ρ∈cut h := (mem_cut h ρ).mpr (by simpa [ρ] using hband)
      apply hz
      rw [poles]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨ρ,hm,by dsimp [ρ]; ring⟩
    have hA := (CPEWeight.regular W hW).2.2.1 z (mem_univ _)
    exact ((PDCLocal.regular z hn hζ).mul hA).mul (by fun_prop)
  · intro a ha
    rw [poles,Finset.mem_insert] at ha
    rcases ha with rfl|ha
    · simpa [coeff] using CPFShift.at_zero (CPEWeight.WT W) ((CPEWeight.regular W hW).2.2.1 0 (mem_univ _)) t
    · obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨m,hm,hord,g,hg,he⟩ := CPFShift.at_zeta_zero (CPEWeight.WT W) t ρ.val (CPFZeros.zeta_ne_one ρ) (CPFZeros.zeta_zero ρ)
        ((CPEWeight.regular W hW).2.2.1 (ρ.val-1) (mem_univ _))
      have hmult : CPFZeros.mult ρ.val=m := by
        change (analyticOrderAt Xi ρ.val).toNat=m
        rw [CPFZeros.mult_eq,hord]
        simp
      refine ⟨g,hg,?_⟩
      have hne : ρ.val-1≠0 := sub_ne_zero.mpr (CPFZeros.zeta_ne_one ρ)
      simpa [coeff,hne,hmult] using he

theorem left_integrable (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ)
    (A : Nat) (K : ℝ) (hK : 0<K)
    (hbound : ∀ y : ℝ, ‖logDeriv riemannZeta (-(1/2:ℂ)+y*I)‖ ≤ K*(1+|y|)^A) :
    Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (-(3/2:ℂ)+y*I)) := by
  have hleftI : Integrable (fun y : ℝ => (1+|y|)^A*‖CPEWeight.WT W (-(3/2:ℂ)+y*I)‖) := by
    simpa using CPEWeight.regular_vertical W hW (-(3/2:ℝ)) A
  have hReg := CPEWeight.regular W hW
  have hcont : Continuous (CPEWeight.WT W) := continuous_iff_continuousAt.mpr (fun z => (hReg.2.2.1 z (mem_univ _)).continuousAt)
  have hleft : Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (-(3/2:ℂ)+y*I)) := by
    have hM := hleftI.const_mul (K*Real.exp (-3*t/2))
    apply Integrable.mono' hM
    · have hcont' : Continuous (fun y : ℝ => PDCLocal.shifted (-(3/2:ℂ)+y*I)) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        let z : ℂ := -(3/2:ℂ)+y*I
        have h1 : 1+z≠1 := by intro h; have hh := congrArg Complex.re h; norm_num [z] at hh
        have hRe : (1+z).re = -(1/2:ℝ) := by norm_num [z]
        have hζ : riemannZeta (1+z)≠0 := by
          intro h
          have hXi := (CPFZeros.zeta_iff (by rw [hRe]) h1).mp h
          have hpos := (CPFZeros.strip_open hXi).1
          rw [hRe] at hpos
          norm_num at hpos
        have hpath : ContinuousAt (fun y : ℝ => -(3/2:ℂ)+(y:ℂ)*I) y := by fun_prop
        exact ContinuousAt.comp (f:=fun y : ℝ => -(3/2:ℂ)+(y:ℂ)*I) (PDCLocal.regular z h1 hζ).continuousAt hpath
      exact ((hcont'.aestronglyMeasurable.mul (hcont.comp (by fun_prop)).aestronglyMeasurable).mul (by fun_prop))
    · filter_upwards with y
      unfold CPFShift.F
      rw [show 1+(-(3/2:ℂ)+y*I)=-(1/2:ℂ)+y*I by ring]
      simp only [norm_mul,norm_neg,norm_exp]
      have he : ((-(3/2:ℂ)+y*I)*(t:ℂ)).re = -3*t/2 := by norm_num [Complex.mul_re,Complex.div_re]; ring
      rw [he]
      calc
        _ ≤ K*(1+|y|)^A*‖CPEWeight.WT W (-(3/2:ℂ)+y*I)‖*Real.exp (-3*t/2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)) (Real.exp_pos _).le
        _ = _ := by ring
  exact hleft

theorem right_integrable (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) :
    Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (1+y*I)) := by
  have hReg := CPEWeight.regular W hW
  have hcont : Continuous (CPEWeight.WT W) := continuous_iff_continuousAt.mpr (fun z => (hReg.2.2.1 z (mem_univ _)).continuousAt)
  have hWT : Integrable (fun y : ℝ => CPEWeight.WT W (CFPPower.line y)) :=
    CPEWeight.vertical0 W hReg.2.2.1 hReg.2.2.2.1 1
  have hRight : Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (1+y*I)) := by
    have hpp := (CFPPower.pp_sum 2 (by norm_num)).1
    have hmajor := hWT.norm.const_mul ((∑' x : Nat.Primes × Nat, ‖CFPPower.pp 2 x‖)*Real.exp t)
    apply Integrable.mono' hmajor
    · have hcont' : Continuous (fun y : ℝ => PDCLocal.shifted (1+y*I)) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        let z : ℂ := 1+y*I
        have h1 : 1+z≠1 := by intro h; have hh := congrArg Complex.re h; norm_num [z] at hh
        have hζ : riemannZeta (1+z)≠0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num [z])
        have hpath : ContinuousAt (fun y : ℝ => 1+(y:ℂ)*I) y := by fun_prop
        exact ContinuousAt.comp (f:=fun y : ℝ => 1+(y:ℂ)*I) (PDCLocal.regular z h1 hζ).continuousAt hpath
      exact ((hcont'.aestronglyMeasurable.mul (hcont.comp (by fun_prop)).aestronglyMeasurable).mul (by fun_prop))
    · filter_upwards with y
      have hh : 1<(1+CFPPower.line y).re := by simp [CFPPower.line]
      have he := (CFPPower.pp_sum (1+CFPPower.line y) hh).2
      have hs := norm_tsum_le_tsum_norm ((CFPPower.pp_sum (1+CFPPower.line y) hh).1)
      rw [he] at hs
      simp_rw [CFPPower.pp_norm_line] at hs
      unfold CPFShift.F
      change ‖-logDeriv riemannZeta (1+CFPPower.line y)*CPEWeight.WT W (CFPPower.line y)*exp (CFPPower.line y*(t:ℂ))‖ ≤ _
      rw [norm_mul,norm_mul,CFPPower.exp_line_norm]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)
  exact hRight

theorem inv_scalar (J z : ℂ) (hz : z = (1/(2*Real.pi):ℝ) • J) :
    J = (2*(Real.pi:ℂ))*z := by
  have hn : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  rw [hz,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [←mul_assoc,mul_div_cancel₀ _ hn,one_mul]

theorem integral_inversion (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (u : ℝ) :
    (∫ y : ℝ, CPEWeight.WT W (CFPPower.line y)*exp (-(CFPPower.line y*(u:ℂ)))) =
      (2*(Real.pi:ℂ))*W u := by
  have he := CPEWeight.regular_inversion W hW 1 u
  have hi := inv_scalar _ _ he
  have hline : ∀ y : ℝ, CFPPower.line y=((1:ℝ):ℂ)+(y:ℂ)*I := by
    intro y
    simp only [CFPPower.line,Complex.ofReal_one]
  have hf : (fun y : ℝ=> CPEWeight.WT W (CFPPower.line y)*exp (-(CFPPower.line y*(u:ℂ)))) =
      (fun y : ℝ=> CPEWeight.WT W (((1:ℝ):ℂ)+(y:ℂ)*I)*exp (-(((1:ℝ):ℂ)+(y:ℂ)*I)*(u:ℂ))) := by
    funext y
    rw [hline,neg_mul]
  calc
    _ = _ := congrArg (fun f : ℝ→ℂ => ∫ y : ℝ, f y) hf
    _ = _ := hi

theorem power_integral (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) :
    (∑' p : Nat.Primes × Nat, CFPPower.weight W t p.1 p.2) =
      (∫ y : ℝ, CPFShift.F (CPEWeight.WT W) t (1+y*I))/(2*(Real.pi:ℂ)) := by
  have hReg := CPEWeight.regular W hW
  have hWT : Integrable (fun y : ℝ => CPEWeight.WT W (CFPPower.line y)) :=
    CPEWeight.vertical0 W hReg.2.2.1 hReg.2.2.2.1 1
  have hinv := integral_inversion W hW
  have hp := (CFPPower.inversion W (CPEWeight.WT W) t hWT hinv).2
  have hInt : (∫ y : ℝ, CPFShift.F (CPEWeight.WT W) t (1+y*I)) =
      (2*(Real.pi:ℂ)) * (∑' x : Nat.Primes × Nat,CFPPower.weight W t x.1 x.2) := hp
  rw [hInt,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]

theorem strip_decay (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (N : Nat) :
    ∃ D : ℝ, 0≤D ∧ ∀ (x : ℝ) (hx : x ∈ Icc (-(3/2:ℝ)) 1) (y : ℝ),
       ‖CPEWeight.WT W (x+y*I)‖≤D/(1+|y|)^(N+1) := by
  obtain ⟨D,hD,hrapid⟩ := rapid W hW 2 (N+1)
  refine ⟨D,hD,?_⟩
  intro x hx y
  have hre : |(x+y*I:ℂ).re|≤2 := by simp; rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  apply (hrapid _ hre).trans
  apply div_le_div_of_nonneg_left hD (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have him : |y|≤‖(x+y*I:ℂ)‖ := by simpa using Complex.abs_im_le_norm (x+y*I:ℂ)
  linarith

theorem actual_shift (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) (ht : 0≤t)
    (hleft : Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (-(3/2:ℂ)+y*I)))
    (hRight : Integrable (fun y : ℝ => CPFShift.F (CPEWeight.WT W) t (1+y*I))) :
    (∫ y : ℝ, CPFShift.F (CPEWeight.WT W) t (1+y*I))/(2*(Real.pi:ℂ)) =
      (CPEWeight.WT W 0-∑' ρ : Zero,zeroTerm W t ρ) +
       (∫ y : ℝ, CPFShift.F (CPEWeight.WT W) t (-(3/2:ℂ)+y*I))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,N,h,hC,hh,hpos,hζ⟩ := CPFShift.good_sequence
  obtain ⟨D,hD,hWdecay⟩ := strip_decay W hW N
  have hAbs : (fun i => |h i|)=h := funext fun i => abs_of_pos (hpos i)
  have hAbsNeg : (fun i => |-h i|)=h := funext fun i => by rw [abs_neg,abs_of_pos (hpos i)]
  have hbottom := CPFShift.horizontal_F_zero (CPEWeight.WT W) t C D N ht hC.le hD (fun i=> -h i)
    (by rw [hAbsNeg]; exact hh) (Eventually.of_forall (fun i x hx => (hζ i x hx (-h i) (Or.inr rfl)).2)) hWdecay
  have htop := CPFShift.horizontal_F_zero (CPEWeight.WT W) t C D N ht hC.le hD h
    (by rw [hAbs]; exact hh) (Eventually.of_forall (fun i x hx => (hζ i x hx (h i) (Or.inl rfl)).2)) hWdecay
  have hsum := (zero_summable W hW t ht).of_norm
  have hs : Tendsto (fun i=>CPEWeight.WT W 0-∑ ρ∈cut (h i),zeroTerm W t ρ) atTop (𝓝 (CPEWeight.WT W 0-∑' ρ : Zero,zeroTerm W t ρ)) :=
    tendsto_const_nhds.sub (hsum.hasSum.comp (cut_tendsto h hh))
  have hrect : ∀ᶠ i in atTop, CPFRect.rect (CPFShift.F (CPEWeight.WT W) t) (-(3/2:ℝ)) 1 (-h i) (h i) =
      (2*(Real.pi:ℂ)*I)*(CPEWeight.WT W 0-∑ ρ∈cut (h i),zeroTerm W t ρ) :=
    Eventually.of_forall fun i => finite_contour W hW t (h i) (hpos i) (fun x hx y hy => (hζ i x hx y hy).1)
  have hleft' : Integrable (fun y : ℝ=> CPFShift.F (CPEWeight.WT W) t (((-(3/2:ℝ)):ℂ)+y*I)) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat] using hleft
  have hRight' : Integrable (fun y : ℝ=> CPFShift.F (CPEWeight.WT W) t (((1:ℝ):ℂ)+y*I)) := by
    simpa only [Complex.ofReal_one] using hRight
  have hshift := CPFShift.shift_limit (CPFShift.F (CPEWeight.WT W) t) (-(3/2:ℝ)) 1 h hh hleft' hRight' hbottom htop _ _ hs hrect
  simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using hshift

theorem all_power_formula (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) (ht : 0≤t)
    (A : Nat) (K : ℝ) (hK : 0<K)
    (hbound : ∀ y : ℝ, ‖logDeriv riemannZeta (-(1/2:ℂ)+y*I)‖ ≤ K*(1+|y|)^A) :
    ‖(∑' p : Nat.Primes × Nat, CFPPower.weight W t p.1 p.2) -
      (CPEWeight.WT W 0-(∑' ρ : Zero,zeroTerm W t ρ))‖ ≤ K/(2*Real.pi)*Real.exp (-3*t/2)*M A W := by
  have hleftI : Integrable (fun y : ℝ => (1+|y|)^A*‖CPEWeight.WT W (-(3/2:ℂ)+y*I)‖) := by
    simpa using CPEWeight.regular_vertical W hW (-(3/2:ℝ)) A
  have hleft := left_integrable W hW t A K hK hbound
  have hRight := right_integrable W hW t
  have hpower := power_integral W hW t
  have hshift := actual_shift W hW t ht hleft hRight
  exact CPFShift.all_power_bound (CPEWeight.WT W) t K A hK hbound hleftI _ _ hshift hpower

end CPFAssembly
noncomputable section

namespace CFPPower
lemma prime_eq (W : ℝ → ℂ) (t : ℝ) (p : Nat.Primes) :
    weight W t p 0 = (Real.log (p.val:ℝ)/(p.val:ℝ):ℝ) * W (Real.log (p.val:ℝ)-t) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  unfold weight v ell
  simp only [zero_add,Nat.cast_one,one_mul,Real.exp_neg,Real.exp_log hp,div_eq_mul_inv]

end CFPPower


noncomputable section
open Set Filter
open scoped Topology
namespace CFPLower
open CFPPower

lemma shift_inj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1,x.2+1)) := by
  rintro ⟨p,j⟩ ⟨q,k⟩ h
  have hh := Prod.mk.inj h
  exact Prod.ext hh.1 (Nat.succ.inj hh.2)

lemma split_generic {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    (f : Nat.Primes × ℕ → A) (hf : Summable f) :
    (∑' x, f x) - (∑' p : Nat.Primes, f (p,0)) =
    ∑' x : Nat.Primes × ℕ, f (x.1,x.2+1) := by
  have hrow (p : Nat.Primes) : Summable (fun j : ℕ => f (p,j)) := hf.prod_factor p
  have hfirst : Summable (fun p : Nat.Primes => f (p,0)) :=
    hf.comp_injective (show Function.Injective (fun p : Nat.Primes => (p,(0:ℕ))) from fun _ _ h => congrArg Prod.fst h)
  have htail : Summable (fun x : Nat.Primes × ℕ => f (x.1,x.2+1)) := hf.comp_injective shift_inj
  have htailp : Summable (fun p : Nat.Primes => ∑' j : ℕ, f (p,j+1)) := htail.prod
  have he (p : Nat.Primes) : (∑' j, f (p,j)) = f (p,0) + ∑' j, f (p,j+1) := (hrow p).tsum_eq_zero_add
  calc
    _ = (∑' p : Nat.Primes, ∑' j : ℕ, f (p,j)) - (∑' p : Nat.Primes, f (p,0)) := by rw [hf.tsum_prod]
    _ = (∑' p : Nat.Primes, (f (p,0) + ∑' j : ℕ, f (p,j+1))) - (∑' p : Nat.Primes, f (p,0)) :=
      congrArg (fun a => a - (∑' p : Nat.Primes, f (p,0))) (tsum_congr he)
    _ = _ := by rw [hfirst.tsum_add htailp, htail.tsum_prod]; abel

lemma split {W : ℝ → ℂ} {s : ℝ}
    (h : Summable (fun x : Nat.Primes × ℕ => ‖weight W s x.1 x.2‖)) :
    (∑' x : Nat.Primes × ℕ, weight W s x.1 x.2) -
      (∑' p : Nat.Primes, (Real.log (p.val:ℝ)/(p.val:ℝ):ℝ) * W (Real.log (p.val:ℝ)-s)) =
    ∑' x : Nat.Primes × ℕ, weight W s x.1 (x.2+1) := by
  have hs : Summable (fun x : Nat.Primes × ℕ => weight W s x.1 x.2) := h.of_norm
  calc
    _ = (∑' x : Nat.Primes × ℕ, weight W s x.1 x.2) - (∑' p : Nat.Primes, weight W s p 0) := by
      rw [tsum_congr (fun p => prime_eq W s p)]
    _ = _ := split_generic _ hs

def rwgt (W : ℝ → ℝ) (s : ℝ) (p : Nat.Primes) (j : ℕ) : ℝ :=
  ell p * Real.exp (-v p j) * W (v p j-s)

lemma rwgt_eq (W : ℝ → ℝ) (s : ℝ) (p : Nat.Primes) (j : ℕ) :
    weight (fun x => (W x:ℂ)) s p j = (rwgt W s p j : ℂ) := by
  simp [rwgt,weight]

lemma rwgt_nonneg (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (s : ℝ) (p : Nat.Primes) (j : ℕ) :
    0 ≤ rwgt W s p j := mul_nonneg (mul_nonneg (ell_nonneg p) (Real.exp_pos _).le) (hW _)

def pTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma real_tail_norm (f : Nat.Primes × Nat → ℝ) (hf : Summable f) (hn : ∀ x, 0 ≤ f x) (a : Nat.Primes × Nat) :
    f (a.1,a.2+1) ≤ ‖(∑' x : Nat.Primes × Nat, (f x:ℂ)) - ∑' p : Nat.Primes, (f (p,0):ℂ)‖ := by
  have hfc : Summable (fun x => (f x:ℂ)) := Complex.ofRealCLM.summable hf
  have ht : Summable (fun x : Nat.Primes × Nat => f (x.1,x.2+1)) := hf.comp_injective shift_inj
  rw [split_generic (fun x => (f x:ℂ)) hfc,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ∑' x : Nat.Primes × Nat, f (x.1,x.2+1) from tsum_nonneg (fun x => hn (x.1,x.2+1)))]
  exact ht.le_tsum a (fun x _ => hn (x.1,x.2+1))

lemma single_eq (W : ℝ → ℝ) (hW0 : W 0 = 1) (k : ℕ) (hk : 2 ≤ k) :
    rwgt W ((k:ℝ)*Real.log 2) pTwo ((k-2)+1) = Real.log 2 / (2:ℝ)^k := by
  unfold rwgt v ell pTwo
  have hidx : k - 2 + 1 + 1 = k := by omega
  dsimp only [Subtype.val]
  rw [hidx,show ((2:ℕ):ℝ)=2 by norm_num,sub_self,hW0,mul_one,Real.exp_neg]
  have he : Real.exp ((k:ℝ)*Real.log 2) = (2:ℝ)^k := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ)),Real.rpow_natCast]
  rw [he,div_eq_mul_inv]

set_option maxHeartbeats 1000000 in
lemma omitted_ge (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hW0 : W 0 = 1)
    (k : ℕ) (hk : 2 ≤ k)
    (h : Summable (fun x : Nat.Primes × ℕ => ‖weight (fun x => (W x:ℂ)) ((k:ℝ)*Real.log 2) x.1 x.2‖)) :
    Real.log 2 / (2:ℝ)^k ≤ ‖(∑' x : Nat.Primes × ℕ, weight (fun x => (W x:ℂ)) ((k:ℝ)*Real.log 2) x.1 x.2) -
      (∑' p : Nat.Primes, (Real.log (p.val:ℝ)/(p.val:ℝ):ℝ) * (W (Real.log (p.val:ℝ)-(k:ℝ)*Real.log 2):ℂ))‖ := by
  let s := (k:ℝ)*Real.log 2
  let f : Nat.Primes × Nat → ℝ := fun x => rwgt W s x.1 x.2
  have hf : Summable f := by
    have hc : Summable (fun x => (f x:ℂ)) := h.of_norm.congr (fun x => rwgt_eq W s x.1 x.2)
    simpa using Complex.reCLM.summable hc
  have hh := real_tail_norm f hf (fun x => rwgt_nonneg W hW s x.1 x.2) (pTwo,k-2)
  change rwgt W s pTwo (k-2+1) ≤ ‖(∑' x : Nat.Primes × Nat, (rwgt W s x.1 x.2:ℂ)) -
      ∑' p : Nat.Primes, (rwgt W s p 0:ℂ)‖ at hh
  rw [single_eq W hW0 k hk] at hh
  simp_rw [← rwgt_eq, prime_eq] at hh
  exact hh

lemma no_fast_bound (D : ℝ) :
    ¬ ∀ k : ℕ, 2 ≤ k → Real.log 2 / (2:ℝ)^k ≤ D * Real.exp (-3*(k:ℝ)*Real.log 2/2) := by
  intro h
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Tendsto (fun k : ℕ => Real.exp ((k:ℝ)*Real.log 2/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hp).atTop_div_const (by norm_num))
  have hk : ∀ᶠ k : ℕ in atTop, (D / Real.log 2) < Real.exp ((k:ℝ)*Real.log 2/2) :=
    hg.eventually_gt_atTop _
  obtain ⟨k,hk,hk2⟩ := (hk.and (eventually_ge_atTop (2:ℕ))).exists
  have hh := h k hk2
  have hpow : (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
    congr 1
    ring
  rw [hpow,div_eq_mul_inv, ← Real.exp_neg] at hh
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (3*(k:ℝ)*Real.log 2/2)).le
  have hhleft : Real.log 2 * Real.exp (-(↑k * Real.log 2)) * Real.exp (3*(k:ℝ)*Real.log 2/2) =
      Real.log 2 * Real.exp ((k:ℝ)*Real.log 2/2) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hhright : D * Real.exp (-3*(k:ℝ)*Real.log 2/2) * Real.exp (3*(k:ℝ)*Real.log 2/2) = D := by
    rw [mul_assoc,← Real.exp_add,show -3*(k:ℝ)*Real.log 2/2+3*(k:ℝ)*Real.log 2/2=0 by ring,Real.exp_zero,mul_one]
  rw [hhleft,hhright] at hm
  exact (not_lt_of_ge ((le_div_iff₀ hp).2 (by simpa [mul_comm] using hm))) hk

end CFPLower

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace CPFUniformRefute
def Original : Prop :=
let B : _root_.Real → _root_.Real := fun u =>
  _root_.tsum (fun j : _root_.Nat =>
    _root_.Real.exp (-_root_.Real.pi * ((j + 1 : _root_.Nat) : _root_.Real)^2 * u))
let Xi : _root_.Complex → _root_.Complex := fun s =>
  1 / 2 + s * (s - 1) / 2 *
    _root_.MeasureTheory.integral
      (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
        (_root_.Set.Ioi (1 : _root_.Real)))
      (fun u : _root_.Real =>
        (B u : _root_.Complex) *
          ((_root_.Complex.cpow (u : _root_.Complex) (s / 2)) +
            (_root_.Complex.cpow (u : _root_.Complex) ((1 - s) / 2))) /
          (u : _root_.Complex))
let XiZero := {ρ : _root_.Complex // Xi ρ = 0}
let rTerm : _root_.Real → _root_.Nat.Primes → _root_.Real := fun z p =>
  _root_.Real.log (p.val : _root_.Real) *
    _root_.Real.rpow (p.val : _root_.Real) (-2 * (1 + z)) /
    (1 - _root_.Real.rpow (p.val : _root_.Real) (-(1 + z)))
let R : _root_.Real → _root_.Real := fun z => _root_.tsum (rTerm z)
∃ A₀ : _root_.Nat,
  (∃ K : _root_.Real, 0 < K ∧ ∀ y : _root_.Real,
    ‖_root_.logDeriv _root_.riemannZeta
      (-(1 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖ ≤
        K * (1 + |y|)^A₀) ∧
  ∀ α : _root_.Real, 0 < α → α < 1 / 2 →
    ∃ C : _root_.Real, 0 < C ∧
        ∀ W : _root_.Real → _root_.Complex,
          ((_root_.ContDiff _root_.Real ((⊤ : _root_.ENat) : _root_.WithTop _root_.ENat) W ∧ _root_.HasCompactSupport W) ∨
            (∃ a b μ : _root_.Real, ∃ variance : _root_.NNReal, a ≤ b ∧ 0 < variance ∧
              ∀ v : _root_.Real, W v =
                (_root_.MeasureTheory.integral
                  (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
                    (_root_.Set.Icc a b))
                  (fun u : _root_.Real =>
                    _root_.ProbabilityTheory.gaussianPDFReal μ variance (v - u)) :
                  _root_.Complex))) →
          let transformIntegrand : _root_.Complex → _root_.Real → _root_.Complex :=
            fun z v => W v * _root_.Complex.exp (z * (v : _root_.Complex))
          let WTransform : _root_.Complex → _root_.Complex := fun z =>
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume (transformIntegrand z)
          let mIntegrand : _root_.Real → _root_.Real := fun y =>
            (1 + |y|)^A₀ *
              ‖WTransform (-(3 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖
          let M : _root_.Real :=
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume mIntegrand
          let weightedValues := _root_.Set.range
            (fun v : _root_.Real => _root_.Real.exp (α * v) * ‖W v‖)
          (∀ z : _root_.Complex, _root_.MeasureTheory.Integrable
            (transformIntegrand z) _root_.MeasureTheory.MeasureSpace.volume) ∧
          _root_.MeasureTheory.Integrable mIntegrand _root_.MeasureTheory.MeasureSpace.volume ∧
          _root_.Summable (rTerm (-α)) ∧
          _root_.BddAbove weightedValues ∧
          ∀ t : _root_.Real, 0 ≤ t →
            let primeTerm : _root_.Nat.Primes → _root_.Complex := fun p =>
              ((_root_.Real.log (p.val : _root_.Real) / (p.val : _root_.Real)) :
                _root_.Complex) * W (_root_.Real.log (p.val : _root_.Real) - t)
            let zeroTerm : XiZero → _root_.Complex := fun ρ =>
              (_root_.ENat.toNat (_root_.analyticOrderAt Xi ρ.val) : _root_.Complex) *
                WTransform (ρ.val - 1) * _root_.Complex.exp ((ρ.val - 1) * (t : _root_.Complex))
            _root_.Summable (fun p => ‖primeTerm p‖) ∧
            _root_.Summable (fun ρ => ‖zeroTerm ρ‖) ∧
            ‖_root_.tsum primeTerm - (WTransform 0 - _root_.tsum zeroTerm)‖ ≤
              C * (_root_.Real.exp (-3 * t / 2) * M +
                _root_.Real.exp (-α * t) * R (-α) * _root_.SupSet.sSup weightedValues)
abbrev Xi := XiContourAssembly.Xi
abbrev Zero := {ρ : ℂ // Xi ρ=0}
def WT (W : ℝ→ℂ) (z : ℂ) : ℂ := ∫ v, W v * Complex.exp (z*(v:ℂ))
def M (A : Nat) (W : ℝ→ℂ) : ℝ := ∫ y : ℝ, (1+|y|)^A * ‖WT W (-(3/2:ℂ)+(y:ℂ)*I)‖
def S (α : ℝ) (W : ℝ→ℂ) : ℝ := sSup (Set.range fun v : ℝ => Real.exp (α*v)*‖W v‖)
def R (z : ℝ) : ℝ := ∑' p : Nat.Primes, Real.log (p.val:ℝ) * (p.val:ℝ)^(-2*(1+z))/(1-(p.val:ℝ)^(-(1+z)))
def peak (W : ℝ→ℂ) (t : ℝ) : ℂ :=
    WT W 0 - ∑' ρ : Zero, (XiContourAssembly.mult ρ.val:ℂ)*WT W (ρ.val-1)*Complex.exp ((ρ.val-1)*(t:ℂ))
def prime (W : ℝ→ℂ) (t : ℝ) : ℂ :=
  ∑' p : Nat.Primes, ((Real.log (p.val:ℝ)/(p.val:ℝ)):ℂ)*W (Real.log (p.val:ℝ)-t)
def power (W : ℝ→ℂ) (t : ℝ) : ℂ :=
  ∑' pair : Nat.Primes × Nat, ((Real.log (pair.1.val:ℝ)*Real.exp (-(((pair.2+1:Nat):ℝ)*Real.log (pair.1.val:ℝ)))):ℂ)*
      W (((pair.2+1:Nat):ℝ)*Real.log (pair.1.val:ℝ)-t)
def trans (W : ℝ→ℂ) (b : ℝ) : ℝ→ℂ := fun v=>W (v+b)
def SmoothCompact (W : ℝ→ℂ) := ContDiff ℝ ((⊤:ENat):WithTop ENat) W ∧ HasCompactSupport W
def Left (A : Nat) (K : ℝ) :=
    ∀ y : ℝ, ‖logDeriv riemannZeta (-(1/2:ℂ)+(y:ℂ)*I)‖ ≤ K * (1+|y|)^A
end CPFUniformRefute

namespace CPFDiagnostic
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
theorem power_eq (W : ℝ → ℂ) (t : ℝ) :
    CPFUniformRefute.power W t = ∑' x : Nat.Primes × Nat, CFPPower.weight W t x.1 x.2 := by
  unfold CPFUniformRefute.power
  apply tsum_congr
  intro x
  simp only [CFPPower.weight,CFPPower.ell,CFPPower.v,Complex.ofReal_mul]

theorem peak_eq (W : ℝ → ℂ) (t : ℝ) :
    CPFUniformRefute.peak W t = CPEWeight.WT W 0 - ∑' ρ : CPFAssembly.Zero, CPFAssembly.zeroTerm W t ρ := rfl

theorem prime_eq (W : ℝ → ℂ) (t : ℝ) :
    CPFUniformRefute.prime W t = ∑' p : Nat.Primes, CFPPower.weight W t p 0 := by
  unfold CPFUniformRefute.prime
  apply tsum_congr
  intro p
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using (CFPPower.prime_eq W t p).symm


theorem left_exists : ∃ A : Nat, ∃ K : ℝ, 0<K ∧ CPFUniformRefute.Left A K := by
  obtain ⟨_,_,_,_,C,N,hC,hb⟩ := ZetaContourBounds
  refine ⟨N,C,hC,?_⟩
  intro y
  have h := (hb (-(1/2:ℂ)+(y:ℂ)*I) (by norm_num)).2.2.2
  have him : (-(1/2:ℂ)+(y:ℂ)*I).im = y := by norm_num [Complex.mul_im,Complex.div_im,Complex.normSq_ofNat]
  rw [him] at h
  exact h

theorem sum_weight_norm (W : ℝ→ℂ) (hW : CPEWeight.admissible W) (t : ℝ) :
    Summable (fun x : Nat.Primes × Nat => ‖CFPPower.weight W t x.1 x.2‖) := by
  have hReg := CPEWeight.regular W hW
  have hWT : Integrable (fun y : ℝ => CPEWeight.WT W (CFPPower.line y)) :=
    CPEWeight.vertical0 W hReg.2.2.1 hReg.2.2.2.1 1
  exact (CFPPower.inversion W (CPEWeight.WT W) t hWT (CPFAssembly.integral_inversion W hW)).1


end CPFDiagnostic

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
namespace CPFDiagnostic
set_option maxHeartbeats 1000000
theorem original_admissible (W : ℝ→ℂ) (hW : (ContDiff ℝ ((⊤:ENat):WithTop ENat) W ∧ HasCompactSupport W) ∨
  ∃ a b μ : ℝ, ∃ variance : NNReal, a≤b ∧ 0<variance ∧ ∀ v : ℝ, W v = ∫ u in Icc a b, (ProbabilityTheory.gaussianPDFReal μ variance (v-u):ℂ)) :
  CPEWeight.admissible W := by
  rcases hW with hs | ⟨a,b,μ,variance,hab,hv,hw⟩
  · exact Or.inl hs
  · refine Or.inr ⟨a,b,μ,variance,hab,hv,?_⟩
    intro v
    rw [hw v,CPEWeight.G]
    exact integral_complex_ofReal (μ := MeasureTheory.volume.restrict (Icc a b)) (f := fun u : ℝ => ProbabilityTheory.gaussianPDFReal μ variance (v-u))

theorem first_summable (f : Nat.Primes × Nat → ℝ) (hf : Summable f) :
    Summable (fun p : Nat.Primes => f (p,0)) :=
  hf.comp_injective (show Function.Injective (fun p : Nat.Primes => (p,(0:Nat))) from fun a b h=>congrArg Prod.fst h)

theorem prime_summable (W : ℝ→ℂ) (hWa : CPEWeight.admissible W) (t : ℝ) :
    Summable (fun p : Nat.Primes => ‖((Real.log (p.val:ℝ)/(p.val:ℝ)):ℂ)*W (Real.log (p.val:ℝ)-t)‖) := by
  let f : Nat.Primes × Nat → ℝ := fun x=> ‖CFPPower.weight W t x.1 x.2‖
  have hsum : Summable f := sum_weight_norm W hWa t
  have hp : Summable (fun p : Nat.Primes => f (p,0)) := first_summable f hsum
  apply hp.congr
  intro p
  have he : CFPPower.weight W t p 0 = ((Real.log (p.val:ℝ)/(p.val:ℝ)):ℂ)*W (Real.log (p.val:ℝ)-t) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using CFPPower.prime_eq W t p
  exact congrArg norm he


end CPFDiagnostic

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
namespace CPFDiagnostic
set_option maxHeartbeats 1000000
/- Exact owner-amended endpoint (approved request f8717bbde90c7f2b4b279805954c8bec7fbcae9c5fffdaad279414dc593b41b1), PE-002, source eq. (3.4). Only negative weighted-supremum sign differs. -/
def Corrected : Prop :=
let B : _root_.Real → _root_.Real := fun u =>
  _root_.tsum (fun j : _root_.Nat =>
    _root_.Real.exp (-_root_.Real.pi * ((j + 1 : _root_.Nat) : _root_.Real)^2 * u))
let Xi : _root_.Complex → _root_.Complex := fun s =>
  1 / 2 + s * (s - 1) / 2 *
    _root_.MeasureTheory.integral
      (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
        (_root_.Set.Ioi (1 : _root_.Real)))
      (fun u : _root_.Real =>
        (B u : _root_.Complex) *
          ((_root_.Complex.cpow (u : _root_.Complex) (s / 2)) +
            (_root_.Complex.cpow (u : _root_.Complex) ((1 - s) / 2))) /
          (u : _root_.Complex))
let XiZero := {ρ : _root_.Complex // Xi ρ = 0}
let rTerm : _root_.Real → _root_.Nat.Primes → _root_.Real := fun z p =>
  _root_.Real.log (p.val : _root_.Real) *
    _root_.Real.rpow (p.val : _root_.Real) (-2 * (1 + z)) /
    (1 - _root_.Real.rpow (p.val : _root_.Real) (-(1 + z)))
let R : _root_.Real → _root_.Real := fun z => _root_.tsum (rTerm z)
∃ A₀ : _root_.Nat,
  (∃ K : _root_.Real, 0 < K ∧ ∀ y : _root_.Real,
    ‖_root_.logDeriv _root_.riemannZeta
      (-(1 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖ ≤
        K * (1 + |y|)^A₀) ∧
  ∀ α : _root_.Real, 0 < α → α < 1 / 2 →
    ∃ C : _root_.Real, 0 < C ∧
        ∀ W : _root_.Real → _root_.Complex,
          ((_root_.ContDiff _root_.Real ((⊤ : _root_.ENat) : _root_.WithTop _root_.ENat) W ∧ _root_.HasCompactSupport W) ∨
            (∃ a b μ : _root_.Real, ∃ variance : _root_.NNReal, a ≤ b ∧ 0 < variance ∧
              ∀ v : _root_.Real, W v =
                (_root_.MeasureTheory.integral
                  (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
                    (_root_.Set.Icc a b))
                  (fun u : _root_.Real =>
                    _root_.ProbabilityTheory.gaussianPDFReal μ variance (v - u)) :
                  _root_.Complex))) →
          let transformIntegrand : _root_.Complex → _root_.Real → _root_.Complex :=
            fun z v => W v * _root_.Complex.exp (z * (v : _root_.Complex))
          let WTransform : _root_.Complex → _root_.Complex := fun z =>
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume (transformIntegrand z)
          let mIntegrand : _root_.Real → _root_.Real := fun y =>
            (1 + |y|)^A₀ *
              ‖WTransform (-(3 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖
          let M : _root_.Real :=
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume mIntegrand
          let weightedValues := _root_.Set.range
            (fun v : _root_.Real => _root_.Real.exp (-α * v) * ‖W v‖)
          (∀ z : _root_.Complex, _root_.MeasureTheory.Integrable
            (transformIntegrand z) _root_.MeasureTheory.MeasureSpace.volume) ∧
          _root_.MeasureTheory.Integrable mIntegrand _root_.MeasureTheory.MeasureSpace.volume ∧
          _root_.Summable (rTerm (-α)) ∧
          _root_.BddAbove weightedValues ∧
          ∀ t : _root_.Real, 0 ≤ t →
            let primeTerm : _root_.Nat.Primes → _root_.Complex := fun p =>
              ((_root_.Real.log (p.val : _root_.Real) / (p.val : _root_.Real)) :
                _root_.Complex) * W (_root_.Real.log (p.val : _root_.Real) - t)
            let zeroTerm : XiZero → _root_.Complex := fun ρ =>
              (_root_.ENat.toNat (_root_.analyticOrderAt Xi ρ.val) : _root_.Complex) *
                WTransform (ρ.val - 1) * _root_.Complex.exp ((ρ.val - 1) * (t : _root_.Complex))
            _root_.Summable (fun p => ‖primeTerm p‖) ∧
            _root_.Summable (fun ρ => ‖zeroTerm ρ‖) ∧
            ‖_root_.tsum primeTerm - (WTransform 0 - _root_.tsum zeroTerm)‖ ≤
              C * (_root_.Real.exp (-3 * t / 2) * M +
                _root_.Real.exp (-α * t) * R (-α) * _root_.SupSet.sSup weightedValues)

theorem corrected_norm_bound (A : Nat) (K : ℝ) (hK : 0<K)
    (hleft : CPFUniformRefute.Left A K) (W : ℝ→ℂ) (hWa : CPEWeight.admissible W)
    (α : ℝ) (hα : 0<α) (hα' : α<1/2) (t : ℝ) (ht : 0≤t) :
    ‖CPFUniformRefute.prime W t-CPFUniformRefute.peak W t‖ ≤
      max 1 (K/(2*Real.pi))*(Real.exp (-3*t/2)*CPFUniformRefute.M A W+Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W) := by
  let C := max 1 (K/(2*Real.pi))
  have hsum := sum_weight_norm W hWa t
  have hP := CPFAssembly.all_power_formula W hWa t ht A K hK hleft
  have hb : BddAbove (CFPPower.weightedValues W α) := by
    simpa only [CFPPower.weightedValues,neg_mul] using (CPEWeight.regular W hWa).2.2.2.2 (-α)
  have hT : ‖∑' x : Nat.Primes × Nat, CFPPower.weight W t x.1 (x.2+1)‖ ≤
      Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W :=
    (CFPPower.omitted W t α hα' hb).2
  have hsplit := CFPLower.split_generic (fun x => CFPPower.weight W t x.1 x.2) hsum.of_norm
  rw [prime_eq,peak_eq]
  have hM : 0≤Real.exp (-3*t/2)*CPFUniformRefute.M A W := mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _=>by positivity))
  have hTailPos : 0≤Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W := (norm_nonneg _).trans hT
  calc
    _ = ‖((∑' x : Nat.Primes × Nat, CFPPower.weight W t x.1 x.2) -
         (CPEWeight.WT W 0 - ∑' ρ : CPFAssembly.Zero, CPFAssembly.zeroTerm W t ρ)) -
         (∑' x : Nat.Primes × Nat, CFPPower.weight W t x.1 (x.2+1))‖ := by rw [←hsplit]; congr 1 <;> abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ K/(2*Real.pi)*Real.exp (-3*t/2)*CPFUniformRefute.M A W +
        Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W := add_le_add hP hT
    _ ≤ _ := by
      calc
        _ = K/(2*Real.pi)*(Real.exp (-3*t/2)*CPFUniformRefute.M A W) + 1*(Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W) := by ring
        _ ≤ C*(Real.exp (-3*t/2)*CPFUniformRefute.M A W)+C*(Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right 1 _) hM) (mul_le_mul_of_nonneg_right (le_max_left _ _) hTailPos)
        _ = _ := by ring


theorem corrected_formula : Corrected := by
  obtain ⟨A,K,hK,hleft⟩ := left_exists
  unfold Corrected
  dsimp only
  refine ⟨A,⟨K,hK,hleft⟩,?_⟩
  intro α hα hα'
  let C := max 1 (K/(2*Real.pi))
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro W hW
  have hWa := original_admissible W hW
  have hReg := CPEWeight.regular W hWa
  refine ⟨hReg.2.1,?_,CFPPower.rTerm_summable α hα',hReg.2.2.2.2 (-α),?_⟩
  · simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,CPEWeight.WT,CPEWeight.transformIntegrand] using CPEWeight.regular_vertical W hWa (-(3/2:ℝ)) A
  intro t ht
  refine ⟨prime_summable W hWa t,CPFAssembly.zero_summable W hWa t ht,?_⟩
  change ‖CPFUniformRefute.prime W t-CPFUniformRefute.peak W t‖ ≤
    C*(Real.exp (-3*t/2)*CPFUniformRefute.M A W+Real.exp (-α*t)*CPFUniformRefute.R (-α)*CPFUniformRefute.S (-α) W)
  exact corrected_norm_bound A K hK hleft W hWa α hα hα' t ht


end CPFDiagnostic

theorem CommonPrimeExplicitFormula : (
let B : _root_.Real → _root_.Real := fun u =>
  _root_.tsum (fun j : _root_.Nat =>
    _root_.Real.exp (-_root_.Real.pi * ((j + 1 : _root_.Nat) : _root_.Real)^2 * u))
let Xi : _root_.Complex → _root_.Complex := fun s =>
  1 / 2 + s * (s - 1) / 2 *
    _root_.MeasureTheory.integral
      (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
        (_root_.Set.Ioi (1 : _root_.Real)))
      (fun u : _root_.Real =>
        (B u : _root_.Complex) *
          ((_root_.Complex.cpow (u : _root_.Complex) (s / 2)) +
            (_root_.Complex.cpow (u : _root_.Complex) ((1 - s) / 2))) /
          (u : _root_.Complex))
let XiZero := {ρ : _root_.Complex // Xi ρ = 0}
let rTerm : _root_.Real → _root_.Nat.Primes → _root_.Real := fun z p =>
  _root_.Real.log (p.val : _root_.Real) *
    _root_.Real.rpow (p.val : _root_.Real) (-2 * (1 + z)) /
    (1 - _root_.Real.rpow (p.val : _root_.Real) (-(1 + z)))
let R : _root_.Real → _root_.Real := fun z => _root_.tsum (rTerm z)
∃ A₀ : _root_.Nat,
  (∃ K : _root_.Real, 0 < K ∧ ∀ y : _root_.Real,
    ‖_root_.logDeriv _root_.riemannZeta
      (-(1 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖ ≤
        K * (1 + |y|)^A₀) ∧
  ∀ α : _root_.Real, 0 < α → α < 1 / 2 →
    ∃ C : _root_.Real, 0 < C ∧
        ∀ W : _root_.Real → _root_.Complex,
          ((_root_.ContDiff _root_.Real ((⊤ : _root_.ENat) : _root_.WithTop _root_.ENat) W ∧ _root_.HasCompactSupport W) ∨
            (∃ a b μ : _root_.Real, ∃ variance : _root_.NNReal, a ≤ b ∧ 0 < variance ∧
              ∀ v : _root_.Real, W v =
                (_root_.MeasureTheory.integral
                  (_root_.MeasureTheory.Measure.restrict _root_.MeasureTheory.MeasureSpace.volume
                    (_root_.Set.Icc a b))
                  (fun u : _root_.Real =>
                    _root_.ProbabilityTheory.gaussianPDFReal μ variance (v - u)) :
                  _root_.Complex))) →
          let transformIntegrand : _root_.Complex → _root_.Real → _root_.Complex :=
            fun z v => W v * _root_.Complex.exp (z * (v : _root_.Complex))
          let WTransform : _root_.Complex → _root_.Complex := fun z =>
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume (transformIntegrand z)
          let mIntegrand : _root_.Real → _root_.Real := fun y =>
            (1 + |y|)^A₀ *
              ‖WTransform (-(3 / 2 : _root_.Complex) + (y : _root_.Complex) * _root_.Complex.I)‖
          let M : _root_.Real :=
            _root_.MeasureTheory.integral _root_.MeasureTheory.MeasureSpace.volume mIntegrand
          let weightedValues := _root_.Set.range
            (fun v : _root_.Real => _root_.Real.exp (-α * v) * ‖W v‖)
          (∀ z : _root_.Complex, _root_.MeasureTheory.Integrable
            (transformIntegrand z) _root_.MeasureTheory.MeasureSpace.volume) ∧
          _root_.MeasureTheory.Integrable mIntegrand _root_.MeasureTheory.MeasureSpace.volume ∧
          _root_.Summable (rTerm (-α)) ∧
          _root_.BddAbove weightedValues ∧
          ∀ t : _root_.Real, 0 ≤ t →
            let primeTerm : _root_.Nat.Primes → _root_.Complex := fun p =>
              ((_root_.Real.log (p.val : _root_.Real) / (p.val : _root_.Real)) :
                _root_.Complex) * W (_root_.Real.log (p.val : _root_.Real) - t)
            let zeroTerm : XiZero → _root_.Complex := fun ρ =>
              (_root_.ENat.toNat (_root_.analyticOrderAt Xi ρ.val) : _root_.Complex) *
                WTransform (ρ.val - 1) * _root_.Complex.exp ((ρ.val - 1) * (t : _root_.Complex))
            _root_.Summable (fun p => ‖primeTerm p‖) ∧
            _root_.Summable (fun ρ => ‖zeroTerm ρ‖) ∧
            ‖_root_.tsum primeTerm - (WTransform 0 - _root_.tsum zeroTerm)‖ ≤
              C * (_root_.Real.exp (-3 * t / 2) * M +
                _root_.Real.exp (-α * t) * R (-α) * _root_.SupSet.sSup weightedValues)
) :=
(by
  exact CPFDiagnostic.corrected_formula)
