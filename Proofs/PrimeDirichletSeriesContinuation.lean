import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic
import Proofs.ZetaContinuationAndFunctionalEquation
import Proofs.PrimeWeightFirstGhost

set_option maxHeartbeats 2000000

noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option maxHeartbeats 2000000
/- Proposition 3.1, original paper.tex 705–723. Actual verified ZetaContinuationAndFunctionalEquation provides absolute prime-power expansion, zeta meromorphic/analytic and pole order. This proof groups each prime row geometrically, establishes normal convergence on closed sub-halfplanes, derives local logarithmic derivative factors, and applies Cauchy integral formula to the analytic numerator with the exact residue coefficient. PrimeWeightFirstGhost is planned context and not needed for this numerical continuation identity. Actual author-cited OpenAI Primes/Dirichlet.lean HasResidues and PrimeAnalytic at 25d68c071b4859f800ddbe07a3d51f37830104d2 (blob ddf062910c7a23d029ef8c76e172d69ebbb83e6c, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64) inspired analytic regular-part and polar-interface decomposition; their different prime weight and total value convention are not used as suppliers. No OpenAI proof imported or assumed. -/
namespace PDCNormal
open Complex Filter Set
open scoped Topology

def halfPlane : Set ℂ := {z | -(1/2:ℝ) < z.re}
def logPrime (p : Nat.Primes) : ℂ := (Real.log (p.val:ℝ):ℂ)
def remainderTerm (z : ℂ) (p : Nat.Primes) : ℂ := logPrime p * Complex.cpow (p.val:ℂ) (-2*(1+z)) / (1 - Complex.cpow (p.val:ℂ) (-(1+z)))
def R (z : ℂ) : ℂ := ∑' p, remainderTerm z p

theorem prime_ge (p : Nat.Primes) : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
theorem norm_p_pow (p : Nat.Primes) (z : ℂ) : ‖Complex.cpow (p.val:ℂ) z‖ = (p.val:ℝ)^z.re := by
  rw [← ofReal_natCast]
  exact norm_cpow_eq_rpow_re_of_pos (by linarith [prime_ge p]) _

theorem denom_bound (σ : ℝ) (hσ : 0<σ) (z : ℂ) (hz : σ≤1+z.re) (p : Nat.Primes) :
    1-(2:ℝ)^(-σ) ≤ ‖1-Complex.cpow (p.val:ℂ) (-(1+z))‖ := by
  have hnorm : ‖Complex.cpow (p.val:ℂ) (-(1+z))‖ ≤ (2:ℝ)^(-σ) := by
    rw [norm_p_pow]
    simp only [neg_re, add_re, one_re]
    calc
      (p.val:ℝ)^(-(1+z.re)) ≤ (p.val:ℝ)^(-σ) := Real.rpow_le_rpow_of_exponent_le (by linarith [prime_ge p]) (by linarith)
      _ ≤ (2:ℝ)^(-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (prime_ge p) (by linarith)
  have hr := norm_sub_norm_le (1:ℂ) (Complex.cpow (p.val:ℂ) (-(1+z)))
  simp only [norm_one] at hr
  linarith

theorem denom_pos (σ : ℝ) (hσ : 0<σ) : 0<1-(2:ℝ)^(-σ) := by
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem denom_ne (z : ℂ) (hz : z∈halfPlane) (p : Nat.Primes) : 1-Complex.cpow (p.val:ℂ) (-(1+z)) ≠ 0 := by
  have hz' : (1/2:ℝ) ≤ 1+z.re := by unfold halfPlane at hz; simp only [mem_setOf_eq] at hz; linarith
  have h := (denom_pos (1/2) (by norm_num)).trans_le (denom_bound _ (by norm_num) z hz' p)
  exact norm_pos_iff.mp h

def majorant (σ : ℝ) (p : Nat.Primes) : ℝ := Real.log (p.val:ℝ) * (p.val:ℝ)^(-2*σ) / (1-(2:ℝ)^(-σ))

theorem bound (σ : ℝ) (hσ : 0<σ) (z : ℂ) (hz : σ≤1+z.re) (p : Nat.Primes) : ‖remainderTerm z p‖ ≤ majorant σ p := by
  have hp1 : (1:ℝ) ≤ p.val := by linarith [prime_ge p]
  have hl : 0≤Real.log (p.val:ℝ) := Real.log_nonneg hp1
  unfold remainderTerm logPrime majorant
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,norm_p_pow]
  have hRE : (-2*(1+z):ℂ).re = -2*(1+z.re) := by simp [Complex.mul_re]
  rw [hRE]
  refine div_le_div_of_nonneg_left (mul_nonneg hl (Real.rpow_nonneg (by positivity) _)) (denom_pos σ hσ) (denom_bound σ hσ z hz p) |>.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hl) (denom_pos σ hσ).le

theorem log_bound (δ : ℝ) (hδ : 0<δ) (p : Nat.Primes) : Real.log (p.val:ℝ) ≤ (1/δ)*(p.val:ℝ)^δ := by
  have hp : 0<(p.val:ℝ) := by linarith [prime_ge p]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp δ)
  rw [Real.log_rpow hp] at h
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hδ).2 (by nlinarith)

theorem majorant_summable (σ : ℝ) (hσ : 1/2<σ) : Summable (majorant σ) := by
  let δ := σ-1/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hs : Summable (fun p : Nat.Primes => (p.val:ℝ)^(-2*σ+δ)) := (Real.summable_nat_rpow.mpr (by dsimp [δ]; linarith : -2*σ+δ < -1)).subtype Nat.Prime
  have hpσ : 0<σ := by linarith
  refine ((hs.mul_left (1/δ)).mul_right ((1-(2:ℝ)^(-σ))⁻¹)).of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · unfold majorant
    exact div_nonneg (mul_nonneg (Real.log_nonneg (by linarith [prime_ge p])) (Real.rpow_nonneg (by positivity) _)) (denom_pos σ hpσ).le
  · unfold majorant
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (denom_pos σ hpσ).le)
    calc
      Real.log (p.val:ℝ)*(p.val:ℝ)^(-2*σ) ≤ ((1/δ)*(p.val:ℝ)^δ)*(p.val:ℝ)^(-2*σ) := mul_le_mul_of_nonneg_right (log_bound δ hδ p) (Real.rpow_nonneg (by positivity) _)
      _ = (1/δ)*(p.val:ℝ)^(-2*σ+δ) := by rw [mul_assoc,← Real.rpow_add (by linarith [prime_ge p]),add_comm δ]

theorem remainder_summable (z : ℂ) (hz : z∈halfPlane) : Summable (remainderTerm z) := by
  have hz' : 1/2 < 1+z.re := by unfold halfPlane at hz; simp only [mem_setOf_eq] at hz; linarith
  apply Summable.of_norm
  exact (majorant_summable _ hz').of_nonneg_of_le (fun p => norm_nonneg _) (fun p => bound _ (by linarith) z le_rfl p)

theorem term_diff (p : Nat.Primes) : DifferentiableOn ℂ (fun z => remainderTerm z p) halfPlane := by
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have h1 : Differentiable ℂ (fun z : ℂ => -2*(1+z)) := by fun_prop
  have h2 : Differentiable ℂ (fun z : ℂ => -(1+z)) := by fun_prop
  have hd1 := h1.const_cpow (c:=(p.val:ℂ)) (Or.inl hp)
  have hd2 := h2.const_cpow (c:=(p.val:ℂ)) (Or.inl hp)
  have hc1 : DifferentiableOn ℂ (fun _ : ℂ => logPrime p) halfPlane := differentiableOn_const _
  have hc2 : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) halfPlane := differentiableOn_const _
  exact (hc1.mul hd1.differentiableOn).div (hc2.sub hd2.differentiableOn) (fun z hz => denom_ne z hz p)

theorem R_analytic (z : ℂ) (hz : z∈halfPlane) : AnalyticAt ℂ R z := by
  have hz' : 1/2<1+z.re := by unfold halfPlane at hz; simp only [mem_setOf_eq] at hz; linarith
  obtain ⟨σ,hσ,hσz⟩ := exists_between hz'
  let U : Set ℂ := {w | σ<1+w.re}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  have hzU : z∈U := hσz
  have hsub : U ⊆ halfPlane := by intro w hw; change σ<1+w.re at hw; change -(1/2:ℝ)<w.re; linarith
  have hdiff : DifferentiableOn ℂ R U := by
    unfold R
    exact Complex.differentiableOn_tsum_of_summable_norm (majorant_summable σ hσ) (fun p => (term_diff p).mono hsub) hU (fun p w hw => bound σ (by linarith) w (le_of_lt hw) p)
  exact hdiff.analyticAt (hU.mem_nhds hzU)







end PDCNormal


namespace PDCSplit
def logPrime (p : Nat.Primes) : ℂ := (Real.log (p.val : ℝ) : ℂ)
def primeTerm (z : ℂ) (p : Nat.Primes) : ℂ := logPrime p / (p.val : ℂ) ^ (1+z)
def remainderTerm (z : ℂ) (p : Nat.Primes) : ℂ :=
  logPrime p * (p.val : ℂ) ^ (-2*(1+z)) / (1 - (p.val : ℂ) ^ (-(1+z)))
def R (z : ℂ) := ∑' p, remainderTerm z p
def D (z : ℂ) := -logDeriv riemannZeta (1+z) - R z
def powerTerm (s : ℂ) (p : Nat.Primes) (j : Nat) : ℂ :=
  logPrime p / (p.val : ℂ) ^ (((j+1:Nat):ℂ)*s)
def ratio (s : ℂ) (p : Nat.Primes) : ℂ := (p.val : ℂ) ^ (-s)
lemma ratio_norm (s : ℂ) (hs : 0 < s.re) (p : Nat.Primes) : ‖ratio s p‖ < 1 := by
  unfold ratio
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (p.val:ℝ)),Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)
lemma ratio_ne_one (s : ℂ) (hs : 0 < s.re) (p : Nat.Primes) : ratio s p ≠ 1 := by
  intro h
  have hh := ratio_norm s hs p
  rw [h,norm_one] at hh
  exact (lt_irrefl _ hh)
lemma power_eq (s : ℂ) (p : Nat.Primes) (j : Nat) :
    powerTerm s p j = logPrime p * ratio s p^(j+1) := by
  unfold powerTerm ratio
  rw [Complex.cpow_nat_mul,Complex.cpow_neg,inv_pow,div_eq_mul_inv]
lemma prime_eq (z : ℂ) (p : Nat.Primes) :
    primeTerm z p = logPrime p * ratio (1+z) p := by
  unfold primeTerm ratio
  rw [Complex.cpow_neg,div_eq_mul_inv]
lemma remainder_eq (z : ℂ) (p : Nat.Primes) :
    remainderTerm z p = logPrime p * ratio (1+z) p^2 / (1-ratio (1+z) p) := by
  unfold remainderTerm ratio
  have h : (-2:ℂ)*(1+z) = ((2:Nat):ℂ)*(-(1+z)) := by push_cast; ring
  rw [h,Complex.cpow_nat_mul]
lemma sum_power (z : ℂ) (hz : 0 < (1+z).re) (p : Nat.Primes) :
    (∑' j, powerTerm (1+z) p j) = primeTerm z p + remainderTerm z p := by
  let r := ratio (1+z) p
  have hr : ‖r‖ < 1 := ratio_norm _ hz _
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (ratio_ne_one _ hz _))
  simp_rw [power_eq, pow_succ, ← mul_assoc]
  rw [tsum_mul_right,tsum_mul_left,(hasSum_geometric_of_norm_lt_one hr).tsum_eq,prime_eq,remainder_eq]
  change logPrime p * (1-r)⁻¹ * r = logPrime p * r + logPrime p * r^2 / (1-r)
  field_simp
  ring
lemma split (z : ℂ) (hz : 0 < z.re) : HasSum (primeTerm z) (D z) := by
  have hs : 1 < (1+z).re := by simp; linarith
  obtain ⟨habs,he⟩ := EneZetaPrimePower.prime_power_sum hs
  change Summable (fun pair : Nat.Primes × Nat => ‖powerTerm (1+z) pair.1 pair.2‖) at habs
  change -logDeriv riemannZeta (1+z) = ∑' p, ∑' j, powerTerm (1+z) p j at he
  have hall : Summable (fun pair : Nat.Primes × Nat => powerTerm (1+z) pair.1 pair.2) := habs.of_norm
  have hfirst : Summable (primeTerm z) := by
    have hi : Function.Injective (fun p : Nat.Primes => (p,(0:Nat))) := fun _ _ h => congrArg Prod.fst h
    have hh := hall.comp_injective hi
    apply hh.congr
    intro p
    simp [powerTerm,primeTerm]
  have houter : Summable (fun p => ∑' j, powerTerm (1+z) p j) := hall.prod
  have hz' : 0 < (1+z).re := by linarith
  have hrem : Summable (remainderTerm z) := by
    apply (houter.sub hfirst).congr
    intro p
    rw [sum_power z hz']
    simp
  have hsum : -logDeriv riemannZeta (1+z) = (∑' p, primeTerm z p) + ∑' p, remainderTerm z p := by
    rw [he]
    simp_rw [sum_power z hz']
    exact hfirst.tsum_add hrem
  unfold D R
  rw [hsum,add_sub_cancel_right]
  exact hfirst.hasSum



end PDCSplit


namespace PDCLocal
open Filter Set
open scoped Topology
def shifted (z : ℂ) := -logDeriv riemannZeta (1+z)

theorem order_finite (ρ : ℂ) (hρ : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  have h : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz => XiHelper.zeta_analytic hz
  have hC : IsConnected ({1}ᶜ : Set ℂ) := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  apply h.analyticOrderAt_ne_top_of_isPreconnected hC.isPreconnected (x := (2:ℂ)) (by norm_num) hρ
  have hz : riemannZeta (2:ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have ha : analyticOrderAt riemannZeta (2:ℂ) = 0 := (XiHelper.zeta_analytic (by norm_num)).analyticOrderAt_eq_zero.mpr hz
  rw [ha]
  simp

theorem positive_order (ρ : ℂ) (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    ∃ m : Nat, 0<m ∧ analyticOrderAt riemannZeta ρ = (m : ENat) ∧ meromorphicOrderAt riemannZeta ρ = (m : WithTop Int) := by
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (order_finite ρ hρ)
  have ha := XiHelper.zeta_analytic hρ
  have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := ha.analyticOrderAt_ne_zero.mpr hz
  refine ⟨m,?_,hm.symm,?_⟩
  · by_contra hn
    have hm0 : m=0 := by omega
    exact h0 (by simpa [hm0] using hm.symm)
  · rw [ha.meromorphicOrderAt_eq, ← hm, ENat.map_natCast]
    rfl

theorem log_factor {f : ℂ → ℂ} {a : ℂ} {n : Int} (hf : MeromorphicAt f a)
    (hn : meromorphicOrderAt f a = (n:WithTop Int)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, -logDeriv f z = -(n:ℂ)/(z-a) + g z := by
  obtain ⟨G,hG,hG0,hEq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn
  have hE : f =ᶠ[𝓝[≠] a] (fun z => (z-a)^n*G z) := by
    filter_upwards [hEq] with z hz
    simpa [smul_eq_mul] using hz
  have hd := logDeriv_congr_nhdsNE hE
  refine ⟨fun z => -logDeriv G z, (hG.deriv.div hG hG0).neg,?_⟩
  have hne : ∀ᶠ z in 𝓝 a, G z ≠ 0 := hG.continuousAt.eventually_ne hG0
  filter_upwards [hd,hG.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hne.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz haz hnz hza
  have hs : z-a ≠ 0 := sub_ne_zero.mpr hza
  have hdf : DifferentiableAt ℂ (fun w : ℂ => (w-a)^n) z := (show DifferentiableAt ℂ (fun w : ℂ => w-a) z by fun_prop).zpow (Or.inl hs)
  rw [hz,logDeriv_fun_mul (f:=fun w : ℂ => (w-a)^n) (g:=G) z (zpow_ne_zero _ hs) hnz hdf haz.differentiableAt]
  rw [logDeriv_fun_zpow (f:=fun w : ℂ => w-a) (by fun_prop),logDeriv_apply]
  simp only [deriv_sub_const,deriv_id'',one_div]
  ring

theorem shift_tendsto (ρ : ℂ) : Tendsto (fun z : ℂ => 1+z) (𝓝[≠] (ρ-1)) (𝓝[≠] ρ) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun z : ℂ => 1+z) (ρ-1) := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change 1+z ≠ ρ
    intro he
    apply hz
    change z = ρ-1
    linear_combination he

theorem shifted_factor (ρ : ℂ) (n : Int) (hn : meromorphicOrderAt riemannZeta ρ = (n:WithTop Int)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (ρ-1) ∧
      ∀ᶠ z in 𝓝[≠] (ρ-1), shifted z = -(n:ℂ)/(z-(ρ-1)) + g z := by
  obtain ⟨g,hg,he⟩ := log_factor (XiHelper.zeta_meromorphic ρ) hn
  refine ⟨fun z => g (1+z),?_,?_⟩
  · have h : AnalyticAt ℂ (fun z : ℂ => 1+z) (ρ-1) := by fun_prop
    exact (show AnalyticAt ℂ g (1+(ρ-1)) by simpa using hg).comp h
  · filter_upwards [(shift_tendsto ρ).eventually he] with z hz
    change -logDeriv riemannZeta (1+z) = _
    rw [hz,show 1+z-ρ=z-(ρ-1) by ring]

theorem at_zero : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), shifted z = 1/z + g z := by
  simpa using shifted_factor 1 (-1) XiHelper.zeta_order_one

theorem at_zeta_zero (ρ : ℂ) (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    ∃ m : Nat, 0<m ∧ analyticOrderAt riemannZeta ρ = (m:ENat) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (ρ-1) ∧
        ∀ᶠ z in 𝓝[≠] (ρ-1), shifted z = -(m:ℂ)/(z-(ρ-1)) + g z := by
  obtain ⟨m,hm,ha,ho⟩ := positive_order ρ hρ hz
  exact ⟨m,hm,ha,by simpa using shifted_factor ρ (m:Int) ho⟩

theorem regular (z : ℂ) (hz : 1+z ≠ 1) (hn : riemannZeta (1+z) ≠ 0) : AnalyticAt ℂ shifted z := by
  have ha := XiHelper.zeta_analytic hz
  have h : AnalyticAt ℂ (fun z => -logDeriv riemannZeta z) (1+z) := (ha.deriv.div ha hn).neg
  exact h.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 1+z) z)

theorem meromorphic_shifted : Meromorphic shifted := by
  intro z
  have h : MeromorphicAt (fun s => -logDeriv riemannZeta s) (z+1) :=
    ((XiHelper.zeta_meromorphic (z+1)).deriv.div (XiHelper.zeta_meromorphic (z+1))).neg
  have hh := meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr h
  have he : shifted = (fun x => -logDeriv riemannZeta (x+1)) := by funext x; rw [shifted,add_comm]
  rw [he]
  exact hh

end PDCLocal

namespace PDCLocal
open Filter Set
open scoped Topology
theorem simple_pole_order {f g : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a) (hc : c ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] a, f z = c/(z-a)+g z) : meromorphicOrderAt f a = -1 := by
  let G : ℂ → ℂ := fun z => c+(z-a)*g z
  have hG : AnalyticAt ℂ G a := analyticAt_const.add ((show AnalyticAt ℂ (fun z : ℂ => z-a) a by fun_prop).mul hg)
  have hG0 : G a ≠ 0 := by simpa [G] using hc
  have hEq : ∀ᶠ z in 𝓝[≠] a, f z = (z-a)^(-1:Int) • G z := by
    filter_upwards [he,self_mem_nhdsWithin] with z hz hn
    have hne : z-a ≠ 0 := sub_ne_zero.mpr hn
    rw [hz,zpow_neg_one,smul_eq_mul]
    dsimp [G]
    field_simp
  have hf : MeromorphicAt f a := by
    rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt]
    exact ⟨-1,G,hG,hEq⟩
  exact (meromorphicOrderAt_eq_int_iff hf).mpr ⟨G,hG,hG0,hEq⟩

theorem subtract_remainder {g R : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a)
    (hR : AnalyticAt ℂ R a) (he : ∀ᶠ z in 𝓝[≠] a, shifted z = c/(z-a)+g z) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝[≠] a, shifted z - R z = c/(z-a)+h z := by
  refine ⟨fun z => g z-R z,hg.sub hR,?_⟩
  filter_upwards [he] with z hz
  rw [hz]
  ring
end PDCLocal

namespace PDCContour

def Residue (D : ℂ → ℂ) (a c : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
    circleIntegral D a r = (2 * (Real.pi : ℂ) * Complex.I) * c

lemma pole_factor {D g : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a)
    (hD : D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z) :
    let G := fun z => c+(z-a)*g z
    AnalyticAt ℂ G a ∧ G a = c ∧ D =ᶠ[𝓝[≠] a] fun z => (z-a)⁻¹ * G z := by
  dsimp only
  refine ⟨by fun_prop, by simp, ?_⟩
  filter_upwards [hD, self_mem_nhdsWithin] with z hz hne
  have hza : z-a ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  rw [hz]
  field_simp

set_option maxHeartbeats 1000000 in
lemma pole_meromorphic {D g : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a)
    (hD : D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z) : MeromorphicAt D a := by
  have ⟨ha,_,he⟩ := pole_factor hg hD
  have h : MeromorphicAt (fun z => (z-a)⁻¹ * (c+(z-a)*g z)) a := by
    have hz : AnalyticAt ℂ (fun z : ℂ => z-a) a := by fun_prop
    exact hz.meromorphicAt.inv.mul ha.meromorphicAt
  exact h.congr he.symm

lemma pole_order {D g : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a)
    (hc : c ≠ 0) (hD : D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z) :
    meromorphicOrderAt D a = (-1 : WithTop ℤ) := by
  have ⟨ha,hv,he⟩ := pole_factor hg hD
  apply (meromorphicOrderAt_eq_int_iff (n := -1) (pole_meromorphic hg hD)).2
  refine ⟨fun z => c+(z-a)*g z, ha, hv.trans_ne hc, ?_⟩
  simpa [zpow_neg_one, smul_eq_mul, Filter.EventuallyEq] using he

lemma circle_residue {D g : ℂ → ℂ} {a c : ℂ} (hg : AnalyticAt ℂ g a)
    (hD : D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z) : Residue D a c := by
  obtain ⟨ha,hv,he⟩ := pole_factor hg hD
  obtain ⟨R,hR,hAn⟩ := ha.exists_ball_analyticOnNhd
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min R δ, lt_min hR hδ, ?_⟩
  intro r hr hrmin
  have hrR := lt_of_lt_of_le hrmin (min_le_left R δ)
  have hrδ := lt_of_lt_of_le hrmin (min_le_right R δ)
  have hDiff : DifferentiableOn ℂ (fun z => c+(z-a)*g z) (closedBall a r) := by
    intro z hz
    exact (hAn z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrR))).differentiableAt.differentiableWithinAt
  calc
    circleIntegral D a r =
      circleIntegral (fun z => (z-a)⁻¹ • (c+(z-a)*g z)) a r := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        have hd := Metric.mem_sphere.mp hz
        have hne : z ≠ a := by intro h; subst z; simp at hd; linarith
        have heq := hBall (show z ∈ ball a δ ∩ {a}ᶜ from ⟨Metric.mem_ball.mpr (hd.trans_lt hrδ), by simpa⟩)
        simpa [smul_eq_mul] using heq
    _ = (2 * (Real.pi : ℂ) * Complex.I) * c := by
      have hh := hDiff.circleIntegral_sub_inv_smul (mem_ball_self hr)
      simpa [smul_eq_mul] using hh

lemma pole_sub_analytic {D g R : ℂ → ℂ} {a c : ℂ}
    (hg : AnalyticAt ℂ g a) (hR : AnalyticAt ℂ R a)
    (hD : D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z) (hc : c ≠ 0) :
    MeromorphicAt (fun z => D z-R z) a ∧
    meromorphicOrderAt (fun z => D z-R z) a = (-1 : WithTop ℤ) ∧
    Residue (fun z => D z-R z) a c := by
  have ha : AnalyticAt ℂ (fun z => g z-R z) a := hg.sub hR
  have he : (fun z => D z-R z) =ᶠ[𝓝[≠] a] fun z => c/(z-a)+(g z-R z) := by
    filter_upwards [hD] with z hz
    rw [hz]; ring
  exact ⟨pole_meromorphic ha he, pole_order ha hc he, circle_residue ha he⟩

lemma analytic_sub {D R : ℂ → ℂ} {a : ℂ} (hD : AnalyticAt ℂ D a)
    (hR : AnalyticAt ℂ R a) :
    MeromorphicAt (fun z => D z-R z) a ∧
    0 ≤ meromorphicOrderAt (fun z => D z-R z) a :=
  ⟨(hD.sub hR).meromorphicAt, (hD.sub hR).meromorphicOrderAt_nonneg⟩

lemma assemble {D R : ℂ → ℂ} {S : Set ℂ} {P : ℂ → Prop}
    (hR : AnalyticOnNhd ℂ R S)
    (hp : ∀ a ∈ S, P a → ∃ c g, c ≠ 0 ∧ AnalyticAt ℂ g a ∧
      D =ᶠ[𝓝[≠] a] fun z => c/(z-a)+g z)
    (hn : ∀ a ∈ S, ¬P a → AnalyticAt ℂ D a) :
    MeromorphicOn (fun z => D z-R z) S ∧
      ∀ a ∈ S, meromorphicOrderAt (fun z => D z-R z) a < 0 ↔ P a := by
  classical
  have H (a : ℂ) (ha : a ∈ S) : MeromorphicAt (fun z => D z-R z) a ∧
      (meromorphicOrderAt (fun z => D z-R z) a < 0 ↔ P a) := by
    by_cases h : P a
    · obtain ⟨c,g,hc,hg,he⟩ := hp a ha h
      obtain ⟨hm,ho,_⟩ := pole_sub_analytic hg (hR a ha) he hc
      refine ⟨hm, ?_⟩
      rw [ho]
      simp [h]
      change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
      exact WithTop.coe_lt_coe.mpr (by decide)
    · obtain ⟨hm,ho⟩ := analytic_sub (hn a ha h) (hR a ha)
      exact ⟨hm, by simp [h, not_lt.mpr ho]⟩
  exact ⟨fun a ha => (H a ha).1, fun a ha => (H a ha).2⟩








end PDCContour



theorem PrimeDirichletSeriesContinuation : (
let halfPlane : Set Complex := {z | -(1 / 2 : Real) < Complex.re z}
let logPrime : Nat.Primes → Complex := fun p => (Real.log (p.val : Real) : Complex)
let primeTerm : Complex → Nat.Primes → Complex := fun z p =>
  logPrime p / Complex.cpow (p.val : Complex) (1 + z)
let remainderTerm : Complex → Nat.Primes → Complex := fun z p =>
  logPrime p * Complex.cpow (p.val : Complex) (-2 * (1 + z)) /
    (1 - Complex.cpow (p.val : Complex) (-(1 + z)))
let R : Complex → Complex := fun z => tsum (remainderTerm z)
let D : Complex → Complex := fun z => -logDeriv riemannZeta (1 + z) - R z
let isZeroInRange : Complex → Prop := fun ρ =>
  (1 / 2 : Real) < Complex.re ρ ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0
let hasResidue : Complex → Complex → Prop := fun a c =>
  ∃ ε : Real, 0 < ε ∧ ∀ r : Real, 0 < r → r < ε →
    circleIntegral D a r = (2 * (Real.pi : Complex) * Complex.I) * c
(∀ z : Complex, 0 < Complex.re z → HasSum (primeTerm z) (D z)) ∧
(∀ z ∈ halfPlane, Summable (remainderTerm z)) ∧
MeromorphicOn D halfPlane ∧
hasResidue 0 1 ∧
(∀ ρ : Complex, isZeroInRange ρ →
  ∃ m : Nat, 0 < m ∧ analyticOrderAt riemannZeta ρ = (m : ENat) ∧
    hasResidue (ρ - 1) (-(m : Complex))) ∧
(∀ z ∈ halfPlane, meromorphicOrderAt D z < 0 ↔
  z = 0 ∨ ∃ ρ : Complex, isZeroInRange ρ ∧ z = ρ - 1)
) :=
(by
  dsimp only
  let P (z : ℂ) : Prop := z=0 ∨ ∃ ρ : ℂ, ((1/2:ℝ)<ρ.re ∧ ρ≠1 ∧ riemannZeta ρ=0) ∧ z=ρ-1
  have hR : AnalyticOnNhd ℂ PDCNormal.R PDCNormal.halfPlane := PDCNormal.R_analytic
  have h0 : (0:ℂ) ∈ PDCNormal.halfPlane := by norm_num [PDCNormal.halfPlane]
  obtain ⟨g0,hg0,he0⟩ := PDCLocal.at_zero
  have he0' : PDCLocal.shifted =ᶠ[𝓝[≠] (0:ℂ)] fun z => 1/(z-0)+g0 z := by
    filter_upwards [he0] with z hz
    simpa only [sub_zero] using hz
  have r0 := PDCContour.pole_sub_analytic hg0 (hR 0 h0) he0' one_ne_zero
  have hzeta (ρ : ℂ) (hr : (1/2:ℝ)<ρ.re) (hρ : ρ≠1) (hz : riemannZeta ρ=0) :
      ∃ m : Nat, 0<m ∧ analyticOrderAt riemannZeta ρ = (m:ENat) ∧
        PDCContour.Residue (fun z => PDCLocal.shifted z-PDCNormal.R z) (ρ-1) (-(m:ℂ)) := by
    obtain ⟨m,hm,ha,g,hg,he⟩ := PDCLocal.at_zeta_zero ρ hρ hz
    have hs : ρ-1 ∈ PDCNormal.halfPlane := by change -(1/2:ℝ)<(ρ-1).re; simp; linarith
    have hc : -(m:ℂ) ≠ 0 := by exact neg_ne_zero.mpr (by exact_mod_cast hm.ne')
    exact ⟨m,hm,ha,(PDCContour.pole_sub_analytic hg (hR _ hs) he hc).2.2⟩
  have hp : ∀ z ∈ PDCNormal.halfPlane, P z → ∃ c g, c≠0 ∧ AnalyticAt ℂ g z ∧
        PDCLocal.shifted =ᶠ[𝓝[≠] z] fun w => c/(w-z)+g w := by
    intro z hz h
    rcases h with rfl|⟨ρ,⟨hr,hρ,hzero⟩,rfl⟩
    · exact ⟨1,g0,one_ne_zero,hg0,he0'⟩
    · obtain ⟨m,hm,ha,g,hg,he⟩ := PDCLocal.at_zeta_zero ρ hρ hzero
      exact ⟨-(m:ℂ),g,neg_ne_zero.mpr (by exact_mod_cast hm.ne'),hg,he⟩
  have hn : ∀ z ∈ PDCNormal.halfPlane, ¬P z → AnalyticAt ℂ PDCLocal.shifted z := by
    intro z hz h
    have hz0 : z≠0 := fun he => h (Or.inl he)
    have h1 : 1+z≠1 := by intro he; apply hz0; linear_combination he
    have hr : (1/2:ℝ)<(1+z).re := by
      change -(1/2:ℝ)<z.re at hz
      simp; linarith
    have hne : riemannZeta (1+z)≠0 := by
      intro hzero
      apply h
      exact Or.inr ⟨1+z,⟨hr,h1,hzero⟩,by ring⟩
    exact PDCLocal.regular z h1 hne
  obtain ⟨hM,hO⟩ := PDCContour.assemble hR hp hn
  exact ⟨PDCSplit.split,PDCNormal.remainder_summable,hM,r0.2.2,
    fun ρ hρ => hzeta ρ hρ.1 hρ.2.1 hρ.2.2,hO⟩
)
