import Base
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
set_option maxHeartbeats 1600000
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
#print axioms CPFAssembly.rapid
#print axioms CPFAssembly.zero_summable
#print axioms CPFAssembly.cut_tendsto
#print axioms CPFAssembly.sum_poles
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
#print axioms CPFAssembly.finite_contour
#print axioms CPFAssembly.left_integrable
#print axioms CPFAssembly.right_integrable
#print axioms CPFAssembly.integral_inversion
#print axioms CPFAssembly.power_integral
#print axioms CPFAssembly.actual_shift
#print axioms CPFAssembly.all_power_formula
noncomputable section
namespace CPEShift
open MeasureTheory Complex Set Filter Real
open scoped Topology
def B0 : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def W0 : ℝ → ℂ := fun v => (B0 v : ℂ)
def WM (M : ℝ) : ℝ → ℂ := fun v => W0 (v+M)
def WT (W : ℝ→ℂ) (z : ℂ) : ℂ := ∫ v, W v * Complex.exp (z*(v:ℂ))
def Mass (A : ℕ) (W : ℝ→ℂ) : ℝ :=
    ∫ y : ℝ, (1+|y|)^A * ‖WT W (-(3/2:ℂ)+(y:ℂ)*I)‖
def weighted (α : ℝ) (W : ℝ→ℂ) := Set.range fun v => Real.exp (α*v)*‖W v‖
theorem W0_one : W0 0 = 1 := by
  unfold W0
  rw [B0.one_of_mem_closedBall]
  · norm_num
  · simp [B0]
theorem W0_comp : HasCompactSupport W0 := B0.hasCompactSupport.comp_left Complex.ofReal_zero
theorem W0_smooth : ContDiff ℝ ((⊤:ENat):WithTop ENat) W0 := Complex.ofRealCLM.contDiff.comp B0.contDiff
theorem WM_smooth (M : ℝ) : ContDiff ℝ ((⊤:ENat):WithTop ENat) (WM M) :=
  W0_smooth.comp (contDiff_id.add contDiff_const)
theorem WM_comp (M : ℝ) : HasCompactSupport (WM M) := W0_comp.comp_homeomorph (Homeomorph.addRight M)
theorem transform (M : ℝ) (z : ℂ) : WT (WM M) z = Complex.exp (-z*(M:ℂ)) * WT W0 z := by
  unfold WT
  rw [←integral_const_mul]
  rw [←integral_add_right_eq_self (fun v : ℝ => Complex.exp (-z*(M:ℂ)) * (W0 v * Complex.exp (z*(v:ℂ)))) M]
  apply integral_congr_ae
  apply ae_of_all _ _
  intro v
  simp only [WM,Complex.ofReal_add]
  calc
    _ = W0 (v+M)*Complex.exp ((-z*(M:ℂ)) + z*((v:ℂ)+(M:ℂ))) := by congr 2 <;> ring
    _ = _ := by rw [Complex.exp_add]; ring
theorem mass_shift (A : ℕ) (M : ℝ) : Mass A (WM M) = Real.exp (3*M/2) * Mass A W0 := by
  unfold Mass
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all _ _
  intro y
  dsimp only
  rw [transform,norm_mul,Complex.norm_exp]
  have h : (-(-(3/2:ℂ)+(y:ℂ)*I)*(M:ℂ)).re = 3*M/2 := by norm_num [Complex.mul_re,Complex.add_re,Complex.neg_re,Complex.div_re]; ring
  rw [h]
  ring
theorem weighted_val (α M v : ℝ) : Real.exp (α*v)*‖WM M v‖ =
    Real.exp (-α*M)*(Real.exp (α*(v+M))*‖W0 (v+M)‖) := by
  unfold WM
  rw [←mul_assoc,←Real.exp_add]
  congr 2 <;> ring
theorem weighted_shift (α M : ℝ) (hb : BddAbove (weighted α W0)) :
    sSup (weighted α (WM M)) = Real.exp (-α*M) * sSup (weighted α W0) := by
  have hp : 0 < Real.exp (-α*M) := Real.exp_pos _
  have hne : (weighted α W0).Nonempty := Set.range_nonempty _
  have hnM : (weighted α (WM M)).Nonempty := Set.range_nonempty _
  have hbM : BddAbove (weighted α (WM M)) := by
    refine ⟨Real.exp (-α*M)*sSup (weighted α W0),?_⟩
    rintro _ ⟨v,rfl⟩
    dsimp only
    rw [weighted_val]
    exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨v+M,rfl⟩) hp.le
  apply le_antisymm
  · apply csSup_le hnM
    rintro _ ⟨v,rfl⟩
    dsimp only
    rw [weighted_val]
    exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨v+M,rfl⟩) hp.le
  · rw [mul_comm,←le_div_iff₀ hp]
    apply csSup_le hne
    rintro _ ⟨v,rfl⟩
    dsimp only
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have hh := le_csSup hbM (show Real.exp (α*(v-M))*‖WM M (v-M)‖ ∈ weighted α (WM M) from ⟨v-M,rfl⟩)
    rw [weighted_val] at hh
    simpa only [sub_add_cancel] using hh
theorem at_shift (M s x : ℝ) : WM M (x-(s+M)) = W0 (x-s) := by
  unfold WM
  congr 1
  ring
theorem zero_shift (M s : ℝ) (z c : ℂ) :
    c * WT (WM M) z * Complex.exp (z*(s+M:ℝ)) = c * WT W0 z * Complex.exp (z*(s:ℂ)) := by
  rw [transform,Complex.ofReal_add]
  calc
    _ = c * WT W0 z * (Complex.exp (-z*(M:ℂ)) * Complex.exp (z*((s:ℂ)+(M:ℂ)))) := by ring
    _ = _ := by rw [←Complex.exp_add]; congr 2 <;> ring
theorem zero0 (M : ℝ) : WT (WM M) 0 = WT W0 0 := by rw [transform]; simp
theorem error_shift (A : ℕ) (α M s R : ℝ) (hb : BddAbove (weighted α W0)) :
    Real.exp (-3*(s+M)/2)*Mass A (WM M) +
      Real.exp (-α*(s+M))*R*sSup (weighted α (WM M)) =
    Real.exp (-3*s/2)*Mass A W0 +
      Real.exp (-α*s-2*α*M)*R*sSup (weighted α W0) := by
  rw [mass_shift,weighted_shift α M hb]
  congr 1
  · rw [←mul_assoc,←Real.exp_add]; congr 2 <;> ring
  · calc
      _ = (Real.exp (-α*(s+M))*Real.exp (-α*M))*R*sSup (weighted α W0) := by ring
      _ = _ := by rw [←Real.exp_add]; congr 3 <;> ring
#print axioms W0_one
#print axioms W0_smooth
#print axioms W0_comp
#print axioms WM_smooth
#print axioms WM_comp
#print axioms transform
#print axioms mass_shift
#print axioms weighted_shift
#print axioms at_shift
#print axioms zero_shift
#print axioms zero0
#print axioms error_shift
end CPEShift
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

#print axioms split
#print axioms omitted_ge
#print axioms no_fast_bound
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
lemma extract (h : Original) (α : ℝ) (hα : 0<α) (hα' : α<1/2) :
    ∃ A : Nat, ∃ K C : ℝ, 0<K ∧ Left A K ∧ 0<C ∧
      ∀ W : ℝ→ℂ, SmoothCompact W → ∀ t : ℝ, 0≤t →
        ‖prime W t-peak W t‖ ≤ C*(Real.exp (-3*t/2)*M A W + Real.exp (-α*t)*R (-α)*S α W) := by
  unfold Original at h
  dsimp only at h
  obtain ⟨A,⟨K,hK,hLeft⟩,hC⟩ := h
  obtain ⟨C,hC,hWe⟩ := hC α hα hα'
  refine ⟨A,K,C,hK,hLeft,hC,?_⟩
  intro W hW t ht
  have hh := (hWe W (Or.inl hW)).2.2.2.2 t ht
  exact hh.2.2

lemma translation_limit (α C Rb MS SV s : ℝ) (hα : 0<α) (hC : 0<C)
    (x : ℝ) (h : ∀ b : ℝ, 0≤b →
      x ≤ C*(Real.exp (-3*(s+b)/2)*(Real.exp (3*b/2)*MS) +
        Real.exp (-α*(s+b))*Rb*(Real.exp (-α*b)*SV))) :
    x ≤ C*Real.exp (-3*s/2)*MS := by
  have hlim : Tendsto (fun b : ℝ => Real.exp (-α*(s+2*b))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro y
    filter_upwards [eventually_ge_atTop ((-y-α*s)/(2*α))] with b hb
    have hh := (div_le_iff₀ (show 0<2*α by positivity)).1 hb
    nlinarith
  have hlim' : Tendsto (fun b : ℝ => C*(Real.exp (-3*s/2)*MS + Real.exp (-α*(s+2*b))*Rb*SV)) atTop
      (𝓝 (C*Real.exp (-3*s/2)*MS)) := by
    have hc : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
    have hm : Tendsto (fun _ : ℝ => Real.exp (-3*s/2)*MS) atTop (𝓝 (Real.exp (-3*s/2)*MS)) := tendsto_const_nhds
    have hl := hc.mul (hm.add ((hlim.mul_const Rb).mul_const SV))
    simpa [mul_assoc] using hl
  apply ge_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  have hh := h b hb
  have e1 : Real.exp (-3*(s+b)/2)* (Real.exp (3*b/2)*MS) = Real.exp (-3*s/2)*MS := by
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have e2 : Real.exp (-α*(s+b))*Rb*(Real.exp (-α*b)*SV) =
      Real.exp (-α*(s+2*b))*Rb*SV := by
    calc
      _ = (Real.exp (-α*(s+b))*Real.exp (-α*b))*Rb*SV := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  simpa only [e1,e2] using hh

lemma force_prime_bound (α C : ℝ) (hα : 0<α) (hC : 0<C) (A : Nat) (W : ℝ→ℂ)
    (htrans : ∀ b : ℝ, 0≤b → SmoothCompact (trans W b))
    (hpeak : ∀ b s : ℝ, 0≤b → 0≤s → peak (trans W b) (s+b) = peak W s)
    (hprime : ∀ b s : ℝ, 0≤b → 0≤s → prime (trans W b) (s+b) = prime W s)
    (hM : ∀ b : ℝ, 0≤b → M A (trans W b) = Real.exp (3*b/2)*M A W)
    (hS : ∀ b : ℝ, 0≤b → S α (trans W b) = Real.exp (-α*b)*S α W)
    (hbound : ∀ W : ℝ→ℂ, SmoothCompact W → ∀ t : ℝ, 0≤t →
        ‖prime W t-peak W t‖ ≤ C*(Real.exp (-3*t/2)*M A W + Real.exp (-α*t)*R (-α)*S α W)) :
    ∀ s : ℝ, 0≤s → ‖prime W s-peak W s‖ ≤ C*Real.exp (-3*s/2)*M A W := by
  intro s hs
  apply translation_limit α C (R (-α)) (M A W) (S α W) s hα hC
  intro b hb
  have hh := hbound (trans W b) (htrans b hb) (s+b) (add_nonneg hs hb)
  rwa [hpeak b s hb hs,hprime b s hb hs,hM b hb,hS b hb] at hh

lemma impossible_tail (D : ℝ)
    (h : ∀ k : ℕ, 2≤k → Real.log 2 / (2:ℝ)^k ≤ D*Real.exp (-3*((k:ℝ)*Real.log 2)/2)) : False := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let x := Real.exp (Real.log 2/2)
  have hx : 1<x := by unfold x; rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hpow : Tendsto (fun n : ℕ => x^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hx
  have hbound : ∀ k : ℕ, 2≤k → x^k ≤ D/Real.log 2 := by
    intro k hk
    have hh := h k hk
    have h2 : (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [h2,div_le_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add] at hh
    have he : -3*((k:ℝ)*Real.log 2)/2 + (k:ℝ)*Real.log 2 = -((k:ℝ)*Real.log 2/2) := by ring
    rw [he,Real.exp_neg] at hh
    have hxk : x^k = Real.exp ((k:ℝ)*Real.log 2/2) := by
      unfold x
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hxk,← div_eq_mul_inv] at hh
    apply (le_div_iff₀ hlog).2
    have hh' := (le_div_iff₀ (pow_pos (zero_lt_one.trans hx) _)).1 hh
    simpa [mul_comm] using hh'
  obtain ⟨k,hk,hbig⟩ : ∃ k : ℕ, 2≤k ∧ D/Real.log 2 < x^k := by
    have he := (hpow.eventually_gt_atTop (D/Real.log 2)).and (eventually_ge_atTop (2:ℕ))
    obtain ⟨k,hk⟩ := he.exists
    exact ⟨k,hk.2,hk.1⟩
  exact (not_lt_of_ge (hbound k hk)) hbig

theorem refute_from_checked_bridges (W : ℝ→ℂ)
    (htrans : ∀ b : ℝ, 0≤b → SmoothCompact (trans W b))
    (hpeak : ∀ b s : ℝ, 0≤b → 0≤s → peak (trans W b) (s+b) = peak W s)
    (hprime : ∀ b s : ℝ, 0≤b → 0≤s → prime (trans W b) (s+b) = prime W s)
    (hM : ∀ A b, 0≤b → M A (trans W b) = Real.exp (3*b/2)*M A W)
    (hS : ∀ α b : ℝ, 0<α → 0≤b → S α (trans W b) = Real.exp (-α*b)*S α W)
    (hPower : ∀ A K, 0<K → Left A K → ∃ J : ℝ, ∀ s : ℝ, 0≤s →
        ‖power W s-peak W s‖ ≤ J*Real.exp (-3*s/2)*M A W)
    (hTail : ∀ k : ℕ, 2≤k → Real.log 2 / (2:ℝ)^k ≤
      ‖power W ((k:ℝ)*Real.log 2)-prime W ((k:ℝ)*Real.log 2)‖) :
    ¬ Original := by
  intro h
  obtain ⟨A,K,C,hK,hLeft,hC,hbound⟩ := extract h (1/4) (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩ := hPower A K hK hLeft
  have hp := force_prime_bound (1/4) C (by norm_num) hC A W htrans hpeak hprime (hM A) (fun b hb => hS _ b (by norm_num) hb) hbound
  apply impossible_tail ((C+J)*M A W)
  intro k hk
  let s := (k:ℝ)*Real.log 2
  have hs : 0≤s := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ‖power W s-prime W s‖ := hTail k hk
    _ = ‖(power W s-peak W s) - (prime W s-peak W s)‖ := by congr 1; ring
    _ ≤ ‖power W s-peak W s‖+‖prime W s-peak W s‖ := norm_sub_le _ _
    _ ≤ _ := by
      have h1 := hJ s hs
      have h2 := hp s hs
      change _ ≤ (C+J)*M A W*Real.exp (-3*s/2)
      linarith [show J*Real.exp (-3*s/2)*M A W + C*Real.exp (-3*s/2)*M A W =
        (C+J)*M A W*Real.exp (-3*s/2) by ring]
#print axioms extract
#print axioms translation_limit
#print axioms force_prime_bound
#print axioms impossible_tail
#print axioms refute_from_checked_bridges
end CPFUniformRefute

noncomputable section
set_option maxHeartbeats 2000000
namespace CPFRefuteActual
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
abbrev W := CPEShift.W0

theorem bump_admissible : CPEWeight.admissible W := Or.inl ⟨CPEShift.W0_smooth,CPEShift.W0_comp⟩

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

theorem trans_eq (b : ℝ) : CPFUniformRefute.trans W b = CPEShift.WM b := rfl

theorem htrans (b : ℝ) (_hb : 0≤b) :
    CPFUniformRefute.SmoothCompact (CPFUniformRefute.trans W b) :=
  ⟨CPEShift.WM_smooth b,CPEShift.WM_comp b⟩

theorem hpeak (b s : ℝ) (_hb : 0≤b) (_hs : 0≤s) :
    CPFUniformRefute.peak (CPFUniformRefute.trans W b) (s+b) = CPFUniformRefute.peak W s := by
  rw [trans_eq]
  unfold CPFUniformRefute.peak
  have h0 : CPFUniformRefute.WT (CPEShift.WM b) 0 = CPFUniformRefute.WT W 0 := CPEShift.zero0 b
  rw [h0]
  congr 1
  apply tsum_congr
  intro ρ
  exact CPEShift.zero_shift b s (ρ.val-1) (XiContourAssembly.mult ρ.val:ℂ)

theorem hprime (b s : ℝ) (_hb : 0≤b) (_hs : 0≤s) :
    CPFUniformRefute.prime (CPFUniformRefute.trans W b) (s+b) = CPFUniformRefute.prime W s := by
  rw [trans_eq]
  unfold CPFUniformRefute.prime
  apply tsum_congr
  intro p
  exact congrArg (fun x : ℂ => ((Real.log (p.val:ℝ)/(p.val:ℝ)):ℂ)*x) (CPEShift.at_shift b s (Real.log (p.val:ℝ)))

theorem hM (A : Nat) (b : ℝ) (_hb : 0≤b) :
    CPFUniformRefute.M A (CPFUniformRefute.trans W b) = Real.exp (3*b/2)*CPFUniformRefute.M A W :=
  CPEShift.mass_shift A b

theorem hS (α b : ℝ) (_hα : 0<α) (_hb : 0≤b) :
    CPFUniformRefute.S α (CPFUniformRefute.trans W b) = Real.exp (-α*b)*CPFUniformRefute.S α W := by
  have hbd : BddAbove (CPEShift.weighted α W) := (CPEWeight.regular W bump_admissible).2.2.2.2 α
  exact CPEShift.weighted_shift α b hbd

theorem hPower (A : Nat) (K : ℝ) (hK : 0<K) (hLeft : CPFUniformRefute.Left A K) : ∃ J : ℝ, ∀ s : ℝ, 0≤s →
    ‖CPFUniformRefute.power W s-CPFUniformRefute.peak W s‖ ≤ J*Real.exp (-3*s/2)*CPFUniformRefute.M A W := by
  refine ⟨K/(2*Real.pi),?_⟩
  intro s hs
  rw [power_eq,peak_eq]
  exact CPFAssembly.all_power_formula W bump_admissible s hs A K hK hLeft

theorem bump_summable (s : ℝ) : Summable (fun x : Nat.Primes × Nat => ‖CFPPower.weight W s x.1 x.2‖) := by
  have hReg := CPEWeight.regular W bump_admissible
  have hWT : Integrable (fun y : ℝ => CPEWeight.WT W (CFPPower.line y)) :=
    CPEWeight.vertical0 W hReg.2.2.1 hReg.2.2.2.1 1
  exact (CFPPower.inversion W (CPEWeight.WT W) s hWT (CPFAssembly.integral_inversion W bump_admissible)).1

theorem hTail (k : Nat) (hk : 2≤k) :
    Real.log 2 / (2:ℝ)^k ≤ ‖CPFUniformRefute.power W ((k:ℝ)*Real.log 2)-CPFUniformRefute.prime W ((k:ℝ)*Real.log 2)‖ := by
  have hB0 : CPEShift.B0 0 = 1 := by
    apply CPEShift.B0.one_of_mem_closedBall
    simp [CPEShift.B0]
  have h := CFPLower.omitted_ge (fun x=> CPEShift.B0 x) (fun x=>CPEShift.B0.nonneg) hB0 k hk
    (bump_summable ((k:ℝ)*Real.log 2))
  rw [power_eq]
  have hprime' : CPFUniformRefute.prime W ((k:ℝ)*Real.log 2) =
      ∑' p : Nat.Primes, (Real.log (p.val:ℝ)/(p.val:ℝ):ℝ) * (CPEShift.B0 (Real.log (p.val:ℝ)-(k:ℝ)*Real.log 2):ℂ) := by
    unfold CPFUniformRefute.prime
    apply tsum_congr
    intro p
    simp only [Complex.ofReal_div,Complex.ofReal_natCast,CPEShift.W0,W]
  rw [hprime']
  exact h

theorem not_original : ¬ CPFUniformRefute.Original :=
  CPFUniformRefute.refute_from_checked_bridges W htrans hpeak hprime hM hS hPower hTail

#print axioms htrans
#print axioms hpeak
#print axioms hprime
#print axioms hM
#print axioms hS
#print axioms hPower
#print axioms hTail
#print axioms not_original
end CPFRefuteActual
