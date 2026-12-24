import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Proofs.WittProductAndGhostLaws
import Proofs.UniformGhostDistanceBound
import Proofs.DirectSumsOnASubset
import Proofs.SpectralSubsetWidths

set_option maxHeartbeats 2000000

/- Original source §4.3 p.16, Sources/paper.tex lines 1161–1184,
equations (4.3) and (4.4). The source's argument is followed using the actual
verified SpectralSubsetWidths normalization and multiplicativity, including
the original nonzero tensor hypotheses and positive width before division.
At zero width the previous theorem proves all relevant logs vanish. The
positive case uses explicit rescaling of elementary factors, actual verified
finite ghost law, AM-GM and uniform bounds. The raw A(X,Y) is distinguished
from A(X^1,Y^1) and their equality is proved. No source defect identified.
Actual author-cited OpenAI source inspiration, revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0:
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean
blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc (explicit tensor price
interfaces and soft normalization); and Price/Movement.lean
blob 7982d21b9c5d3a14d17ac613a61b0957db43401b (two-sided absolute
difference bounds), independently inspected by proof helpers. They motivate
the tensor-to-scalar adapter and uniform error shape only; no imported or
assumed OpenAI proofs. Pinned Mathlib and native verified local proofs are the
only proof suppliers. The direct-sum supplier is used through verified
SpectralSubsetWidths with its checked hypotheses. -/

namespace EVDTensor
open SpectralWidthBase
noncomputable section
open Classical
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

def power (I : Type v) (X : Tensor (k:=k) I) (n : Nat) : Tensor (k:=k) I :=
  Nat.rec (one I) (fun _ U => tensorProduct I U X) n

def A (B : Finset J) (F : Quot (equivalent (k:=k) J) → NNReal)
    (X Y : Tensor (k:=k) ↥B) : Real :=
  logValue F (embed B (directSum ↥B X Y)) - logValue F (diagonal B 2) -
    (1/2:Real)*(logValue F (embed B X)+logValue F (embed B Y))

theorem width_nonneg (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (hB : B.Nonempty) :
    0 ≤ width F B := by
  letI : Nonempty J := ⟨hB.choose⟩
  have hge : 1 ≤ F (tensorClass J (diagonal B 2)) := by
    rw [← SWDiagonal.diag_F_one F hF B]
    exact SWDiagonal.diag_F_mono F hF B hB (by decide)
  exact SWAnalytic.width_nonneg _ hge

theorem embed_pos (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (hB : B.Nonempty)
    (X : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) :
    0 < F (tensorClass J (embed B X)) := by
  letI : Nonempty J := ⟨hB.choose⟩
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hX' : X.2 ≠ 0 := fun hz => hX ((SWDiagonal.zero_iff X).2 hz)
  exact lt_of_lt_of_le zero_lt_one
    (SWDiagonal.positive_nonzero F hF _ ((SWNormalize.embed_ne_zero_iff B X).2 hX'))

theorem F_power (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (X : Tensor (k:=k) ↥B) (n : Nat) :
    F (tensorClass J (embed B (power ↥B X n))) = F (tensorClass J (embed B X)) ^ n := by
  induction n with
  | zero => simpa [power] using SWNormalize.F_embed_one F hF B
  | succ n ih =>
    change F (tensorClass J (embed B (tensorProduct ↥B (power ↥B X n) X))) = _
    rw [SWNormalize.F_embed_mul F hF B, ih, pow_succ]

theorem power_nonzero (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (hB : B.Nonempty) (X : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) (n : Nat) :
    tensorClass ↥B (power ↥B X n) ≠ tensorClass ↥B (zero ↥B) := by
  letI : Nonempty J := ⟨hB.choose⟩
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  intro hzero
  have h0 := (SWDiagonal.zero_iff _).1 hzero
  have he0 : (embed B (power ↥B X n)).2 = 0 := by
    by_contra hn; exact ((SWNormalize.embed_ne_zero_iff B _).1 hn) h0
  have hc : embed B (power ↥B X n) = ⟨(embed B (power ↥B X n)).1,0⟩ :=
    Sigma.ext (by rfl) (heq_of_eq he0)
  have hp := F_power F hF B X n
  rw [hc, SWNormalize.F_zero F hF] at hp
  exact (pow_ne_zero n (embed_pos F hF B hB X hX).ne') hp.symm

theorem sum_nonzero {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : Tensor (k:=k) I) (hX : tensorClass I X ≠ tensorClass I (zero I)) :
    tensorClass I (directSum I X Y) ≠ tensorClass I (zero I) := by
  intro hs
  have h0 := (SWDiagonal.zero_iff _).1 hs
  apply hX
  apply (SWDiagonal.zero_iff _).2
  funext x
  let z : (i:I)→Fin ((directSum I X Y).1 i) := fun i => Fin.castAdd (Y.1 i) (x i)
  have hz : ∀ i, (z i).val < X.1 i := fun i => (x i).isLt
  have he := congrFun h0 z
  change (directSum I X Y).2 z = 0 at he
  simp only [directSum, dif_pos hz] at he
  convert he using 2
  funext i
  apply Fin.ext
  rfl

theorem log_power (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (X : Tensor (k:=k) ↥B) (n : Nat) :
    logValue F (embed B (power ↥B X n)) = (n:Real)*logValue F (embed B X) := by
  unfold logValue
  rw [F_power F hF B, NNReal.coe_pow, Real.log_pow]

theorem zero_width_logs (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : width F B=0)
    (X : Tensor (k:=k) ↥B) (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) :
    logValue F (embed B X)=0 :=
  ((SWEndpoint.finish hJ F hF).1 B hB).2.1 hw X hX

theorem A_zero (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : width F B=0)
    (X Y : Tensor (k:=k) ↥B) (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B))
    (hY : tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B)) :
    A B F X Y = 0 := by
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hd : logValue F (diagonal B 2)=0 := by
    unfold width at hw
    exact (div_eq_zero_iff.mp hw).resolve_right (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  unfold A
  rw [zero_width_logs hJ F hF B hB hw _ (sum_nonzero X Y hX),
    zero_width_logs hJ F hF B hB hw X hX, zero_width_logs hJ F hF B hB hw Y hY, hd]
  ring

theorem A_zero_power (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : width F B=0)
    (X Y : Tensor (k:=k) ↥B) (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B))
    (hY : tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B)) (n : Nat) :
    A B F (power ↥B X n) (power ↥B Y n) = 0 :=
  A_zero hJ F hF B hB hw _ _
    (power_nonzero F hF B hB X hX n) (power_nonzero F hF B hB Y hY n)

theorem A_formula (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (X Y : Tensor (k:=k) ↥B) (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B))
    (hY : tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B)) :
    A B F X Y = width F B * Real.log
      ((Real.exp (logValue F (embed B X)/width F B) +
        Real.exp (logValue F (embed B Y)/width F B))/2) -
      (logValue F (embed B X) + logValue F (embed B Y))/2 := by
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  obtain ⟨G,hG,hGv⟩ := ((SWEndpoint.finish hJ F hF).1 B hB).2.2 hw.ne'
  have hs := hG.2.2.1 X Y
  have hv := congrArg (fun z : NNReal => (z:Real)) hs
  simp only [NNReal.coe_add] at hv
  rw [hGv _ (sum_nonzero X Y hX), hGv X hX, hGv Y hY] at hv
  have hl := congrArg Real.log hv
  rw [Real.log_exp] at hl
  have hd : logValue F (diagonal B 2) = width F B * Real.log 2 := by
    unfold width
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog]
  unfold A
  rw [Real.log_div (by positivity) (by norm_num), hd]
  have he : logValue F (embed B (directSum ↥B X Y)) =
    width F B * Real.log
      (Real.exp (logValue F (embed B X) / width F B) +
        Real.exp (logValue F (embed B Y) / width F B)) := by
    field_simp [hw.ne'] at hl
    linarith
  rw [he]
  ring

theorem A_power_formula (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (X Y : Tensor (k:=k) ↥B) (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B))
    (hY : tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B)) (n : Nat) :
    A B F (power ↥B X n) (power ↥B Y n) = width F B * Real.log
      ((Real.exp ((n:Real)*logValue F (embed B X)/width F B) +
        Real.exp ((n:Real)*logValue F (embed B Y)/width F B))/2) -
      (n:Real)*(logValue F (embed B X) + logValue F (embed B Y))/2 := by
  rw [A_formula hJ F hF B hB hw _ _ (power_nonzero F hF B hB X hX n)
    (power_nonzero F hF B hB Y hY n), log_power F hF, log_power F hF]
  ring

end
end EVDTensor

open PowerSeries
namespace EVDCenter
noncomputable section
def x (s σ : Real) := Real.exp (s/σ)
def y (t σ : Real) := Real.exp (t/σ)
def a (s t σ : Real) := Real.sqrt (x s σ / y t σ)
def c (s t σ : Real) := Real.rpow (x s σ * y t σ) (-(1:Real)/2)
def teich (u : Real) : PowerSeries Real := 1-C u*X
def ghost (n : Nat) (F : PowerSeries Real) := coeff n (-X * derivative F * invOfUnit F 1)
theorem x_pos (s σ : Real) : 0 < x s σ := Real.exp_pos _
theorem y_pos (t σ : Real) : 0 < y t σ := Real.exp_pos _
theorem a_exp (s t σ : Real) (hσ : 0<σ) :
    a s t σ = Real.exp ((s-t)/(2*σ)) := by
  unfold a x y
  rw [Real.sqrt_eq_rpow, ← Real.exp_sub, ← Real.exp_mul]
  congr 1
  field_simp <;> ring
theorem ainv_exp (s t σ : Real) (hσ : 0<σ) :
    (a s t σ)⁻¹ = Real.exp ((t-s)/(2*σ)) := by
  rw [a_exp s t σ hσ, ← Real.exp_neg]
  congr 1
  ring
theorem exp_rpow (z w : Real) : Real.rpow (Real.exp z) w = Real.exp (z*w) := by
  change Real.exp z ^ w = Real.exp (z*w)
  exact (Real.exp_mul z w).symm
theorem c_mul_x (s t σ : Real) (hσ : 0<σ) :
    c s t σ * x s σ = a s t σ := by
  rw [a_exp _ _ _ hσ]
  unfold c x y
  rw [← Real.exp_add, exp_rpow, ← Real.exp_add]
  congr 1
  field_simp <;> ring
theorem c_mul_y (s t σ : Real) (hσ : 0<σ) :
    c s t σ * y t σ = (a s t σ)⁻¹ := by
  rw [ainv_exp _ _ _ hσ]
  unfold c x y
  rw [← Real.exp_add, exp_rpow, ← Real.exp_add]
  congr 1
  field_simp <;> ring
theorem rescale_teich (c u : Real) : rescale c (teich u) = teich (c*u) := by
  have hC : rescale c (C u) = C u := by
    ext n
    cases n <;> simp [coeff_rescale,coeff_C]
  rw [teich,map_sub,map_one,map_mul,hC,rescale_X,← mul_assoc,← map_mul,mul_comm u c]
  rfl
theorem rescale_centered (s t σ : Real) (hσ : 0<σ) :
    rescale (c s t σ) (teich (x s σ)*teich (y t σ)) =
      teich (a s t σ)*teich (a s t σ)⁻¹ := by
  rw [map_mul,rescale_teich,rescale_teich,c_mul_x _ _ _ hσ,c_mul_y _ _ _ hσ]
theorem ghost_centered_exp (s t σ : Real) (hσ : 0<σ) (n : Nat) (hn : 0<n) :
    ghost n (teich (a s t σ)*teich (a s t σ)⁻¹) =
      Real.exp ((n:Real)*(s-t)/(2*σ)) + Real.exp ((n:Real)*(t-s)/(2*σ)) := by
  rw [a_exp s t σ hσ]
  have he : (Real.exp ((s-t)/(2*σ)))⁻¹ = Real.exp ((t-s)/(2*σ)) := by
    rw [← a_exp s t σ hσ,ainv_exp _ _ _ hσ]
  rw [he]
  unfold ghost teich
  rw [UGD.ghost_pair _ _ n hn]
  ring_nf
theorem ratio_rpow (s t σ : Real) (hσ : 0<σ) (n : Nat) :
    Real.rpow (x s σ / y t σ) ((n:Real)/2) =
      Real.exp ((n:Real)*(s-t)/(2*σ)) := by
  unfold x y
  rw [← Real.exp_sub, exp_rpow]
  congr 1
  field_simp <;> ring
theorem ratio_rpow_rev (s t σ : Real) (hσ : 0<σ) (n : Nat) :
    Real.rpow (y t σ / x s σ) ((n:Real)/2) =
      Real.exp ((n:Real)*(t-s)/(2*σ)) := ratio_rpow t s σ hσ n
theorem ghost_centered_rpow (s t σ : Real) (hσ : 0<σ) (n : Nat) (hn : 0<n) :
    ghost n (teich (a s t σ)*teich (a s t σ)⁻¹) =
      Real.rpow (x s σ / y t σ) ((n:Real)/2) + Real.rpow (y t σ / x s σ) ((n:Real)/2) := by
  rw [ghost_centered_exp _ _ _ hσ _ hn, ratio_rpow _ _ _ hσ, ratio_rpow_rev _ _ _ hσ]
theorem log_centered (s t σ : Real) (hσ : 0<σ) (n : Nat) (hn : 0<n) :
    σ*Real.log (ghost n (teich (a s t σ)*teich (a s t σ)⁻¹)/2) =
      σ*Real.log ((Real.rpow (x s σ/y t σ) ((n:Real)/2) +
        Real.rpow (y t σ/x s σ) ((n:Real)/2))/2) := by rw [ghost_centered_rpow _ _ _ hσ _ hn]
end
end EVDCenter


noncomputable section
namespace EVDScalar
open Real

def centered (σ s t : ℝ) (n : ℕ) : ℝ :=
  σ * Real.log ((Real.exp ((n:ℝ)*s/σ)+Real.exp ((n:ℝ)*t/σ))/2) -
    (n:ℝ)*(s+t)/2

def avg (σ s t : ℝ) (n : ℕ) : ℝ :=
  (Real.exp ((n:ℝ)*(s-t)/(2*σ)) + Real.exp ((n:ℝ)*(t-s)/(2*σ)))/2

lemma avg_pos (σ s t : ℝ) (n : ℕ) : 0 < avg σ s t n := by unfold avg; positivity

theorem center_identity (σ s t : ℝ) (hσ : 0<σ) (n : ℕ) :
    centered σ s t n = σ * Real.log (avg σ s t n) := by
  have hσ0 := ne_of_gt hσ
  have he : (Real.exp ((n:ℝ)*s/σ)+Real.exp ((n:ℝ)*t/σ))/2 =
      Real.exp ((n:ℝ)*(s+t)/(2*σ)) * avg σ s t n := by
    unfold avg
    rw [← mul_div_assoc]
    apply congrArg (fun z : ℝ => z / 2)
    calc
      _ = Real.exp ((n:ℝ)*(s+t)/(2*σ)) * Real.exp ((n:ℝ)*(s-t)/(2*σ)) +
          Real.exp ((n:ℝ)*(s+t)/(2*σ)) * Real.exp ((n:ℝ)*(t-s)/(2*σ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> field_simp <;> ring
      _ = _ := (mul_add _ _ _).symm
  unfold centered
  rw [he,Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (avg_pos _ _ _ _)),Real.log_exp]
  field_simp
  ring

theorem recip_amgm (z : ℝ) : 1 ≤ (Real.exp z + Real.exp (-z))/2 ∧
    ((Real.exp z + Real.exp (-z))/2 = 1 ↔ z=0) := by
  let x := Real.exp z
  let y := Real.exp (-z)
  have hx : 0<x := Real.exp_pos _
  have hxy : x*y = 1 := by dsimp [x,y]; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hl : 0 ≤ x*(x+y-2) := by
    calc
      x*(x+y-2) = (x-1)^2 := by nlinarith [hxy]
      _ ≥ 0 := sq_nonneg _
  have hnon : 0≤x+y-2 := nonneg_of_mul_nonneg_right hl hx
  constructor
  · change 1 ≤ (x+y)/2
    linarith
  · constructor
    · intro he
      change (x+y)/2 = 1 at he
      have hsq : (x-1)^2 = 0 := by nlinarith [hxy]
      have h1 : x=1 := by nlinarith [hsq]
      exact Real.exp_injective (h1.trans Real.exp_zero.symm)
    · intro h
      subst z
      norm_num

theorem avg_amgm (σ s t : ℝ) (hσ : 0<σ) (n : ℕ) (hn : 0<n) :
    1 ≤ avg σ s t n ∧ (avg σ s t n = 1 ↔ s=t) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let z := (n:ℝ)*(s-t)/(2*σ)
  have h := recip_amgm z
  have he : avg σ s t n = (Real.exp z+Real.exp (-z))/2 := by
    unfold avg z
    congr 2 <;> congr 1 <;> ring
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  dsimp [z]
  rw [div_eq_zero_iff, mul_eq_zero]
  simp [ne_of_gt hn',ne_of_gt hσ,sub_eq_zero]

theorem center_nonneg_eq (σ s t : ℝ) (hσ : 0<σ) (n : ℕ) (hn : 0<n) :
    0 ≤ centered σ s t n ∧ (centered σ s t n = 0 ↔ s=t) := by
  rw [center_identity σ s t hσ]
  have h := avg_amgm σ s t hσ n hn
  refine ⟨mul_nonneg hσ.le (Real.log_nonneg h.1),?_⟩
  rw [mul_eq_zero]
  simp only [ne_of_gt hσ,false_or]
  constructor
  · intro hz
    have h' : Real.exp (Real.log (avg σ s t n)) = Real.exp 0 := congrArg Real.exp hz
    rw [Real.exp_log (avg_pos _ _ _ _),Real.exp_zero] at h'
    exact h.2.mp h'
  · intro hh
    rw [h.2.mpr hh,Real.log_one]

theorem uniform_error (σ s t : ℝ) (hσ : 0<σ) (n : ℕ) (hn : 0<n) :
    0 ≤ |s-t| - (2/(n:ℝ))*centered σ s t n ∧
    |s-t| - (2/(n:ℝ))*centered σ s t n ≤ (2*σ*Real.log 2)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb := UGD.logbounds (s/σ) (t/σ) n hn
  dsimp only at hb
  have h1 : (n:ℝ)*((s/σ-t/σ)/2) = (n:ℝ)*(s-t)/(2*σ) := by field_simp <;> ring
  have h2 : (n:ℝ)*((t/σ-s/σ)/2) = (n:ℝ)*(t-s)/(2*σ) := by field_simp <;> ring
  rw [h1,h2,← sub_div, abs_div, abs_of_pos hσ] at hb
  change (n:ℝ)*(|s-t|/σ)/2 - Real.log 2 ≤ Real.log (avg σ s t n) ∧
    Real.log (avg σ s t n) ≤ (n:ℝ)*(|s-t|/σ)/2 at hb
  have hh1 := mul_le_mul_of_nonneg_left hb.1 hσ.le
  have hh2 := mul_le_mul_of_nonneg_left hb.2 hσ.le
  rw [center_identity σ s t hσ]
  have hpos : 0 < 2/(n:ℝ) := by positivity
  have hh3 := mul_le_mul_of_nonneg_left hh1 hpos.le
  have hh4 := mul_le_mul_of_nonneg_left hh2 hpos.le
  constructor <;> (field_simp [ne_of_gt hn', ne_of_gt hσ] at *; nlinarith)

end EVDScalar

namespace EVDAssembly
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
variable (F : Quot (equivalent (k:=k) J) → NNReal)
variable (B : Finset J)

noncomputable def A (U V : Tensor (k:=k) ↥B) : Real :=
  logValue F (embed B (directSum ↥B U V)) - logValue F (diagonal B 2) -
    (1/2:Real)*(logValue F (embed B U)+logValue F (embed B V))

noncomputable def power (X : Tensor (k:=k) ↥B) (n : Nat) : Tensor (k:=k) ↥B :=
  Nat.rec (one ↥B) (fun _ U => tensorProduct ↥B U X) n

lemma width_nonneg (hF : isSpectral J F) : 0 ≤ width F B :=
  SWAnalytic.width_nonneg _ (SWTree.diag_ge_one F hF B)

lemma embedded_pos (hF : isSpectral J F) (hB : B.Nonempty) (X : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) :
    0 < F (tensorClass J (embed B X)) := by
  letI : Nonempty J := ⟨hB.choose⟩
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hx : X.2 ≠ 0 := fun h => hX ((SWDiagonal.zero_iff X).2 h)
  exact lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero F hF _ ((SWNormalize.embed_ne_zero_iff B X).2 hx))

lemma embed_power_val (hF : isSpectral J F) (X : Tensor (k:=k) ↥B) (n : Nat) :
    F (tensorClass J (embed B (power B X n))) = F (tensorClass J (embed B X))^n := by
  induction n with
  | zero => exact SWNormalize.F_embed_one F hF B
  | succ n ih =>
    change F (tensorClass J (embed B (tensorProduct ↥B (power B X n) X))) = _
    rw [SWNormalize.F_embed_mul F hF, ih, pow_succ]

lemma power_nonzero (hF : isSpectral J F) (hB : B.Nonempty) (X : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) (n : Nat) :
    tensorClass ↥B (power B X n) ≠ tensorClass ↥B (zero ↥B) := by
  intro h
  have he := SWNormalize.embed_value_respect F hF B (power B X n) (zero ↥B)
  haveI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hz : (power B X n).2 = 0 := (SWDiagonal.zero_iff _).mp h
  haveI : Nonempty J := ⟨hB.choose⟩
  have hz' : (embed B (power B X n)).2 = 0 := by
    by_contra hn; exact ((SWNormalize.embed_ne_zero_iff B _).1 hn) hz
  have hv := congrArg F (SWNormalize.zero_class (embed B (power B X n)) hz')
  rw [hF.1, embed_power_val F B hF] at hv
  exact (pow_ne_zero n (ne_of_gt (embedded_pos F B hF hB X hX))) hv

lemma log_power (hF : isSpectral J F) (X : Tensor (k:=k) ↥B) (n : Nat) :
    logValue F (embed B (power B X n)) = (n:Real)*logValue F (embed B X) := by
  unfold logValue
  rw [embed_power_val F B hF, NNReal.coe_pow, Real.log_pow]

lemma sum_nonzero (hB : B.Nonempty) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B)) :
    tensorClass ↥B (directSum ↥B U V) ≠ tensorClass ↥B (zero ↥B) := by
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  intro h
  have hz := (SWDiagonal.zero_iff _).mp h
  apply hU
  apply (SWDiagonal.zero_iff U).2
  funext x
  have hv := congrFun hz (fun i => Fin.castAdd (V.1 i) (x i))
  change (directSum ↥B U V).2 _ = 0 at hv
  dsimp [directSum] at hv
  have hh : ∀ i : ↥B, ((Fin.castAdd (V.1 i) (x i)).val) < U.1 i := fun i => (x i).isLt
  rw [if_pos (show ∀ i : ↥B, (x i).val < U.1 i from fun i => (x i).isLt)] at hv
  exact hv

lemma log_diag : logValue F (diagonal B 2) = width F B * Real.log 2 := by
  unfold width
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:Real)<2))]

lemma log_sum (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : 0 < width F B) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    logValue F (embed B (directSum ↥B U V)) =
      width F B * Real.log
        (Real.exp (logValue F (embed B U)/width F B) +
         Real.exp (logValue F (embed B V)/width F B)) := by
  obtain ⟨G,hG,hEval⟩ := ((SWEndpoint.finish hJ F hF).1 B hB).2.2 (ne_of_gt hw)
  have hh := congrArg (fun t : NNReal => (t:Real)) (hG.2.2.1 U V)
  rw [NNReal.coe_add,hEval _ (sum_nonzero (k:=k) B hB U V hU),hEval U hU,hEval V hV] at hh
  have hlog := congrArg Real.log hh
  rw [Real.log_exp] at hlog
  rw [← hlog]
  exact (div_mul_cancel₀ _ (ne_of_gt hw)).symm.trans (mul_comm _ _)

lemma A_formula (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : 0 < width F B) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    A F B U V = width F B * Real.log
        (Real.exp (logValue F (embed B U)/width F B) +
         Real.exp (logValue F (embed B V)/width F B)) -
        width F B * Real.log 2 -
        (1/2:Real)*(logValue F (embed B U)+logValue F (embed B V)) := by
  unfold A
  rw [log_sum F B hJ hF hB hw U V hU hV, log_diag]

lemma scalar_center (s l r : Real) (hs : 0 < s) :
    s * Real.log (Real.exp (l/s)+Real.exp (r/s)) -
      s * Real.log 2 - (1/2:Real)*(l+r) =
     s * Real.log ((Real.exp ((l-r)/(2*s)) + Real.exp ((r-l)/(2*s)))/2) := by
  have hsum : Real.exp (l/s) + Real.exp (r/s) =
      Real.exp ((l+r)/(2*s)) * (Real.exp ((l-r)/(2*s)) + Real.exp ((r-l)/(2*s))) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> field_simp <;> ring
  have hp : 0 < Real.exp ((l-r)/(2*s)) + Real.exp ((r-l)/(2*s)) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [hsum, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hp), Real.log_exp,
    Real.log_div (ne_of_gt hp) (by norm_num)]
  field_simp
  <;> ring

lemma A_center (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : 0 < width F B) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    A F B U V = width F B * Real.log
      ((Real.exp ((logValue F (embed B U)-logValue F (embed B V))/(2*width F B)) +
        Real.exp ((logValue F (embed B V)-logValue F (embed B U))/(2*width F B)))/2) := by
  rw [A_formula F B hJ hF hB hw U V hU hV]
  exact scalar_center _ _ _ hw

lemma A_power_center (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : 0 < width F B) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) (n : Nat) :
    A F B (power B U n) (power B V n) = width F B * Real.log
      ((Real.exp ((n:Real)*(logValue F (embed B U)-logValue F (embed B V))/(2*width F B)) +
        Real.exp ((n:Real)*(logValue F (embed B V)-logValue F (embed B U))/(2*width F B)))/2) := by
  rw [A_center F B hJ hF hB hw _ _ (power_nonzero F B hF hB U hU n)
     (power_nonzero F B hF hB V hV n), log_power F B hF U n,log_power F B hF V n]
  simp only [mul_sub]

lemma A_zero_width (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : width F B = 0) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) : A F B U V = 0 := by
  have hz := ((SWEndpoint.finish hJ F hF).1 B hB).2.1 hw
  unfold A
  rw [hz _ (sum_nonzero B hB U V hU),hz U hU,hz V hV,log_diag,hw]
  simp

lemma A_one (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    A F B (power B U 1) (power B V 1) = A F B U V := by
  rcases eq_or_lt_of_le (width_nonneg F B hF) with hw | hw
  · rw [A_zero_width F B hJ hF hB hw.symm _ _ (power_nonzero F B hF hB U hU 1)
      (power_nonzero F B hF hB V hV 1), A_zero_width F B hJ hF hB hw.symm U V hU hV]
  · rw [A_power_center F B hJ hF hB hw U V hU hV 1, A_center F B hJ hF hB hw U V hU hV]
    simp

lemma log_eq_iff (hF : isSpectral J F) (hB : B.Nonempty)
    (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    logValue F (embed B U) = logValue F (embed B V) ↔
      F (tensorClass J (embed B U)) = F (tensorClass J (embed B V)) := by
  unfold logValue
  constructor
  · intro h
    have hh := congrArg Real.exp h
    rw [Real.exp_log (by exact_mod_cast embedded_pos F B hF hB U hU),
      Real.exp_log (by exact_mod_cast embedded_pos F B hF hB V hV)] at hh
    exact_mod_cast hh
  · intro h; rw [h]

lemma zero_width_endpoint (hJ : 2 ≤ Fintype.card J) (hF : isSpectral J F) (hB : B.Nonempty)
    (hw : width F B = 0) (U V : Tensor (k:=k) ↥B)
    (hU : tensorClass ↥B U ≠ tensorClass ↥B (zero ↥B))
    (hV : tensorClass ↥B V ≠ tensorClass ↥B (zero ↥B)) :
    0 ≤ A F B U V ∧
    (A F B U V = 0 ↔ F (tensorClass J (embed B U)) = F (tensorClass J (embed B V))) ∧
    ∀ n : Nat, 0 < n →
      let error := |logValue F (embed B U)-logValue F (embed B V)| -
        (2/(n:Real))*A F B (power B U n) (power B V n)
      0 ≤ error ∧ error ≤ (2*width F B*Real.log 2)/(n:Real) := by
  have hz := ((SWEndpoint.finish hJ F hF).1 B hB).2.1 hw
  have hu := hz U hU
  have hv := hz V hV
  have hEq := (log_eq_iff F B hF hB U V hU hV).1 (hu.trans hv.symm)
  rw [A_zero_width F B hJ hF hB hw U V hU hV]
  refine ⟨le_rfl, by simp [hEq], ?_⟩
  intro n hn
  dsimp only
  rw [hu,hv,A_zero_width F B hJ hF hB hw _ _ (power_nonzero F B hF hB U hU n)
    (power_nonzero F B hF hB V hV n),hw]
  simp
end EVDAssembly
namespace EVDMain
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
theorem finish (hJ : 2 ≤ Fintype.card J) (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (B : Finset J) (hB : B.Nonempty) (X Y : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B))
    (hY : tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B)) :
    let s := logValue F (embed B X)
    let t := logValue F (embed B Y)
    let σ := width F B
    let A := EVDAssembly.A F B
    let pw := EVDAssembly.power B (k:=k)
    (0 < σ →
      let x := EVDCenter.x s σ
      let y := EVDCenter.y t σ
      let a := EVDCenter.a s t σ
      let R := EVDCenter.teich a
      let RInv := EVDCenter.teich a⁻¹
      PowerSeries.rescale (EVDCenter.c s t σ) (EVDCenter.teich x * EVDCenter.teich y) = R*RInv ∧
      ∀ n : Nat, 0<n →
        let g := σ * Real.log (EVDCenter.ghost n (R*RInv)/2)
        A (pw X n) (pw Y n) = g ∧
        g = σ * Real.log ((Real.rpow (x/y) ((n:Real)/2) + Real.rpow (y/x) ((n:Real)/2))/2)) ∧
    0 ≤ A X Y ∧
    (A X Y = 0 ↔ F (tensorClass J (embed B X)) = F (tensorClass J (embed B Y))) ∧
    ∀ n : Nat, 0<n →
      let error := |s-t|-(2/(n:Real))*A (pw X n) (pw Y n)
      0 ≤ error ∧ error ≤ (2*σ*Real.log 2)/(n:Real) := by
  intro s t σ A pw
  have hσ : 0 ≤ σ := EVDAssembly.width_nonneg F B hF
  constructor
  · intro hs x y a R RInv
    refine ⟨EVDCenter.rescale_centered s t σ hs, ?_⟩
    intro n hn g
    constructor
    · change EVDAssembly.A F B (EVDAssembly.power B X n) (EVDAssembly.power B Y n) =
        σ * Real.log (EVDCenter.ghost n (EVDCenter.teich (EVDCenter.a s t σ) * EVDCenter.teich (EVDCenter.a s t σ)⁻¹)/2)
      rw [EVDAssembly.A_power_center F B hJ hF hB hs X Y hX hY n,
        EVDCenter.ghost_centered_exp s t σ hs n hn]
    · exact EVDCenter.log_centered s t σ hs n hn
  · by_cases hz : σ = 0
    · exact EVDAssembly.zero_width_endpoint F B hJ hF hB hz X Y hX hY
    · have hs : 0<σ := lt_of_le_of_ne hσ (Ne.symm hz)
      have hA (n : Nat) : A (pw X n) (pw Y n) = EVDScalar.centered σ s t n :=
        EVDTensor.A_power_formula hJ F hF B hB hs X Y hX hY n
      have hA1 : A X Y = EVDScalar.centered σ s t 1 :=
        (EVDAssembly.A_one F B hJ hF hB X Y hX hY).symm.trans (hA 1)
      obtain ⟨hnon,heq⟩ := EVDScalar.center_nonneg_eq σ s t hs 1 (by decide)
      refine ⟨hA1.symm ▸ hnon, ?_, ?_⟩
      · rw [hA1, heq]
        exact EVDAssembly.log_eq_iff F B hF hB X Y hX hY
      · intro n hn
        change 0 ≤ |s-t|-(2/(n:Real))*A (pw X n) (pw Y n) ∧
          |s-t|-(2/(n:Real))*A (pw X n) (pw Y n) ≤ (2*σ*Real.log 2)/(n:Real)
        rw [hA n]
        exact EVDScalar.uniform_error σ s t hs n hn
end EVDMain


theorem EneExactValueAndDistanceTest : (
∀ (k : Type*) (J : Type*) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (I : Type _) :=
    Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let restricts (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : Type _) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : Type _) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : Type _) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower (I : Type _) (X : Tensor I) (n : _root_.Nat) : Tensor I :=
    _root_.Nat.rec (one I) (fun _ U => tensorProduct I U X) n
  let embed (B : _root_.Finset J) (X : Tensor ↥B) : Tensor J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x => X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val))⟩
  let diagonal (B : _root_.Finset J) (r : _root_.Nat) : Tensor J :=
    ⟨fun j => if j ∈ B then r else 1, fun x =>
      @_root_.ite k (∀ i j : ↥B, (x i.val).val = (x j.val).val)
        (_root_.Classical.propDecidable _) 1 0⟩
  let teich (a : _root_.Real) : _root_.PowerSeries _root_.Real :=
    1 - _root_.PowerSeries.C a * _root_.PowerSeries.X (R := _root_.Real)
  let ghost (n : _root_.Nat) (G : _root_.PowerSeries _root_.Real) : _root_.Real :=
    _root_.PowerSeries.coeff n
      (-_root_.PowerSeries.X (R := _root_.Real) * _root_.PowerSeries.derivative G *
        _root_.PowerSeries.invOfUnit G 1)
  ∀ (F : _root_.Quot (equivalent J) → _root_.NNReal),
    F (tensorClass J (zero J)) = 0 →
    F (tensorClass J (one J)) = 1 →
    (∀ U V : Tensor J, F (tensorClass J (directSum J U V)) =
      F (tensorClass J U) + F (tensorClass J V)) →
    (∀ U V : Tensor J, F (tensorClass J (tensorProduct J U V)) =
      F (tensorClass J U) * F (tensorClass J V)) →
    (∀ U V : Tensor J, restricts J U V → F (tensorClass J V) ≤ F (tensorClass J U)) →
    ∀ (B : _root_.Finset J), _root_.Finset.Nonempty B →
      ∀ X Y : Tensor ↥B,
        tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) →
        tensorClass ↥B Y ≠ tensorClass ↥B (zero ↥B) →
        let logValue (U : Tensor J) : _root_.Real :=
          _root_.Real.log (F (tensorClass J U) : _root_.Real)
        let σ := logValue (diagonal B 2) / _root_.Real.log 2
        let A (U V : Tensor ↥B) : _root_.Real :=
          logValue (embed B (directSum ↥B U V)) - logValue (diagonal B 2) -
            (1 / 2 : _root_.Real) * (logValue (embed B U) + logValue (embed B V))
        (0 < σ →
          let x := _root_.Real.exp (logValue (embed B X) / σ)
          let y := _root_.Real.exp (logValue (embed B Y) / σ)
          let P := teich x * teich y
          let a := _root_.Real.sqrt (x / y)
          let R := teich a
          let RStarInv := teich a⁻¹
          _root_.PowerSeries.rescale (_root_.Real.rpow (x * y) (-(1 : _root_.Real) / 2)) P =
            R * RStarInv ∧
          ∀ (n : _root_.Nat), 0 < n →
            let ghostValue := σ * _root_.Real.log (ghost n (R * RStarInv) / 2)
            A (tensorPower ↥B X n) (tensorPower ↥B Y n) = ghostValue ∧
            ghostValue = σ * _root_.Real.log
              ((_root_.Real.rpow (x / y) ((n : _root_.Real) / 2) +
                _root_.Real.rpow (y / x) ((n : _root_.Real) / 2)) / 2)) ∧
        0 ≤ A X Y ∧
        (A X Y = 0 ↔ F (tensorClass J (embed B X)) = F (tensorClass J (embed B Y))) ∧
        ∀ (n : _root_.Nat), 0 < n →
          let error := _root_.abs (logValue (embed B X) - logValue (embed B Y)) -
            (2 / (n : _root_.Real)) * A (tensorPower ↥B X n) (tensorPower ↥B Y n)
          0 ≤ error ∧ error ≤ (2 * σ * _root_.Real.log 2) / (n : _root_.Real)
) :=
(by
  intro k J _ _ hJ Tensor restricts equivalent tensorClass zero one directSum tensorProduct tensorPower embed diagonal teich ghost F h0 h1 hadd hmul hmono B hB X Y hX hY logValue σ A
  letI : DecidableEq J := Classical.decEq J
  exact EVDMain.finish hJ F ⟨h0,h1,hadd,hmul,hmono⟩ B hB X Y hX hY
)
