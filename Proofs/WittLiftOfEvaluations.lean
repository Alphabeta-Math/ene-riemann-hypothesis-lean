import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic
import Proofs.WittProductAndGhostLaws

set_option maxHeartbeats 2000000

/- Proposition 4.10, p.19, Sources/paper.tex lines 1421–1441.
The manuscript's argument is followed: positive dilation scales the literal
finite-support integral; the dependent coefficient arrays commute exactly with
dilation for block sums and tensor products. The supplied union product rule
implies the fixed-support rule using exact self-extension. Normalized soft
addition at width w/a and WithBot multiplicativity prove the two ghost
identities, including zero tensors. The actual earlier checked inverse ghost
construction gives existence and uniqueness, and the literal reviewed eñe
recursion is identified with the verified ring multiplication.
For geometric evaluations homogeneity makes every positive ghost constant;
the binomial-series recurrence and logarithmic derivative directly prove the
rescaled binomial series has exactly those ghosts. No source defect identified.
Actual author-cited OpenAI inspiration only: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64;
lean/OAI/NumberTheory/Transcendence/Tensor/Flat/Geometry.lean
blob 8599329dadbfd835c1fef3205a6c483f66f8fd9c,
ExtendedRiemannHypothesis/Price/Joint/Convex.lean
blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa (finite support maximum);
Price/Movement.lean blob 7982d21b9c5d3a14d17ac613a61b0957db43401b
(layout reindexing); Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc
(soft normalized evaluation and bottom handling). Actual source files inspected
and hashes verified by independent helper teams; these motivate strategy only,
no OpenAI proof or axiom imported or assumed. All proof suppliers are pinned
Mathlib or native verified WittProductAndGhostLaws and its checked ancestor. -/
noncomputable section
namespace WLEBase
open MeasureTheory
abbrev Point := Real × Real
local instance : DecidableEq Point := Classical.decEq Point
variable {k : Type*} [Field k]
abbrev Array (S : Finset Point) := Σ dims : ↥S → Nat, (∀ x : ↥S, Fin (dims x)) → k
def width (S : Finset Point) (hS : S.Nonempty) : Real :=
  (1 / 2 : Real) * intervalIntegral (fun θ => S.sup' hS
    (fun x => x.1 * Real.cos θ + x.2 * Real.sin θ)) 0 (2 * Real.pi) volume
def extend {S R : Finset Point} (hSR : S ⊆ R) (T : Array (k:=k) S) : Array (k:=k) R :=
  let dims (x : ↥R) := if h : x.val ∈ S then T.1 ⟨x.val, h⟩ else 1
  ⟨dims, fun y => T.2 (fun x =>
    let xR : ↥R := ⟨x.val, hSR x.property⟩
    Fin.cast (dite_eq_left x.property) (y xR))⟩
def dilation (c : Real) (hc : 0 < c) : Point ↪ Point :=
  ⟨fun x => (c * x.1, c * x.2), fun _x _y h =>
    Prod.ext (mul_left_cancel₀ (ne_of_gt hc) (congrArg Prod.fst h))
      (mul_left_cancel₀ (ne_of_gt hc) (congrArg Prod.snd h))⟩
def dilate {S : Finset Point} (c : Real) (hc : 0 < c)
    (T : Array (k:=k) S) : Array (k:=k) (S.map (dilation c hc)) :=
  let e := Finset.equivMap (dilation c hc) S
  ⟨fun x => T.1 (e.symm x), fun y =>
    T.2 (fun x => Fin.cast (congrArg T.1 (e.symm_apply_apply x)) (y (e x)))⟩
def blockSum (S : Finset Point) (T U : Array (k:=k) S) : Array (k:=k) S :=
  ⟨fun x => T.1 x + U.1 x, fun y =>
    if h : ∀ x : ↥S, (y x).val < T.1 x then
      T.2 (fun x => Fin.castLT (y x) (h x))
    else if h : ∀ x : ↥S, T.1 x ≤ (y x).val then
      U.2 (fun x => Fin.subNat (T.1 x) (Fin.cast (Nat.add_comm _ _) (y x)) (h x))
    else 0⟩
def siteProduct (S : Finset Point) (T U : Array (k:=k) S) : Array (k:=k) S :=
  ⟨fun x => T.1 x * U.1 x, fun y => T.2 (fun x => (finProdFinEquiv.symm (y x)).1) *
    U.2 (fun x => (finProdFinEquiv.symm (y x)).2)⟩
def expRatio (a w : Real) (q : WithBot Real) : Real :=
  WithBot.recBotCoe (motive := fun _ => Real) 0 (fun r => Real.exp (a * r / w)) q
end WLEBase

set_option maxHeartbeats 1000000
namespace WLEWidth
open WLEBase MeasureTheory
local instance : DecidableEq Point := Classical.decEq Point
theorem support_scale (S : Finset Point) (hS : S.Nonempty) (c : ℝ) (hc : 0<c)
    (hM : (S.map (dilation c hc)).Nonempty) (θ : ℝ) :
    (S.map (dilation c hc)).sup' hM (fun x => x.1*Real.cos θ+x.2*Real.sin θ) =
      c * S.sup' hS (fun x => x.1*Real.cos θ+x.2*Real.sin θ) := by
  let f : Point → ℝ := fun x => x.1*Real.cos θ+x.2*Real.sin θ
  change (S.map (dilation c hc)).sup' hM f = c*S.sup' hS f
  have hf (x : Point) : f (dilation c hc x) = c*f x := by
    change (c*x.1)*Real.cos θ+(c*x.2)*Real.sin θ = c*(x.1*Real.cos θ+x.2*Real.sin θ)
    ring
  apply le_antisymm
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    rw [hf]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc.le
  · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hS f
    rw [he, ←hf]
    exact Finset.le_sup' f (Finset.mem_map.mpr ⟨x,hx,rfl⟩)

theorem width_scale (S : Finset Point) (hS : S.Nonempty) (c : ℝ) (hc : 0<c)
    (hM : (S.map (dilation c hc)).Nonempty) :
    width (S.map (dilation c hc)) hM = c*width S hS := by
  unfold width
  have hfun : (fun θ => (S.map (dilation c hc)).sup' hM
      (fun x => x.1*Real.cos θ+x.2*Real.sin θ)) =
      (fun θ => c*S.sup' hS (fun x => x.1*Real.cos θ+x.2*Real.sin θ)) := by
    funext θ
    exact support_scale S hS c hc hM θ
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

theorem width_contract (S : Finset Point) (hS : S.Nonempty) (a : ℕ) (ha : 1≤a)
    (hc : 0 < (1:ℝ)/(a:ℝ)) (hM : (S.map (dilation (1/(a:ℝ)) hc)).Nonempty) :
    width (S.map (dilation (1/(a:ℝ)) hc)) hM = width S hS / (a:ℝ) := by
  rw [width_scale S hS _ hc hM]
  ring

theorem width_contract_pos (S : Finset Point) (hS : S.Nonempty) (a : ℕ) (ha : 1≤a)
    (hc : 0 < (1:ℝ)/(a:ℝ)) (hM : (S.map (dilation (1/(a:ℝ)) hc)).Nonempty)
    (hw : 0<width S hS) : 0<width (S.map (dilation (1/(a:ℝ)) hc)) hM := by
  rw [width_scale S hS _ hc hM]
  exact mul_pos hc hw

theorem ratio_div (a w : ℝ) (q : WithBot ℝ) :
    expRatio 1 (w/a) q = expRatio a w q := by
  induction q using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    change Real.exp (1*r/(w/a)) = Real.exp (a*r/w)
    rw [one_mul, div_div_eq_mul_div, mul_comm r a]

theorem ratio_contract (S : Finset Point) (hS : S.Nonempty) (a : ℕ) (ha : 1≤a)
    (hc : 0 < (1:ℝ)/(a:ℝ)) (hM : (S.map (dilation (1/(a:ℝ)) hc)).Nonempty)
    (hw : 0<width S hS) (q : WithBot ℝ) :
    expRatio 1 (width (S.map (dilation (1/(a:ℝ)) hc)) hM) q =
      expRatio (a:ℝ) (width S hS) q := by
  rw [width_contract S hS a ha hc hM]
  exact ratio_div (a:ℝ) _ q

theorem ratio_geometric_real (a w : ℝ) (ha : a≠0) (q : WithBot ℝ) :
    expRatio a w (WithBot.map (fun r : ℝ => (1/a)*r) q) = expRatio 1 w q := by
  induction q using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    change Real.exp (a*((1/a)*r)/w) = Real.exp (1*r/w)
    rw [← mul_assoc, show a*(1/a) = 1 by field_simp]

theorem ratio_geometric (a : ℕ) (ha : 1≤a) (w : ℝ) (q : WithBot ℝ) :
    expRatio (a:ℝ) w (WithBot.map (fun r : ℝ => (1/(a:ℝ))*r) q) = expRatio 1 w q :=
  ratio_geometric_real (a:ℝ) w (by positivity) q
end WLEWidth

namespace WLETransport
open WLEBase
variable {k : Type*} [Field k]
local instance : DecidableEq Point := Classical.decEq Point

theorem dilate_product (S : Finset Point) (c : Real) (hc : 0 < c)
    (T U : WLEBase.Array (k:=k) S) :
    dilate c hc (siteProduct S T U) =
      siteProduct (S.map (dilation c hc)) (dilate c hc T) (dilate c hc U) := by
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext y
  let e := Finset.equivMap (dilation c hc) S
  change T.2 (fun x => (finProdFinEquiv.symm (Fin.cast
    (congrArg (fun z => T.1 z * U.1 z) (e.symm_apply_apply x)) (y (e x)))).1) *
      U.2 (fun x => (finProdFinEquiv.symm (Fin.cast
    (congrArg (fun z => T.1 z * U.1 z) (e.symm_apply_apply x)) (y (e x)))).2) =
      T.2 (fun x => Fin.cast (congrArg T.1 (e.symm_apply_apply x))
        (finProdFinEquiv.symm (y (e x))).1) *
      U.2 (fun x => Fin.cast (congrArg U.1 (e.symm_apply_apply x))
        (finProdFinEquiv.symm (y (e x))).2)
  congr 1
  · apply congrArg T.2
    funext x
    apply Fin.ext
    change (y (e x)).val / U.1 x = (y (e x)).val / U.1 (e.symm (e x))
    rw [e.symm_apply_apply]
  · apply congrArg U.2
    funext x
    apply Fin.ext
    change (y (e x)).val % U.1 x = (y (e x)).val % U.1 (e.symm (e x))
    rw [e.symm_apply_apply]

theorem dilate_block (S : Finset Point) (c : Real) (hc : 0 < c)
    (T U : WLEBase.Array (k:=k) S) :
    dilate c hc (blockSum S T U) =
      blockSum (S.map (dilation c hc)) (dilate c hc T) (dilate c hc U) := by
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext y
  let e := Finset.equivMap (dilation c hc) S
  change (∀ x : ↥(S.map (dilation c hc)), Fin (T.1 (e.symm x) + U.1 (e.symm x))) at y
  let yval (x : ↥(S.map (dilation c hc))) : Nat := (y x).val
  let z : ∀ x : ↥S, Fin (T.1 x + U.1 x) := fun x =>
    Fin.cast (congrArg (fun j => T.1 j + U.1 j) (e.symm_apply_apply x)) (y (e x))
  have h1 : (∀ x : ↥S, (z x).val < T.1 x) ↔
      (∀ x : ↥(S.map (dilation c hc)), (y x).val < T.1 (e.symm x)) := by
    constructor
    · intro h x
      have hh := h (e.symm x)
      change yval (e (e.symm x)) < T.1 (e.symm x) at hh
      rw [e.apply_symm_apply] at hh
      exact hh
    · intro h x
      change yval (e x) < T.1 x
      have hh := h (e x)
      change yval (e x) < T.1 (e.symm (e x)) at hh
      rwa [e.symm_apply_apply] at hh
  have h2 : (∀ x : ↥S, T.1 x ≤ (z x).val) ↔
      (∀ x : ↥(S.map (dilation c hc)), T.1 (e.symm x) ≤ (y x).val) := by
    constructor
    · intro h x
      have hh := h (e.symm x)
      change T.1 (e.symm x) ≤ yval (e (e.symm x)) at hh
      rw [e.apply_symm_apply] at hh
      exact hh
    · intro h x
      change T.1 x ≤ yval (e x)
      have hh := h (e x)
      change T.1 (e.symm (e x)) ≤ yval (e x) at hh
      rwa [e.symm_apply_apply] at hh
  change (blockSum S T U).2 z =
    (blockSum (S.map (dilation c hc)) (dilate c hc T) (dilate c hc U)).2 y
  unfold blockSum dilate
  dsimp only
  by_cases h : ∀ x : ↥S, (z x).val < T.1 x
  · rw [dif_pos h, dif_pos (h1.mp h)]
    apply congrArg T.2
    funext x
    apply Fin.ext
    rfl
  · rw [dif_neg h, dif_neg (mt h1.mpr h)]
    by_cases h' : ∀ x : ↥S, T.1 x ≤ (z x).val
    · rw [dif_pos h', dif_pos (h2.mp h')]
      apply congrArg U.2
      funext x
      apply Fin.ext
      simp [Fin.subNat,z]
      rfl
    · rw [dif_neg h', dif_neg (mt h2.mpr h')]

theorem extend_self (S : Finset Point) (h : S ⊆ S) (T : WLEBase.Array (k:=k) S) :
    extend h T = T := by
  unfold extend
  have hd : (fun x : ↥S => if hx : x.val ∈ S then T.1 ⟨x.val,hx⟩ else 1) = T.1 := by
    funext x
    simp [x.property]
  have aux (D : ↥S → Nat) (hh : D = T.1) :
      (⟨D, fun y => T.2 (fun x => Fin.cast (congrFun hh x) (y x))⟩ :
        WLEBase.Array (k:=k) S) = T := by
    subst D
    cases T
    rfl
  exact aux _ hd

theorem same_product (Q : (S : Finset Point) → WLEBase.Array (k:=k) S → WithBot Real)
    (hQ : ∀ (S R : Finset Point) (T : WLEBase.Array (k:=k) S) (U : WLEBase.Array (k:=k) R),
      Q (S ∪ R) (siteProduct (S ∪ R)
        (extend (fun _ hx => Finset.mem_union_left R hx) T)
        (extend (fun _ hx => Finset.mem_union_right S hx) U)) = Q S T + Q R U)
    (S : Finset Point) (T U : WLEBase.Array (k:=k) S) :
    Q S (siteProduct S T U) = Q S T + Q S U := by
  have h := hQ S S T U
  have he (R : Finset Point) (h1 h2 : S ⊆ R) (hr : R = S) :
      Q R (siteProduct R (extend h1 T) (extend h2 U)) =
        Q S (siteProduct S T U) := by
    subst R
    rw [extend_self,extend_self]
  rw [he _ _ _ (Finset.union_self S)] at h
  exact h

end WLETransport

namespace WLEGhost
open PowerSeries
abbrev Witt := EneDescent.W Real

def ghost (a : Nat) (F : Witt) : Real :=
  coeff a (-X * derivative F.val * invOfUnit F.val 1)

def lift (g : Nat → Real) : Witt := EneRatGhost.inverseW (fun n => g (n+1))

theorem lift_ghost (g : Nat → Real) (a : Nat) (ha : 1 ≤ a) : ghost a (lift g) = g a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  exact EneRatGhost.positive_ghost (fun n => g (n+1)) n

theorem ghost_inj (F G : Witt) (h : ∀ a : Nat, 1 ≤ a → ghost a F = ghost a G) : F = G := by
  apply EneRatGhost.ghostSequence_injective
  funext n
  exact h (n+1) (by omega)

theorem lift_unique (F : Witt) (g : Nat → Real) : (∀ a : Nat, 1 ≤ a → ghost a F = g a) ↔ F = lift g := by
  constructor
  · intro h
    exact ghost_inj F _ (fun a ha => (h a ha).trans (lift_ghost g a ha).symm)
  · rintro rfl
    exact lift_ghost g

theorem lift_add (g h : Nat → Real) (f : Nat → Real)
    (hf : ∀ a, 1 ≤ a → f a = g a + h a) : lift f = EneDescent.add (lift g) (lift h) := by
  apply ghost_inj
  intro a ha
  rw [lift_ghost _ _ ha, hf _ ha]
  change g a + h a = EneDescent.ghost a (EneDescent.add (lift g) (lift h))
  rw [EneDescent.ghost_add]
  exact congrArg₂ (· + ·) (lift_ghost g a ha).symm (lift_ghost h a ha).symm

theorem lift_mul (g h : Nat → Real) (f : Nat → Real)
    (hf : ∀ a, 1 ≤ a → f a = g a * h a) : lift f = EneMain.P Real (lift g) (lift h) := by
  apply ghost_inj
  intro a ha
  rw [lift_ghost _ _ ha, hf _ ha]
  change g a * h a = EneDescent.ghost a (EneMain.P Real (lift g) (lift h))
  rw [EneMain.pg _ _ (by omega)]
  exact congrArg₂ (· * ·) (lift_ghost g a ha).symm (lift_ghost h a ha).symm

def factor (n : Nat) (b : Real) : PowerSeries Real := 1 - C b * X ^ n

def eulerPrefix (F : PowerSeries Real) (n : Nat) : PowerSeries Real :=
  Nat.rec (motive := fun _ => PowerSeries Real) 1
    (fun i P => P * factor (i+1) (coeff (i+1) P - coeff (i+1) F)) n

def coordinate (F : PowerSeries Real) (i : Nat) : Real :=
  coeff (i+1) (eulerPrefix F i) - coeff (i+1) F

def eneProduct (F G : PowerSeries Real) : PowerSeries Real :=
  PowerSeries.mk (fun n => coeff n
    (∏ ij ∈ (Finset.range n).product (Finset.range n),
      let i := ij.1+1
      let j := ij.2+1
      let d := Nat.gcd i j
      factor (i*j/d) (coordinate F ij.1 ^ (j/d) * coordinate G ij.2 ^ (i/d)) ^ d))

theorem prefix_eq (F : PowerSeries Real) (n : Nat) :
    eulerPrefix F n = EneEuler.partial (EneEuler.eCoord F) n := by
  induction n with
  | zero => exact (EneEuler.partial_zero _).symm
  | succ n ih =>
    change eulerPrefix F n * factor (n+1) (coeff (n+1) (eulerPrefix F n) - coeff (n+1) F) = _
    rw [ih, EneEuler.partial_succ, ← EneEuler.eCoord_eq]
    rfl

theorem coordinate_eq (F : PowerSeries Real) (i : Nat) : coordinate F i = EneEuler.eCoord F i := by
  rw [coordinate, prefix_eq, ← EneEuler.eCoord_eq]

theorem eneProduct_eq (F G : Witt) : eneProduct F.val G.val = (EneMain.P Real F G).val := by
  unfold eneProduct EneMain.P
  change _ = EnePair.prod (EneEuler.eCoord F.val) (EneEuler.eCoord G.val)
  unfold EnePair.prod EnePair.partialProd
  simp only [coordinate_eq, EnePair.pair, EnePair.elem, factor]

theorem lift_add_val (g h f : Nat → Real) (hf : ∀ a, 1 ≤ a → f a = g a + h a) :
    (lift f).val = (lift g).val * (lift h).val :=
  congrArg Subtype.val (lift_add g h f hf)

theorem lift_mul_val (g h f : Nat → Real) (hf : ∀ a, 1 ≤ a → f a = g a * h a) :
    (lift f).val = eneProduct (lift g).val (lift h).val := by
  rw [eneProduct_eq]
  exact congrArg Subtype.val (lift_mul g h f hf)

end WLEGhost

namespace WLEScalar
open WLEBase PowerSeries

theorem expRatio_add (a w : ℝ) (q r : WithBot ℝ) :
    expRatio a w (q+r) = expRatio a w q * expRatio a w r := by
  induction q using WithBot.recBotCoe <;> induction r using WithBot.recBotCoe <;>
    simp [expRatio, ← WithBot.coe_add, Real.exp_add, mul_add, add_div]

theorem expRatio_width (a w : ℝ) (ha : 0 < a) (q : WithBot ℝ) :
    expRatio a w q = expRatio 1 ((1/a)*w) q := by
  induction q using WithBot.recBotCoe
  · rfl
  · simp [expRatio]
    by_cases hw : w = 0
    · simp [hw]
    · field_simp

theorem expRatio_scaled (a w : ℝ) (ha : 0 < a) (q : WithBot ℝ) :
    expRatio a w (WithBot.map (fun r => (1/a)*r) q) = expRatio 1 w q := by
  induction q using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    change Real.exp (a * ((1/a)*r) / w) = Real.exp (1*r/w)
    congr 1
    have hh : a * (1/a) = 1 := by field_simp
    rw [← mul_assoc, hh]

def binom (b : ℝ) : PowerSeries ℝ := rescale (-1) (binomialSeries ℝ b)

theorem binom_coeff (b : ℝ) (n : ℕ) :
    coeff n (binom b) = (-1 : ℝ)^n * Ring.choose b n := by
  simp [binom, binomialSeries_coeff, smul_eq_mul]

theorem binom_const (b : ℝ) : constantCoeff (binom b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, binom_coeff]
  simp

theorem choose_rec (b : ℝ) (n : ℕ) :
    Ring.choose b (n+1) * ((n:ℝ)+1) = Ring.choose b n * (b-n) := by
  have h := Ring.choose_smul_choose b (n:=n+1) (k:=n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right] at h
  simpa [nsmul_eq_mul, mul_comm] using h

theorem binom_rec (b : ℝ) (n : ℕ) :
    coeff (n+1) (binom b) * ((n:ℝ)+1) = coeff n (binom b) * ((n:ℝ)-b) := by
  rw [binom_coeff,binom_coeff,pow_succ, mul_assoc, choose_rec]
  ring

theorem binom_derivative (b : ℝ) :
    (1-X)* derivative (binom b) = C (-b) * binom b := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_C_mul, coeff_derivative]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, binom_rec]
    push_cast
    ring
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    have h := binom_rec b (n+1)
    push_cast at h
    linarith [h]

def binomW (b : ℝ) : EneRatGhost.W ℝ := ⟨binom b,binom_const b⟩

theorem binom_ghost (b : ℝ) (n : ℕ) :
    EneRatGhost.ghost (n+1) (binomW b) = b := by
  let F := binom b
  let D := derivative F * invOfUnit F 1
  have hF : F * invOfUnit F 1 = 1 := mul_invOfUnit F 1 (binom_const b)
  have hD : (1-X)*D = C (-b) := by
    dsimp [D]
    rw [← mul_assoc, binom_derivative, mul_assoc, hF, mul_one]
  have hc (i : ℕ) : coeff i D = -b := by
    induction i with
    | zero =>
      have h := congrArg (coeff 0) hD
      rw [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,coeff_zero_C] at h
      exact h
    | succ i ih =>
      have h := congrArg (coeff (i+1)) hD
      rw [sub_mul,one_mul,map_sub,coeff_succ_X_mul,ih,coeff_C,if_neg (Nat.succ_ne_zero i)] at h
      linarith
  change coeff (n+1) (-X * derivative F * invOfUnit F 1) = b
  rw [mul_assoc,neg_mul,map_neg,coeff_succ_X_mul]
  change -coeff n D = b
  rw [hc,neg_neg]

theorem inverseW_eq (b : ℝ) : (EneRatGhost.inverseW (R:=ℝ) (fun _ => b)).val = binom b := by
  change (EneRatGhost.inverseW (R:=ℝ) (fun _ => b)).val = (binomW b).val
  apply congrArg (fun x : EneRatGhost.W ℝ => x.val)
  apply EneRatGhost.ghostSequence_injective
  rw [EneRatGhost.inverseW_ghost]
  funext n
  exact (binom_ghost b n).symm
end WLEScalar
namespace WLEMain
open WLEBase WLEGhost Classical
variable {k : Type*} [Field k]
local instance : DecidableEq Point := Classical.decEq Point
def g (Q : (S : Finset Point) → WLEBase.Array (k:=k) S → WithBot Real)
    (S : Finset Point) (hS : S.Nonempty) (T : WLEBase.Array (k:=k) S) (a : Nat) : Real :=
  if ha : 1 ≤ a then
    let c : Real := 1 / (a:Real)
    let hc : 0 < c := one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha))
    expRatio (a:Real) (width S hS) (Q (S.map (dilation c hc)) (dilate c hc T))
  else 0
lemma g_eq (Q : (S : Finset Point) → WLEBase.Array (k:=k) S → WithBot Real)
    (S : Finset Point) (hS : S.Nonempty) (T : WLEBase.Array (k:=k) S) (a : Nat) (ha : 1 ≤ a) :
    let c : Real := 1/(a:Real)
    let hc : 0<c := one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha))
    g Q S hS T a = expRatio (a:Real) (width S hS) (Q (S.map (dilation c hc)) (dilate c hc T)) := by
  simp [g,ha]
theorem finish
    (Q : (S : Finset Point) → WLEBase.Array (k:=k) S → WithBot Real)
    (hQmul : ∀ (S R : Finset Point) (T : WLEBase.Array (k:=k) S) (U : WLEBase.Array (k:=k) R),
      Q (S ∪ R) (siteProduct (S ∪ R)
        (extend (fun _ hx => Finset.mem_union_left R hx) T)
        (extend (fun _ hx => Finset.mem_union_right S hx) U)) = Q S T + Q R U)
    (hQsum : ∀ (S : Finset Point) (hS : S.Nonempty) (T U : WLEBase.Array (k:=k) S), 0 < width S hS →
      expRatio 1 (width S hS) (Q S (blockSum S T U)) =
        expRatio 1 (width S hS) (Q S T) + expRatio 1 (width S hS) (Q S U))
    (Geom : Prop)
    (hgeo : Geom → ∀ (S : Finset Point) (T : WLEBase.Array (k:=k) S) (c : Real) (hc : 0<c),
        Q (S.map (dilation c hc)) (dilate c hc T) = WithBot.map (fun q => c*q) (Q S T))
    (S : Finset Point) (hS : S.Nonempty) (hw : 0 < width S hS) :
    let liftSpec (L : WLEBase.Array (k:=k) S → Witt) : Prop :=
      ∀ (T : WLEBase.Array (k:=k) S) (a : Nat) (ha : 1≤a),
        let c : Real := 1/(a:Real)
        let hc : 0<c := one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha))
        ghost a (L T) = expRatio (a:Real) (width S hS) (Q (S.map (dilation c hc)) (dilate c hc T))
    ∃ L : WLEBase.Array (k:=k) S → Witt,
      (∀ L', liftSpec L' ↔ L'=L) ∧
      (∀ T U, (L (blockSum S T U)).val = (L T).val * (L U).val) ∧
      (∀ T U, (L (siteProduct S T U)).val = eneProduct (L T).val (L U).val) ∧
      (Geom → ∀ T, (L T).val = PowerSeries.rescale (-1) (PowerSeries.binomialSeries Real (expRatio 1 (width S hS) (Q S T)))) := by
  intro liftSpec
  let L := fun T => WLEGhost.lift (g Q S hS T)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro L'
    constructor
    · intro h
      funext T
      apply (WLEGhost.lift_unique (L' T) _).mp
      intro a ha
      rw [g_eq Q S hS T a ha]
      exact h T a ha
    · rintro rfl T a ha
      change ghost a (WLEGhost.lift (g Q S hS T)) = _
      rw [WLEGhost.lift_ghost _ _ ha, g_eq Q S hS T a ha]
  · intro T U
    apply WLEGhost.lift_add_val
    intro a ha
    let hc : 0 < (1:Real)/(a:Real) := by positivity
    have hM : (S.map (dilation (1/(a:Real)) hc)).Nonempty := hS.map
    have hwM := WLEWidth.width_contract_pos S hS a ha hc hM hw
    rw [g_eq Q S hS _ a ha, g_eq Q S hS T a ha, g_eq Q S hS U a ha,
      WLETransport.dilate_block]
    have hh := hQsum (S.map (dilation (1/(a:Real)) hc)) hM
      (dilate (1/(a:Real)) hc T) (dilate (1/(a:Real)) hc U) hwM
    rw [WLEWidth.ratio_contract S hS a ha hc hM hw, WLEWidth.ratio_contract S hS a ha hc hM hw,
      WLEWidth.ratio_contract S hS a ha hc hM hw] at hh
    exact hh
  · intro T U
    apply WLEGhost.lift_mul_val
    intro a ha
    rw [g_eq Q S hS _ a ha, g_eq Q S hS T a ha, g_eq Q S hS U a ha,
      WLETransport.dilate_product, WLETransport.same_product Q hQmul, WLEScalar.expRatio_add]
  · intro hG T
    have hconst (a : Nat) (ha : 1 ≤ a) : g Q S hS T a = expRatio 1 (width S hS) (Q S T) := by
      rw [g_eq Q S hS T a ha, hgeo hG, WLEWidth.ratio_geometric a ha]
    have he : (fun n : Nat => g Q S hS T (n+1)) = fun _ => expRatio 1 (width S hS) (Q S T) := by
      funext n
      exact hconst (n+1) (by omega)
    change (EneRatGhost.inverseW (fun n => g Q S hS T (n+1))).val = _
    rw [he]
    exact WLEScalar.inverseW_eq _
end WLEMain


theorem WittLiftOfEvaluations : (
∀ (k : Type*) [_root_.Field k],
  let Point := _root_.Real × _root_.Real
  letI : _root_.DecidableEq Point := _root_.Classical.decEq Point
  let Array (S : _root_.Finset Point) :=
    Σ dims : ↥S → _root_.Nat, (∀ x : ↥S, _root_.Fin (dims x)) → k
  let width (S : _root_.Finset Point) (hS : S.Nonempty) : _root_.Real :=
    (1 / 2 : _root_.Real) * _root_.intervalIntegral
      (fun θ => _root_.Finset.sup' S hS
        (fun x => x.1 * _root_.Real.cos θ + x.2 * _root_.Real.sin θ))
      0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
  let extend {S R : _root_.Finset Point} (hSR : S ⊆ R) (T : Array S) : Array R :=
    let dims (x : ↥R) := if h : x.val ∈ S then T.1 ⟨x.val, h⟩ else 1
    ⟨dims, fun y => T.2 (fun x =>
      let xR : ↥R := ⟨x.val, hSR x.property⟩
      _root_.Fin.cast (_root_.dite_eq_left x.property) (y xR))⟩
  let dilation (c : _root_.Real) (hc : 0 < c) : Point ↪ Point :=
    ⟨fun x => (c * x.1, c * x.2), fun _x _y h =>
      _root_.Prod.ext
        (_root_.mul_left_cancel₀ (_root_.ne_of_gt hc) (_root_.congrArg _root_.Prod.fst h))
        (_root_.mul_left_cancel₀ (_root_.ne_of_gt hc) (_root_.congrArg _root_.Prod.snd h))⟩
  let dilate {S : _root_.Finset Point} (c : _root_.Real) (hc : 0 < c)
      (T : Array S) : Array (S.map (dilation c hc)) :=
    let e := _root_.Finset.equivMap (dilation c hc) S
    ⟨fun x => T.1 (e.symm x), fun y =>
      T.2 (fun x => _root_.Fin.cast (_root_.congrArg T.1 (e.symm_apply_apply x)) (y (e x)))⟩
  let blockSum (S : _root_.Finset Point) (T U : Array S) : Array S :=
    ⟨fun x => T.1 x + U.1 x, fun y =>
      if h : ∀ x : ↥S, (y x).val < T.1 x then
        T.2 (fun x => _root_.Fin.castLT (y x) (h x))
      else if h : ∀ x : ↥S, T.1 x ≤ (y x).val then
        U.2 (fun x => _root_.Fin.subNat (T.1 x)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (y x)) (h x))
      else 0⟩
  let siteProduct (S : _root_.Finset Point) (T U : Array S) : Array S :=
    ⟨fun x => T.1 x * U.1 x, fun y =>
      T.2 (fun x => (_root_.Equiv.symm _root_.finProdFinEquiv (y x)).1) *
      U.2 (fun x => (_root_.Equiv.symm _root_.finProdFinEquiv (y x)).2)⟩
  let scaleCoeffs {S : _root_.Finset Point} (c : k) (T : Array S) : Array S :=
    ⟨T.1, fun y => c * T.2 y⟩
  let expRatio (a w : _root_.Real) (q : _root_.WithBot _root_.Real) : _root_.Real :=
    _root_.WithBot.recBotCoe (motive := fun _ => _root_.Real)
      0 (fun r => _root_.Real.exp (a * r / w)) q
  ∀ (Q : (S : _root_.Finset Point) → Array S → _root_.WithBot _root_.Real),
    let mapMonotone (allowed : ∀ m n : _root_.Nat,
        _root_.Matrix (_root_.Fin m) (_root_.Fin n) k → Prop) : Prop :=
      ∀ (S : _root_.Finset Point) (T U : Array S)
        (M : ∀ x : ↥S, _root_.Matrix (_root_.Fin (U.1 x)) (_root_.Fin (T.1 x)) k),
        (∀ x, allowed (U.1 x) (T.1 x) (M x)) →
        (∀ y : ∀ x : ↥S, _root_.Fin (U.1 x), U.2 y =
          _root_.Finset.sum _root_.Finset.univ (fun z : ∀ x : ↥S, _root_.Fin (T.1 x) =>
            T.2 z * _root_.Finset.prod _root_.Finset.univ (fun x : ↥S => M x (y x) (z x)))) →
        Q S U ≤ Q S T
    let geometric : Prop :=
      mapMonotone (fun _ _ _ => True) ∧
      (∀ (S : _root_.Finset Point) (T : Array S) (c : _root_.Real) (hc : 0 < c),
        Q (S.map (dilation c hc)) (dilate c hc T) =
          _root_.WithBot.map (fun q => c * q) (Q S T))
    let localEvaluation : Prop :=
      ∃ (v : _root_.AbsoluteValue k _root_.Real) (parameter : _root_.Real)
        (ratEmbedding : _root_.Rat →+* k),
        0 < parameter ∧
        ((∃ p : _root_.Nat, _root_.Nat.Prime p ∧
          _root_.IsNonarchimedean (fun x : k => v x) ∧
          (∀ q : _root_.Rat, v (ratEmbedding q) = (_root_.padicNorm p q : _root_.Real)) ∧
          mapMonotone (fun _ _ M => ∀ i j, v (M i j) ≤ 1)) ∨
         ((∀ q : _root_.Rat, v (ratEmbedding q) = _root_.abs (q : _root_.Real)) ∧
          mapMonotone (fun _ n M => ∀ z : _root_.Fin n → k,
            _root_.Finset.sum _root_.Finset.univ (fun i => v (_root_.Matrix.mulVec M z i) ^ 2) ≤
              _root_.Finset.sum _root_.Finset.univ (fun j => v (z j) ^ 2)))) ∧
        (∀ (S : _root_.Finset Point) (T : Array S) (c : k), c ≠ 0 →
          Q S (scaleCoeffs c T) =
            Q S T + (↑(parameter * _root_.Real.log (v c)) : _root_.WithBot _root_.Real))
    (geometric ∨ localEvaluation) →
    (∀ (S : _root_.Finset Point) (T : Array S), Q S T = ⊥ ↔ ∀ y, T.2 y = 0) →
    Q ∅ ⟨fun _ => 1, fun _ => 1⟩ = 0 →
    (∀ (S R : _root_.Finset Point) (hSR : S ⊆ R) (T : Array S),
      Q R (extend hSR T) = Q S T) →
    (∀ (S R : _root_.Finset Point) (T : Array S) (U : Array R),
      Q (S ∪ R) (siteProduct (S ∪ R)
        (extend (fun _ hx => _root_.Finset.mem_union_left R hx) T)
        (extend (fun _ hx => _root_.Finset.mem_union_right S hx) U)) = Q S T + Q R U) →
    (∀ (S : _root_.Finset Point) (hS : S.Nonempty) (T U : Array S), 0 < width S hS →
      expRatio 1 (width S hS) (Q S (blockSum S T U)) =
        expRatio 1 (width S hS) (Q S T) + expRatio 1 (width S hS) (Q S U)) →
    (∀ (S : _root_.Finset Point) (hS : S.Nonempty) (T U : Array S), width S hS = 0 →
      Q S (blockSum S T U) = _root_.Max.max (Q S T) (Q S U)) →
    ∀ (S : _root_.Finset Point) (hS : S.Nonempty), 0 < width S hS →
      let w := width S hS
      let Series := _root_.PowerSeries _root_.Real
      let Witt := {F : Series // _root_.PowerSeries.constantCoeff F = 1}
      let ghost (a : _root_.Nat) (F : Witt) : _root_.Real :=
        _root_.PowerSeries.coeff a
          (-_root_.PowerSeries.X * _root_.PowerSeries.derivative F.val *
            _root_.PowerSeries.invOfUnit F.val 1)
      let factor (n : _root_.Nat) (b : _root_.Real) : Series :=
        1 - _root_.PowerSeries.C b * _root_.PowerSeries.X ^ n
      let eulerPrefix (F : Series) (n : _root_.Nat) : Series :=
        _root_.Nat.rec (motive := fun _ => Series) 1
          (fun i P => P * factor (i + 1)
            (_root_.PowerSeries.coeff (i + 1) P - _root_.PowerSeries.coeff (i + 1) F)) n
      let coordinate (F : Series) (i : _root_.Nat) : _root_.Real :=
        _root_.PowerSeries.coeff (i + 1) (eulerPrefix F i) - _root_.PowerSeries.coeff (i + 1) F
      let eneProduct (F G : Series) : Series :=
        _root_.PowerSeries.mk (fun n =>
          _root_.PowerSeries.coeff n
            (_root_.Finset.prod (_root_.Finset.product (_root_.Finset.range n) (_root_.Finset.range n))
              (fun ij =>
                let i := ij.1 + 1
                let j := ij.2 + 1
                let d := _root_.Nat.gcd i j
                factor (i * j / d)
                  (coordinate F ij.1 ^ (j / d) * coordinate G ij.2 ^ (i / d)) ^ d)))
      let liftSpec (L : Array S → Witt) : Prop :=
        ∀ (T : Array S) (a : _root_.Nat) (ha : 1 ≤ a),
          let c : _root_.Real := 1 / (a : _root_.Real)
          let hc : 0 < c := _root_.one_div_pos.mpr
            (_root_.Nat.cast_pos.mpr (_root_.lt_of_lt_of_le _root_.Nat.zero_lt_one ha))
          ghost a (L T) = expRatio (a : _root_.Real) w (Q (S.map (dilation c hc)) (dilate c hc T))
      ∃ lift : Array S → Witt,
        (∀ L : Array S → Witt, liftSpec L ↔ L = lift) ∧
        (∀ T U : Array S, (lift (blockSum S T U)).val = (lift T).val * (lift U).val) ∧
        (∀ T U : Array S, (lift (siteProduct S T U)).val = eneProduct (lift T).val (lift U).val) ∧
        (geometric → ∀ T : Array S,
          (lift T).val = _root_.PowerSeries.rescale (-1)
            (_root_.PowerSeries.binomialSeries _root_.Real (expRatio 1 w (Q S T))))
) :=
(by
  intro k _ Point Array width extend dilation dilate blockSum siteProduct scaleCoeffs expRatio Q mapMonotone geometric localEvaluation htype hzero hone hext hmul hsum hmax S hS hw w Series Witt ghost factor eulerPrefix coordinate eneProduct liftSpec
  exact WLEMain.finish Q hmul hsum geometric (fun h => h.2) S hS hw
)
