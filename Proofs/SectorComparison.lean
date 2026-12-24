import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Proofs.SectorPressureRepetitionAndAdditivity

set_option maxHeartbeats 2000000

/- Exact manuscript Lemma 6.1, §6.1 pp.25–26, paper.tex 1843–1857.
The explicit integral folding maps and maximum nonzero summand implement the source
direct-sum bound; actual rational local maps are normalized by a largest norm entry
on each leg. Then the chosen same-length source sector inherits admissibility,
and EReal limsup estimates absorb the vanishing logarithmic count and error terms,
including infinite pressures. The previously verified SectorPressureRepetitionAndAdditivity
supplies the common exact tensor and valuation vocabulary, not the claim here.
Author-cited OpenAI actual pinned PDF §7.1 Lemma 7.2 p.46, revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Git blob
6d405a2fb3399f6a47c2b7ce703a712a78b405cd, inspected as mathematical strategy only.
Actual Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc (FlexPrice.mono_kernel)
inspires 0/1 kernel construction conceptually. Apache-2.0 lean/LICENSE blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. No imported or assumed OpenAI proof.
No genuine original-paper defect found in this proof. -/
open scoped BigOperators Topology
open Classical

namespace SectCompA
open Sect
noncomputable section
universe u
variable {K : Type u} [Field K] {J : Type} [Fintype J]

theorem width_nonneg (place : J → Point) (center : J) (hc : place center = (0,0)) :
    0 ≤ width J place := by
  classical
  let hn : (Finset.univ : Finset J).Nonempty := ⟨center,Finset.mem_univ _⟩
  unfold Sect.width
  rw [dif_pos hn]
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg_of_forall (by positivity)
  intro θ
  have h := Finset.le_sup' (f:=fun j => (place j).1 * Real.cos θ + (place j).2 * Real.sin θ)
    (Finset.mem_univ center)
  exact le_trans (by rw [hc]; simp) h

abbrev tensor (d : J → Nat) (f : ((j : J) → Fin (d j)) → K) : Tensor J K := ⟨d,f⟩

def foldMap (d : J → Nat) (j : J) (y : Fin (d j)) (x : Fin (d j + d j)) : K :=
  if x.val = y.val ∨ x.val = d j + y.val then 1 else 0

theorem fold_entries (d : J → Nat) (j : J) (y : Fin (d j)) (x : Fin (d j + d j)) :
    foldMap (K:=K) d j y x = 0 ∨ foldMap (K:=K) d j y x = 1 := by
  unfold foldMap
  split <;> simp

theorem fold_takesTo (center : J) (d : J → Nat)
    (f g : ((j : J) → Fin (d j)) → K) :
    takesTo J (directSum J (tensor d f) (tensor d g)) (tensor d (fun i => f i + g i))
      (foldMap d) := by
  classical
  intro y
  change (j : J) → Fin (d j) at y
  let a (j : J) : Fin (d j + d j) := Fin.castAdd (d j) (y j)
  let b (j : J) : Fin (d j + d j) := Fin.natAdd (d j) (y j)
  have hab : a ≠ b := by
    intro he
    have h := congrArg (fun x => (x center).val) he
    simp [a,b] at h
    have := (y center).isLt
    omega
  let term (x : (j : J) → Fin (d j + d j)) :=
    (directSum J (tensor d f) (tensor d g)).2 x * ∏ j, foldMap d j (y j) (x j)
  change f y + g y = ∑ x, term x
  have ha : term a = f y := by
    have hfirst : ∀ j, (a j).val < d j := fun j => (y j).isLt
    have hv : (fun j => Fin.castLT (a j) (hfirst j)) = y := by
      funext j; apply Fin.ext; rfl
    simp only [term, Sect.directSum, dif_pos hfirst, tensor, hv]
    have hp : (∏ j, foldMap (K:=K) d j (y j) (a j)) = 1 := by simp [foldMap,a]
    rw [hp,mul_one]
  have hb : term b = g y := by
    have hsecond : ∀ j, d j ≤ (b j).val := by intro j; simp [b]
    have hnfirst : ¬ ∀ j, (b j).val < d j := fun h => (not_lt_of_ge (hsecond center)) (h center)
    have hv : (fun j => Fin.subNat (d j) (Fin.cast (Nat.add_comm _ _) (b j)) (hsecond j)) = y := by
      funext j; apply Fin.ext; simp [b]
    simp only [term, Sect.directSum, dif_neg hnfirst, dif_pos hsecond, tensor, hv]
    have hp : (∏ j, foldMap (K:=K) d j (y j) (b j)) = 1 := by simp [foldMap,b,Nat.add_comm]
    rw [hp,mul_one]
  have hz (x : (j : J) → Fin (d j + d j)) (hxa : x ≠ a) (hxb : x ≠ b) : term x = 0 := by
    by_cases hall : ∀ j, (x j).val = (y j).val ∨ (x j).val = d j + (y j).val
    · by_cases hf : ∀ j, (x j).val < d j
      · exfalso; apply hxa; funext j; apply Fin.ext
        rcases hall j with h|h
        · exact h
        · have := hf j; omega
      · by_cases hg : ∀ j, d j ≤ (x j).val
        · exfalso; apply hxb; funext j; apply Fin.ext
          rcases hall j with h|h
          · have := hg j; have := (y j).isLt; omega
          · exact h
        · simp only [term, Sect.directSum, dif_neg hf, dif_neg hg, tensor, zero_mul]
    · push_neg at hall
      obtain ⟨j,hj⟩ := hall
      have hzero : foldMap (K:=K) d j (y j) (x j) = 0 := by simp [foldMap,hj.1,hj.2]
      have hp : (∏ l, foldMap (K:=K) d l (y l) (x l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hzero
      simp [term,hp]
  have hsum : (∑ x, term x) = ∑ x ∈ ({a,b} : Finset _), term x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    exact hz x (by intro h; apply hx; simp [h]) (by intro h; apply hx; simp [h])
  rw [hsum,Finset.sum_pair hab,ha,hb]

theorem fold_integral (v : AbsoluteValue K Real) (d : J → Nat)
    (f g : ((j : J) → Fin (d j)) → K) :
    integralMaps J v (directSum J (tensor d f) (tensor d g))
      (tensor d (fun i => f i + g i)) (foldMap d) := by
  intro j y x
  rcases fold_entries (K:=K) d j y x with h|h <;> rw [h] <;> simp

theorem fold_mono (Q : QType K) (hQ : QOps Q) (place : J → Point)
    (hinj : Function.Injective place) (center : J) (d : J → Nat)
    (f g : ((j : J) → Fin (d j)) → K) :
    Q J place (tensor d (fun i => f i + g i)) ≤
      Q J place (directSum J (tensor d f) (tensor d g)) := by
  rcases hQ with hgeo | ⟨p,v,parameter,hp,ht,hna,hv,hl⟩
  · exact (hgeo J place).1 hinj _ _ _ (fold_takesTo center d f g)
  · exact (hl J place).1 hinj _ _ _ (fold_integral v d f g) (fold_takesTo center d f g)

end
end SectCompA
namespace SectCompA
open Sect
variable {J : Type} [Fintype J]
theorem support_continuous (place : J → Point) (hn : (Finset.univ : Finset J).Nonempty) :
    Continuous (fun θ : Real => (Finset.univ : Finset J).sup' hn
      (fun j => (place j).1 * Real.cos θ + (place j).2 * Real.sin θ)) := by
  apply Continuous.finset_sup'_apply hn
  intro j _
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

theorem support_integrable (place : J → Point) (hn : (Finset.univ : Finset J).Nonempty) :
    IntervalIntegrable (fun θ : Real => (Finset.univ : Finset J).sup' hn
      (fun j => (place j).1 * Real.cos θ + (place j).2 * Real.sin θ))
      MeasureTheory.MeasureSpace.volume 0 (2 * Real.pi) :=
  (support_continuous place hn).intervalIntegrable _ _
end SectCompA

namespace SectCompB
open Sect
noncomputable section
universe u
variable {K : Type u} [Field K]
variable {J : Type} [Fintype J]

def image (T U : Tensor J K) (L : LocalMaps J T U)
    (y : ∀ j, Fin (U.1 j)) : K :=
  letI : DecidableEq J := Classical.decEq J
  ∑ x, T.2 x * ∏ j, L j (y j) (x j)

def imageTensor (T U : Tensor J K) (L : LocalMaps J T U) : Tensor J K :=
  ⟨U.1, image T U L⟩

def logNormCharge (v : AbsoluteValue K ℝ) (parameter : ℝ)
    (T U : Tensor J K) (L : LocalMaps J T U) : ℝ :=
  parameter * ∑ j, Real.log ((Finset.univ.sup (fun ij : Fin (U.1 j) × Fin (T.1 j) =>
    Real.toNNReal (v (L j ij.1 ij.2))) : NNReal) : ℝ)

def rationalMaps (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
  ∃ r : (j : J) → Matrix (Fin (U.1 j)) (Fin (T.1 j)) ℚ, ∀ j y x, L j y x = (r j y x : K)

def nonzeroImage (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
  ∃ y, image T U L y ≠ 0

def localCost (v : AbsoluteValue K ℝ) (parameter : ℝ) (T U : Tensor J K)
    (L : LocalMaps J T U) (cost : ℝ) : Prop :=
  (integralMaps J v T U L ∧ cost = 0) ∨
  (rationalMaps T U L ∧
    ((¬ nonzeroImage T U L ∧ cost = 0) ∨
      (nonzeroImage T U L ∧ cost = logNormCharge v parameter T U L)))

def localEvaluation (Q : QType K) (p : ℕ) (v : AbsoluteValue K ℝ) (parameter : ℝ) : Prop :=
  Nat.Prime p ∧ 0 < parameter ∧ IsNonarchimedean v ∧
  (∀ r : ℚ, v (r : K) = (padicNorm p r : ℝ)) ∧
  ∀ (J : Type) [Fintype J] (x : J → Point),
    (Function.Injective x → ∀ T U L, integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
    (∀ (c : K), c ≠ 0 → ∀ T, Q J x (scaleCoeff J c T) = Q J x T + ((parameter * Real.log (v c)) : EReal))

theorem image_takesTo (T U : Tensor J K) (L : LocalMaps J T U) :
    takesTo J T (imageTensor T U L) L := by intro y; rfl

theorem nonzero_entry_every_leg (T U : Tensor J K) (L : LocalMaps J T U)
    (hn : nonzeroImage T U L) (j : J) :
    ∃ (a : Fin (U.1 j)) (b : Fin (T.1 j)), L j a b ≠ 0 := by
  obtain ⟨y,hy⟩ := hn
  by_contra! h
  apply hy
  unfold image
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (h (y j) (x j)), mul_zero]

theorem exists_max_entry (v : AbsoluteValue K ℝ) (T U : Tensor J K)
    (L : LocalMaps J T U) (hn : nonzeroImage T U L) (j : J) :
    ∃ a : Fin (U.1 j) × Fin (T.1 j),
      L j a.1 a.2 ≠ 0 ∧
      ((Finset.univ.sup (fun ij : Fin (U.1 j) × Fin (T.1 j) =>
        Real.toNNReal (v (L j ij.1 ij.2))) : NNReal) : ℝ) = v (L j a.1 a.2) ∧
      ∀ y x, v (L j y x) ≤ v (L j a.1 a.2) := by
  obtain ⟨y,x,hx⟩ := nonzero_entry_every_leg T U L hn j
  obtain ⟨a,ha,heq⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(y,x),Finset.mem_univ _⟩ (fun ij => Real.toNNReal (v (L j ij.1 ij.2)))
  have hb (y' : Fin (U.1 j)) (x' : Fin (T.1 j)) : v (L j y' x') ≤ v (L j a.1 a.2) := by
    have hle := Finset.le_sup (f := fun ij : Fin (U.1 j) × Fin (T.1 j) =>
      Real.toNNReal (v (L j ij.1 ij.2))) (Finset.mem_univ (y',x'))
    rw [heq] at hle
    have hh : (Real.toNNReal (v (L j y' x')) : ℝ) ≤ (Real.toNNReal (v (L j a.1 a.2)) : ℝ) := hle
    simpa only [Real.coe_toNNReal _ (v.nonneg _)] using hh
  have hpos := (v.pos_iff).2 hx
  refine ⟨a,(v.pos_iff).1 (lt_of_lt_of_le hpos (hb y x)),?_,hb⟩
  rw [heq,Real.coe_toNNReal _ (v.nonneg _)]

theorem factor_image (T U : Tensor J K) (L : LocalMaps J T U)
    (c : J → K) (hc : ∀ j, c j ≠ 0) :
    imageTensor T U L =
    scaleCoeff J (∏ j, c j) (imageTensor T U (fun j y x => L j y x / c j)) := by
  change (⟨U.1, image T U L⟩ : Tensor J K) = ⟨U.1, fun y => (∏ j, c j) * image T U (fun j y x => L j y x / c j) y⟩
  apply congrArg (Sigma.mk U.1)
  funext y
  change image T U L y = (∏ j, c j) * image T U (fun j y x => L j y x / c j) y
  unfold image
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_div_distrib]
  have hcn : ∏ j, c j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hc j)
  field_simp

theorem charge_bound (Q : QType K) (p : ℕ) (v : AbsoluteValue K ℝ) (parameter : ℝ)
    (hv : localEvaluation Q p v parameter) (place : J → Point) (hp : Function.Injective place)
    (T U : Tensor J K) (L : LocalMaps J T U) (cost : ℝ) (hcost : localCost v parameter T U L cost)
    (hn : nonzeroImage T U L) :
    Q J place (imageTensor T U L) ≤ Q J place T + (cost : EReal) := by
  have hQ := hv.2.2.2.2 J place
  rcases hcost with ⟨hint,rfl⟩ | ⟨_,hzero | ⟨_,rfl⟩⟩
  · simpa using hQ.1 hp T (imageTensor T U L) L hint (image_takesTo T U L)
  · exact False.elim (hzero.1 hn)
  · choose a ha heq hle using fun j => exists_max_entry v T U L hn j
    let c : J → K := fun j => L j (a j).1 (a j).2
    have hc : ∀ j, c j ≠ 0 := ha
    let M : LocalMaps J T U := fun j y x => L j y x / c j
    have hi : integralMaps J v T U M := by
      intro j y x
      change v (L j y x / c j) ≤ 1
      rw [map_div₀]
      exact (div_le_one ((v.pos_iff).2 (hc j))).2 (hle j y x)
    have hcprod : ∏ j, c j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hc j)
    have hlog : parameter * Real.log (v (∏ j, c j)) = logNormCharge v parameter T U L := by
      unfold logNormCharge
      rw [map_prod, Real.log_prod (fun j _ => ne_of_gt ((v.pos_iff).2 (hc j)))]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [heq j]
    rw [factor_image T U L c hc, hQ.2 _ hcprod]
    have hh : (parameter : EReal) * (Real.log (v (∏ j, c j)) : EReal) = (logNormCharge v parameter T U L : EReal) := by
      rw [← EReal.coe_mul, hlog]
    rw [hh]
    exact add_le_add_left (hQ.1 hp T (imageTensor T U M) M hi (image_takesTo T U M)) _

end
end SectCompB

namespace SectCompC
open Sect
noncomputable section
universe u
variable {K : Type u} [Field K] {J : Type} [Fintype J] [Nonempty J]
variable (Q : Sect.QType K) (x : J → Sect.Point) (d : J → ℕ)
abbrev ct (f : ((j:J) → Fin (d j)) → K) : Sect.Tensor J K := ⟨d,f⟩
abbrev val (f : ((j:J) → Fin (d j)) → K) := Q J x (ct d f)
theorem finite_fold (hq : Sect.QProps Q) (hx : Function.Injective x)
    (hw : 0 ≤ Sect.width J x)
    (hfold : ∀ (f g : ((j:J) → Fin (d j)) → K),
      val Q x d (f+g) ≤ Q J x (Sect.directSum J (ct d f) (ct d g)))
    (n : ℕ) (f : Fin n → (((j:J) → Fin (d j)) → K))
    (hnz : Sect.nonzero J (ct d (∑ l,f l))) :
    ∃ l : Fin n, Sect.nonzero J (ct d (f l)) ∧
      val Q x d (∑ l,f l) ≤ val Q x d (f l) + ((Sect.width J x * Real.log (n : ℝ)) : EReal) := by
  classical
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    obtain ⟨i,hi⟩ := hnz
    simp [ct] at hi
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun l => val Q x d (f l)) Finset.univ_nonempty
  have hmax : ∀ i, val Q x d (f i) ≤ val Q x d (f l) := fun i => hl i (Finset.mem_univ _)
  have hlnz : Sect.nonzero J (ct d (f l)) := by
    by_contra! hzero
    have hb : val Q x d (f l) = ⊥ := ((hq J x).2.1 _).1.mpr (by simpa [Sect.nonzero] using hzero)
    have hall : ∀ i, f i = 0 := by
      intro i
      have hi : val Q x d (f i) = ⊥ := le_bot_iff.mp (hb ▸ hmax i)
      have hz := ((hq J x).2.1 _).1.mp hi
      funext y
      by_contra hy
      exact hz ⟨y,hy⟩
    obtain ⟨y,hy⟩ := hnz
    simp [ct,hall] at hy
  refine ⟨l,hlnz,?_⟩
  let w := Sect.width J x
  have htop : val Q x d (f l) ≠ ⊤ := ((hq J x).2.1 _).2.ne
  have hbot : val Q x d (f l) ≠ ⊥ := fun e => (((hq J x).2.1 _).1.mp e) hlnz
  let a := (val Q x d (f l)).toReal
  have ha : (a : EReal) = val Q x d (f l) := EReal.coe_toReal htop hbot
  rcases eq_or_lt_of_le hw with hzero | hpos
  · have h0 : w = 0 := hzero.symm
    have hsum : ∀ S : Finset (Fin n), val Q x d (∑ i ∈ S, f i) ≤ val Q x d (f l) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hb : val Q x d 0 = ⊥ := ((hq J x).2.1 _).1.mpr (by simp [ct, Sect.nonzero])
        rw [hb]; exact bot_le
      | insert i S hi hS =>
        rw [Finset.sum_insert hi]
        apply (hfold _ _).trans
        rw [((hq J x).2.2.2 hx inferInstance _ _).2 h0]
        exact max_le (hmax i) hS
    rw [show Sect.width J x = 0 from h0]
    simpa using hsum Finset.univ
  · have hp : 0 < w := hpos
    let he (f : ((j:J) → Fin (d j)) → K) := EReal.exp (val Q x d f / (w : EReal))
    have hpE : 0 < (w : EReal) := by exact_mod_cast hp
    have hbin (f₁ f₂ : ((j:J) → Fin (d j)) → K) :
        he (f₁+f₂) ≤ he f₁ + he f₂ := by
      apply (EReal.exp_monotone (EReal.div_le_div_right_of_nonneg hpE.le (hfold _ _))).trans
      exact le_of_eq (((hq J x).2.2.2 hx inferInstance _ _).1 hp)
    have hzero : he 0 = 0 := by
      have hb : val Q x d 0 = ⊥ := ((hq J x).2.1 _).1.mpr (by simp [ct, Sect.nonzero])
      simp only [he,hb,EReal.bot_div_of_pos_ne_top hpE (by simp), EReal.exp_bot]
    have hsum : ∀ S : Finset (Fin n), he (∑ i ∈ S, f i) ≤ ∑ i ∈ S, he (f i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hzero]
      | insert i S hi hS =>
        simp only [Finset.sum_insert hi]
        exact (hbin _ _).trans (add_le_add le_rfl hS)
    have h₁ : he (∑ i,f i) ≤ (n : ENNReal) * he (f l) := by
      apply (hsum Finset.univ).trans
      calc
        ∑ i, he (f i) ≤ ∑ _ : Fin n, he (f l) := Finset.sum_le_sum (fun i _ =>
          EReal.exp_monotone (EReal.div_le_div_right_of_nonneg hpE.le (hmax i)))
        _ = _ := by simp [nsmul_eq_mul]
    have h₂ : he (f l) = ENNReal.ofReal (Real.exp (a/w)) := by
      simp only [he, ← ha, ← EReal.coe_div, EReal.exp_coe]
    have h3 : (n : ENNReal) * ENNReal.ofReal (Real.exp (a/w)) =
      EReal.exp ((val Q x d (f l) + ((w*Real.log (n:ℝ)):EReal)) / (w:EReal)) := by
      rw [← ha]; simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_div, EReal.exp_coe]
      rw [show (a+w*Real.log (n:ℝ))/w = Real.log (n:ℝ)+a/w by field_simp; ring,
        Real.exp_add, Real.exp_log (by exact_mod_cast hn), ENNReal.ofReal_mul (by positivity)]
      simp
    rw [h₂,h3] at h₁
    exact (EReal.strictMono_div_right_of_pos hpE (by simp)).le_iff_le.mp
      (EReal.exp_le_exp_iff.mp h₁)
end
end SectCompC

namespace SectCompD
open Filter
open scoped Topology
noncomputable section
universe u
variable {K : Type u} [Field K] {J : Type} [Fintype J]
abbrev Idx (D M : Type) := (D → Nat) × Finsupp M Nat
abbrev Admissible {D M : Type} (A : Nat → Idx D M → Sect.Tensor J K)
    (n : Nat → Nat) (a : Nat → Idx D M) :=
  (∀ i, 0 < n i) ∧ StrictMono n ∧ (∀ i, Sect.nonzero J (A (n i) (a i))) ∧
    ∃ C : Nat, (∀ i d, (a i).1 d ≤ C * n i) ∧ (∀ i m, (a i).2 m ≤ C * n i)
abbrev rate {D M : Type} (Q : Sect.QType K) (place : J → Sect.Point)
    (A : Nat → Idx D M → Sect.Tensor J K) (u : Idx D M → ℝ) (N : Nat) (a : Idx D M) : EReal :=
  (Q J place (A N a) + (u a : EReal)) / ((N : ℝ) : EReal)
abbrev pressure {D M : Type} (Q : Sect.QType K) (place : J → Sect.Point)
    (A : Nat → Idx D M → Sect.Tensor J K) (u : Idx D M → ℝ) : EReal :=
  ⨆ (n : Nat → Nat) (a : Nat → Idx D M) (_ : Admissible A n a),
    limsup (fun i => rate Q place A u (n i) (a i)) atTop

lemma limsup_correction (s t : Nat → EReal) (r : Nat → ℝ) (η : ℝ)
    (h : ∀ i, t i ≤ s i + (r i : EReal))
    (hr : Tendsto r atTop (𝓝 η)) :
    limsup t atTop ≤ limsup s atTop + (η : EReal) := by
  have hlim : limsup (fun i => (r i : EReal)) atTop = (η : EReal) :=
    (EReal.tendsto_coe.mpr hr).limsup_eq
  have hm : limsup t atTop ≤ limsup (s + fun i => (r i : EReal)) atTop :=
    limsup_le_limsup (Eventually.of_forall h)
  apply hm.trans
  have hh := EReal.limsup_add_le (u:=s) (v:=fun i => (r i : EReal)) (f:=atTop)
    (Or.inr (by rw [hlim]; exact EReal.coe_ne_top _))
    (Or.inr (by rw [hlim]; exact EReal.coe_ne_bot _))
  rw [hlim] at hh
  exact hh

lemma divide_bound (a b : EReal) (ha : a ≠ ⊤ ∧ a ≠ ⊥) (hb : b ≠ ⊤ ∧ b ≠ ⊥)
    (x y η e w : ℝ) (N count : Nat) (hN : 0 < N)
    (h : a + (x : EReal) ≤ b + ((y + (N : ℝ)*η - (N : ℝ)*e + w*Real.log count : ℝ) : EReal)) :
    (a + (x : EReal)) / ((N : ℝ) : EReal) ≤
      (b + (y : EReal)) / ((N : ℝ) : EReal) +
        ((η - e + w*(Real.log count / (N : ℝ)) : ℝ) : EReal) := by
  rw [← EReal.coe_toReal ha.1 ha.2, ← EReal.coe_toReal hb.1 hb.2] at h ⊢
  simp only [← EReal.coe_add, ← EReal.coe_div, EReal.coe_le_coe_iff] at h ⊢
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ hn).2
  calc
    a.toReal + x ≤ b.toReal + (y + (N : ℝ)*η - (N : ℝ)*e + w*Real.log count) := h
    _ = ((b.toReal+y)/(N:ℝ)+(η-e+w*(Real.log count/(N:ℝ))))*(N:ℝ) := by field_simp; ring

theorem comparison {Ds Ms Dt Mt : Type}
    (Q : Sect.QType K) (place : J → Sect.Point)
    (As : Nat → Idx Ds Ms → Sect.Tensor J K) (At : Nat → Idx Dt Mt → Sect.Tensor J K)
    (us : Idx Ds Ms → ℝ) (ut : Idx Dt Mt → ℝ)
    (hQ : Sect.QProps Q) (η w : ℝ)
    (h : ∀ n a, Admissible At n a →
      ∃ (b : Nat → Idx Ds Ms) (count : Nat → Nat) (e : Nat → ℝ),
        Admissible As n b ∧
        Tendsto e atTop (𝓝 0) ∧
        Tendsto (fun i => Real.log (count i : ℝ)/(n i : ℝ)) atTop (𝓝 0) ∧
        (∀ i, Q J place (At (n i) (a i)) + (ut (a i) : EReal) ≤
          Q J place (As (n i) (b i)) +
            ((us (b i) + (n i : ℝ)*η - (n i : ℝ)*e i + w*Real.log (count i : ℝ) : ℝ) : EReal))) :
    pressure Q place At ut ≤ pressure Q place As us + (η : EReal) := by
  refine iSup_le fun n => iSup_le fun a => iSup_le fun ha => ?_
  obtain ⟨b,c,e,hb,he,hc,hbound⟩ := h n a ha
  let r : Nat → ℝ := fun i => η-e i+w*(Real.log (c i : ℝ)/(n i : ℝ))
  have hr : Tendsto r atTop (𝓝 η) := by
    have hη : Tendsto (fun _ : Nat => η) atTop (𝓝 η) := tendsto_const_nhds
    have hw : Tendsto (fun _ : Nat => w) atTop (𝓝 w) := tendsto_const_nhds
    have H := (hη.sub he).add (hw.mul hc)
    simpa only [sub_zero,mul_zero,add_zero] using H
  have hpoint : ∀ i, rate Q place At ut (n i) (a i) ≤
      rate Q place As us (n i) (b i) + (r i : EReal) := by
    intro i
    have haQ := (hQ J place).2.1 (At (n i) (a i))
    have hbQ := (hQ J place).2.1 (As (n i) (b i))
    exact divide_bound _ _ ⟨haQ.2.ne,fun h => (haQ.1.mp h) (ha.2.2.1 i)⟩
      ⟨hbQ.2.ne,fun h => (hbQ.1.mp h) (hb.2.2.1 i)⟩ _ _ _ _ _ _ _ (ha.1 i) (hbound i)
  have H := limsup_correction (fun i => rate Q place As us (n i) (b i))
    (fun i => rate Q place At ut (n i) (a i)) r η hpoint hr
  refine H.trans (add_le_add ?_ le_rfl)
  exact le_iSup_of_le n (le_iSup_of_le b (le_iSup
    (fun _ : Admissible As n b => limsup (fun i => rate Q place As us (n i) (b i)) atTop) hb))
end
end SectCompD

namespace SectCompMain
open Sect SectCompD SectCompB
open Filter
open scoped BigOperators Topology
noncomputable section
universe u
variable {K : Type u} [Field K] {J Ds Ms Dt Mt : Type} [Fintype J]
variable (Q : Sect.QType K) (place : J → Point)
variable (As : Nat → Idx Ds Ms → Tensor J K) (At : Nat → Idx Dt Mt → Tensor J K)
variable (us : Idx Ds Ms → ℝ) (ut : Idx Dt Mt → ℝ)
variable (η : ℝ)

def Decomp (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → ℝ → Prop) : Prop :=
  ∃ (count : Nat → Idx Dt Mt → Nat)
    (src : (N : Nat) → (a : Idx Dt Mt) → Fin (count N a) → Idx Ds Ms)
    (maps : (N : Nat) → (a : Idx Dt Mt) → (l : Fin (count N a)) →
      LocalMaps J (As N (src N a l)) (At N a))
    (cost : (N : Nat) → (a : Idx Dt Mt) → Fin (count N a) → ℝ),
    (∀ N, 0 < N → ∀ a y,
      (At N a).2 y = ∑ l, image (As N (src N a l)) (At N a) (maps N a l) y) ∧
    (∀ N, 0 < N → ∀ a l,
      nonzero J (As N (src N a l)) ∧ allowed (As N (src N a l)) (At N a) (maps N a l) (cost N a l)) ∧
    (∀ (n : Nat → Nat) (a : Nat → Idx Dt Mt), (∀ i, 0 < n i) → StrictMono n →
      Tendsto (fun i => Real.log (count (n i) (a i) : ℝ)/(n i : ℝ)) atTop (𝓝 0)) ∧
    ∀ (n : Nat → Nat) (a : Nat → Idx Dt Mt), Admissible At n a →
      (∃ C : Nat, (∀ i l d, (src (n i) (a i) l).1 d ≤ C*n i) ∧
        (∀ i l m, (src (n i) (a i) l).2 m ≤ C*n i)) ∧
      ∃ e : Nat → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i l,
        let bound := ut (a i) - (n i : ℝ)*η + (n i : ℝ)*e i
        bound ≤ us (src (n i) (a i) l) ∧
        bound + cost (n i) (a i) l ≤ us (src (n i) (a i) l)

theorem compare (hQ : QProps Q) (hOps : QOps Q) (hinj : Function.Injective place)
    (center : J) (hc : place center = (0,0))
    (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → ℝ → Prop)
    (hcharge : ∀ T U L c, allowed T U L c → nonzeroImage T U L →
      Q J place (imageTensor T U L) ≤ Q J place T + (c:EReal))
    (hd : Decomp As At us ut η allowed) :
    pressure Q place At ut ≤ pressure Q place As us + (η:EReal) := by
  classical
  letI : Nonempty J := ⟨center⟩
  obtain ⟨ct,src,maps,cost,hsum,hvalid,hcount,hbounds⟩ := hd
  apply SectCompD.comparison Q place As At us ut hQ η (width J place)
  intro n a ha
  have hselect : ∀ i, ∃ l : Fin (ct (n i) (a i)),
    nonzeroImage (As (n i) (src (n i) (a i) l)) (At (n i) (a i)) (maps (n i) (a i) l) ∧
    Q J place (At (n i) (a i)) ≤
      Q J place (imageTensor (As (n i) (src (n i) (a i) l)) (At (n i) (a i)) (maps (n i) (a i) l)) +
        ((width J place * Real.log (ct (n i) (a i) : ℝ) : ℝ) : EReal) := by
    intro i
    let T := At (n i) (a i)
    let f := fun l => image (As (n i) (src (n i) (a i) l)) T (maps (n i) (a i) l)
    have he : T = SectCompC.ct T.1 (∑ l,f l) := by
      change (⟨T.1,T.2⟩ : Tensor J K) = ⟨T.1,∑ l,f l⟩
      apply congrArg (Sigma.mk T.1)
      funext y
      simpa only [Finset.sum_apply] using hsum (n i) (ha.1 i) (a i) y
    have hnz : nonzero J (SectCompC.ct T.1 (∑ l,f l)) := he ▸ ha.2.2.1 i
    obtain ⟨l,hn,hq⟩ := SectCompC.finite_fold Q place T.1 hQ hinj
      (SectCompA.width_nonneg place center hc) (fun f g => SectCompA.fold_mono Q hOps place hinj center T.1 f g)
      _ f hnz
    refine ⟨l,hn,?_⟩
    calc
      Q J place (At (n i) (a i)) = Q J place (SectCompC.ct T.1 (∑ l,f l)) := congrArg (Q J place) he
      _ ≤ _ := hq
  choose l hln hl using hselect
  obtain ⟨⟨C,hC1,hC2⟩,e,he,hes⟩ := hbounds n a ha
  let b := fun i => src (n i) (a i) (l i)
  have hb : Admissible As n b := ⟨ha.1,ha.2.1,fun i => (hvalid (n i) (ha.1 i) (a i) (l i)).1,
    C,fun i d=>hC1 i (l i) d,fun i m=>hC2 i (l i) m⟩
  refine ⟨b,fun i => ct (n i) (a i),e,hb,he,hcount n a ha.1 ha.2.1,?_⟩
  intro i
  let T := At (n i) (a i)
  let U := As (n i) (b i)
  let V := imageTensor U T (maps (n i) (a i) (l i))
  have ht := SectRestriction.Q_ne_top_bot hQ place T (ha.2.2.1 i)
  have hu := SectRestriction.Q_ne_top_bot hQ place U (hb.2.2.1 i)
  have hv := SectRestriction.Q_ne_top_bot hQ place V (hln i)
  have ht' := EReal.coe_toReal ht.1 ht.2
  have hu' := EReal.coe_toReal hu.1 hu.2
  have hv' := EReal.coe_toReal hv.1 hv.2
  have hc' := hcharge U T _ _ (hvalid (n i) (ha.1 i) (a i) (l i)).2 (hln i)
  have hq' : Q J place T ≤ Q J place V + ((width J place * Real.log (ct (n i) (a i) : ℝ) : ℝ) : EReal) := hl i
  rw [← ht',← hv',← EReal.coe_add] at hq'
  change Q J place V ≤ Q J place U + (cost (n i) (a i) (l i) : EReal) at hc'
  rw [← hv',← hu',← EReal.coe_add] at hc'
  have h1 := EReal.coe_le_coe_iff.mp hq'
  have h2 := EReal.coe_le_coe_iff.mp hc'
  have hs := (hes i (l i)).2
  change Q J place T + (ut (a i) : EReal) ≤ Q J place U +
    ((us (b i) + (n i : ℝ)*η - (n i : ℝ)*e i + width J place*Real.log (ct (n i) (a i) : ℝ):ℝ):EReal)
  rw [← ht',← hu',← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff]
  change ut (a i) - (n i:ℝ)*η + (n i:ℝ)*e i + cost (n i) (a i) (l i) ≤ us (b i) at hs
  linarith
end
end SectCompMain




theorem SectorComparison : (
∀ (K : Type*) [_root_.Field K],
  let Point := _root_.Real × _root_.Real
  let Tensor (J : Type) (C : Type _) := Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → C
  let nonzero (J : Type) (T : Tensor J K) : Prop := ∃ i, T.2 i ≠ 0
  let unit (J : Type) : Tensor J K := ⟨fun _ => 1, fun _ => 1⟩
  let product (J : Type) (T U : Tensor J K) : Tensor J K :=
    ⟨fun j => T.1 j * U.1 j, fun i =>
      T.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).1) *
      U.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).2)⟩
  let regroup (J L : Type) [_root_.Fintype J] (f : J → L) (T : Tensor J K) : Tensor L K :=
    let Block (l : L) := (j : {j : J // f j = l}) → _root_.Fin (T.1 j.val)
    letI (l : L) : _root_.Fintype (Block l) := _root_.Fintype.ofFinite _
    let decode (l : L) := (_root_.Fintype.equivFin (Block l)).symm
    ⟨fun l => _root_.Fintype.card (Block l),
      fun i => T.2 (fun j => decode (f j) (i (f j)) ⟨j, rfl⟩)⟩
  let directSum (J : Type) [_root_.Fintype J] (T U : Tensor J K) : Tensor J K :=
    ⟨fun j => T.1 j + U.1 j, fun i =>
      if h : ∀ j, (i j).val < T.1 j then
        T.2 (fun j => _root_.Fin.castLT (i j) (h j))
      else if h : ∀ j, T.1 j ≤ (i j).val then
        U.2 (fun j => _root_.Fin.subNat (T.1 j)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (i j)) (h j))
      else 0⟩
  let scaleCoeff (J : Type) (c : K) (T : Tensor J K) : Tensor J K := ⟨T.1, fun i => c * T.2 i⟩
  let scalePlace (J : Type) (a : _root_.Real) (x : J → Point) : J → Point :=
    fun j => (a * (x j).1, a * (x j).2)
  let width (J : Type) [_root_.Fintype J] (x : J → Point) : _root_.Real :=
    if h : (_root_.Finset.univ : _root_.Finset J).Nonempty then
      (1 / 2) * _root_.intervalIntegral
        (fun θ => _root_.Finset.sup' (_root_.Finset.univ : _root_.Finset J) h
          (fun j => (x j).1 * _root_.Real.cos θ + (x j).2 * _root_.Real.sin θ))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let LocalMaps (J : Type) (T U : Tensor J K) :=
    (j : J) → _root_.Matrix (_root_.Fin (U.1 j)) (_root_.Fin (T.1 j)) K
  let image (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps J T U) :
      ((j : J) → _root_.Fin (U.1 j)) → K :=
    letI : _root_.DecidableEq J := _root_.Classical.decEq J
    fun y => _root_.Finset.sum _root_.Finset.univ (fun x =>
      T.2 x * _root_.Finset.prod _root_.Finset.univ (fun j => L j (y j) (x j)))
  let takesTo (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
    ∀ y, U.2 y = image J T U L y
  let integralMaps (J : Type) (v : _root_.AbsoluteValue K _root_.Real)
      (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
    ∀ j y x, v (L j y x) ≤ 1
  ∀ Q : ∀ (J : Type) [_root_.Fintype J], (J → Point) → Tensor J K → _root_.EReal,
    (∀ (J L : Type) [_root_.Fintype J] [_root_.Fintype L]
        (x : J → Point) (y : L → Point) (f : J → L),
      (∀ j, y (f j) = x j) → ∀ T, Q L y (regroup J L f T) = Q J x T) →
    (∀ (J : Type) [_root_.Fintype J] (x : J → Point),
      Q J x (unit J) = 0 ∧
      (∀ T, (Q J x T = ⊥ ↔ ¬ nonzero J T) ∧ Q J x T < ⊤) ∧
      (∀ T U, Q J x (product J T U) = Q J x T + Q J x U) ∧
      (_root_.Function.Injective x → _root_.Nonempty J → ∀ T U, let w := width J x
        (0 < w →
          _root_.EReal.exp (Q J x (directSum J T U) / (w : _root_.EReal)) =
            _root_.EReal.exp (Q J x T / (w : _root_.EReal)) +
              _root_.EReal.exp (Q J x U / (w : _root_.EReal))) ∧
        (w = 0 → Q J x (directSum J T U) = _root_.Max.max (Q J x T) (Q J x U)))) →
    let geometric : Prop :=
      ∀ (J : Type) [_root_.Fintype J] (x : J → Point),
        (_root_.Function.Injective x → ∀ T U L, takesTo J T U L → Q J x U ≤ Q J x T) ∧
        (∀ (a : _root_.Real), 0 < a → ∀ T,
          Q J (scalePlace J a x) T = (a : _root_.EReal) * Q J x T)
    let localEvaluation (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real)
        (parameter : _root_.Real) : Prop :=
      _root_.Nat.Prime p ∧ 0 < parameter ∧ _root_.IsNonarchimedean v ∧
      (∀ r : _root_.Rat, v (r : K) = (_root_.padicNorm p r : _root_.Real)) ∧
      ∀ (J : Type) [_root_.Fintype J] (x : J → Point),
        (_root_.Function.Injective x → ∀ T U L,
          integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
        (∀ (c : K), c ≠ 0 → ∀ T,
          Q J x (scaleCoeff J c T) = Q J x T + ((parameter * _root_.Real.log (v c)) : _root_.EReal))
    ∀ (J Rₛ Fₛ Mₛ Rₜ Fₜ Mₜ : Type) [_root_.Fintype J]
      [_root_.Fintype Rₛ] [_root_.Fintype Fₛ] [_root_.Fintype Mₛ]
      [_root_.Fintype Rₜ] [_root_.Fintype Fₜ] [_root_.Fintype Mₜ],
    letI : _root_.DecidableEq J := _root_.Classical.decEq J
    letI : _root_.DecidableEq Mₛ := _root_.Classical.decEq Mₛ
    letI : _root_.DecidableEq Mₜ := _root_.Classical.decEq Mₜ
    let Dₛ := _root_.Sum Rₛ Fₛ
    let Dₜ := _root_.Sum Rₜ Fₜ
    let Index (D M : Type) := (D → _root_.Nat) × _root_.Finsupp M _root_.Nat
    let ClassicalIndex (dim : J → _root_.Nat) := (j : J) → _root_.Fin (dim j)
    let LabelCopies (center : J) (dim : J → _root_.Nat) :=
      _root_.Fin (dim center) → ClassicalIndex dim
    let RowWeights (center : J) (dim : J → _root_.Nat) (R M : Type) :=
      _root_.Fin (dim center) → _root_.MvPowerSeries (_root_.Sum R M) K
    let TapPolynomials (center : J) (dim : J → _root_.Nat) (R F M : Type) :=
      _root_.Fin (dim center) → F → _root_.MvPolynomial (_root_.Sum R M) K
    let centered (center : J) (dim : J → _root_.Nat) (labels : LabelCopies center dim) : Prop :=
      0 < dim center ∧ ∀ l, labels l center = l
    let normalized (center : J) (dim : J → _root_.Nat) (R M : Type)
        (weight : RowWeights center dim R M) : Prop :=
      ∀ l, _root_.MvPowerSeries.constantCoeff (weight l) = 1
    let markerCondition (center : J) (dim : J → _root_.Nat) (R F M : Type)
        (marked : F → _root_.Bool) (taps : TapPolynomials center dim R F M) : Prop :=
      ∀ l f, marked f = false →
        ∃ p : _root_.MvPolynomial R K, taps l f = _root_.MvPolynomial.rename _root_.Sum.inl p
    let oneCopy (center : J) (dim : J → _root_.Nat) (R F M : Type)
        [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype M]
        (labels : LabelCopies center dim) (weight : RowWeights center dim R M)
        (taps : TapPolynomials center dim R F M)
        (x : ClassicalIndex dim) (degrees : _root_.Sum R F → _root_.Nat) :
        _root_.MvPowerSeries M K :=
      if ∀ j, x j = labels (x center) j then
        let series := weight (x center) *
          _root_.Finset.prod (_root_.Finset.univ : _root_.Finset F) (fun f =>
            _root_.MvPolynomial.toMvPowerSeries (taps (x center) f) ^ degrees (_root_.Sum.inr f))
        fun k => _root_.MvPowerSeries.coeff
          (_root_.Finsupp.equivFunOnFinite.symm
            (_root_.Sum.elim (fun r : R => degrees (_root_.Sum.inl r)) (fun m : M => k m))) series
      else 0
    let sector (D M : Type) [_root_.Fintype D] [_root_.DecidableEq M]
        (loc : D → J) (dim : J → _root_.Nat)
        (coefficient : ClassicalIndex dim → (D → _root_.Nat) → _root_.MvPowerSeries M K)
        (N : _root_.Nat) (a : Index D M) : Tensor J K :=
      let LegIndex (j : J) :=
        (_root_.Fin N → _root_.Fin (dim j)) ×
          ((d : {d : D // loc d = j}) →
            {v : _root_.Fin N → _root_.Fin (a.1 d.val + 1) //
              _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = a.1 d.val})
      letI (j : J) : _root_.Fintype (LegIndex j) := _root_.Fintype.ofFinite _
      let decode (j : J) := (_root_.Fintype.equivFin (LegIndex j)).symm
      ⟨fun j => _root_.Fintype.card (LegIndex j), fun i =>
        _root_.MvPowerSeries.coeff a.2
          (_root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
            coefficient (fun j => (decode j (i j)).1 h)
              (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val)))⟩
    let score (R F M : Type) [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype M]
        (t : _root_.Real) (σ : R → _root_.Real) (b : F → _root_.Real) (χ : M → _root_.Real)
        (a : Index (_root_.Sum R F) M) : _root_.Real :=
      (_root_.Finset.sum _root_.Finset.univ (fun f => b f * (a.1 (_root_.Sum.inr f) : _root_.Real)) -
        _root_.Finset.sum _root_.Finset.univ (fun r => σ r * (a.1 (_root_.Sum.inl r) : _root_.Real))) / t +
        _root_.Finset.sum _root_.Finset.univ (fun m => χ m * (a.2 m : _root_.Real))
    let admissible (D M : Type) (A : _root_.Nat → Index D M → Tensor J K)
        (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index D M) : Prop :=
      (∀ i, 0 < n i) ∧ _root_.StrictMono n ∧ (∀ i, nonzero J (A (n i) (a i))) ∧
        ∃ C : _root_.Nat, (∀ i d, (a i).1 d ≤ C * n i) ∧ (∀ i m, (a i).2 m ≤ C * n i)
    let pressure (D M : Type) (place : J → Point)
        (A : _root_.Nat → Index D M → Tensor J K) (u : Index D M → _root_.Real) : _root_.EReal :=
      ⨆ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index D M)
        (_ : admissible D M A n a),
        _root_.Filter.limsup
          (fun i => (Q J place (A (n i) (a i)) + (u (a i) : _root_.EReal)) /
            ((n i : _root_.Real) : _root_.EReal)) _root_.Filter.atTop
    ∀ (place : J → Point), _root_.Function.Injective place →
    ∀ (center : J), place center = (0, 0) →
    ∀ (locₛ : Dₛ → J) (locₜ : Dₜ → J) (dimₛ dimₜ : J → _root_.Nat)
      (labelsₛ : LabelCopies center dimₛ) (labelsₜ : LabelCopies center dimₜ)
      (weightₛ : RowWeights center dimₛ Rₛ Mₛ) (weightₜ : RowWeights center dimₜ Rₜ Mₜ)
      (tapsₛ : TapPolynomials center dimₛ Rₛ Fₛ Mₛ)
      (tapsₜ : TapPolynomials center dimₜ Rₜ Fₜ Mₜ)
      (markedₛ : Fₛ → _root_.Bool) (markedₜ : Fₜ → _root_.Bool),
      centered center dimₛ labelsₛ → centered center dimₜ labelsₜ →
      normalized center dimₛ Rₛ Mₛ weightₛ → normalized center dimₜ Rₜ Mₜ weightₜ →
      markerCondition center dimₛ Rₛ Fₛ Mₛ markedₛ tapsₛ →
      markerCondition center dimₜ Rₜ Fₜ Mₜ markedₜ tapsₜ →
    ∀ (t : _root_.Real), 0 < t →
    ∀ (σₛ : Rₛ → _root_.Real) (bₛ : Fₛ → _root_.Real) (χₛ : Mₛ → _root_.Real)
      (σₜ : Rₜ → _root_.Real) (bₜ : Fₜ → _root_.Real) (χₜ : Mₜ → _root_.Real) (η : _root_.Real),
    let Aₛ := sector Dₛ Mₛ locₛ dimₛ (oneCopy center dimₛ Rₛ Fₛ Mₛ labelsₛ weightₛ tapsₛ)
    let Aₜ := sector Dₜ Mₜ locₜ dimₜ (oneCopy center dimₜ Rₜ Fₜ Mₜ labelsₜ weightₜ tapsₜ)
    let uₛ := score Rₛ Fₛ Mₛ t σₛ bₛ χₛ
    let uₜ := score Rₜ Fₜ Mₜ t σₜ bₜ χₜ
    let logNormCharge (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real)
        (T U : Tensor J K) (L : LocalMaps J T U) : _root_.Real :=
      parameter * _root_.Finset.sum _root_.Finset.univ (fun j =>
        _root_.Real.log
          ((_root_.Finset.sup (_root_.Finset.univ :
            _root_.Finset (_root_.Fin (U.1 j) × _root_.Fin (T.1 j)))
            (fun ij => _root_.Real.toNNReal (v (L j ij.1 ij.2))) : _root_.NNReal) : _root_.Real))
    let rationalMaps (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
      ∃ r : (j : J) → _root_.Matrix (_root_.Fin (U.1 j)) (_root_.Fin (T.1 j)) _root_.Rat,
        ∀ j y x, L j y x = (r j y x : K)
    let nonzeroImage (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
      ∃ y, image J T U L y ≠ 0
    let localCost (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real)
        (T U : Tensor J K) (L : LocalMaps J T U) (cost : _root_.Real) : Prop :=
      (integralMaps J v T U L ∧ cost = 0) ∨
        (rationalMaps T U L ∧
          ((¬ nonzeroImage T U L ∧ cost = 0) ∨
            (nonzeroImage T U L ∧ cost = logNormCharge v parameter T U L)))
    let decomposition (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → _root_.Real → Prop) : Prop :=
      ∃ (count : _root_.Nat → Index Dₜ Mₜ → _root_.Nat)
        (src : (N : _root_.Nat) → (a : Index Dₜ Mₜ) → _root_.Fin (count N a) → Index Dₛ Mₛ)
        (maps : (N : _root_.Nat) → (a : Index Dₜ Mₜ) → (l : _root_.Fin (count N a)) →
          LocalMaps J (Aₛ N (src N a l)) (Aₜ N a))
        (cost : (N : _root_.Nat) → (a : Index Dₜ Mₜ) → _root_.Fin (count N a) → _root_.Real),
        (∀ N, 0 < N → ∀ a y,
          (Aₜ N a).2 y = _root_.Finset.sum _root_.Finset.univ (fun l =>
            image J (Aₛ N (src N a l)) (Aₜ N a) (maps N a l) y)) ∧
        (∀ N, 0 < N → ∀ a l,
          nonzero J (Aₛ N (src N a l)) ∧
          allowed (Aₛ N (src N a l)) (Aₜ N a) (maps N a l) (cost N a l)) ∧
        (∀ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index Dₜ Mₜ),
          (∀ i, 0 < n i) → _root_.StrictMono n →
          _root_.Filter.Tendsto
            (fun i => _root_.Real.log (count (n i) (a i) : _root_.Real) / (n i : _root_.Real))
            _root_.Filter.atTop (_root_.nhds 0)) ∧
        ∀ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → Index Dₜ Mₜ),
          admissible Dₜ Mₜ Aₜ n a →
          (∃ C : _root_.Nat,
            (∀ i l d, (src (n i) (a i) l).1 d ≤ C * n i) ∧
            (∀ i l m, (src (n i) (a i) l).2 m ≤ C * n i)) ∧
          ∃ e : _root_.Nat → _root_.Real, _root_.Filter.Tendsto e _root_.Filter.atTop (_root_.nhds 0) ∧
            ∀ i l,
              let bound := uₜ (a i) - (n i : _root_.Real) * η + (n i : _root_.Real) * e i
              bound ≤ uₛ (src (n i) (a i) l) ∧
                bound + cost (n i) (a i) l ≤ uₛ (src (n i) (a i) l)
    ((geometric ∧ decomposition (fun _ _ _ cost => cost = 0)) ∨
      (∃ (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real),
        localEvaluation p v parameter ∧ decomposition (localCost v parameter))) →
    pressure Dₜ Mₜ place Aₜ uₜ ≤ pressure Dₛ Mₛ place Aₛ uₛ + (η : _root_.EReal)
) :=
(by
  intro K inst Point Tensor nonzero unit product regroup directSum scaleCoeff scalePlace width LocalMaps image takesTo integralMaps Q hr hp geometric localEvaluation
  intro J Rs Fs Ms Rt Ft Mt instJ instRs instFs instMs instRt instFt instMt
  intro Ds Dt Index ClassicalIndex LabelCopies RowWeights TapPolynomials centered normalized markerCondition oneCopy sector score admissible pressure
  intro place hinj center hc locs loct dims dimt labelss labelst weights weightt tapss tapst markeds markedt hcs hct hns hnt hms hmt t ht σs bs χs σt bt χt η
  intro As At us ut logNormCharge rationalMaps nonzeroImage localCost decomposition h
  change SectCompD.pressure Q place At ut ≤ SectCompD.pressure Q place As us + (η : EReal)
  rcases h with ⟨hgeo,hd⟩ | ⟨p,v,parameter,hv,hd⟩
  · have hd' : SectCompMain.Decomp As At us ut η (fun _ _ _ cost => cost = 0) := hd
    apply SectCompMain.compare Q place As At us ut η hp (Or.inl hgeo) hinj center hc (fun _ _ _ cost => cost = 0) ?_ hd'
    intro T U L c hcost hn
    subst c
    rw [EReal.coe_zero,add_zero]
    exact (hgeo J place).1 hinj _ _ _ (SectCompB.image_takesTo T U L)
  · have hd' : SectCompMain.Decomp As At us ut η (SectCompB.localCost v parameter) := hd
    apply SectCompMain.compare Q place As At us ut η hp (Or.inr ⟨p,v,parameter,hv⟩) hinj center hc
      (SectCompB.localCost v parameter) ?_ hd'
    intro T U L cost hcost hn
    exact SectCompB.charge_bound Q p v parameter hv place hinj T U L cost hcost hn)
