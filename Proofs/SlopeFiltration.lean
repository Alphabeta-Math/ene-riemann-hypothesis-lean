import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Proofs.EneRingOverArbitraryBase

set_option maxHeartbeats 2000000

/-
Source manuscript §2.1, pp.6–7, paper.tex 438–478, equations (2.3) and (2.4).
Weighted p-adic coefficient lower bounds extend to ordinary normalized
series via finite convolution and triangular inverse/Euler recursion. Pair
factors multiply weights with gcd/lcm indexing, giving star closure; the
chosen ring specification is used exactly, including the ideal quotient.
Legendre's factorial valuations give the lower slope and exact p-power
subsequence. Exact univariate multiplicativity follows from the very
least-minimizer noncancellation argument in the manuscript, already
formalized for the equivalent exp-valued Gauss norm in pinned Mathlib
Polynomial.gaussNorm_mul. We explicitly transfer it back by negative log
and checked univariate embedding; empty label type retains top valuation.
No genuine original-paper mathematical error found in this endpoint.
Author-cited OpenAI source files retrieved by proof team, pinned openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2: ProductFormula.lean git blob
37b7e42d2e539c90ef4318692a4a08b0902fd55d (ColdPrice.Sample av_map);
ExtendedRiemannHypothesis/Main.lean blob 647e16bc70d89ee5466093b564b7050b7d869db9;
Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc;
Apache-2.0 lean/LICENSE 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
Valuation normalization, separately checked adapters and explicit infinite-value
branches inspire the proof architecture only. No applicable OpenAI proof
of this weighted filtration is imported or assumed. All mathematical
support is pinned Mathlib or verified project-local EneRingOverArbitraryBase.
-/
namespace SlopeValuation
open scoped BigOperators
noncomputable section
variable (p : Nat) [Fact (Nat.Prime p)]
variable {Y L : Type*}
abbrev P (Y : Type*) := MvPolynomial (Option Y) Rat
abbrev R (Y L : Type*) := L → P Y
abbrev co (m : Option Y →₀ Nat) (a : P Y) := AddMonoidAlgebra.coeff a m
def rval (q : Rat) : EReal := if q=0 then ⊤ else ((padicValRat p q : Int):Real)
def weight : Real := 1 / ((p:Real)-1)
def v (a : R Y L) : EReal :=
  ⨅ l : L, ⨅ m : Option Y →₀ Nat,
    rval p (AddMonoidAlgebra.coeff (a l) m) + (((m none:Nat):Real)*weight p:Real)

theorem bound_iff (a : R Y L) (x : Real) :
    (x:EReal) ≤ v p a ↔ ∀ l m, co m (a l) ≠ 0 →
      x ≤ (padicValRat p (co m (a l)):Real) + (m none:Real)*weight p := by
  unfold v
  simp only [le_iInf_iff]
  constructor
  · intro h l m hm
    have hh := h l m
    change (x:EReal) ≤ rval p (co m (a l)) + (((m none:Nat):Real)*weight p:Real) at hh
    simpa only [rval, if_neg hm, ← EReal.coe_add, EReal.coe_le_coe_iff] using hh
  · intro h l m
    change (x:EReal) ≤ rval p (co m (a l)) + (((m none:Nat):Real)*weight p:Real)
    by_cases hm : co m (a l) = 0
    · simp only [rval, if_pos hm, EReal.top_add_coe, le_top]
    · simpa only [rval, if_neg hm, ← EReal.coe_add, EReal.coe_le_coe_iff] using h l m hm

theorem v_zero (x : Real) : (x:EReal) ≤ v p (0 : R Y L) := by
  rw [bound_iff]
  simp [co]

theorem v_one : (0:EReal) ≤ v p (1 : R Y L) := by
  change ((0:Real):EReal) ≤ _
  rw [bound_iff]
  intro l m hm
  classical
  by_cases hz : m = 0
  · simp [co, hz]
  · simp [co, MvPolynomial.coeff_one, hz] at hm

theorem add_rval_bound (q r : Rat) (x : Real)
    (hq : q ≠ 0 → x ≤ (padicValRat p q : Real))
    (hr : r ≠ 0 → x ≤ (padicValRat p r : Real))
    (hqr : q+r ≠ 0) : x ≤ (padicValRat p (q+r) : Real) := by
  by_cases hq0 : q = 0
  · simp_all
  by_cases hr0 : r = 0
  · simp_all
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hqr
  rcases le_total (padicValRat p q) (padicValRat p r) with h|h
  · rw [min_eq_left h] at hmin
    exact le_trans (hq hq0) (by exact_mod_cast hmin)
  · rw [min_eq_right h] at hmin
    exact le_trans (hr hr0) (by exact_mod_cast hmin)

theorem sum_rval_bound {ι : Type*} (s : Finset ι) (f : ι → Rat) (x : Real)
    (h : ∀ i ∈ s, f i ≠ 0 → x ≤ (padicValRat p (f i) : Real))
    (hs : ∑ i ∈ s, f i ≠ 0) : x ≤ (padicValRat p (∑ i ∈ s, f i) : Real) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    apply add_rval_bound p _ _ x (h a (Finset.mem_insert_self _ _)) _ hs
    intro hz
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hz

theorem v_add (a b : R Y L) (x : Real) (ha : (x:EReal) ≤ v p a) (hb : (x:EReal) ≤ v p b) :
    (x:EReal) ≤ v p (a+b) := by
  rw [bound_iff] at ha hb ⊢
  intro l m hm
  change co m (a l + b l) ≠ 0 at hm
  change x ≤ (padicValRat p (co m (a l + b l)):Real) + _
  simp only [co, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm ⊢
  have h := add_rval_bound p _ _ (x - (m none:Real)*weight p)
    (fun hq => by linarith [ha l m hq]) (fun hr => by linarith [hb l m hr]) hm
  linarith

theorem v_mul (a b : R Y L) (x y : Real) (ha : (x:EReal) ≤ v p a) (hb : (y:EReal) ≤ v p b) :
    ((x+y:Real):EReal) ≤ v p (a*b) := by
  classical
  rw [bound_iff] at ha hb ⊢
  intro l m hm
  change co m (a l * b l) ≠ 0 at hm
  change x+y ≤ (padicValRat p (co m (a l*b l)):Real) + _
  unfold co at hm ⊢
  rw [MvPolynomial.coeff_mul] at hm ⊢
  have h := sum_rval_bound p _ _ (x+y-(m none:Real)*weight p) ?_ hm
  · linarith
  intro ij hij hn
  have hneq := mul_ne_zero_iff.mp hn
  have hsum : ij.1 + ij.2 = m := (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)
  have hdeg : ((ij.1 none:Nat):Real)+(ij.2 none:Real)=(m none:Real) := by
    have h := congrArg (fun f : Option Y →₀ Nat => f none) hsum
    change ij.1 none + ij.2 none = m none at h
    exact_mod_cast h
  rw [padicValRat.mul hneq.1 hneq.2, Int.cast_add]
  have h1 := ha l ij.1 hneq.1
  have h2 := hb l ij.2 hneq.2
  nlinarith [congrArg (fun t : Real => t * weight p) hdeg]

theorem v_pow (a : R Y L) (x : Real) (ha : (x:EReal) ≤ v p a) (n : Nat) :
    (((n:Real)*x:Real):EReal) ≤ v p (a^n) := by
  induction n with
  | zero => simpa using (v_one (Y:=Y) (L:=L) p)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact v_mul p _ _ _ _ ih ha

theorem v_neg (a : R Y L) : v p (-a)=v p a := by
  unfold v
  congr 1
  funext l
  congr 1
  funext m
  change rval p (-(co m (a l))) + _ = rval p (co m (a l)) + _
  congr 1
  simp [rval, padicValRat.neg]

theorem v_min [Finite L] (a : R Y L) :
    v p a = ⊤ ∨ ∃ l m, co m (a l) ≠ 0 ∧ v p a =
      (((padicValRat p (co m (a l)):Real) + (m none:Real)*weight p : Real):EReal) := by
  classical
  letI := Fintype.ofFinite L
  let s : Finset (Σ l : L, Option Y →₀ Nat) := Finset.univ.sigma (fun l => (a l).support)
  let f : (Σ l : L, Option Y →₀ Nat) → Real := fun z =>
    (padicValRat p (co z.2 (a z.1)):Real) + (z.2 none:Real)*weight p
  by_cases hs : s.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image s f hs
    have hz' : co z.2 (a z.1) ≠ 0 := MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp hz).2
    right
    refine ⟨z.1,z.2,hz',le_antisymm ?_ ?_⟩
    · unfold v
      exact (iInf_le _ z.1).trans (by simpa only [rval, if_neg hz', ← EReal.coe_add] using
        (iInf_le (fun m : Option Y →₀ Nat => rval p (co m (a z.1)) + (((m none:Nat):Real)*weight p:Real)) z.2))
    · rw [bound_iff]
      intro l m hm
      exact hmin ⟨l,m⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr hm⟩)
  · left
    unfold v
    apply top_unique
    apply le_iInf
    intro l
    apply le_iInf
    intro m
    have hm : co m (a l) = 0 := by
      by_contra! h
      exact hs ⟨⟨l,m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr h⟩⟩
    simp only [rval, if_pos hm, EReal.top_add_coe, le_refl]

theorem v_ne_bot [Finite L] (a : R Y L) : v p a ≠ ⊥ := by
  rcases v_min p a with h|⟨l,m,hm,h⟩
  · rw [h]; exact top_ne_bot
  · rw [h]; exact EReal.coe_ne_bot _

theorem v_top_iff (a : R Y L) : v p a = ⊤ ↔ a = 0 := by
  constructor
  · intro h
    funext l
    ext m
    change co m (a l) = 0
    by_contra! hm
    have hh := (iInf_le (fun l => ⨅ m : Option Y →₀ Nat, rval p (co m (a l)) +
      (((m none:Nat):Real)*weight p:Real)) l).trans
      (iInf_le (fun m : Option Y →₀ Nat => rval p (co m (a l)) +
      (((m none:Nat):Real)*weight p:Real)) m)
    change v p a ≤ _ at hh
    rw [h] at hh
    simp only [rval, if_neg hm, ← EReal.coe_add, top_le_iff] at hh
    exact EReal.coe_ne_top _ hh
  · rintro rfl
    unfold v
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, rval, ite_true, EReal.top_add_coe, iInf_top]

theorem v_mul_ext [Finite L] (a b : R Y L) :
    v p a + v p b ≤ v p (a*b) := by
  rcases v_min p a with ha|⟨l,m,hm,ha⟩
  · rw [(v_top_iff p a).mp ha, zero_mul, (v_top_iff p 0).mpr rfl]; exact le_top
  rcases v_min p b with hb|⟨l',m',hm',hb⟩
  · rw [(v_top_iff p b).mp hb, mul_zero, (v_top_iff p 0).mpr rfl]; exact le_top
  rw [ha,hb, ← EReal.coe_add]
  exact v_mul p _ _ _ _ (le_of_eq ha.symm) (le_of_eq hb.symm)

theorem v_scalar [Finite L] (a : R Y L) (q : Rat) (hq : q ≠ 0) :
    v p (fun l => MvPolynomial.C q * a l) = v p a + (((padicValRat p q):Real):EReal) := by
  rcases v_min p a with ha|⟨l,m,hm,ha⟩
  · rw [(v_top_iff p a).mp ha]
    simp only [Pi.zero_apply, mul_zero]
    rw [show (fun _ : L => (0:P Y)) = 0 by rfl, (v_top_iff p 0).mpr rfl, EReal.top_add_coe]
  rw [ha, ← EReal.coe_add]
  apply le_antisymm
  · unfold v
    refine (iInf_le _ l).trans ?_
    refine (iInf_le _ m).trans ?_
    change rval p (co m (MvPolynomial.C q * a l)) + (((m none:Nat):Real)*weight p:Real) ≤ _
    have hc : co m (MvPolynomial.C q * a l) = q * co m (a l) := MvPolynomial.coeff_C_mul _ _ _
    rw [hc, rval, if_neg (mul_ne_zero hq hm), padicValRat.mul hq hm, Int.cast_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  · rw [bound_iff]
    intro l' m' hz
    have hc : co m' (MvPolynomial.C q * a l') = q * co m' (a l') := MvPolynomial.coeff_C_mul _ _ _
    rw [hc] at hz ⊢
    have hn := (mul_ne_zero_iff.mp hz).2
    rw [padicValRat.mul hq hn, Int.cast_add]
    have hbound := (bound_iff p a _).mp (le_of_eq ha.symm) l' m' hn
    linarith

end
end SlopeValuation
open PowerSeries
open scoped BigOperators
namespace SlopeOrdinary
noncomputable section
variable {R : Type*} [CommRing R]
def good (V : R → EReal) (b : Real) (F : PowerSeries R) : Prop :=
  ∀ n : Nat, 0 < n → (((n:Real)*b):EReal) ≤ V (coeff n F)
def slope (V : R → EReal) (F : PowerSeries R) : EReal :=
  ⨅ n : Nat, V (coeff (n+1) F) / (((n+1:Nat):Real):EReal)
structure Bounds (V : R → EReal) : Prop where
  zero : ∀ x : Real, (x:EReal) ≤ V 0
  one : 0 ≤ V 1
  neg : ∀ a : R, ∀ x : Real, (x:EReal) ≤ V a → (x:EReal) ≤ V (-a)
  add : ∀ a b : R, ∀ x : Real, (x:EReal) ≤ V a → (x:EReal) ≤ V b → (x:EReal) ≤ V (a+b)
  mul : ∀ a b : R, ∀ x y : Real, (x:EReal) ≤ V a → (y:EReal) ≤ V b → ((x+y:Real):EReal) ≤ V (a*b)
variable {V : R → EReal} (A : Bounds V)
theorem slope_iff (b : Real) (F : PowerSeries R) : (b:EReal) ≤ slope V F ↔ good V b F := by
  unfold slope good
  rw [le_iInf_iff]
  constructor
  · intro h n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have e := (EReal.le_div_iff_mul_le
      (show (0:EReal) < (((k+1:Nat):Real):EReal) by exact_mod_cast Nat.succ_pos k)
      (EReal.coe_ne_top _)).mp (h k)
    simpa [← EReal.coe_mul, mul_comm] using e
  · intro h n
    apply (EReal.le_div_iff_mul_le
      (show (0:EReal) < (((n+1:Nat):Real):EReal) by exact_mod_cast Nat.succ_pos n)
      (EReal.coe_ne_top _)).mpr
    simpa [← EReal.coe_mul, mul_comm] using h (n+1) (Nat.succ_pos n)
include A
theorem bound_sum {ι : Type*} (s : Finset ι) (f : ι → R) (x : Real)
    (h : ∀ i ∈ s, (x:EReal) ≤ V (f i)) : (x:EReal) ≤ V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact A.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact A.add _ _ _ (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem coeff_bound {b : Real} {F : PowerSeries R} (h : good V b F)
    (hF : constantCoeff F = 1) (n : Nat) : (((n:Real)*b):EReal) ≤ V (coeff n F) := by
  by_cases hn : n = 0
  · subst n
    simpa [coeff_zero_eq_constantCoeff,hF] using A.one
  · exact h n (Nat.pos_of_ne_zero hn)
theorem good_mul {b : Real} {F G : PowerSeries R} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) (hf : good V b F) (hg : good V b G) :
    good V b (F*G) := by
  intro n hn
  rw [coeff_mul]
  apply bound_sum A
  intro ij hij
  have e : ij.1+ij.2=n := Finset.mem_antidiagonal.mp hij
  have h := A.mul _ _ _ _ (coeff_bound A hf hF ij.1) (coeff_bound A hg hG ij.2)
  have eq : (ij.1:Real)*b+(ij.2:Real)*b = (n:Real)*b := by
    rw [← add_mul, ← Nat.cast_add, e]
  simpa only [eq] using h
theorem good_inv {b : Real} {F : PowerSeries R} (hF : constantCoeff F = 1)
    (hf : good V b F) : good V b (invOfUnit F 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_invOfUnit n F 1, if_neg hn.ne']
    simp only [inv_one, Units.val_one, neg_mul, one_mul]
    apply A.neg
    apply bound_sum A
    intro ij hij
    split_ifs with h
    · have e := Finset.mem_antidiagonal.mp hij
      have h₂ : (((ij.2:Real)*b):EReal) ≤ V (coeff ij.2 (invOfUnit F 1)) := by
        by_cases h0 : ij.2 = 0
        · simpa [h0,coeff_zero_eq_constantCoeff] using A.one
        · exact ih ij.2 h (Nat.pos_of_ne_zero h0)
      have hh := A.mul _ _ _ _ (coeff_bound A hf hF ij.1) h₂
      have eq : (ij.1:Real)*b+(ij.2:Real)*b = (n:Real)*b := by
        rw [← add_mul, ← Nat.cast_add, e]
      simpa only [eq] using hh
    · exact A.zero _
theorem good_one (b : Real) : good V b (1 : PowerSeries R) := by
  intro n hn
  simpa [coeff_one,hn.ne'] using A.zero ((n:Real)*b)
theorem good_factor (b : Real) (i : Nat) (a : R)
    (ha : ((((i+1:Nat):Real)*b):EReal) ≤ V a) :
    good V b (EneEuler.factor i a) := by
  intro n hn
  simp only [EneEuler.factor,map_sub,coeff_one,if_neg hn.ne',zero_sub,coeff_C_mul_X_pow]
  by_cases h : n=i+1
  · subst n
    simpa using A.neg a _ ha
  · simp [h]
    exact A.zero _
theorem good_partial (b : Real) (a : Nat → R) (k : Nat)
    (ha : ∀ i < k, ((((i+1:Nat):Real)*b):EReal) ≤ V (a i)) :
    good V b (EneEuler.«partial» a k) := by
  induction k with
  | zero => simpa using good_one A b
  | succ k ih =>
    rw [EneEuler.partial_succ]
    exact good_mul A (EneEuler.const_partial _ _) (EneEuler.const_factor _ _) (ih (fun i hi => ha i (by omega)))
      (good_factor A b k (a k) (ha k (by omega)))
def eulerProduct (a : Nat → R) : PowerSeries R :=
  mk (fun n => coeff n (EneEuler.«partial» a n))
theorem good_euler (b : Real) (a : Nat → R) :
    good V b (eulerProduct a) ↔ ∀ i : Nat, ((((i+1:Nat):Real)*b):EReal) ≤ V (a i) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have h₁ := good_partial A b a i ih (i+1) (Nat.succ_pos i)
      have h₂ := h (i+1) (Nat.succ_pos i)
      rw [eulerProduct, coeff_mk, EneEuler.partial_succ,
        EneEuler.coeff_mul_factor_diag _ _ _ (EneEuler.const_partial _ _)] at h₂
      have h₃ := A.add _ _ _ h₁ (A.neg _ _ h₂)
      have e : coeff (i+1) (EneEuler.«partial» a i) -
          (coeff (i+1) (EneEuler.«partial» a i)-a i) = a i := by abel
      simpa [← sub_eq_add_neg,e] using h₃
  · intro h n hn
    rw [eulerProduct, coeff_mk]
    exact good_partial A b a n (fun i _ => h i) n hn
theorem good_expand {b : Real} {F : PowerSeries R} (hF : good V b F) (n : Nat) (hn : 0 < n) :
    good V (b/(n:Real)) (PowerSeries.expand n hn.ne' F) := by
  intro k hk
  by_cases hd : n ∣ k
  · obtain ⟨j,rfl⟩ := hd
    rw [coeff_expand_mul]
    have hj : 0<j := by
      by_contra! hh
      have h0 : j = 0 := by omega
      simp [h0] at hk
    have e : ((n*j:Nat):Real)*(b/(n:Real)) = (j:Real)*b := by
      push_cast
      field_simp
    rw [← EReal.coe_mul,e]
    exact hF j hj
  · rw [coeff_expand_of_not_dvd _ _ _ hd]
    exact A.zero _
theorem good_euler_of {b : Real} {F : PowerSeries R} {a : Nat → R}
    (ha : EneEuler.IsEuler F a) : good V b F ↔ ∀ i : Nat, ((((i+1:Nat):Real)*b):EReal) ≤ V (a i) := by
  have e : F = eulerProduct a := by
    ext n
    simpa [eulerProduct] using ha n
  rw [e, good_euler A b a]
theorem good_eCoord {b : Real} {F : PowerSeries R} (hF : constantCoeff F = 1) :
    good V b F ↔ ∀ i : Nat, ((((i+1:Nat):Real)*b):EReal) ≤ V (EneEuler.eCoord F i) :=
  good_euler_of A (EneEuler.eCoord_euler F hF)
end
end SlopeOrdinary

noncomputable section
open PowerSeries
namespace SlopeStar
universe u
variable {R : Type u} [CommRing R]
abbrev W (R : Type u) [CommRing R] := EneDescent.W R
def eneRing (R : Type u) [CommRing R] : CommRing (W R) :=
  Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)
lemma chosen_mul (F G : W R) :
    letI := eneRing R
    F * G = EneMain.P R F G := by
  letI := eneRing R
  have hs := Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)
  obtain ⟨_,_,_,_,_,_,_,hProd,_,_,_,_⟩ := hs
  apply Subtype.ext
  ext n
  exact (hProd F G _ _ (EneEuler.eCoord_euler _ F.property) (EneEuler.eCoord_euler _ G.property) n).trans (EnePair.prod_prefix _ _ n n le_rfl).symm

lemma chosen_zero :
    letI := eneRing R
    (0 : W R).val = 1 := (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).1
lemma chosen_one :
    letI := eneRing R
    (1 : W R).val = 1-X := (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.1
lemma chosen_add (F G : W R) :
    letI := eneRing R
    (F+G).val = F.val * G.val := (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.2.1 F G
lemma chosen_neg (F : W R) :
    letI := eneRing R
    (-F).val = invOfUnit F.val 1 := (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.2.2.1 F

def Good (V : R → EReal) (b : Real) (F : PowerSeries R) : Prop :=
  ∀ n : Nat, 0 < n → (((n:Real)*b:Real):EReal) ≤ V (coeff n F)

variable (V : R → EReal)
variable (hz : ∀ x : Real, (x : EReal) ≤ V 0)
variable (ho : (0 : EReal) ≤ V 1)
variable (hn : ∀ (x : Real) (a : R), (x:EReal) ≤ V a → (x:EReal) ≤ V (-a))
variable (hm : ∀ (x y : Real) (a b : R), (x:EReal) ≤ V a → (y:EReal) ≤ V b → ((x+y:Real):EReal) ≤ V (a*b))
variable (hProd : ∀ (b : Real) (F G : PowerSeries R), constantCoeff F=1 → constantCoeff G=1 → Good V b F → Good V b G → Good V b (F*G))
variable (hInv : ∀ (b : Real) (F : PowerSeries R), constantCoeff F=1 → Good V b F → Good V b (invOfUnit F 1))
variable (hCoords : ∀ (b : Real) (F : W R), Good V b F.val → ∀ i : Nat, ((((i+1:Nat):Real)*b:Real):EReal) ≤ V (EneEuler.eCoord F.val i))

include hz in
theorem good_one (b : Real) : Good V b (1 : PowerSeries R) := by
  intro n hn
  simpa [coeff_one, Nat.ne_of_gt hn] using hz ((n:Real)*b)

include ho hm in
theorem pow_bound (z : Real) (a : R) (ha : (z:EReal) ≤ V a) (k : Nat) :
    (((k:Real)*z:Real):EReal) ≤ V (a^k) := by
  induction k with
  | zero => simpa using ho
  | succ k ih =>
    rw [pow_succ]
    have he : ((k+1:Nat):Real)*z = (k:Real)*z+z := by push_cast; ring
    rw [he]
    exact hm ((k:Real)*z) z _ _ ih ha

include hz hn in
theorem elem_good (b : Real) (d : Nat) (hd : 0 < d) (a : R) (ha : (((d:Real)*b:Real):EReal) ≤ V a) :
    Good V b (EnePair.elem d a) := by
  intro n hpos
  unfold EnePair.elem
  rw [map_sub,coeff_C_mul,coeff_one,if_neg (Nat.ne_of_gt hpos),zero_sub,coeff_X_pow]
  by_cases h : n=d
  · subst n
    simpa using hn _ a ha
  · simp [h,Ne.symm h]
    exact hz _

include hProd hz in
theorem good_pow (b : Real) (F : PowerSeries R) (hF : constantCoeff F=1) (h : Good V b F) (k : Nat) :
  Good V b (F^k) := by
  induction k with
  | zero => simpa using good_one V hz b
  | succ k ih =>
    rw [pow_succ]
    exact hProd b _ _ (by simp [hF]) hF ih h

include hz hProd in
theorem good_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R) (b : Real)
    (hc : ∀ i ∈ s, constantCoeff (f i)=1) (hg : ∀ i∈s, Good V b (f i)) :
    Good V b (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_one V hz b
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    apply hProd b _ _ (hc i (Finset.mem_insert_self _ _))
    · rw [map_prod]
      exact Finset.prod_eq_one (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    · exact hg i (Finset.mem_insert_self _ _)
    · exact ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))

include hz ho hn hm hProd in
theorem pair_good (a b : Nat → R) (x y : Real)
    (ha : ∀ i : Nat, ((((i+1:Nat):Real)*x:Real):EReal) ≤ V (a i))
    (hb : ∀ j : Nat, ((((j+1:Nat):Real)*y:Real):EReal) ≤ V (b j))
    (ij : Nat × Nat) : Good V (x+y) (EnePair.pair a b ij) := by
  let i := ij.1+1
  let j := ij.2+1
  let g := Nat.gcd i j
  let d := i*j/g
  have hi : 0 < i := Nat.succ_pos _
  have hj : 0 < j := Nat.succ_pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hi
  have hd1 : d = i*(j/g) := Nat.mul_div_assoc i (Nat.gcd_dvd_right i j)
  have hd2 : d = j*(i/g) := by
    change i*j/g = _
    rw [Nat.mul_comm i j, Nat.mul_div_assoc j (Nat.gcd_dvd_left i j)]
  have hd : 0 < d := by
    rw [hd1]
    exact Nat.mul_pos hi (Nat.div_pos (Nat.le_of_dvd hj (Nat.gcd_dvd_right i j)) hg)
  have hA := pow_bound V ho hm ((i:Real)*x) (a ij.1) (ha ij.1) (j/g)
  have hB := pow_bound V ho hm ((j:Real)*y) (b ij.2) (hb ij.2) (i/g)
  have hAB := hm _ _ _ _ hA hB
  have hEq1 : ((j/g:Nat):Real)*(i:Real) = (d:Real) := by rw [hd1]; push_cast; ring
  have hEq2 : ((i/g:Nat):Real)*(j:Real) = (d:Real) := by rw [hd2]; push_cast; ring
  have hBound : (((d:Real)*(x+y):Real):EReal) ≤ V (a ij.1^(j/g)*b ij.2^(i/g)) := by
    convert hAB using 1
    congr 1
    rw [← mul_assoc, ← mul_assoc, hEq1,hEq2]
    ring
  change Good V (x+y) (EnePair.elem d (a ij.1^(j/g)*b ij.2^(i/g)) ^ g)
  apply good_pow V hz hProd _ _
  · simp [EnePair.elem, Nat.ne_of_gt hd]
  · exact elem_good V hz hn _ d hd _ hBound

include hz ho hn hm hProd hCoords in
theorem star_good (x y : Real) (F G : W R) (hF : Good V x F.val) (hG : Good V y G.val) :
    letI := eneRing R
    Good V (x+y) (F*G).val := by
  letI := eneRing R
  rw [chosen_mul F G]
  intro n hpos
  change (((n:Real)*(x+y):Real):EReal) ≤ V (coeff n (EnePair.prod _ _))
  rw [EnePair.prod_prefix _ _ n n le_rfl]
  apply good_prod V hz hProd _ _ (x+y) _ _ n hpos
  · intro ij h
    unfold EnePair.pair EnePair.elem
    have hd : 0 < (ij.1+1)*(ij.2+1)/Nat.gcd (ij.1+1) (ij.2+1) := by
      rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)))
    simp [Nat.ne_of_gt hd]
  · intro ij hij
    exact pair_good V hz ho hn hm hProd _ _ x y (hCoords x F hF) (hCoords y G hG) ij


include hz ho hn hProd hInv in
theorem ideal_good
    (star : ∀ (x y : Real) (F G : W R), Good V x F.val → Good V y G.val →
      letI := eneRing R
      Good V (x+y) (F*G).val) (t : Real) :
    letI := eneRing R
    ∃ (F₀ : Subring (W R)) (J : Ideal F₀),
      (∀ F : W R, F ∈ F₀ ↔ Good V 0 F.val) ∧
      (∀ F : F₀, F ∈ J ↔ Good V t F.val.val) ∧
      (∀ F G : F₀, Ideal.Quotient.mk J F = Ideal.Quotient.mk J G ↔
        Good V t (F.val.val * invOfUnit G.val.val 1)) := by
  letI := eneRing R
  let F₀ : Subring (W R) := {
    carrier := {F | Good V 0 F.val}
    zero_mem' := by change Good V 0 (0 : W R).val; rw [chosen_zero]; exact good_one V hz 0
    one_mem' := by
      change Good V 0 (1 : W R).val
      rw [chosen_one]
      have he : Good V 0 (EnePair.elem 1 (1:R)) := elem_good V hz hn 0 1 (by decide) 1 (by simpa using ho)
      simpa [EnePair.elem] using he
    add_mem' := by
      intro F G hF hG
      change Good V 0 (F+G).val
      rw [chosen_add]
      exact hProd 0 _ _ F.property G.property hF hG
    neg_mem' := by
      intro F hF
      change Good V 0 (-F).val
      rw [chosen_neg]
      exact hInv 0 _ F.property hF
    mul_mem' := by
      intro F G hF hG
      change Good V 0 (F*G).val
      simpa only [add_zero] using star 0 0 F G hF hG }
  let J : Ideal F₀ := {
    carrier := {F | Good V t F.val.val}
    zero_mem' := by
      change Good V t (0 : W R).val
      rw [chosen_zero]
      exact good_one V hz t
    add_mem' := by
      intro F G hF hG
      change Good V t (F.val+G.val).val
      rw [chosen_add]
      exact hProd t _ _ F.val.property G.val.property hF hG
    smul_mem' := by
      intro F G hG
      change Good V t (F.val*G.val).val
      have hF : Good V 0 F.val.val := F.property
      simpa only [zero_add] using star 0 t F.val G.val hF hG }
  refine ⟨F₀,J,fun F => Iff.rfl,fun F => Iff.rfl,?_⟩
  intro F G
  rw [Ideal.Quotient.eq]
  change Good V t (F.val-G.val).val ↔ _
  rw [sub_eq_add_neg,chosen_add,chosen_neg]


end SlopeStar
namespace SlopeExp
open PowerSeries
lemma coeff_exp_monomial {R : Type*} [CommRing R] [Algebra Rat R]
    (a : R) (d n : Nat) (hd : 0 < d) :
    coeff n (subst (C a * (X : PowerSeries R)^d) (PowerSeries.exp R)) =
      if d ∣ n then algebraMap Rat R (1 / ((n/d).factorial : Rat)) * a^(n/d) else 0 := by
  have hX : HasSubst ((X : PowerSeries R)^d) := HasSubst.of_constantCoeff_zero' (by simp [Nat.ne_of_gt hd])
  have hA : HasSubst (a • (X : PowerSeries R)) := HasSubst.of_constantCoeff_zero' (by simp)
  have h : subst ((X : PowerSeries R)^d) (a • (X : PowerSeries R)) = C a * X^d := by
    rw [Algebra.smul_def, subst_mul hX, subst_X hX]
    change subst (X^d : PowerSeries R) (C a) * X^d = C a * X^d
    rw [subst_C]; rfl
  rw [← h, ← subst_comp_subst_apply hA hX, ← rescale_eq_subst,
    coeff_subst_X_pow (Nat.ne_of_gt hd)]
  split <;> simp [coeff_rescale, mul_comm]

lemma val_factorial (p k : Nat) [Fact p.Prime] :
    padicValRat p (1 / (k.factorial : Rat)) = -(multiplicity p k.factorial : Int) := by
  rw [one_div, padicValRat.inv, ← padicValRat_of_nat]

lemma factorial_lower (p k : Nat) [hp : Fact p.Prime] :
    -((k : Real) / ((p : Real)-1)) ≤ (padicValRat p (1 / (k.factorial : Rat)) : Real) := by
  rw [val_factorial]
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Nat.cast_sum, Nat.cast_pow]
  have hpos : 0 < (p : Real)-1 := by
    have hp' : (1 : Real) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have h : ((p : Real)-1) * (multiplicity p k.factorial : Real) ≤ k := by
    cases k with
    | zero => simp
    | succ n => 
      have hh := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
      have hh' : ((p-1 : Nat) : Real) * (multiplicity p (n+1).factorial : Real) < (n+1 : Nat) := by exact_mod_cast hh
      rw [Nat.cast_sub (Nat.one_le_of_lt hp.out.one_lt)] at hh'
      exact hh'.le
  have h' : (multiplicity p k.factorial : Real) ≤ k / ((p : Real)-1) :=
    (le_div_iff₀ hpos).2 (by nlinarith)
  exact neg_le_neg h'

lemma factorial_pow_exact (p i : Nat) [hp : Fact p.Prime] :
    (padicValRat p (1 / ((p^i).factorial : Rat)) : Real) =
      -(((p : Real)^i-1) / ((p : Real)-1)) := by
  rw [val_factorial, hp.out.multiplicity_factorial_pow]
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Nat.cast_sum, Nat.cast_pow]
  have hpos : 0 < (p : Real)-1 := by
    have hp' : (1 : Real) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have hh : (∑ j ∈ Finset.range i, (p : Real)^j) * ((p : Real)-1) = (p : Real)^i-1 := by
    exact geom_sum_mul _ _
  rw [neg_inj, eq_div_iff (ne_of_gt hpos)]
  exact hh
open Filter
open scoped Topology
variable {R : Type*} [CommRing R] [Algebra Rat R]
noncomputable def normC (V : R → EReal) (a : R) (d n : Nat) :=
  V (coeff n (subst (C a * X^d) (PowerSeries.exp R))) / ((n:Real):EReal)
noncomputable def bound (p : Nat) (V : R → EReal) (a : R) (d : Nat) :=
  (V a - ((1 / ((p : Real)-1) : Real) : EReal)) / ((d:Real):EReal)

lemma norm_lower (p : Nat) [hp : Fact p.Prime] (V : R → EReal)
    (hzero : V 0 = ⊤)
    (hbot : ∀ x, V x ≠ ⊥)
    (hpow : ∀ (x : R) (k : Nat), 0 < k → ((k:Real):EReal)*V x ≤ V (x^k))
    (hscalar : ∀ (q : Rat), q ≠ 0 → ∀ x : R,
      V (algebraMap Rat R q * x) = V x + ((padicValRat p q : Int):Real))
    (a : R) (d n : Nat) (hd : 0 < d) (hn : 0 < n) :
    bound p V a d ≤ normC V a d n := by
  unfold normC
  rw [coeff_exp_monomial a d n hd]
  have hn' : (0:EReal) < ((n:Real):EReal) := by exact_mod_cast hn
  by_cases hdiv : d ∣ n
  · rw [if_pos hdiv]
    obtain ⟨k,rfl⟩ := hdiv
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    rw [Nat.mul_div_cancel_left _ hd, hscalar _ (by positivity)]
    have hpk := hpow a k hk
    have hk' : (0:EReal) < ((k:Real):EReal) := by exact_mod_cast hk
    by_cases ht : V a = ⊤
    · rw [ht, EReal.mul_top_of_pos hk', top_le_iff] at hpk
      rw [hpk, EReal.top_add_coe, EReal.top_div_of_pos_ne_top hn' (EReal.coe_ne_top _)]
      exact le_top
    · have hv := EReal.coe_toReal ht (hbot a)
      have he : ((k:Real):EReal) * ((V a).toReal : EReal) ≤ V (a^k) := by rwa [hv]
      have hsum := add_le_add_left he ((padicValRat p (1/(k.factorial:Rat)) : Int):Real)
      apply le_trans _ (EReal.div_le_div_right_of_nonneg hn'.le hsum)
      unfold bound
      rw [← hv, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_div, EReal.coe_le_coe_iff, Nat.cast_mul]
      have hdp : (0:Real) < d := by exact_mod_cast hd
      have hkp : (0:Real) < k := by exact_mod_cast hk
      have hval := factorial_lower p k
      apply (le_div_iff₀ (mul_pos hdp hkp)).2
      calc
        ((V a).toReal - 1/((p:Real)-1))/(d:Real)*((d:Real)*k) =
            k*((V a).toReal - 1/((p:Real)-1)) := by field_simp
        _ ≤ (k:Real)*(V a).toReal + (padicValRat p (1/(k.factorial:Rat)):Real) := by rw [mul_sub, mul_one_div]; linarith
  · rw [if_neg hdiv, hzero, EReal.top_div_of_pos_ne_top hn' (EReal.coe_ne_top _)]
    exact le_top

lemma slope_lower (p : Nat) [Fact p.Prime] (V : R → EReal)
    (hzero : V 0 = ⊤) (hbot : ∀ x, V x ≠ ⊥)
    (hpow : ∀ (x : R) (k : Nat), 0 < k → ((k:Real):EReal)*V x ≤ V (x^k))
    (hscalar : ∀ (q : Rat), q ≠ 0 → ∀ x : R,
      V (algebraMap Rat R q * x) = V x + ((padicValRat p q : Int):Real))
    (a : R) (d : Nat) (hd : 0 < d) :
    bound p V a d ≤ ⨅ n : Nat, normC V a d (n+1) :=
  le_iInf fun n => norm_lower p V hzero hbot hpow hscalar a d (n+1) hd (Nat.succ_pos _)

lemma norm_pow (p : Nat) [hp : Fact p.Prime] (V : R → EReal)
    (hscalar : ∀ (q : Rat), q ≠ 0 → ∀ x : R,
      V (algebraMap Rat R q * x) = V x + ((padicValRat p q : Int):Real))
    (a : R) (hpow : ∀ k : Nat, 0 < k → V (a^k) = ((k:Real):EReal)*V a)
    (d i : Nat) (hd : 0 < d) :
    normC V a d (d*p^i) =
      (((((p : Real)^i):EReal)*V a) +
        ((-(((p : Real)^i-1)/((p:Real)-1)) : Real):EReal)) /
        (((d:Real)*(p:Real)^i : Real):EReal) := by
  unfold normC
  rw [coeff_exp_monomial a d _ hd, if_pos (dvd_mul_right d _),
    Nat.mul_div_cancel_left _ hd, hscalar _ (by positivity),
    hpow _ (pow_pos hp.out.pos _), factorial_pow_exact]
  push_cast
  rfl

lemma asymptotic (p : Nat) [hp : Fact p.Prime] (V : R → EReal)
    (hzero : V 0 = ⊤) (hbot : ∀ x, V x ≠ ⊥)
    (hpow : ∀ (x : R) (k : Nat), 0 < k → ((k:Real):EReal)*V x ≤ V (x^k))
    (hscalar : ∀ (q : Rat), q ≠ 0 → ∀ x : R,
      V (algebraMap Rat R q * x) = V x + ((padicValRat p q : Int):Real))
    (a : R) (hexact : ∀ k : Nat, 0 < k → V (a^k) = ((k:Real):EReal)*V a)
    (d : Nat) (hd : 0 < d) :
    (⨅ n : Nat, normC V a d (n+1)) = bound p V a d ∧
      Tendsto (fun i : Nat => normC V a d (d*p^i)) atTop (𝓝 (bound p V a d)) := by
  have hlo := slope_lower p V hzero hbot hpow hscalar a d hd
  have hdp : (0:Real) < d := by exact_mod_cast hd
  have hp1 : (1:Real) < p := by exact_mod_cast hp.out.one_lt
  have hpp : (0:Real) < p := by linarith
  have hpos : (0:Real) < (p:Real)-1 := by linarith
  have hlim : Tendsto (fun i : Nat => normC V a d (d*p^i)) atTop (𝓝 (bound p V a d)) := by
    by_cases ht : V a = ⊤
    · have hb : bound p V a d = ⊤ := by
        unfold bound
        rw [ht, EReal.top_sub_coe, EReal.top_div_of_pos_ne_top (by exact_mod_cast hd) (EReal.coe_ne_top _)]
      rw [hb]
      have hseq : ∀ i : Nat, normC V a d (d*p^i) = ⊤ := by
        intro i
        rw [norm_pow p V hscalar a hexact d i hd, ht,
          EReal.mul_top_of_pos (by exact_mod_cast pow_pos hpp i), EReal.top_add_coe,
          EReal.top_div_of_pos_ne_top (by exact_mod_cast mul_pos hdp (pow_pos hpp i)) (EReal.coe_ne_top _)]
      simp_rw [hseq]
      exact tendsto_const_nhds
    · have hv := EReal.coe_toReal ht (hbot a)
      let z := ((V a).toReal - 1/((p:Real)-1))/(d:Real)
      have hb : bound p V a d = (z:EReal) := by
        unfold bound z
        rw [← hv, ← EReal.coe_sub, ← EReal.coe_div, EReal.toReal_coe]
      have heq : ∀ i : Nat, normC V a d (d*p^i) =
          ((z+ (1/((d:Real)*((p:Real)-1)))/(p:Real)^i : Real):EReal) := by
        intro i
        rw [norm_pow p V hscalar a hexact d i hd, ← hv, ← EReal.coe_pow,
          ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_div]
        congr 1
        unfold z
        field_simp [ne_of_gt hdp, ne_of_gt hpos, ne_of_gt (pow_pos hpp i)]
        <;> ring
      rw [hb]
      simp_rw [heq]
      apply EReal.tendsto_coe.mpr
      have hl : Tendsto (fun i : Nat => (1/((d:Real)*((p:Real)-1)))/(p:Real)^i) atTop (𝓝 0) :=
        by
          have hi : Tendsto (fun i : Nat => ((p:Real)^i)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)
          have hc : Tendsto (fun _ : Nat => (1/((d:Real)*((p:Real)-1)) : Real)) atTop (𝓝 (1/((d:Real)*((p:Real)-1)))) := tendsto_const_nhds
          simpa [div_eq_mul_inv] using hc.mul hi
      simpa using tendsto_const_nhds.add hl
  refine ⟨le_antisymm ?_ hlo,hlim⟩
  apply ge_of_tendsto hlim
  filter_upwards with i
  have hpw : 0 < d*p^i := Nat.mul_pos hd (pow_pos hp.out.pos _)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpw)
  rw [hn]
  exact iInf_le _ n

end SlopeExp

namespace SlopeGauss
noncomputable section
variable (p : Nat) [Fact (Nat.Prime p)]

def av (q : Rat) : Real := if q = 0 then 0 else Real.exp (-(padicValRat p q : Real))

theorem av_nonneg (q : Rat) : 0 ≤ av p q := by
  unfold av
  split <;> positivity

theorem av_pos (q : Rat) (hq : q ≠ 0) : 0 < av p q := by
  unfold av
  rw [if_neg hq]
  positivity

theorem av_eq_zero (q : Rat) : av p q = 0 ↔ q = 0 := by
  by_cases h : q=0
  · simp [av,h]
  · simp [av,h,Real.exp_ne_zero]

theorem av_mul (q r : Rat) : av p (q*r) = av p q * av p r := by
  by_cases hq : q=0
  · simp [hq,av]
  by_cases hr : r=0
  · simp [hr,av]
  simp only [av, if_neg hq, if_neg hr, if_neg (mul_ne_zero hq hr),
    padicValRat.mul hq hr, Int.cast_add, neg_add_rev, Real.exp_add]
  ring

theorem av_nonarch : IsNonarchimedean (av p) := by
  intro q r
  by_cases hq : q=0
  · simp [hq,av_nonneg]
  by_cases hr : r=0
  · simp [hr,av_nonneg]
  by_cases hqr : q+r=0
  · rw [hqr]; exact (by simpa [av] using (av_nonneg p q).trans (le_max_left (av p q) (av p r)))
  rcases le_total (padicValRat p q) (padicValRat p r) with h|h
  · have hh := padicValRat.le_padicValRat_add_of_le (p := p) hqr h
    apply le_trans ?_ (le_max_left _ _)
    simp only [av, if_neg hqr, if_neg hq, Real.exp_le_exp, neg_le_neg_iff]
    exact_mod_cast hh
  · have hh := padicValRat.le_padicValRat_add_of_le (p := p) (by rwa [add_comm]) h
    apply le_trans ?_ (le_max_right _ _)
    simp only [av, if_neg hqr, if_neg hr, Real.exp_le_exp, neg_le_neg_iff]
    rw [add_comm]
    exact_mod_cast hh

def abv : AbsoluteValue Rat Real where
  toFun := av p
  map_mul' := av_mul p
  nonneg' := av_nonneg p
  eq_zero' := av_eq_zero p
  add_le' q r := (av_nonarch p q r).trans (max_le (le_add_of_nonneg_right (av_nonneg p r)) (le_add_of_nonneg_left (av_nonneg p q)))

theorem abv_nonarch : IsNonarchimedean (abv p) := av_nonarch p

theorem abv_pos (q : Rat) (hq : q ≠ 0) : 0 < abv p q := av_pos p q hq

def c : Real := Real.exp (-(1 / ((p:Real)-1)))

theorem c_pos : 0 < c p := by unfold c; positivity

theorem coeff_exp (q : Rat) (hq : q ≠ 0) (n : Nat) :
    abv p q * c p ^ n =
      Real.exp (-(padicValRat p q : Real) - (n:Real)*(1/((p:Real)-1))) := by
  change av p q * c p ^ n = _
  rw [av, if_neg hq, c, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

theorem gauss_mul (a b : Polynomial Rat) :
    (a*b).gaussNorm (abv p) (c p) = a.gaussNorm (abv p) (c p) * b.gaussNorm (abv p) (c p) :=
  Polynomial.gaussNorm_mul (abv_nonarch p) (c_pos p) a b

theorem gauss_pos (b : Polynomial Rat) (hb : b ≠ 0) :
    0 < b.gaussNorm (abv p) (c p) := by
  have h := Polynomial.gaussNorm_nonneg (abv p) b (c_pos p).le
  have hz := Polynomial.gaussNorm_eq_zero_iff (abv p) b (fun q hq => (av_eq_zero p q).mp hq) (c_pos p)
  exact lt_of_le_of_ne h (Ne.symm (fun h0 => hb (hz.mp h0)))

theorem gauss_pow (b : Polynomial Rat) (n : Nat) :
    (b^n).gaussNorm (abv p) (c p) = b.gaussNorm (abv p) (c p)^n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Polynomial Rat) = Polynomial.C 1 by simp, Polynomial.gaussNorm_C]
    change av p 1 = 1
    simp [av]
  | succ n ih => rw [pow_succ, gauss_mul, ih, pow_succ]

end
end SlopeGauss
namespace SlopeGaussBridge
noncomputable section
def pv (p : Nat) (b : Polynomial Rat) : EReal :=
  ⨅ n : Nat, (if b.coeff n = 0 then ⊤ else (((padicValRat p (b.coeff n):Int):Real):EReal)) +
    (((n:Real)*(1/((p:Real)-1)):Real):EReal)
theorem exact_pv (p : Nat) (abv : AbsoluteValue Rat Real) (c : Real) (hc : 0 < c)
    (hformula : ∀ q : Rat, q ≠ 0 → ∀ n : Nat,
      abv q*c^n = Real.exp (-(padicValRat p q : Real) - (n:Real)*(1/((p:Real)-1))))
    (b : Polynomial Rat) (hb : b ≠ 0) :
    pv p b = ((-Real.log (b.gaussNorm abv c)):Real) := by
  have hpos : 0 < b.gaussNorm abv c := by
    have hn := Polynomial.gaussNorm_nonneg abv b hc.le
    have hne : b.gaussNorm abv c ≠ 0 :=
      fun h => hb ((Polynomial.gaussNorm_eq_zero_iff abv b (fun x hx => abv.eq_zero.mp hx) hc).mp h)
    exact lt_of_le_of_ne hn hne.symm
  unfold pv
  apply le_antisymm
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm abv c b
    have hcoef : b.coeff i ≠ 0 := by
      intro h
      simp [h] at hi
      linarith
    apply iInf_le_of_le i
    rw [if_neg hcoef, ← EReal.coe_add, hi, hformula _ hcoef, Real.log_exp]
    apply EReal.coe_le_coe_iff.mpr
    linarith
  · apply le_iInf
    intro i
    by_cases hi : b.coeff i = 0
    · rw [if_pos hi, EReal.top_add_coe]; exact le_top
    · rw [if_neg hi, ← EReal.coe_add]
      apply EReal.coe_le_coe_iff.mpr
      have hle := Polynomial.le_gaussNorm abv b hc.le i
      rw [hformula _ hi] at hle
      have h := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp] at h
      linarith
theorem pv_finite (p : Nat) (abv : AbsoluteValue Rat Real) (c : Real) (hc : 0 < c)
    (hformula : ∀ q : Rat, q ≠ 0 → ∀ n : Nat,
      abv q*c^n = Real.exp (-(padicValRat p q : Real) - (n:Real)*(1/((p:Real)-1))))
    (b : Polynomial Rat) (hb : b ≠ 0) : pv p b ≠ ⊤ ∧ pv p b ≠ ⊥ := by
  rw [exact_pv p abv c hc hformula b hb]
  simp
theorem pv_pow (p : Nat) (abv : AbsoluteValue Rat Real) (c : Real) (hc : 0 < c)
    (hformula : ∀ q : Rat, q ≠ 0 → ∀ n : Nat,
      abv q*c^n = Real.exp (-(padicValRat p q : Real) - (n:Real)*(1/((p:Real)-1))))
    (hna : IsNonarchimedean abv) (b : Polynomial Rat) (hb : b ≠ 0) (k : Nat) :
    pv p (b^k) = ((k:Real) * (-Real.log (b.gaussNorm abv c)):Real) := by
  rw [exact_pv p abv c hc hformula _ (pow_ne_zero k hb)]
  have hpow : (b^k).gaussNorm abv c = (b.gaussNorm abv c)^k := by
    induction k with
    | zero => simpa only [pow_zero, map_one, Polynomial.C_1] using Polynomial.gaussNorm_C abv c (1:Rat)
    | succ k ih => rw [pow_succ, Polynomial.gaussNorm_mul hna hc, ih, pow_succ]
  rw [hpow, Real.log_pow]
  congr 1
  ring
theorem pv_pow_eq (p : Nat) (abv : AbsoluteValue Rat Real) (c : Real) (hc : 0 < c)
    (hformula : ∀ q : Rat, q ≠ 0 → ∀ n : Nat,
      abv q*c^n = Real.exp (-(padicValRat p q : Real) - (n:Real)*(1/((p:Real)-1))))
    (hna : IsNonarchimedean abv) (b : Polynomial Rat) (hb : b ≠ 0) (k : Nat) :
    pv p (b^k) = (((k:Real):EReal) * pv p b) := by
  rw [pv_pow p abv c hc hformula hna b hb k, exact_pv p abv c hc hformula b hb, ← EReal.coe_mul]
end
end SlopeGaussBridge
noncomputable section
open scoped Topology
namespace SlopeUnivar
open scoped BigOperators
variable {Y L : Type*}
local instance : DecidableEq (Option Y →₀ Nat) := Classical.decEq _
def embed (b : Polynomial Rat) : MvPolynomial (Option Y) Rat :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (R:=Rat) none) b

theorem embed_pow (b : Polynomial Rat) (k : Nat) :
    embed (Y:=Y) (b^k) = embed (Y:=Y) b ^ k := by
  exact map_pow (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option Y))) b k

theorem embed_C_mul (c : Rat) (b : Polynomial Rat) :
    embed (Y:=Y) (Polynomial.C c * b) = MvPolynomial.C c * embed b := by
  unfold embed
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]

theorem coeff_embed (b : Polynomial Rat) (m : Option Y →₀ Nat) :
    AddMonoidAlgebra.coeff (embed b) m =
      if m = Finsupp.single none (m none) then b.coeff (m none) else 0 := by
  classical
  induction b using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold embed at *
    rw [Polynomial.eval₂_add, MvPolynomial.coeff_add, hf,hg,Polynomial.coeff_add]
    by_cases h : m = Finsupp.single none (m none)
    · simp only [if_pos h]
    · simp only [if_neg h,add_zero]
  | monomial n a =>
    simp only [embed,Polynomial.eval₂_monomial,MvPolynomial.C_mul_X_pow_eq_monomial,MvPolynomial.coeff_monomial,Polynomial.coeff_monomial]
    by_cases h : m = Finsupp.single none (m none)
    · have he : m = Finsupp.single none n ↔ n = m none := by
        constructor
        · intro h'
          have hh := congrArg (fun (s : Option Y →₀ Nat) => s none) h'
          simpa [eq_comm] using hh
        · intro hh
          rw [hh]
          exact h
      simp only [if_pos h,he,Finsupp.single_apply]
      by_cases hk : n = m none
      · simp only [if_pos hk,if_pos hk.symm]
      · simp only [if_neg hk,if_neg (Ne.symm hk)]
    · have he : m ≠ Finsupp.single none n := by
        intro h'
        apply h
        rw [h']
        simp
      simp only [if_neg h,if_neg he]

theorem coeff_single (b : Polynomial Rat) (k : Nat) :
    AddMonoidAlgebra.coeff (embed b) (Finsupp.single (none : Option Y) k) = b.coeff k := by
  classical
  simp [coeff_embed]

variable (p : Nat) [Fact (Nat.Prime p)]
theorem v_embed [Nonempty L] (b : Polynomial Rat) :
    SlopeValuation.v p (fun _ : L => embed (Y:=Y) b) =
      ⨅ k : Nat, SlopeValuation.rval p (b.coeff k) +
        (((k : Real)*SlopeValuation.weight p : Real):EReal) := by
  classical
  rw [SlopeValuation.v]
  apply le_antisymm
  · apply le_iInf
    intro k
    let l : L := Classical.choice inferInstance
    refine (iInf_le _ l).trans ((iInf_le _ (Finsupp.single none k)).trans ?_)
    change SlopeValuation.rval p (AddMonoidAlgebra.coeff (embed b) (Finsupp.single none k)) +
      ((((Finsupp.single (none:Option Y) k) none : Nat):Real)*SlopeValuation.weight p:Real) ≤ _
    simp [coeff_single]
  · apply le_iInf
    intro l
    apply le_iInf
    intro m
    change _ ≤ SlopeValuation.rval p (AddMonoidAlgebra.coeff (embed b) m) + (((m none:Nat):Real)*SlopeValuation.weight p:Real)
    rw [coeff_embed]
    by_cases h : m = Finsupp.single none (m none)
    · rw [if_pos h]
      exact iInf_le _ (m none)
    · rw [if_neg h]
      rw [show SlopeValuation.rval p 0 = ⊤ from by simp [SlopeValuation.rval], EReal.top_add_coe]
      exact le_top

theorem v_embed_empty [IsEmpty L] (b : Polynomial Rat) :
    SlopeValuation.v p (fun _ : L => embed (Y:=Y) b) = ⊤ := by
  simp [SlopeValuation.v]

end SlopeUnivar
noncomputable section
open scoped Topology
namespace SlopeExtendedBridge
open SlopeValuation
variable (p : Nat) [Fact p.Prime]
variable {Y L : Type*} [Finite L]

theorem v_zero_eq : v p (0 : R Y L) = ⊤ :=
  (v_top_iff p _).2 rfl

theorem v_power_lower (a : R Y L) (k : Nat) (hk : 0 < k) :
    ((k:Real):EReal) * v p a ≤ v p (a^k) := by
  by_cases ht : v p a = ⊤
  · have hz := (v_top_iff p a).1 ht
    rw [hz, zero_pow (Nat.ne_of_gt hk), v_zero_eq p]
    exact le_top
  · have h := EReal.coe_toReal ht (v_ne_bot p a)
    have lower := v_pow p a (v p a).toReal h.le k
    rw [← h, ← EReal.coe_mul]
    exact lower

theorem v_scalar_exact (q : Rat) (hq : q ≠ 0) (a : R Y L) :
    v p (algebraMap Rat (R Y L) q * a) =
      v p a + (((padicValRat p q : Int):Real):EReal) := by
  have heq : algebraMap Rat (R Y L) q * a = (fun l : L => MvPolynomial.C q * a l) := by
    funext l
    simp only [Pi.mul_apply, Pi.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [heq]
  exact v_scalar p a q hq

noncomputable def constPoly (b : Polynomial Rat) : R Y L :=
  fun _ => Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (R := Rat) (none : Option Y)) b

lemma constPoly_pow (b : Polynomial Rat) (k : Nat) :
    (constPoly (Y:=Y) (L:=L) b)^k = constPoly (b^k) := by
  funext l
  change (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option Y)) b)^k =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option Y)) (b^k)
  exact (map_pow (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option Y))) b k).symm

theorem constPoly_power (pv : Polynomial Rat → EReal)
    (hcorr : Nonempty L → ∀ b : Polynomial Rat, b ≠ 0 →
      v p (constPoly (Y:=Y) (L:=L) b) = pv b)
    (hpv : ∀ b : Polynomial Rat, b ≠ 0 → ∀ k : Nat, 0 < k →
      pv (b^k) = ((k:Real):EReal) * pv b)
    (b : Polynomial Rat) (hb : b ≠ 0) (k : Nat) (hk : 0 < k) :
    v p ((constPoly (Y:=Y) (L:=L) b)^k) =
       ((k:Real):EReal) * v p (constPoly (Y:=Y) (L:=L) b) := by
  by_cases hL : Nonempty L
  · rw [constPoly_pow, hcorr hL _ (pow_ne_zero _ hb), hcorr hL _ hb, hpv b hb k hk]
  · haveI : IsEmpty L := not_nonempty_iff.mp hL
    have hz : constPoly (Y:=Y) (L:=L) b = 0 := by funext l; exact isEmptyElim l
    rw [hz, zero_pow (Nat.ne_of_gt hk), v_zero_eq p,
      EReal.mul_top_of_pos (by exact_mod_cast hk)]

theorem slope_lower (a : R Y L) (d : Nat) (hd : 0 < d) :
    SlopeExp.bound p (v p) a d ≤ ⨅ n : Nat, SlopeExp.normC (v p) a d (n+1) :=
  SlopeExp.slope_lower p (v p) (v_zero_eq p) (v_ne_bot p)
    (v_power_lower p) (v_scalar_exact p) a d hd

theorem asymptotic (pv : Polynomial Rat → EReal)
    (hcorr : Nonempty L → ∀ b : Polynomial Rat, b ≠ 0 →
      v p (constPoly (Y:=Y) (L:=L) b) = pv b)
    (hpv : ∀ b : Polynomial Rat, b ≠ 0 → ∀ k : Nat, 0 < k →
      pv (b^k) = ((k:Real):EReal) * pv b)
    (b : Polynomial Rat) (hb : b ≠ 0) (d : Nat) (hd : 0 < d) :
    let a : R Y L := constPoly b
    (⨅ n : Nat, SlopeExp.normC (v p) a d (n+1)) = SlopeExp.bound p (v p) a d ∧
      Filter.Tendsto (fun i : Nat => SlopeExp.normC (v p) a d (d*p^i))
        Filter.atTop (nhds (SlopeExp.bound p (v p) a d)) :=
  SlopeExp.asymptotic p (v p) (v_zero_eq p) (v_ne_bot p)
    (v_power_lower p) (v_scalar_exact p) _ (constPoly_power p pv hcorr hpv b hb) d hd
end SlopeExtendedBridge

theorem SlopeFiltration : (
∀ (p : Nat) [Fact (Nat.Prime p)] (Y L : Type*) [Finite L],
  let P := MvPolynomial (Option Y) Rat
  let R := L → P
  let W := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  letI : CommRing W :=
    Classical.choose (Classical.choose_spec EneRingOverArbitraryBase R)
  let rationalValuation (q : Rat) : EReal :=
    if q = 0 then ⊤ else ((padicValRat p q : Int) : Real)
  let weight : Real := 1 / ((p : Real) - 1)
  let weightedValuation (a : R) : EReal :=
    ⨅ l : L, ⨅ m : Option Y →₀ Nat,
      rationalValuation (AddMonoidAlgebra.coeff (a l) m) +
        (((m Option.none : Nat) : Real) * weight : Real)
  let normalizedCoeff (F : PowerSeries R) (n : Nat) : EReal :=
    weightedValuation (PowerSeries.coeff n F) / ((n : Real) : EReal)
  let slope (F : PowerSeries R) : EReal :=
    ⨅ n : Nat, normalizedCoeff F (n + 1)
  let filtration (b : Real) : Set W := {F | (b : EReal) ≤ slope F.val}
  let eulerProduct (a : Nat → R) : PowerSeries R :=
    PowerSeries.mk fun n =>
      PowerSeries.coeff n
        (Finset.prod (Finset.range n) (fun i =>
          (1 - PowerSeries.C (R := R) (a i) * PowerSeries.X (R := R) ^ (i + 1) : PowerSeries R)))
  let monomialExp (a : R) (d : Nat) : PowerSeries R :=
    PowerSeries.subst (S := R)
      (PowerSeries.C (R := R) a * PowerSeries.X (R := R) ^ d : PowerSeries R) (PowerSeries.exp R)
  let expBound (a : R) (d : Nat) : EReal :=
    (weightedValuation a - (weight : EReal)) / ((d : Real) : EReal)
  let threshold : Real := 1 / (p : Real)
  (∀ (b : Real) (F G : W), F ∈ filtration b → G ∈ filtration b →
    (b : EReal) ≤ slope (F.val * G.val)) ∧
  (∀ (b : Real) (F : W), F ∈ filtration b →
    (b : EReal) ≤ slope (PowerSeries.invOfUnit F.val 1)) ∧
  (∀ (b : Real) (a : Nat → R),
    (b : EReal) ≤ slope (eulerProduct a) ↔
      ∀ i : Nat, (((i + 1 : Nat) : Real) * b : Real) ≤ weightedValuation (a i)) ∧
  (∀ (b c : Real) (F G : W), F ∈ filtration b → G ∈ filtration c →
    F * G ∈ filtration (b + c)) ∧
  (∀ (b : Real) (F : W) (n : Nat) (hn : 0 < n), F ∈ filtration b →
    ((b / (n : Real) : Real) : EReal) ≤
      slope (PowerSeries.expand n (Nat.ne_of_gt hn) F.val)) ∧
  (∃ (F₀ : Subring W) (J : Ideal F₀),
    (∀ F : W, F ∈ F₀ ↔ F ∈ filtration 0) ∧
    (∀ F : F₀, F ∈ J ↔ F.val ∈ filtration threshold) ∧
    (∀ F G : F₀, Ideal.Quotient.mk J F = Ideal.Quotient.mk J G ↔
      (threshold : EReal) ≤
        slope (F.val.val * PowerSeries.invOfUnit G.val.val 1))) ∧
  (∀ (a : R) (d : Nat), 0 < d →
    expBound a d ≤ slope (monomialExp a d)) ∧
  (∀ (b : Polynomial Rat) (d : Nat), b ≠ 0 → 0 < d →
    let a : R := fun _ => Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (R := Rat) (Option.none : Option Y)) b
    slope (monomialExp a d) = expBound a d ∧
    Filter.Tendsto (fun i : Nat => normalizedCoeff (monomialExp a d) (d * p ^ i))
      Filter.atTop (nhds (expBound a d)))
) :=
(by
  classical
  intro p hp Y L finL
  let R := SlopeValuation.R Y L
  let V := SlopeValuation.v (Y:=Y) (L:=L) p
  let A : SlopeOrdinary.Bounds V :=
    ⟨SlopeValuation.v_zero p, SlopeValuation.v_one p,
     fun a x h => by change (x:EReal) ≤ SlopeValuation.v p (-a); rw [SlopeValuation.v_neg]; exact h,
     SlopeValuation.v_add p,SlopeValuation.v_mul p⟩
  have hProd (b : Real) (F G : PowerSeries R) (hF : PowerSeries.constantCoeff F=1)
      (hG : PowerSeries.constantCoeff G=1) (hf : SlopeStar.Good V b F)
      (hg : SlopeStar.Good V b G) : SlopeStar.Good V b (F*G) :=
    SlopeOrdinary.good_mul A hF hG hf hg
  have hInv (b : Real) (F : PowerSeries R) (hF : PowerSeries.constantCoeff F=1)
      (hf : SlopeStar.Good V b F) :
      SlopeStar.Good V b (PowerSeries.invOfUnit F 1) :=
    SlopeOrdinary.good_inv A hF hf
  have hStar (x y : Real) (F G : SlopeStar.W R) (hF : SlopeStar.Good V x F.val)
      (hG : SlopeStar.Good V y G.val) :
      letI := SlopeStar.eneRing R
      SlopeStar.Good V (x+y) (F*G).val :=
    SlopeStar.star_good V A.zero A.one (fun x a => A.neg a x)
       (fun x y a b => A.mul a b x y) hProd
       (fun b F hf => (SlopeOrdinary.good_eCoord A F.property).mp hf) x y F G hF hG
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b F G hF hG
    exact (SlopeOrdinary.slope_iff b _).mpr (hProd b F.val G.val F.property G.property
      ((SlopeOrdinary.slope_iff b F.val).mp hF) ((SlopeOrdinary.slope_iff b G.val).mp hG))
  · intro b F hF
    exact (SlopeOrdinary.slope_iff b _).mpr (hInv b F.val F.property ((SlopeOrdinary.slope_iff b F.val).mp hF))
  · intro b a
    exact (SlopeOrdinary.slope_iff b _).trans (SlopeOrdinary.good_euler A b a)
  · intro b c F G hF hG
    exact (SlopeOrdinary.slope_iff (b+c) _).mpr (hStar b c F G
      ((SlopeOrdinary.slope_iff b F.val).mp hF) ((SlopeOrdinary.slope_iff c G.val).mp hG))
  · intro b F n hn hF
    exact (SlopeOrdinary.slope_iff _ _).mpr
      (SlopeOrdinary.good_expand A ((SlopeOrdinary.slope_iff b F.val).mp hF) n hn)
  · obtain ⟨F0,J,h0,hJ,hQ⟩ := SlopeStar.ideal_good V A.zero A.one
      (fun x a => A.neg a x) hProd hInv hStar (1/(p:Real))
    refine ⟨F0,J,?_,?_,?_⟩
    · intro F; exact (h0 F).trans (SlopeOrdinary.slope_iff 0 F.val).symm
    · intro F; exact (hJ F).trans (SlopeOrdinary.slope_iff _ F.val.val).symm
    · intro F G; exact (hQ F G).trans (SlopeOrdinary.slope_iff _ _).symm
  · intro a d hd
    exact SlopeExtendedBridge.slope_lower p a d hd
  · intro b d hb hd
    exact SlopeExtendedBridge.asymptotic (Y:=Y) (L:=L) p (SlopeGaussBridge.pv p)
      (fun hL b hb => by
        letI := hL
        exact SlopeUnivar.v_embed (Y:=Y) (L:=L) p b)
      (fun b hb k hk => SlopeGaussBridge.pv_pow_eq p (SlopeGauss.abv p) (SlopeGauss.c p)
        (SlopeGauss.c_pos p) (SlopeGauss.coeff_exp p) (SlopeGauss.abv_nonarch p) b hb k)
      b hb d hd)
