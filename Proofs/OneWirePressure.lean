import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Proofs.TapsAndProfiles

set_option maxHeartbeats 2000000

noncomputable section
open PowerSeries Filter
open scoped BigOperators Topology
set_option maxHeartbeats 2000000
/- Original §6.3 equation (6.3) paper.tex 1980–1995. Actual diagonal generating series and finite truncation of the weighted sums give the source exponential rate, using fixed cutoff M then M→∞ instead of differentiating an infinite mean. Verified TapPressure.count_subexp from TapsAndProfiles supplies the vanishing count correction. Direct inverse recurrence computes ghosts without adding undeclared project dependency. Author-cited OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64; consulted actual Price/Movement.lean via_wire/move_leg_left blob 7982d21b9c5d3a14d17ac613a61b0957db43401b for typed diagonal; Price/Sum.lean exists_term_real blob 79ba1a013461946ce0d7d03dd96eb075600ef01d for finite term selection; Price/Defs.lean soft blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc for distinct zero width; Main.lean blob 647e16bc70d89ee5466093b564b7050b7d869db9 for independent scalar adapter decomposition. None imported as proof or assumed. -/
namespace OWDimension
open PowerSeries Finset
open scoped BigOperators

def Degrees (N j : Nat) := {d : Fin N → Fin (j+1) // ∑ h, (d h).val=j}
instance (N j : Nat) : Fintype (Degrees N j) := by unfold Degrees; exact Fintype.ofFinite _
def dimension (N j : Nat) := Fintype.card (Degrees N j)
def entry (N r s : Nat) (d : Degrees N r) (e : Degrees N s) : Int := ∏ h, coeff (d.val h).val (X^(e.val h).val)
def geometricSeries : PowerSeries Int := invOfUnit (1-X) 1
theorem geometric_eq : geometricSeries = (mk 1 : PowerSeries Int) := by
  have h : (1-X : PowerSeries Int)*geometricSeries=1 := mul_invOfUnit _ _ (by simp)
  calc
    geometricSeries = (1 : PowerSeries Int)*geometricSeries := (one_mul _).symm
    _ = ((mk 1 : PowerSeries Int)*(1-X))*geometricSeries := by rw [mk_one_mul_one_sub_eq_one]
    _ = (mk 1 : PowerSeries Int) := by rw [mul_assoc,h,mul_one]
theorem geometric_coeff (j : Nat) : coeff j geometricSeries = 1 := by rw [geometric_eq]; simp

def antidiagEquiv (N j : Nat) : Degrees N j ≃ ↥(finsuppAntidiag (univ : Finset (Fin N)) j) where
  toFun d := ⟨Finsupp.equivFunOnFinite.symm fun h => (d.val h).val, by
    rw [mem_finsuppAntidiag]
    exact ⟨d.property,subset_univ _⟩⟩
  invFun d := ⟨fun h => ⟨d.val h, Nat.lt_succ_of_le (by
    have he := (mem_finsuppAntidiag.mp d.property).1
    exact (Finset.single_le_sum (f:=fun h=>d.val h) (fun _ _ => Nat.zero_le _) (mem_univ h)).trans_eq he)⟩,
    (mem_finsuppAntidiag.mp d.property).1⟩
  left_inv d := by
    apply Subtype.ext
    funext h
    apply Fin.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    ext h
    rfl

theorem dimension_eq (N j : Nat) : (dimension N j : Int) = coeff j (geometricSeries^N) := by
  rw [←show (∏ h : Fin N, geometricSeries) = geometricSeries^N by simp, coeff_prod]
  simp_rw [geometric_coeff,prod_const_one,sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Fintype.card_congr (antidiagEquiv N j)).trans (Fintype.card_coe _)
theorem dimension_choose (N j : Nat) (hN : 0<N) : dimension N j = (N-1+j).choose (N-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h := dimension_eq (n+1) j
  rw [geometric_eq,mk_one_pow_eq_mk_choose_add] at h
  simp only [coeff_mk,Nat.add_sub_cancel] at h ⊢
  exact_mod_cast h

theorem dimension_pos (N j : Nat) (hN : 0<N) : 0<dimension N j := by
  unfold dimension
  let h₀ : Fin N := ⟨0,hN⟩
  apply Fintype.card_pos_iff.mpr
  classical
  refine ⟨⟨fun h=> if h=h₀ then ⟨j,Nat.lt_succ_self _⟩ else 0,?_⟩⟩
  simp only [apply_ite Fin.val,Fin.val_zero]
  simp

theorem entry_diag (N j : Nat) (d e : Degrees N j) : entry N j j d e = @ite _ (d=e) (Classical.propDecidable _) 1 0 := by
  classical
  unfold entry
  simp only [coeff_X_pow]
  by_cases h : d=e
  · subst e; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin N, (d.val i).val ≠ (e.val i).val := by
      by_contra! hn
      apply h
      apply Subtype.ext
      funext i
      exact Fin.ext (hn i)
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)




end OWDimension


namespace OWWeights
abbrev Degrees (N j : Nat) :=
  {d : Fin N → Fin (j+1) // ∑ h, (d h).val = j}
local instance (N j : Nat) : Fintype (Degrees N j) := Fintype.ofFinite _
def dimension (N j : Nat) := Fintype.card (Degrees N j)
def total {N M : Nat} (d : Fin N → Fin (M+1)) : Nat := ∑ h, (d h).val
def series (q : ℝ) (M : Nat) : ℝ := ∑ d : Fin (M+1), q^d.val
lemma total_le {N M : Nat} (d : Fin N → Fin (M+1)) : total d ≤ M*N := by
  unfold total
  calc
    _ ≤ ∑ h : Fin N, M := Finset.sum_le_sum (fun h _ => Nat.le_of_lt_succ (d h).isLt)
    _ = _ := by simp [Nat.mul_comm]
lemma tuple_sum (q : ℝ) (M N : Nat) :
    (series q M)^N = ∑ d : Fin N → Fin (M+1), q^(total d) := by
  calc
    _ = ∏ _h : Fin N, ∑ d : Fin (M+1), q^d.val := by simp [series]
    _ = ∑ d : Fin N → Fin (M+1), ∏ h : Fin N, q^(d h).val :=
      Fintype.prod_sum (fun (_ : Fin N) (d : Fin (M+1)) => q^d.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.prod_pow_eq_pow_sum _ _ _
lemma upper (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (N j : Nat) :
    (dimension N j : ℝ)*q^j ≤ (1/(1-q))^N := by
  classical
  let s := Finset.univ.filter (fun d : Fin N → Fin (j+1) => total d = j)
  let e : Degrees N j ≃ ↥s :=
    { toFun := fun d => ⟨d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩⟩
      invFun := fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : dimension N j = s.card := by
    unfold dimension
    rw [← Fintype.card_coe s]
    exact Fintype.card_congr e
  calc
    _ = ∑ d ∈ s, q^(total d) := by
      rw [hc]
      have he : ∀ d ∈ s, q^(total d) = q^j :=
        fun d hd => congrArg (fun n : Nat => q^n) (Finset.mem_filter.mp hd).2
      rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ d : Fin N → Fin (j+1), q^(total d) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => pow_nonneg hq.le _)
    _ = (series q j)^N := (tuple_sum q j N).symm
    _ ≤ _ := by
      have h : series q j ≤ 1/(1-q) := by
        unfold series
        rw [Fin.sum_univ_eq_sum_range]
        simpa [Nat.Ico_zero_eq_range] using (geom_sum_Ico_le_of_lt_one (m := 0) (n := j+1) hq.le hq1)
      exact pow_le_pow_left₀ (by unfold series; exact Finset.sum_nonneg (fun _ _ => pow_nonneg hq.le _)) h _

lemma fiber_card (N M j : Nat) :
    (Finset.univ.filter (fun d : Fin N → Fin (M+1) => total d = j)).card ≤ dimension N j := by
  classical
  let s := Finset.univ.filter (fun d : Fin N → Fin (M+1) => total d = j)
  let inj (d : ↥s) : Degrees N j :=
    ⟨fun h => ⟨(d.val h).val, Nat.lt_succ_of_le (by
      have hv : total d.val = j := (Finset.mem_filter.mp d.property).2
      rw [← hv]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (d.val i).val) (Finset.mem_univ h))⟩,
      (Finset.mem_filter.mp d.property).2⟩
  have hi : Function.Injective inj := by
    intro a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun d : Degrees N j => (d.val i).val) h
  have hh := Fintype.card_le_of_injective inj hi
  rw [Fintype.card_coe] at hh
  exact hh

lemma lower (q : ℝ) (hq : 0 < q) (N M : Nat) :
    ∃ j ≤ M*N, (series q M)^N ≤ ((M*N+1:Nat):ℝ)*(dimension N j:ℝ)*q^j := by
  classical
  let f (d : Fin N → Fin (M+1)) := q^(total d)
  let s := Finset.range (M*N+1)
  have hs : s.Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  have hmaps : ∀ d ∈ (Finset.univ : Finset (Fin N → Fin (M+1))), total d ∈ s := by
    intro d _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (total_le d))
  have hsum : (series q M)^N ≤ ∑ j ∈ s, (dimension N j:ℝ)*q^j := by
    rw [tuple_sum]
    change ∑ d, f d ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
    apply Finset.sum_le_sum
    intro j hj
    have he : ∀ d ∈ (Finset.univ.filter (fun d : Fin N → Fin (M+1) => total d = j)), f d = q^j :=
      fun d hd => congrArg (fun n : Nat => q^n) (Finset.mem_filter.mp hd).2
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card N M j) (pow_nonneg hq.le _)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun j => (dimension N j:ℝ)*q^j) hs
  refine ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),?_⟩
  calc
    _ ≤ ∑ i ∈ s, (dimension N i:ℝ)*q^i := hsum
    _ ≤ ∑ _i ∈ s, (dimension N j:ℝ)*q^j := Finset.sum_le_sum hmax
    _ = _ := by simp [s,nsmul_eq_mul,mul_assoc]




end OWWeights


namespace OWPressure
open Filter
open scoped Topology BigOperators
abbrev Degrees (N j : Nat) := {d : Fin N → Fin (j+1) // ∑ h, (d h).val = j}
def dimension (N j : Nat) : Nat := @Fintype.card (Degrees N j) (Fintype.ofFinite _)
theorem dimension_pos (N j : Nat) (hN : 0<N) : 0 < dimension N j := by
  let z : Fin N := ⟨0,hN⟩
  let d : Fin N → Fin (j+1) := fun i => if i=z then ⟨j,by omega⟩ else 0
  have hsum : ∑ i, (d i).val = j := by
    rw [Finset.sum_eq_single z]
    · simp [d]
    · intro b hb hne; simp [d,hne]
    · simp
  letI : Nonempty (Degrees N j) := ⟨⟨d,hsum⟩⟩
  unfold dimension
  exact @Fintype.card_pos (Degrees N j) (Fintype.ofFinite _) _

def admissible (copies degree : Nat → Nat) : Prop :=
  (∀ i, 0 < copies i) ∧ StrictMono copies ∧ ∃ C : Nat, ∀ i, degree i ≤ C*copies i
def rate (d : Nat → Nat → Nat) (L a : Real) (N j : Nat) : Real :=
  (L * Real.log (d N j : Real) + (-a) * (j:Real))/(N:Real)
def F (d : Nat → Nat → Nat) (L a : Real) : EReal :=
  ⨆ copies : Nat → Nat, ⨆ degree : Nat → Nat, ⨆ _ : admissible copies degree,
    limsup (fun i => (rate d L a (copies i) (degree i) : EReal)) atTop
def q (L a : Real) : Real := Real.exp (-a/L)
def geom (q : Real) (M : Nat) : Real := ∑ j ∈ Finset.range (M+1), q^j
theorem qpos (L a : Real) : 0 < q L a := Real.exp_pos _
theorem qlt (L a : Real) (hL : 0<L) (ha : 0<a) : q L a < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hL)
theorem geom_pos (q : Real) (hq : 0<q) (M : Nat) : 0 < geom q M := by
  unfold geom
  apply Finset.sum_pos' (fun j hj => pow_nonneg hq.le _)
  exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

theorem rateLog (d : Nat → Nat → Nat) (L a : Real) (hL : 0<L) (N j : Nat)
    (hd : 0 < d N j) :
    rate d L a N j = L * Real.log ((d N j : Real) * q L a ^ j) / (N:Real) := by
  unfold rate
  have hq := qpos L a
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hq.ne'), Real.log_pow]
  unfold q
  rw [Real.log_exp]
  congr 1
  field_simp

theorem upper (d : Nat → Nat → Nat) (L a : Real) (hL:0<L) (ha:0<a)
    (hd : ∀ N j, 0<N → 0<d N j)
    (hweight : ∀ N j, 0<N → (d N j : Real)*q L a^j ≤ ((1-q L a)⁻¹)^N) :
    F d L a ≤ ((-L*Real.log (1-q L a):Real):EReal) := by
  have hq := qpos L a
  have hq1 := qlt L a hL ha
  unfold F
  refine iSup_le fun copies => iSup_le fun degree => iSup_le fun had => ?_
  have h : ∀ i, (rate d L a (copies i) (degree i):EReal) ≤ ((-L*Real.log (1-q L a):Real):EReal) := by
    intro i
    have hn := had.1 i
    rw [EReal.coe_le_coe_iff,rateLog d L a hL _ _ (hd _ _ hn)]
    have hd' : 0 < (d (copies i) (degree i):Real) := by exact_mod_cast hd _ _ hn
    have hh := Real.log_le_log (show 0 < (d (copies i) (degree i):Real)*q L a^(degree i) by positivity) (hweight _ _ hn)
    rw [Real.log_pow,Real.log_inv] at hh
    apply (div_le_iff₀ (show 0 < (copies i:Real) by exact_mod_cast hn)).mpr
    calc
      L * Real.log ((d (copies i) (degree i):Real)*q L a^(degree i)) ≤ L*((copies i:Real)*(-Real.log (1-q L a))) := mul_le_mul_of_nonneg_left hh hL.le
      _ = _ := by ring
  exact (limsup_le_limsup (Eventually.of_forall h)).trans (by rw [limsup_const])

theorem lower_cutoff (d : Nat → Nat → Nat) (L a : Real) (hL:0<L) (ha:0<a)
    (hd : ∀ N j, 0<N → 0<d N j) (M : Nat)
    (hweight : ∀ N, 0<N → ∃ j ≤ M*N,
      (geom (q L a) M)^N ≤ (M*N+1:Nat)*(d N j:Real)*q L a^j) :
    ((L * Real.log (geom (q L a) M):Real):EReal) ≤ F d L a := by
  have hq := qpos L a
  let n : Nat → Nat := fun i => i+1
  have hn : ∀ i, 0<n i := fun i => by dsimp [n]; omega
  have hmono : StrictMono n := fun i j h => by dsimp [n]; omega
  choose j hj hJ using fun i => hweight (n i) (hn i)
  have had : admissible n j := ⟨hn,hmono,⟨M,hj⟩⟩
  let g : Nat → Real := fun i => L * Real.log (geom (q L a) M) - L * (Real.log ((M*n i+1:Nat):Real)/(n i:Real))
  have hg : Tendsto g atTop (𝓝 (L*Real.log (geom (q L a) M))) := by
    have hs := TapPressure.count_subexp n (fun i => M*n i+1) hn hmono M 1 (fun i => by simp)
    simpa [g] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hs : Tendsto (fun i => L*(Real.log ((M*n i+1:Nat):Real)/(n i:Real))) atTop (𝓝 (L*0)))
  have hbound : ∀ i, (g i:EReal) ≤ (rate d L a (n i) (j i):EReal) := by
    intro i
    rw [EReal.coe_le_coe_iff,rateLog d L a hL _ _ (hd _ _ (hn i))]
    have hp : 0 < (geom (q L a) M)^n i := pow_pos (geom_pos _ hq _) _
    have hd' : 0 < (d (n i) (j i):Real) := by exact_mod_cast hd _ _ (hn i)
    have hc : 0 < ((M*n i+1:Nat):Real) := by positivity
    have hh := Real.log_le_log hp (hJ i)
    rw [Real.log_pow, mul_assoc, Real.log_mul hc.ne' (mul_ne_zero hd'.ne' (pow_ne_zero _ hq.ne'))] at hh
    have hN : 0 < (n i:Real) := by exact_mod_cast hn i
    unfold g
    apply (le_div_iff₀ hN).mpr
    calc
      _ = L * ((n i:Real) * Real.log (geom (q L a) M) - Real.log ((M*n i+1:Nat):Real)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL.le
  have hlim := (continuous_coe_real_ereal.continuousAt.tendsto.comp hg).limsup_eq
  rw [← hlim]
  refine (limsup_le_limsup (Eventually.of_forall hbound)).trans ?_
  exact le_iSup_of_le n (le_iSup_of_le j (le_iSup (fun _ : admissible n j => limsup (fun i => (rate d L a (n i) (j i):EReal)) atTop) had))

theorem optimized (d : Nat → Nat → Nat) (L a : Real) (hL:0<L) (ha:0<a)
    (hd : ∀ N j, 0<N → 0<d N j)
    (hu : ∀ N j, 0<N → (d N j : Real)*q L a^j ≤ ((1-q L a)⁻¹)^N)
    (hl : ∀ M N, 0<N → ∃ j ≤ M*N,
      (geom (q L a) M)^N ≤ (M*N+1:Nat)*(d N j:Real)*q L a^j) :
    F d L a = ((-L*Real.log (1-q L a):Real):EReal) := by
  refine le_antisymm (upper d L a hL ha hd hu) ?_
  have hq := qpos L a
  have hq1 := qlt L a hL ha
  have hg : Tendsto (geom (q L a)) atTop (𝓝 ((1-q L a)⁻¹)) := by
    exact (hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hpos : 0 < (1-q L a)⁻¹ := by positivity
  have ht : Tendsto (fun M => ((L*Real.log (geom (q L a) M):Real):EReal)) atTop (𝓝 ((L*Real.log ((1-q L a)⁻¹):Real):EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.mul ((Real.continuousAt_log hpos.ne').tendsto.comp hg))
  have h := le_of_tendsto ht (Eventually.of_forall fun M => lower_cutoff d L a hL ha hd M (hl M))
  simpa [Real.log_inv,mul_neg,neg_mul] using h

theorem zero_rate (d : Nat → Nat → Nat) (a : Real) (ha : 0<a) : F d 0 a = 0 := by
  apply le_antisymm
  · unfold F
    refine iSup_le fun n => iSup_le fun j => iSup_le fun had => ?_
    refine (limsup_le_limsup (Eventually.of_forall fun i => ?_)).trans (by rw [limsup_const])
    change (rate d 0 a (n i) (j i):EReal) ≤ ((0:Real):EReal)
    rw [EReal.coe_le_coe_iff]
    unfold rate
    simp only [zero_mul,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity)) (by positivity)
  · let n : Nat → Nat := fun i => i+1
    let j : Nat → Nat := fun _ => 0
    have had : admissible n j := ⟨fun i => by dsimp [n]; omega,fun i k h => by dsimp [n]; omega,⟨0,by simp [j]⟩⟩
    have h : limsup (fun i => (rate d 0 a (n i) (j i):EReal)) atTop = 0 := by simp [rate,j,limsup_const]
    rw [← h]
    exact le_iSup_of_le n (le_iSup_of_le j (le_iSup (fun _ : admissible n j => limsup (fun i => (rate d 0 a (n i) (j i):EReal)) atTop) had))
end OWPressure

namespace OWGhost

def factor (q : Real) : PowerSeries Real := 1 - C q * X
def ghost (q : Real) (n : Nat) : Real :=
  coeff n (-X * derivative (factor q) * invOfUnit (factor q) 1)
def term (q : Real) (n : Nat) : Real := ghost q (n+1) / ((n+1 : Nat) : Real)

lemma ghost_succ (q : Real) (n : Nat) : ghost q (n+1) = q^(n+1) := by
  let V := invOfUnit (factor q) 1
  have hm : factor q * V = 1 := mul_invOfUnit _ _ (by simp [factor])
  have hc (k : Nat) : coeff k V = q^k := by
    induction k with
    | zero => simp [V, coeff_zero_eq_constantCoeff]
    | succ k ih =>
      have H := congrArg (coeff (k+1)) hm
      unfold factor at H
      rw [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_one] at H
      simp only [Nat.succ_ne_zero,ite_false] at H
      rw [ih] at H
      rw [pow_succ]
      linarith
  have hd : derivative (factor q) = -(C q) := by
    simp [factor,derivative_C_mul_X]
  unfold ghost
  rw [hd]
  change coeff (n+1) (-X * -C q * V) = _
  rw [show -X * -C q * V = C q * (X * V) by ring,coeff_C_mul,coeff_succ_X_mul,hc,pow_succ]
  ring


lemma q_bounds (a L : Real) (ha : 0 < a) (hL : 0 < L) :
    0 < Real.exp (-a / L) ∧ Real.exp (-a / L) < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) hL

lemma logarithm (a L : Real) (ha : 0 < a) (hL : 0 < L) :
    let q := Real.exp (-a/L)
    Summable (term q) ∧ -L * Real.log (1-q) = L * tsum (term q) := by
  dsimp only
  have hq := q_bounds a L ha hL
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one (show |Real.exp (-a/L)| < 1 from by rw [abs_of_pos hq.1]; exact hq.2)
  have ht : HasSum (term (Real.exp (-a/L))) (-Real.log (1 - Real.exp (-a/L))) := by
    convert hh using 1
    funext n
    simp only [term, ghost_succ, Nat.cast_add, Nat.cast_one]
  exact ⟨ht.summable, by rw [ht.tsum_eq]; ring⟩

def Degrees (N j : Nat) := {d : Fin N → Fin (j+1) //
    Finset.sum Finset.univ (fun h => (d h).val) = j}
local instance (N j : Nat) : Finite (Degrees N j) := inferInstanceAs (Finite {d : Fin N → Fin (j+1) // _})
noncomputable def dimension (N j : Nat) := @Fintype.card (Degrees N j) (Fintype.ofFinite _)
def Pressure (a L : Real) : EReal :=
    iSup (fun copies : Nat → Nat =>
      iSup (fun degree : Nat → Nat =>
        iSup (fun _ : (∀ i, 0 < copies i) ∧ StrictMono copies ∧
          (∃ C : Nat, ∀ i, degree i ≤ C * copies i) =>
          limsup
            (fun i =>
              (((L * Real.log (dimension (copies i) (degree i) : Real) +
                (-a) * (degree i : Real)) / (copies i : Real) : Real) : EReal))
            atTop)))

lemma zero_pressure (a : Real) (ha : 0 < a) (L : Real) (hL : L = 0) :
    Pressure a L = 0 := by
  subst L
  unfold Pressure
  apply le_antisymm
  · refine iSup_le fun c => iSup_le fun d => iSup_le fun h => ?_
    apply limsup_le_of_le isCobounded_le_of_bot
    filter_upwards [] with i
    rw [← EReal.coe_zero]; apply EReal.coe_le_coe
    simp only [zero_mul, zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · let c : Nat → Nat := fun i => i+1
    let d : Nat → Nat := fun _ => 0
    have h : (∀ i, 0 < c i) ∧ StrictMono c ∧ (∃ C : Nat, ∀ i, d i ≤ C*c i) :=
      ⟨by intro i; simp [c], by intro i j hij; simpa [c] using hij, ⟨0, by simp [d]⟩⟩
    refine le_trans ?_ (le_iSup_of_le c (le_iSup_of_le d (le_iSup _ h)))
    simp [d, limsup_const]



end OWGhost



theorem OneWirePressure : (
∀ (x : _root_.Real × _root_.Real) (a : _root_.Real), 0 < a →
  let A : (_root_.Real × _root_.Real) × _root_.Real := (x, -a)
  let L := _root_.Real.sqrt (A.1.1 ^ 2 + A.1.2 ^ 2)
  let Degrees (N j : _root_.Nat) :=
    {d : _root_.Fin N → _root_.Fin (j + 1) //
      _root_.Finset.sum _root_.Finset.univ (fun h => (d h).val) = j}
  letI (N j : _root_.Nat) : _root_.Fintype (Degrees N j) :=
    _root_.Fintype.ofFinite _
  let dimension (N j : _root_.Nat) := _root_.Fintype.card (Degrees N j)
  let entry (N r s : _root_.Nat) (d : Degrees N r) (e : Degrees N s) : _root_.Int :=
    _root_.Finset.prod _root_.Finset.univ (fun h =>
      _root_.PowerSeries.coeff (d.val h).val
        (_root_.PowerSeries.X (R := _root_.Int) ^ (e.val h).val))
  let geometricSeries : _root_.PowerSeries _root_.Int :=
    _root_.PowerSeries.invOfUnit (1 - _root_.PowerSeries.X) 1
  let F : _root_.EReal :=
    _root_.iSup (fun copies : _root_.Nat → _root_.Nat =>
      _root_.iSup (fun degree : _root_.Nat → _root_.Nat =>
        _root_.iSup (fun _ : (∀ i, 0 < copies i) ∧ _root_.StrictMono copies ∧
          (∃ C : _root_.Nat, ∀ i, degree i ≤ C * copies i) =>
          _root_.Filter.limsup
            (fun i =>
              (((L * _root_.Real.log (dimension (copies i) (degree i) : _root_.Real) +
                A.2 * (degree i : _root_.Real)) / (copies i : _root_.Real) : _root_.Real) :
                  _root_.EReal))
            _root_.Filter.atTop)))
  let q := _root_.Real.exp (-a / L)
  let factor : _root_.PowerSeries _root_.Real :=
    1 - _root_.PowerSeries.C q * _root_.PowerSeries.X
  let ghost (n : _root_.Nat) : _root_.Real :=
    _root_.PowerSeries.coeff n
      (-_root_.PowerSeries.X * _root_.PowerSeries.derivative factor *
        _root_.PowerSeries.invOfUnit factor 1)
  let term (n : _root_.Nat) := ghost (n + 1) / ((n + 1 : _root_.Nat) : _root_.Real)
  (∀ (N j : _root_.Nat), 0 < N →
    (dimension N j : _root_.Int) = _root_.PowerSeries.coeff j (geometricSeries ^ N) ∧
    ∀ d e : Degrees N j,
      entry N j j d e = @_root_.ite _ (d = e) (_root_.Classical.propDecidable _) 1 0) ∧
  (0 < L →
    F = ((-L * _root_.Real.log (1 - q) : _root_.Real) : _root_.EReal) ∧
    _root_.Summable term ∧
    -L * _root_.Real.log (1 - q) = L * _root_.tsum term) ∧
  (L = 0 → F = 0)
) :=
(by
  intro x a ha
  dsimp only
  refine ⟨fun N j hN => ⟨OWDimension.dimension_eq N j, OWDimension.entry_diag N j⟩,?_,?_⟩
  · intro hL
    let L := Real.sqrt (x.1^2+x.2^2)
    have hq := OWPressure.qpos L a
    have hq1 := OWPressure.qlt L a hL ha
    have hF := OWPressure.optimized OWWeights.dimension L a hL ha OWPressure.dimension_pos
      (fun N j _ => by simpa only [one_div] using OWWeights.upper (OWPressure.q L a) hq hq1 N j)
      (fun M N _ => by simpa only [OWPressure.geom,OWWeights.series,Fin.sum_univ_eq_sum_range] using
        OWWeights.lower (OWPressure.q L a) hq N M)
    exact ⟨hF,OWGhost.logarithm a L ha hL⟩
  · intro hL
    exact OWGhost.zero_pressure a ha _ hL
)
