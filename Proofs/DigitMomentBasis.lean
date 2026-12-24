import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Proofs.DigitIdempotentSummand

set_option maxHeartbeats 2000000

/- Lemma 10.2, source Sources/paper.tex lines 3446–3462 (https://hexagonmath.org/pdf/2612.02867v1#page=47), equation (10.2). Preserve the source’s chosen ring, additive encoding, prime-digit prefix separation, Vandermonde induction last digit first and exact cardinality argument. All four native helper supports independently compiled, then integrated via DMBMain and exact endpoint audit. No source amendment. No numbered Alphabeta proof supplied. Source cites OAI Lemma 6.5. Actual consulted OpenAI/math Price/Defs.lean, https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean, Git blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Finite layouts and explicit scalar separation in FlexPrice inspired finite digit organization; no OAI proof, definitions or imported supplier used. Pinned Mathlib only and previously independently checked local prerequisite DigitIdempotentSummand. -/
noncomputable section
namespace DMBEncode
open PowerSeries
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R]
local instance en : CommRing (EneDescent.W R) := DSCDTrunc.eneRing R
def T (a : R) : EneDescent.W R := ⟨EnePair.elem 1 a,EnePair.elem_const _ (by decide) _⟩
theorem rescale_elem (a x : R) (n : ℕ) : rescale a (EnePair.elem n x) = EnePair.elem n (a^n*x) := by
  have hc : rescale a (C x) = C x := by
    ext i
    cases i <;> simp [coeff_rescale,coeff_C]
  rw [EnePair.elem,map_sub,map_one,map_mul,hc,map_pow,rescale_X,mul_pow,←mul_assoc,←map_pow,←map_mul,mul_comm x]
  rfl
theorem Tcoord (a : R) : EneEuler.eCoord (T a).val = EnePair.single 0 a := by
  change EneEuler.eCoord (EneEuler.factor 0 a) = _
  rw [EneEuler.eCoord_factor]
  rfl
theorem pairT (a : R) (b : ℕ → R) (i j : ℕ) :
    EnePair.pair (EnePair.single 0 a) b (i,j) = if i=0 then EnePair.elem (j+1) (a^(j+1)*b j) else 1 := by
  by_cases hi : i=0
  · subst i
    simp [EnePair.pair,EnePair.single]
  · have hg : 0 < Nat.gcd (i+1) (j+1) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd : 0 < (j+1)/Nat.gcd (i+1) (j+1) := Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg
    simp [EnePair.pair,EnePair.single,hi,zero_pow hd.ne',EnePair.elem]
theorem partialT (a : R) (b : ℕ → R) (n : ℕ) :
    EnePair.partialProd (EnePair.single 0 a) b n = rescale a (EnePair.eulerPartial b n) := by
  classical
  cases n with
  | zero => simp [EnePair.partialProd,EnePair.eulerPartial]
  | succ n =>
    unfold EnePair.partialProd EnePair.eulerPartial
    change (∏ ij ∈ Finset.range (n+1) ×ˢ Finset.range (n+1), _) = _
    rw [Finset.prod_product, map_prod]
    rw [Finset.prod_eq_single 0]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [pairT,if_pos rfl,rescale_elem]
    · intro i hi hne
      apply Finset.prod_eq_one
      intro j hj
      simp [pairT, hne]
    · simp
theorem dilation (a : R) (F : EneDescent.W R) : (T a * F).val = rescale a F.val := by
  rw [DSCDTrunc.chosen_mul]
  ext n
  change coeff n (EnePair.prod (EneEuler.eCoord (T a).val) (EneEuler.eCoord F.val)) = _
  rw [Tcoord,EnePair.prod_prefix _ _ n n le_rfl,partialT]
  rw [coeff_rescale,coeff_rescale]
  rw [EneEuler.eCoord_euler _ F.property]
  rfl
theorem nsmul_val (F : EneDescent.W R) (n : ℕ) : (n • F).val = F.val^n := by
  induction n with
  | zero => rw [zero_nsmul,pow_zero]; exact DSCDTrunc.chosen_zero
  | succ n ih => rw [succ_nsmul,DSCDTrunc.chosen_add,ih,pow_succ,mul_comm]
theorem sum_val {ι : Type} (s : Finset ι) (f : ι → EneDescent.W R) :
    (∑ j ∈ s,f j).val = ∏ j ∈ s,(f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.prod_empty]; exact DSCDTrunc.chosen_zero
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,DSCDTrunc.chosen_add,ih]
section Prime
variable (q : ℕ) (hq : q.Prime) [Fact q.Prime]
variable (k : Type) [Field k] [Algebra (ZMod q) k] [FiniteDimensional (ZMod q) k]
def E : EneDescent.W k := DISRing.E q hq k
abbrev H (e : ℕ) := DISRing.H q hq k e
def ringH (e : ℕ) : CommRing (H q hq k e) := (Classical.choose (DigitIdempotentSummand q hq) k e).val
local instance hRing (e : ℕ) : CommRing (H q hq k e) := ringH q hq k e
def project (e : ℕ) : EneDescent.W k →+* H q hq k e :=
    Classical.choose ((Classical.choose (DigitIdempotentSummand q hq) k e).property).2
theorem proj_eq (e : ℕ) (F : EneDescent.W k) :
    (project q hq k e F).val = trunc (q^e) (E q hq k * F).val :=
    (Classical.choose_spec ((Classical.choose (DigitIdempotentSummand q hq) k e).property).2).1 F
theorem proj_congr (e : ℕ) (F G : EneDescent.W k)
    (hh : trunc (q^e) F.val = trunc (q^e) G.val) : project q hq k e F=project q hq k e G :=
    (Classical.choose_spec ((Classical.choose (DigitIdempotentSummand q hq) k e).property).2).2 F G hh
def D (a : k) : EneDescent.W k := T a * E q hq k
theorem Dfixed (a : k) : E q hq k * D q hq k a = D q hq k a := by
  unfold D E
  rw [mul_left_comm,DISRing.idem q hq]
theorem Dtrunc (e : ℕ) (a : k) : trunc (q^e) ((q^e) • D q hq k a).val = trunc (q^e) (0:EneDescent.W k).val := by
  have hchar : CharP k q := charP_of_injective_algebraMap (algebraMap (ZMod q) k).injective q
  letI : CharP k q := hchar
  rw [nsmul_val, DSCDTrunc.chosen_zero]
  apply (DSCDTrunc.trunc_raw_iff _ _ _).2
  intro i hi
  rw [←PowerSeries.map_iterateFrobenius_expand q hq.ne_zero _ e]
  rw [PowerSeries.coeff_map]
  by_cases hzero : i=0
  · subst i
    simp [coeff_zero_eq_constantCoeff,(D q hq k a).property]
  · have hnd : ¬ q^e ∣ i := by exact fun hh => (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hh)
    simp [PowerSeries.coeff_expand,hnd,hzero]
theorem Dproject_nsmul_zero (e : ℕ) (a : k) : (q^e) • (project q hq k e (D q hq k a))=0 := by
  rw [←map_nsmul,proj_congr q hq k e _ 0 (Dtrunc q hq k e a),map_zero]
def cyclic (e : ℕ) (a : k) : ZMod (q^e) →+ H q hq k e :=
    ZMod.lift (q^e) ⟨{toFun := fun z => z • project q hq k e (D q hq k a),
                      map_zero' := zero_zsmul _,
                      map_add' := fun x y => add_zsmul _ _ _}, by
                        change ((q^e : ℕ) : ℤ) • project q hq k e (D q hq k a) = 0
                        rw [natCast_zsmul]; exact Dproject_nsmul_zero q hq k e a⟩
theorem cyclic_val (e : ℕ) (a : k) (u : ZMod (q^e)) :
    cyclic q hq k e a u = u.val • project q hq k e (D q hq k a) := by
  have he : ((u.val : ℤ) : ZMod (q^e)) = u := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  conv_lhs => rw [←he]
  unfold cyclic
  rw [ZMod.lift_coe]
  simp
def encode (e r : ℕ) (b : Fin r → k) : (Fin r → ZMod (q^e)) →+ H q hq k e :=
  { toFun := fun a => ∑ j,cyclic q hq k e (b j) (a j)
    map_zero' := by simp
    map_add' := by intros; simp [Finset.sum_add_distrib] }
theorem encode_val (e r : ℕ) (b : Fin r → k) (a : Fin r → ZMod (q^e)) :
    (encode q hq k e r b a).val = trunc (q^e) (∏ j, rescale (b j) ((E q hq k).val ^ (a j).val)) := by
  classical
  let F : Fin r → EneDescent.W k := fun j => (a j).val • D q hq k (b j)
  have hfix : E q hq k * ∑ j,F j = ∑ j,F j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change E q hq k * ((a j).val • D q hq k (b j)) = ((a j).val • D q hq k (b j))
    rw [nsmul_eq_mul,mul_left_comm,Dfixed]
  change (∑ j,cyclic q hq k e (b j) (a j)).val = _
  simp only [cyclic_val,←map_nsmul]
  change (∑ j,project q hq k e (F j)).val = _
  rw [←map_sum,proj_eq,hfix,sum_val]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  change ((a j).val • D q hq k (b j)).val = _
  rw [nsmul_val,D,dilation,map_pow]
end Prime
end DMBEncode



noncomputable section
open PowerSeries Finset
namespace DMBTri
variable {k : Type} [Field k]
def lead (N : Nat) (F : PowerSeries k) : Prop :=
  constantCoeff F = 1 ∧ ∀ n, 0 < n → n < N → coeff n F = 0

lemma coeff_mul_low {N : Nat} (F G : PowerSeries k)
    (hG : lead N G) {n : Nat} (hn : n < N) : coeff n (F*G) = coeff n F := by
  rw [coeff_mul,Finset.sum_eq_single (n,0)]
  · simp [coeff_zero_eq_constantCoeff,hG.1]
  · rintro ⟨a,b⟩ hab hne
    have hh := Finset.mem_antidiagonal.mp hab
    have hb : 0 < b := by
      by_contra! hb
      have : b = 0 := by omega
      subst b
      apply hne; congr
    rw [hG.2 b hb (by omega),mul_zero]
  · simp

lemma coeff_mul_top {N : Nat} (F G : PowerSeries k)
    (hN : 0<N) (hF : constantCoeff F = 1) (hG : lead N G) :
    coeff N (F*G) = coeff N F + coeff N G := by
  classical
  rw [coeff_mul]
  let s : Finset (Nat×Nat) := {(N,0),(0,N)}
  have hs : s ⊆ Finset.antidiagonal N := by
    intro x hx
    simp [s] at hx
    rcases hx with rfl|rfl <;> simp
  rw [← Finset.sum_subset hs]
  · have hne : (N,0) ≠ (0,N) := by simp [Nat.ne_of_gt hN]
    simp [s,hne,coeff_zero_eq_constantCoeff,hF,hG.1]
  · rintro ⟨a,b⟩ hab hne
    have hh := Finset.mem_antidiagonal.mp hab
    have hb : 0<b := by
      by_contra! hh'
      have hb : b=0 := by omega
      subst b
      apply hne
      have : a=N := by omega
      simp [s,this]
    have hbN : b<N := by
      by_contra! hh'
      have : b=N := by omega
      subst b
      have : a=0 := by omega
      apply hne; simp [s,this]
    rw [hG.2 b hb hbN,mul_zero]

lemma lead_mul {N : Nat} (F G : PowerSeries k) (hF : lead N F) (hG : lead N G) : lead N (F*G) := by
  refine ⟨by simp [hF.1,hG.1],?_⟩
  intro n hn hnN
  rw [coeff_mul_low F G hG hnN,hF.2 n hn hnN]

lemma prod_lead {ι : Type*} (N : Nat) (s : Finset ι) (F : ι → PowerSeries k)
    (h : ∀ j ∈ s, lead N (F j)) : lead N (∏ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [prod_empty,lead,map_one,true_and]
      intro n hn hnN
      simp [coeff_one, Nat.ne_of_gt hn]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact lead_mul _ _ (h j (by simp)) (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

lemma prod_top {ι : Type*} (N : Nat) (hN : 0<N) (s : Finset ι) (F : ι → PowerSeries k)
    (h : ∀ j ∈ s, lead N (F j)) : coeff N (∏ j ∈ s, F j) = ∑ j ∈ s, coeff N (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, Nat.ne_of_gt hN]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,coeff_mul_top _ _ hN (h j (by simp)).1
        (prod_lead N s F (fun a ha => h a (Finset.mem_insert_of_mem ha))),ih (fun a ha => h a (Finset.mem_insert_of_mem ha))]

variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime] [Algebra (ZMod q) k]
variable [CharP k q]

def E : PowerSeries k := (DISRing.E q hq k).val
lemma Econst : constantCoeff (E q hq (k:=k)) = 1 := (DISRing.E q hq k).property
lemma Ecoeff : coeff 1 (E q hq (k:=k)) = -1 := by
  have hh := DISPower.coeffE q hq
  have hp : (DISPower.E q hq).val = (DSCDProjector.chosenD q hq).val := by
    simp [DISPower.E,EneDescent.mapW]
  change coeff 1 (PowerSeries.map (algebraMap (ZMod q) k) (DSCDProjector.chosenD q hq).val) = _
  rw [coeff_map,← hp,hh,map_neg,map_one]

def block (b : k) (i d : Nat) := PowerSeries.rescale b ((E q hq (k:=k))^(q^i*d))
lemma block_lead (b : k) (i d : Nat) : lead (q^i) (block q hq b i d) := by
  have hn : q^i ≠ 0 := pow_ne_zero _ hq.ne_zero
  have he := PowerSeries.map_iterateFrobenius_expand q hq.ne_zero (E q hq (k:=k)^d) i
  refine ⟨?_,?_⟩
  · unfold block
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,map_pow,Econst,one_pow]
  · intro n hn' hlt
    unfold block
    rw [mul_comm,pow_mul,← he,coeff_rescale,coeff_map,coeff_expand_of_not_dvd]
    · simp
    · intro hd
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hn' hd)

lemma block_top (b : k) (i d : Nat) :
    coeff (q^i) (block q hq b i d) = -((d:k)*b)^(q^i) := by
  have he := PowerSeries.map_iterateFrobenius_expand q hq.ne_zero (E q hq (k:=k)^d) i
  unfold block
  rw [mul_comm,pow_mul,← he,coeff_rescale,coeff_map]
  have hc := coeff_expand_mul (q^i) (pow_ne_zero i hq.ne_zero) (E q hq (k:=k)^d) 1
  rw [mul_one] at hc
  rw [hc,coeff_one_pow,Ecoeff,Econst,one_pow,mul_one,mul_neg,mul_one,map_neg,iterateFrobenius_def,mul_pow]
  ring

def prefCode {ι : Type*} [Fintype ι] (b : ι→k) (a : ι→Nat) (i : Nat) :=
  ∏ j, PowerSeries.rescale (b j) (E q hq (k:=k)^(a j % q^i))
def code {ι : Type*} [Fintype ι] (b : ι→k) (a : ι→Nat) :=
  ∏ j, PowerSeries.rescale (b j) (E q hq (k:=k)^(a j))
lemma code_split {ι : Type*} [Fintype ι] (b : ι→k) (a : ι→Nat) (i : Nat) :
    code q hq b a = prefCode q hq b a i * ∏ j, block q hq (b j) i (a j / q^i) := by
  unfold code prefCode
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  unfold block
  rw [← map_mul,← pow_add,Nat.mod_add_div]

lemma prefCode_constant {ι : Type*} [Fintype ι] (b : ι→k) (a : ι→Nat) (i : Nat) :
    constantCoeff (prefCode q hq b a i) = 1 := by
  unfold prefCode
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j hj
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,map_pow,Econst,one_pow]

lemma triangular {ι : Type*} [Fintype ι] (b : ι→k) (a : ι→Nat) (i : Nat) :
    (∀ n < q^i, coeff n (code q hq b a) = coeff n (prefCode q hq b a i)) ∧
    coeff (q^i) (code q hq b a) = coeff (q^i) (prefCode q hq b a i) -
      (∑ j, ((a j / q^i : Nat):k)*b j)^(q^i) := by
  have hN : 0<q^i := pow_pos hq.pos _
  have hlead := prod_lead (q^i) Finset.univ (fun j => block q hq (b j) i (a j / q^i)) (fun j _ => block_lead q hq _ _ _)
  rw [code_split q hq b a i]
  constructor
  · exact fun n hn => coeff_mul_low _ _ hlead hn
  · rw [coeff_mul_top _ _ hN (prefCode_constant q hq b a i) hlead,
      prod_top _ hN _ _ (fun j _ => block_lead q hq _ _ _)]
    simp_rw [block_top,Finset.sum_neg_distrib,sub_eq_add_neg, sum_pow_char_pow]

end DMBTri


noncomputable section
open Finset
namespace DMBDigit
variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime]
def d (a i : Nat) : ZMod q := (a / q^i : Nat)
lemma dval (a i : Nat) : (d q a i).val = a/q^i%q := ZMod.val_natCast q _
lemma next_prefix {a b i : Nat} (hprev : a%q^i = b%q^i)
    (hd : d q a i = d q b i) :
    a%q^(i+1) = b%q^(i+1) := by
  rw [Nat.mod_pow_succ,Nat.mod_pow_succ,hprev,← dval q,← dval q,hd]
lemma prefix_of_digits (a b i : Nat) (h : ∀ j < i, d q a j = d q b j) :
    a%q^i = b%q^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    exact next_prefix q (ih (fun j hj => h j (by omega))) (h i (by omega))

def digitVec (e : Nat) (a : ZMod (q^e)) (i : Fin e) : ZMod q := d q a.val i
lemma digitVec_inj (e : Nat) : Function.Injective (digitVec q e) := by
  letI : NeZero (q^e) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime q).ne_zero⟩
  intro a b hab
  apply ZMod.val_injective (q^e)
  have h := prefix_of_digits q a.val b.val e (fun j hj => congrFun hab ⟨j,hj⟩)
  simpa [Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt b.val_lt] using h

lemma digitVec_bij (e : Nat) : Function.Bijective (digitVec q e) := by
  letI : NeZero (q^e) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime q).ne_zero⟩
  have hi := digitVec_inj q e
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨hi, by simp [Fintype.card_fun,ZMod.card]⟩

def digitEquiv (e : Nat) : ZMod (q^e) ≃ (Fin e → ZMod q) :=
  Equiv.ofBijective _ (digitVec_bij q e)

variable {k : Type} [Field k] [Algebra (ZMod q) k] [CharP k q]
lemma scalar_digit (a i : Nat) : (algebraMap (ZMod q) k (d q a i)) = ((a/q^i:Nat):k) := by
  simp [d]

lemma frob_sum_inj (m r : Nat) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m) (i : Nat) :
    Function.Injective (fun d : Fin r → ZMod q => (∑ j, d j • b (Fin.castLE hr j))^(q^i)) := by
  have hli := b.linearIndependent.comp (Fin.castLE hr) (Fin.castLE_injective hr)
  intro f g hfg
  have hsum := iterateFrobenius_inj k q i hfg
  have hz : ∑ j : Fin r, (f j-g j) • b (Fin.castLE hr j) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib,hsum,sub_self]
  funext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hz j)

end DMBDigit
namespace DMBDigit
lemma digit_value (q : Nat) [Fact q.Prime] (a i : Nat) : d q a i = ((a/q^i%q : Nat):ZMod q) := by
  rw [ZMod.natCast_mod]; rfl
lemma prefix_construct (q : Nat) (hq : Nat.Prime q) (e i : Nat) (hi : i<e)
    (p d : Nat) (hp : p < q^i) (hd : d<q) :
    p+q^i*d < q^e ∧ (p+q^i*d)%q^i=p ∧ (p+q^i*d)/q^i%q=d := by
  have hq' : 0<q^i := pow_pos hq.pos _
  refine ⟨?_,?_,?_⟩
  · calc
      _ < q^i+q^i*d := Nat.add_lt_add_right hp _
      _ = q^i*(d+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ q^i*q := Nat.mul_le_mul_left _ (by omega)
      _ = q^(i+1) := (pow_succ _ _).symm
      _ ≤ q^e := Nat.pow_le_pow_right hq.pos (by omega)
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · rw [Nat.add_mul_div_left _ _ hq', Nat.div_eq_of_lt hp,zero_add,Nat.mod_eq_of_lt hd]
end DMBDigit

namespace DMBTri
variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime]
variable {k : Type} [Field k] [Algebra (ZMod q) k] [CharP k q]
lemma digit_triangular {ι : Type*} [Fintype ι] (b : ι → k) (e : Nat)
    (a : ι → ZMod (q^e)) (i : Fin e) :
    (∀ n < q^i.val, coeff n (code q hq b (fun j => (a j).val)) =
      coeff n (prefCode q hq b (fun j => (a j).val) i.val)) ∧
    (PowerSeries.trunc (q^e) (code q hq b (fun j => (a j).val))).coeff (q^i.val) =
      coeff (q^i.val) (prefCode q hq b (fun j => (a j).val) i.val) -
        (∑ j, DMBDigit.digitVec q e (a j) i • b j)^(q^i.val) := by
  obtain ⟨hlo,htop⟩ := triangular q hq b (fun j => (a j).val) i.val
  refine ⟨hlo,?_⟩
  have hi : q^i.val < q^e := pow_lt_pow_right₀ hq.one_lt i.isLt
  rw [PowerSeries.coeff_trunc,if_pos hi,htop]
  simp only [DMBDigit.digitVec,Algebra.smul_def,DMBDigit.scalar_digit]
end DMBTri

namespace DigitTriangular
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
abbrev Words (N e : Nat) := Fin e→Fin N

def triangular {N e : Nat} (f : Words N e→Fin e→K) : Prop :=
  ∀ i x y, (∀ j, j ≤ i → x j=y j) → f x i=f y i

def fiberInjective {N e : Nat} (f : Words N e→Fin e→K) : Prop :=
  ∀ i x y, (∀ j, j < i → x j=y j) → f x i=f y i → x i=y i

def monomial {N e : Nat} (f : Words N e→Fin e→K) (α x : Words N e) : K :=
  ∏ i, f x i ^ (α i).val

theorem kernel_zero (N : Nat) (hN : 0<N) (e : Nat) (f : Words N e→Fin e→K)
    (ht : triangular f) (hf : fiberInjective f) (v : Words N e→K)
    (hv : ∀ x, ∑ α, v α*monomial f α x=0) : ∀ α, v α=0 := by
  classical
  induction e with
  | zero =>
    intro α
    have h := hv α
    haveI : Unique (Words N 0) := inferInstance
    have he : (∑ β : Words N 0, v β*monomial f β α)=v α := by
      rw [Finset.sum_eq_single α]
      · simp [monomial]
      · intro b _ hb; exact False.elim (hb (Subsingleton.elim _ _))
      · exact (fun h => False.elim (h (Finset.mem_univ _)))
    exact he.symm.trans h
  | succ e ih =>
    let z : Fin N := ⟨0,hN⟩
    let p (x : Words N e) (i : Fin e) := f (Fin.snoc x z) i.castSucc
    have hprefix (x : Words N e) (a : Fin N) (i : Fin e) :
        f (Fin.snoc x a) i.castSucc=p x i := by
      apply ht
      intro j hj
      revert hj
      refine Fin.lastCases ?_ (fun k=>?_) j
      · intro hj
        simp only [Fin.le_def,Fin.val_last,Fin.val_castSucc] at hj
        omega
      · intro _
        simp
    have hpt : triangular p := by
      intro i x y hh
      apply ht
      intro j hj
      revert hj
      refine Fin.lastCases ?_ (fun k=>?_) j
      · intro hj
        simp only [Fin.le_def,Fin.val_last,Fin.val_castSucc] at hj
        omega
      · intro hj
        simpa using hh k (by simpa using hj)
    have hpf : fiberInjective p := by
      intro i x y hh he
      have hx := hf i.castSucc (Fin.snoc x z) (Fin.snoc y z)
        (fun j hj=>by
          revert hj
          refine Fin.lastCases ?_ (fun k=>?_) j
          · intro hj
            simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at hj
            omega
          · intro hj
            simpa using hh k (by simpa using hj)) he
      simpa using hx
    let v' (a : Fin N) (x : Words N e) := v (Fin.snoc x a)
    let coeff (x : Words N e) (a : Fin N) := ∑ α : Words N e, v' a α*monomial p α x
    have hcoeff (x : Words N e) : ∀ a, coeff x a=0 := by
      let node (a : Fin N) := f (Fin.snoc x a) (Fin.last e)
      have hnode : Function.Injective node := by
        intro a b hab
        have hh := hf (Fin.last e) (Fin.snoc x a) (Fin.snoc x b)
          (fun j hj => by
            revert hj
            refine Fin.lastCases ?_ (fun k=>?_) j
            · intro hj; exact False.elim (lt_irrefl _ hj)
            · intro _; simp) hab
        simpa using hh
      have hsum (a : Fin N) : ∑ b : Fin N, coeff x b*node a ^ b.val=0 := by
        have h := hv (Fin.snoc x a)
        rw [← (Fin.snocEquiv (fun _ : Fin (e+1)=>Fin N)).sum_comp, Fintype.sum_prod_type] at h
        have he : (∑ b : Fin N, ∑ α : Words N e,
          v (Fin.snoc α b)*monomial f (Fin.snoc α b) (Fin.snoc x a)) =
          ∑ b : Fin N, coeff x b*node a ^ b.val := by
          apply Finset.sum_congr rfl
          intro b _
          unfold coeff
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro α _
          unfold monomial
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc,Fin.snoc_last,hprefix,node,v']
          ring
        simpa only [Fin.snocEquiv_apply,he] using h
      have hh := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hnode hsum
      intro a
      exact congrFun hh a
    intro α
    have hα : Fin.snoc (fun i=>α i.castSucc) (α (Fin.last e))=α := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
    have hz := ih p hpt hpf (v' (α (Fin.last e))) (fun x=>hcoeff x _)
      (fun i=>α i.castSucc)
    simpa [v',hα] using hz

theorem eval_injective {N e : Nat} (f : Words N e→Fin e→K) (hf : fiberInjective f) :
    Function.Injective f := by
  intro x y he
  have hall : ∀ n : Nat, ∀ hn : n<e, x ⟨n,hn⟩=y ⟨n,hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      apply hf _ _ _
      · intro j hj
        exact ih j.val hj j.isLt
      · exact congrFun he _
  funext i
  exact hall i.val i.isLt

theorem moments_basis (N : Nat) (hN : 0<N) (e : Nat) (f : Words N e→Fin e→K)
    (ht : triangular f) (hf : fiberInjective f) :
    ∃ b : Module.Basis (Words N e) K (Words N e→K), ∀ α x, b α x=monomial f α x := by
  classical
  have hlin : LinearIndependent K (monomial f) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv α
    apply kernel_zero N hN e f ht hf v _ α
    intro x
    have hh := congrFun hv x
    simpa using hh
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hlin (Module.finrank_fintype_fun_eq_card K).symm
  refine ⟨b,?_⟩
  intro α x
  exact congrFun (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K:=K) _ _ _) α) x
end
end DigitTriangular

namespace DigitTriangular
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {H : Type*}
theorem image_moments_basis (N : Nat) (hN : 0<N) (e : Nat) (encode : Words N e→H)
    (c : Fin e→H→K)
    (ht : triangular (fun x i=>c i (encode x)))
    (hf : fiberInjective (fun x i=>c i (encode x))) :
    ∃ b : Module.Basis (Words N e) K (Set.range encode→K),
      ∀ α x, b α x=∏ i, c i x.val ^ (α i).val := by
  classical
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply eval_injective _ hf
    funext i
    exact congrArg (c i) hxy
  let E := Equiv.ofInjective encode hinj
  obtain ⟨b,hb⟩ := moments_basis N hN e _ ht hf
  refine ⟨b.map (LinearEquiv.funCongrLeft K K E.symm),?_⟩
  intro α x
  rw [Module.Basis.map_apply,LinearEquiv.funCongrLeft_apply]
  change b α (E.symm x)=_
  rw [hb]
  unfold monomial
  have h : encode (E.symm x)=x.val := congrArg Subtype.val (E.apply_symm_apply x)
  simp only [h]
end
end DigitTriangular


namespace DigitMomentCard
noncomputable section
open Classical
theorem field_card (q m : Nat) [Fact q.Prime] (k : Type) [Field k] [Algebra (ZMod q) k]
    (b : Module.Basis (Fin m) (ZMod q) k) : Nat.card k=q^m := by
  letI : FiniteDimensional (ZMod q) k := Module.Finite.of_basis b
  rw [Module.natCard_eq_pow_finrank (K:=ZMod q),Module.finrank_eq_card_basis b,Fintype.card_fin,Nat.card_zmod]
theorem summand_card (q : Nat) (hq : Nat.Prime q) [Fact q.Prime] (k : Type) [Field k] [Algebra (ZMod q) k]
    (m e : Nat) (b : Module.Basis (Fin m) (ZMod q) k) :
    Finite (DISCard.H q hq k e) ∧ Nat.card (DISCard.H q hq k e) ≤ q^(m*e) := by
  letI : FiniteDimensional (ZMod q) k := Module.Finite.of_basis b
  have h := (Classical.choose_spec (DigitIdempotentSummand q hq)).1 k e
  change Finite (DISCard.H q hq k e) ∧ Nat.card (DISCard.H q hq k e) ≤ Nat.card k^e at h
  rw [field_card q m k b,← pow_mul] at h
  exact h
theorem prefix_injective {D H C : Type*} {e : Nat}
    (encode : (Fin e→D)→H) (coeff : Fin e→H→C)
    (sep : ∀ (a b : Fin e→D) (i : Fin e), (∀ j : Fin e, j < i → a j=b j) →
      a i ≠ b i → coeff i (encode a)≠coeff i (encode b)) :
    Function.Injective encode := by
  intro a b h
  have eqn (n : Nat) : ∀ i : Fin e, i.val = n → a i = b i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      by_contra hne
      apply sep a b i (fun j hj=> ih j.val (hi ▸ (show j.val < i.val from hj)) j rfl) hne
      rw [h]
  funext i
  exact eqn i.val i rfl
theorem prefix_equiv_injective {A D H C : Type*} {e : Nat}
    (digits : A ≃ (Fin e→D)) (encode : A→H) (coeff : Fin e→H→C)
    (sep : ∀ (a b : A) (i : Fin e), (∀ j : Fin e, j < i → digits a j=digits b j) →
      digits a i ≠ digits b i → coeff i (encode a)≠coeff i (encode b)) :
    Function.Injective encode := by
  have hi : Function.Injective (encode ∘ digits.symm) := prefix_injective _ coeff (by
    intro a b i hpre hne
    apply sep (digits.symm a) (digits.symm b) i
    · simpa only [Equiv.apply_symm_apply] using hpre
    · simpa only [Equiv.apply_symm_apply] using hne)
  intro a b h
  apply digits.injective
  apply hi
  simpa using h
theorem source_card (q e r : Nat) (hq : q ≠ 0) :
    Nat.card (Fin r→ZMod (q^e))=q^(e*r) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,←pow_mul]
theorem encode_surj (q : Nat) (hq : q.Prime) [Fact q.Prime] (k : Type) [Field k] [Algebra (ZMod q) k]
    (m e : Nat) (b : Module.Basis (Fin m) (ZMod q) k)
    (encode : (Fin m→ZMod (q^e))→DISCard.H q hq k e) (hi : Function.Injective encode) :
    Function.Surjective encode := by
  letI : NeZero (q^e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have hh := summand_card q hq k m e b
  letI : Finite (DISCard.H q hq k e) := hh.1
  letI : Fintype (DISCard.H q hq k e) := Fintype.ofFinite _
  by_contra hn
  have hlt := Fintype.card_lt_of_injective_not_surjective encode hi hn
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,source_card q e m hq.ne_zero] at hlt
  rw [Nat.mul_comm e m] at hlt
  exact (not_lt_of_ge hh.2) hlt
def rangeLinear {k A H : Type*} [Field k] (encode : A→H) (hi : Function.Injective encode) :
    (A→k) ≃ₗ[k] (Set.range encode→k) :=
  { toFun := fun f U=>f ((Equiv.ofInjective encode hi).symm U)
    invFun := fun f a=>f (Equiv.ofInjective encode hi a)
    left_inv := by intro f; funext a; dsimp only; rw [Equiv.symm_apply_apply]
    right_inv := by intro f; funext U; dsimp only; rw [Equiv.apply_symm_apply]
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }
theorem moment_transport {k A H ι : Type*} [Field k] {e N : Nat}
    (encode : A→H) (hi : Function.Injective encode) (c : Fin e→H→k)
    (mom : Module.Basis (Fin e→Fin N) k (A→k))
    (hm : ∀ α a, mom α a=∏ i, c i (encode a)^(α i).val) :
    ∃ M : Module.Basis (Fin e→Fin N) k (Set.range encode→k),
      ∀ α U, M α U=∏ i, c i U.val^(α i).val := by
  refine ⟨mom.map (rangeLinear encode hi),?_⟩
  intro α U
  change mom α ((Equiv.ofInjective encode hi).symm U)=_
  rw [hm]
  simp only [Equiv.apply_ofInjective_symm hi U]
end
end DigitMomentCard
noncomputable section
namespace DMBMain
open PowerSeries
open scoped BigOperators
set_option maxHeartbeats 4000000
variable (q : ℕ) (hq : q.Prime) [Fact q.Prime]
def tupleEquiv (r : ℕ) : (Fin r → ZMod q) ≃ Fin (q^r) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_fun,ZMod.card])
def digits (e r : ℕ) : (Fin r → ZMod (q^e)) ≃ (Fin e → Fin (q^r)) :=
  (Equiv.piCongrRight fun _ : Fin r => DMBDigit.digitEquiv q e).trans
    ((Equiv.piComm fun (_ : Fin r) (_ : Fin e) => ZMod q).trans
      (Equiv.piCongrRight fun _ : Fin e => tupleEquiv q r))
theorem digits_apply (e r : ℕ) (a : Fin r → ZMod (q^e)) (i : Fin e) :
    digits q e r a i = tupleEquiv q r (fun j => DMBDigit.digitVec q e (a j) i) := rfl
theorem digit_eq (e r : ℕ) (a b : Fin r → ZMod (q^e)) (i : Fin e)
    (h : digits q e r a i = digits q e r b i) :
    ∀ j, DMBDigit.digitVec q e (a j) i = DMBDigit.digitVec q e (b j) i := by
  rw [digits_apply,digits_apply] at h
  exact congrFun ((tupleEquiv q r).injective h)
variable (k : Type) [Field k] [Algebra (ZMod q) k] [FiniteDimensional (ZMod q) k] [CharP k q]
abbrev H (e : ℕ) := DMBEncode.H q hq k e
local instance hRing (e : ℕ) : CommRing (H q hq k e) := DMBEncode.ringH q hq k e
def C (e : ℕ) (i : Fin e) (U : H q hq k e) : k := U.val.coeff (q^i.val)
def enc (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m) :
    (Fin r → ZMod (q^e)) →+ H q hq k e :=
  DMBEncode.encode q hq k e r (fun j=>b (Fin.castLE hr j))
theorem c_formula (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m)
    (a : Fin r → ZMod (q^e)) (i : Fin e) :
    C q hq k e i (enc q hq k e r m b hr a) =
      coeff (q^i.val) (DMBTri.prefCode q hq (fun j : Fin r=>b (Fin.castLE hr j)) (fun j=>(a j).val) i.val) -
      (∑ j, DMBDigit.digitVec q e (a j) i • b (Fin.castLE hr j))^(q^i.val) := by
  unfold C enc
  rw [DMBEncode.encode_val]
  exact (DMBTri.digit_triangular q hq (fun j : Fin r=>b (Fin.castLE hr j)) e a i).2
theorem prefix_eq (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m)
    (a a' : Fin r → ZMod (q^e)) (i : Fin e)
    (hp : ∀ j : Fin e, j < i → digits q e r a j=digits q e r a' j) :
    DMBTri.prefCode q hq (fun j : Fin r=>b (Fin.castLE hr j)) (fun j=>(a j).val) i.val =
    DMBTri.prefCode q hq (fun j : Fin r=>b (Fin.castLE hr j)) (fun j=>(a' j).val) i.val := by
  unfold DMBTri.prefCode
  apply Finset.prod_congr rfl
  intro j _
  have he := DMBDigit.prefix_of_digits q (a j).val (a' j).val i.val (fun l hl =>
    digit_eq q e r a a' ⟨l,hl.trans i.isLt⟩ (hp ⟨l,hl.trans i.isLt⟩ hl) j)
  rw [he]
theorem prefix_same (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m)
    (a a' : Fin r → ZMod (q^e)) (i : Fin e)
    (hp : ∀ j : Fin e, j ≤ i → digits q e r a j=digits q e r a' j) :
    C q hq k e i (enc q hq k e r m b hr a) = C q hq k e i (enc q hq k e r m b hr a') := by
  rw [c_formula,c_formula,prefix_eq q hq k e r m b hr a a' i (fun j hj=>hp j hj.le)]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [digit_eq q e r a a' i (hp i le_rfl) j]
theorem prefix_sep (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m)
    (a a' : Fin r → ZMod (q^e)) (i : Fin e)
    (hp : ∀ j : Fin e, j < i → digits q e r a j=digits q e r a' j)
    (hc : C q hq k e i (enc q hq k e r m b hr a) = C q hq k e i (enc q hq k e r m b hr a')) :
    digits q e r a i=digits q e r a' i := by
  rw [c_formula,c_formula,prefix_eq q hq k e r m b hr a a' i hp] at hc
  have hh := sub_right_inj.mp hc
  have hd := DMBDigit.frob_sum_inj q m r b hr i.val hh
  rw [digits_apply,digits_apply,hd]
theorem all_moments (e r m : ℕ) (b : Module.Basis (Fin m) (ZMod q) k) (hr : r≤m) :
    Function.Injective (enc q hq k e r m b hr) ∧
    ∃ moments : Module.Basis (Fin e → Fin (q^r)) k (Set.range (enc q hq k e r m b hr)→k),
      ∀ α U, moments α U = ∏ i, C q hq k e i U.val ^ (α i).val := by
  let d := digits q e r
  let f : (Fin e → Fin (q^r)) → Fin e→k :=
    fun x i=> C q hq k e i (enc q hq k e r m b hr (d.symm x))
  have ht : DigitTriangular.triangular f := by
    intro i x y h
    apply prefix_same q hq k e r m b hr
    intro j hj
    simpa only [d,Equiv.apply_symm_apply] using h j hj
  have hf : DigitTriangular.fiberInjective f := by
    intro i x y h hc
    have he := prefix_sep q hq k e r m b hr (d.symm x) (d.symm y) i
      (fun j hj=>by simpa only [d,Equiv.apply_symm_apply] using h j hj) hc
    simpa only [d,Equiv.apply_symm_apply] using he
  have hi : Function.Injective (enc q hq k e r m b hr) := by
    intro a a' h
    apply d.injective
    apply DigitTriangular.eval_injective f hf
    funext i
    simp only [f,Equiv.symm_apply_apply,h]
  obtain ⟨mom,hm⟩ := DigitTriangular.moments_basis (q^r) (pow_pos hq.pos _) e f ht hf
  let mom' := mom.map (LinearEquiv.funCongrLeft k k d)
  have hm' : ∀ α a, mom' α a = ∏ i, C q hq k e i (enc q hq k e r m b hr a) ^ (α i).val := by
    intro α a
    change mom α (d a)=_
    rw [hm]
    simp only [DigitTriangular.monomial,f,Equiv.symm_apply_apply]
  exact ⟨hi,DigitMomentCard.moment_transport (ι:=Unit) _ hi _ mom' hm'⟩
end DMBMain


theorem DigitMomentBasis : (
∀ (q : Nat) (hq : Nat.Prime q),
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let W (R : Type) [CommRing R] :=
    {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let reducedP : W (ZMod q) :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  let summand := Classical.choose (DigitIdempotentSummand q hq)
  ∀ (k : Type) [Field k] [Algebra (ZMod q) k] (m e r : Nat)
    (b : Module.Basis (Fin m) (ZMod q) k) (hr : r ≤ m),
    letI : FiniteDimensional (ZMod q) k := Module.Finite.of_basis b
    letI : CommRing (W k) :=
      Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) k)
    let E : W k :=
      ⟨PowerSeries.map (algebraMap (ZMod q) k) reducedP.val, by
        change algebraMap (ZMod q) k (PowerSeries.constantCoeff reducedP.val) = 1
        rw [reducedP.property, map_one]⟩
    let trunc (F : PowerSeries k) := PowerSeries.trunc (q ^ e) F
    let H := {U : Polynomial k // ∃ F : W k, trunc F.val = U ∧ trunc (E * F).val = U}
    letI : CommRing H := (summand k e).val
    let c (i : Fin e) (U : H) := AddMonoidAlgebra.coeff U.val (q ^ i.val)
    ∃ encode : (Fin r → ZMod (q ^ e)) →+ H,
      (∀ a, (encode a).val =
        trunc (Finset.prod Finset.univ (fun j : Fin r =>
          PowerSeries.rescale (b (Fin.castLE hr j)) (E.val ^ (a j).val)))) ∧
      (r = m → Function.Surjective encode) ∧
      ∃ moments : Module.Basis (Fin e → Fin (q ^ r)) k (Set.range encode → k),
        ∀ (α : Fin e → Fin (q ^ r)) (U : Set.range encode),
          moments α U =
            Finset.prod Finset.univ (fun i : Fin e => c i U.val ^ (α i).val)
) :=
(by
  intro q hq
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  dsimp only
  intro k _ _ m e r b hr
  letI : FiniteDimensional (ZMod q) k := Module.Finite.of_basis b
  letI : CharP k q := charP_of_injective_algebraMap (algebraMap (ZMod q) k).injective q
  let enc := DMBMain.enc q hq k e r m b hr
  obtain ⟨hi,hm⟩ := DMBMain.all_moments q hq k e r m b hr
  refine ⟨enc,?_,?_,?_⟩
  · exact DMBEncode.encode_val q hq k e r (fun j=>b (Fin.castLE hr j))
  · intro he
    subst r
    exact DigitMomentCard.encode_surj q hq k m e b enc hi
  · exact hm)
