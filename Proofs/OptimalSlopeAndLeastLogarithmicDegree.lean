import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic
import Proofs.ArtinHasseEneProjector
import Proofs.SlopeFiltration
import Proofs.TwoCorrectionGhosts

set_option maxHeartbeats 2000000

noncomputable section
open PowerSeries
set_option maxHeartbeats 2000000
/- Source paper.tex 538–575, Proposition 2.2. OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0 LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64): actual Price/ProductFormula.lean ColdPrice.Sample.av_map (blob 37b7e42d2e539c90ef4318692a4a08b0902fd55d) motivated compatible absolute-value ring-hom hypotheses; Dirichlet.lean (blob ddf062910c7a23d029ef8c76e172d69ebbb83e6c) motivated prime-weight normalization and local comparison. Main.lean checked; no relevant p-adic upper-slope proof supplied. No OpenAI imports or assumed results. Actual phase formula and filtered projector use independently compiled SlopeFiltration, ArtinHasseEneProjector, and TwoCorrectionGhosts. -/
namespace SharpSlope
open PowerSeries
variable (p : Nat) [Fact (Nat.Prime p)]
abbrev R := Polynomial Rat
def v (f : R) : EReal := ⨅ l : Nat, (if AddMonoidAlgebra.coeff f l = 0 then (⊤:EReal) else (((padicValRat p (AddMonoidAlgebra.coeff f l) : Int):Real):EReal)) + ((((l:Real)/((p:Real)-1)):Real):EReal)
def sl (G : PowerSeries R) : EReal := ⨅ n : Nat, v p (coeff (n+1) G) / (((n+1:Nat):Real):EReal)
def E (G : PowerSeries R) : PowerSeries R := subst (S:=R) G (PowerSeries.exp R)
def W (F : PowerSeries R) (x : Rat) : PowerSeries R := E (C (Polynomial.C x * Polynomial.X) * X) * subst (S:=R) (C (Polynomial.C x) * X^p) F
def linearLog : PowerSeries R := C (Polynomial.C (1/(p:Rat)) * Polynomial.X^p) * X
def Cp : PowerSeries R := E (linearLog p + C (Polynomial.C (1/(p:Rat)^2) * Polynomial.X^(p^2)) * X^p)
def emb : R →+* SlopeValuation.R PEmpty.{1} PUnit.{1} where
  toFun f _ := SlopeUnivar.embed f
  map_one' := by funext i; exact map_one (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option PEmpty.{1})))
  map_zero' := by funext i; exact map_zero (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option PEmpty.{1})))
  map_add' a b := by funext i; exact map_add (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option PEmpty.{1}))) a b
  map_mul' a b := by funext i; exact map_mul (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (R:=Rat) (none : Option PEmpty.{1}))) a b
theorem bridge (f : R) : SlopeValuation.v p (emb f) = v p f := by
  rw [show emb f = fun _ : PUnit.{1} => SlopeUnivar.embed (Y:=PEmpty.{1}) f from rfl, SlopeUnivar.v_embed]
  simp only [v,SlopeValuation.rval,SlopeValuation.weight,div_eq_mul_inv,one_mul]
theorem pv_bridge (f : R) : SlopeGaussBridge.pv p f = v p f := by
  simp only [v,SlopeGaussBridge.pv,div_eq_mul_inv,one_mul]
theorem v_zero : v p 0 = ⊤ := by
  rw [← bridge, map_zero, SlopeExtendedBridge.v_zero_eq]
theorem v_bot (f : R) : v p f ≠ ⊥ := by rw [←bridge]; exact SlopeValuation.v_ne_bot p _
theorem bounds : SlopeOrdinary.Bounds (v p) where
  zero x := by rw [v_zero]; exact le_top
  one := by rw [←bridge,map_one]; exact SlopeValuation.v_one p
  neg a x ha := by rw [←bridge,map_neg, SlopeValuation.v_neg,bridge]; exact ha
  add a b x ha hb := by rw [←bridge,map_add]; exact SlopeValuation.v_add p _ _ _ (by rwa [bridge]) (by rwa [bridge])
  mul a b x y ha hb := by rw [←bridge,map_mul]; exact SlopeValuation.v_mul p _ _ _ _ (by rwa [bridge]) (by rwa [bridge])
theorem scalar (q : Rat) (hq : q ≠ 0) (a : R) : v p (algebraMap Rat R q * a) = v p a + ((padicValRat p q:Int):Real) := by
  rw [← bridge, show emb (algebraMap Rat R q * a) = (fun l : PUnit.{1} => MvPolynomial.C q * emb a l) from by funext l; exact SlopeUnivar.embed_C_mul q a, SlopeValuation.v_scalar p _ q hq,bridge]
theorem pow_exact (a : R) (k : Nat) (hk : 0<k) : v p (a^k) = ((k:Real):EReal)*v p a := by
  by_cases ha : a=0
  · rw [ha,zero_pow hk.ne',v_zero,EReal.mul_top_of_pos (by exact_mod_cast hk)]
  · rw [←pv_bridge, ←pv_bridge p a]
    exact SlopeGaussBridge.pv_pow_eq p (SlopeGauss.abv p) (SlopeGauss.c p) (SlopeGauss.c_pos p) (SlopeGauss.coeff_exp p) (SlopeGauss.abv_nonarch p) a ha k
theorem exp_monomial (a : R) (d : Nat) (hd : 0 < d) : sl p (E (C a * X^d)) = (v p a - ((1/((p:Real)-1):Real):EReal)) / ((d:Real):EReal) := by
  exact (SlopeExp.asymptotic p (v p) (v_zero p) (v_bot p) (fun a k hk => (pow_exact p a k hk).ge) (scalar p) a (pow_exact p a) d hd).1
theorem sl_iff (b : Real) (F : PowerSeries R) : (b:EReal) ≤ sl p F ↔ SlopeOrdinary.good (v p) b F := SlopeOrdinary.slope_iff b F
theorem mul_lower (b : Real) (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G=1) (hf : (b:EReal) ≤ sl p F) (hg : (b:EReal) ≤ sl p G) : (b:EReal) ≤ sl p (F*G) := (sl_iff p b _).mpr (SlopeOrdinary.good_mul (bounds p) hF hG ((sl_iff p b _).mp hf) ((sl_iff p b _).mp hg))
theorem inv_lower (b : Real) (F : PowerSeries R) (hF : constantCoeff F=1) (hf : (b:EReal) ≤ sl p F) : (b:EReal) ≤ sl p (invOfUnit F 1) := (sl_iff p b _).mpr (SlopeOrdinary.good_inv (bounds p) hF ((sl_iff p b _).mp hf))
theorem mul_ge_min (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G=1) : min (sl p F) (sl p G) ≤ sl p (F*G) := by
  by_contra! h
  obtain ⟨b,hb,hmin⟩ := EReal.exists_between_coe_real h
  exact (not_le_of_gt hb) (mul_lower p b F G hF hG (hmin.le.trans (min_le_left ..)) (hmin.le.trans (min_le_right ..)))
theorem mul_lt_exact (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G=1) (h : sl p F < sl p G) : sl p (F*G) = sl p F := by
  apply le_antisymm _ (by simpa [min_eq_left h.le] using mul_ge_min p F G hF hG)
  by_contra! hh
  obtain ⟨b,hb,hmin⟩ := EReal.exists_between_coe_real (lt_min hh h)
  have hc : constantCoeff (F*G)=1 := by simp [hF,hG]
  have hi : constantCoeff (invOfUnit G 1)=1 := by simp
  have H := mul_lower p b (F*G) (invOfUnit G 1) hc hi (hmin.le.trans (min_le_left ..)) (inv_lower p b G hG (hmin.le.trans (min_le_right ..)))
  rw [mul_assoc, mul_invOfUnit G 1 (by simpa using hG),mul_one] at H
  exact (not_le_of_gt hb) H
theorem v_min (f : R) (hf : f ≠ 0) : ∃ l : Nat, f.coeff l ≠ 0 ∧ v p f = ((padicValRat p (f.coeff l):Real) + (l:Real)/((p:Real)-1):Real) := by
  rcases SlopeValuation.v_min p (emb f) with h | ⟨i,m,hm,h⟩
  · have hz := (SlopeValuation.v_top_iff p _).mp h
    apply (hf ?_).elim
    ext k
    have hk := congrArg (fun a : SlopeValuation.R PEmpty.{1} PUnit.{1} => AddMonoidAlgebra.coeff (a PUnit.unit) (Finsupp.single none k)) hz
    simpa [emb,SlopeUnivar.coeff_single] using hk
  · have he : m = Finsupp.single none (m none) := by
      by_contra hn
      exact hm (by change AddMonoidAlgebra.coeff (SlopeUnivar.embed f) m = 0; simp [SlopeUnivar.coeff_embed,hn])
    have hc : SlopeValuation.co m (emb f i) = f.coeff (m none) := by
      change AddMonoidAlgebra.coeff (SlopeUnivar.embed f) m = _
      rw [SlopeUnivar.coeff_embed,if_pos he]
    have hm' : f.coeff (m none) ≠ 0 := hc ▸ hm
    refine ⟨m none,hm',?_⟩
    rw [←bridge,h]
    rw [hc]
    simp [SlopeValuation.weight,div_eq_mul_inv]
theorem lattice (f : R) (hf : f ≠ 0) : ∃ z : Int, v p f = (((z:Real)/((p:Real)-1)):Real) := by
  obtain ⟨l,hl,h⟩ := v_min p f hf
  refine ⟨(padicValRat p (f.coeff l))*((p:Int)-1)+(l:Int),?_⟩
  rw [h]
  congr 1
  push_cast
  have hp : (1:Real)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  field_simp [ne_of_gt (sub_pos.mpr hp)]
  <;> ring
theorem monomial (q : Rat) (hq : q ≠ 0) (k : Nat) : v p (Polynomial.C q * Polynomial.X^k) = ((padicValRat p q:Real)+(k:Real)/((p:Real)-1):Real) := by
  unfold v
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  apply le_antisymm
  · apply iInf_le_of_le k
    change (if (Polynomial.monomial k q).coeff k=0 then ⊤ else _) + _ ≤ _
    simp [Polynomial.coeff_monomial,hq,←EReal.coe_add]
  · apply le_iInf
    intro l
    change _ ≤ (if (Polynomial.monomial k q).coeff l=0 then ⊤ else _) + _
    by_cases hl : l=k
    · subst l; simp [Polynomial.coeff_monomial,hq,←EReal.coe_add]
    · simp [Polynomial.coeff_monomial,Ne.symm hl, EReal.top_add_coe]
theorem correction_not_lattice (z : Int) : (z:Real)/((p:Real)*((p:Real)-1)) ≠ ((p:Real)-1)/(p:Real)^2 := by
  have hp : (1:Real)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp0 : (0:Real)<p := by linarith
  have hp1 : (0:Real)<(p:Real)-1 := sub_pos.mpr hp
  intro he
  have he' : (z:Real)*(p:Real) = ((p:Real)-1)^2 := by
    have h := (div_eq_div_iff (ne_of_gt (mul_pos hp0 hp1)) (pow_ne_zero 2 (ne_of_gt hp0))).mp he
    apply mul_left_cancel₀ (ne_of_gt hp0)
    nlinarith
  have hlo : (p:Real)-2 < (z:Real) := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hp0.le
    nlinarith [he']
  have hhi : (z:Real)<(p:Real)-1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hp0.le
    nlinarith [he']
  have hli : (p:Int)-2<z := by exact_mod_cast hlo
  have hri : z<(p:Int)-1 := by exact_mod_cast hhi
  omega
theorem map_coeff_bridge (F : PowerSeries R) (n : Nat) : SlopeValuation.v p (coeff n (PowerSeries.map emb F)) = v p (coeff n F) := by rw [PowerSeries.coeff_map,bridge]
theorem map_constant (F : PowerSeries R) : constantCoeff (PowerSeries.map emb F) = emb (constantCoeff F) := by rw [← coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff]
theorem map_slope (F : PowerSeries R) : SlopeOrdinary.slope (SlopeValuation.v (Y:=PEmpty.{1}) (L:=PUnit.{1}) p) (PowerSeries.map emb F) = sl p F := by unfold SlopeOrdinary.slope sl; simp_rw [map_coeff_bridge]
theorem exp_lattice (a : R) (ha : a ≠ 0) (d : Nat) (hd : 0<d) : ∃ z : Int, sl p (E (C a * X^d)) = (((z:Real)/((d:Real)*((p:Real)-1))):Real) := by
  obtain ⟨z,hz⟩ := lattice p a ha
  refine ⟨z-1,?_⟩
  rw [exp_monomial p a d hd,hz,← EReal.coe_sub,← EReal.coe_div]
  congr 1
  push_cast
  have hp : (1:Real)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hdp : (0:Real)<d := by exact_mod_cast hd
  field_simp [ne_of_gt (sub_pos.mpr hp),ne_of_gt hdp]
  <;> ring









end SharpSlope


namespace SharpUpper
abbrev R := Polynomial Rat
variable (p : Nat) [Fact p.Prime]
def v (a : R) : EReal := ⨅ l : Nat, SlopeValuation.rval p (a.coeff l) + (((l:ℝ)/((p:ℝ)-1):ℝ):EReal)
abbrev sl := SlopeOrdinary.slope (v p)
def E (a : R) : PowerSeries R := subst (C a * X) (PowerSeries.exp R)
def sub (x : Rat) (F : PowerSeries R) := subst (C (Polynomial.C x) * X^p) F
def W (F : PowerSeries R) (x : Rat) := E (Polynomial.C x * Polynomial.X) * sub p x F
abbrev M := SlopeValuation.R Empty Unit
def emb : R →+* M :=
  (Pi.constRingHom Unit (MvPolynomial (Option Empty) Rat)).comp
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
lemma v_emb (a : R) : SlopeValuation.v p (emb a) = v p a := by
  change SlopeValuation.v p (fun _ : Unit => SlopeUnivar.embed (Y:=Empty) a) = _
  rw [SlopeUnivar.v_embed]
  simp only [v, SlopeValuation.weight, mul_one_div]
lemma v_pv (a : R) : v p a = SlopeGaussBridge.pv p a := by
  simp only [v,SlopeGaussBridge.pv,SlopeValuation.rval,mul_one_div]
lemma bounds : SlopeOrdinary.Bounds (v p) where
  zero x := by rw [← v_emb, map_zero]; exact SlopeValuation.v_zero p x
  one := by rw [← v_emb,map_one]; exact SlopeValuation.v_one p
  neg a x h := by rw [← v_emb,map_neg,SlopeValuation.v_neg,v_emb]; exact h
  add a b x ha hb := by
    rw [← v_emb,map_add]; exact SlopeValuation.v_add p _ _ _ (by rwa [v_emb]) (by rwa [v_emb])
  mul a b x y ha hb := by
    rw [← v_emb,map_mul]; exact SlopeValuation.v_mul p _ _ _ _ (by rwa [v_emb]) (by rwa [v_emb])
lemma zero_top : v p 0 = ⊤ := by rw [← v_emb,map_zero]; exact SlopeExtendedBridge.v_zero_eq p
lemma ne_bot (a : R) : v p a ≠ ⊥ := by rw [← v_emb]; exact SlopeValuation.v_ne_bot p _
lemma scalar (q : Rat) (hq : q ≠ 0) (a : R) :
    v p (algebraMap Rat R q * a) = v p a + (((padicValRat p q:Int):ℝ):EReal) := by
  change v p (Polynomial.C q * a) = _
  rw [← v_emb]
  have he : emb (Polynomial.C q * a) = fun _ : Unit => MvPolynomial.C q * SlopeUnivar.embed (Y:=Empty) a := by
    funext l
    change SlopeUnivar.embed (Y:=Empty) (Polynomial.C q * a) = _
    exact SlopeUnivar.embed_C_mul q a
  rw [he,SlopeValuation.v_scalar p _ q hq]
  rw [← v_emb]
  rfl
lemma pow_eq (a : R) (k : Nat) (hk : 0 < k) :
    v p (a^k) = ((k:ℝ):EReal) * v p a := by
  by_cases ha : a = 0
  · rw [ha,zero_pow hk.ne',zero_top,EReal.mul_top_of_pos (by exact_mod_cast hk)]
  simp only [v_pv]
  exact SlopeGaussBridge.pv_pow_eq p (SlopeGauss.abv p) (SlopeGauss.c p)
    (SlopeGauss.c_pos p) (SlopeGauss.coeff_exp p) (SlopeGauss.abv_nonarch p) a ha k
lemma v_X : v p Polynomial.X = ((1/((p:ℝ)-1):ℝ):EReal) := by
  apply le_antisymm
  · exact (iInf_le _ 1).trans (by simp [SlopeValuation.rval])
  · apply le_iInf
    intro l
    by_cases hl : l = 1
    · subst l; simp [SlopeValuation.rval]
    · simp [Polynomial.coeff_X,hl,Ne.symm hl,SlopeValuation.rval]
lemma phase_slope (q : Rat) (hq : q ≠ 0) :
    sl p (E (Polynomial.C q * Polynomial.X)) = (((padicValRat p q:Int):ℝ):EReal) := by
  have h := (SlopeExp.asymptotic p (v p) (zero_top p) (ne_bot p)
    (fun a k hk => (pow_eq p a k hk).ge) (scalar p)
    (Polynomial.C q * Polynomial.X) (pow_eq p _) 1 Nat.one_pos).1
  change sl p (E (Polynomial.C q * Polynomial.X)) = _ 
  have he : sl p (E (Polynomial.C q * Polynomial.X)) = SlopeExp.bound p (v p) (Polynomial.C q * Polynomial.X) 1 := by
    simpa [SlopeOrdinary.slope,SlopeExp.normC,E] using h
  rw [he,SlopeExp.bound,show Polynomial.C q = algebraMap Rat R q from rfl,scalar p q hq,v_X]
  rw [← EReal.coe_add,← EReal.coe_sub,← EReal.coe_div]
  norm_num
lemma phase_const (a : R) : constantCoeff (E a) = 1 :=
  TCGIdentity.E_const (by simp)
lemma phase_inverse (q : Rat) : E (Polynomial.C q * Polynomial.X) * E (Polynomial.C (-q) * Polynomial.X) = 1 := by
  have h := TCGIdentity.E_recip (g := C (Polynomial.C q * Polynomial.X) * (X : PowerSeries R)) (by simp)
  simpa [E,TCGIdentity.E,map_neg,neg_mul] using h
lemma generic_sub {A : Type*} [CommRing A] (a : A) (d : Nat) (hd : 0 < d) (F : PowerSeries A) :
    subst (C a * (X : PowerSeries A)^d) F = subst (X^d : PowerSeries A) (rescale a F) := by
  have hX : HasSubst ((X : PowerSeries A)^d) := HasSubst.of_constantCoeff_zero' (by simp [Nat.ne_of_gt hd])
  have hA : HasSubst (a • (X : PowerSeries A)) := HasSubst.of_constantCoeff_zero' (by simp)
  have h : subst ((X : PowerSeries A)^d) (a • (X : PowerSeries A)) = C a * X^d := by
    rw [Algebra.smul_def, subst_mul hX, subst_X hX]
    change subst (X^d : PowerSeries A) (C a) * X^d = C a * X^d
    rw [subst_C]; rfl
  rw [← h, ← subst_comp_subst_apply hA hX, ← rescale_eq_subst]
lemma sub_eq (x : Rat) (F : PowerSeries R) :
    sub p x F = subst (X^p : PowerSeries R) (rescale (Polynomial.C x) F) :=
  generic_sub (Polynomial.C x) p (Fact.out (p:=p.Prime)).pos F
lemma sub_coeff (x : Rat) (F : PowerSeries R) (n : Nat) :
    coeff n (sub p x F) = if p ∣ n then Polynomial.C x^(n/p)*coeff (n/p) F else 0 := by
  rw [sub_eq,coeff_subst_X_pow (Fact.out (p := p.Prime)).ne_zero]
  split <;> simp [coeff_rescale,mul_comm]
lemma sub_const (x : Rat) (F : PowerSeries R) (hF : constantCoeff F = 1) :
    constantCoeff (sub p x F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,sub_coeff]; simp [coeff_zero_eq_constantCoeff,hF]
lemma good_sub_one (F : PowerSeries R) (b : ℝ) (h : SlopeOrdinary.good (v p) b F) :
    SlopeOrdinary.good (v p) (b/(p:ℝ)) (sub p 1 F) := by
  intro n hn
  rw [sub_coeff]
  split_ifs with hd
  · obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Fact.out (p:=p.Prime)).pos]
    simp only [map_one,one_pow,one_mul]
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have he : ((p*k:Nat):ℝ)*(b/(p:ℝ)) = k*b := by push_cast; field_simp [(show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero)]
    change ((((p*k:Nat):ℝ)*(b/(p:ℝ)):ℝ):EReal) ≤ _
    rw [he]
    exact h k hk
  · rw [zero_top]; exact le_top
lemma good_from_sub_p (F : PowerSeries R) (b : ℝ) (h : SlopeOrdinary.good (v p) b (sub p (p:Rat) F)) :
    SlopeOrdinary.good (v p) ((p:ℝ)*b-1) F := by
  intro n hn
  have h₁ := h (p*n) (Nat.mul_pos (Fact.out (p:=p.Prime)).pos hn)
  rw [sub_coeff,if_pos (dvd_mul_right p n),Nat.mul_div_cancel_left _ (Fact.out (p:=p.Prime)).pos,← map_pow] at h₁
  rw [show Polynomial.C ((p:Rat)^n) = algebraMap Rat R ((p:Rat)^n) from rfl,
    scalar p _ (pow_ne_zero _ (by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero)),
    padicValRat.pow,padicValRat.self (Fact.out (p:=p.Prime)).one_lt] at h₁
  simp only [mul_one, Int.cast_natCast] at h₁
  have hh : (((n:ℝ)*((p:ℝ)*b-1):ℝ):EReal) + ((n:ℝ):EReal) ≤ v p (coeff n F) + ((n:ℝ):EReal) := by
    rw [← EReal.coe_add]
    convert h₁ using 1 <;> congr 1 <;> push_cast <;> ring
  exact (EReal.addLECancellable_coe (n:ℝ)).add_le_add_iff_right.mp hh

lemma upper (F : PowerSeries R) (hF : constantCoeff F = 1) :
    min (sl p (W p F 1)) (sl p (W p F (p:Rat))) ≤ ((1/(p:ℝ):ℝ):EReal) := by
  by_contra! h
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hth : (1/(p:ℝ)) < 1 := (div_lt_one hp0).2 hp
  have htwo : ((1/(p:ℝ):ℝ):EReal) < min (min (sl p (W p F 1)) (sl p (W p F (p:Rat)))) (1:EReal) :=
    lt_min h (by exact_mod_cast hth)
  obtain ⟨b,hb,hbc⟩ := EReal.exists_between_coe_real htwo
  have hb' : 1/(p:ℝ) < b := EReal.coe_lt_coe_iff.mp hb
  have hb1 : b < 1 := by exact_mod_cast (lt_of_lt_of_le hbc (min_le_right _ _))
  have hW₁ : (b:EReal) ≤ sl p (W p F 1) := hbc.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hWp : (b:EReal) ≤ sl p (W p F (p:Rat)) := hbc.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hpq : (p:Rat) ≠ 0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  have hneg : sl p (E (Polynomial.C (-(p:Rat))*Polynomial.X)) = 1 := by
    rw [phase_slope p _ (neg_ne_zero.mpr hpq),padicValRat.neg,padicValRat.self (Fact.out (p:=p.Prime)).one_lt]; norm_num
  have hnegGood : SlopeOrdinary.good (v p) b (E (Polynomial.C (-(p:Rat))*Polynomial.X)) :=
    (SlopeOrdinary.slope_iff b _).1 (by change (b:EReal) ≤ sl p (E (Polynomial.C (-(p:Rat))*Polynomial.X)); rw [hneg]; exact_mod_cast hb1.le)
  have hprod := SlopeOrdinary.good_mul (bounds p) (F := W p F (p:Rat))
    (G := E (Polynomial.C (-(p:Rat))*Polynomial.X))
    (by simp [W,phase_const,sub_const p _ F hF]) (phase_const _)
    ((SlopeOrdinary.slope_iff b _).1 hWp) hnegGood
  have heq : W p F (p:Rat) * E (Polynomial.C (-(p:Rat))*Polynomial.X) = sub p (p:Rat) F := by
    unfold W
    rw [mul_right_comm,phase_inverse,one_mul]
  rw [heq] at hprod
  have hsub := good_sub_one p F _ (good_from_sub_p p F b hprod)
  let c := min b (((p:ℝ)*b-1)/p)
  have hc : 0 < c := by
    have hbpos : 0 < b := (div_pos (by norm_num) hp0).trans hb'
    have hmul : 1 < (p:ℝ)*b := by rw [mul_comm]; exact (div_lt_iff₀ hp0).1 hb'
    exact lt_min hbpos (div_pos (sub_pos.mpr hmul) hp0)
  have hc1 : (c:EReal) ≤ sl p (W p F 1) := (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans hW₁
  have hcsub : (c:EReal) ≤ sl p (sub p 1 F) := (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans
    ((SlopeOrdinary.slope_iff _ _).2 hsub)
  have hprod1 := SlopeOrdinary.good_mul (bounds p) (F := W p F 1)
    (G := invOfUnit (sub p 1 F) 1)
    (by simp [W,phase_const,sub_const p _ F hF]) (by simp)
    ((SlopeOrdinary.slope_iff c _).1 hc1)
    (SlopeOrdinary.good_inv (bounds p) (sub_const p _ F hF) ((SlopeOrdinary.slope_iff c _).1 hcsub))
  have heq1 : W p F 1 * invOfUnit (sub p 1 F) 1 = E Polynomial.X := by
    unfold W
    rw [mul_assoc,mul_invOfUnit _ _ (by simpa using sub_const p 1 F hF),mul_one,map_one,one_mul]
  rw [heq1] at hprod1
  have hh := (SlopeOrdinary.slope_iff c _).2 hprod1
  have hzero : sl p (E Polynomial.X) = 0 := by
    simpa using phase_slope p 1 one_ne_zero
  change (c:EReal) ≤ sl p (E Polynomial.X) at hh
  rw [hzero] at hh
  exact (not_le_of_gt hc) (by exact_mod_cast hh)




end SharpUpper


namespace SharpCp
open PowerSeries SharpSlope
variable (p : Nat) [Fact (Nat.Prime p)]
abbrev R := Polynomial Rat
abbrev R' := SlopeValuation.R PEmpty.{1} PUnit.{1}

theorem emb_C (x : Rat) : SharpSlope.emb (Polynomial.C x) = algebraMap Rat R' x := by
  funext l
  change SlopeUnivar.embed (Y:=PEmpty.{1}) (Polynomial.C x) = MvPolynomial.C x
  simp [SlopeUnivar.embed]

theorem emb_X : SharpSlope.emb Polynomial.X = TCGFactor.varpi (Y:=PEmpty.{1}) (L:=PUnit.{1}) := by
  funext l
  simp [SharpSlope.emb,SlopeUnivar.embed,TCGFactor.varpi]

theorem emb_U (x : Rat) :
    TCGIntegral.emb (fun _ : PUnit.{1} => MvPolynomial.C (σ:=PEmpty.{1}) x) =
      SharpSlope.emb (Polynomial.C x) := by
  rw [emb_C]
  funext l
  simp [TCGIntegral.emb]

theorem map_E (g : PowerSeries R) (hg : constantCoeff g = 0) :
    PowerSeries.map SharpSlope.emb (SharpSlope.E g) =
      TCGIdentity.E (PowerSeries.map SharpSlope.emb g) := by
  unfold SharpSlope.E TCGIdentity.E
  have h := PowerSeries.map_subst (h := SharpSlope.emb) (HasSubst.of_constantCoeff_zero hg) (PowerSeries.exp R)
  change PowerSeries.map SharpSlope.emb (subst g (PowerSeries.exp R)) =
    subst (PowerSeries.map SharpSlope.emb g) (PowerSeries.map SharpSlope.emb (PowerSeries.exp R)) at h
  rw [map_exp] at h
  exact h

theorem W_exp (x : Rat) :
    SharpSlope.W p (SharpSlope.Cp p) x =
      SharpSlope.E (C (Polynomial.C x * Polynomial.X) * X) *
      SharpSlope.E
        (C (Polynomial.C (1/(p:Rat))*Polynomial.X^p) * (C (Polynomial.C x) * X^p) +
          C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)) * (C (Polynomial.C x) * X^p)^p) := by
  unfold SharpSlope.W SharpSlope.Cp SharpSlope.E SharpSlope.linearLog
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have h1 : constantCoeff (C (Polynomial.C (1/(p:Rat))*Polynomial.X^p)*X +
      C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2))*X^p : PowerSeries R) = 0 := by
    simp [hp.ne']
  have h2 : constantCoeff (C (Polynomial.C x)*X^p : PowerSeries R) = 0 := by simp [hp.ne']
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero h1) (HasSubst.of_constantCoeff_zero h2)]
  rw [subst_add (HasSubst.of_constantCoeff_zero h2), subst_mul (HasSubst.of_constantCoeff_zero h2),
    subst_mul (HasSubst.of_constantCoeff_zero h2), subst_C, subst_C, subst_X (HasSubst.of_constantCoeff_zero h2), subst_pow (HasSubst.of_constantCoeff_zero h2), subst_X (HasSubst.of_constantCoeff_zero h2)]
  rfl

def tW (x : Rat) : PowerSeries R' :=
  let u := TCGFactor.varpi (Y:=PEmpty.{1}) (L:=PUnit.{1})
  let c := TCGIntegral.emb (fun _ : PUnit.{1} => MvPolynomial.C (σ:=PEmpty.{1}) x)
  TCGIdentity.E (C u * (C c * X)) *
    TCGIdentity.E (C (u ^ p * algebraMap Rat R' (1/(p:Rat))) * (C c * X^p) +
      C (u ^ (p^2) * algebraMap Rat R' (1/(p:Rat)^2)) * (C c * X^p)^p)

theorem map_W (x : Rat) : PowerSeries.map SharpSlope.emb (SharpSlope.W p (SharpSlope.Cp p) x) = tW p x := by
  rw [W_exp]
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  rw [map_mul, map_E _ (by simp), map_E _ (by simp [hp.ne'])]
  unfold tW
  simp only [map_add, map_mul, map_pow, map_C, map_X, emb_C, emb_X, emb_U]
  apply congrArg₂ (· * ·)
  · apply congrArg TCGIdentity.E
    ring
  · apply congrArg TCGIdentity.E
    ring

theorem nat_integral (x : Nat) :
    TCGIntegral.integral p (MvPolynomial.C (σ:=PEmpty.{1}) (x : Rat)) := by
  intro m
  rw [MvPolynomial.coeff_C]
  split
  · by_cases hx : x=0
    · simp [SlopeValuation.rval,hx]
    · simp [SlopeValuation.rval, show (x:Rat) ≠ 0 by exact_mod_cast hx]
  · simp [SlopeValuation.rval]

theorem x_congruent (x : Rat) (hx : x=1 ∨ x=(p:Rat)) :
    TCGIntegral.congruent p ((MvPolynomial.C (σ:=PEmpty.{1}) x)^p - MvPolynomial.C x) := by
  rw [← map_pow, ← map_sub]
  intro m
  rw [MvPolynomial.coeff_C]
  split
  · rcases hx with rfl|rfl
    · simp [SlopeValuation.rval]
    · have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hpow : p ≤ p^p := by exact Nat.le_self_pow hp.ne' p
      let n := p^p-p
      have hn : (n:Rat) = (p:Rat)^p-(p:Rat) := by dsimp [n]; rw [Nat.cast_sub hpow,Nat.cast_pow]
      have hdiv : p ∣ n := by
        dsimp [n]
        exact Nat.dvd_sub (dvd_pow_self _ hp.ne') (dvd_refl _)
      rw [← hn]
      by_cases hz : n=0
      · simp [SlopeValuation.rval,hz]
      · have hv : 1 ≤ multiplicity p n := one_le_multiplicity_of_dvd hz hdiv
        have hnz : (n:Rat) ≠ 0 := by exact_mod_cast hz
        unfold SlopeValuation.rval
        rw [if_neg hnz, padicValRat.of_nat]
        exact_mod_cast hv
  · simp [SlopeValuation.rval]

theorem tW_coeff (x : Rat) (hx : x=1 ∨ x=(p:Rat)) :
    ∀ (k : Nat) (l : PUnit.{1}) (m : Option PEmpty.{1} →₀ Nat), ((((k:Real)/(p:Real) - (m (none : Option PEmpty.{1}):Real)/((p:Real)-1)):Real):EReal) ≤
      SlopeValuation.rval p (AddMonoidAlgebra.coeff (coeff k (tW p x) l) m) := by
  let u : PUnit.{1} → MvPolynomial PEmpty.{1} Rat := fun _ => MvPolynomial.C x
  have hi : ∀ l, TCGIntegral.integral p (u l) := by
    intro l
    rcases hx with rfl|rfl
    · exact nat_integral p 1
    · exact nat_integral p p
  have hj : ∀ a : Fin 1, ∀ l, TCGIntegral.integral p ((fun _ : Fin 1 => u) a l) := fun _ => hi
  have hc : ∀ l, TCGIntegral.congruent p (u l ^ p - ∑ a : Fin 1, u l) := by
    intro l
    simp only [Fin.sum_univ_one]
    exact x_congruent p x hx
  have h := TwoCorrectionGhosts p PEmpty.{1} PUnit.{1} 1 u (fun _ => u) hi hj hc
  dsimp only at h
  intro k l m
  have hh := h.2 k l m
  simp only [Fin.prod_univ_one] at hh
  exact hh

theorem Cp_lower (x : Rat) (hx : x=1 ∨ x=(p:Rat)) :
    ((1/(p:Real)):EReal) ≤ SharpSlope.sl p (SharpSlope.W p (SharpSlope.Cp p) x) := by
  apply (SharpSlope.sl_iff p _ _).mpr
  intro n hn
  unfold SharpSlope.v
  apply le_iInf
  intro k
  have h := tW_coeff p x hx n PUnit.unit (Finsupp.single none k)
  rw [← map_W p x, coeff_map] at h
  change _ ≤ SlopeValuation.rval p (AddMonoidAlgebra.coeff (SlopeUnivar.embed (Y:=PEmpty.{1}) (coeff n (SharpSlope.W p (SharpSlope.Cp p) x))) (Finsupp.single none k)) at h
  rw [SlopeUnivar.coeff_single, Finsupp.single_eq_same] at h
  by_cases hz : (coeff n (SharpSlope.W p (SharpSlope.Cp p) x)).coeff k = 0
  · simp [hz]
  · unfold SlopeValuation.rval at h
    rw [if_neg hz] at h
    have hh := EReal.coe_le_coe_iff.mp h
    rw [if_neg hz, ← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    rw [one_mul, ← div_eq_mul_inv]
    linarith

end SharpCp

namespace SharpCp
open PowerSeries SharpSlope
variable (p : Nat) [Fact (Nat.Prime p)]

theorem log_E (G : PowerSeries R) (hG : constantCoeff G = 0) : logOf (SharpSlope.E G) = G := by
  unfold SharpSlope.E logOf
  have h := HasSubst.of_constantCoeff_zero hG
  have h2 := HasSubst.exp_sub_one (A:=R)
  have hsub : subst G (PowerSeries.exp R) - 1 = subst G (PowerSeries.exp R - 1) := by
    rw [subst_sub h, ← coe_substAlgHom h (R := R), map_one]
  rw [hsub, ← subst_comp_subst_apply h2 h]
  rw [show subst (PowerSeries.exp R - 1) (PowerSeries.log R) = X by exact logOf_exp R]
  exact subst_X h

theorem log_linear : logOf (SharpSlope.E (SharpSlope.linearLog p)) = SharpSlope.linearLog p :=
  log_E _ (by simp [SharpSlope.linearLog])

def CpLog : Polynomial R :=
  Polynomial.C (Polynomial.C (1/(p:Rat))*Polynomial.X^p) * Polynomial.X +
    Polynomial.C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)) * Polynomial.X^p

theorem Cp_const : constantCoeff (SharpSlope.Cp p) = 1 := by
  unfold SharpSlope.Cp SharpSlope.linearLog
  exact TCGIdentity.E_const (by simp [(Fact.out : Nat.Prime p).pos.ne'])

theorem log_Cp : logOf (SharpSlope.Cp p) = (CpLog p).toPowerSeries := by
  unfold SharpSlope.Cp
  rw [log_E _ (by simp [SharpSlope.linearLog,(Fact.out : Nat.Prime p).pos.ne'])]
  simp [CpLog, SharpSlope.linearLog]

theorem CpLog_degree : (CpLog p).degree = p := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hq : (1/(p:Rat)^2) ≠ 0 := by positivity
  have hq' : (1/(p:Rat)) ≠ 0 := by positivity
  have h1 : (Polynomial.C (1/(p:Rat)) * Polynomial.X^p : R) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hq') (pow_ne_zero _ Polynomial.X_ne_zero)
  have h2 : (Polynomial.C (1/(p:Rat)^2) * Polynomial.X^(p^2) : R) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hq) (pow_ne_zero _ Polynomial.X_ne_zero)
  unfold CpLog
  have hdeg1 : (Polynomial.C (Polynomial.C (1/(p:Rat))*Polynomial.X^p) * Polynomial.X : Polynomial R).degree = 1 := by
    rw [Polynomial.degree_C_mul h1, Polynomial.degree_X]
  have hdeg2 : (Polynomial.C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)) * Polynomial.X^p : Polynomial R).degree = p := by
    rw [Polynomial.degree_C_mul h2, Polynomial.degree_X_pow]
  rw [Polynomial.degree_add_eq_right_of_degree_lt]
  · exact hdeg2
  · rw [hdeg1,hdeg2]
    exact_mod_cast hp

end SharpCp

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]

lemma E_const (G : PowerSeries R) (hG : constantCoeff G = 0) : constantCoeff (E G) = 1 := by
  unfold E
  rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hG,constantCoeff_exp,map_one]

lemma E_log (F : PowerSeries R) (hF : constantCoeff F = 1) : E (logOf F) = F := by
  have hf : constantCoeff (F-1) = 0 := by simp [hF]
  let h := HasSubst.of_constantCoeff_zero' hf
  unfold E
  rw [logOf_eq,← subst_comp_subst_apply HasSubst.log h, subst_exp_log]
  rw [subst_add h,← coe_substAlgHom h (R:=R),map_one,coe_substAlgHom,subst_X h]
  ring

lemma log_E (G : PowerSeries R) (hG : constantCoeff G = 0) : logOf (E G) = G := by
  let h := HasSubst.of_constantCoeff_zero' hG
  have hs : HasSubst (PowerSeries.exp R-1) := HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_exp])
  unfold E
  rw [logOf_eq]
  have hh : subst G (PowerSeries.exp R-1) = subst G (PowerSeries.exp R)-1 := by rw [subst_sub h,← coe_substAlgHom h (R:=R),map_one]
  rw [← hh,← subst_comp_subst_apply hs h,subst_log_exp_sub_one,subst_X h]

lemma ghost_E (G : PowerSeries R) (hG : constantCoeff G = 0) (n : ℕ) :
    EneRatGhost.ghost (n+1) ⟨E G,E_const G hG⟩ = -((n+1:ℕ):R) * coeff (n+1) G := by
  unfold EneRatGhost.ghost E
  dsimp only
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hG),derivative_exp]
  have hi := mul_invOfUnit (E G) 1 (E_const G hG)
  change coeff (n+1) (-X*(E G*derivative G)*invOfUnit (E G) 1) = _
  rw [show -X*(E G*derivative G)*invOfUnit (E G) 1 =
    (-X*derivative G)*(E G*invOfUnit (E G) 1) by ring, hi,mul_one,neg_mul,map_neg,coeff_succ_X_mul,coeff_derivative]
  push_cast
  ring

def projector : EneDescent.W R := EneDescent.mapW (algebraMap Rat R) (AHMain.P p)

lemma projector_ghost (n : ℕ) :
    EneRatGhost.ghost (n+1) (projector p) = algebraMap Rat R (AHMain.ind p (n+1)) := by
  have hL : constantCoeff (AHProjector.logInd (AHMain.ind p)) = 0 := by
    rw [AHProjector.logInd_eq]
    exact EneRatGhost.logarithmicInput_const _
  have hc : constantCoeff (PowerSeries.map (algebraMap Rat R) (AHProjector.logInd (AHMain.ind p))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hL,map_zero]
  have he : projector p =
      (⟨E (PowerSeries.map (algebraMap Rat R) (AHProjector.logInd (AHMain.ind p))),E_const _ hc⟩ : EneRatGhost.W R) := by
    apply Subtype.ext
    change PowerSeries.map (algebraMap Rat R) (AHMain.P p).val = _
    rw [AHMain.P_exp p (Fact.out : p.Prime)]
    change MvPowerSeries.map (algebraMap Rat R) (subst (AHProjector.logInd (AHMain.ind p)) (PowerSeries.exp Rat)) = _
    erw [map_subst (HasSubst.of_constantCoeff_zero' hL),map_exp]
    rfl
  rw [he,ghost_E _ hc,coeff_map]
  rw [AHProjector.logInd_eq]
  change -((n+1:ℕ):R) * algebraMap Rat R (coeff (n+1) (EneRatGhost.logarithmicInput (fun n=>AHMain.ind p (n+1)))) = _
  rw [EneRatGhost.logarithmicInput,coeff_mk]
  simp only [map_neg, map_mul, Algebra.algebraMap_self, RingHom.id_apply]
  have hh := EneRatGhost.rat_cancel (R:=R) n
  rw [Nat.cast_succ]
  calc
    _ = algebraMap Rat R (AHMain.ind p (n+1)) *
       (algebraMap Rat R (1/((n+1:ℕ):Rat)) * ((n:R)+1)) := by ring
    _ = _ := by rw [hh,mul_one]

lemma projector_integral_coeff (n : ℕ) : (0:EReal) ≤ v p (coeff n (projector p).val) := by
  let q := coeff n (AHMain.P p).val
  change (0:EReal) ≤ v p (coeff n (PowerSeries.map (algebraMap Rat R) (AHMain.P p).val))
  rw [coeff_map]
  change (0:EReal) ≤ v p (Polynomial.C q)
  by_cases hq : q = 0
  · rw [hq,map_zero,SharpSlope.v_zero]; exact le_top
  · have hm := AHIntegral.integralP_map (p:=p) (AHMain.P p).val (fun n=>AHMain.P_prefix p n n le_rfl)
    have hn := congrArg (coeff n) hm
    rw [coeff_map,coeff_map] at hn
    change ((coeff n (AHIntegral.integralP (p:=p)).val : PadicInt p):Padic p) = (q:Padic p) at hn
    have hnorm : ‖(q:Padic p)‖ ≤ 1 := by rw [← hn]; exact PadicInt.norm_le_one _
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hq] at hnorm
    have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hval : 0 ≤ padicValRat p q := by
      have hnorm' : (p:ℝ)^(-(padicValRat p q)) ≤ 1 := by simpa only [Rat.cast_zpow,Rat.cast_natCast] using hnorm
      rw [← zpow_zero (p:ℝ), zpow_le_zpow_iff_right₀ hp] at hnorm'
      omega
    rw [show Polynomial.C q = Polynomial.C q * Polynomial.X^0 by simp,SharpSlope.monomial p q hq]
    simp
    exact_mod_cast hval

lemma projector_good (F : EneDescent.W R) (b : ℝ) (h : SlopeStar.Good (v p) b F.val) :
    SlopeStar.Good (v p) b (EneMain.P R (projector p) F).val := by
  have B := SharpSlope.bounds p
  have hP : SlopeStar.Good (v p) 0 (projector p).val := by
    intro n hn
    simpa using projector_integral_coeff p n
  have hh := SlopeStar.star_good (v p) B.zero B.one (fun x a h => B.neg a x h) (fun x y a b h₁ h₂ => B.mul a b x y h₁ h₂)
    (fun b F G => SlopeOrdinary.good_mul B)
    (fun b F h => (SlopeOrdinary.good_eCoord B F.property).mp h) 0 b (projector p) F hP h
  rw [SlopeStar.chosen_mul,zero_add] at hh
  exact hh
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]

lemma E_add (G H : PowerSeries R) (hG : constantCoeff G=0) (hH : constantCoeff H=0) :
    E (G+H) = E G*E H := by
  let F₁ : EneRatGhost.W R := ⟨E (G+H),E_const _ (by simp [hG,hH])⟩
  let F₂ : EneRatGhost.W R := ⟨E G*E H,by simp [E_const G hG,E_const H hH]⟩
  have he : F₁=F₂ := by
    apply EneRatGhost.ghostSequence_injective
    funext n
    change EneRatGhost.ghost (n+1) F₁ = EneRatGhost.ghost (n+1) F₂
    rw [show F₁ = (⟨E (G+H),E_const _ (by simp [hG,hH])⟩ : EneRatGhost.W R) from rfl,ghost_E _ (by simp [hG,hH])]
    change _ = EnePair.ghost (n+1) (E G*E H)
    rw [EnePair.ghost_mul _ _ _ (E_const G hG) (E_const H hH)]
    change _ = EneRatGhost.ghost (n+1) ⟨E G,E_const G hG⟩ +
      EneRatGhost.ghost (n+1) ⟨E H,E_const H hH⟩
    rw [ghost_E,ghost_E,map_add] <;> try assumption
    ring
  exact congrArg Subtype.val he

lemma E_subst (G H : PowerSeries R) (hG : constantCoeff G=0) (hH : constantCoeff H=0) :
    subst H (E G) = E (subst H G) := by
  unfold E
  exact subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hG) (HasSubst.of_constantCoeff_zero' hH) _

lemma degree_lt_coeff_zero (L : Polynomial R) (hL : L.degree < (p:WithBot ℕ)) (n : ℕ) (hn : p≤n) :
    L.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hL.trans_le (by exact_mod_cast hn))

lemma pow_divisors (n : ℕ) (hn : 0<n) (h : ∃ a, n=p^a) (hnp : n≠1) (hnq : n≠p) :
    ∃ m : ℕ, p≤m ∧ n=p*m := by
  obtain ⟨a,rfl⟩ := h
  cases a with
  | zero => simp at hnp
  | succ a =>
    cases a with
    | zero => simp at hnq
    | succ a =>
      refine ⟨p^(a+1),?_,?_⟩
      · exact Nat.le_pow (by omega)
      · rw [pow_succ,mul_comm]

lemma low_coeff (L : Polynomial R) (hL : L.degree < (p:WithBot ℕ)) (n : ℕ)
    (hn : 0<n) (h : ∃ a, n=p^a) :
    coeff n (C Polynomial.X * X + SharpUpper.sub p 1 (Polynomial.toPowerSeries L)) =
      coeff n (C Polynomial.X * X + C (L.coeff 1) * X^p) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [map_add,map_add]
  congr 1
  rw [SharpUpper.sub_coeff]
  by_cases hn1 : n=1
  · subst n
    have hnd : ¬p ∣ 1 := by exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simp [hnd,coeff_C_mul,coeff_X_pow,show p≠1 by omega,show 1≠p by omega]
  · by_cases hnp : n=p
    · subst n
      simp [Nat.div_self (show p>0 by omega),coeff_C_mul,coeff_X_pow]
    · obtain ⟨m,hm,he⟩ := pow_divisors p n hn h hn1 hnp
      have hdiv : p ∣ n := ⟨m,he⟩
      have hquot : n/p=m := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
      rw [if_pos hdiv,hquot]
      simp [degree_lt_coeff_zero p L hL m hm,coeff_C_mul,coeff_X_pow,hnp]
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]

lemma project_sl (F : EneDescent.W R) :
    sl p F.val ≤ sl p (EneMain.P R (projector p) F).val := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hh
  apply (not_le_of_gt hb)
  apply (SharpSlope.sl_iff p b _).mpr
  exact projector_good p F b ((SharpSlope.sl_iff p b _).mp hb'.le)

lemma project_low (F : EneDescent.W R) (L : Polynomial R)
    (hL : logOf F.val = Polynomial.toPowerSeries L)
    (hdeg : L.degree < (p:WithBot ℕ)) :
    (EneMain.P R (projector p)
      ⟨SharpUpper.W p F.val 1,by
        unfold SharpUpper.W; rw [map_mul,SharpUpper.phase_const,SharpUpper.sub_const p _ _ F.property,mul_one]⟩).val =
    E (C Polynomial.X * X + C (L.coeff 1) * X^p) := by
  let A := C (Polynomial.X : R)*X
  let B := SharpUpper.sub p 1 (Polynomial.toPowerSeries L)
  have hA : constantCoeff A=0 := by simp [A]
  have hL0 : constantCoeff (Polynomial.toPowerSeries L)=0 := by rw [← hL]; exact constantCoeff_logOf F.property
  have hB : constantCoeff B=0 := by
    unfold B SharpUpper.sub
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero (by simp [← constantCoeff_eq,(Fact.out : p.Prime).ne_zero]),hL0,map_zero]
  have hW : SharpUpper.W p F.val 1 = E (A+B) := by
    unfold SharpUpper.W SharpUpper.E
    rw [map_one,one_mul,← E_log F.val F.property,hL]
    unfold B SharpUpper.sub
    rw [E_subst _ _ hL0 (by simp [(Fact.out : p.Prime).ne_zero])]
    exact (E_add A B hA hB).symm
  have hC : constantCoeff (A+C (L.coeff 1)*X^p)=0 := by simp [A,(Fact.out : p.Prime).ne_zero]
  let W' : EneDescent.W R := ⟨E (A+B),E_const _ (by simp [hA,hB])⟩
  let P' := EneMain.P R (projector p) W'
  have he : P' = (⟨E (A+C (L.coeff 1)*X^p),E_const _ hC⟩ : EneRatGhost.W R) := by
    apply EneRatGhost.ghostSequence_injective
    funext n
    change EneDescent.ghost (n+1) P' = _
    rw [show P' = EneMain.P R (projector p) W' from rfl,EneMain.pg R _ (by omega)]
    change EneRatGhost.ghost (n+1) (projector p) * EneRatGhost.ghost (n+1) W' = _
    change _ = EneRatGhost.ghost (n+1) (⟨E (A+C (L.coeff 1)*X^p),E_const _ hC⟩ : EneRatGhost.W R)
    rw [projector_ghost,show W' = (⟨E (A+B),E_const _ (by simp [hA,hB])⟩ : EneRatGhost.W R) from rfl,ghost_E _ (by simp [hA,hB]),ghost_E _ hC]
    by_cases hpow : ∃ a : ℕ, n+1=p^a
    · simp [AHMain.ind,hpow,low_coeff p L hdeg (n+1) (by omega) hpow,A,B]
    · have h1 : n+1≠1 := fun h=>hpow ⟨0,by simpa using h⟩
      have hp : n+1≠p := fun h=>hpow ⟨1,by simpa using h⟩
      simp [AHMain.ind,hpow,A,coeff_C_mul,coeff_X,coeff_X_pow,h1,hp,coeff_C,show n≠0 by omega]
  have hWW : (⟨SharpUpper.W p F.val 1,by
        unfold SharpUpper.W; rw [map_mul,SharpUpper.phase_const,SharpUpper.sub_const p _ _ F.property,mul_one]⟩ : EneDescent.W R) = W' :=
    Subtype.ext hW
  rw [hWW]
  exact congrArg Subtype.val he
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]

lemma slope_quotient_bound (delta a : R) (D : PowerSeries R)
    (hD : constantCoeff D=1)
    (hDlow : ((1/(p:ℝ):ℝ):EReal) ≤ sl p D)
    (ha : sl p (E (C a * X^(p^2))) = (((p:ℝ)-1)/(p:ℝ)^2:ℝ)) :
    sl p (D * (E (C delta*X^p) * E (C a*X^(p^2)))) ≤ ((((p:ℝ)-1)/(p:ℝ)^2:ℝ):EReal) := by
  let U := E (C delta*X^p)
  let V := E (C a*X^(p^2))
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hU : constantCoeff U=1 := E_const _ (by simp [(Fact.out : p.Prime).ne_zero])
  have hV : constantCoeff V=1 := E_const _ (by simp [(Fact.out : p.Prime).ne_zero])
  have hneq : sl p U ≠ sl p V := by
    change sl p (E (C delta*X^p)) ≠ _
    rw [ha]
    by_cases hd : delta=0
    · rw [hd,SharpSlope.exp_monomial p _ _ (Fact.out : p.Prime).pos,SharpSlope.v_zero]
      rw [EReal.top_sub_coe,EReal.top_div_of_pos_ne_top (by exact_mod_cast (show (0:ℝ)<p by linarith)) (EReal.coe_ne_top _)]; simp
    · obtain ⟨z,hz⟩ := SharpSlope.exp_lattice p delta hd p (Fact.out : p.Prime).pos
      rw [hz]
      exact_mod_cast SharpSlope.correction_not_lattice p z
  have hUV : sl p (U*V) ≤ sl p V := by
    rcases lt_or_gt_of_ne hneq with h|h
    · rw [SharpSlope.mul_lt_exact p U V hU hV h]; exact h.le
    · rw [mul_comm U V,SharpSlope.mul_lt_exact p V U hV hU h]
  have hstrict : sl p V < sl p D := by
    apply lt_of_lt_of_le _ hDlow
    change sl p (E (C a*X^(p^2))) < _
    rw [ha]
    exact EReal.coe_lt_coe_iff.mpr (by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith)
  rw [mul_comm D, SharpSlope.mul_lt_exact p (U*V) D (by simp [hU,hV]) hD (hUV.trans_lt hstrict)]
  exact hUV.trans (by exact le_of_eq ha)

lemma quotient_log_identity (b : R) :
    E (C Polynomial.X * X + C b * X^p) =
      E (C Polynomial.X * X + C (Polynomial.C (1/(p:Rat)) * Polynomial.X^p)*X^p +
        C (Polynomial.C (1/(p:Rat)^2) * Polynomial.X^(p^2))*X^(p^2)) *
      (E (C (b-Polynomial.C (1/(p:Rat))*Polynomial.X^p)*X^p) *
        E (C (-(Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)))*X^(p^2))) := by
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  rw [← E_add _ _ (by simp [hp]) (by simp [hp]),← E_add _ _ (by simp [hp]) (by simp [hp])]
  congr 1
  rw [map_sub,map_neg]
  ring
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]
def cpLog : Polynomial R :=
  Polynomial.C (Polynomial.C (1/(p:Rat))*Polynomial.X^p) * Polynomial.X +
    Polynomial.C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)) * Polynomial.X^p

lemma cpLog_degree : (cpLog p).degree = (p:WithBot ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  have hc : (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2) : R) ≠ 0 := by
    apply mul_ne_zero
    · simp [show (p:Rat)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero]
    · exact pow_ne_zero _ Polynomial.X_ne_zero
  unfold cpLog
  have h1 : (Polynomial.C (Polynomial.C (1/(p:Rat))*Polynomial.X^p)*Polynomial.X : Polynomial R).degree ≤ 1 := by
    exact Polynomial.degree_C_mul_X_le (Polynomial.C (1/(p:Rat))*Polynomial.X^p : R)
  have h2 : (Polynomial.C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2))*Polynomial.X^p : Polynomial R).degree = p := Polynomial.degree_C_mul_X_pow p hc
  rw [Polynomial.degree_add_eq_right_of_degree_lt (h1.trans_lt (by rw [h2]; exact_mod_cast (show 1<p by omega))),h2]

lemma least_degree (hbound : ∀ (F : EneDescent.W R) (L : Polynomial R),
    logOf F.val = Polynomial.toPowerSeries L → L.degree < (p:WithBot ℕ) →
      sl p (SharpUpper.W p F.val 1) ≤ ((((p:ℝ)-1)/(p:ℝ)^2:ℝ):EReal))
    (hCp : min (sl p (SharpUpper.W p (SharpSlope.Cp p) 1))
      (sl p (SharpUpper.W p (SharpSlope.Cp p) (p:Rat))) = ((1/(p:ℝ):ℝ):EReal)) :
    IsLeast {d : WithBot ℕ | ∃ (F : EneDescent.W R) (L : Polynomial R),
      logOf F.val = Polynomial.toPowerSeries L ∧ L.degree=d ∧
      min (sl p (SharpUpper.W p F.val 1)) (sl p (SharpUpper.W p F.val (p:Rat))) =
        ((1/(p:ℝ):ℝ):EReal)} (p:WithBot ℕ) := by
  have hform : Polynomial.toPowerSeries (cpLog p) =
    SharpSlope.linearLog p + C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2))*X^p := by
    change ((cpLog p : Polynomial R):PowerSeries R) = _
    unfold cpLog SharpSlope.linearLog
    simp
  have h0 : constantCoeff (Polynomial.toPowerSeries (cpLog p)) = 0 := by
    rw [hform]; simp [SharpSlope.linearLog,(Fact.out : p.Prime).ne_zero]
  refine ⟨?_,?_⟩
  · refine ⟨⟨E (Polynomial.toPowerSeries (cpLog p)),E_const _ h0⟩,cpLog p,log_E _ h0,cpLog_degree p,?_⟩
    change min (sl p (SharpUpper.W p (E (Polynomial.toPowerSeries (cpLog p))) 1))
      (sl p (SharpUpper.W p (E (Polynomial.toPowerSeries (cpLog p))) (p:Rat))) = _
    rw [hform]
    exact hCp
  · intro d hd
    obtain ⟨F,L,hlog,hdeg,hsl⟩ := hd
    by_contra! h
    have hb := hbound F L hlog (hdeg ▸ h : L.degree < (p:WithBot ℕ))
    have hm : ((1/(p:ℝ):ℝ):EReal) ≤ sl p (SharpUpper.W p F.val 1) := by
      rw [←hsl]; exact min_le_left .. 
    have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hh : (((p:ℝ)-1)/(p:ℝ)^2:ℝ) < 1/(p:ℝ) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hh)) (hm.trans hb)
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]
def denomLog : PowerSeries R :=
  C Polynomial.X * X + C (Polynomial.C (1/(p:Rat)) * Polynomial.X^p)*X^p +
        C (Polynomial.C (1/(p:Rat)^2) * Polynomial.X^(p^2))*X^(p^2)
lemma denom_eq : SharpUpper.W p (SharpSlope.Cp p) 1 = E (denomLog p) := by
  let G := SharpSlope.linearLog p + C (Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2))*X^p
  let H := (X:R⟦X⟧)^p
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  have hG : constantCoeff G = 0 := by simp [G,SharpSlope.linearLog,hp]
  have hH : constantCoeff H = 0 := by simp [H,hp]
  have hs : HasSubst H := HasSubst.of_constantCoeff_zero' hH
  change SharpUpper.E (Polynomial.C 1 * Polynomial.X) * SharpUpper.sub p 1 (E G) = _
  unfold SharpUpper.E SharpUpper.sub
  simp only [map_one,one_mul]
  rw [E_subst G H hG hH]
  change E (C Polynomial.X*X)*E (subst H G) = _
  rw [← E_add _ _ (by simp) (by
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hH,hG,map_zero])]
  unfold denomLog
  congr 1
  unfold G SharpSlope.linearLog
  rw [subst_add hs,subst_mul hs,subst_C,subst_X hs,subst_mul hs,subst_C,subst_pow hs,subst_X hs]
  change _ + (C _ * (X^p) + C _ * (X^p)^p) = _
  rw [← pow_mul,pow_two]
  ring

lemma neg_correction_slope :
    sl p (E (C (-(Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2)))*X^(p^2))) =
      ((((p:ℝ)-1)/(p:ℝ)^2:ℝ):EReal) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpq : (p:Rat)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [SharpSlope.exp_monomial p _ _ (pow_pos (Fact.out : p.Prime).pos _)]
  rw [← neg_mul,← map_neg,SharpSlope.monomial p _ (neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero _ hpq)))]
  rw [padicValRat.neg,padicValRat.div one_ne_zero (pow_ne_zero _ hpq),padicValRat.one,padicValRat.pow,padicValRat.self (Fact.out : p.Prime).one_lt]
  push_cast
  rw [← EReal.coe_neg,← EReal.coe_add,← EReal.coe_sub]
  have hd : (↑p:EReal)^2 = (((p:ℝ)^2 : ℝ):EReal) := (EReal.coe_pow (p:ℝ) 2).symm
  rw [hd,← EReal.coe_div,EReal.coe_eq_coe_iff]
  field_simp
  ring

lemma degree_bound (F : EneDescent.W R) (L : Polynomial R)
    (hL : logOf F.val = Polynomial.toPowerSeries L)
    (hdeg : L.degree < (p:WithBot ℕ))
    (hCp : ((1/(p:ℝ):ℝ):EReal) ≤ sl p (SharpUpper.W p (SharpSlope.Cp p) 1)) :
    sl p (SharpUpper.W p F.val 1) ≤ ((((p:ℝ)-1)/(p:ℝ)^2:ℝ):EReal) := by
  let G : EneDescent.W R := ⟨SharpUpper.W p F.val 1,by unfold SharpUpper.W; rw [map_mul,SharpUpper.phase_const,SharpUpper.sub_const p _ _ F.property,mul_one]⟩
  have h := project_sl p G
  have he := project_low p F L hL hdeg
  change sl p (SharpUpper.W p F.val 1) ≤ sl p (EneMain.P R (projector p) G).val at h
  rw [he,quotient_log_identity p (L.coeff 1)] at h
  apply h.trans
  apply slope_quotient_bound p _ _ (E (denomLog p)) (E_const _ (by simp [denomLog,(Fact.out : p.Prime).ne_zero]))
  · rwa [← denom_eq p]
  · exact neg_correction_slope p
end SharpDegree

namespace SharpDegree
open PowerSeries
open SharpSlope (R v sl E)
variable (p : ℕ) [Fact p.Prime]
lemma linear_eq (hCp : ((1/(p:ℝ):ℝ):EReal) ≤ sl p (SharpUpper.W p (SharpSlope.Cp p) 1)) :
    sl p (SharpUpper.W p (E (SharpSlope.linearLog p)) 1) = ((((p:ℝ)-1)/(p:ℝ)^2:ℝ):EReal) := by
  let b : R := Polynomial.C (1/(p:Rat))*Polynomial.X^p
  let a : R := -(Polynomial.C (1/(p:Rat)^2)*Polynomial.X^(p^2))
  have hp : p≠0 := (Fact.out : p.Prime).ne_zero
  have h : SharpUpper.W p (E (SharpSlope.linearLog p)) 1 = E (C Polynomial.X*X+C b*X^p) := by
    have hL : constantCoeff (SharpSlope.linearLog p)=0 := by simp [SharpSlope.linearLog]
    have hX : HasSubst ((X:R⟦X⟧)^p) := HasSubst.of_constantCoeff_zero' (by simp [hp])
    unfold SharpUpper.W SharpUpper.E SharpUpper.sub
    simp only [map_one,one_mul]
    rw [E_subst _ _ hL (by simp [hp])]
    change E (C Polynomial.X*X)*E (subst (X^p) (SharpSlope.linearLog p)) = _
    unfold SharpSlope.linearLog
    rw [subst_mul hX,subst_C,subst_X hX,← E_add _ _ (by simp) (by simp [hp])]
    rfl
  rw [h,quotient_log_identity p b]
  change sl p (E (denomLog p) * (E (C (b-b)*X^p)*E (C a*X^(p^2)))) = _
  rw [sub_self,map_zero,zero_mul]
  have hz : E (0:PowerSeries R)=1 := by
    unfold E
    rw [subst_zero_eq_C_constantCoeff,constantCoeff_exp,map_one,map_one]
  rw [hz,one_mul]
  have hD : constantCoeff (E (denomLog p))=1 := E_const _ (by simp [denomLog,hp])
  have hV : constantCoeff (E (C a*X^(p^2)))=1 := E_const _ (by simp [hp])
  have hs : sl p (E (C a*X^(p^2))) < sl p (E (denomLog p)) := by
    have hpR : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [show sl p (E (C a*X^(p^2))) = _ from neg_correction_slope p, ← denom_eq p]
    apply lt_of_lt_of_le _ hCp
    exact EReal.coe_lt_coe_iff.mpr (by apply (div_lt_div_iff₀ (by positivity) (by positivity)).2; nlinarith)
  rw [mul_comm,SharpSlope.mul_lt_exact p _ _ hV hD hs]
  exact neg_correction_slope p
end SharpDegree


theorem OptimalSlopeAndLeastLogarithmicDegree : (
∀ (p : Nat) [Fact (Nat.Prime p)],
  let R := Polynomial Rat
  let varpi : R := Polynomial.X
  let S : PowerSeries R := PowerSeries.X
  let SeriesOne := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let rationalValuation (q : Rat) : EReal :=
    if q = 0 then ⊤ else ((padicValRat p q : Int) : Real)
  let weightedValuation (f : R) : EReal :=
    ⨅ l : Nat,
      rationalValuation (AddMonoidAlgebra.coeff f l) +
        (((l : Real) / ((p : Real) - 1)) : EReal)
  let slope (G : PowerSeries R) : EReal :=
    ⨅ n : Nat, weightedValuation (PowerSeries.coeff (n + 1) G) /
      (((n + 1 : Nat) : Real) : EReal)
  let formalExp (G : PowerSeries R) : PowerSeries R :=
    PowerSeries.subst (S := R) G (PowerSeries.exp R)
  let W (F : PowerSeries R) (x : Rat) : PowerSeries R :=
    formalExp (PowerSeries.C (Polynomial.C x * varpi) * S) *
      PowerSeries.subst (S := R) (PowerSeries.C (Polynomial.C x) * S ^ p) F
  let twoPointSlope (F : PowerSeries R) : EReal :=
    min (slope (W F 1)) (slope (W F (p : Rat)))
  let linearLog : PowerSeries R :=
    PowerSeries.C (Polynomial.C (1 / (p : Rat)) * varpi ^ p) * S
  let Cp : PowerSeries R :=
    formalExp (linearLog +
      PowerSeries.C (Polynomial.C (1 / (p : Rat) ^ 2) * varpi ^ (p ^ 2)) * S ^ p)
  let universalSlope : EReal := ((1 / (p : Real) : Real) : EReal)
  let lowerDegreeBound : EReal := ((((p : Real) - 1) / (p : Real) ^ 2 : Real) : EReal)
  (∀ F : SeriesOne, twoPointSlope F.val ≤ universalSlope) ∧
  twoPointSlope Cp = universalSlope ∧
  (∀ (F : SeriesOne) (L : Polynomial R),
    PowerSeries.logOf F.val = Polynomial.toPowerSeries L →
    Polynomial.degree L < (p : WithBot Nat) →
    slope (W F.val 1) ≤ lowerDegreeBound) ∧
  slope (W (formalExp linearLog) 1) = lowerDegreeBound ∧
  IsLeast
    {d : WithBot Nat | ∃ (F : SeriesOne) (L : Polynomial R),
      PowerSeries.logOf F.val = Polynomial.toPowerSeries L ∧
      Polynomial.degree L = d ∧ twoPointSlope F.val = universalSlope}
    (p : WithBot Nat)
) :=
(by
  intro p hp
  dsimp only
  have hCp1 := SharpCp.Cp_lower p 1 (Or.inl rfl)
  have hCpp := SharpCp.Cp_lower p (p : Rat) (Or.inr rfl)
  have hCp : min (SharpSlope.sl p (SharpSlope.W p (SharpSlope.Cp p) 1))
      (SharpSlope.sl p (SharpSlope.W p (SharpSlope.Cp p) (p:Rat))) =
      (((1/(p:Real)):Real):EReal) := by
    apply le_antisymm
    · exact SharpUpper.upper p _ (SharpCp.Cp_const p)
    · exact le_min hCp1 hCpp
  refine ⟨fun F => SharpUpper.upper p F.val F.property,hCp,?_,?_,?_⟩
  · intro F L hlog hdeg
    exact SharpDegree.degree_bound p F L hlog hdeg hCp1
  · exact SharpDegree.linear_eq p hCp1
  · exact SharpDegree.least_degree p (fun F L hlog hdeg => SharpDegree.degree_bound p F L hlog hdeg hCp1) hCp
)
