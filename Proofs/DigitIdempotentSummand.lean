import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Expand
import Proofs.EneRingOverArbitraryBase
import Proofs.ArtinHasseEneProjector
import Proofs.DigitSummandCoefficientDetermination

set_option maxHeartbeats 2000000

noncomputable section
open PowerSeries
set_option maxHeartbeats 2000000
/- Proposition 2.3, original paper.tex 580–614. The actual quotient of the chosen eñe ring transfers to the literal fixed-point polynomial subtype; prime-field ordinary powers, cardinal injection and Frobenius expansion recover the exact isomorphism. OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2 Apache-2.0 LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64; actual Price/ProductFormula.lean ColdPrice.Sample.av_map (blob 37b7e42d2e539c90ef4318692a4a08b0902fd55d) inspired transported interface; Main.lean blob 647e16bc70d89ee5466093b564b7050b7d869db9 inspired independent adapter decomposition; Primes/Dirichlet.lean blob ddf062910c7a23d029ef8c76e172d69ebbb83e6c HasResidues/PrimeAnalytic inspired isolating finite algebra from analytic prime weights. No OAI proof supplier imported or assumed. -/
namespace DISRing
open PowerSeries
variable (q : Nat) (hq : Nat.Prime q)
variable [Fact (Nat.Prime q)]
abbrev W (R : Type) [CommRing R] := EneDescent.W R
local instance en (R : Type) [CommRing R] : CommRing (W R) := DSCDTrunc.eneRing R
variable {k : Type} [Field k] [Algebra (ZMod q) k]
def E (k : Type) [Field k] [Algebra (ZMod q) k] : W k := EneDescent.mapW (algebraMap (ZMod q) k) (DSCDProjector.chosenD q hq)
theorem idem : E q hq k * E q hq k = E q hq k := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  exact AHProjector.idem_map (algebraMap (ZMod q) k) (DSCDProjector.chosenD q hq) hs.2.2.2.2.2.2.2.2
abbrev trunc (N : Nat) (F : W k) := DSCDTrunc.trunc (q^N) F
def H (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat) :=
  {U : Polynomial k // ∃ F : W k, trunc q N F = U ∧ trunc q N (E q hq k * F) = U}
def projRaw (N : Nat) (F : W k) : H q hq k N := ⟨trunc q N (E q hq k * F), E q hq k * F, rfl, by rw [←mul_assoc,idem q hq]⟩
theorem projRaw_surj (N : Nat) : Function.Surjective (projRaw q hq (k:=k) N) := by
  rintro ⟨U,F,_,h⟩
  exact ⟨F,Subtype.ext h⟩
def I (N : Nat) : Ideal (W k) where
  carrier := {F | trunc q N (E q hq k * F) = trunc q N (0 : W k)}
  zero_mem' := by simp
  add_mem' := by
    intro F G hF hG
    change trunc q N (E q hq k * (F+G)) = trunc q N (0:W k)
    rw [mul_add]
    have hh := DSCDTrunc.add_congr (q^N) (E q hq k * F) (E q hq k * G) 0 0 hF hG
    simpa only [add_zero] using hh
  smul_mem' := by
    intro c F hF
    change trunc q N (E q hq k * (c*F)) = trunc q N (0:W k)
    rw [mul_left_comm]
    have hh := DSCDTrunc.mul_congr (q^N) c (E q hq k * F) c 0 rfl hF
    simpa only [mul_zero] using hh
theorem mem_I (N : Nat) (F : W k) : F ∈ I q hq N ↔ trunc q N (E q hq k * F) = trunc q N (0:W k) := Iff.rfl
theorem proj_eq_iff (N : Nat) (F G : W k) : projRaw q hq N F = projRaw q hq N G ↔ F-G ∈ I q hq N := by
  rw [mem_I,mul_sub]
  constructor
  · intro h
    have hh : trunc q N (E q hq k * F) = trunc q N (E q hq k * G) := congrArg Subtype.val h
    simpa only [sub_self] using DSCDTrunc.sub_congr (q^N) (E q hq k*F) (E q hq k*G) (E q hq k*G) (E q hq k*G) hh rfl
  · intro h
    have hh := DSCDTrunc.add_congr (q^N) (E q hq k*F-E q hq k*G) (E q hq k*G) 0 (E q hq k*G) h rfl
    apply Subtype.ext
    change trunc q N (E q hq k*F) = trunc q N (E q hq k*G)
    simpa only [sub_add_cancel,zero_add] using hh
abbrev Q (N : Nat) := (W k) ⧸ I q hq N
def quotMap (N : Nat) (z : Q q hq (k:=k) N) : H q hq k N := projRaw q hq N (Quotient.out z)
theorem quotMap_mk (N : Nat) (F : W k) : quotMap q hq N (Ideal.Quotient.mk (I q hq N) F) = projRaw q hq N F := by
  apply (proj_eq_iff q hq N _ _).2
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (Ideal.Quotient.mk_out _)
theorem quotMap_bij (N : Nat) : Function.Bijective (quotMap q hq (k:=k) N) := by
  constructor
  · intro a b hab
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [quotMap_mk,quotMap_mk] at hab
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ((proj_eq_iff q hq N _ _).1 hab)
  · intro U
    obtain ⟨F,rfl⟩ := projRaw_surj q hq N U
    exact ⟨Ideal.Quotient.mk _ F,quotMap_mk q hq N F⟩
def equiv (N : Nat) : Q q hq (k:=k) N ≃ H q hq k N := Equiv.ofBijective _ (quotMap_bij q hq N)
def actualRing (N : Nat) : CommRing (H q hq k N) := (equiv q hq N).symm.commRing
def project (N : Nat) : letI := actualRing q hq (k:=k) N; W k →+* H q hq k N := by
  letI := actualRing q hq (k:=k) N
  exact ((equiv q hq N).symm.ringEquiv.symm.toRingHom).comp (Ideal.Quotient.mk _)
theorem project_eq (N : Nat) (F : W k) : (project q hq N F).val = trunc q N (E q hq k*F) := by
  change (quotMap q hq N (Ideal.Quotient.mk _ F)).val = _
  rw [quotMap_mk]; rfl
theorem project_congr (N : Nat) (F G : W k) (h : trunc q N F = trunc q N G) : project q hq N F = project q hq N G := by
  apply Subtype.ext
  rw [project_eq,project_eq]
  exact DSCDTrunc.mul_congr (q^N) _ _ _ _ rfl h
theorem one_val (N : Nat) : letI := actualRing q hq (k:=k) N; (1 : H q hq k N).val = trunc q N (E q hq k) := by
  letI := actualRing q hq (k:=k) N
  rw [← (project q hq N).map_one,project_eq,mul_one]
def SummandRing (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat) :=
  {ring : CommRing (H q hq k N) // letI := ring; (1 : H q hq k N).val = trunc q N (E q hq k) ∧ ∃ project : W k →+* H q hq k N, (∀ F : W k, (project F).val = trunc q N (E q hq k * F)) ∧ (∀ F G : W k, trunc q N F = trunc q N G → project F = project G)}
def summand (N : Nat) : SummandRing q hq k N := ⟨actualRing q hq N,one_val q hq N,project q hq N,project_eq q hq N,project_congr q hq N⟩
theorem project_surjective (N : Nat) : Function.Surjective (project q hq (k:=k) N) := by
  intro U
  obtain ⟨F,hF⟩ := projRaw_surj q hq N U
  refine ⟨F,Subtype.ext ?_⟩
  rw [project_eq,←hF]
  rfl
theorem E_project (N : Nat) : letI := actualRing q hq (k:=k) N; project q hq N (E q hq k) = 1 := by
  letI := actualRing q hq (k:=k) N
  apply Subtype.ext
  rw [project_eq,one_val,idem]
theorem project_rep (N : Nat) (F : W k) (h : trunc q N (E q hq k * F) = trunc q N F) : (project q hq N F).val = trunc q N F := by rw [project_eq,h]
theorem trunc_zero_eq (F G : W k) : trunc q 0 F = trunc q 0 G := by
  apply (DSCDTrunc.trunc_iff _ _ _).2
  intro i hi
  have hi0 : i=0 := by simpa using hi
  subst i
  rw [PowerSeries.coeff_zero_eq_constantCoeff,F.property,G.property]
theorem H_zero_subsingleton : Subsingleton (H q hq k 0) := by
  constructor
  rintro ⟨U,F,hF,_⟩ ⟨V,G,hG,_⟩
  apply Subtype.ext
  exact hF.symm.trans ((trunc_zero_eq q F G).trans hG)







end DISRing


namespace DISCard
abbrev W := DSCDTrunc.W
abbrev eneRing := DSCDTrunc.eneRing
def E (q : Nat) (hq : q.Prime) (k : Type) [Field k] [Algebra (ZMod q) k] : W k :=
  ⟨PowerSeries.map (algebraMap (ZMod q) k) (DSCDProjector.chosenD q hq).val, by
    change algebraMap (ZMod q) k (constantCoeff (DSCDProjector.chosenD q hq).val) = 1
    rw [(DSCDProjector.chosenD q hq).property,map_one]⟩
abbrev trunc (q : Nat) (k : Type) [Field k] (N : Nat) (F : W k) : Polynomial k :=
  PowerSeries.trunc (q^N) F.val
def H (q : Nat) (hq : q.Prime) (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat) :=
  letI := eneRing k
  {U : Polynomial k // ∃ F : W k, trunc q k N F = U ∧ trunc q k N (E q hq k * F) = U}
def digit (q : Nat) (hq : q.Prime) (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat)
    (U : H q hq k N) (j : Fin N) : k :=
  U.val.coeff (q^j.val)
theorem digit_injective (q : Nat) (hq : q.Prime) [Fact q.Prime] (k : Type) [Field k] [Algebra (ZMod q) k]
    [FiniteDimensional (ZMod q) k] (N : Nat) :
    Function.Injective (digit q hq k N) := by
  classical
  letI := eneRing k
  intro U V h
  obtain ⟨F,hFU,hFE⟩ := U.property
  obtain ⟨G,hGV,hGE⟩ := V.property
  have hFG : trunc q k N F = trunc q k N G := by
    apply DigitSummandCoefficientDetermination q hq k N F G
    · exact hFE.trans hFU.symm
    · exact hGE.trans hGV.symm
    · intro j
      have hj : q^j.val < q^N := Nat.pow_lt_pow_right hq.one_lt j.isLt
      have hh := congrFun h j
      change U.val.coeff (q^j.val) = V.val.coeff (q^j.val) at hh
      rw [← hFU,← hGV, trunc,PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,if_pos hj,if_pos hj] at hh
      exact hh
  exact Subtype.ext (hFU.symm.trans (hFG.trans hGV))
theorem cardinal (q : Nat) (hq : q.Prime) [Fact q.Prime] (k : Type) [Field k] [Algebra (ZMod q) k]
    [FiniteDimensional (ZMod q) k] (N : Nat) :
    Finite (H q hq k N) ∧ Nat.card (H q hq k N) ≤ Nat.card k ^ N := by
  classical
  letI : Finite k := Module.finite_of_finite (ZMod q)
  letI : Finite (H q hq k N) := Finite.of_injective _ (digit_injective q hq k N)
  refine ⟨inferInstance,?_⟩
  have hh := Nat.card_le_card_of_injective _ (digit_injective q hq k N)
  rw [Nat.card_pi] at hh
  simpa using hh


end DISCard


namespace DISPower
open PowerSeries
variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime]
abbrev R := ZMod q
def E : EneDescent.W (R q) := EneDescent.mapW (algebraMap (R q) (R q)) (DSCDProjector.chosenD q hq)
def unitOf {S : Type*} [CommRing S] (F : EneDescent.W S) : Units (PowerSeries S) :=
  ⟨F.val,invOfUnit F.val 1,mul_invOfUnit _ _ F.property,invOfUnit_mul _ _ F.property⟩
def EUnit : Units (PowerSeries (R q)) := unitOf (E q hq)
theorem coeffE : coeff 1 (E q hq).val = -1 := by
  have h := DSCDProjector.projector_ghost (k:=R q) q hq 1 (by omega)
  have hg : EneDescent.ghost 1 (E q hq) = 1 := by simpa [E, show ∃ j : Nat, 1 = q^j from ⟨0,by simp⟩] using h
  have hl := congrArg (coeff 1) (EneDescent.logD_mul (E q hq))
  rw [coeff_one_mul, (E q hq).property, EneDescent.logD_const] at hl
  change coeff 1 (EneDescent.logD (E q hq)) * 1 + coeff 1 (E q hq).val * 0 = _ at hl
  rw [mul_one,mul_zero,add_zero] at hl
  change EneDescent.ghost 1 (E q hq) = _ at hl
  rw [hg] at hl
  rw [neg_mul,map_neg,coeff_one_mul] at hl
  simpa [← coeff_zero_eq_constantCoeff,coeff_derivative] using (congrArg Neg.neg hl).symm

def unitHom {S : Type} [CommRing S] :
    letI := DSCDTrunc.eneRing S
    EneDescent.W S →+ Additive (Units (PowerSeries S)) := by
  letI := DSCDTrunc.eneRing S
  exact { toFun := fun F => Additive.ofMul (unitOf F)
          map_zero' := by
            change unitOf (0 : EneDescent.W S) = 1
            apply Units.ext
            exact DSCDTrunc.chosen_zero
          map_add' := fun F G => by
            change unitOf (F+G) = unitOf F * unitOf G
            apply Units.ext
            exact DSCDTrunc.chosen_add F G }
theorem chosen_zsmul {S : Type} [CommRing S] (F : EneDescent.W S) (a : Int) :
    letI := DSCDTrunc.eneRing S
    (a • F).val = ↑(unitOf F ^ a) := by
  letI := DSCDTrunc.eneRing S
  have h := map_zsmul (unitHom (S:=S)) a F
  exact congrArg (fun U : Additive (Units (PowerSeries S)) => (U.toMul : PowerSeries S)) h

theorem constE : constantCoeff (↑(EUnit q hq) : PowerSeries (R q)) = 1 := (E q hq).property
theorem coeffEU : coeff 1 (↑(EUnit q hq) : PowerSeries (R q)) = -1 := coeffE q hq

theorem const_pow (a : Int) : constantCoeff (↑(EUnit q hq ^ a) : PowerSeries (R q)) = 1 := by
  change (↑(Units.map (constantCoeff (R:=R q)).toMonoidHom (EUnit q hq ^ a)) : R q) = _
  rw [map_zpow]
  have h : Units.map (constantCoeff (R:=R q)).toMonoidHom (EUnit q hq) = 1 := by
    apply Units.ext
    exact (E q hq).property
  rw [h,one_zpow]
  rfl

theorem coeff_pow (a : Int) : coeff 1 (↑(EUnit q hq ^ a) : PowerSeries (R q)) = -(a : R q) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [zpow_add,Units.val_mul,coeff_one_mul,ih,zpow_one,const_pow,constE,coeffEU]
      push_cast
      ring
  | pred n ih =>
      have h : EUnit q hq ^ (-(n:Int)-1) * EUnit q hq = EUnit q hq ^ (-(n:Int)) := by
        calc
          _ = EUnit q hq ^ (-(n:Int)-1) * EUnit q hq ^ (1:Int) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add]; congr 1; omega
      have hh := congrArg (fun U : Units (PowerSeries (R q)) => coeff 1 (↑U : PowerSeries (R q))) h
      rw [Units.val_mul,coeff_one_mul,const_pow,ih,constE,coeffEU] at hh
      push_cast at hh ⊢
      linear_combination hh

end DISPower

namespace DISPower
open PowerSeries
variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime]
def expandQ (j : Nat) := PowerSeries.expand (R:=ZMod q) (q^j) (pow_ne_zero j hq.ne_zero)
theorem expand_pow (j : Nat) (F : PowerSeries (ZMod q)) : expandQ q hq j F = F^(q^j) := by
  have h := PowerSeries.map_iterateFrobenius_expand q hq.ne_zero F j
  rw [iterateFrobenius_eq_pow, ZMod.frobenius_zmod] at h
  have he : ((RingHom.id (ZMod q)) ^ j) = RingHom.id _ := by
    change (1 : ZMod q →+* ZMod q)^j = 1
    simp
  rw [he,PowerSeries.map_id] at h
  exact h

theorem unit_expand (j : Nat) : Units.map (expandQ q hq j).toRingHom.toMonoidHom (EUnit q hq) = EUnit q hq ^ (q^j) := by
  apply Units.ext
  exact expand_pow q hq j _

theorem zpow_expand (j : Nat) (a : Int) :
    EUnit q hq ^ ((q:Int)^j*a) = Units.map (expandQ q hq j).toRingHom.toMonoidHom (EUnit q hq ^ a) := by
  rw [map_zpow,unit_expand,← zpow_natCast,← zpow_mul]
  push_cast
  rfl

theorem leading (j : Nat) (a : Int) :
    coeff (q^j) (↑(EUnit q hq ^ ((q:Int)^j*a)) : PowerSeries (ZMod q)) = -(a:ZMod q) := by
  rw [zpow_expand]
  change coeff (q^j) (expandQ q hq j (↑(EUnit q hq ^ a))) = _
  unfold expandQ
  have h := coeff_expand_mul (q^j) (pow_ne_zero j hq.ne_zero) (↑(EUnit q hq ^ a) : PowerSeries (ZMod q)) 1
  simpa only [mul_one,coeff_pow] using h

theorem trunc_order (N : Nat) (a : Int) :
    trunc (q^N) (↑(EUnit q hq ^ a) : PowerSeries (ZMod q)) = trunc (q^N) 1 ↔ (q^N:Int) ∣ a := by
  induction N generalizing a with
  | zero =>
    simp only [pow_zero,one_dvd,iff_true]
    apply (DSCDTrunc.trunc_raw_iff _ _ _).mpr
    intro i hi
    have : i=0 := by omega
    subst i
    simp [coeff_zero_eq_constantCoeff,const_pow]
  | succ N ih =>
    constructor
    · intro h
      have hh := (DSCDTrunc.trunc_raw_iff _ _ _).mp h
      have hq1 : 1<q := hq.one_lt
      have hlo : 1 < q^(N+1) := by
        rw [pow_succ]
        have hp := pow_pos hq.pos N
        nlinarith
      have h1 := hh 1 hlo
      rw [coeff_pow,coeff_one] at h1
      simp only [Nat.one_ne_zero,if_false,neg_eq_zero] at h1
      obtain ⟨b,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp h1
      have hb : trunc (q^N) (↑(EUnit q hq ^ b) : PowerSeries (ZMod q)) = trunc (q^N) 1 := by
        apply (DSCDTrunc.trunc_raw_iff _ _ _).mpr
        intro i hi
        have hqi : q*i<q^(N+1) := by rw [pow_succ]; simpa only [mul_comm q i] using Nat.mul_lt_mul_of_pos_right hi hq.pos
        have H := hh (q*i) hqi
        have HH := zpow_expand q hq 1 b
        simp only [pow_one] at HH
        rw [HH] at H
        change coeff (q*i) (expandQ q hq 1 (↑(EUnit q hq ^ b))) = _ at H
        unfold expandQ at H
        simp only [pow_one,coeff_expand_mul] at H
        simpa [coeff_one,hq.ne_zero] using H
      obtain ⟨c,hc⟩ := (ih b).mp hb
      use c
      rw [hc,pow_succ]
      ring
    · rintro ⟨b,rfl⟩
      apply (DSCDTrunc.trunc_raw_iff _ _ _).mpr
      intro i hi
      rw [zpow_expand]
      change coeff i (expandQ q hq (N+1) (↑(EUnit q hq ^ b))) = _
      unfold expandQ
      rw [coeff_expand]
      by_cases h : i=0
      · subst i
        simp [coeff_zero_eq_constantCoeff,const_pow]
      · have hd : ¬ q^(N+1) ∣ i := fun hd => (Nat.not_le_of_lt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
        simp [hd,coeff_one,h]

end DISPower

namespace DISPower
open PowerSeries
variable (q : Nat) (hq : Nat.Prime q) [Fact q.Prime]
theorem trunc_eq_iff (N : Nat) (a b : Int) :
    trunc (q^N) (↑(EUnit q hq ^ a) : PowerSeries (ZMod q)) =
      trunc (q^N) (↑(EUnit q hq ^ b) : PowerSeries (ZMod q)) ↔
      (a : ZMod (q^N)) = (b : ZMod (q^N)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow, ← trunc_order q hq]
  constructor
  · intro h
    have he := DSCDTrunc.trunc_mul_raw (q^N) _ (↑(EUnit q hq ^ (-a)) : PowerSeries (ZMod q)) _ _ h rfl
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, ← sub_eq_add_neg] at he
    exact he.symm
  · intro h
    have he := DSCDTrunc.trunc_mul_raw (q^N) _ (↑(EUnit q hq ^ a) : PowerSeries (ZMod q)) _ _ h rfl
    rw [← Units.val_mul, ← zpow_add, sub_add_cancel,one_mul] at he
    exact he.symm
end DISPower

namespace DISIso
def W (R : Type) [CommRing R] := {F : PowerSeries R // constantCoeff F = 1}
noncomputable def eneRing (R : Type) [CommRing R] : CommRing (W R) :=
  Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) R)
variable {R : Type} [CommRing R]
local instance : CommRing (W R) := eneRing R
def unit (F : W R) : Units (PowerSeries R) :=
  ⟨F.val, invOfUnit F.val 1, mul_invOfUnit _ _ F.property, invOfUnit_mul _ _ F.property⟩

lemma zero_val : (0 : W R).val = 1 :=
  (Classical.choose_spec (Classical.choose_spec EneRingOverArbitraryBase.{0} R)).1
lemma add_val (F G : W R) : (F + G).val = F.val * G.val :=
  (Classical.choose_spec (Classical.choose_spec EneRingOverArbitraryBase.{0} R)).2.2.1 _ _
def toUnits : W R →+ Additive (Units (PowerSeries R)) where
  toFun := fun F => Additive.ofMul (unit F)
  map_zero' := by apply Units.ext; exact zero_val
  map_add' F G := by apply Units.ext; exact add_val F G
lemma zsmul_val (a : Int) (F : W R) :
    (a • F).val = (↑(unit F ^ a) : PowerSeries R) := by
  have h := toUnits.map_zsmul a F
  exact congrArg (fun z : Additive (Units (PowerSeries R)) => (↑(Additive.toMul z) : PowerSeries R)) h

variable {q : Nat} [Fact q.Prime]
abbrev H (E : W (ZMod q)) (N : Nat) :=
  {U : Polynomial (ZMod q) // ∃ F : W (ZMod q),
    trunc (q^N) F.val = U ∧ trunc (q^N) (E*F).val = U}

lemma int_val (E : W (ZMod q)) (N : Nat) [CommRing (H E N)]
    (project : W (ZMod q) →+* H E N)
    (hp : ∀ F, (project F).val = trunc (q^N) (E*F).val)
    (a : Int) : (a : H E N).val = trunc (q^N) (↑(unit E ^ a) : PowerSeries (ZMod q)) := by
  rw [← map_intCast project, hp]
  rw [← zsmul_eq_mul' E a, zsmul_val]

lemma zero_H (E : W (ZMod q)) (N : Nat) [CommRing (H E N)]
    (project : W (ZMod q) →+* H E N)
    (hp : ∀ F, (project F).val = trunc (q^N) (E*F).val) :
    (0 : H E N).val = trunc (q^N) (1 : PowerSeries (ZMod q)) := by
  simpa using int_val E N project hp 0

lemma charH (E : W (ZMod q)) (N : Nat) [CommRing (H E N)]
    (project : W (ZMod q) →+* H E N)
    (hp : ∀ F, (project F).val = trunc (q^N) (E*F).val)
    (hdiv : ∀ a : Int, trunc (q^N) (↑(unit E ^ a) : PowerSeries (ZMod q)) =
      trunc (q^N) (1 : PowerSeries (ZMod q)) ↔ (↑(q^N) : Int) ∣ a) :
    CharP (H E N) (q^N) := by
  constructor
  intro n
  rw [← Int.natCast_dvd_natCast, ← hdiv, ← int_val E N project hp, Int.cast_natCast, ← zero_H E N project hp]
  exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩

def ringEquivOfBound {m : Nat} [NeZero m] {A : Type} [CommRing A] [Finite A] [CharP A m]
    (hcard : Nat.card A ≤ m) : ZMod m ≃+* A := by
  classical
  letI := Fintype.ofFinite A
  let f := ZMod.castHom (dvd_refl m) A
  have hi := ZMod.castHom_injective A
  have hc : Fintype.card A = m := le_antisymm (by simpa [Nat.card_eq_fintype_card] using hcard)
    (by simpa [ZMod.card] using Fintype.card_le_of_injective f hi)
  exact ZMod.ringEquiv A hc

lemma ringEquivOfBound_int {m : Nat} [NeZero m] {A : Type} [CommRing A] [Finite A] [CharP A m]
    (hcard : Nat.card A ≤ m) (a : Int) :
    ringEquivOfBound hcard (a : ZMod m) = (a : A) := map_intCast _ _

lemma expand_trunc {A : Type} [CommRing A] (m n : Nat) (hm : m ≠ 0) (F : PowerSeries A) :
    trunc (m*n) (expand m hm (↑(trunc n F) : PowerSeries A)) =
    trunc (m*n) (expand m hm F) := by
  ext i
  simp only [coeff_trunc, coeff_expand]
  split
  · split
    · rw [coeff_coe_trunc_of_lt]
      exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm)).2 (by simpa [Nat.mul_comm] using ‹i < m * n›)
    · rfl
  · rfl

lemma expand_congr {A : Type} [CommRing A] {m n : Nat} (hm : m ≠ 0) (hn : n ≠ 0) (h : m = n) (F : PowerSeries A) :
    expand m hm F = expand n hn F := by subst n; rfl

set_option maxHeartbeats 1000000 in
lemma expand_prime (j : Nat) (F : PowerSeries (ZMod q)) :
    expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero) F = F ^ q^j := by
  have hq : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  induction j with
  | zero => simp
  | succ j ih =>
    have h := map_frobenius_expand q hq (f := expand (q^j) (pow_ne_zero j hq) F)
    rw [ZMod.frobenius_zmod, map_id] at h
    change expand q hq (expand (q^j) (pow_ne_zero j hq) F) = _ at h
    calc
      _ = expand (q * q^j) (mul_ne_zero hq (pow_ne_zero j hq)) F := by
        exact expand_congr _ _ (pow_succ' q j) F
      _ = expand q hq (expand (q^j) (pow_ne_zero j hq) F) := by
        exact expand_mul q hq (q^j) (pow_ne_zero j hq) F
      _ = _ := by rw [h, ih, pow_succ, pow_mul]

lemma unit_expand (j : Nat) (U : Units (PowerSeries (ZMod q))) :
    Units.map (expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero)).toRingHom.toMonoidHom U = U ^ (q^j : Nat) := by
  apply Units.ext
  exact expand_prime j U.val

lemma shift (U : Units (PowerSeries (ZMod q))) (N j : Nat) (u : Int) (hj : j < N) :
    let V := expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero)
    let T := trunc (q^N) (↑(U ^ ((q : Int)^j * u)) : PowerSeries (ZMod q))
    T = trunc (q^N) (V (↑(trunc (q^(N-j)) (↑(U^u) : PowerSeries (ZMod q))) : PowerSeries (ZMod q))) ∧
    T = trunc (q^N) (↑((Units.map V.toRingHom.toMonoidHom U)^u) : PowerSeries (ZMod q)) ∧
    coeff (q^j) (T : PowerSeries (ZMod q)) = coeff 1 (↑(U^u) : PowerSeries (ZMod q)) := by
  dsimp only
  have hz : U ^ ((q : Int)^j * u) =
      (Units.map (expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero)).toRingHom.toMonoidHom U)^u := by
    rw [unit_expand, ← zpow_natCast, ← zpow_mul]
    simp
  rw [hz]
  have hmul : q^j * q^(N-j) = q^N := by rw [← pow_add, Nat.add_sub_of_le hj.le]
  have hx : (↑((Units.map (expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero)).toRingHom.toMonoidHom U)^u) : PowerSeries (ZMod q)) =
      expand (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero) (↑(U^u) : PowerSeries (ZMod q)) := by
    rw [← map_zpow]
    rfl
  rw [hx]
  refine ⟨?_,rfl,?_⟩
  · rw [← hmul]
    exact (expand_trunc (q^j) (q^(N-j)) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero) _).symm
  · rw [coeff_coe_trunc_of_lt (pow_lt_pow_right₀ (Fact.out : Nat.Prime q).one_lt hj)]
    simpa using coeff_expand_mul (q^j) (pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero)
      (↑(U^u) : PowerSeries (ZMod q)) 1









end DISIso



theorem DigitIdempotentSummand : (
∀ (q : Nat) (hq : Nat.Prime q),
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let W (R : Type) [CommRing R] :=
    {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let eneRing (R : Type) [CommRing R] : CommRing (W R) :=
    Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) R)
  let reducedP : W (ZMod q) :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  let E (k : Type) [Field k] [Algebra (ZMod q) k] : W k :=
    ⟨PowerSeries.map (algebraMap (ZMod q) k) reducedP.val, by
      change algebraMap (ZMod q) k (PowerSeries.constantCoeff reducedP.val) = 1
      rw [reducedP.property, map_one]⟩
  let trunc (k : Type) [Field k] (N : Nat) (F : W k) : Polynomial k :=
    PowerSeries.trunc (q ^ N) F.val
  let H (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat) :=
    letI := eneRing k
    {U : Polynomial k // ∃ F : W k, trunc k N F = U ∧ trunc k N (E k * F) = U}
  let SummandRing (k : Type) [Field k] [Algebra (ZMod q) k] (N : Nat) :=
    letI := eneRing k
    {ring : CommRing (H k N) //
      letI := ring
      (1 : H k N).val = trunc k N (E k) ∧
      ∃ project : W k →+* H k N,
        (∀ F : W k, (project F).val = trunc k N (E k * F)) ∧
        (∀ F G : W k, trunc k N F = trunc k N G → project F = project G)}
  let EUnit : Units (PowerSeries (ZMod q)) :=
    ⟨(E (ZMod q)).val, PowerSeries.invOfUnit (E (ZMod q)).val 1,
      PowerSeries.mul_invOfUnit _ _ (E (ZMod q)).property,
      PowerSeries.invOfUnit_mul _ _ (E (ZMod q)).property⟩
  let verschiebung (j : Nat) :=
    PowerSeries.expand (R := ZMod q) (q ^ j) (pow_ne_zero j hq.ne_zero)
  ∃ summand : ∀ (k : Type) [Field k] [Algebra (ZMod q) k]
      [FiniteDimensional (ZMod q) k] (N : Nat), SummandRing k N,
    (∀ (k : Type) [Field k] [Algebra (ZMod q) k] [FiniteDimensional (ZMod q) k]
        (N : Nat), Finite (H k N) ∧ Nat.card (H k N) ≤ Nat.card k ^ N) ∧
    (letI primeRing (N : Nat) : CommRing (H (ZMod q) N) := (summand (ZMod q) N).val
     ∃ Φ : (N : Nat) → ZMod (q ^ N) ≃+* H (ZMod q) N,
       (∀ (N : Nat) (a : Int),
         (Φ N (a : ZMod (q ^ N))).val =
           PowerSeries.trunc (q ^ N) (↑(EUnit ^ a) : PowerSeries (ZMod q))) ∧
       (∀ (N j : Nat) (u : Int), j < N →
         let U := (Φ N (((q : Int) ^ j * u) : ZMod (q ^ N))).val
         U = PowerSeries.trunc (q ^ N)
               (verschiebung j
                 (↑((Φ (N - j) (u : ZMod (q ^ (N - j)))).val) :
                   PowerSeries (ZMod q))) ∧
         U = PowerSeries.trunc (q ^ N)
               (↑((Units.map (verschiebung j).toRingHom.toMonoidHom EUnit) ^ u) :
                 PowerSeries (ZMod q)) ∧
         PowerSeries.coeff (q ^ j) (U : PowerSeries (ZMod q)) = -(u : ZMod q)))
) :=
(by
  intro q hq
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  dsimp only
  refine ⟨fun k _ _ _ N => DISRing.summand q hq (k:=k) N, ?_, ?_⟩
  · intro k _ _ _ N
    exact DISCard.cardinal q hq k N
  · let A (N : Nat) := DISIso.H (DISPower.E q hq) N
    letI (N : Nat) : CommRing (DISIso.H (DISPower.E q hq) N) := DISRing.actualRing q hq (k:=ZMod q) N
    letI (N : Nat) : Finite (A N) := (DISCard.cardinal q hq (ZMod q) N).1
    letI (N : Nat) : NeZero (q^N) := ⟨pow_ne_zero N hq.ne_zero⟩
    have hc (N : Nat) : Nat.card (A N) ≤ q^N := by
      have H := (DISCard.cardinal q hq (ZMod q) N).2
      rw [Nat.card_zmod] at H
      exact H
    letI (N : Nat) : CharP (A N) (q^N) :=
      DISIso.charH (DISPower.E q hq) N (DISRing.project q hq N)
        (DISRing.project_eq q hq N)
        (fun a => by exact DISPower.trunc_order q hq N a)
    let Φ (N : Nat) : ZMod (q^N) ≃+* A N := DISIso.ringEquivOfBound (hc N)
    have hval (N : Nat) (a : Int) :
        (Φ N (a : ZMod (q^N))).val =
          PowerSeries.trunc (q^N) (↑(DISPower.EUnit q hq ^ a) : PowerSeries (ZMod q)) := by
      rw [show Φ N (a : ZMod (q^N)) = (a : A N) from DISIso.ringEquivOfBound_int (hc N) a]
      exact DISIso.int_val (DISPower.E q hq) N (DISRing.project q hq N) (DISRing.project_eq q hq N) a
    refine ⟨Φ, hval, ?_⟩
    intro N j u hj
    try dsimp only
    let V := PowerSeries.expand (R:=ZMod q) (q^j) (pow_ne_zero j hq.ne_zero)
    let U := DISPower.EUnit q hq
    have H := DISIso.shift U N j u hj
    have hN : (Φ N (((q:Int):ZMod (q^N))^j * (u:ZMod (q^N)))).val =
        PowerSeries.trunc (q^N) (↑(U ^ ((q:Int)^j*u)) : PowerSeries (ZMod q)) := by
      simpa only [Int.cast_mul,Int.cast_pow] using hval N ((q:Int)^j*u)
    have hsmall := hval (N-j) u
    refine ⟨hN.trans (H.1.trans ?_),hN.trans H.2.1,?_⟩
    · exact congrArg (fun F : Polynomial (ZMod q) => PowerSeries.trunc (q^N) (V (F : PowerSeries (ZMod q)))) hsmall.symm
    · exact (congrArg (fun F : Polynomial (ZMod q) => PowerSeries.coeff (q^j) (F : PowerSeries (ZMod q))) hN).trans
        (H.2.2.trans (DISPower.coeff_pow q hq u))
)
