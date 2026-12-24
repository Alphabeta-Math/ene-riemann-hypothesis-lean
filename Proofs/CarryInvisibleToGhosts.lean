import Mathlib.RingTheory.PowerSeries.Derivative
import Proofs.DigitIdempotentSummand

set_option maxHeartbeats 2000000

noncomputable section
open PowerSeries
set_option maxHeartbeats 2000000
/- Source §1.1 p.2, paper.tex 173–185. The exact characteristic-zero ghost inverse and characteristic-q digit idempotent payload were previously verified in EneRingOverArbitraryBase and DigitIdempotentSummand. Author-cited OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2 Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64: actual Primes/Dirichlet.lean (blob ddf062910c7a23d029ef8c76e172d69ebbb83e6c, HasResidues) examined earlier in digit work, motivates separating characteristic-zero/finite residue interfaces; no applicable proof imported. -/
namespace CarryMain
variable (q : Nat) (hq : q.Prime) [Fact q.Prime]
abbrev W := EneDescent.W (ZMod q)
local instance : CommRing (W q) := DSCDTrunc.eneRing _
abbrev E := DSCDProjector.chosenD q hq
theorem eqE : DISPower.E q hq = E q hq := by
  apply Subtype.ext
  change PowerSeries.map (algebraMap (ZMod q) (ZMod q)) (E q hq).val = (E q hq).val
  simp
theorem first : coeff 1 (E q hq).val = -1 := by
  rw [← eqE q hq]
  exact DISPower.coeffE q hq
theorem idem : E q hq * E q hq = E q hq := by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))).2.2.2.2.2.2.2.2
theorem trunc_two : trunc 2 (E q hq).val = 1 - Polynomial.X := by
  ext n
  rw [coeff_trunc, Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X]
  by_cases h0 : n=0
  · subst n; simp [coeff_zero_eq_constantCoeff,(E q hq).property]
  by_cases h1 : n=1
  · subst n; simp [first q hq]
  have h : ¬ n < 2 := by omega
  simp [h,h0,h1]
theorem mul_powers (a b : Int) : (a • E q hq) * (b • E q hq) = (a*b) • E q hq := by
  simp only [zsmul_eq_mul',Int.cast_mul]
  calc
    _ = E q hq * E q hq * ((a:W q)*(b:W q)) := by ring
    _ = _ := by rw [idem q hq]
theorem expand_carry : (E q hq).val^q = expand q hq.ne_zero (E q hq).val := by
  simpa only [DISPower.expandQ,pow_one] using (DISPower.expand_pow q hq 1 (E q hq).val).symm
theorem coeff_carry : coeff q ((E q hq).val^q) = -1 := by
  rw [expand_carry q hq]
  simpa only [mul_one,first q hq] using coeff_expand_mul q hq.ne_zero (E q hq).val 1
theorem trunc_carry : trunc (2*q) ((E q hq).val^q) = 1-Polynomial.X^q := by
  rw [expand_carry q hq]
  ext n
  rw [coeff_trunc, Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_pow]
  by_cases h0 : n=0
  · subst n
    simp [Ne.symm hq.ne_zero,coeff_zero_eq_constantCoeff,(E q hq).property,hq.pos]
  by_cases h1 : n=q
  · subst n
    have hh : q<2*q := by omega
    rw [if_pos hh]
    have H := coeff_expand_mul q hq.ne_zero (E q hq).val 1
    simp only [mul_one,first q hq] at H
    simpa [hq.ne_zero] using H
  have hq' : q≠n := Ne.symm h1
  by_cases hn : n<2*q
  · rw [if_pos hn]
    have hnot : ¬ q ∣ n := by
      rintro ⟨i,rfl⟩
      have hi : i<2 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=q)
        simpa [Nat.mul_comm] using hn
      have h : i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl
      · exact h0 (by simp)
      · exact h1 (by simp)
    rw [coeff_expand_of_not_dvd _ _ _ hnot]
    simp [h0,h1,hq']
  · simp [hn,h0,h1,hq']
theorem derivative_carry : derivative ((E q hq).val^q) = 0 := by
  have hcast : (q : PowerSeries (ZMod q)) = 0 := by
    rw [← map_natCast (PowerSeries.C : ZMod q →+* PowerSeries (ZMod q)),ZMod.natCast_self,map_zero]
  rw [derivative_pow,hcast,zero_mul,zero_mul]
end CarryMain


theorem CarryInvisibleToGhosts : (
(∀ (R : Type*) [CommRing R] [Algebra Rat R],
    let W := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
    Function.Injective (fun (F : W) (n : Nat) =>
      PowerSeries.coeff (n + 1)
        (-PowerSeries.X * PowerSeries.derivative F.val * PowerSeries.invOfUnit F.val 1))) ∧
(∀ (q : Nat) (hq : Nat.Prime q),
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let W := {F : PowerSeries (ZMod q) // PowerSeries.constantCoeff F = 1}
  letI : CommRing W :=
    Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) (ZMod q))
  let E : W :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  let EUnit : Units (PowerSeries (ZMod q)) :=
    ⟨E.val, PowerSeries.invOfUnit E.val 1,
      PowerSeries.mul_invOfUnit _ _ E.property,
      PowerSeries.invOfUnit_mul _ _ E.property⟩
  let unitConstant :=
    Units.map (PowerSeries.constantCoeff (R := ZMod q)).toMonoidHom
  let power (a : Int) : W :=
    ⟨(EUnit ^ a).val, by
      have h : unitConstant EUnit = 1 := Units.ext E.property
      have hpow : unitConstant (EUnit ^ a) = 1 := by
        rw [map_zpow, h, one_zpow]
      exact congrArg Units.val hpow⟩
  let carry : PowerSeries (ZMod q) := E.val ^ q
  PowerSeries.trunc 2 E.val = 1 - Polynomial.X ∧
  E * E = E ∧
  (∀ a b : Int,
    (power a).val * (power b).val = (power (a + b)).val ∧
    power a * power b = power (a * b)) ∧
  carry = PowerSeries.expand (R := ZMod q) q hq.ne_zero E.val ∧
  PowerSeries.trunc (2 * q) carry = 1 - Polynomial.X ^ q ∧
  PowerSeries.derivative carry = 0 ∧
  (∀ n : Nat, 0 < n →
    PowerSeries.coeff n
      (-PowerSeries.X * PowerSeries.derivative carry * PowerSeries.invOfUnit carry 1) = 0) ∧
  PowerSeries.coeff q carry = -1)
) :=
(by
  refine ⟨?_,?_⟩
  · intro R _ _
    exact EneRatGhost.ghostSequence_injective
  · intro q hq
    letI : Fact q.Prime := ⟨hq⟩
    dsimp only
    let E := DSCDProjector.chosenD q hq
    letI : CommRing (EneDescent.W (ZMod q)) := DSCDTrunc.eneRing _
    have hp (a : Int) : (a • E).val = ↑(DISPower.unitOf E ^ a) := DISPower.chosen_zsmul E a
    refine ⟨CarryMain.trunc_two q hq, CarryMain.idem q hq, ?_, CarryMain.expand_carry q hq, CarryMain.trunc_carry q hq, ?_, ?_, CarryMain.coeff_carry q hq⟩
    · intro a b
      constructor
      · exact congrArg Units.val (zpow_add (DISPower.unitOf E) a b).symm
      · have hea (a : Int) : a • E = (⟨↑(DISPower.unitOf E ^ a), by
          change (↑(Units.map (constantCoeff (R:=ZMod q)).toMonoidHom (DISPower.unitOf E ^ a)) : ZMod q) = 1
          rw [map_zpow,show Units.map (constantCoeff (R:=ZMod q)).toMonoidHom (DISPower.unitOf E)=1 from Units.ext E.property,one_zpow]
          rfl⟩ : EneDescent.W (ZMod q)) := Subtype.ext (hp a)
        exact (congrArg₂ (· * ·) (hea a).symm (hea b).symm).trans ((CarryMain.mul_powers q hq a b).trans (hea (a*b)))
    · exact CarryMain.derivative_carry q hq
    · intro n hn
      change coeff n (-X * derivative ((CarryMain.E q hq).val^q) * invOfUnit ((CarryMain.E q hq).val^q) 1) = 0
      rw [CarryMain.derivative_carry q hq]
      simp
)
