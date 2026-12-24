import Mathlib.Algebra.Ring.TransferInstance
import Proofs.EneRingOverArbitraryBase

set_option maxHeartbeats 2000000

/-
Manuscript §1.1, p.2: finite elementary list product follows by distributivity
from the verified §2 construction EneMain.P, and the reciprocal convention is
the transported ring along the actual normalized-unit equivalence. Euler prefix
stability and ghost identities supplied by independently compiled local
Proofs.EneRingOverArbitraryBase declarations. The verified prerequisite retains
actual pinned OpenAI Main/Primes/Zeta/Primes/Dirichlet source attribution for
broad normalization/adapter design inspiration only (revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0 lean/LICENSE).
No OpenAI proof imported or assumed; no directly applicable OpenAI proof for
the Witt algebraic identity. No genuine source defect found for this endpoint.
-/
namespace WittBridge
open PowerSeries
open EneDescent (W)
variable {R : Type*} [CommRing R]
noncomputable def ringW : CommRing (W R) := EneDescent.makeRing EneMain.P EneMain.pn EneMain.pg
def BW (R : Type*) [CommRing R] := {F : Units (PowerSeries R) // constantCoeff (Units.val F) = 1}
noncomputable def recip (F : W R) : W R := EneDescent.neg F
theorem recip_mul (F G : W R) :
  (recip (EneDescent.add F G)).val = (recip F).val * (recip G).val := by
  apply (IsUnit.mul_left_inj (show IsUnit (EneDescent.add F G).val from
    ⟨⟨(EneDescent.add F G).val, _, EneDescent.mul_inv (EneDescent.add F G), EneDescent.inv_mul (EneDescent.add F G)⟩, rfl⟩)).mp
  change invOfUnit (F.val * G.val) 1 * (F.val * G.val) = (invOfUnit F.val 1 * invOfUnit G.val 1) * (F.val * G.val)
  rw [invOfUnit_mul _ _ (by rw [map_mul,F.property,G.property]; simp)]
  rw [show (invOfUnit F.val 1 * invOfUnit G.val 1) * (F.val * G.val) =
    (F.val * invOfUnit F.val 1) * (G.val * invOfUnit G.val 1) by ring,
    EneDescent.mul_inv F, EneDescent.mul_inv G, mul_one]
noncomputable def toBW (F : W R) : BW R :=
 ⟨⟨(recip F).val,F.val,EneDescent.inv_mul F,EneDescent.mul_inv F⟩,(recip F).property⟩
noncomputable def fromBW (G : BW R) : W R :=
 ⟨↑G.val⁻¹, by
   have h := congrArg constantCoeff (Units.mul_inv G.val)
   rw [map_mul, G.property, one_mul, map_one] at h
   exact h⟩
noncomputable def e : W R ≃ BW R where
 toFun := toBW
 invFun := fromBW
 left_inv F := Subtype.ext rfl
 right_inv G := by
  apply Subtype.ext
  apply Units.ext
  change invOfUnit (↑G.val⁻¹ : PowerSeries R) 1 = ↑G.val
  have h := EneDescent.mul_inv (fromBW G)
  change (↑G.val⁻¹ : PowerSeries R) * invOfUnit (↑G.val⁻¹ : PowerSeries R) 1 = 1 at h
  calc
    invOfUnit (↑G.val⁻¹ : PowerSeries R) 1 =
      ↑G.val * (↑G.val⁻¹ * invOfUnit (↑G.val⁻¹ : PowerSeries R) 1) := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = ↑G.val := by rw [h,mul_one]
noncomputable def ringBW : CommRing (BW R) :=
 letI := ringW (R := R)
 (e (R := R)).symm.commRing
noncomputable def eRing :
 letI := ringW (R := R)
 letI := ringBW (R := R)
 W R ≃+* BW R := by
  letI := ringW (R := R)
  letI := ringBW (R := R)
  exact (e (R := R)).symm.ringEquiv.symm
noncomputable def single (a : R) : W R := ⟨1-C a*X, by simp⟩
noncomputable def ofList (xs : List R) : W R :=
 ⟨List.prod (List.map (fun a => 1 - C a * X) xs), by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.prod_cons,map_mul,ih]; simp⟩
theorem single_mul (a b : R) :
 EneMain.P R (single a) (single b) = single (a*b) := by
 apply Subtype.ext
 change EnePair.prod (EneEuler.eCoord (1-C a*X)) (EneEuler.eCoord (1-C b*X)) = _
 have h1 : EneEuler.eCoord (1-C a*X) = EnePair.single 0 a := by
   funext k; simpa only [pow_one,EnePair.single,Nat.sub_self] using EneEuler.eCoord_elementary 1 (by decide) a k
 have h2 : EneEuler.eCoord (1-C b*X) = EnePair.single 0 b := by
   funext k; simpa only [pow_one,EnePair.single,Nat.sub_self] using EneEuler.eCoord_elementary 1 (by decide) b k
 rw [h1,h2,EnePair.prod_single]
 simp [EnePair.elem,single]
theorem list_cons (a : R) (xs : List R) : ofList (a::xs) = EneDescent.add (single a) (ofList xs) := rfl
theorem list_append (xs ys : List R) : EneDescent.add (ofList xs) (ofList ys) = ofList (xs++ys) := by
 apply Subtype.ext
 simp [EneDescent.add,ofList,List.map_append,List.prod_append]
theorem list_pair (xs ys : List R) :
 EneMain.P R (ofList xs) (ofList ys) = ofList (xs.flatMap (fun a => ys.map (fun b => a*b))) := by
 letI := ringW (R := R)
 have hsingle (a : R) (ys : List R) : single a * ofList ys = ofList (ys.map (fun b => a*b)) := by
   induction ys with
   | nil => change single a * (0 : W R) = 0; exact mul_zero _
   | cons b ys ih =>
     change single a * (single b + ofList ys) = single (a*b) + ofList (ys.map (fun b => a*b))
     rw [mul_add,ih]
     exact congrArg (fun x : W R => x + ofList (ys.map (fun b => a*b))) (single_mul a b)
 induction xs with
 | nil => change (0 : W R) * ofList ys = 0; exact zero_mul _
 | cons a xs ih =>
   change (single a + ofList xs) * ofList ys = _
   change ofList xs * ofList ys = _ at ih
   rw [add_mul,hsingle,ih]
   exact list_append _ _
theorem ghost_list (n : Nat) (hn : 0<n) (xs : List R) :
 EneDescent.ghost n (ofList xs) = (xs.map (fun a => a^n)).sum := by
 induction xs with
 | nil => exact EneDescent.ghost_zero _
 | cons a xs ih =>
   rw [list_cons,EneDescent.ghost_add,ih,List.map_cons,List.sum_cons]
   simpa [EneDescent.ghost,EneDescent.logD,single,EnePair.ghost,EnePair.ghostSeries,EnePair.elem] using
     EnePair.ghost_elem_pos 1 n (by decide) hn a
theorem raw_inv_mul (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
 invOfUnit (F*G) 1 = invOfUnit F 1 * invOfUnit G 1 := recip_mul ⟨F,hF⟩ ⟨G,hG⟩
theorem raw_inv_pow (F : PowerSeries R) (hF : constantCoeff F = 1) (n : Nat) :
 invOfUnit (F^n) 1 = invOfUnit F 1 ^ n := by
 induction n with
 | zero => simpa using mul_invOfUnit (1 : PowerSeries R) 1 (by simp)
 | succ n ih => rw [pow_succ,raw_inv_mul _ _ (by simp [hF]) hF,ih,pow_succ]
theorem raw_inv_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries R)
 (hF : ∀ i ∈ s, constantCoeff (F i) = 1) :
 invOfUnit (∏ i ∈ s,F i) 1 = ∏ i ∈ s,invOfUnit (F i) 1 := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using mul_invOfUnit (1 : PowerSeries R) 1 (by simp)
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi,raw_inv_mul _ _ (hF i (Finset.mem_insert_self ..)) (by rw [map_prod]; exact Finset.prod_eq_one (fun j hj => hF j (Finset.mem_insert_of_mem hj))),ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
theorem pair_inv (a b : Nat → R) (ij : Nat × Nat) :
 invOfUnit (EnePair.pair a b ij) 1 =
  (invOfUnit (EnePair.elem ((ij.1+1)*(ij.2+1)/Nat.gcd (ij.1+1) (ij.2+1))
    (a ij.1^((ij.2+1)/Nat.gcd (ij.1+1) (ij.2+1)) * b ij.2^((ij.1+1)/Nat.gcd (ij.1+1) (ij.2+1)))) 1)^Nat.gcd (ij.1+1) (ij.2+1) := by
 unfold EnePair.pair
 apply raw_inv_pow
 apply EnePair.elem_const
 rw [EnePair.degree_eq_lcm _ _ (by omega) (by omega)]
 exact Nat.lcm_pos (by omega) (by omega)
theorem recip_derivative (F : W R) :
 EneDescent.logD F = X * derivative (invOfUnit F.val 1) * F.val := by
 let u : (PowerSeries R)ˣ := ⟨F.val,invOfUnit F.val 1,EneDescent.mul_inv F,EneDescent.inv_mul F⟩
 have h : derivative (invOfUnit F.val 1) = -(invOfUnit F.val 1)^2 * derivative F.val := derivative_inv u
 rw [h]
 unfold EneDescent.logD
 rw [show X * (-F.val.invOfUnit 1^2 * derivative F.val) * F.val =
   -X * derivative F.val * F.val.invOfUnit 1 * (F.val * F.val.invOfUnit 1) by ring, EneDescent.mul_inv F,mul_one]
end WittBridge


theorem WittProductAndGhostLaws : (
∀ (R : Type*) [CommRing R],
  let W := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let BigWitt := {F : Units (PowerSeries R) //
    PowerSeries.constantCoeff (Units.val F) = 1}
  let wittSeries (F : BigWitt) : PowerSeries R := Units.val F.val
  let reciprocal (F : PowerSeries R) : PowerSeries R := PowerSeries.invOfUnit F 1
  let factor (a : R) : PowerSeries R := 1 - PowerSeries.C a * PowerSeries.X (R := R)
  let ofList (xs : List R) : W :=
    ⟨List.prod (List.map factor xs), by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih]
        simp [factor]⟩
  let ghost (n : Nat) (F : W) : R :=
    PowerSeries.coeff n
      (-PowerSeries.X (R := R) * PowerSeries.derivative F.val * reciprocal F.val)
  let eulerPrefix (n : Nat) (a : Nat → R) : PowerSeries R :=
    Finset.prod (Finset.range n) (fun i =>
      1 - PowerSeries.C (a i) * PowerSeries.X (R := R) ^ (i + 1))
  let wittProductPrefix (n : Nat) (a b : Nat → R) : PowerSeries R :=
    Finset.prod (Finset.product (Finset.range n) (Finset.range n)) (fun ij =>
      let i := ij.1 + 1
      let j := ij.2 + 1
      let g := Nat.gcd i j
      (reciprocal
        (1 - PowerSeries.C (a ij.1 ^ (j / g) * b ij.2 ^ (i / g)) *
          PowerSeries.X (R := R) ^ (i * j / g))) ^ g)
  ∃ (eneRing : CommRing W) (wittRing : CommRing BigWitt),
    letI := eneRing
    letI := wittRing
    (0 : W).val = 1 ∧
    (1 : W).val = 1 - PowerSeries.X (R := R) ∧
    (∀ F G : W, (F + G).val = F.val * G.val) ∧
    (∀ xs ys : List R, ofList xs + ofList ys = ofList (xs ++ ys) ∧
      ofList xs * ofList ys =
        ofList (List.flatMap (fun a => List.map (fun b => a * b) ys) xs)) ∧
    (∀ F G : BigWitt, wittSeries (F + G) = wittSeries F * wittSeries G) ∧
    (∃ coordinates : BigWitt → Nat → R,
      (∀ (F : BigWitt) (n : Nat), PowerSeries.coeff n (wittSeries F) =
        PowerSeries.coeff n (reciprocal (eulerPrefix n (coordinates F)))) ∧
      (∀ (F G : BigWitt) (n : Nat), PowerSeries.coeff n (wittSeries (F * G)) =
        PowerSeries.coeff n (wittProductPrefix n (coordinates F) (coordinates G)))) ∧
    (∃ e : W ≃+* BigWitt,
      (∀ F : W, wittSeries (e F) = reciprocal F.val) ∧
      (∀ a : R, wittSeries (e (ofList [a])) = reciprocal (factor a))) ∧
    (∀ (n : Nat), 0 < n → ∀ F : W,
      ghost n F = PowerSeries.coeff n
        (PowerSeries.X (R := R) * PowerSeries.derivative (reciprocal F.val) * F.val)) ∧
    (∀ (n : Nat), 0 < n → ∀ F G : W,
      ghost n (F + G) = ghost n F + ghost n G ∧
      ghost n (F * G) = ghost n F * ghost n G) ∧
    (∀ (n : Nat), 0 < n → ∀ xs : List R,
      ghost n (ofList xs) = List.sum (List.map (fun a => a ^ n) xs))
) :=
(by
  classical
  intro R inst
  refine ⟨WittBridge.ringW, WittBridge.ringBW, ?_⟩
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intros; rfl
  · intro xs ys
    exact ⟨WittBridge.list_append xs ys,WittBridge.list_pair xs ys⟩
  · intro F G
    change (WittBridge.toBW (EneDescent.add (WittBridge.fromBW F) (WittBridge.fromBW G))).val.val = _
    change (WittBridge.recip (EneDescent.add (WittBridge.fromBW F) (WittBridge.fromBW G))).val = _
    rw [WittBridge.recip_mul]
    have hF := congrArg (fun b : WittBridge.BW R => b.val.val) ((WittBridge.e (R := R)).apply_symm_apply F)
    have hG := congrArg (fun b : WittBridge.BW R => b.val.val) ((WittBridge.e (R := R)).apply_symm_apply G)
    exact congrArg₂ (· * ·) hF hG
  · refine ⟨fun F => EneEuler.eCoord (WittBridge.fromBW F).val, ?_, ?_⟩
    · intro F n
      have h := EnePair.pref_inv (n := n) (F := (WittBridge.fromBW F).val)
        (G := EneEuler.«partial» (EneEuler.eCoord (WittBridge.fromBW F).val) n)
        (fun k hk => (EneEuler.coeff_partial_euler _ (WittBridge.fromBW F).property hk).symm)
        (WittBridge.fromBW F).property (EnePair.eulerPartial_const _ n)
      have hF := congrArg (fun b : WittBridge.BW R => b.val.val) ((WittBridge.e (R := R)).apply_symm_apply F)
      exact (congrArg (PowerSeries.coeff n) hF).symm.trans (h n le_rfl)
    · intro F G n
      change PowerSeries.coeff n ((WittBridge.recip (EneMain.P R (WittBridge.fromBW F) (WittBridge.fromBW G))).val) = _
      let a := EneEuler.eCoord (WittBridge.fromBW F).val
      let b := EneEuler.eCoord (WittBridge.fromBW G).val
      change PowerSeries.coeff n (PowerSeries.invOfUnit (EnePair.prod a b) 1) = _
      rw [EnePair.pref_inv (EnePair.prod_prefix a b n) (EnePair.prod_const _ _) (EnePair.partial_const _ _ _) n le_rfl]
      unfold EnePair.partialProd
      rw [WittBridge.raw_inv_prod _ _ (fun ij _ => EnePair.pair_const _ _ ij)]
      apply congrArg (PowerSeries.coeff n)
      apply Finset.prod_congr rfl
      intro ij hij
      exact WittBridge.pair_inv a b ij
  · exact ⟨WittBridge.eRing,fun F => rfl,fun a => by change PowerSeries.invOfUnit ((1 - PowerSeries.C a * PowerSeries.X) * 1) 1 = _; rw [mul_one]⟩
  · intro n hn F; exact congrArg (PowerSeries.coeff n) (WittBridge.recip_derivative F)
  · intro n hn F G
    exact ⟨EneDescent.ghost_add n F G,EneMain.pg R n hn F G⟩
  · exact WittBridge.ghost_list)
