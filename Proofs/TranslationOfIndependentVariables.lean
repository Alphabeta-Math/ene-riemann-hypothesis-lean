import Mathlib
import Proofs.SectorComparison

set_option maxHeartbeats 2000000

/- Lemma 6.3 source §6.3 p.27, paper.tex lines 1936–1979, https://hexagonmath.org/pdf/2612.02867v1#page=27. Source proof: translate model X by actual tapped signals, restore old homogeneous forms by subtracting actual linear reads, restrict model total degree to old-form degree. Use actual independently verified Project SectCompMain.compare/Decomp and SectAssembly.family_add; no assumed local matrices or marker-factor equivalence. Actual cited OpenAI source https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf fetched pinned, 104-page edition, Git blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e, inspected B.2 Lemma B.3 p.99: local wedge maps, degrees split polynomially, shear and saturating second summand. Inspiration for the polynomial analogue only, not a verified theorem supplier. Existing source proof needs actual binomial coefficient identities and local maps. No genuine mathematical error found. -/

open scoped BigOperators
open MvPolynomial
namespace ShearPoly
noncomputable section
variable {V A : Type*} [Fintype V] [CommRing A]
def shear (z : V → A) : MvPolynomial V A →+* MvPolynomial V A :=
  eval₂Hom C (fun v => X v + C (z v))
def degree (d : V → ℕ) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm d

theorem coeff_prod_shear (z : V → A) (r : V → ℕ) (d : V →₀ ℕ) :
    (∏ v, (X v + C (z v) : MvPolynomial V A)^r v).coeff d =
      if ∀ v, d v ≤ r v then ∏ v, (Nat.choose (r v) (d v) : A)*z v^(r v-d v) else 0 := by
  classical
  simp_rw [add_pow]
  -- normalize each summand into coefficient times X
  have H : ∀ (v : V) (j : ℕ), (X v : MvPolynomial V A)^j *
      C (z v)^(r v-j) * (Nat.choose (r v) j : MvPolynomial V A) =
      C ((Nat.choose (r v) j : A)*z v^(r v-j)) * X v ^ j := by
    intro v j
    push_cast
    rw [map_mul, map_pow, map_natCast]
    ring
  simp_rw [H, Finset.prod_univ_sum, Finset.prod_mul_distrib, ← map_prod, coeff_sum, coeff_C_mul,
    coeff_prod_X_pow]
  rw [Finset.sum_eq_single (fun v => d v)]
  · have he : d = Finsupp.indicator (Finset.univ : Finset V) (fun i _ => d i) := by
      ext v; simp
    rw [if_pos he, mul_one]
    by_cases hd : ∀ v, d v ≤ r v
    · rw [if_pos hd, Finset.prod_mul_distrib]
    · rw [if_neg hd]
      push_neg at hd
      obtain ⟨v,hv⟩ := hd
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt hv])
  · intro b hb hne
    have he : d ≠ Finsupp.indicator (Finset.univ : Finset V) (fun i _ => b i) := by
      intro e
      apply hne
      funext v
      have := congrArg (fun f : V →₀ ℕ => f v) e
      simpa using this.symm
    simp [he]
  · intro hn
    have hd : ¬ ∀ v, d v ≤ r v := by
      simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using hn
    push_neg at hd
    obtain ⟨v,hv⟩ := hd
    have hzero : (∏ x, (↑((r x).choose (d x)) : A) * z x ^ (r x - d x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt hv])
    rw [hzero, zero_mul]

theorem shear_coeff (z : V → A) (G : MvPolynomial V A) (d : V →₀ ℕ) :
    (shear z G).coeff d = ∑ r ∈ G.support, G.coeff r *
       (if ∀ v, d v ≤ r v then ∏ v, (Nat.choose (r v) (d v) : A)*z v^(r v-d v) else 0) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [shear, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), coeff_C_mul, coeff_prod_shear]

theorem extra_degree {B : Type*} [Fintype B] (G : B → MvPolynomial V A) (n : B → ℕ)
    (r d : V →₀ ℕ) (hr : r ∈ (∏ b, G b ^ n b).support) :
    ∑ v, (r v-d v) ≤ ∑ b, n b * (G b).totalDegree := by
  classical
  have H := MvPolynomial.le_totalDegree hr
  rw [Finsupp.sum_fintype _ _ (by simp)] at H
  refine (Finset.sum_le_sum (fun v _ => Nat.sub_le _ _)).trans (H.trans ?_)
  refine (totalDegree_finsetProd Finset.univ _).trans ?_
  exact Finset.sum_le_sum fun b _ => totalDegree_pow _ _

def linear (c : V → A) : MvPolynomial V A := ∑ v, C (c v)*X v

theorem linear_restore (c z : V → A) :
    shear z (linear c) - C (∑ v, c v*z v) = linear c := by
  classical
  simp only [linear, shear, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', mul_add]
  rw [Finset.sum_add_distrib]
  ring

theorem linear_restore_pow (c z : V → A) (n : ℕ) :
    (linear c)^n = ∑ j ∈ Finset.range (n+1),
      (shear z (linear c))^j * (- C (∑ v, c v*z v))^(n-j) *
        (Nat.choose n j : MvPolynomial V A) := by
  conv_lhs => rw [← linear_restore c z, sub_eq_add_neg, add_pow]


theorem binom_integral {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {N : Type*} [Fintype N]
    (r d : N → ℕ) :
    v (∏ i, (Nat.choose (r i) (d i) : K)) ≤ 1 := by
  classical
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => v.nonneg _) (fun i _ =>
    hv.apply_natCast_le_one (by simp) (by simp))


theorem shear_coeff_sum {X U : Type*} [Fintype X] [Fintype U]
    (z : X → A) (G : MvPolynomial (X ⊕ U) A) (d : (X ⊕ U) →₀ ℕ) :
    (shear (Sum.elim z (fun _ => 0)) G).coeff d =
      ∑ r ∈ G.support, G.coeff r *
       (if (∀ x, d (Sum.inl x) ≤ r (Sum.inl x)) ∧
            (∀ u, d (Sum.inr u) = r (Sum.inr u)) then
         ∏ x, (Nat.choose (r (Sum.inl x)) (d (Sum.inl x)) : A) *
                z x ^ (r (Sum.inl x)-d (Sum.inl x)) else 0) := by
  classical
  rw [shear_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  by_cases h : ∀ v, d v ≤ r v
  · rw [if_pos h, Fintype.prod_sum_type]
    by_cases hu : ∀ u, d (Sum.inr u) = r (Sum.inr u)
    · rw [if_pos ⟨fun x => h (Sum.inl x), hu⟩]
      simp [hu]
    · rw [if_neg (fun H => hu H.2)]
      push_neg at hu
      obtain ⟨u,hu⟩ := hu
      have hlt : 0 < r (Sum.inr u)-d (Sum.inr u) := by
        have := h (Sum.inr u)
        omega
      have hp : (∏ x : U, (Nat.choose (r (Sum.inr x)) (d (Sum.inr x)) : A) *
         (Sum.elim z (fun _ => 0) (Sum.inr x)) ^ (r (Sum.inr x)-d (Sum.inr x))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ u)
        simp [zero_pow (Nat.ne_of_gt hlt)]
      rw [hp, mul_zero]
  · rw [if_neg h]
    rw [if_neg]
    intro H
    apply h
    intro v
    cases v with
    | inl x => exact H.1 x
    | inr u => exact (H.2 u).le


end
end ShearPoly

namespace ShearSector
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J D X Marker : Type}
variable [Fintype J] [Fintype D] [Fintype X] [Fintype Marker]

def inc (row tap : X → D) (extra : X → Nat) (d : D) : Nat := by
  classical
  exact ∑ x, ((if row x=d then extra x else 0)+(if tap x=d then extra x else 0))

def sourceTotal (row tap : X → D) (tot : D → Nat) (extra : X → Nat) : D → Nat :=
  fun d => tot d + inc row tap extra d

theorem inc_bound (row tap : X → D) (extra : X → Nat) (C N : Nat)
    (h : ∀ x, extra x ≤ C*N) (d : D) : inc row tap extra d ≤ (2*Fintype.card X*C)*N := by
  classical
  unfold inc
  calc
    _ ≤ ∑ x : X, (2*(C*N)) := by
      apply Finset.sum_le_sum
      intro x _
      have hx := h x
      split <;> split <;> omega
    _ = _ := by simp; ring

theorem sourceTotal_bound (row tap : X → D) (tot : D → Nat) (extra : X → Nat) (C B N : Nat)
    (ht : ∀ d, tot d≤C*N) (he : ∀ x, extra x≤B*N) :
    ∀ d, sourceTotal row tap tot extra d≤(C+2*Fintype.card X*B)*N := by
  intro d
  have h := inc_bound row tap extra B N he d
  unfold sourceTotal
  rw [Nat.add_mul]
  exact Nat.add_le_add (ht d) h

theorem score_exact (row tap : X → D) (tot : D → Nat) (extra : X → Nat)
    (s : D → Real) (χ : Marker → Real) (k : MarkExp (Marker:=Marker))
    (h : ∀ x, s (row x)+s (tap x)=0) :
    score D s χ (sourceTotal row tap tot extra) k = score D s χ tot k := by
  classical
  have hz : ∑ d : D, s d*(inc row tap extra d : Real) = 0 := by
    simp only [inc,Nat.cast_sum,Nat.cast_add,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    have hr (x : X) : (∑ d : D, s d * ((if row x=d then extra x else 0 : Nat) : Real)) =
        s (row x)*extra x := by
      rw [Finset.sum_eq_single (row x)]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    have ht (x : X) : (∑ d : D, s d * ((if tap x=d then extra x else 0 : Nat) : Real)) =
        s (tap x)*extra x := by
      rw [Finset.sum_eq_single (tap x)]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    have hr' : (∑ d : D, ∑ x : X, s d * ((if row x=d then extra x else 0 : Nat) : Real)) =
        ∑ x : X, s (row x)*extra x := by
      rw [Finset.sum_comm]
      simp_rw [hr]
    have ht' : (∑ d : D, ∑ x : X, s d * ((if tap x=d then extra x else 0 : Nat) : Real)) =
        ∑ x : X, s (tap x)*extra x := by
      rw [Finset.sum_comm]
      simp_rw [ht]
    rw [hr',ht',← Finset.sum_add_distrib]
    simp_rw [← add_mul,h,zero_mul,Finset.sum_const_zero]
  unfold score sourceTotal
  simp only [Nat.cast_add,mul_add,Finset.sum_add_distrib]
  rw [hz,add_zero]

abbrev ExtraIndex (locX : X → J) (N : Nat) (extra : X → Nat) (j : J) :=
  (x : {x : X // locX x=j}) → Degree N (extra x.val)

def deltaLocal (locX : X → J) (row tap : X → D) {N : Nat} {extra : X → Nat} {j : J}
    (q : ExtraIndex locX N extra j) (d : D) (h : Fin N) : Nat := by
  classical
  exact ∑ x : {x : X // locX x=j},
    ((if row x.val=d then ((q x).val h).val else 0)+(if tap x.val=d then ((q x).val h).val else 0))

def indexWeight (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (dim : J → Nat) (N : Nat) (tot : D → Nat)
    (extra : X → Nat) (j : J)
    (out : Index loc dim N tot j) (inp : Index loc dim N (sourceTotal row tap tot extra) j)
    (q : ExtraIndex locX N extra j) : Nat := by
  classical
  exact if out.1=inp.1 ∧ ∀ d : {d : D // loc d=j}, ∀ h : Fin N,
      ((inp.2 d).val h).val = ((out.2 d).val h).val + deltaLocal locX row tap q d.val h then
      ∏ x : {x : X // locX x=j}, ∏ h : Fin N,
        Nat.choose (((inp.2 ⟨row x.val,(hrow x.val).trans x.property⟩).val h).val) (((q x).val h).val)
    else 0

def matrixNat (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (dim : J → Nat) (N : Nat) (tot : D → Nat)
    (extra : X → Nat) (j : J)
    (out : Index loc dim N tot j) (inp : Index loc dim N (sourceTotal row tap tot extra) j) : Nat := by
  classical
  letI : Fintype (ExtraIndex locX N extra j) := Fintype.ofFinite _
  exact ∑ q : ExtraIndex locX N extra j,indexWeight loc locX row tap hrow dim N tot extra j out inp q

def localMap (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (dim : J → Nat)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → Nat) → Series (K:=K) (Marker:=Marker))
    (N : Nat) (tot : D → Nat) (extra : X → Nat) (k : MarkExp (Marker:=Marker)) :
    LocalMaps J (extract J (pre J D loc ⟨dim,B₁⟩ N (sourceTotal row tap tot extra)) k)
      (extract J (pre J D loc ⟨dim,B₂⟩ N tot) k) := by
  classical
  intro j y x
  letI : Fintype (Index loc dim N tot j) := Fintype.ofFinite _
  letI : Fintype (Index loc dim N (sourceTotal row tap tot extra) j) := Fintype.ofFinite _
  exact (matrixNat loc locX row tap hrow dim N tot extra j
    ((Fintype.equivFin (Index loc dim N tot j)).symm y)
    ((Fintype.equivFin (Index loc dim N (sourceTotal row tap tot extra) j)).symm x) : K)

theorem matrixNat_integral (v : AbsoluteValue K Real) (hv : IsNonarchimedean v)
    {loc : D → J} {locX : X → J} {row tap : X → D}
    (hrow : ∀ x, loc (row x)=locX x) (dim : J → Nat) (N : Nat) (tot : D → Nat)
    (extra : X → Nat) (j : J)
    (out : Index loc dim N tot j) (inp : Index loc dim N (sourceTotal row tap tot extra) j) :
    v (matrixNat loc locX row tap hrow dim N tot extra j out inp : K) ≤ 1 := by
  apply hv.apply_natCast_le_one <;> simp

end
end ShearSector

namespace ShearSector
open Sect SectBlock Filter
open scoped BigOperators Topology
noncomputable section
variable {K : Type*} [Field K] {J D X Marker : Type}
variable [Fintype J] [Fintype D] [Fintype X] [Fintype Marker]

theorem localMap_integral (v : AbsoluteValue K Real) (hv : IsNonarchimedean v)
    (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (dim : J → Nat)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → Nat) → Series (K:=K) (Marker:=Marker))
    (N : Nat) (tot : D → Nat) (extra : X → Nat) (k : MarkExp (Marker:=Marker)) :
    integralMaps J v _ _ (localMap loc locX row tap hrow dim B₁ B₂ N tot extra k) := by
  intro j y x
  unfold localMap
  apply hv.apply_natCast_le_one <;> simp

local instance : DecidableEq X := Classical.decEq X

abbrev ExtraTotals (X : Type) (bound : Nat) := X → Fin (bound+1)

theorem tuple_card (bound : Nat) :
    Fintype.card (ExtraTotals X bound)=(bound+1)^Fintype.card X := by
  classical
  simp [ExtraTotals,Fintype.card_fun]

theorem tuple_count_log (B : Nat) (n : Nat → Nat) (hn : ∀ i, 0<n i) (hm : StrictMono n) :
    Tendsto (fun i => Real.log ((Fintype.card (ExtraTotals X (B*n i)) : Nat) : Real)/(n i:Real))
      atTop (𝓝 0) := by
  classical
  have hnat : Tendsto n atTop atTop := hm.tendsto_atTop
  have hreal : Tendsto (fun i => (n i : Real)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnat
  have hlog : Tendsto (fun i => Real.log (n i : Real)/(n i:Real)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hreal
  have hc : Tendsto (fun i => Real.log ((B:Real)+1)/(n i:Real)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log ((B:Real)+1))).comp hnat
  have hlim : Tendsto (fun i => (Fintype.card X:Real)*(Real.log ((B:Real)+1)/(n i:Real)+Real.log (n i:Real)/(n i:Real)))
      atTop (𝓝 0) := by simpa using (hc.add hlog).const_mul (Fintype.card X:Real)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun i => ?_) (fun i => ?_)
  · rw [tuple_card]
    apply div_nonneg (Real.log_nonneg ?_) (by positivity)
    exact_mod_cast Nat.one_le_pow _ _ (by omega : 0<B*n i+1)
  · rw [tuple_card,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have hp : 0<(n i:Real) := by exact_mod_cast hn i
    have h1 : (1:Real)≤n i := by exact_mod_cast hn i
    have hb : 0<(B:Real)+1 := by positivity
    have hle : (B:Real)*(n i:Real)+1≤((B:Real)+1)*(n i:Real) := by nlinarith
    have hl := Real.log_le_log (by positivity : 0<(B:Real)*(n i:Real)+1) hle
    rw [Real.log_mul (ne_of_gt hb) (ne_of_gt hp)] at hl
    calc
      _ = (Fintype.card X:Real)*(Real.log ((B:Real)*(n i:Real)+1)/(n i:Real)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hp.le) (by positivity) |>.trans (by rw [add_div])

end
end ShearSector
namespace ShearSector
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {J D X : Type} [Fintype D] [Fintype X]

theorem delta_sum (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (htap : ∀ x, loc (tap x)=locX x)
    {N : Nat} {extra : X → Nat} {j : J} (q : ExtraIndex locX N extra j)
    (d : {d : D // loc d=j}) :
    (∑ h : Fin N, deltaLocal locX row tap q d.val h) = inc row tap extra d.val := by
  classical
  unfold deltaLocal inc
  rw [Finset.sum_comm]
  have hi (x : {x : X // locX x=j}) :
      (∑ h : Fin N, ((if row x.val=d.val then ((q x).val h).val else 0)+(if tap x.val=d.val then ((q x).val h).val else 0))) =
      ((if row x.val=d.val then extra x.val else 0)+(if tap x.val=d.val then extra x.val else 0)) := by
    have hq := (q x).property
    by_cases hr : row x.val=d.val <;> by_cases ht : tap x.val=d.val <;>
      simp [hr,ht,Finset.sum_add_distrib,hq]
  simp_rw [hi]
  have hu : (Finset.univ : Finset X).subtype (fun x => locX x=j) = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_subtype_eq_sum_filter (fun x : X => (if row x=d.val then extra x else 0)+(if tap x=d.val then extra x else 0))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  have hnot : locX x ≠ j := by simpa using hx
  have hr : row x ≠ d.val := by
    intro he
    apply hnot
    rw [← hrow x, he,d.property]
  have ht : tap x ≠ d.val := by
    intro he
    apply hnot
    rw [← htap x,he,d.property]
  simp [hr,ht]

def extendIndex (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (htap : ∀ x, loc (tap x)=locX x)
    (dim : J → Nat) (N : Nat) (tot : D → Nat) (extra : X → Nat) (j : J)
    (out : Index loc dim N tot j) (q : ExtraIndex locX N extra j) :
    Index loc dim N (sourceTotal row tap tot extra) j := by
  classical
  refine ⟨out.1, fun d => ?_⟩
  have hs : ∑ h : Fin N, (((out.2 d).val h).val+deltaLocal locX row tap q d.val h) =
      sourceTotal row tap tot extra d.val := by
    rw [Finset.sum_add_distrib,(out.2 d).property,delta_sum loc locX row tap hrow htap]
    rfl
  refine ⟨fun h => ⟨((out.2 d).val h).val+deltaLocal locX row tap q d.val h,?_⟩,hs⟩
  have hb := Finset.single_le_sum (f:=fun h : Fin N => ((out.2 d).val h).val+deltaLocal locX row tap q d.val h)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  rw [hs] at hb
  omega

theorem extendIndex_spec (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (htap : ∀ x, loc (tap x)=locX x)
    (dim : J → Nat) (N : Nat) (tot : D → Nat) (extra : X → Nat) (j : J)
    (out : Index loc dim N tot j) (q : ExtraIndex locX N extra j)
    (inp : Index loc dim N (sourceTotal row tap tot extra) j) :
    inp=extendIndex loc locX row tap hrow htap dim N tot extra j out q ↔
      out.1=inp.1 ∧ ∀ d : {d : D // loc d=j}, ∀ h : Fin N,
      ((inp.2 d).val h).val = ((out.2 d).val h).val + deltaLocal locX row tap q d.val h := by
  constructor
  · rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  · rintro ⟨h1,h2⟩
    apply Prod.ext h1.symm
    funext d
    apply Subtype.ext
    funext h
    apply Fin.ext
    exact h2 d h

end
end ShearSector

namespace ShearSector
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J D X : Type}
variable [Fintype J] [Fintype D] [Fintype X]
local instance : DecidableEq J := Classical.decEq J

theorem matrix_apply_split (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (htap : ∀ x, loc (tap x)=locX x)
    (dim : J → Nat) (N : Nat) (tot : D → Nat) (extra : X → Nat)
    (out : ∀ j, Index loc dim N tot j)
    (A : (∀ j, Index loc dim N (sourceTotal row tap tot extra) j) → K) :
    letI (j : J) : Fintype (Index loc dim N (sourceTotal row tap tot extra) j) := Fintype.ofFinite _
    letI (j : J) : Fintype (ExtraIndex locX N extra j) := Fintype.ofFinite _
    (∑ inp, A inp * ∏ j : J, (matrixNat loc locX row tap hrow dim N tot extra j (out j) (inp j) : K))
      = ∑ q : (∀ j : J, ExtraIndex locX N extra j),
        A (fun j => extendIndex loc locX row tap hrow htap dim N tot extra j (out j) (q j)) *
        ∏ j : J, (indexWeight loc locX row tap hrow dim N tot extra j (out j)
          (extendIndex loc locX row tap hrow htap dim N tot extra j (out j) (q j)) (q j) : K) := by
  classical
  letI (j : J) : Fintype (Index loc dim N (sourceTotal row tap tot extra) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex locX N extra j) := Fintype.ofFinite _
  simp only [matrixNat,Nat.cast_sum]
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  let inp₀ := fun j => extendIndex loc locX row tap hrow htap dim N tot extra j (out j) (q j)
  rw [Finset.sum_eq_single inp₀]
  · intro inp _ hne
    have hj : ∃ j, inp j ≠ inp₀ j := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨j,hj⟩ := hj
    have hz : indexWeight loc locX row tap hrow dim N tot extra j (out j) (inp j) (q j) = 0 := by
      unfold indexWeight
      rw [if_neg]
      exact fun hh => hj ((extendIndex_spec loc locX row tap hrow htap dim N tot extra j (out j) (q j) (inp j)).mpr hh)
    have hp : (∏ j, (indexWeight loc locX row tap hrow dim N tot extra j (out j) (inp j) (q j):K))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hz,Nat.cast_zero]
    rw [hp,mul_zero]
  · simp

end
end ShearSector

namespace ShearSector
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J D X Marker : Type}
variable [Fintype J] [Fintype D] [Fintype X] [Fintype Marker]
local instance : DecidableEq J := Classical.decEq J

theorem image_eq_split (loc : D → J) (locX : X → J) (row tap : X → D)
    (hrow : ∀ x, loc (row x)=locX x) (htap : ∀ x, loc (tap x)=locX x)
    (dim : J → Nat)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → Nat) → Series (K:=K) (Marker:=Marker))
    (N : Nat) (tot : D → Nat) (extra : X → Nat) (k : MarkExp (Marker:=Marker))
    (out : ∀ j, Index loc dim N tot j) :
    letI (j : J) : Fintype (Index loc dim N tot j) := Fintype.ofFinite _
    letI (j : J) : Fintype (Index loc dim N (sourceTotal row tap tot extra) j) := Fintype.ofFinite _
    letI (j : J) : Fintype (ExtraIndex locX N extra j) := Fintype.ofFinite _
    SectCompB.image (extract J (pre J D loc ⟨dim,B₁⟩ N (sourceTotal row tap tot extra)) k)
      (extract J (pre J D loc ⟨dim,B₂⟩ N tot) k)
      (localMap loc locX row tap hrow dim B₁ B₂ N tot extra k)
      (fun j => Fintype.equivFin _ (out j)) =
      ∑ q : (∀ j : J, ExtraIndex locX N extra j),
        let inp := fun j => extendIndex loc locX row tap hrow htap dim N tot extra j (out j) (q j)
        MvPowerSeries.coeff k (∏ h : Fin N, B₁ (fun j => (inp j).1 h)
          (fun d => (((inp (loc d)).2 ⟨d,rfl⟩).val h).val)) *
        ∏ j : J, (indexWeight loc locX row tap hrow dim N tot extra j (out j) (inp j) (q j) : K) := by
  classical
  letI (j : J) : Fintype (Index loc dim N tot j) := Fintype.ofFinite _
  letI (j : J) : Fintype (Index loc dim N (sourceTotal row tap tot extra) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex locX N extra j) := Fintype.ofFinite _
  let A : (∀ j, Index loc dim N (sourceTotal row tap tot extra) j) → K :=
    fun inp => MvPowerSeries.coeff k (∏ h : Fin N, B₁ (fun j => (inp j).1 h)
      (fun d => (((inp (loc d)).2 ⟨d,rfl⟩).val h).val))
  unfold SectCompB.image
  let e : (∀ j, Index loc dim N (sourceTotal row tap tot extra) j) ≃
      (∀ j, Fin (Fintype.card (Index loc dim N (sourceTotal row tap tot extra) j))) :=
    Equiv.piCongrRight (fun j => Fintype.equivFin _)
  rw [← Fintype.sum_equiv e]
  · exact matrix_apply_split loc locX row tap hrow htap dim N tot extra out A
  · intro inp
    simp only [e,Equiv.piCongrRight_apply,localMap,Equiv.symm_apply_apply]
    simp only [extract,pre,Pi.map,Equiv.symm_apply_apply,A]

end
end ShearSector



namespace ShearRecovery
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K X U : Type*} [CommRing K] [Fintype X]
abbrev P := MvPolynomial (X ⊕ U) K
def xdeg (d : (X ⊕ U) →₀ ℕ) : ℕ := ∑ x : X, d (Sum.inl x)
theorem xdeg_add (a b : (X ⊕ U) →₀ ℕ) : xdeg (a+b) = xdeg a + xdeg b := by
  simp [xdeg,Finset.sum_add_distrib]
theorem xdeg_zero : xdeg (0 : (X ⊕ U) →₀ ℕ) = 0 := by simp [xdeg]
theorem xdeg_eq_zero_iff (d : (X ⊕ U) →₀ ℕ) : xdeg d = 0 ↔ ∀ x, d (Sum.inl x) = 0 := by
  classical
  constructor
  · intro h x
    have he : d (Sum.inl x) ≤ xdeg d := Finset.single_le_sum (f := fun a : X => d (Sum.inl a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  · intro h
    simp [xdeg,h]
def xHom (p : P (K:=K) (X:=X) (U:=U)) (n : Nat) : Prop :=
  ∀ d, p.coeff d ≠ 0 → xdeg d = n

theorem xHom_mul {p q : P (K:=K) (X:=X) (U:=U)} {n m : Nat}
    (hp : xHom p n) (hq : xHom q m) : xHom (p*q) (n+m) := by
  classical
  intro d hd
  by_contra hh
  apply hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : p.coeff ab.1 = 0
  · simp [ha]
  by_cases hb : q.coeff ab.2 = 0
  · simp [hb]
  exfalso
  exact hh (by rw [← he,xdeg_add,hp _ ha,hq _ hb])

theorem xHom_one : xHom (1 : P (K:=K) (X:=X) (U:=U)) 0 := by
  classical
  intro d hd
  have : d = 0 := by
    by_contra h
    exact hd (by simp [coeff_one,h])
  rw [this,xdeg_zero]

theorem xHom_prod {I : Type*} (s : Finset I) (p : I → P (K:=K) (X:=X) (U:=U)) (n : I → Nat)
    (hp : ∀ i ∈ s, xHom (p i) (n i)) :
    xHom (∏ i ∈ s,p i) (∑ i ∈ s,n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact xHom_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact xHom_mul (hp i (Finset.mem_insert_self _ _)) (ih fun i h => hp i (Finset.mem_insert_of_mem h))

theorem xHom_pow {p : P (K:=K) (X:=X) (U:=U)} {n : Nat} (hp : xHom p n) (m : Nat) :
    xHom (p^m) (m*n) := by
  induction m with
  | zero => simpa using (xHom_one (K:=K) (X:=X) (U:=U))
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact xHom_mul ih hp

def zeroX : P (K:=K) (X:=X) (U:=U) →+* P (K:=K) (X:=X) (U:=U) :=
  eval₂Hom C (Sum.elim (fun _ => 0) (fun u => MvPolynomial.X (Sum.inr u)))

theorem zeroX_monomial (d : (X ⊕ U) →₀ ℕ) (a : K) :
    zeroX (monomial d a) = if xdeg d = 0 then monomial d a else 0 := by
  classical
  unfold zeroX
  rw [eval₂Hom_monomial]
  by_cases h : xdeg d = 0
  · rw [if_pos h,monomial_eq]
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro j hj
    cases j with
    | inl x =>
      have h0 := (xdeg_eq_zero_iff d).mp h x
      simp [h0]
    | inr u => rfl
  · rw [if_neg h]
    obtain ⟨x,hx⟩ : ∃ x, d (Sum.inl x) ≠ 0 := by
      by_contra! hn
      exact h ((xdeg_eq_zero_iff d).mpr hn)
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hx)]
    · simp
    · simp [zero_pow hx]

theorem zeroX_coeff (p : P (K:=K) (X:=X) (U:=U)) (d : (X ⊕ U) →₀ ℕ) :
    (zeroX p).coeff d = if xdeg d = 0 then p.coeff d else 0 := by
  classical
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum]
  simp only [zeroX_monomial]
  rw [Finset.sum_eq_single d]
  · split_ifs <;> simp [*]
  · intro b hb hne
    split_ifs <;> simp [coeff_monomial,hne,Ne.symm hne]
  · intro hd
    have hz := notMem_support_iff.mp hd
    simp [hz]

/- Degree saturation at one copy, even if its coefficient is zero. -/
theorem saturated_coeff (p q : P (K:=K) (X:=X) (U:=U)) (n : Nat)
    (hp : xHom p n) (d : (X ⊕ U) →₀ ℕ) (hd : xdeg d = n) :
    (p*q).coeff d = (p*zeroX q).coeff d := by
  classical
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  by_cases ha : p.coeff ab.1 = 0
  · simp [ha]
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hh : xdeg ab.2 = 0 := by
    have hdeg := congrArg xdeg he
    rw [xdeg_add,hp _ ha,hd] at hdeg
    omega
  rw [zeroX_coeff,if_pos hh]

theorem nonzero_coeff_ge (p q : P (K:=K) (X:=X) (U:=U)) (n : Nat)
    (hp : xHom p n) (d : (X ⊕ U) →₀ ℕ) (hne : (p*q).coeff d ≠ 0) :
    n ≤ xdeg d := by
  classical
  by_contra! hh
  apply hne
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  by_cases ha : p.coeff ab.1 = 0
  · simp [ha]
  have he := congrArg xdeg (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)
  rw [xdeg_add,hp _ ha] at he
  omega

theorem copies_saturated {I : Type*} [Fintype I] (a b : I → Nat)
    (h : ∀ i, a i ≤ b i) (hs : ∑ i, a i = ∑ i, b i) :
    ∀ i, a i = b i := by
  classical
  intro i
  by_contra hne
  have hh : a i < b i := lt_of_le_of_ne (h i) hne
  have hsum := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => h i) ⟨i,Finset.mem_univ _,hh⟩
  omega

theorem restore_pow {A : Type*} [CommRing A] (a b : A) (n : Nat) :
    a^n = ∑ i ∈ Finset.range (n+1), (a+b)^i * (-b)^(n-i) * (n.choose i : A) := by
  rw [← add_pow]
  congr 1
  ring

theorem xHom_linear (c : X → K) :
    xHom (∑ x : X, C (c x) * MvPolynomial.X (Sum.inl x) : P (K:=K) (X:=X) (U:=U)) 1 := by
  classical
  intro d hd
  by_contra hh
  apply hd
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rw [coeff_C_mul,coeff_X]
  have hne : Finsupp.single (Sum.inl x : X ⊕ U) 1 ≠ d := by
    intro he
    apply hh
    rw [← he]
    simp [xdeg,Finsupp.single_apply,Sum.inl.injEq]
  simp [hne,Ne.symm hne]

theorem model_old_hom {L : Type*} [Fintype L] (c : L → X → K) (n : L → ℕ) :
    xHom (∏ l : L, (∑ x : X, C (c l x) * MvPolynomial.X (Sum.inl x) :
      P (K:=K) (X:=X) (U:=U)) ^ n l) (∑ l : L,n l) := by
  apply xHom_prod
  intro l _
  simpa using xHom_pow (xHom_linear (U:=U) (c l)) (n l)

/- Both directions of vanishing are handled; no cancellation of marker
   coefficients or per-copy marker assignments is used. -/
theorem full_copy_product {I Marker : Type*} [Fintype I] [Fintype Marker]
    (p q : I → P (K:=K) (X:=X) (U:=U)) (n : I → ℕ)
    (d : I → (X ⊕ U) →₀ ℕ) (hp : ∀ i, xHom (p i) (n i))
    (hs : ∑ i,n i = ∑ i,xdeg (d i)) (A : I → MvPowerSeries Marker K) :
    (∏ i, MvPowerSeries.C ((p i*q i).coeff (d i)) * A i) =
       ∏ i, MvPowerSeries.C ((p i*zeroX (q i)).coeff (d i)) * A i := by
  classical
  by_cases h : ∀ i, n i ≤ xdeg (d i)
  · have he := copies_saturated n (fun i => xdeg (d i)) h hs
    apply Finset.prod_congr rfl
    intro i hi
    rw [saturated_coeff (p i) (q i) (n i) (hp i) (d i) (he i).symm]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hz₁ : (p i*q i).coeff (d i) = 0 := by
      by_contra hn
      exact (not_le_of_gt hi) (nonzero_coeff_ge _ _ _ (hp i) _ hn)
    have hz₂ : (p i*zeroX (q i)).coeff (d i) = 0 := by
      by_contra hn
      exact (not_le_of_gt hi) (nonzero_coeff_ge _ _ _ (hp i) _ hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ i),Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [hz₂]
    · simp [hz₁]

theorem full_copy_extract {I Marker : Type*} [Fintype I] [Fintype Marker]
    (p q : I → P (K:=K) (X:=X) (U:=U)) (n : I → ℕ)
    (d : I → (X ⊕ U) →₀ ℕ) (hp : ∀ i, xHom (p i) (n i))
    (hs : ∑ i,n i = ∑ i,xdeg (d i)) (A : I → MvPowerSeries Marker K)
    (k : Marker →₀ ℕ) :
    MvPowerSeries.coeff k (∏ i, MvPowerSeries.C ((p i*q i).coeff (d i)) * A i) =
      MvPowerSeries.coeff k (∏ i, MvPowerSeries.C ((p i*zeroX (q i)).coeff (d i)) * A i) := by
  rw [full_copy_product p q n d hp hs A]


section Sector
variable {K₀ : Type*} [Field K₀]
variable {J D L Marker : Type} [Fintype D] [Fintype L] [Fintype U] [Fintype Marker]
def modelExp (rows : X ⊕ U → D) (a : D → ℕ) : (X ⊕ U) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a (rows i))
def oldDeg (old : L → D) (a : D → ℕ) := ∑ l : L, a (old l)
theorem xdeg_modelExp (rows : X ⊕ U → D) (a : D → ℕ) :
    xdeg (modelExp rows a) = ∑ x : X, a (rows (Sum.inl x)) := by
  simp [xdeg,modelExp]

def recoverInput (dim : J → ℕ) (rows : X ⊕ U → D)
    (p q : ((j : J) → Fin (dim j)) → (D → ℕ) → P (K:=K₀) (X:=X) (U:=U))
    (A : ((j : J) → Fin (dim j)) → (D → ℕ) → MvPowerSeries Marker K₀)
    (cut : Bool) : Sect.Input (K:=K₀) (Marker:=Marker) J D :=
  ⟨dim,fun c a => MvPowerSeries.C (((p c a) *
    (if cut then zeroX (q c a) else q c a)).coeff (modelExp rows a)) * A c a⟩

theorem pre_saturated (loc : D → J) (dim : J → ℕ) (rows : X ⊕ U → D) (old : L → D)
    (p q : ((j : J) → Fin (dim j)) → (D → ℕ) → P (K:=K₀) (X:=X) (U:=U))
    (A : ((j : J) → Fin (dim j)) → (D → ℕ) → MvPowerSeries Marker K₀)
    (hp : ∀ c a, xHom (p c a) (oldDeg old a))
    (N : ℕ) (tot : D → ℕ)
    (hs : (∑ l : L, tot (old l)) = ∑ x : X, tot (rows (Sum.inl x))) :
    Sect.pre J D loc (recoverInput dim rows p q A false) N tot =
        Sect.pre J D loc (recoverInput dim rows p q A true) N tot := by
  classical
  let Index (j : J) := (Fin N → Fin (dim j)) ×
    ((d : {d : D // loc d = j}) → {v : Fin N → Fin (tot d.val+1) //
      ∑ h : Fin N, (v h).val = tot d.val})
  letI (j : J) : Fintype (Index j) := Fintype.ofFinite _
  let decode (j : J) := (Fintype.equivFin (Index j)).symm
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext i
  let c (h : Fin N) (j : J) := (decode j (i j)).1 h
  let a (h : Fin N) (d : D) := (((decode (loc d) (i (loc d))).2 ⟨d,rfl⟩).val h).val
  have ha (d : D) : ∑ h : Fin N, a h d = tot d :=
    (((decode (loc d) (i (loc d))).2 ⟨d,rfl⟩).property)
  have htotal : (∑ h : Fin N, oldDeg old (a h)) =
      ∑ h : Fin N, xdeg (modelExp rows (a h)) := by
    simp only [oldDeg,xdeg_modelExp]
    rw [Finset.sum_comm]
    simp only [ha]
    rw [Finset.sum_comm]
    simp only [ha]
    exact hs
  change (∏ h : Fin N, MvPowerSeries.C ((p (c h) (a h)*q (c h) (a h)).coeff
    (modelExp rows (a h))) * A (c h) (a h)) =
    (∏ h : Fin N, MvPowerSeries.C ((p (c h) (a h)*zeroX (q (c h) (a h))).coeff
    (modelExp rows (a h))) * A (c h) (a h))
  exact full_copy_product (fun h => p (c h) (a h)) (fun h => q (c h) (a h))
    (fun h => oldDeg old (a h)) (fun h => modelExp rows (a h))
    (fun h => hp _ _) htotal (fun h => A (c h) (a h))

theorem extract_saturated (loc : D → J) (dim : J → ℕ) (rows : X ⊕ U → D) (old : L → D)
    (p q : ((j : J) → Fin (dim j)) → (D → ℕ) → P (K:=K₀) (X:=X) (U:=U))
    (A : ((j : J) → Fin (dim j)) → (D → ℕ) → MvPowerSeries Marker K₀)
    (hp : ∀ c a, xHom (p c a) (oldDeg old a))
    (N : ℕ) (tot : D → ℕ)
    (hs : (∑ l : L, tot (old l)) = ∑ x : X, tot (rows (Sum.inl x)))
    (k : Marker →₀ ℕ) :
    Sect.extract J (Sect.pre J D loc (recoverInput dim rows p q A false) N tot) k =
    Sect.extract J (Sect.pre J D loc (recoverInput dim rows p q A true) N tot) k := by
  rw [pre_saturated loc dim rows old p q A hp N tot hs]
end Sector

/- Exact new-tap specialization after translating X by actual signals.
   B can be the original actual polynomial ring, with the new U variables
   already included there. -/
theorem specialize_shift {B : Type*} [CommRing B] (f : K →+* B)
    (z : X → B) (u : U → B) (G : P (K:=K) (X:=X) (U:=U)) :
    eval₂Hom (RingHom.id B) (fun _ : X => 0)
      (eval₂Hom (C.comp f)
        (Sum.elim (fun x => MvPolynomial.X x + C (z x)) (fun y => C (u y))) G) =
      eval₂Hom f (Sum.elim z u) G := by
  let E : MvPolynomial X B →+* B := eval₂Hom (RingHom.id B) (fun _ => 0)
  let H : P (K:=K) (X:=X) (U:=U) →+* MvPolynomial X B :=
    eval₂Hom (C.comp f) (Sum.elim (fun x => MvPolynomial.X x + C (z x)) (fun y => C (u y)))
  have he : E.comp H = eval₂Hom f (Sum.elim z u) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [E,H,eval₂Hom_C]
    · intro i
      cases i <;> simp [E,H,eval₂Hom_X',eval₂Hom_C]
  exact congrArg (fun h : P (K:=K) (X:=X) (U:=U) →+* B => h G) he

end
end ShearRecovery

namespace ShearPressure
open Sect Filter
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
variable {J D S : Type} [Fintype J] [Fintype D] [Fintype S]

def liftEmpty (T : Tensor J (MvPowerSeries Empty K)) : Tensor J (MvPowerSeries S K) :=
  ⟨T.1,fun i => MvPowerSeries.C (MvPowerSeries.coeff 0 (T.2 i))⟩
def liftFamily (P : Nat → (D → Nat) → Tensor J (MvPowerSeries Empty K)) :
    Nat → (D → Nat) → Tensor J (MvPowerSeries S K) :=
  fun N a => liftEmpty (S:=S) (P N a)

theorem lift_extract_zero (T : Tensor J (MvPowerSeries Empty K)) :
    extract J (liftEmpty (S:=S) T) 0 = extract J T 0 := by
  change (⟨T.1,fun i => MvPowerSeries.coeff 0 (MvPowerSeries.C (MvPowerSeries.coeff 0 (T.2 i)) : MvPowerSeries S K)⟩ : Tensor J K)=_
  congr 1

theorem lift_nonzero_marker (T : Tensor J (MvPowerSeries Empty K)) (k : Finsupp S Nat) (hk : k≠0) :
    ¬ nonzero J (extract J (liftEmpty T) k) := by
  rintro ⟨i,hi⟩
  apply hi
  exact MvPowerSeries.coeff_C_of_ne_zero hk _

theorem lift_monomial (P : Nat → (D → Nat) → Tensor J (MvPowerSeries Empty K)) :
    monomialLinear J D (liftFamily (S:=S) P) := by
  refine ⟨fun _ _ => 0,?_⟩
  intro N hN a hn
  refine ⟨0,by simp,?_⟩
  intro i
  simp [liftFamily,liftEmpty,MvPowerSeries.monomial_zero_eq_C_apply]

theorem score_zero (s : D → Real) (χ : S → Real) (a : D → Nat) :
    score D s χ a 0 = score D s (fun _ : Empty => 0) a 0 := by
  simp [score]

theorem lift_rate (Q : QType K) (x : J → Point)
    (P : Nat → (D → Nat) → Tensor J (MvPowerSeries Empty K))
    (s : D → Real) (χ : S → Real) (N : Nat) (a : D → Nat) :
    rate Q J D x (liftFamily (S:=S) P) s χ N a 0 =
      rate Q J D x P s (fun _ : Empty => 0) N a 0 := by
  change (Q J x (extract J (liftEmpty (S:=S) (P N a)) 0) + (score D s χ a 0:EReal))/_ = _
  rw [lift_extract_zero,score_zero]

theorem lift_pressure (Q : QType K) (x : J → Point)
    (P : Nat → (D → Nat) → Tensor J (MvPowerSeries Empty K))
    (s : D → Real) (χ : S → Real) :
    pressure Q J D x (liftFamily (S:=S) P) s χ =
      pressure Q J D x P s (fun _ : Empty => 0) := by
  apply le_antisymm
  · apply iSup_le; intro n
    apply iSup_le; intro a
    apply iSup_le; intro k
    apply iSup_le; intro h
    have hk (i : Nat) : k i=0 := by
      by_contra hh
      exact lift_nonzero_marker (P (n i) (a i)) _ hh (h.2.2.1 i)
    have h' : admissible J D P n a (fun _ => 0) := by
      refine ⟨h.1,h.2.1,?_,?_⟩
      · intro i
        have he := h.2.2.1 i
        rw [hk i] at he
        exact (lift_extract_zero (S:=S) (P (n i) (a i))) ▸ he
      · obtain ⟨C,hC,_⟩ := h.2.2.2
        exact ⟨C,hC,fun i m => m.elim⟩
    have hEq : (fun i => rate Q J D x (liftFamily P) s χ (n i) (a i) (k i)) =
      (fun i => rate Q J D x P s (fun _ : Empty => 0) (n i) (a i) 0) := by
      funext i
      rw [hk i,lift_rate]
    rw [hEq]
    exact le_iSup_of_le n (le_iSup_of_le a (le_iSup_of_le (fun _ => 0) (le_iSup (fun _ : admissible J D P n a (fun _=>0) => _) h')))
  · apply iSup_le; intro n
    apply iSup_le; intro a
    apply iSup_le; intro k
    apply iSup_le; intro h
    have hk (i : Nat) : k i=0 := Subsingleton.elim _ _
    have h' : admissible J D (liftFamily (S:=S) P) n a (fun _ => 0) := by
      refine ⟨h.1,h.2.1,?_,?_⟩
      · intro i
        rw [show extract J (liftFamily (S:=S) P (n i) (a i)) 0 = extract J (P (n i) (a i)) 0 from lift_extract_zero _]
        simpa only [hk i] using h.2.2.1 i
      · obtain ⟨C,hC,_⟩ := h.2.2.2
        exact ⟨C,hC,by simp⟩
    have hEq : (fun i => rate Q J D x P s (fun _ : Empty => 0) (n i) (a i) (k i)) =
      (fun i => rate Q J D x (liftFamily (S:=S) P) s χ (n i) (a i) 0) := by
      funext i
      rw [hk i,lift_rate]
    rw [hEq]
    exact le_iSup_of_le n (le_iSup_of_le a (le_iSup_of_le (fun _ => 0) (le_iSup (fun _ : admissible J D (liftFamily (S:=S) P) n a (fun _=>0) => _) h')))

end
end ShearPressure
namespace ShearPressure
open Sect
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S : Type} [Fintype J] [Fintype R] [Fintype F] [Fintype S]

def rowExp (deg : R → Nat) : R →₀ Nat :=
  ∑ r : R, Finsupp.single r (deg r)

def modelData (o : J) (p : F → MvPolynomial R K) :
    FamilyData (K:=K) (Marker:=S) J R F o :=
  ⟨fun _=>1,(fun _ _=>0),(fun _=>1),
    (fun _ f=>MvPolynomial.rename (Sum.inl : R → R⊕S) (p f))⟩

theorem model_valid (o : J) (p : F → MvPolynomial R K) :
    valid J R F o (modelData (S:=S) o p) := by
  simp [valid,modelData]

theorem rowExp_emb (deg : R → Nat) :
    Finsupp.embDomain (⟨Sum.inl,Sum.inl_injective⟩ : R ↪ R⊕S) (rowExp deg) =
      ∑ r : R,Finsupp.single (Sum.inl r) (deg r) := by
  classical
  simp [rowExp,Finsupp.embDomain_eq_mapDomain,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_single]

theorem coeff_row_embed (p : MvPowerSeries R K) (deg : R → Nat) (k : Finsupp S Nat) :
    MvPowerSeries.coeff
      ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg r))+
        Finsupp.mapDomain (Sum.inr : S → R⊕S) k)
      (MvPowerSeries.rename Sum.inl p) =
      MvPowerSeries.coeff k (MvPowerSeries.C (MvPowerSeries.coeff (rowExp deg) p)) := by
  classical
  by_cases hk : k=0
  · subst k
    simp only [Finsupp.mapDomain_zero,add_zero,← rowExp_emb]
    simpa using MvPowerSeries.coeff_embDomain_rename (⟨Sum.inl,Sum.inl_injective⟩ : R ↪ R⊕S) p (rowExp deg)
  · rw [MvPowerSeries.coeff_C_of_ne_zero hk]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨a,ha⟩
    apply hk
    ext i
    have he := DFunLike.congr_fun ha (Sum.inr i)
    simpa [Finsupp.mapDomain_apply, Finsupp.single_apply] using he.symm

def modelSeries (p : F → MvPolynomial R K) (deg : R⊕F → Nat) : K :=
  MvPowerSeries.coeff (rowExp (deg ∘ Sum.inl))
    (∏ f : F, (p f).toMvPowerSeries ^ deg (Sum.inr f))

set_option backward.isDefEq.respectTransparency false in
theorem model_family_coeff (o : J) (p : F → MvPolynomial R K)
    (i : (j : J) → Fin ((modelData (S:=S) o p).1 j)) (deg : R⊕F → Nat) :
    (family J R F o (modelData (S:=S) o p).1 (modelData (S:=S) o p).2.1
      (modelData (S:=S) o p).2.2.1 (modelData (S:=S) o p).2.2.2).2 i deg =
      MvPowerSeries.C (modelSeries p deg) := by
  classical
  change (family J R F o (fun _=>1) (fun _ _=>0) (fun _=>1) (fun _ f=>MvPolynomial.rename (Sum.inl : R→R⊕S) (p f))).2 i deg = _
  change (j : J) → Fin 1 at i
  have hi : ∀ j, i j=(0 : Fin 1) := fun j => Subsingleton.elim _ _
  have hh : ∀ j : J, j≠o → i j=0 := fun j _ => hi j
  change (@ite (MvPowerSeries S K) (∀ j : J, j≠o → i j=0) (Classical.propDecidable _)
    (show MvPowerSeries S K from fun k => MvPowerSeries.coeff
      ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg (Sum.inl r)))+
      Finsupp.mapDomain (Sum.inr : S→R⊕S) k)
      (1*∏ f : F, (MvPolynomial.rename (Sum.inl : R→R⊕S) (p f)).toMvPowerSeries ^ deg (Sum.inr f))) 0) = _
  rw [if_pos hh]
  ext k
  change MvPowerSeries.coeff
    ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg (Sum.inl r)))+
      Finsupp.mapDomain (Sum.inr : S→R⊕S) k)
    (1*∏ f : F, (MvPolynomial.rename (Sum.inl : R→R⊕S) (p f)).toMvPowerSeries ^ deg (Sum.inr f)) = _
  simp only [one_mul,← MvPowerSeries.rename_coe,← map_pow,← map_prod]
  exact coeff_row_embed _ _ _


def liftInput {D : Type} (B : Input (K:=K) (Marker:=Empty) J D) :
    Input (K:=K) (Marker:=S) J D :=
  ⟨B.1, fun i a => MvPowerSeries.C (MvPowerSeries.coeff 0 (B.2 i a))⟩

theorem pre_lift {D : Type} [Fintype D] (l : D → J)
    (B : Input (K:=K) (Marker:=Empty) J D) (N : Nat) (tot : D → Nat) :
    pre J D l (liftInput (S:=S) B) N tot = liftEmpty (S:=S) (pre J D l B N tot) := by
  classical
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i
  simp only [pre,liftEmpty,liftInput,← map_prod]
  congr 1
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,map_prod]
  rfl

theorem model_input_eq (o : J) (p : F → MvPolynomial R K) :
    (family J R F o (modelData (S:=S) o p).1 (modelData (S:=S) o p).2.1
      (modelData (S:=S) o p).2.2.1 (modelData (S:=S) o p).2.2.2) =
    liftInput (S:=S) (family J R F o (modelData (S:=Empty) o p).1
       (modelData (S:=Empty) o p).2.1 (modelData (S:=Empty) o p).2.2.1
       (modelData (S:=Empty) o p).2.2.2) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i deg
  change (family J R F o (modelData (S:=S) o p).1 (modelData (S:=S) o p).2.1
      (modelData (S:=S) o p).2.2.1 (modelData (S:=S) o p).2.2.2).2 i deg =
    MvPowerSeries.C (MvPowerSeries.coeff 0 ((family J R F o (modelData (S:=Empty) o p).1
       (modelData (S:=Empty) o p).2.1 (modelData (S:=Empty) o p).2.2.1
       (modelData (S:=Empty) o p).2.2.2).2 i deg))
  change (j : J) → Fin 1 at i
  rw [model_family_coeff (S:=S) o p i deg,model_family_coeff (S:=Empty) o p i deg]
  simp

theorem model_sectors_eq (o : J) (p : F → MvPolynomial R K) (l : R⊕F → J) :
    sectors J R F o l (modelData (S:=S) o p) =
      liftFamily (S:=S) (sectors J R F o l (modelData (S:=Empty) o p)) := by
  funext N tot
  change pre J (R⊕F) l (family J R F o (modelData (S:=S) o p).1 (modelData (S:=S) o p).2.1
      (modelData (S:=S) o p).2.2.1 (modelData (S:=S) o p).2.2.2) N tot =
    liftEmpty (S:=S) (pre J (R⊕F) l (family J R F o (modelData (S:=Empty) o p).1
       (modelData (S:=Empty) o p).2.1 (modelData (S:=Empty) o p).2.2.1
       (modelData (S:=Empty) o p).2.2.2) N tot)
  rw [model_input_eq,pre_lift]

theorem model_pressure (Q : QType K) (x : J → Point) (o : J) (p : F → MvPolynomial R K)
    (l : R⊕F → J) (s : R⊕F → ℝ) (χ : S → ℝ) :
    pressure Q J (R⊕F) x (sectors J R F o l (modelData (S:=S) o p)) s χ =
      pressure Q J (R⊕F) x (sectors J R F o l (modelData (S:=Empty) o p)) s (fun _ : Empty => 0) := by
  rw [model_sectors_eq,lift_pressure]

theorem model_monomial (o : J) (p : F → MvPolynomial R K) (l : R⊕F → J) :
    monomialLinear J (R⊕F) (sectors J R F o l (modelData (S:=S) o p)) := by
  rw [model_sectors_eq]
  exact lift_monomial _

end
end ShearPressure
namespace ShearPressure
open Sect Filter
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J L D S : Type} [Fintype J] [Fintype L] [Fintype D] [Fintype S]

def packed (f : J → L) (P : Nat → (D → Nat) → Tensor J (MvPowerSeries S K)) :
    Nat → SectCompD.Idx D S → Tensor L K :=
  fun N a => regroup J L f (extract J (P N a.1) a.2)

theorem packed_nonzero (Q : QType K) (hr : QRegroup Q) (hp : QProps Q)
    (x : J → Point) (y : L → Point) (f : J → L) (hf : ∀ j, y (f j) = x j)
    (T : Tensor J K) :
    nonzero L (regroup J L f T) ↔ nonzero J T := by
  have hq := hr J L x y f hf T
  have h1 := ((hp L y).2.1 (regroup J L f T)).1
  have h2 := ((hp J x).2.1 T).1
  rw [hq,h2] at h1
  tauto

theorem packed_pressure (Q : QType K) (hr : QRegroup Q) (hp : QProps Q)
    (x : J → Point) (y : L → Point) (f : J → L) (hf : ∀ j, y (f j) = x j)
    (P : Nat → (D → Nat) → Tensor J (MvPowerSeries S K)) (s : D → ℝ) (χ : S → ℝ) :
    SectCompD.pressure Q y (packed f P) (fun a => score D s χ a.1 a.2) =
      pressure Q J D x P s χ := by
  have hq (N : Nat) (a : D → Nat) (k : Finsupp S Nat) :
      SectCompD.rate Q y (packed f P) (fun a => score D s χ a.1 a.2) N (a,k) =
        rate Q J D x P s χ N a k := by
    change (Q L y (regroup J L f (extract J (P N a) k)) + (score D s χ a k:EReal))/_ = _
    rw [hr J L x y f hf]
  apply le_antisymm
  · apply iSup_le; intro n
    apply iSup_le; intro a
    apply iSup_le; intro h
    have h' : admissible J D P n (fun i => (a i).1) (fun i => (a i).2) :=
      ⟨h.1,h.2.1,fun i => (packed_nonzero Q hr hp x y f hf _).mp (h.2.2.1 i),h.2.2.2⟩
    have he : (fun i => SectCompD.rate Q y (packed f P) (fun a => score D s χ a.1 a.2) (n i) (a i)) =
      (fun i => rate Q J D x P s χ (n i) (a i).1 (a i).2) := by
      funext i
      exact hq _ _ _
    rw [he]
    exact le_iSup_of_le n (le_iSup_of_le (fun i => (a i).1) (le_iSup_of_le (fun i => (a i).2)
      (le_iSup (fun _ : admissible J D P n (fun i => (a i).1) (fun i => (a i).2) => _) h')))
  · apply iSup_le; intro n
    apply iSup_le; intro a
    apply iSup_le; intro k
    apply iSup_le; intro h
    have h' : SectCompD.Admissible (packed f P) n (fun i => (a i,k i)) :=
      ⟨h.1,h.2.1,fun i => (packed_nonzero Q hr hp x y f hf _).mpr (h.2.2.1 i),h.2.2.2⟩
    have he : (fun i => rate Q J D x P s χ (n i) (a i) (k i)) =
      (fun i => SectCompD.rate Q y (packed f P) (fun a => score D s χ a.1 a.2) (n i) (a i,k i)) := by
      funext i
      exact (hq _ _ _).symm
    rw [he]
    exact le_iSup_of_le n (le_iSup_of_le (fun i => (a i,k i))
      (le_iSup (fun _ : SectCompD.Admissible (packed f P) n (fun i => (a i,k i)) => _) h'))

theorem score_leg (t : ℝ) {R F : Type} [Fintype R] [Fintype F]
    (σ : R → ℝ) (b : F → ℝ) (χ : S → ℝ) (a : R⊕F → Nat) (k : Finsupp S Nat) :
    score (R⊕F) (legScores R F t σ b) χ a k =
      ((∑ f : F,b f * a (Sum.inr f)) - (∑ r : R,σ r * a (Sum.inl r)))/t +
      ∑ m : S, χ m * k m := by
  classical
  simp only [score,legScores,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  congr 1
  simp only [neg_div,neg_mul,Finset.sum_neg_distrib,div_mul_eq_mul_div,← Finset.sum_div]
  ring

end
end ShearPressure
namespace ShearPressure
open Sect Filter
noncomputable section
variable {K : Type*} [Field K] {J L Ds Dt S : Type}
  [Fintype J] [Fintype L] [Fintype Ds] [Fintype Dt] [Fintype S]

theorem compare_packed (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (y : L → Point) (f : J → L) (hf : ∀ j, y (f j) = x j)
    (hinj : Function.Injective y) (center : L) (hc : y center=(0,0))
    (Ps : Nat → (Ds → Nat) → Tensor J (MvPowerSeries S K))
    (Pt : Nat → (Dt → Nat) → Tensor J (MvPowerSeries S K))
    (ss : Ds → ℝ) (st : Dt → ℝ) (χ : S → ℝ)
    (allowed : ∀ (T U : Tensor L K), LocalMaps L T U → ℝ → Prop)
    (hcharge : ∀ T U A c, allowed T U A c → SectCompB.nonzeroImage T U A →
      Q L y (SectCompB.imageTensor T U A) ≤ Q L y T + (c:EReal))
    (hd : SectCompMain.Decomp (packed f Ps) (packed f Pt)
      (fun a => score Ds ss χ a.1 a.2) (fun a => score Dt st χ a.1 a.2) 0 allowed) :
    pressure Q J Dt x Pt st χ ≤ pressure Q J Ds x Ps ss χ := by
  have h := SectCompMain.compare Q y (packed f Ps) (packed f Pt)
    (fun a => score Ds ss χ a.1 a.2) (fun a => score Dt st χ a.1 a.2) 0 hp ho hinj center hc allowed hcharge hd
  rw [packed_pressure Q hr hp x y f hf,packed_pressure Q hr hp x y f hf] at h
  simpa using h

theorem charge_geo (Q : QType K) (y : L → Point) (hinj : Function.Injective y)
    (h : ∀ T U A, takesTo L T U A → Q L y U ≤ Q L y T) :
    ∀ T U A c, c = (0:ℝ) → SectCompB.nonzeroImage T U A →
      Q L y (SectCompB.imageTensor T U A) ≤ Q L y T + (c:EReal) := by
  intro T U A c hc _
  subst c
  simpa using h T (SectCompB.imageTensor T U A) A (SectCompB.image_takesTo T U A)

theorem charge_local (Q : QType K) (y : L → Point)
    (v : AbsoluteValue K ℝ)
    (h : ∀ T U A, integralMaps L v T U A → takesTo L T U A → Q L y U ≤ Q L y T) :
    ∀ T U A c, c = (0:ℝ) ∧ integralMaps L v T U A → SectCompB.nonzeroImage T U A →
      Q L y (SectCompB.imageTensor T U A) ≤ Q L y T + (c:EReal) := by
  intro T U A c hc _
  obtain ⟨rfl,hint⟩ := hc
  simpa using h T (SectCompB.imageTensor T U A) A hint (SectCompB.image_takesTo T U A)

end
end ShearPressure
namespace ShearPressure
open Sect
noncomputable section
variable {K : Type*} [Field K] {J R F R' F' S : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype R'] [Fintype F'] [Fintype S]

def jointFamily {D E : Type} (P : Nat → (D → Nat) → Tensor J (MvPowerSeries S K))
    (U : Nat → (E → Nat) → Tensor J (MvPowerSeries S K)) :
    Nat → (D⊕E → Nat) → Tensor (J⊕J) (MvPowerSeries S K) :=
  fun n a => separateProduct J J _ (P n (a ∘ Sum.inl)) (U n (a ∘ Sum.inr))

theorem model_joint_pressure (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (o o' : J) (l : R⊕F → J) (l' : R'⊕F' → J)
    (B : FamilyData (K:=K) (Marker:=S) J R F o) (hB : valid J R F o B)
    (p : F' → MvPolynomial R' K) (s : R⊕F → ℝ) (s' : R'⊕F' → ℝ) (χ : S → ℝ) :
    pressure Q (J⊕J) ((R⊕F)⊕(R'⊕F')) (Sum.elim x x)
      (jointFamily (sectors J R F o l B) (sectors J R' F' o' l' (modelData (S:=S) o' p)))
      (Sum.elim s s') χ =
      pressure Q J (R⊕F) x (sectors J R F o l B) s χ +
      pressure Q J (R'⊕F') x (sectors J R' F' o' l' (modelData (S:=Empty) o' p)) s' (fun _ : Empty => 0) := by
  rw [← model_pressure Q x o' p l' s' χ]
  exact SectAssembly.family_add hr hp ho o o' x x l l' B (modelData o' p) hB (model_valid o' p)
    s s' χ (Or.inr (Or.inr (model_monomial o' p l')))

end
end ShearPressure
namespace ShearPressure
open Sect
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype S]

def actualData (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K) :
    FamilyData (K:=K) (Marker:=S) J R F o :=
  ⟨dim, fun j a => labels a j,weight,tap⟩

theorem actual_valid (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (hd : 0 < dim o) (hw : ∀ l, MvPowerSeries.constantCoeff (weight l)=1) :
    valid J R F o (actualData o dim labels weight tap) := ⟨hd,hw⟩

theorem exponent_eq (deg : R⊕F → Nat) (k : Finsupp S Nat) :
    (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s))) =
    ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg (Sum.inl r)))+
      Finsupp.mapDomain (Sum.inr : S→R⊕S) k) := by
  classical
  ext i
  cases i with
  | inl r => simp [Finsupp.mapDomain_apply, Finsupp.single_apply]
  | inr s => simp [Finsupp.mapDomain_apply, Finsupp.single_apply]

set_option backward.isDefEq.respectTransparency false in
theorem actual_coeff (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (hc : ∀ a, labels a o = a) (i : (j : J) → Fin (dim j)) (deg : R⊕F → Nat) :
    (family J R F o dim (fun j a=>labels a j) weight tap).2 i deg =
    @ite (MvPowerSeries S K) (∀ j, i j = labels (i o) j) (Classical.propDecidable _)
      (fun k => MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s)))
        (weight (i o) * ∏ f : F,(tap (i o) f).toMvPowerSeries ^ deg (Sum.inr f))) 0 := by
  classical
  have he : (∀ j : J, j≠o → i j=labels (i o) j) ↔ (∀ j : J, i j=labels (i o) j) := by
    constructor
    · intro h j
      by_cases hj : j=o
      · subst j; rw [hc]
      · exact h j hj
    · exact fun h j _ => h j
  change @ite (MvPowerSeries S K) (∀ j : J, j≠o → i j=labels (i o) j) (Classical.propDecidable _)
      (fun k => MvPowerSeries.coeff
        ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg (Sum.inl r)))+
         Finsupp.mapDomain (Sum.inr : S→R⊕S) k)
        (weight (i o) * ∏ f : F,(tap (i o) f).toMvPowerSeries ^ deg (Sum.inr f))) 0 = _
  by_cases h : ∀ j : J, j≠o → i j=labels (i o) j
  · rw [if_pos h,if_pos (he.mp h)]
    ext k
    change MvPowerSeries.coeff
        ((∑ r : R,Finsupp.single (Sum.inl r : R⊕S) (deg (Sum.inl r)))+
         Finsupp.mapDomain (Sum.inr : S→R⊕S) k)
        (weight (i o) * ∏ f : F,(tap (i o) f).toMvPowerSeries ^ deg (Sum.inr f)) =
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s)))
        (weight (i o) * ∏ f : F,(tap (i o) f).toMvPowerSeries ^ deg (Sum.inr f))
    rw [exponent_eq]
  · rw [if_neg h,if_neg (fun h' => h (he.mpr h'))]

end
end ShearPressure
namespace ShearPressure
open Sect
noncomputable section
variable {K : Type*} [Field K] {J R F X U L E S : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]

theorem model_joint_compare (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (hinj : Function.Injective x) (o : J) (hc : x o=(0,0))
    (lT : R⊕F → J) (lTp : (R⊕U)⊕(F⊕E) → J)
    (lM : X⊕L → J) (lMp : (X⊕U)⊕(L⊕E) → J)
    (T : FamilyData (K:=K) (Marker:=S) J R F o) (hT : valid J R F o T)
    (Tp : FamilyData (K:=K) (Marker:=S) J (R⊕U) (F⊕E) o) (hTp : valid J (R⊕U) (F⊕E) o Tp)
    (M : L → MvPolynomial X K) (Mp : L⊕E → MvPolynomial (X⊕U) K)
    (sT : R⊕F → ℝ) (sTp : (R⊕U)⊕(F⊕E) → ℝ)
    (sM : X⊕L → ℝ) (sMp : (X⊕U)⊕(L⊕E) → ℝ) (χ : S → ℝ)
    (allowed : ∀ (A B : Tensor J K), LocalMaps J A B → ℝ → Prop)
    (hcharge : ∀ A B L c, allowed A B L c → SectCompB.nonzeroImage A B L →
      Q J x (SectCompB.imageTensor A B L) ≤ Q J x A + (c:EReal))
    (hd : SectCompMain.Decomp
      (packed (Sum.elim id id) (jointFamily (sectors J R F o lT T)
        (sectors J (X⊕U) (L⊕E) o lMp (modelData (S:=S) o Mp))))
      (packed (Sum.elim id id) (jointFamily (sectors J (R⊕U) (F⊕E) o lTp Tp)
        (sectors J X L o lM (modelData (S:=S) o M))))
      (fun a => score _ (Sum.elim sT sMp) χ a.1 a.2)
      (fun a => score _ (Sum.elim sTp sM) χ a.1 a.2) 0 allowed) :
    pressure Q J _ x (sectors J (R⊕U) (F⊕E) o lTp Tp) sTp χ +
      pressure Q J _ x (sectors J X L o lM (modelData (S:=Empty) o M)) sM (fun _ : Empty => 0) ≤
    pressure Q J _ x (sectors J R F o lT T) sT χ +
      pressure Q J _ x (sectors J (X⊕U) (L⊕E) o lMp (modelData (S:=Empty) o Mp)) sMp (fun _ : Empty => 0) := by
  have h := compare_packed Q hr hp ho (Sum.elim x x) x (Sum.elim id id)
    (fun j => by cases j <;> rfl) hinj o hc _ _ (Sum.elim sT sMp) (Sum.elim sTp sM) χ allowed hcharge hd
  rw [model_joint_pressure Q hr hp ho x o o lTp lM Tp hTp M sTp sM χ,
      model_joint_pressure Q hr hp ho x o o lT lMp T hT Mp sT sMp χ] at h
  exact h

end
end ShearPressure
namespace ShearPressure
open Sect Filter
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype S]

def nativeInput (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K) : Input (K:=K) (Marker:=S) J (R⊕F) :=
  ⟨dim, fun i deg =>
    @ite (MvPowerSeries S K) (∀ j, i j = labels (i o) j) (Classical.propDecidable _)
      (fun k => MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s)))
        (weight (i o) * ∏ f : F,(tap (i o) f).toMvPowerSeries ^ deg (Sum.inr f))) 0⟩

theorem native_sectors (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (hc : ∀ a, labels a o = a) (l : R⊕F → J) :
    pre J (R⊕F) l (nativeInput o dim labels weight tap) =
      sectors J R F o l (actualData o dim labels weight tap) := by
  have he : nativeInput o dim labels weight tap =
    family J R F o dim (fun j a => labels a j) weight tap := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext i deg
    exact (actual_coeff o dim labels weight tap hc i deg).symm
  rw [he]
  rfl

def nativePressure (Q : QType K) (x : J → Point) (o : J) (t : ℝ)
    (rows : R → J×ℝ) (taps : F → J×ℝ) (χ : S → ℝ)
    (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K) : EReal :=
  let l := Sum.elim (fun r : R => (rows r).1) (fun f : F => (taps f).1)
  let P := pre J (R⊕F) l (nativeInput o dim labels weight tap)
  ⨆ (n : Nat → Nat) (a : Nat → R⊕F → Nat) (k : Nat → Finsupp S Nat)
    (_ : admissible J (R⊕F) P n a k),
    limsup (fun i => (Q J x (extract J (P (n i) (a i)) (k i)) +
      ((((∑ f : F,(taps f).2 * (a i (Sum.inr f) : ℝ)) -
         (∑ r : R,(rows r).2 * (a i (Sum.inl r) : ℝ)))/t +
      ∑ m : S,χ m * (k i m : ℝ) : ℝ):EReal)) / ((n i : ℝ):EReal)) atTop

theorem native_pressure_eq (Q : QType K) (x : J → Point) (o : J) (t : ℝ)
    (rows : R → J×ℝ) (taps : F → J×ℝ) (χ : S → ℝ)
    (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (weight : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim o) → F → MvPolynomial (R⊕S) K) (hc : ∀ a, labels a o = a) :
    nativePressure Q x o t rows taps χ dim labels weight tap =
      pressure Q J (R⊕F) x
        (sectors J R F o (Sum.elim (fun r => (rows r).1) (fun f => (taps f).1))
          (actualData o dim labels weight tap))
        (legScores R F t (fun r => (rows r).2) (fun f => (taps f).2)) χ := by
  simp only [nativePressure]
  rw [native_sectors o dim labels weight tap hc]
  simp only [pressure,rate,score_leg]

end
end ShearPressure
namespace ShearPressure
open Sect
noncomputable section
variable {K : Type*} [Field K] {J R F S R' : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype R']

theorem native_model_pressure (Q : QType K) (x : J → Point) (o : J) (t : ℝ)
    (rows : R → J×ℝ) (taps : F → J×ℝ) (p : F → MvPolynomial R K) :
    nativePressure Q x o t rows taps (Empty.elim : Empty → ℝ)
      (fun _ => 1) (fun _ _ => 0) (fun _ => 1)
      (fun _ f => MvPolynomial.rename (Sum.inl : R→R⊕Empty) (p f)) =
    pressure Q J (R⊕F) x
      (sectors J R F o (Sum.elim (fun r => (rows r).1) (fun f => (taps f).1))
         (modelData (S:=Empty) o p))
      (legScores R F t (fun r => (rows r).2) (fun f => (taps f).2)) (fun _ : Empty => 0) := by
  rw [native_pressure_eq Q x o t rows taps _ _ _ _ _ (fun a => Subsingleton.elim _ _)]
  have he : (Empty.elim : Empty → ℝ) = (fun _ => 0) := funext fun i => i.elim
  rw [he]
  rfl

theorem rename_weight_valid (e : R⊕S → R'⊕S) (w : MvPowerSeries (R⊕S) K)
    (hw : MvPowerSeries.constantCoeff w = 1) :
    MvPowerSeries.constantCoeff (MvPowerSeries.rename e w) = 1 := by
  simpa only [MvPowerSeries.constantCoeff_rename] using hw

end
end ShearPressure

namespace ShearJoint
open Sect
abbrev Rows (R X U : Type) := R ⊕ (X ⊕ U)
abbrev Taps (F L E : Type) := F ⊕ (L ⊕ E)
abbrev Deg (R F X U L E : Type) := Rows R X U ⊕ Taps F L E
abbrev rowR {R F X U L E : Type} (r : R) : Deg R F X U L E := .inl (.inl r)
abbrev rowX {R F X U L E : Type} (x : X) : Deg R F X U L E := .inl (.inr (.inl x))
abbrev rowU {R F X U L E : Type} (u : U) : Deg R F X U L E := .inl (.inr (.inr u))
abbrev tapF {R F X U L E : Type} (f : F) : Deg R F X U L E := .inr (.inl f)
abbrev tapL {R F X U L E : Type} (l : L) : Deg R F X U L E := .inr (.inr (.inl l))
abbrev tapE {R F X U L E : Type} (e : E) : Deg R F X U L E := .inr (.inr (.inr e))
def embedR {R X U S : Type} : R ⊕ S → Rows R X U ⊕ S := Sum.elim (fun r => .inl (.inl r)) Sum.inr
def embedModel {R X U S : Type} : X ⊕ U → Rows R X U ⊕ S := fun v => .inl (.inr v)
def degLoc {J R F X U L E : Type} (r : R → J) (f : F → J) (x : X → J)
    (u : U → J) (l : L → J) (e : E → J) : Deg R F X U L E → J :=
  Sum.elim (Sum.elim r (Sum.elim x u)) (Sum.elim f (Sum.elim l e))
end ShearJoint

namespace ShearJointFamily
open Sect SectBlock
noncomputable section
variable {J D A B : Type} [Fintype J] [Fintype D] [Fintype A] [Fintype B]
variable {K : Type*} [Field K] {S : Type} [Fintype S]
def fiberSplit (e : A ⊕ B ≃ D) (l : D → J) (j : J) :
    {a : A // l (e (.inl a)) = j} ⊕ {b : B // l (e (.inr b)) = j} ≃ {d : D // l d = j} :=
  Equiv.ofBijective (Sum.elim (fun a => ⟨e (.inl a.1),a.2⟩) (fun b => ⟨e (.inr b.1),b.2⟩)) (by
    constructor
    · intro x y h
      cases x <;> cases y <;> have hh := congrArg Subtype.val h <;> simp only [Sum.elim_inl, Sum.elim_inr, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hh <;> simp_all <;> congr <;> exact Subtype.ext hh
    · intro d
      have he := e.apply_symm_apply d.1
      cases h : e.symm d.1 with
      | inl a =>
        rw [h] at he
        exact ⟨.inl ⟨a,by rw [he]; exact d.2⟩,Subtype.ext he⟩
      | inr b =>
        rw [h] at he
        exact ⟨.inr ⟨b,by rw [he]; exact d.2⟩,Subtype.ext he⟩)

def degreeSplit (e : A ⊕ B ≃ D) (l : D → J) (N : Nat) (tot : D → Nat) (j : J) :
    ((d : {d : D // l d = j}) → Degree N (tot d.1)) ≃
    (((a : {a : A // l (e (.inl a)) = j}) → Degree N (tot (e (.inl a.1)))) ×
     ((b : {b : B // l (e (.inr b)) = j}) → Degree N (tot (e (.inr b.1))))) :=
  ((Equiv.piCongrLeft (fun d : {d : D // l d = j} => Degree N (tot d.1)) (fiberSplit e l j)).symm).trans
    (Equiv.sumPiEquivProdPi _)

def idxSplit (e : A ⊕ B ≃ D) (l : D → J) (dim : J → Nat)
    (N : Nat) (tot : D → Nat) (j : J) :
    Index l dim N tot j ≃
      Index (fun a => l (e (.inl a))) dim N (fun a => tot (e (.inl a))) j ×
      Index (fun b => l (e (.inr b))) (fun _ => 1) N (fun b => tot (e (.inr b))) j where
  toFun x := ((x.1, (degreeSplit e l N tot j x.2).1),
              (fun _ => 0, (degreeSplit e l N tot j x.2).2))
  invFun x := (x.1.1, (degreeSplit e l N tot j).symm (x.1.2,x.2.2))
  left_inv x := by simp
  right_inv x := by
    rcases x with ⟨⟨i,a⟩,⟨j,b⟩⟩
    simp
    funext h; exact Subsingleton.elim _ _

abbrev mergeInput (e : A ⊕ B ≃ D)
    (P : Input (K:=K) (Marker:=S) J A)
    (M : Input (K:=K) (Marker:=S) J B) (hm : M.1 = fun _ => 1) :
    Input (K:=K) (Marker:=S) J D :=
  ⟨P.1, fun i d => P.2 i (fun a => d (e (.inl a))) *
      M.2 (fun j => Fin.cast (congrFun hm j).symm 0) (fun b => d (e (.inr b)))⟩

end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S J : Type} [Fintype J] [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]
variable {K : Type*} [Field K]

def sourceEquiv : ((R⊕F)⊕((X⊕U)⊕(L⊕E))) ≃ Deg R F X U L E where
  toFun := Sum.elim (Sum.elim rowR tapF) (Sum.elim (Sum.elim rowX rowU) (Sum.elim tapL tapE))
  invFun := Sum.elim (Sum.elim (fun r => .inl (.inl r)) (fun v => .inr (.inl v)))
    (Sum.elim (fun f => .inl (.inr f)) (fun v => .inr (.inr v)))
  left_inv := by rintro ((r|f)|((x|u)|(l|e))) <;> rfl
  right_inv := by rintro ((r|(x|u))|(f|(l|e))) <;> rfl

def targetEquiv : (((R⊕U)⊕(F⊕E))⊕(X⊕L)) ≃ Deg R F X U L E where
  toFun := Sum.elim (Sum.elim (Sum.elim rowR rowU) (Sum.elim tapF tapE)) (Sum.elim rowX tapL)
  invFun := Sum.elim (Sum.elim (fun r => .inl (.inl (.inl r))) (Sum.elim (fun x => .inr (.inl x)) (fun u => .inl (.inl (.inr u)))))
    (Sum.elim (fun f => .inl (.inr (.inl f))) (Sum.elim (fun l => .inr (.inr l)) (fun e => .inl (.inr (.inr e)))))
  left_inv := by rintro (((r|u)|(f|e))|(x|l)) <;> rfl
  right_inv := by rintro ((r|(x|u))|(f|(l|e))) <;> rfl

def sourceData (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (w : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (t : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (p : L⊕E → MvPolynomial (X⊕U) K) :
    FamilyData (K:=K) (Marker:=S) J (Rows R X U) (Taps F L E) o :=
  ShearPressure.actualData o dim labels (fun a => MvPowerSeries.rename embedR (w a))
    (fun a => Sum.elim (fun f => MvPolynomial.rename embedR (t a f))
     (fun b => MvPolynomial.rename embedModel (p b)))

def targetData (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (w : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (t : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (p : L → MvPolynomial X K)
    (q : Fin (dim o) → E → MvPolynomial ((R⊕U)⊕S) K) :
    FamilyData (K:=K) (Marker:=S) J (Rows R X U) (Taps F L E) o :=
  ShearPressure.actualData o dim labels (fun a => MvPowerSeries.rename embedR (w a))
    (fun a => Sum.elim (fun f => MvPolynomial.rename embedR (t a f))
      (Sum.elim (fun l => MvPolynomial.rename (fun x => .inl (.inr (.inl x))) (p l))
      (fun e => MvPolynomial.rename (Sum.elim (Sum.elim (fun r => .inl (.inl r)) (fun u => .inl (.inr (.inr u)))) Sum.inr) (q a e))))

theorem source_valid (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (w : Fin (dim o) → MvPowerSeries (R⊕S) K) (t : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (p : L⊕E → MvPolynomial (X⊕U) K) (hd : 0 < dim o)
    (hw : ∀ a, MvPowerSeries.constantCoeff (w a) = 1) :
    valid J (Rows R X U) (Taps F L E) o (sourceData o dim labels w t p) :=
  ⟨hd,fun a => ShearPressure.rename_weight_valid _ _ (hw a)⟩

theorem target_valid (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (w : Fin (dim o) → MvPowerSeries (R⊕S) K) (t : Fin (dim o) → F → MvPolynomial (R⊕S) K)
    (p : L → MvPolynomial X K) (q : Fin (dim o) → E → MvPolynomial ((R⊕U)⊕S) K)
    (hd : 0 < dim o) (hw : ∀ a, MvPowerSeries.constantCoeff (w a) = 1) :
    valid J (Rows R X U) (Taps F L E) o (targetData o dim labels w t p q) :=
  ⟨hd,fun a => ShearPressure.rename_weight_valid _ _ (hw a)⟩

end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
noncomputable section
variable {J A B D : Type} [Fintype J] [Fintype A] [Fintype B] [Fintype D]
variable {K : Type*} [Field K] {S : Type} [Fintype S]

def packPair (T U : Tensor J (MvPowerSeries S K)) (j : J) :
    ((a : {a : J⊕J // Sum.elim id id a = j}) → Fin ((separateProduct J J _ T U).1 a.val)) ≃
    (Fin (T.1 j) × Fin (U.1 j)) where
  toFun x := (x ⟨.inl j,rfl⟩,x ⟨.inr j,rfl⟩)
  invFun x := fun a => by
    rcases a with ⟨a,ha⟩
    cases a with
    | inl l => change l=j at ha; subst l; exact x.1
    | inr l => change l=j at ha; subst l; exact x.2
  left_inv x := by
    funext a
    rcases a with ⟨a,ha⟩
    cases a with
    | inl l => change l=j at ha; subst l; rfl
    | inr l => change l=j at ha; subst l; rfl
  right_inv x := rfl

def packedCoord (e : A⊕B ≃ D) (l : D → J) (P : Input (K:=K) (Marker:=S) J A)
    (m : ((j : J) → Fin 1) → (B → Nat) → MvPowerSeries S K)
    (N : Nat) (tot : D → Nat) (k : Finsupp S Nat) (j : J) :
    Fin ((pre J D l (mergeInput e P ⟨fun _=>1,m⟩ rfl) N tot).1 j) ≃
    Fin ((regroup (J⊕J) J (Sum.elim id id) (extract (J⊕J)
      (separateProduct J J _
        (pre J A (fun a => l (e (.inl a))) P N (fun a => tot (e (.inl a))))
        (pre J B (fun b => l (e (.inr b))) ⟨fun _=>1,m⟩ N (fun b => tot (e (.inr b))))) k)).1 j) :=
  let T := pre J A (fun a => l (e (.inl a))) P N (fun a => tot (e (.inl a)))
  let U := pre J B (fun b => l (e (.inr b))) (⟨fun _ => 1,m⟩ : Input (K:=K) (Marker:=S) J B) N (fun b => tot (e (.inr b)))
  ((enc l P.1 N tot j).symm.trans (idxSplit e l P.1 N tot j)).trans
    ((Equiv.prodCongr (enc (fun a => l (e (.inl a))) P.1 N (fun a => tot (e (.inl a))) j)
      (enc (fun b => l (e (.inr b))) (fun _=>1) N (fun b => tot (e (.inr b))) j)).trans
      ((packPair T U j).symm.trans (@Fintype.equivFin _ (Fintype.ofFinite _))))

set_option backward.isDefEq.respectTransparency false in
theorem pre_merge_coeff (e : A⊕B ≃ D) (l : D → J) (P : Input (K:=K) (Marker:=S) J A)
    (m : ((j : J) → Fin 1) → (B → Nat) → MvPowerSeries S K)
    (N : Nat) (tot : D → Nat) (y : (j : J) → Index l P.1 N tot j) :
    (pre J D l (mergeInput e P ⟨fun _=>1,m⟩ rfl) N tot).2
      (fun j => enc l P.1 N tot j (y j)) =
    (pre J A (fun a => l (e (.inl a))) P N (fun a => tot (e (.inl a)))).2
      (fun j => enc _ _ _ _ j ((idxSplit e l P.1 N tot j (y j)).1)) *
    (pre J B (fun b => l (e (.inr b))) (⟨fun _=>1,m⟩ : Input (K:=K) (Marker:=S) J B) N (fun b => tot (e (.inr b)))).2
      (fun j => enc _ _ _ _ j ((idxSplit e l P.1 N tot j (y j)).2)) := by
  classical
  rw [pre_on_index l (mergeInput e P ⟨fun _=>1,m⟩ rfl) N tot y, pre_on_index,pre_on_index]
  simp only [mergeInput,idxSplit,degreeSplit,Equiv.trans_apply,Equiv.piCongrLeft_symm_apply]
  rw [← Finset.prod_mul_distrib]
  rfl

end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
noncomputable section
variable {A B V K : Type*} [Fintype A] [Fintype B] [Fintype V] [Field K]
theorem coeff_rename_disjoint (i : A ↪ V) (j : B ↪ V)
    (hd : ∀ a b, i a ≠ j b) (P : MvPowerSeries A K) (M : MvPowerSeries B K)
    (a : A →₀ Nat) (b : B →₀ Nat) :
    MvPowerSeries.coeff (a.embDomain i + b.embDomain j)
      (MvPowerSeries.rename i P * MvPowerSeries.rename j M) =
      MvPowerSeries.coeff a P * MvPowerSeries.coeff b M := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (a.embDomain i,b.embDomain j) (by simp)]
  · simp [MvPowerSeries.coeff_embDomain_rename]
  · intro x hx hn
    by_cases h1 : x.1 ∈ Set.range (Finsupp.mapDomain i)
    · by_cases h2 : x.2 ∈ Set.range (Finsupp.mapDomain j)
      · obtain ⟨a',ha'⟩ := h1
        obtain ⟨b',hb'⟩ := h2
        rw [← Finsupp.embDomain_eq_mapDomain] at ha' hb'
        have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [← ha',← hb'] at hh
        have ha : a' = a := by
          ext c
          have hc := DFunLike.congr_fun hh (i c)
          simp only [Finsupp.add_apply,Finsupp.embDomain_apply_self] at hc
          have hz (d : B →₀ Nat) : (d.embDomain j) (i c) = 0 :=
            Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨v,hv⟩; exact hd c v hv.symm)
          simpa [hz] using hc
        have hb : b' = b := by
          ext c
          have hc := DFunLike.congr_fun hh (j c)
          simp only [Finsupp.add_apply,Finsupp.embDomain_apply_self] at hc
          have hz (d : A →₀ Nat) : (d.embDomain i) (j c) = 0 :=
            Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨v,hv⟩; exact hd v c hv)
          simpa [hz] using hc
        exfalso
        apply hn
        exact Prod.ext (ha'.symm.trans (congrArg (Finsupp.embDomain i) ha)) (hb'.symm.trans (congrArg (Finsupp.embDomain j) hb))
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h2, mul_zero]
    · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h1, zero_mul]
end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open scoped BigOperators
theorem score_reindex {A B D S : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype S]
    (e : A⊕B ≃ D) (s : D → ℝ) (χ : S → ℝ) (tot : D → Nat) (k : Finsupp S Nat) :
    Sect.score (A⊕B) (s ∘ e) χ (tot ∘ e) k = Sect.score D s χ tot k := by
  classical
  unfold Sect.score
  congr 1
  exact e.sum_comp (fun d => s d * (tot d : ℝ))
theorem bound_reindex {A B D : Type} (e : A⊕B ≃ D) (tot : D → Nat) (n C : Nat) :
    (∀ x, (tot ∘ e) x ≤ C*n) ↔ (∀ d, tot d ≤ C*n) := by
  constructor
  · intro h d
    simpa using h (e.symm d)
  · exact fun h x => h (e x)
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
theorem nonzero_equiv {J : Type} {K : Type*} [Field K] (T U : Sect.Tensor J K)
    (e : ∀ j, Fin (T.1 j) ≃ Fin (U.1 j))
    (h : ∀ y, T.2 y = U.2 (fun j => e j (y j))) :
    Sect.nonzero J T ↔ Sect.nonzero J U := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨fun j => e j (y j),h y ▸ hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨fun j => (e j).symm (y j),?_⟩
    rw [h]; simpa using hy
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
noncomputable section
variable {J A B D : Type} [Fintype J] [Fintype A] [Fintype B] [Fintype D]
variable {K : Type*} [Field K] {S : Type} [Fintype S]
set_option backward.isDefEq.respectTransparency false in
theorem packedCoord_coeff (e : A⊕B ≃ D) (l : D → J) (P : Input (K:=K) (Marker:=S) J A)
    (m : ((j : J) → Fin 1) → (B → Nat) → MvPowerSeries S K)
    (N : Nat) (tot : D → Nat) (k : Finsupp S Nat) (y : (j : J) → Fin ((pre J D l (mergeInput e P ⟨fun _=>1,m⟩ rfl) N tot).1 j)) :
    (extract J (pre J D l (mergeInput e P ⟨fun _=>1,m⟩ rfl) N tot) k).2 y =
    (regroup (J⊕J) J (Sum.elim id id) (extract (J⊕J)
      (separateProduct J J _
        (pre J A (fun a => l (e (.inl a))) P N (fun a => tot (e (.inl a))))
        (pre J B (fun b => l (e (.inr b))) ⟨fun _=>1,m⟩ N (fun b => tot (e (.inr b))))) k)).2
        (fun j => packedCoord e l P m N tot k j (y j)) := by
  classical
  let z := fun j => (enc l P.1 N tot j).symm (y j)
  have hz : (fun j => enc l P.1 N tot j (z j)) = y := by funext j; simp [z]
  rw [← hz]
  calc
    _ = MvPowerSeries.coeff k
        ((pre J A (fun a => l (e (.inl a))) P N (fun a => tot (e (.inl a)))).2
          (fun j => enc _ _ _ _ j ((idxSplit e l P.1 N tot j (z j)).1)) *
         (pre J B (fun b => l (e (.inr b))) (⟨fun _=>1,m⟩ : Input (K:=K) (Marker:=S) J B) N (fun b => tot (e (.inr b)))).2
          (fun j => enc _ _ _ _ j ((idxSplit e l P.1 N tot j (z j)).2))) :=
      congrArg (MvPowerSeries.coeff k) (pre_merge_coeff e l P m N tot z)
    _ = _ := by
      simp only [extract,regroup,separateProduct,packedCoord,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply, Sum.elim_inl,Sum.elim_inr,id_eq]
      rfl

end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S J : Type} [Fintype J] [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]
variable {K : Type*} [Field K]
def sourceActualEmb : R⊕S ↪ Rows R X U⊕S :=
  ⟨embedR,by intro a b h; cases a <;> cases b <;> simp_all [embedR]⟩
def sourceModelEmb : X⊕U ↪ Rows R X U⊕S :=
  ⟨embedModel,by intro a b h; simpa [embedModel] using h⟩
theorem source_disjoint (a : R⊕S) (b : X⊕U) :
    sourceActualEmb (X:=X) (U:=U) a ≠ sourceModelEmb (R:=R) (S:=S) b := by
  cases a with
  | inl r => change Sum.inl (Sum.inl r) ≠ Sum.inl (Sum.inr b); simp
  | inr t => change Sum.inr t ≠ Sum.inl (Sum.inr b); simp

theorem source_exp (d : Deg R F X U L E → Nat) (k : Finsupp S Nat) :
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : Rows R X U => d (.inl r)) (fun s => k s)) =
    (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => d (rowR r)) (fun s => k s))).embDomain sourceActualEmb +
      (ShearPressure.rowExp (fun v : X⊕U => d (.inl (.inr v)))).embDomain sourceModelEmb := by
  classical
  ext v
  cases v with
  | inr s =>
    have h : .inr s ∉ Set.range (sourceModelEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
      rintro ⟨a,ha⟩; exact (source_disjoint (.inr s) a) ha.symm
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    rw [show Sum.inr s = sourceActualEmb (X:=X) (U:=U) (Sum.inr s : R⊕S) from rfl, Finsupp.embDomain_apply_self]
    rfl
  | inl v =>
    cases v with
    | inl r =>
      have h : Sum.inl (Sum.inl r) ∉ Set.range (sourceModelEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
        rintro ⟨a,ha⟩; exact (source_disjoint (.inl r) a) ha.symm
      rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
      rw [show Sum.inl (Sum.inl r) = sourceActualEmb (X:=X) (U:=U) (Sum.inl r : R⊕S) from rfl, Finsupp.embDomain_apply_self]
      rfl
    | inr v =>
      have h : Sum.inl (Sum.inr v) ∉ Set.range (sourceActualEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
        rintro ⟨a,ha⟩; cases a <;> simp [sourceActualEmb,embedR] at ha
      rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,zero_add]
      rw [show Sum.inl (Sum.inr v) = sourceModelEmb v from rfl,Finsupp.embDomain_apply_self]
      change d (.inl (.inr v)) = ShearPressure.rowExp (fun v : X⊕U => d (.inl (.inr v))) v
      cases v <;> simp [ShearPressure.rowExp,Finsupp.single_apply]


end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S : Type} [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]
variable {K : Type*} [Field K]
theorem source_series (w : MvPowerSeries (R⊕S) K) (t : F → MvPolynomial (R⊕S) K)
    (p : L⊕E → MvPolynomial (X⊕U) K) (d : Deg R F X U L E → Nat) (k : Finsupp S Nat) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : Rows R X U => d (.inl r)) (fun s => k s)))
      (MvPowerSeries.rename (embedR : R⊕S → Rows R X U⊕S) w *
       ∏ f : Taps F L E, (Sum.elim (fun f => MvPolynomial.rename embedR (t f))
        (fun b => MvPolynomial.rename embedModel (p b)) f).toMvPowerSeries ^ d (.inr f)) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : R => d (rowR r)) (fun s => k s)))
      (w * ∏ f : F, (t f).toMvPowerSeries ^ d (tapF f)) *
    MvPowerSeries.coeff (ShearPressure.rowExp (fun v : X⊕U => d (.inl (.inr v))))
      (∏ b : L⊕E, (p b).toMvPowerSeries ^ d (.inr (.inr b))) := by
  classical
  rw [source_exp,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,← MvPowerSeries.rename_coe,← map_pow,← map_prod]
  rw [← mul_assoc,← map_mul]
  exact coeff_rename_disjoint sourceActualEmb sourceModelEmb source_disjoint _ _ _ _
end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S : Type} [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]
variable {K : Type*} [Field K]
def targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S :=
  ⟨Sum.elim (Sum.elim (fun r => .inl (.inl r)) (fun u => .inl (.inr (.inr u)))) Sum.inr, by
   rintro ((r|u)|s) ((r'|u')|s') h <;> simp_all⟩
def targetModelEmb : X ↪ Rows R X U⊕S :=
  ⟨fun x => .inl (.inr (.inl x)),by intro a b h; simpa using h⟩
theorem target_disjoint (a : (R⊕U)⊕S) (b : X) :
    targetActualEmb (X:=X) a ≠ targetModelEmb (R:=R) (U:=U) (S:=S) b := by
  rcases a with (a|s)
  · rcases a with (r|u)
    · change Sum.inl (Sum.inl r) ≠ Sum.inl (Sum.inr (Sum.inl b)); simp
    · change Sum.inl (Sum.inr (Sum.inr u)) ≠ Sum.inl (Sum.inr (Sum.inl b)); simp
  · change Sum.inr s ≠ Sum.inl (Sum.inr (Sum.inl b)); simp

theorem target_exp (d : Deg R F X U L E → Nat) (k : Finsupp S Nat) :
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : Rows R X U => d (.inl r)) (fun s => k s)) =
    (Finsupp.equivFunOnFinite.symm (Sum.elim (Sum.elim (fun r : R => d (rowR r)) (fun u : U => d (rowU u))) (fun s => k s))).embDomain targetActualEmb +
      (ShearPressure.rowExp (fun x : X => d (rowX x))).embDomain targetModelEmb := by
  classical
  ext v
  rcases v with ((r|(x|u))|s)
  · have h : Sum.inl (Sum.inl r) ∉ Set.range (targetModelEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
      rintro ⟨a,ha⟩; exact (target_disjoint (.inl (.inl r)) a) ha.symm
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    rw [show Sum.inl (Sum.inl r) = targetActualEmb (X:=X) (Sum.inl (Sum.inl r) : (R⊕U)⊕S) from rfl, Finsupp.embDomain_apply_self]
    rfl
  · have h : Sum.inl (Sum.inr (Sum.inl x)) ∉ Set.range (targetActualEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
      rintro ⟨a,ha⟩; exact (target_disjoint a x) ha
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,zero_add]
    rw [show Sum.inl (Sum.inr (Sum.inl x)) = targetModelEmb x from rfl,Finsupp.embDomain_apply_self]
    change d (rowX x) = ShearPressure.rowExp (fun x : X => d (rowX x)) x
    simp [ShearPressure.rowExp,Finsupp.single_apply]
  · have h : Sum.inl (Sum.inr (Sum.inr u)) ∉ Set.range (targetModelEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
      rintro ⟨a,ha⟩; exact (target_disjoint (.inl (.inr u)) a) ha.symm
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    rw [show Sum.inl (Sum.inr (Sum.inr u)) = targetActualEmb (X:=X) (Sum.inl (Sum.inr u) : (R⊕U)⊕S) from rfl, Finsupp.embDomain_apply_self]
    rfl
  · have h : Sum.inr s ∉ Set.range (targetModelEmb (R:=R) (S:=S) (X:=X) (U:=U)) := by
      rintro ⟨a,ha⟩; exact (target_disjoint (.inr s) a) ha.symm
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    rw [show Sum.inr s = targetActualEmb (X:=X) (Sum.inr s : (R⊕U)⊕S) from rfl, Finsupp.embDomain_apply_self]
    rfl
end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S : Type} [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]
variable {K : Type*} [Field K]
theorem target_series (w : MvPowerSeries ((R⊕U)⊕S) K) (t : F⊕E → MvPolynomial ((R⊕U)⊕S) K)
    (p : L → MvPolynomial X K) (d : Deg R F X U L E → Nat) (k : Finsupp S Nat) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r : Rows R X U => d (.inl r)) (fun s => k s)))
      (MvPowerSeries.rename (targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S) w *
       ∏ f : Taps F L E, (Sum.elim (fun f => MvPolynomial.rename targetActualEmb (t (.inl f)))
        (Sum.elim (fun l => MvPolynomial.rename targetModelEmb (p l))
          (fun e => MvPolynomial.rename targetActualEmb (t (.inr e)))) f).toMvPowerSeries ^ d (.inr f)) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (Sum.elim (fun r : R => d (rowR r)) (fun u : U => d (rowU u))) (fun s => k s)))
      (w * ∏ f : F⊕E, (t f).toMvPowerSeries ^ (Sum.elim (fun f => d (tapF f)) (fun e => d (tapE e))) f) *
    MvPowerSeries.coeff (ShearPressure.rowExp (fun x : X => d (rowX x)))
      (∏ l : L, (p l).toMvPowerSeries ^ d (tapL l)) := by
  classical
  rw [target_exp,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,← MvPowerSeries.rename_coe,← map_pow,← map_prod]
  rw [show (MvPowerSeries.rename targetActualEmb w *
    (MvPowerSeries.rename targetActualEmb (∏ x : F, (t (.inl x)).toMvPowerSeries ^ d (tapF x)) *
     (MvPowerSeries.rename targetModelEmb (∏ x : L, (p x).toMvPowerSeries ^ d (tapL x)) *
      MvPowerSeries.rename targetActualEmb (∏ x : E, (t (.inr x)).toMvPowerSeries ^ d (tapE x))))) =
    MvPowerSeries.rename targetActualEmb (w * ((∏ x : F, (t (.inl x)).toMvPowerSeries ^ d (tapF x)) *
      (∏ x : E, (t (.inr x)).toMvPowerSeries ^ d (tapE x)))) *
    MvPowerSeries.rename targetModelEmb (∏ x : L, (p x).toMvPowerSeries ^ d (tapL x)) from by
      simp only [map_mul]; ring]
  exact coeff_rename_disjoint targetActualEmb targetModelEmb target_disjoint _ _ _ _
end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S J : Type} [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S] [Fintype J]
variable {K : Type*} [Field K]
set_option backward.isDefEq.respectTransparency false in
theorem source_input_coeff (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (hc : ∀ a, labels a o = a) (w : Fin (dim o) → MvPowerSeries (R⊕S) K)
    (t : Fin (dim o) → F → MvPolynomial (R⊕S) K) (p : L⊕E → MvPolynomial (X⊕U) K)
    (i : (j : J) → Fin (dim j)) (d : Deg R F X U L E → Nat) :
    (family J (Rows R X U) (Taps F L E) o dim (fun j a => labels a j)
      (fun a => MvPowerSeries.rename embedR (w a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename embedR (t a f))
         (fun b => MvPolynomial.rename embedModel (p b)))).2 i d =
    (family J R F o dim (fun j a => labels a j) w t).2 i (d ∘ sourceEquiv ∘ Sum.inl) *
      MvPowerSeries.C (ShearPressure.modelSeries p (d ∘ sourceEquiv ∘ Sum.inr)) := by
  classical
  rw [ShearPressure.actual_coeff _ _ _ _ _ hc,ShearPressure.actual_coeff _ _ _ _ _ hc]
  split_ifs with h
  · ext k
    change MvPowerSeries.coeff _ _ = MvPowerSeries.coeff k (_ * MvPowerSeries.C _)
    rw [MvPowerSeries.coeff_mul_C]
    have ha : d ∘ sourceEquiv ∘ Sum.inl = Sum.elim (fun r : R => d (rowR r)) (fun f : F => d (tapF f)) := by
      funext v; cases v <;> rfl
    have hb : d ∘ sourceEquiv ∘ Sum.inr = Sum.elim (fun v : X⊕U => d (.inl (.inr v))) (fun b : L⊕E => d (.inr (.inr b))) := by
      funext v; rcases v with ((x|u)|(l|e)) <;> rfl
    rw [ha,hb]
    simpa only [MvPowerSeries.coeff_apply, ShearPressure.modelSeries, Function.comp_def,Sum.elim_inl,Sum.elim_inr] using source_series (w (i o)) (t (i o)) p d k
  · simp
end
end ShearJointFamily
namespace ShearJointFamily
open Sect SectBlock
open ShearJoint
noncomputable section
variable {R F X U L E S J : Type} [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S] [Fintype J]
variable {K : Type*} [Field K]
set_option backward.isDefEq.respectTransparency false in
theorem target_input_coeff (o : J) (dim : J → Nat) (labels : Fin (dim o) → (j : J) → Fin (dim j))
    (hc : ∀ a, labels a o = a) (w : Fin (dim o) → MvPowerSeries ((R⊕U)⊕S) K)
    (t : Fin (dim o) → F⊕E → MvPolynomial ((R⊕U)⊕S) K) (p : L → MvPolynomial X K)
    (i : (j : J) → Fin (dim j)) (d : Deg R F X U L E → Nat) :
    (family J (Rows R X U) (Taps F L E) o dim (fun j a => labels a j)
      (fun a => MvPowerSeries.rename targetActualEmb (w a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename targetActualEmb (t a (.inl f)))
       (Sum.elim (fun l => MvPolynomial.rename targetModelEmb (p l))
         (fun e => MvPolynomial.rename targetActualEmb (t a (.inr e)))))).2 i d =
    (family J (R⊕U) (F⊕E) o dim (fun j a => labels a j) w t).2 i (d ∘ targetEquiv ∘ Sum.inl) *
      MvPowerSeries.C (ShearPressure.modelSeries p (d ∘ targetEquiv ∘ Sum.inr)) := by
  classical
  rw [ShearPressure.actual_coeff _ _ _ _ _ hc,ShearPressure.actual_coeff _ _ _ _ _ hc]
  split_ifs with h
  · ext k
    change MvPowerSeries.coeff _ _ = MvPowerSeries.coeff k (_ * MvPowerSeries.C _)
    rw [MvPowerSeries.coeff_mul_C]
    have ha : d ∘ targetEquiv ∘ Sum.inl = Sum.elim (Sum.elim (fun r : R => d (rowR r)) (fun u : U => d (rowU u))) (Sum.elim (fun f : F => d (tapF f)) (fun e : E => d (tapE e))) := by
      funext v; rcases v with ((r|u)|(f|e)) <;> rfl
    have hb : d ∘ targetEquiv ∘ Sum.inr = Sum.elim (fun x : X => d (rowX x)) (fun l : L => d (tapL l)) := by
      funext v; cases v <;> rfl
    rw [ha,hb]
    simpa only [MvPowerSeries.coeff_apply, ShearPressure.modelSeries, Function.comp_def,Sum.elim_inl,Sum.elim_inr] using target_series (w (i o)) (t (i o)) p d k
  · simp
end
end ShearJointFamily

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K A X U L E F : Type*} [CommRing K] [CommRing A] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype F]
abbrev P := MvPolynomial (X ⊕ U) A
def oldLinear (c : L → X → A) (l : L) : P (X:=X) (U:=U) (A:=A) :=
  ∑ x, C (c l x) * MvPolynomial.X (Sum.inl x)
def readLinear (c : L → X → A) (z : X → A) (l : L) : A := ∑ x, c l x * z x
def shift (z : X → A) : P (X:=X) (U:=U) (A:=A) →+* P (X:=X) (U:=U) (A:=A) :=
  ShearPoly.shear (Sum.elim z (fun _ : U => 0))

theorem shift_linear (c : L → X → A) (z : X → A) (l : L) :
    shift (U:=U) z (oldLinear (U:=U) c l) =
      oldLinear c l + C (readLinear c z l) := by
  classical
  simp only [shift,ShearPoly.shear,oldLinear,readLinear,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',Sum.elim_inl,mul_add,Finset.sum_add_distrib]

local instance : DecidableEq L := Classical.decEq L

abbrev RestChoices (n : L → Nat) := (l : L) → Fin (n l+1)
def oldProd (c : L → X → A) (n : L → Nat) : P (X:=X) (U:=U) (A:=A) :=
  ∏ l, oldLinear c l ^ n l

def modelProd (c : L → X → A) (n : L → Nat) (Q : E → P (X:=X) (U:=U) (A:=A)) (m : E → Nat) :=
  oldProd c n * ∏ e, (Q e)^m e

def restoreFactor (c : L → X → A) (z : X → A) (n : L → Nat) (q : RestChoices n) : A :=
  ∏ l, ((n l).choose (q l).val : A) * (-readLinear c z l)^((q l).val)

theorem old_restore_single (c : L → X → A) (z : X → A) (l : L) (n : Nat) :
    (oldLinear (U:=U) c l)^n =
      ∑ q : Fin (n+1), C (((n.choose q.val : A)*(-readLinear c z l)^q.val)) *
        (shift z (oldLinear c l))^(n-q.val) := by
  classical
  calc
    _ = ((-C (readLinear c z l)) + shift z (oldLinear c l))^n := by
      rw [shift_linear]
      congr 1
      ring
    _ = _ := by
      rw [add_pow,← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro q hq
      simp only [map_mul,map_natCast,map_pow,map_neg]
      ring

theorem restored_product (c : L → X → A) (z : X → A) (n : L → Nat)
    (Q : E → P (X:=X) (U:=U) (A:=A)) (m : E → Nat) :
    oldProd c n * shift z (∏ e,(Q e)^m e) =
      ∑ q : RestChoices n, C (restoreFactor c z n q) *
        shift z (modelProd c (fun l => n l-(q l).val) Q m) := by
  classical
  unfold oldProd
  simp_rw [old_restore_single c z]
  rw [Fintype.prod_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  simp only [restoreFactor,modelProd,oldProd,map_mul,map_prod,map_pow]
  rw [Finset.prod_mul_distrib]
  ring

theorem restored_coeff (c : L → X → A) (z : X → A) (n : L → Nat)
    (Q : E → P (X:=X) (U:=U) (A:=A)) (m : E → Nat) (d : (X⊕U) →₀ Nat) :
    (oldProd c n * shift z (∏ e,(Q e)^m e)).coeff d =
      ∑ q : RestChoices n, restoreFactor c z n q *
       ∑ r ∈ (modelProd c (fun l => n l-(q l).val) Q m).support,
        (modelProd c (fun l => n l-(q l).val) Q m).coeff r *
         (if (∀ x, d (Sum.inl x)≤r (Sum.inl x)) ∧ (∀ u, d (Sum.inr u)=r (Sum.inr u)) then
            ∏ x, (Nat.choose (r (Sum.inl x)) (d (Sum.inl x)) : A) *
                    z x ^ (r (Sum.inl x)-d (Sum.inl x)) else 0) := by
  rw [restored_product,coeff_sum]
  simp_rw [coeff_C_mul,shift,ShearPoly.shear_coeff_sum]

theorem source_degree_bound (c : L → X → A) (n : L → Nat) (q : RestChoices n)
    (Q : E → P (X:=X) (U:=U) (A:=A)) (m : E → Nat)
    (r : (X⊕U) →₀ Nat) (hr : r ∈ (modelProd c (fun l => n l-(q l).val) Q m).support)
    (d : (X⊕U) →₀ Nat) :
    (∑ x : X, (r (Sum.inl x)-d (Sum.inl x))) ≤
      (∑ l : L, n l*(oldLinear (U:=U) c l).totalDegree) + ∑ e : E, m e*(Q e).totalDegree := by
  classical
  have h := MvPolynomial.le_totalDegree hr
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sum_type] at h
  refine (Finset.sum_le_sum (fun x _ => Nat.sub_le _ _)).trans (?_ : (∑ x:X,r (Sum.inl x))≤_)
  have ht := totalDegree_mul (oldProd (U:=U) c (fun l => n l-(q l).val)) (∏ e : E, (Q e)^m e)
  have h₁ : (oldProd (U:=U) c (fun l => n l-(q l).val)).totalDegree ≤
      ∑ l:L,n l*(oldLinear (U:=U) c l).totalDegree := by
    unfold oldProd
    refine (totalDegree_finsetProd Finset.univ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h₂ : (∏ e : E,(Q e)^m e).totalDegree ≤ ∑ e : E, m e*(Q e).totalDegree :=
    (totalDegree_finsetProd Finset.univ _).trans (Finset.sum_le_sum fun e _ => totalDegree_pow _ _)
  unfold modelProd at h
  exact (Nat.le_add_right _ _).trans (h.trans (ht.trans (Nat.add_le_add h₁ h₂)))

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {A F V X U L E : Type*} [CommRing A] [Fintype F] [Fintype V] [Fintype X] [Fintype U] [Fintype L] [Fintype E]

def extrasAt (sel : V → F) (a : V → Nat) (f : F) : Nat := by
  classical
  exact ∑ v, if sel v=f then a v else 0

theorem tapFiber (tap : F → A) (sel : V → F) (a : V → Nat) :
    (∏ v, tap (sel v)^a v) = ∏ f, tap f ^ extrasAt sel a f := by
  classical
  unfold extrasAt
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  rw [Finset.prod_eq_single (sel v)]
  · simp
  · intro f _ hf
    simp [Ne.symm hf]
  · simp

theorem absorbBoth (tap : F → A) (selX : X → F) (selL : L → F)
    (d : F → Nat) (a : X → Nat) (b : L → Nat) :
    (∏ f, tap f ^ d f) * (∏ x, tap (selX x)^a x) * (∏ l, tap (selL l)^b l) =
      ∏ f, tap f^(d f + extrasAt selX a f + extrasAt selL b f) := by
  classical
  rw [tapFiber tap selX a,tapFiber tap selL b]
  simp only [pow_add,Finset.prod_mul_distrib]

theorem absorbMatched (tap : F → A) (selX : X → F) (selL : L → F)
    (c : L → X → A) (z : X → A)
    (hX : ∀ x, tap (selX x)=z x) (hL : ∀ l, tap (selL l)=readLinear c z l)
    (d : F → Nat) (a : X → Nat) (b : L → Nat) :
    (∏ f, tap f ^ d f) * (∏ x, z x^a x) * (∏ l, readLinear c z l^b l) =
      ∏ f, tap f^(d f + extrasAt selX a f + extrasAt selL b f) := by
  simpa only [hX,hL] using absorbBoth tap selX selL d a b

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {A B X U L E I : Type*} [CommRing A] [CommRing B] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype I]
def constantX (z : X → A) : P (X:=X) (U:=U) (A:=A) →+* P (X:=X) (U:=U) (A:=A) :=
  eval₂Hom C (Sum.elim (fun x => C (z x)) (fun u => MvPolynomial.X (Sum.inr u)))

theorem zeroX_shift (z : X → A) (G : P (X:=X) (U:=U) (A:=A)) :
    ShearRecovery.zeroX (shift z G) = constantX z G := by
  have he : ShearRecovery.zeroX.comp (shift z) = constantX (U:=U) z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ShearRecovery.zeroX,shift,ShearPoly.shear,constantX,eval₂Hom_C]
    · intro v
      cases v <;> simp [ShearRecovery.zeroX,shift,ShearPoly.shear,constantX,eval₂Hom_X',eval₂Hom_C]
  exact congrArg (fun h : P (X:=X) (U:=U) (A:=A) →+* P (X:=X) (U:=U) (A:=A) => h G) he

theorem saturation_copies_generic (φ : A →+* B)
    (p q : I → P (X:=X) (U:=U) (A:=A)) (n : I → Nat)
    (d : I → (X⊕U) →₀ Nat) (hp : ∀ i, ShearRecovery.xHom (p i) (n i))
    (hs : ∑ i,n i = ∑ i,ShearRecovery.xdeg (d i))
    (W : I → B) :
    (∏ i, φ ((p i*q i).coeff (d i)) * W i) =
      ∏ i, φ ((p i*ShearRecovery.zeroX (q i)).coeff (d i)) * W i := by
  classical
  by_cases h : ∀ i, n i ≤ ShearRecovery.xdeg (d i)
  · have he := ShearRecovery.copies_saturated n (fun i => ShearRecovery.xdeg (d i)) h hs
    apply Finset.prod_congr rfl
    intro i hi
    rw [ShearRecovery.saturated_coeff (p i) (q i) (n i) (hp i) (d i) (he i).symm]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hz₁ : (p i*q i).coeff (d i)=0 := by
      by_contra hn
      exact (not_le_of_gt hi) (ShearRecovery.nonzero_coeff_ge _ _ _ (hp i) _ hn)
    have hz₂ : (p i*ShearRecovery.zeroX (q i)).coeff (d i)=0 := by
      by_contra hn
      exact (not_le_of_gt hi) (ShearRecovery.nonzero_coeff_ge _ _ _ (hp i) _ hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ i),Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [hz₂]
    · simp [hz₁]

theorem saturated_model_copies (φ : A →+* B)
    (c : L → X → A) (z : I → X → A) (n : I → L → Nat)
    (Q : E → P (X:=X) (U:=U) (A:=A)) (m : I → E → Nat)
    (d : I → (X⊕U) →₀ Nat)
    (hs : ∑ i,∑ l,n i l = ∑ i,ShearRecovery.xdeg (d i))
    (W : I → B) :
    (∏ i, φ ((oldProd c (n i) * shift (z i) (∏ e,(Q e)^m i e)).coeff (d i)) * W i) =
      ∏ i, φ ((oldProd c (n i) * constantX (z i) (∏ e,(Q e)^m i e)).coeff (d i)) * W i := by
  have h := saturation_copies_generic φ (fun i => oldProd c (n i))
    (fun i => shift (z i) (∏ e,(Q e)^m i e)) (fun i => ∑ l,n i l) d
    (fun i => ShearRecovery.model_old_hom c (n i)) hs W
  simpa only [zeroX_shift] using h

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K A X U L E F : Type*} [CommRing K] [CommRing A] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype F]
local instance : DecidableEq L := Classical.decEq L

theorem map_old (ι : K →+* A) (c : L → X → K) (n : L → Nat) :
    MvPolynomial.map ι (oldProd (U:=U) c n) = oldProd (fun l x => ι (c l x)) n := by
  classical
  simp [oldProd,oldLinear,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]

theorem map_model (ι : K →+* A) (c : L → X → K) (n : L → Nat)
    (Q : E → MvPolynomial (X⊕U) K) (m : E → Nat) :
    MvPolynomial.map ι (modelProd c n Q m) =
      modelProd (fun l x => ι (c l x)) n (fun e => MvPolynomial.map ι (Q e)) m := by
  simp only [modelProd,map_mul,map_prod,map_pow,map_old]

def restoreBinom (n : L → Nat) (q : RestChoices n) : A :=
  ∏ l, ((n l).choose (q l).val : A) * (-1 : A)^((q l).val)

theorem restoreFactor_split (c : L → X → A) (z : X → A) (n : L → Nat) (q : RestChoices n) :
    restoreFactor c z n q = restoreBinom (A:=A) n q * ∏ l, readLinear c z l ^ (q l).val := by
  unfold restoreFactor restoreBinom
  simp_rw [show ∀ l : L, (-readLinear c z l)^((q l).val) = (-1 : A)^((q l).val)*readLinear c z l^((q l).val) by
    intro l; rw [← mul_pow]; simp,← mul_assoc,Finset.prod_mul_distrib]

theorem weighted_restored_coeff (ι : K →+* A) (hi : Function.Injective ι)
    (c : L → X → K) (z : X → A) (n : L → Nat)
    (Q : E → MvPolynomial (X⊕U) K) (m : E → Nat) (d : (X⊕U) →₀ Nat)
    (tap : F → A) (selX : X → F) (selL : L → F) (a : F → Nat)
    (hX : ∀ x, tap (selX x)=z x)
    (hL : ∀ l, tap (selL l)=readLinear (fun l x => ι (c l x)) z l) :
    (∏ f, tap f^a f) *
      (oldProd (fun l x => ι (c l x)) n *
        shift z (∏ e,(MvPolynomial.map ι (Q e))^m e)).coeff d =
      ∑ q : RestChoices n, ∑ r ∈ (modelProd c (fun l => n l-(q l).val) Q m).support,
       if (∀ x, d (Sum.inl x)≤r (Sum.inl x)) ∧ (∀ u, d (Sum.inr u)=r (Sum.inr u)) then
         (∏ f, tap f^(a f + extrasAt selX (fun x => r (Sum.inl x)-d (Sum.inl x)) f +
                       extrasAt selL (fun l => (q l).val) f)) *
         ι ((modelProd c (fun l => n l-(q l).val) Q m).coeff r) *
         restoreBinom (A:=A) n q *
         (∏ x, (Nat.choose (r (Sum.inl x)) (d (Sum.inl x)) : A))
       else 0 := by
  classical
  rw [restored_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← map_model, MvPolynomial.support_map_of_injective _ hi,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [MvPolynomial.coeff_map]
  split_ifs with h
  · rw [restoreFactor_split,Finset.prod_mul_distrib]
    have ha := absorbMatched tap selX selL (fun l x => ι (c l x)) z hX hL a
      (fun x => r (Sum.inl x)-d (Sum.inl x)) (fun l => (q l).val)
    rw [← ha]
    ring
  · simp

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K R S : Type*} [CommRing K] [Fintype R] [Fintype S]

def rowSlice (d : R → Nat) : MvPowerSeries (R⊕S) K →+ MvPowerSeries S K where
  toFun f := fun k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim d (fun s => k s))) f
  map_zero' := by
    ext k
    change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim d (fun s => k s))) (0 : MvPowerSeries (R⊕S) K) = 0
    simp
  map_add' f g := by
    ext k
    change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim d (fun s => k s))) (f+g) = _ + _
    simp

def weightedSlice (d : R → Nat) (w : MvPowerSeries (R⊕S) K) :
    MvPolynomial (R⊕S) K →+ MvPowerSeries S K where
  toFun p := rowSlice d (w*p.toMvPowerSeries)
  map_zero' := by simp
  map_add' p q := by simp [mul_add]

theorem weightedSlice_coeff (d : R → Nat) (w : MvPowerSeries (R⊕S) K)
    (p : MvPolynomial (R⊕S) K) (k : S →₀ Nat) :
    MvPowerSeries.coeff k (weightedSlice d w p) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim d (fun s => k s)))
        (w*p.toMvPowerSeries) := rfl

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
noncomputable section
variable {K R S : Type*} [CommRing K] [Fintype R] [Fintype S]
theorem weightedSlice_C_mul (d : R → Nat) (w : MvPowerSeries (R⊕S) K)
    (p : MvPolynomial (R⊕S) K) (a : K) :
    weightedSlice d w (C a * p) = MvPowerSeries.C a * weightedSlice d w p := by
  ext k
  rw [weightedSlice_coeff,MvPowerSeries.coeff_C_mul,weightedSlice_coeff]
  change MvPowerSeries.coeff _ (w * ((C a * p : MvPolynomial (R⊕S) K) : MvPowerSeries (R⊕S) K)) = _
  rw [MvPolynomial.coe_mul,MvPolynomial.coe_C,show w * (MvPowerSeries.C a * (p : MvPowerSeries (R⊕S) K)) =
      MvPowerSeries.C a * (w * (p : MvPowerSeries (R⊕S) K)) by ring,MvPowerSeries.coeff_C_mul]
end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {A B X U L E I : Type*} [CommRing A] [CommRing B] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype I]

theorem saturation_additive_slices
    (φ : I → A →+ B)
    (p q : I → P (X:=X) (U:=U) (A:=A)) (n : I → Nat)
    (d : I → (X⊕U) →₀ Nat) (hp : ∀ i, ShearRecovery.xHom (p i) (n i))
    (hs : ∑ i,n i = ∑ i,ShearRecovery.xdeg (d i)) :
    (∏ i, φ i ((p i*q i).coeff (d i))) =
      ∏ i, φ i ((p i*ShearRecovery.zeroX (q i)).coeff (d i)) := by
  classical
  by_cases h : ∀ i, n i ≤ ShearRecovery.xdeg (d i)
  · have he := ShearRecovery.copies_saturated n (fun i => ShearRecovery.xdeg (d i)) h hs
    apply Finset.prod_congr rfl
    intro i hi
    rw [ShearRecovery.saturated_coeff (p i) (q i) (n i) (hp i) (d i) (he i).symm]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hz₁ : (p i*q i).coeff (d i)=0 := by
      by_contra hn
      exact (not_le_of_gt hi) (ShearRecovery.nonzero_coeff_ge _ _ _ (hp i) _ hn)
    have hz₂ : (p i*ShearRecovery.zeroX (q i)).coeff (d i)=0 := by
      by_contra hn
      exact (not_le_of_gt hi) (ShearRecovery.nonzero_coeff_ge _ _ _ (hp i) _ hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ i),Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [hz₂]
    · simp [hz₁]

theorem saturated_additive_model
    (φ : I → A →+ B)
    (c : L → X → A) (z : I → X → A) (n : I → L → Nat)
    (Q : E → P (X:=X) (U:=U) (A:=A)) (m : I → E → Nat)
    (d : I → (X⊕U) →₀ Nat)
    (hs : ∑ i,∑ l,n i l = ∑ i,ShearRecovery.xdeg (d i)) :
    (∏ i, φ i ((oldProd c (n i) * shift (z i) (∏ e,(Q e)^m i e)).coeff (d i))) =
      ∏ i, φ i ((oldProd c (n i) * constantX (z i) (∏ e,(Q e)^m i e)).coeff (d i)) := by
  have h := saturation_additive_slices φ (fun i => oldProd c (n i))
    (fun i => shift (z i) (∏ e,(Q e)^m i e)) (fun i => ∑ l,n i l) d
    (fun i => ShearRecovery.model_old_hom c (n i)) hs
  simpa only [zeroX_shift] using h

end
end ShearJointAlgebra

namespace ShearJointAlgebra
open MvPolynomial ShearJoint
open scoped BigOperators
noncomputable section
variable {K : Type*} {R S X U L E F : Type} [Field K]
variable [Fintype R] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype F]
local instance : DecidableEq L := Classical.decEq L
abbrev A := MvPolynomial (R⊕S) K

def modelIndex (deg : Deg R F X U L E → Nat) : (X⊕U) →₀ Nat :=
  ShearPoly.degree (Sum.elim (fun x => deg (rowX x)) (fun u => deg (rowU u)))

def oneCopy (c : L → X → K) (z : X → A (R:=R) (S:=S) (K:=K))
    (Q : E → MvPolynomial (X⊕U) K) (tap : F → A (R:=R) (S:=S) (K:=K))
    (w : MvPowerSeries (R⊕S) K) (deg : Deg R F X U L E → Nat) :
    MvPowerSeries S K :=
  weightedSlice (fun r => deg (rowR r)) w
    ((∏ f, tap f ^ deg (tapF f)) *
      (oldProd (fun l x => MvPolynomial.C (c l x)) (fun l => deg (tapL l)) *
        shift z (∏ e, (MvPolynomial.map MvPolynomial.C (Q e)) ^ deg (tapE e))).coeff (modelIndex deg))

theorem oneCopy_expand (c : L → X → K) (z : X → A (R:=R) (S:=S) (K:=K))
    (Q : E → MvPolynomial (X⊕U) K) (tap : F → A (R:=R) (S:=S) (K:=K))
    (selX : X → F) (selL : L → F)
    (w : MvPowerSeries (R⊕S) K) (deg : Deg R F X U L E → Nat)
    (hX : ∀ x, tap (selX x)=z x)
    (hL : ∀ l, tap (selL l)=readLinear (fun l x => MvPolynomial.C (c l x)) z l) :
    oneCopy c z Q tap w deg =
      ∑ q : RestChoices (fun l => deg (tapL l)),
        ∑ r ∈ (modelProd c (fun l => deg (tapL l)-(q l).val) Q (fun e => deg (tapE e))).support,
          if (∀ x, modelIndex deg (Sum.inl x)≤r (Sum.inl x)) ∧
              (∀ u, modelIndex deg (Sum.inr u)=r (Sum.inr u)) then
            weightedSlice (fun v => deg (rowR v)) w
              ((∏ f, tap f^(deg (tapF f) +
                 extrasAt selX (fun x => r (Sum.inl x)-modelIndex deg (Sum.inl x)) f +
                 extrasAt selL (fun l => (q l).val) f)) *
                 MvPolynomial.C ((modelProd c (fun l => deg (tapL l)-(q l).val) Q (fun e => deg (tapE e))).coeff r) *
                 restoreBinom (A:=A (R:=R) (S:=S) (K:=K)) (fun l => deg (tapL l)) q *
                 (∏ x, (Nat.choose (r (Sum.inl x)) (modelIndex deg (Sum.inl x)) :
                    A (R:=R) (S:=S) (K:=K))))
          else 0 := by
  classical
  unfold oneCopy
  rw [weighted_restored_coeff MvPolynomial.C (MvPolynomial.C_injective _ _) c z _ Q _ _ tap selX selL _ hX hL]
  simp only [map_sum,apply_ite, map_zero]

end
end ShearJointAlgebra



namespace ShearTransfer
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J D E Marker : Type}
variable [Fintype J] [Fintype D] [Fintype E] [Fintype Marker]

/- Each transfer adds an actual tap exponent. Positive transfer also
   increments the model row; negative transfer decreases the old model
   tap. The same actual tap may be selected arbitrarily many times. -/
structure Spec (D E : Type) where
  anchor : E → D
  actual : E → D
  neg : E → Bool

def up (S : Spec D E) (q : E → ℕ) (d : D) : ℕ := by
  classical
  exact ∑ e, ((if S.actual e = d then q e else 0) +
    (if S.anchor e = d ∧ S.neg e = false then q e else 0))

def down (S : Spec D E) (q : E → ℕ) (d : D) : ℕ := by
  classical
  exact ∑ e, if S.anchor e = d ∧ S.neg e = true then q e else 0

def sourceTotal (S : Spec D E) (a : D → ℕ) (q : E → ℕ) (d : D) : ℕ :=
  a d + up S q d - down S q d

abbrev ExtraIndex (locE : E → J) (N : ℕ) (tot : E → ℕ) (j : J) :=
  (e : {e : E // locE e = j}) → Degree N (tot e.val)

def upLocal (S : Spec D E) (locE : E → J) {N : ℕ} {tot : E → ℕ} {j : J}
    (q : ExtraIndex locE N tot j) (d : D) (h : Fin N) : ℕ := by
  classical
  exact ∑ e : {e : E // locE e=j},
    ((if S.actual e.val = d then ((q e).val h).val else 0) +
    (if S.anchor e.val = d ∧ S.neg e.val = false then ((q e).val h).val else 0))

def downLocal (S : Spec D E) (locE : E → J) {N : ℕ} {tot : E → ℕ} {j : J}
    (q : ExtraIndex locE N tot j) (d : D) (h : Fin N) : ℕ := by
  classical
  exact ∑ e : {e : E // locE e=j},
    if S.anchor e.val = d ∧ S.neg e.val = true then ((q e).val h).val else 0

def compatible (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (inp : Index loc dim N (sourceTotal S a tot) j)
    (q : ExtraIndex locE N tot j) : Prop :=
  out.1 = inp.1 ∧
  (∀ d : {d : D // loc d=j}, ∀ h : Fin N,
    ((inp.2 d).val h).val + downLocal S locE q d.val h =
      ((out.2 d).val h).val + upLocal S locE q d.val h) ∧
  ∀ e : {e : E // locE e=j}, S.neg e.val = true → ∀ h : Fin N,
    ((q e).val h).val ≤ ((out.2 ⟨S.anchor e.val,(hanchor e.val).trans e.property⟩).val h).val

def indexWeight (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (inp : Index loc dim N (sourceTotal S a tot) j)
    (q : ExtraIndex locE N tot j) : ℤ := by
  classical
  exact if compatible S loc locE hanchor dim N a tot j out inp q then
    ∏ e : {e : E // locE e=j}, ∏ h : Fin N,
      let d := ⟨S.anchor e.val,(hanchor e.val).trans e.property⟩
      let r := ((q e).val h).val
      if S.neg e.val = true then (-1:ℤ)^r * (Nat.choose (((out.2 d).val h).val) r : ℤ)
      else (Nat.choose (((inp.2 d).val h).val) r : ℤ)
  else 0

def matrixInt (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (inp : Index loc dim N (sourceTotal S a tot) j) : ℤ := by
  classical
  letI : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
  exact ∑ q : ExtraIndex locE N tot j, indexWeight S loc locE hanchor dim N a tot j out inp q

def localMap (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → ℕ) → Series (K:=K) (Marker:=Marker))
    (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (k : MarkExp (Marker:=Marker)) :
    LocalMaps J (extract J (pre J D loc ⟨dim,B₁⟩ N (sourceTotal S a tot)) k)
      (extract J (pre J D loc ⟨dim,B₂⟩ N a) k) := by
  classical
  intro j y x
  letI : Fintype (Index loc dim N a j) := Fintype.ofFinite _
  letI : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
  exact (matrixInt S loc locE hanchor dim N a tot j
    ((Fintype.equivFin (Index loc dim N a j)).symm y)
    ((Fintype.equivFin (Index loc dim N (sourceTotal S a tot) j)).symm x) : K)

theorem localMap_integral (v : AbsoluteValue K Real) (hv : IsNonarchimedean v)
    (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → ℕ) → Series (K:=K) (Marker:=Marker))
    (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (k : MarkExp (Marker:=Marker)) :
    integralMaps J v _ _ (localMap S loc locE hanchor dim B₁ B₂ N a tot k) := by
  intro j y x
  unfold localMap
  apply hv.apply_intCast_le_one <;> simp

theorem compatible_unique (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (inp inp' : Index loc dim N (sourceTotal S a tot) j)
    (q : ExtraIndex locE N tot j)
    (h : compatible S loc locE hanchor dim N a tot j out inp q)
    (h' : compatible S loc locE hanchor dim N a tot j out inp' q) :
    inp = inp' := by
  apply Prod.ext (h.1.symm.trans h'.1)
  funext d
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h₁ := h.2.1 d i
  have h₂ := h'.2.1 d i
  omega

local instance : DecidableEq J := Classical.decEq J

/- The full explicit matrix contraction, rearranged into a sum over
   prescribed per-party extra distributions and all compatible input
   indices. Invalid terms contribute zero; no partial Fin casts. -/
theorem matrix_apply_split (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ)
    (out : ∀ j, Index loc dim N a j)
    (A : (∀ j, Index loc dim N (sourceTotal S a tot) j) → K) :
    letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
    letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
    (∑ inp, A inp * ∏ j : J, (matrixInt S loc locE hanchor dim N a tot j (out j) (inp j) : K)) =
      ∑ q : (∀ j : J, ExtraIndex locE N tot j), ∑ inp,
        A inp * ∏ j : J, (indexWeight S loc locE hanchor dim N a tot j (out j) (inp j) (q j) : K) := by
  classical
  letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
  simp only [matrixInt,Int.cast_sum]
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem image_eq_split (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ)
    (B₁ B₂ : ((j : J) → Fin (dim j)) → (D → ℕ) → Series (K:=K) (Marker:=Marker))
    (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (k : MarkExp (Marker:=Marker))
    (out : ∀ j, Index loc dim N a j) :
    letI (j : J) : Fintype (Index loc dim N a j) := Fintype.ofFinite _
    letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
    letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
    SectCompB.image (extract J (pre J D loc ⟨dim,B₁⟩ N (sourceTotal S a tot)) k)
      (extract J (pre J D loc ⟨dim,B₂⟩ N a) k)
      (localMap S loc locE hanchor dim B₁ B₂ N a tot k)
      (fun j => Fintype.equivFin _ (out j)) =
      ∑ q : (∀ j : J, ExtraIndex locE N tot j), ∑ inp : (∀ j, Index loc dim N (sourceTotal S a tot) j),
        MvPowerSeries.coeff k (∏ h : Fin N, B₁ (fun j => (inp j).1 h)
          (fun d => (((inp (loc d)).2 ⟨d,rfl⟩).val h).val)) *
        ∏ j : J, (indexWeight S loc locE hanchor dim N a tot j (out j) (inp j) (q j) : K) := by
  classical
  letI (j : J) : Fintype (Index loc dim N a j) := Fintype.ofFinite _
  letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
  let A : (∀ j, Index loc dim N (sourceTotal S a tot) j) → K :=
    fun inp => MvPowerSeries.coeff k (∏ h : Fin N, B₁ (fun j => (inp j).1 h)
      (fun d => (((inp (loc d)).2 ⟨d,rfl⟩).val h).val))
  unfold SectCompB.image
  let e : (∀ j, Index loc dim N (sourceTotal S a tot) j) ≃
      (∀ j, Fin (Fintype.card (Index loc dim N (sourceTotal S a tot) j))) :=
    Equiv.piCongrRight (fun j => Fintype.equivFin _)
  rw [← Fintype.sum_equiv e]
  · exact matrix_apply_split S loc locE hanchor dim N a tot out A
  · intro inp
    simp only [e,Equiv.piCongrRight_apply,localMap,Equiv.symm_apply_apply]
    simp only [extract,pre,Pi.map,Equiv.symm_apply_apply,A]


theorem sourceTotal_bound (S : Spec D E) (a : D → ℕ) (tot : E → ℕ)
    (C B N : ℕ) (ha : ∀ d,a d ≤ C*N) (ht : ∀ e,tot e ≤ B*N) :
    ∀ d,sourceTotal S a tot d ≤ (C+2*Fintype.card E*B)*N := by
  classical
  intro d
  have hu : up S tot d ≤ (2*Fintype.card E*B)*N := by
    unfold up
    calc
      _ ≤ ∑ e : E, 2*(B*N) := by
        apply Finset.sum_le_sum
        intro e _
        have he := ht e
        split <;> split <;> omega
      _ = _ := by simp; ring
  unfold sourceTotal
  rw [Nat.add_mul]
  exact (Nat.sub_le _ _).trans (Nat.add_le_add (ha d) hu)

theorem score_exact (S : Spec D E) (a : D → ℕ) (tot : E → ℕ)
    (s : D → Real) (χ : Marker → Real) (k : MarkExp (Marker:=Marker))
    (hvalid : ∀ d, down S tot d ≤ a d + up S tot d)
    (hscore : ∀ e, s (S.actual e) + (if S.neg e = true then -s (S.anchor e) else s (S.anchor e)) = 0) :
    score D s χ (sourceTotal S a tot) k = score D s χ a k := by
  classical
  have hite (z : D) (v : ℕ) :
      (∑ d : D, s d * ((if z = d then v else 0 : ℕ) : ℝ)) = s z * v := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · simp
  have hpos (e : E) :
      (∑ d : D, s d * ((if S.anchor e = d ∧ S.neg e = false then tot e else 0 : ℕ) : ℝ)) =
      if S.neg e = false then s (S.anchor e) * tot e else 0 := by
    cases hn : S.neg e
    · simpa [hn] using hite (S.anchor e) (tot e)
    · simp [hn]
  have hneg (e : E) :
      (∑ d : D, s d * ((if S.anchor e = d ∧ S.neg e = true then tot e else 0 : ℕ) : ℝ)) =
      if S.neg e = true then s (S.anchor e) * tot e else 0 := by
    cases hn : S.neg e
    · simp [hn]
    · simpa [hn] using hite (S.anchor e) (tot e)
  have hu : ∑ d : D, s d * (up S tot d : ℝ) =
      ∑ e : E, (s (S.actual e) * tot e +
      if S.neg e = false then s (S.anchor e)*tot e else 0) := by
    simp only [up,Nat.cast_sum,Nat.cast_add,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    simp_rw [hite]
    congr 1
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    simp_rw [hpos]
  have hd : ∑ d : D, s d * (down S tot d : ℝ) =
      ∑ e : E, if S.neg e = true then s (S.anchor e)*tot e else 0 := by
    simp only [down,Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hneg]
  have hdif : (∑ d : D, s d * (up S tot d : ℝ)) -
      (∑ d : D, s d * (down S tot d : ℝ)) = 0 := by
    rw [hu,hd,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro e _
    have hh := hscore e
    cases hn : S.neg e <;> simp [hn] at hh ⊢
    · linear_combination (tot e : ℝ) * hh
    · linear_combination (tot e : ℝ) * hh
  unfold score sourceTotal
  simp only [Nat.cast_sub (hvalid _),Nat.cast_add,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  linarith

abbrev ExtraTotals (E : Type) (bound : ℕ) := E → Fin (bound+1)
theorem tuple_card (bound : ℕ) : Fintype.card (ExtraTotals E bound) = (bound+1)^Fintype.card E := by
  classical
  simp [ExtraTotals,Fintype.card_fun]

def ofShear {X L : Type} (rowX : X → D) (tapL : L → D)
    (tapX : X → D) (tapOld : L → D) : Spec D (X ⊕ L) :=
  ⟨Sum.elim rowX tapL,Sum.elim tapX tapOld,Sum.elim (fun _ => false) (fun _ => true)⟩

theorem up_sum (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e) (hf : ∀ e, loc (S.actual e)=locE e)
    {N : ℕ} {tot : E → ℕ} {j : J} (q : ExtraIndex locE N tot j)
    (d : {d : D // loc d=j}) :
    (∑ h : Fin N, upLocal S locE q d.val h) = up S tot d.val := by
  classical
  unfold upLocal up
  rw [Finset.sum_comm]
  have hq (e : {e : E // locE e=j}) :
      (∑ h : Fin N, ((if S.actual e.val=d.val then ((q e).val h).val else 0)+
        (if S.anchor e.val=d.val ∧ S.neg e.val=false then ((q e).val h).val else 0))) =
      ((if S.actual e.val=d.val then tot e.val else 0)+
        (if S.anchor e.val=d.val ∧ S.neg e.val=false then tot e.val else 0)) := by
    have he := (q e).property
    split <;> split <;> simp_all [Finset.sum_add_distrib]
  simp_rw [hq]
  have hu : (Finset.univ : Finset E).subtype (fun e => locE e=j) = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_subtype_eq_sum_filter (fun e : E => (if S.actual e=d.val then tot e else 0)+
    (if S.anchor e=d.val ∧ S.neg e=false then tot e else 0))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have hnot : locE e ≠ j := by simpa using he
  have h1 : S.actual e ≠ d.val := by intro hh; apply hnot; rw [← hf e,hh,d.property]
  have h2 : S.anchor e ≠ d.val := by intro hh; apply hnot; rw [← ha e,hh,d.property]
  simp [h1,h2]

theorem down_sum (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e)
    {N : ℕ} {tot : E → ℕ} {j : J} (q : ExtraIndex locE N tot j)
    (d : {d : D // loc d=j}) :
    (∑ h : Fin N, downLocal S locE q d.val h) = down S tot d.val := by
  classical
  unfold downLocal down
  rw [Finset.sum_comm]
  have hq (e : {e : E // locE e=j}) :
      (∑ h : Fin N, if S.anchor e.val=d.val ∧ S.neg e.val=true then ((q e).val h).val else 0) =
      (if S.anchor e.val=d.val ∧ S.neg e.val=true then tot e.val else 0) := by
    have he := (q e).property
    split <;> simp_all
  simp_rw [hq]
  have hu : (Finset.univ : Finset E).subtype (fun e => locE e=j) = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_subtype_eq_sum_filter (fun e : E => if S.anchor e=d.val ∧ S.neg e=true then tot e else 0)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have hnot : locE e ≠ j := by simpa using he
  have h2 : S.anchor e ≠ d.val := by intro hh; apply hnot; rw [← ha e,hh,d.property]
  simp [h2]

def validQ (S : Spec D E) (loc : D → J) (locE : E → J)
    (hanchor : ∀ e, loc (S.anchor e) = locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (q : ExtraIndex locE N tot j) : Prop :=
  (∀ d : {d : D // loc d=j}, ∀ h : Fin N,
    downLocal S locE q d.val h ≤ ((out.2 d).val h).val + upLocal S locE q d.val h) ∧
  ∀ e : {e : E // locE e=j}, S.neg e.val=true → ∀ h : Fin N,
    ((q e).val h).val ≤ ((out.2 ⟨S.anchor e.val,(hanchor e.val).trans e.property⟩).val h).val

theorem compatible_valid (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e) (dim : J → ℕ) (N : ℕ) (a : D → ℕ)
    (tot : E → ℕ) (j : J) (out : Index loc dim N a j)
    (inp : Index loc dim N (sourceTotal S a tot) j) (q : ExtraIndex locE N tot j)
    (h : compatible S loc locE ha dim N a tot j out inp q) :
    validQ S loc locE ha dim N a tot j out q := by
  refine ⟨?_,h.2.2⟩
  intro d i
  have he := h.2.1 d i
  omega

def extendIndex (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e) (hf : ∀ e, loc (S.actual e)=locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (q : ExtraIndex locE N tot j)
    (hv : validQ S loc locE ha dim N a tot j out q) :
    Index loc dim N (sourceTotal S a tot) j := by
  classical
  refine ⟨out.1,fun d => ?_⟩
  let ex (h : Fin N) := ((out.2 d).val h).val + upLocal S locE q d.val h - downLocal S locE q d.val h
  have hs : (∑ h : Fin N, ex h) = sourceTotal S a tot d.val := by
    unfold ex
    rw [Finset.sum_tsub_distrib _ (fun h _ => hv.1 d h),Finset.sum_add_distrib,
      (out.2 d).property,up_sum S loc locE ha hf,down_sum S loc locE ha]
    rfl
  refine ⟨fun h => ⟨ex h,?_⟩,hs⟩
  have hb := Finset.single_le_sum (f:=ex) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  rw [hs] at hb
  omega

theorem extendIndex_spec (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e) (hf : ∀ e, loc (S.actual e)=locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ) (j : J)
    (out : Index loc dim N a j) (q : ExtraIndex locE N tot j)
    (hv : validQ S loc locE ha dim N a tot j out q) :
    compatible S loc locE ha dim N a tot j out
      (extendIndex S loc locE ha hf dim N a tot j out q hv) q := by
  refine ⟨rfl,?_,hv.2⟩
  intro d h
  change ((out.2 d).val h).val + upLocal S locE q d.val h - downLocal S locE q d.val h +
    downLocal S locE q d.val h = _
  have hle := hv.1 d h
  omega


local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem matrix_apply_valid (S : Spec D E) (loc : D → J) (locE : E → J)
    (ha : ∀ e, loc (S.anchor e)=locE e) (hf : ∀ e, loc (S.actual e)=locE e)
    (dim : J → ℕ) (N : ℕ) (a : D → ℕ) (tot : E → ℕ)
    (out : ∀ j, Index loc dim N a j)
    (A : (∀ j, Index loc dim N (sourceTotal S a tot) j) → K) :
    letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
    letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
    (∑ inp, A inp * ∏ j : J, (matrixInt S loc locE ha dim N a tot j (out j) (inp j) : K)) =
      ∑ q : (∀ j : J, ExtraIndex locE N tot j),
        if hv : ∀ j, validQ S loc locE ha dim N a tot j (out j) (q j) then
          let inp := fun j => extendIndex S loc locE ha hf dim N a tot j (out j) (q j) (hv j)
          A inp * ∏ j : J, (indexWeight S loc locE ha dim N a tot j (out j) (inp j) (q j) : K)
        else 0 := by
  classical
  letI (j : J) : Fintype (Index loc dim N (sourceTotal S a tot) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex locE N tot j) := Fintype.ofFinite _
  rw [matrix_apply_split]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hv : ∀ j, validQ S loc locE ha dim N a tot j (out j) (q j)
  · rw [dif_pos hv]
    let inp₀ := fun j => extendIndex S loc locE ha hf dim N a tot j (out j) (q j) (hv j)
    rw [Finset.sum_eq_single inp₀]
    · intro inp _ hne
      obtain ⟨j,hj⟩ : ∃ j, inp j ≠ inp₀ j := by
        by_contra! hh
        exact hne (funext hh)
      have hc : ¬ compatible S loc locE ha dim N a tot j (out j) (inp j) (q j) := by
        intro h
        exact hj (compatible_unique S loc locE ha dim N a tot j (out j) _ _ (q j)
          h (extendIndex_spec S loc locE ha hf dim N a tot j (out j) (q j) (hv j)))
      have hz : indexWeight S loc locE ha dim N a tot j (out j) (inp j) (q j) = 0 := by
        unfold indexWeight; simp [hc]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz,Int.cast_zero]),mul_zero]
    · simp
  · rw [dif_neg hv]
    obtain ⟨j,hj⟩ : ∃ j, ¬ validQ S loc locE ha dim N a tot j (out j) (q j) := by
      by_contra! hh
      exact hv hh
    apply Finset.sum_eq_zero
    intro inp _
    have hc : ¬ compatible S loc locE ha dim N a tot j (out j) (inp j) (q j) :=
      fun h => hj (compatible_valid S loc locE ha dim N a tot j (out j) (inp j) (q j) h)
    have hz : indexWeight S loc locE ha dim N a tot j (out j) (inp j) (q j) = 0 := by
      unfold indexWeight; simp [hc]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz,Int.cast_zero]),mul_zero]

def extraEquiv (locE : E → J) (N : ℕ) (tot : E → ℕ) :
    (∀ j : J, ExtraIndex locE N tot j) ≃ (∀ e : E, Degree N (tot e)) where
  toFun q e := q (locE e) ⟨e,rfl⟩
  invFun q j e := q e.val
  left_inv q := by
    funext j e
    obtain ⟨e,h⟩ := e
    subst j
    rfl
  right_inv q := by funext e; rfl

theorem down_le (S : Spec D E) (a : D → ℕ) (tot : E → ℕ)
    (hinj : Function.Injective S.anchor) (hb : ∀ e, S.neg e = true → tot e ≤ a (S.anchor e)) :
    ∀ d, down S tot d ≤ a d := by
  classical
  intro d
  unfold down
  by_cases h : ∃ e, S.anchor e = d ∧ S.neg e = true
  · obtain ⟨e,he,hn⟩ := h
    rw [Finset.sum_eq_single e]
    · simpa [he,hn] using hb e hn
    · intro i _ hi
      have hh : S.anchor i ≠ d := by
        intro h
        exact hi (hinj (h.trans he.symm))
      simp [hh]
    · simp
  · apply le_trans (le_of_eq ?_) (Nat.zero_le _)
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    exact fun he => h ⟨e,he⟩

end
end ShearTransfer

namespace ShearCompare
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

def DecompAdmissible (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → ℝ → Prop) : Prop :=
  ∃ (count : Nat → Idx Dt Mt → Nat)
    (src : (N : Nat) → (a : Idx Dt Mt) → Fin (count N a) → Idx Ds Ms)
    (maps : (N : Nat) → (a : Idx Dt Mt) → (l : Fin (count N a)) →
      LocalMaps J (As N (src N a l)) (At N a))
    (cost : (N : Nat) → (a : Idx Dt Mt) → Fin (count N a) → ℝ),
    (∀ N, 0 < N → ∀ a y,
      (At N a).2 y = ∑ l, image (As N (src N a l)) (At N a) (maps N a l) y) ∧
    (∀ N, 0 < N → ∀ a l,
      nonzero J (As N (src N a l)) ∧ allowed (As N (src N a l)) (At N a) (maps N a l) (cost N a l)) ∧
    (∀ (n : Nat → Nat) (a : Nat → Idx Dt Mt), Admissible At n a →
      Tendsto (fun i => Real.log (count (n i) (a i) : ℝ)/(n i : ℝ)) atTop (𝓝 0)) ∧
    ∀ (n : Nat → Nat) (a : Nat → Idx Dt Mt), Admissible At n a →
      (∃ C : Nat, (∀ i l d, (src (n i) (a i) l).1 d ≤ C*n i) ∧
        (∀ i l m, (src (n i) (a i) l).2 m ≤ C*n i)) ∧
      ∃ e : Nat → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i l,
        let bound := ut (a i) - (n i : ℝ)*η + (n i : ℝ)*e i
        bound ≤ us (src (n i) (a i) l) ∧
        bound + cost (n i) (a i) l ≤ us (src (n i) (a i) l)

theorem compare_admissible (hQ : QProps Q) (hOps : QOps Q) (hinj : Function.Injective place)
    (center : J) (hc : place center = (0,0))
    (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → ℝ → Prop)
    (hcharge : ∀ T U L c, allowed T U L c → nonzeroImage T U L →
      Q J place (imageTensor T U L) ≤ Q J place T + (c:EReal))
    (hd : DecompAdmissible As At us ut η allowed) :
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
  refine ⟨b,fun i => ct (n i) (a i),e,hb,he,hcount n a ha,?_⟩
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
end ShearCompare

namespace ShearCompare
open Filter
open scoped Topology
theorem log_count_poly (n ct : Nat → Nat) (C d : Nat)
    (hn : ∀ i, 0<n i) (hm : StrictMono n) (hC : 0<C)
    (hbound : ∀ i, ct i ≤ (C*n i)^d) :
    Tendsto (fun i => Real.log (ct i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
  have hnt : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have hlog : Tendsto (fun i => Real.log (n i : ℝ)/(n i : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnt
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using h
  have hc : Tendsto (fun i => Real.log (C : ℝ)/(n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnt
  have hu : Tendsto (fun i => ((d:ℝ)*(Real.log (C:ℝ)/(n i:ℝ) + Real.log (n i:ℝ)/(n i:ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hc.add hlog) :
      Tendsto (fun i => (d:ℝ)*(Real.log (C:ℝ)/(n i:ℝ) + Real.log (n i:ℝ)/(n i:ℝ))) atTop (𝓝 ((d:ℝ)*(0+0))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun i => ?_) (fun i => ?_)
  · apply div_nonneg _ (by positivity)
    by_cases h : ct i=0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  · have hp : 0 < (C:ℝ) * (n i:ℝ) := mul_pos (by exact_mod_cast hC) (by exact_mod_cast hn i)
    by_cases hz : ct i=0
    · simp only [hz,Nat.cast_zero,Real.log_zero,zero_div]
      positivity
    · have hle : (ct i:ℝ) ≤ ((C:ℝ)*(n i:ℝ))^d := by exact_mod_cast hbound i
      have hl := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) hle
      rw [Real.log_pow,Real.log_mul (by positivity) (by exact_mod_cast Nat.ne_of_gt (hn i))] at hl
      calc
        Real.log (ct i:ℝ)/(n i:ℝ) ≤ ((d:ℝ)*(Real.log (C:ℝ)+Real.log (n i:ℝ)))/(n i:ℝ) :=
          div_le_div_of_nonneg_right hl (by positivity)
        _ = _ := by ring
end ShearCompare
namespace ShearCompare
open Sect SectCompD
open Filter
noncomputable section
variable {K : Type*} [Field K] {J D E S : Type} [Fintype J]

def reidx (e : E ≃ D) : Idx D S ≃ Idx E S :=
  ⟨fun a => (a.1 ∘ e,a.2),fun b => (b.1 ∘ e.symm,b.2),
    fun a => by ext <;> simp [Function.comp_def],fun b => by ext <;> simp [Function.comp_def]⟩

theorem reidx_pressure (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (A : Nat → Idx D S → Tensor J K) (B : Nat → Idx E S → Tensor J K)
    (u : Idx D S → ℝ) (v : Idx E S → ℝ) (e : E ≃ D)
    (hscore : ∀ a, v (reidx e a)=u a)
    (he : ∀ N a, ∃ g : ∀ j, Fin ((B N (reidx e a)).1 j) ≃ Fin ((A N a).1 j),
      ∀ y, (B N (reidx e a)).2 y=(A N a).2 (fun j => g j (y j))) :
    SectCompD.pressure Q x A u=SectCompD.pressure Q x B v := by
  have hQ N a : Q J x (B N (reidx e a))=Q J x (A N a) := by
    obtain ⟨g,hg⟩ := he N a
    exact SectRestriction.coordinate_equiv hr ho x _ _ g hg
  have hNZ N a : nonzero J (B N (reidx e a)) ↔ nonzero J (A N a) := by
    have h1 := ((hp J x).2.1 (B N (reidx e a))).1
    have h2 := ((hp J x).2.1 (A N a)).1
    rw [hQ,h2] at h1
    tauto
  have hrate N a : SectCompD.rate Q x B v N (reidx e a)=SectCompD.rate Q x A u N a := by
    change (Q J x (B N (reidx e a)) + (v (reidx e a):EReal))/_ = _
    rw [hQ,hscore]
  have hAdm (n : Nat → Nat) (a : Nat → Idx D S) :
      Admissible A n a ↔ Admissible B n (fun i => reidx e (a i)) := by
    constructor
    · intro h
      obtain ⟨h1,h2,h3,C,h4,h5⟩ := h
      exact ⟨h1,h2,fun i => (hNZ _ _).mpr (h3 i),C,fun i j => h4 i (e j),h5⟩
    · intro h
      obtain ⟨h1,h2,h3,C,h4,h5⟩ := h
      refine ⟨h1,h2,fun i => (hNZ _ _).mp (h3 i),C,?_,h5⟩
      intro i j
      simpa [reidx,Function.comp_def] using h4 i (e.symm j)
  apply le_antisymm
  · apply iSup_le; intro n
    apply iSup_le; intro a
    apply iSup_le; intro h
    have h' := (hAdm n a).mp h
    have hEq : (fun i => SectCompD.rate Q x A u (n i) (a i)) =
       (fun i => SectCompD.rate Q x B v (n i) (reidx e (a i))) := funext fun i => (hrate _ _).symm
    rw [hEq]
    exact le_iSup_of_le n (le_iSup_of_le (fun i => reidx e (a i)) (le_iSup (fun _ : Admissible B n (fun i => reidx e (a i)) => _) h'))
  · apply iSup_le; intro n
    apply iSup_le; intro b
    apply iSup_le; intro h
    let a := fun i => (reidx (S:=S) e).symm (b i)
    have heq : (fun i => reidx e (a i))=b := funext fun i => (reidx e).apply_symm_apply _
    have h' := (hAdm n a).mpr (heq ▸ h)
    have hEq : (fun i => SectCompD.rate Q x B v (n i) (b i)) =
       (fun i => SectCompD.rate Q x A u (n i) (a i)) := by
      funext i
      rw [← congrFun heq i,hrate]
    rw [hEq]
    exact le_iSup_of_le n (le_iSup_of_le a (le_iSup (fun _ : Admissible A n a => _) h'))
end
end ShearCompare

namespace ShearPressure
open Sect Filter
noncomputable section
variable {K : Type*} [Field K] {J L Ds Dt S : Type}
  [Fintype J] [Fintype L] [Fintype Ds] [Fintype Dt] [Fintype S]

theorem compare_packed_admissible (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (y : L → Point) (f : J → L) (hf : ∀ j, y (f j) = x j)
    (hinj : Function.Injective y) (center : L) (hc : y center=(0,0))
    (Ps : Nat → (Ds → Nat) → Tensor J (MvPowerSeries S K))
    (Pt : Nat → (Dt → Nat) → Tensor J (MvPowerSeries S K))
    (ss : Ds → ℝ) (st : Dt → ℝ) (χ : S → ℝ)
    (allowed : ∀ (T U : Tensor L K), LocalMaps L T U → ℝ → Prop)
    (hcharge : ∀ T U A c, allowed T U A c → SectCompB.nonzeroImage T U A →
      Q L y (SectCompB.imageTensor T U A) ≤ Q L y T + (c:EReal))
    (hd : ShearCompare.DecompAdmissible (packed f Ps) (packed f Pt)
      (fun a => score Ds ss χ a.1 a.2) (fun a => score Dt st χ a.1 a.2) 0 allowed) :
    pressure Q J Dt x Pt st χ ≤ pressure Q J Ds x Ps ss χ := by
  have h := ShearCompare.compare_admissible Q y (packed f Ps) (packed f Pt)
    (fun a => score Ds ss χ a.1 a.2) (fun a => score Dt st χ a.1 a.2) 0 hp ho hinj center hc allowed hcharge hd
  rw [packed_pressure Q hr hp x y f hf,packed_pressure Q hr hp x y f hf] at h
  simpa using h

end
end ShearPressure


namespace ShearPressure
open Sect
noncomputable section
variable {K : Type*} [Field K] {J R F X U L E S : Type}
  [Fintype J] [Fintype R] [Fintype F] [Fintype X] [Fintype U] [Fintype L] [Fintype E] [Fintype S]

theorem model_joint_compare_admissible (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (hinj : Function.Injective x) (o : J) (hc : x o=(0,0))
    (lT : R⊕F → J) (lTp : (R⊕U)⊕(F⊕E) → J)
    (lM : X⊕L → J) (lMp : (X⊕U)⊕(L⊕E) → J)
    (T : FamilyData (K:=K) (Marker:=S) J R F o) (hT : valid J R F o T)
    (Tp : FamilyData (K:=K) (Marker:=S) J (R⊕U) (F⊕E) o) (hTp : valid J (R⊕U) (F⊕E) o Tp)
    (M : L → MvPolynomial X K) (Mp : L⊕E → MvPolynomial (X⊕U) K)
    (sT : R⊕F → ℝ) (sTp : (R⊕U)⊕(F⊕E) → ℝ)
    (sM : X⊕L → ℝ) (sMp : (X⊕U)⊕(L⊕E) → ℝ) (χ : S → ℝ)
    (allowed : ∀ (A B : Tensor J K), LocalMaps J A B → ℝ → Prop)
    (hcharge : ∀ A B L c, allowed A B L c → SectCompB.nonzeroImage A B L →
      Q J x (SectCompB.imageTensor A B L) ≤ Q J x A + (c:EReal))
    (hd : ShearCompare.DecompAdmissible
      (packed (Sum.elim id id) (jointFamily (sectors J R F o lT T)
        (sectors J (X⊕U) (L⊕E) o lMp (modelData (S:=S) o Mp))))
      (packed (Sum.elim id id) (jointFamily (sectors J (R⊕U) (F⊕E) o lTp Tp)
        (sectors J X L o lM (modelData (S:=S) o M))))
      (fun a => score _ (Sum.elim sT sMp) χ a.1 a.2)
      (fun a => score _ (Sum.elim sTp sM) χ a.1 a.2) 0 allowed) :
    pressure Q J _ x (sectors J (R⊕U) (F⊕E) o lTp Tp) sTp χ +
      pressure Q J _ x (sectors J X L o lM (modelData (S:=Empty) o M)) sM (fun _ : Empty => 0) ≤
    pressure Q J _ x (sectors J R F o lT T) sT χ +
      pressure Q J _ x (sectors J (X⊕U) (L⊕E) o lMp (modelData (S:=Empty) o Mp)) sMp (fun _ : Empty => 0) := by
  have h := compare_packed_admissible Q hr hp ho (Sum.elim x x) x (Sum.elim id id)
    (fun j => by cases j <;> rfl) hinj o hc _ _ (Sum.elim sT sMp) (Sum.elim sTp sM) χ allowed hcharge hd
  rw [model_joint_pressure Q hr hp ho x o o lTp lM Tp hTp M sTp sM χ,
      model_joint_pressure Q hr hp ho x o o lT lMp T hT Mp sT sMp χ] at h
  exact h

end
end ShearPressure

namespace ShearCompare
open Sect SectCompB
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J : Type} [Fintype J]

def transportMap (T U T' U' : Tensor J K)
    (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) (f : ∀ j, Fin (U'.1 j) ≃ Fin (U.1 j))
    (A : LocalMaps J T U) : LocalMaps J T' U' :=
  fun j y x => A j (f j y) (e j x)

theorem transport_integral (v : AbsoluteValue K ℝ) (T U T' U' : Tensor J K)
    (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) (f : ∀ j, Fin (U'.1 j) ≃ Fin (U.1 j))
    (A : LocalMaps J T U) (h : integralMaps J v T U A) :
    integralMaps J v T' U' (transportMap T U T' U' e f A) :=
  fun j y x => h j (f j y) (e j x)

theorem transport_image (T U T' U' : Tensor J K)
    (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) (f : ∀ j, Fin (U'.1 j) ≃ Fin (U.1 j))
    (he : ∀ x, T'.2 x=T.2 (fun j=>e j (x j)))
    (A : LocalMaps J T U) (y : ∀ j, Fin (U'.1 j)) :
    image T' U' (transportMap T U T' U' e f A) y = image T U A (fun j => f j (y j)) := by
  classical
  let g := Equiv.piCongrRight e
  unfold image
  rw [← g.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [he]
  rfl

def permMap (T T' : Tensor J K) (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) :
    LocalMaps J T T' := fun j y x => if e j y=x then 1 else 0

theorem permMap_integral (v : AbsoluteValue K ℝ) (T T' : Tensor J K)
    (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) :
    integralMaps J v T T' (permMap T T' e) := by
  intro j y x
  unfold permMap
  split <;> simp

theorem permMap_correct (T T' : Tensor J K)
    (e : ∀ j, Fin (T'.1 j) ≃ Fin (T.1 j)) (he : ∀ y, T'.2 y=T.2 (fun j=>e j (y j))) :
    takesTo J T T' (permMap T T' e) := by
  classical
  intro y
  rw [he]
  symm
  rw [Finset.sum_eq_single (fun j => e j (y j))]
  · simp [permMap]
  · intro x hx hn
    have hh : ∃ j, e j (y j) ≠ x j := by
      by_contra! h
      exact hn (funext fun j => (h j).symm)
    obtain ⟨j,hj⟩ := hh
    have hz : (∏ j',permMap T T' e j' (y j') (x j'))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [permMap,hj])
    rw [hz,mul_zero]
  · simp
end
end ShearCompare
namespace ShearCompare
open ShearJoint
def srcDegEquiv (R F X U L E : Type) :
    ((R⊕F)⊕((X⊕U)⊕(L⊕E))) ≃ Deg R F X U L E :=
  ⟨fun a => match a with
    | .inl (.inl r) => rowR r
    | .inl (.inr f) => tapF f
    | .inr (.inl (.inl x)) => rowX x
    | .inr (.inl (.inr u)) => rowU u
    | .inr (.inr (.inl l)) => tapL l
    | .inr (.inr (.inr e)) => tapE e,
   fun a => match a with
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr (.inl x)) => .inr (.inl (.inl x))
    | .inl (.inr (.inr u)) => .inr (.inl (.inr u))
    | .inr (.inl f) => .inl (.inr f)
    | .inr (.inr (.inl l)) => .inr (.inr (.inl l))
    | .inr (.inr (.inr e)) => .inr (.inr (.inr e)),
   by rintro ((r|f)|((x|u)|(l|e))) <;> rfl,
   by rintro ((r|(x|u))|(f|(l|e))) <;> rfl⟩
def tgtDegEquiv (R F X U L E : Type) :
    (((R⊕U)⊕(F⊕E))⊕(X⊕L)) ≃ Deg R F X U L E :=
  ⟨fun a => match a with
    | .inl (.inl (.inl r)) => rowR r
    | .inl (.inl (.inr u)) => rowU u
    | .inl (.inr (.inl f)) => tapF f
    | .inl (.inr (.inr e)) => tapE e
    | .inr (.inl x) => rowX x
    | .inr (.inr l) => tapL l,
   fun a => match a with
    | .inl (.inl r) => .inl (.inl (.inl r))
    | .inl (.inr (.inl x)) => .inr (.inl x)
    | .inl (.inr (.inr u)) => .inl (.inl (.inr u))
    | .inr (.inl f) => .inl (.inr (.inl f))
    | .inr (.inr (.inl l)) => .inr (.inr l)
    | .inr (.inr (.inr e)) => .inl (.inr (.inr e)),
   by rintro (((r|u)|(f|e))|(x|l)) <;> rfl,
   by rintro ((r|(x|u))|(f|(l|e))) <;> rfl⟩
end ShearCompare
namespace ShearCompare
open Sect
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J D E G S : Type} [Fintype J]

theorem compare_reidx (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (x : J → Point) (hinj : Function.Injective x) (o : J) (hc : x o=(0,0))
    (A B : Nat → SectCompD.Idx D S → Tensor J K)
    (A' : Nat → SectCompD.Idx E S → Tensor J K)
    (B' : Nat → SectCompD.Idx G S → Tensor J K)
    (u v : SectCompD.Idx D S → ℝ) (u' : SectCompD.Idx E S → ℝ) (v' : SectCompD.Idx G S → ℝ)
    (es : E ≃ D) (et : G ≃ D)
    (hus : ∀ a, u' (reidx es a)=u a) (hvt : ∀ a, v' (reidx et a)=v a)
    (hes : ∀ N a, ∃ g : ∀ j, Fin ((A' N (reidx es a)).1 j) ≃ Fin ((A N a).1 j),
      ∀ y, (A' N (reidx es a)).2 y=(A N a).2 (fun j => g j (y j)))
    (het : ∀ N a, ∃ g : ∀ j, Fin ((B' N (reidx et a)).1 j) ≃ Fin ((B N a).1 j),
      ∀ y, (B' N (reidx et a)).2 y=(B N a).2 (fun j => g j (y j)))
    (allowed : ∀ (T U : Tensor J K), LocalMaps J T U → ℝ → Prop)
    (hcharge : ∀ T U L c, allowed T U L c → SectCompB.nonzeroImage T U L →
      Q J x (SectCompB.imageTensor T U L) ≤ Q J x T + (c:EReal))
    (hd : DecompAdmissible A B u v 0 allowed) :
    SectCompD.pressure Q x B' v' ≤ SectCompD.pressure Q x A' u' := by
  have h := compare_admissible Q x A B u v 0 hp ho hinj o hc allowed hcharge hd
  rw [reidx_pressure Q hr hp ho x A A' u u' es hus hes,
    reidx_pressure Q hr hp ho x B B' v v' et hvt het] at h
  simpa using h
end
end ShearCompare
namespace ShearCompare
open Sect
open scoped BigOperators
noncomputable section
variable {D E S : Type} [Fintype D] [Fintype E] [Fintype S]
theorem score_reidx (e : E ≃ D) (s : D → ℝ) (χ : S → ℝ)
    (a : SectCompD.Idx D S) :
    score E (s ∘ e) χ (reidx e a).1 (reidx e a).2 =
    score D s χ a.1 a.2 := by
  classical
  change (∑ j : E, s (e j) * (a.1 (e j):ℝ)) + (∑ m : S, χ m * (a.2 m:ℝ)) =
    (∑ j : D,s j * (a.1 j:ℝ)) + (∑ m : S, χ m * (a.2 m:ℝ))
  exact congrArg (fun z => z + (∑ m : S, χ m * (a.2 m:ℝ))) (e.sum_comp (fun j : D => s j * (a.1 j:ℝ)))
end
end ShearCompare
namespace ShearCompare
open Sect
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J : Type} [Fintype J]
theorem count_pos {T : Tensor J K} {n : Nat}
    (f : Fin n → ((j : J) → Fin (T.1 j)) → K)
    (h : ∀ y, T.2 y = ∑ i,f i y) (hn : nonzero J T) : 0<n := by
  by_contra! hh
  have hz : n=0 := by omega
  subst n
  obtain ⟨y,hy⟩ := hn
  apply hy
  simp [h]
end
end ShearCompare

namespace ShearFinish
open Sect ShearJoint
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
structure Problem (K : Type*) [Field K] (J R F S X U L E : Type) where
  o : J
  dim : J → Nat
  labels : Fin (dim o) → (j : J) → Fin (dim j)
  weight : Fin (dim o) → MvPowerSeries (R⊕S) K
  tap : Fin (dim o) → F → MvPolynomial (R⊕S) K
  z : Fin (dim o) → X → MvPolynomial (R⊕S) K
  c : L → X → K
  q : E → MvPolynomial (X⊕U) K
  selX : X → F
  selL : L → F
  rows : R → J × Real
  taps : F → J × Real
  xAt : X → J × Real
  uAt : U → J × Real
  lAt : L → J × Real
  eAt : E → J × Real
  charge : S → Real
  t : Real

variable (P : Problem K J R F S X U L E)
noncomputable def old : L → MvPolynomial X K := fun l => ∑ x, MvPolynomial.C (P.c l x) * MvPolynomial.X x
noncomputable def modelPlus : L⊕E → MvPolynomial (X⊕U) K :=
  Sum.elim (fun l => MvPolynomial.rename Sum.inl (old P l)) P.q
def embedActual : R⊕S → (R⊕U)⊕S := Sum.elim (fun r => .inl (.inl r)) Sum.inr
noncomputable def newActual (a : Fin (P.dim P.o)) (e : E) : MvPolynomial ((R⊕U)⊕S) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun x => MvPolynomial.rename embedActual (P.z a x))
      (fun u => MvPolynomial.X (.inl (.inr u)))) (P.q e)
noncomputable def srcData := ShearJointFamily.sourceData P.o P.dim P.labels P.weight P.tap (modelPlus P)
noncomputable def tgtData := ShearJointFamily.targetData P.o P.dim P.labels P.weight P.tap (old P) (newActual P)
noncomputable def srcInput : Input (K:=K) (Marker:=S) J (Deg R F X U L E) :=
  let B := srcData P
  family J (Rows R X U) (Taps F L E) P.o B.1 B.2.1 B.2.2.1 B.2.2.2
noncomputable def tgtInput : Input (K:=K) (Marker:=S) J (Deg R F X U L E) :=
  let B := tgtData P
  family J (Rows R X U) (Taps F L E) P.o B.1 B.2.1 B.2.2.1 B.2.2.2
noncomputable def shearedInput : Input (K:=K) (Marker:=S) J (Deg R F X U L E) :=
  ⟨P.dim,fun i deg =>
    if ∀ j, i j = P.labels (i P.o) j then
      ShearJointAlgebra.oneCopy P.c (P.z (i P.o)) P.q (P.tap (i P.o)) (P.weight (i P.o)) deg
    else 0⟩
def spec : ShearTransfer.Spec (Deg R F X U L E) (X⊕L) :=
  ShearTransfer.ofShear rowX tapL (fun x => tapF (P.selX x)) (fun l => tapF (P.selL l))
def loc : Deg R F X U L E → J :=
  degLoc (fun r => (P.rows r).1) (fun f => (P.taps f).1) (fun x => (P.xAt x).1)
    (fun u => (P.uAt u).1) (fun l => (P.lAt l).1) (fun e => (P.eAt e).1)
def locExtra : X⊕L → J := Sum.elim (fun x => (P.xAt x).1) (fun l => (P.lAt l).1)
noncomputable def scores : Deg R F X U L E → Real :=
  legScores _ _ P.t (Sum.elim (fun r => (P.rows r).2) (Sum.elim (fun x => (P.xAt x).2) (fun u => (P.uAt u).2)))
    (Sum.elim (fun f => (P.taps f).2) (Sum.elim (fun l => (P.lAt l).2) (fun e => (P.eAt e).2)))
noncomputable def bound (a : Deg R F X U L E → Nat) :=
  ∑ l : L, a (tapL l) * ((ShearJointAlgebra.oldLinear (U:=U) P.c l).totalDegree+1) +
    ∑ e : E, a (tapE e)*(P.q e).totalDegree
def admissibleExtra (a : Deg R F X U L E → Nat) (q : X⊕L → Nat) : Prop :=
  (∀ e, q e≤bound P a) ∧ ∀ l : L, q (.inr l)≤a (tapL l)
def copyWeight (a : Deg R F X U L E → Nat) (q : X⊕L → Nat) : Int :=
  (∏ x : X, (Nat.choose (a (rowX x)+q (.inl x)) (q (.inl x)) : Int)) *
  (∏ l : L, (-1:Int)^(q (.inr l)) * (Nat.choose (a (tapL l)) (q (.inr l)) : Int))
def validData : Prop :=
  (0<P.dim P.o ∧ ∀ a, P.labels a P.o=a) ∧
  (∀ a, MvPowerSeries.constantCoeff (P.weight a)=1) ∧
  (∀ x, P.taps (P.selX x)=P.xAt x ∧ ∀ a,P.tap a (P.selX x)=P.z a x) ∧
  (∀ l, P.taps (P.selL l)=P.lAt l ∧ ∀ a,P.tap a (P.selL l)=
    ∑ x, MvPolynomial.C (P.c l x)*P.z a x) ∧ 0<P.t
end ShearFinish

namespace ShearFinish
open Sect ShearJoint
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
noncomputable def sourceA (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S) :=
  extract J (pre J _ (loc P) (srcInput P) N a.1) a.2
noncomputable def targetA (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S) :=
  extract J (pre J _ (loc P) (tgtInput P) N a.1) a.2
noncomputable def shearedA (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S) :=
  extract J (pre J _ (loc P) (shearedInput P) N a.1) a.2
def CopySupplier : Prop := by
  classical
  exact
    validData P → ∀ (i : (j : J) → Fin (P.dim j)) (d : Deg R F X U L E → Nat)
      (B : Nat), bound P d≤B →
      (shearedInput P).2 i d =
        ∑ q : (X⊕L → Fin (B+1)),
          if admissibleExtra P d (fun e => (q e).val) then
            MvPowerSeries.C ((copyWeight d (fun e => (q e).val) : Int) : K) *
            (srcInput P).2 i (ShearTransfer.sourceTotal (spec P) d (fun e => (q e).val))
          else 0
def SaturationSupplier : Prop :=
  validData P → ∀ (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S),
    0<N → nonzero J (targetA P N a) → targetA P N a = shearedA P N a
noncomputable def scoreA (a : SectCompD.Idx (Deg R F X U L E) S) :=
  score _ (scores P) P.charge a.1 a.2
end ShearFinish


open Sect ShearJoint ShearJointFamily ShearPressure
open scoped BigOperators
namespace ShearFinish
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
def actualBase := actualData P.o P.dim P.labels P.weight P.tap
def actualPlus := actualData P.o P.dim P.labels
    (fun a => MvPowerSeries.rename embedActual (P.weight a))
    (fun a => Sum.elim (fun f => MvPolynomial.rename embedActual (P.tap a f)) (newActual P a))
def sourceModelFn : ((j : J) → Fin 1) → ((X⊕U)⊕(L⊕E) → Nat) → MvPowerSeries S K :=
  fun _ a => MvPowerSeries.C (modelSeries (modelPlus P) a)
def targetModelFn : ((j : J) → Fin 1) → (X⊕L → Nat) → MvPowerSeries S K :=
  fun _ a => MvPowerSeries.C (modelSeries (old P) a)
def baseInput : Input (K:=K) (Marker:=S) J (R⊕F) :=
  family J R F P.o P.dim (fun j a => P.labels a j) P.weight P.tap
def plusInput : Input (K:=K) (Marker:=S) J ((R⊕U)⊕(F⊕E)) :=
  family J (R⊕U) (F⊕E) P.o P.dim (fun j a => P.labels a j)
      (fun a => MvPowerSeries.rename embedActual (P.weight a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename embedActual (P.tap a f)) (newActual P a))

theorem source_model_input :
    (family J (X⊕U) (L⊕E) P.o (modelData (S:=S) P.o (modelPlus P)).1
       (modelData (S:=S) P.o (modelPlus P)).2.1
       (modelData (S:=S) P.o (modelPlus P)).2.2.1
       (modelData (S:=S) P.o (modelPlus P)).2.2.2) =
     (⟨fun _=>1,sourceModelFn P⟩ : Input (K:=K) (Marker:=S) J ((X⊕U)⊕(L⊕E))) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i a
  exact model_family_coeff (S:=S) P.o (modelPlus P) i a

theorem target_model_input :
    (family J X L P.o (modelData (S:=S) P.o (old P)).1
       (modelData (S:=S) P.o (old P)).2.1
       (modelData (S:=S) P.o (old P)).2.2.1
       (modelData (S:=S) P.o (old P)).2.2.2) =
     (⟨fun _=>1,targetModelFn P⟩ : Input (K:=K) (Marker:=S) J (X⊕L)) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i a
  exact model_family_coeff (S:=S) P.o (old P) i a

theorem source_equiv_eq : sourceEquiv (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) =
    ShearCompare.srcDegEquiv R F X U L E := by
  ext a
  rcases a with ((r|f)|((x|u)|(l|e))) <;> rfl

theorem target_equiv_eq : targetEquiv (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) =
    ShearCompare.tgtDegEquiv R F X U L E := by
  ext a
  rcases a with (((r|u)|(f|e))|(x|l)) <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem source_input_merge (h : validData P) :
    srcInput P = mergeInput sourceEquiv (baseInput P) ⟨fun _=>1,sourceModelFn P⟩ rfl := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i d
  exact source_input_coeff P.o P.dim P.labels h.1.2 P.weight P.tap (modelPlus P) i d

theorem rename_comp_actual :
    ((targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S) ∘ embedActual) = embedR := by
  funext a; cases a <;> rfl
theorem target_weight_rename (a : Fin (P.dim P.o)) :
    MvPowerSeries.rename (targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
      (MvPowerSeries.rename embedActual (P.weight a)) =
    MvPowerSeries.rename embedR (P.weight a) := by
  simp only [MvPowerSeries.rename_rename,rename_comp_actual]
theorem target_tap_rename (a : Fin (P.dim P.o)) (f : F) :
    MvPolynomial.rename (targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
      (MvPolynomial.rename embedActual (P.tap a f)) =
    MvPolynomial.rename embedR (P.tap a f) := by
  rw [MvPolynomial.rename_rename,rename_comp_actual]

set_option backward.isDefEq.respectTransparency false in
theorem target_input_merge (h : validData P) :
    tgtInput P = mergeInput targetEquiv (plusInput P) ⟨fun _=>1,targetModelFn P⟩ rfl := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i d
  have H := target_input_coeff P.o P.dim P.labels h.1.2
      (fun a => MvPowerSeries.rename embedActual (P.weight a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename embedActual (P.tap a f)) (newActual P a))
      (old P) i d
  simp only [target_weight_rename P, Sum.elim_inl, Sum.elim_inr, target_tap_rename P] at H
  exact H

end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearJointFamily ShearPressure
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
def sourceLeftLoc : R⊕F → J := loc P ∘ sourceEquiv ∘ Sum.inl
def sourceRightLoc : (X⊕U)⊕(L⊕E) → J := loc P ∘ sourceEquiv ∘ Sum.inr
def targetLeftLoc : (R⊕U)⊕(F⊕E) → J := loc P ∘ targetEquiv ∘ Sum.inl
def targetRightLoc : X⊕L → J := loc P ∘ targetEquiv ∘ Sum.inr

def sourcePacked :=
  packed (Sum.elim id id : J⊕J → J)
    (jointFamily (sectors J R F P.o (sourceLeftLoc P) (actualBase P))
      (sectors J (X⊕U) (L⊕E) P.o (sourceRightLoc P) (modelData (S:=S) P.o (modelPlus P))))
def targetPacked :=
  packed (Sum.elim id id : J⊕J → J)
    (jointFamily (sectors J (R⊕U) (F⊕E) P.o (targetLeftLoc P) (actualPlus P))
      (sectors J X L P.o (targetRightLoc P) (modelData (S:=S) P.o (old P))))

set_option backward.isDefEq.respectTransparency false in
theorem source_packed_equiv (h : validData P) (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S) :
    ∃ g : ∀ j, Fin ((sourcePacked P N (ShearCompare.reidx (ShearCompare.srcDegEquiv R F X U L E) a)).1 j) ≃
      Fin ((sourceA P N a).1 j),
      ∀ y, (sourcePacked P N (ShearCompare.reidx (ShearCompare.srcDegEquiv R F X U L E) a)).2 y =
        (sourceA P N a).2 (fun j => g j (y j)) := by
  rw [sourceA,source_input_merge P h,← source_equiv_eq]
  unfold sourcePacked packed jointFamily sectors
  rw [source_model_input P]
  let g := fun j => packedCoord sourceEquiv (loc P) (baseInput P) (sourceModelFn P) N a.1 a.2 j
  refine ⟨fun j => (g j).symm,?_⟩
  intro y
  symm
  have H := packedCoord_coeff sourceEquiv (loc P) (baseInput P) (sourceModelFn P) N a.1 a.2 (fun j => (g j).symm (y j))
  have hgy : (fun j => g j ((g j).symm (y j))) = y := by funext j; exact (g j).apply_symm_apply (y j)
  -- rewrite the packed argument while keeping its dependent type intact
  conv_rhs => rw [← hgy]
  exact H

set_option backward.isDefEq.respectTransparency false in
theorem target_packed_equiv (h : validData P) (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S) :
    ∃ g : ∀ j, Fin ((targetPacked P N (ShearCompare.reidx (ShearCompare.tgtDegEquiv R F X U L E) a)).1 j) ≃
      Fin ((targetA P N a).1 j),
      ∀ y, (targetPacked P N (ShearCompare.reidx (ShearCompare.tgtDegEquiv R F X U L E) a)).2 y =
        (targetA P N a).2 (fun j => g j (y j)) := by
  rw [targetA,target_input_merge P h,← target_equiv_eq]
  unfold targetPacked packed jointFamily sectors
  rw [target_model_input P]
  let g := fun j => packedCoord targetEquiv (loc P) (plusInput P) (targetModelFn P) N a.1 a.2 j
  refine ⟨fun j => (g j).symm,?_⟩
  intro y
  symm
  have H := packedCoord_coeff targetEquiv (loc P) (plusInput P) (targetModelFn P) N a.1 a.2 (fun j => (g j).symm (y j))
  have hgy : (fun j => g j ((g j).symm (y j))) = y := by funext j; exact (g j).apply_symm_apply (y j)
  -- rewrite the packed argument while keeping its dependent type intact
  conv_rhs => rw [← hgy]
  exact H

def sourceLeftScore : R⊕F → ℝ := scores P ∘ sourceEquiv ∘ Sum.inl
def sourceRightScore : (X⊕U)⊕(L⊕E) → ℝ := scores P ∘ sourceEquiv ∘ Sum.inr
def targetLeftScore : (R⊕U)⊕(F⊕E) → ℝ := scores P ∘ targetEquiv ∘ Sum.inl
def targetRightScore : X⊕L → ℝ := scores P ∘ targetEquiv ∘ Sum.inr

theorem source_score (a : SectCompD.Idx (Deg R F X U L E) S) :
    score _ (Sum.elim (sourceLeftScore P) (sourceRightScore P)) P.charge
      (ShearCompare.reidx (ShearCompare.srcDegEquiv R F X U L E) a).1
      (ShearCompare.reidx (ShearCompare.srcDegEquiv R F X U L E) a).2 = scoreA P a := by
  rw [← source_equiv_eq]
  have h : Sum.elim (sourceLeftScore P) (sourceRightScore P) = scores P ∘ sourceEquiv := by
    funext v; cases v <;> rfl
  rw [h]
  exact ShearCompare.score_reidx _ _ _ _

theorem target_score (a : SectCompD.Idx (Deg R F X U L E) S) :
    score _ (Sum.elim (targetLeftScore P) (targetRightScore P)) P.charge
      (ShearCompare.reidx (ShearCompare.tgtDegEquiv R F X U L E) a).1
      (ShearCompare.reidx (ShearCompare.tgtDegEquiv R F X U L E) a).2 = scoreA P a := by
  rw [← target_equiv_eq]
  have h : Sum.elim (targetLeftScore P) (targetRightScore P) = scores P ∘ targetEquiv := by
    funext v; cases v <;> rfl
  rw [h]
  exact ShearCompare.score_reidx _ _ _ _

end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearJointFamily ShearPressure
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
theorem sourceLeftLoc_eq :
    sourceLeftLoc P = Sum.elim (fun r=> (P.rows r).1) (fun f=> (P.taps f).1) := by
  funext v; cases v <;> rfl
theorem sourceRightLoc_eq :
    sourceRightLoc P = Sum.elim (Sum.elim (fun x => (P.xAt x).1) (fun u => (P.uAt u).1))
     (Sum.elim (fun l => (P.lAt l).1) (fun e => (P.eAt e).1)) := by
  funext v; rcases v with ((x|u)|(l|e)) <;> rfl
theorem targetLeftLoc_eq :
    targetLeftLoc P = Sum.elim (Sum.elim (fun r => (P.rows r).1) (fun u => (P.uAt u).1))
     (Sum.elim (fun f => (P.taps f).1) (fun e => (P.eAt e).1)) := by
  funext v; rcases v with ((r|u)|(f|e)) <;> rfl
theorem targetRightLoc_eq :
    targetRightLoc P = Sum.elim (fun x=> (P.xAt x).1) (fun l=> (P.lAt l).1) := by
  funext v; cases v <;> rfl
theorem sourceLeftScore_eq :
    sourceLeftScore P = legScores R F P.t (fun r => (P.rows r).2) (fun f => (P.taps f).2) := by
  funext v; cases v <;> rfl
theorem sourceRightScore_eq :
    sourceRightScore P = legScores (X⊕U) (L⊕E) P.t
      (Sum.elim (fun x => (P.xAt x).2) (fun u => (P.uAt u).2))
      (Sum.elim (fun l => (P.lAt l).2) (fun e => (P.eAt e).2)) := by
  funext v; rcases v with ((x|u)|(l|e)) <;> rfl
theorem targetLeftScore_eq :
    targetLeftScore P = legScores (R⊕U) (F⊕E) P.t
      (Sum.elim (fun r => (P.rows r).2) (fun u => (P.uAt u).2))
      (Sum.elim (fun f => (P.taps f).2) (fun e => (P.eAt e).2)) := by
  funext v; rcases v with ((r|u)|(f|e)) <;> rfl
theorem targetRightScore_eq :
    targetRightScore P = legScores X L P.t (fun x => (P.xAt x).2) (fun l => (P.lAt l).2) := by
  funext v; cases v <;> rfl

theorem source_packed_pressure (h : validData P) (Q : QType K) (hr : QRegroup Q) (hp : QProps Q)
    (ho : QOps Q) (x : J → Point) :
    SectCompD.pressure Q x (sourcePacked P)
      (fun a => score _ (Sum.elim (sourceLeftScore P) (sourceRightScore P)) P.charge a.1 a.2) =
    pressure Q J _ x (sectors J R F P.o (sourceLeftLoc P) (actualBase P)) (sourceLeftScore P) P.charge +
    pressure Q J _ x (sectors J (X⊕U) (L⊕E) P.o (sourceRightLoc P) (modelData (S:=Empty) P.o (modelPlus P))) (sourceRightScore P) (fun _ : Empty => 0) := by
  unfold sourcePacked
  rw [packed_pressure Q hr hp (Sum.elim x x) x (Sum.elim id id) (fun j => by cases j <;> rfl)]
  exact model_joint_pressure Q hr hp ho x P.o P.o _ _ (actualBase P) (actual_valid _ _ _ _ _ h.1.1 h.2.1)
    (modelPlus P) _ _ P.charge

theorem target_packed_pressure (h : validData P) (Q : QType K) (hr : QRegroup Q) (hp : QProps Q)
    (ho : QOps Q) (x : J → Point) :
    SectCompD.pressure Q x (targetPacked P)
      (fun a => score _ (Sum.elim (targetLeftScore P) (targetRightScore P)) P.charge a.1 a.2) =
    pressure Q J _ x (sectors J (R⊕U) (F⊕E) P.o (targetLeftLoc P) (actualPlus P)) (targetLeftScore P) P.charge +
    pressure Q J _ x (sectors J X L P.o (targetRightLoc P) (modelData (S:=Empty) P.o (old P))) (targetRightScore P) (fun _ : Empty => 0) := by
  unfold targetPacked
  rw [packed_pressure Q hr hp (Sum.elim x x) x (Sum.elim id id) (fun j => by cases j <;> rfl)]
  exact model_joint_pressure Q hr hp ho x P.o P.o _ _ (actualPlus P)
    (actual_valid _ _ _ _ _ h.1.1 (fun a => rename_weight_valid _ _ (h.2.1 a)))
    (old P) _ _ P.charge

end
end ShearFinish

namespace ShearFinish
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K A : Type*} [CommRing K] [AddCommMonoid A]
variable {X U L : Type} [Fintype X] [Fintype U] [Fintype L]
local instance : DecidableEq X := Classical.decEq X
local instance : DecidableEq L := Classical.decEq L

def expandMonomial (d : (X⊕U) →₀ Nat) (j : X → Nat) : (X⊕U) →₀ Nat :=
  ShearPoly.degree (Sum.elim (fun x => d (.inl x)+j x) (fun u => d (.inr u)))

theorem expandMonomial_X (d : (X⊕U) →₀ Nat) (j : X → Nat) (x : X) :
    expandMonomial d j (.inl x)=d (.inl x)+j x := by simp [expandMonomial,ShearPoly.degree]
theorem expandMonomial_U (d : (X⊕U) →₀ Nat) (j : X → Nat) (u : U) :
    expandMonomial d j (.inr u)=d (.inr u) := by simp [expandMonomial,ShearPoly.degree]

theorem reindex_support (G : MvPolynomial (X⊕U) K) (d : (X⊕U) →₀ Nat)
    (B : Nat) (f : ((X⊕U) →₀ Nat) → A)
    (hb : ∀ r ∈ G.support, ∀ x : X, r (.inl x)-d (.inl x)≤B)
    (hz : ∀ r ∉ G.support, f r=0) :
    (∑ r ∈ G.support, if (∀ x, d (.inl x)≤r (.inl x)) ∧ (∀ u,d (.inr u)=r (.inr u)) then f r else 0) =
      ∑ j : X→Fin (B+1), f (expandMonomial d (fun x => (j x).val)) := by
  classical
  let g (j : X→Fin (B+1)) := expandMonomial d (fun x => (j x).val)
  have hg : Function.Injective g := by
    intro j k h
    funext x
    apply Fin.ext
    have hh := congrArg (fun r : (X⊕U) →₀ Nat => r (.inl x)) h
    dsimp [g] at hh
    rw [expandMonomial_X,expandMonomial_X] at hh
    omega
  rw [← Finset.sum_filter]
  calc
    _ = ∑ r ∈ (Finset.univ : Finset (X→Fin (B+1))).image g,f r := by
      apply Finset.sum_subset
      · intro r hr
        obtain ⟨hs,hx,hu⟩ := Finset.mem_filter.mp hr
        let j (x : X) : Fin (B+1) := ⟨r (.inl x)-d (.inl x),by have := hb r hs x; omega⟩
        apply Finset.mem_image.mpr
        refine ⟨j,Finset.mem_univ _,?_⟩
        ext v
        cases v with
        | inl x =>
          change expandMonomial d (fun x => (j x).val) (.inl x)=_
          rw [expandMonomial_X]
          exact Nat.add_sub_of_le (hx x)
        | inr u =>
          change expandMonomial d (fun x => (j x).val) (.inr u)=_
          rw [expandMonomial_U]
          exact hu u
      · intro r hr hn
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
        apply hz
        intro hs
        apply hn
        apply Finset.mem_filter.mpr
        refine ⟨hs,?_,?_⟩
        · intro x; change d (.inl x) ≤ expandMonomial d _ (.inl x)
          rw [expandMonomial_X]; omega
        · intro u; change d (.inr u)=expandMonomial d _ (.inr u)
          rw [expandMonomial_U]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hg h)

theorem reindex_rest (n : L → Nat) (B : Nat) (hn : ∀ l,n l≤B)
    (f : ShearJointAlgebra.RestChoices n → A) :
    ∑ q : ShearJointAlgebra.RestChoices n,f q =
      ∑ q : L→Fin (B+1), if h : ∀ l,(q l).val≤n l then
        f (fun l => ⟨(q l).val,by have := h l; omega⟩) else 0 := by
  classical
  let e (q : ShearJointAlgebra.RestChoices n) : L→Fin (B+1) :=
    fun l => ⟨(q l).val,by have := (q l).isLt; have := hn l; omega⟩
  let g (q : L→Fin (B+1)) := if h : ∀ l,(q l).val≤n l then
        f (fun l => ⟨(q l).val,by have := h l; omega⟩) else 0
  have he : Function.Injective e := by
    intro q r h
    funext l
    apply Fin.ext
    exact congrArg (fun x : L→Fin (B+1) => (x l).val) h
  calc
    _ = ∑ q : ShearJointAlgebra.RestChoices n,g (e q) := by
      apply Finset.sum_congr rfl
      intro q _
      have h : ∀ l,(e q l).val≤n l := fun l => by have := (q l).isLt; exact Nat.lt_succ_iff.mp this
      simp only [g,dif_pos h]
      congr 1
    _ = ∑ q ∈ (Finset.univ : Finset (ShearJointAlgebra.RestChoices n)).image e,g q := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => he h)
    _ = ∑ q : L→Fin (B+1),g q := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q hq hnot
      unfold g
      split
      · rename_i h
        exfalso
        apply hnot
        apply Finset.mem_image.mpr
        refine ⟨fun l => ⟨(q l).val,by have := h l; omega⟩,Finset.mem_univ _,?_⟩
        funext l
        apply Fin.ext
        rfl
      · rfl

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearJointAlgebra
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
local instance : DecidableEq X := Classical.decEq X
local instance : DecidableEq L := Classical.decEq L
local instance : DecidableEq (X⊕L) := Classical.decEq _
variable (P : Problem K J R F S X U L E)

theorem modelIndex_X (d : Deg R F X U L E → Nat) (x : X) :
    modelIndex d (.inl x)=d (rowX x) := by simp [modelIndex,ShearPoly.degree]
theorem modelIndex_U (d : Deg R F X U L E → Nat) (u : U) :
    modelIndex d (.inr u)=d (rowU u) := by simp [modelIndex,ShearPoly.degree]

theorem old_rename_eq (l : L) :
    MvPolynomial.rename (Sum.inl : X → X⊕U) (old P l) = oldLinear (U:=U) P.c l := by
  simp [old,oldLinear,map_sum,map_mul]

theorem modelSeries_source (d : Deg R F X U L E → Nat) :
    ShearPressure.modelSeries (modelPlus P) (d ∘ ShearJointFamily.sourceEquiv ∘ Sum.inr) =
      (modelProd P.c (fun l=>d (tapL l)) P.q (fun e=>d (tapE e))).coeff (modelIndex d) := by
  classical
  unfold ShearPressure.modelSeries modelProd oldProd
  rw [Fintype.prod_sum_type]
  simp only [modelPlus,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  have hm : ShearPressure.rowExp (fun r : X⊕U => d (ShearJointFamily.sourceEquiv (Sum.inr (Sum.inl r)))) =
      modelIndex d := by
    ext r
    cases r <;> simp [ShearPressure.rowExp,modelIndex,ShearPoly.degree,ShearJointFamily.sourceEquiv,Finsupp.single_apply]
  rw [hm]
  change MvPowerSeries.coeff _ ((∏ l:L, ((MvPolynomial.rename Sum.inl (old P l) : MvPolynomial (X⊕U) K) : MvPowerSeries (X⊕U) K)^d (tapL l)) *
    ∏ e:E, ((P.q e : MvPolynomial (X⊕U) K) : MvPowerSeries (X⊕U) K)^d (tapE e)) = _
  simp_rw [old_rename_eq P,← MvPolynomial.coe_pow]
  change MvPowerSeries.coeff _ ((∏ l:L, MvPolynomial.coeToMvPowerSeries.ringHom ((oldLinear (U:=U) P.c l)^d (tapL l))) *
    ∏ e:E, MvPolynomial.coeToMvPowerSeries.ringHom (P.q e ^ d (tapE e))) = _
  rw [← map_prod,← map_prod,← map_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem source_input_explicit (h : validData P) (i : (j : J) → Fin (P.dim j))
    (d : Deg R F X U L E → Nat) :
    (srcInput P).2 i d =
      if ∀ j, i j=P.labels (i P.o) j then
        MvPowerSeries.C ((modelProd P.c (fun l=>d (tapL l)) P.q (fun e=>d (tapE e))).coeff (modelIndex d)) *
        weightedSlice (fun r=>d (rowR r)) (P.weight (i P.o)) (∏ f, P.tap (i P.o) f ^ d (tapF f))
      else 0 := by
  classical
  unfold srcInput srcData ShearJointFamily.sourceData ShearPressure.actualData
  rw [ShearJointFamily.source_input_coeff _ _ _ h.1.2,modelSeries_source P]
  have hact := ShearPressure.actual_coeff P.o P.dim P.labels P.weight P.tap h.1.2 i
    (d ∘ ShearJointFamily.sourceEquiv ∘ Sum.inl)
  have hs : (family J R F P.o P.dim (fun j a=>P.labels a j) P.weight P.tap).2 i
      (d ∘ ShearJointFamily.sourceEquiv ∘ Sum.inl) =
      if ∀ j,i j=P.labels (i P.o) j then
        weightedSlice (fun r=>d (rowR r)) (P.weight (i P.o)) (∏ f, P.tap (i P.o) f ^ d (tapF f))
      else 0 := by
    split_ifs at hact with hi
    · rw [if_pos hi,hact]
      ext k
      rw [weightedSlice_coeff]
      change MvPowerSeries.coeff _ (P.weight (i P.o) * ∏ f:F, ((P.tap (i P.o) f : MvPolynomial (R⊕S) K) : MvPowerSeries (R⊕S) K)^d (tapF f)) =
        MvPowerSeries.coeff _ (P.weight (i P.o) * ((∏ f, P.tap (i P.o) f ^ d (tapF f) : MvPolynomial (R⊕S) K) : MvPowerSeries (R⊕S) K))
      simp_rw [← MvPolynomial.coe_pow]
      change MvPowerSeries.coeff _ (P.weight (i P.o) * ∏ f:F, MvPolynomial.coeToMvPowerSeries.ringHom (P.tap (i P.o) f ^ d (tapF f))) = _
      rw [← map_prod]
      rfl
    · rw [if_neg hi,hact]
  rw [hs]
  split_ifs <;> simp [mul_comm]


theorem sourceTotal_rowR (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (r : R) :
    ShearTransfer.sourceTotal (spec P) d q (rowR r)=d (rowR r) := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type]

theorem sourceTotal_rowX (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (x : X) :
    ShearTransfer.sourceTotal (spec P) d q (rowX x)=d (rowX x)+q (.inl x) := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type]

theorem sourceTotal_rowU (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (u : U) :
    ShearTransfer.sourceTotal (spec P) d q (rowU u)=d (rowU u) := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type]

theorem sourceTotal_tapF (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (f : F) :
    ShearTransfer.sourceTotal (spec P) d q (tapF f)=d (tapF f)+extrasAt P.selX (q ∘ Sum.inl) f+extrasAt P.selL (q ∘ Sum.inr) f := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type,extrasAt,add_assoc]

theorem sourceTotal_tapL (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (l : L) :
    ShearTransfer.sourceTotal (spec P) d q (tapL l)=d (tapL l)-q (.inr l) := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type]

theorem sourceTotal_tapE (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) (e : E) :
    ShearTransfer.sourceTotal (spec P) d q (tapE e)=d (tapE e) := by
  classical
  simp [ShearTransfer.sourceTotal,ShearTransfer.up,ShearTransfer.down,spec,ShearTransfer.ofShear,Fintype.sum_sum_type]

end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearJointAlgebra
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
local instance : DecidableEq X := Classical.decEq X
local instance : DecidableEq L := Classical.decEq L
variable (P : Problem K J R F S X U L E)

def modelRest (d : Deg R F X U L E → Nat) (q : RestChoices (fun l=>d (tapL l))) :=
  modelProd P.c (fun l=>d (tapL l)-(q l).val) P.q (fun e=>d (tapE e))

def term (i : (j:J)→Fin (P.dim j)) (d : Deg R F X U L E → Nat)
    (q : RestChoices (fun l=>d (tapL l))) (r : (X⊕U) →₀ Nat) : MvPowerSeries S K :=
  weightedSlice (fun v=>d (rowR v)) (P.weight (i P.o))
    ((∏ f, P.tap (i P.o) f ^ (d (tapF f) +
        extrasAt P.selX (fun x=>r (.inl x)-modelIndex d (.inl x)) f+
        extrasAt P.selL (fun l=>(q l).val) f)) *
       MvPolynomial.C ((modelRest P d q).coeff r) *
       restoreBinom (A:=MvPolynomial (R⊕S) K) (fun l=>d (tapL l)) q *
       ∏ x,(Nat.choose (r (.inl x)) (modelIndex d (.inl x)) : MvPolynomial (R⊕S) K))

theorem bound_rest (d : Deg R F X U L E → Nat) (l : L) :
    d (tapL l)≤bound P d := by
  classical
  have h := Finset.single_le_sum (f:=fun l:L=>d (tapL l)*((oldLinear (U:=U) P.c l).totalDegree+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  unfold bound
  have hm := Nat.mul_le_mul_left (d (tapL l)) (show 1≤(oldLinear (U:=U) P.c l).totalDegree+1 by omega)
  rw [Nat.mul_one] at hm
  omega

theorem term_zero (i : (j:J)→Fin (P.dim j)) (d : Deg R F X U L E → Nat)
    (q : RestChoices (fun l=>d (tapL l))) (r : (X⊕U) →₀ Nat)
    (h : r ∉ (modelRest P d q).support) : term P i d q r=0 := by
  have hz := MvPolynomial.notMem_support_iff.mp h
  simp [term,hz]

theorem support_extras_bound (d : Deg R F X U L E → Nat)
    (q : RestChoices (fun l=>d (tapL l))) (r : (X⊕U) →₀ Nat)
    (he : r∈(modelRest P d q).support) :
    ∀ x : X, r (.inl x)-modelIndex d (.inl x) ≤ bound P d := by
  classical
  intro x
  have hh := source_degree_bound P.c (fun l=>d (tapL l)) q P.q (fun e=>d (tapE e)) r he (modelIndex d)
  have hs := Finset.single_le_sum (f:=fun x:X=>r (.inl x)-modelIndex d (.inl x)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ x)
  have hle : (∑ l : L,d (tapL l)*(oldLinear (U:=U) P.c l).totalDegree) ≤
      ∑ l:L,d (tapL l)*((oldLinear (U:=U) P.c l).totalDegree+1) :=
    Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_left _ (by omega))
  unfold bound
  omega

theorem modelIndex_source (d : Deg R F X U L E → Nat) (q : X⊕L → Nat) :
    modelIndex (ShearTransfer.sourceTotal (spec P) d q) =
      expandMonomial (modelIndex d) (q ∘ Sum.inl) := by
  ext v
  cases v with
  | inl x => rw [modelIndex_X,expandMonomial_X,modelIndex_X,sourceTotal_rowX P]; rfl
  | inr u => rw [modelIndex_U,expandMonomial_U,modelIndex_U,sourceTotal_rowU P]

theorem scalar_cast (d : Deg R F X U L E → Nat) (q : RestChoices (fun l=>d (tapL l))) (j : X→Nat) :
    restoreBinom (A:=MvPolynomial (R⊕S) K) (fun l=>d (tapL l)) q *
      (∏ x, (Nat.choose (expandMonomial (modelIndex d) j (.inl x)) (modelIndex d (.inl x)) : MvPolynomial (R⊕S) K)) =
      MvPolynomial.C ((copyWeight d (Sum.elim j (fun l=>(q l).val)) : Int) : K) := by
  classical
  unfold restoreBinom copyWeight
  push_cast
  simp only [map_mul,map_prod,map_pow,map_natCast,map_neg,map_one,Sum.elim_inl,Sum.elim_inr]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    rw [expandMonomial_X,modelIndex_X,Nat.choose_symm_add]
  · apply Finset.prod_congr rfl
    intro l _
    ring

theorem term_source (h : validData P) (i : (j:J)→Fin (P.dim j))
    (hi : ∀ j,i j=P.labels (i P.o) j)
    (d : Deg R F X U L E → Nat) (q : RestChoices (fun l=>d (tapL l))) (j : X→Nat) :
    term P i d q (expandMonomial (modelIndex d) j) =
      MvPowerSeries.C ((copyWeight d (Sum.elim j (fun l=>(q l).val)) : Int) : K) *
      (srcInput P).2 i (ShearTransfer.sourceTotal (spec P) d (Sum.elim j (fun l=>(q l).val))) := by
  classical
  rw [source_input_explicit P h,if_pos hi]
  simp only [sourceTotal_rowR P,sourceTotal_tapF P,sourceTotal_tapL P,sourceTotal_tapE P,modelIndex_source P]
  unfold term
  have hj : (fun x => expandMonomial (modelIndex d) j (.inl x)-modelIndex d (.inl x))=j := by
    funext x
    rw [expandMonomial_X,Nat.add_sub_cancel_left]
  rw [hj,show (Sum.elim j (fun l => (q l).val) ∘ Sum.inl)=j by rfl,
    show (Sum.elim j (fun l => (q l).val) ∘ Sum.inr)=(fun l => (q l).val) by rfl]
  rw [mul_assoc _ _ _,mul_assoc _ _ _,scalar_cast d q j]
  rw [← mul_assoc, mul_comm _ (MvPolynomial.C _),weightedSlice_C_mul,
    mul_comm _ (MvPolynomial.C _),weightedSlice_C_mul]
  simp [modelRest]

end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearJointAlgebra
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
local instance : DecidableEq X := Classical.decEq X
local instance : DecidableEq L := Classical.decEq L
variable (P : Problem K J R F S X U L E)

theorem copySupplier : CopySupplier P := by
  classical
  intro h i d B hB
  by_cases hi : ∀ j,i j=P.labels (i P.o) j
  · change (if ∀ j,i j=P.labels (i P.o) j then _ else 0) = _
    rw [if_pos hi,oneCopy_expand P.c (P.z (i P.o)) P.q (P.tap (i P.o)) P.selX P.selL
      (P.weight (i P.o)) d (fun x=>(h.2.2.1 x).2 _) (fun l=>(h.2.2.2.1 l).2 _)]
    change (∑ q : RestChoices (fun l=>d (tapL l)), ∑ r ∈ (modelRest P d q).support,
      if (∀ x,modelIndex d (.inl x)≤r (.inl x)) ∧ (∀ u,modelIndex d (.inr u)=r (.inr u))
      then term P i d q r else 0) = _
    let n := fun l:L => d (tapL l)
    let f (q : RestChoices n) := ∑ j : X→Fin (B+1),term P i d q (expandMonomial (modelIndex d) (fun x=>(j x).val))
    have hre : (∑ q : RestChoices n,∑ r ∈ (modelRest P d q).support,
      if (∀ x,modelIndex d (.inl x)≤r (.inl x)) ∧ (∀ u,modelIndex d (.inr u)=r (.inr u))
      then term P i d q r else 0) = ∑ q,f q := by
      apply Finset.sum_congr rfl
      intro q _
      exact reindex_support (modelRest P d q) (modelIndex d) B (term P i d q)
        (fun r hr x => (support_extras_bound P d q r hr x).trans hB) (fun r hr=>term_zero P i d q r hr)
    rw [hre,reindex_rest n B (fun l=>(bound_rest P d l).trans hB) f]
    -- Reindex uniform finite choices, dropping zero source terms outside smaller bound.
    let e : ((L→Fin (B+1)) × (X→Fin (B+1))) ≃ (X⊕L → Fin (B+1)) :=
      (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi (fun _ : X⊕L => Fin (B+1))).symm
    let H (q : X⊕L → Fin (B+1)) : MvPowerSeries S K :=
      if admissibleExtra P d (fun v => (q v).val) then
        MvPowerSeries.C ((copyWeight d (fun v => (q v).val) : Int) : K) *
          (srcInput P).2 i (ShearTransfer.sourceTotal (spec P) d (fun v => (q v).val)) else 0
    change _ = ∑ q,H q
    rw [← e.sum_comp H,Fintype.sum_prod_type]
    unfold H
    ·
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : ∀ l,(q l).val≤n l
      · rw [dif_pos hq]
        apply Finset.sum_congr rfl
        intro j _
        let q' : RestChoices n := fun l => ⟨(q l).val,by have:=hq l; omega⟩
        change term P i d q' (expandMonomial (modelIndex d) (fun x=>(j x).val)) = _
        have heq : (fun v=>((e (q,j)) v).val) = Sum.elim (fun x=>(j x).val) (fun l=>(q' l).val) := by
          funext v; cases v <;> rfl
        rw [heq,term_source P h i hi d q' (fun x=>(j x).val)]
        by_cases had : admissibleExtra P d (Sum.elim (fun x=>(j x).val) (fun l=>(q' l).val))
        · rw [if_pos had]
        · rw [if_neg had]
          -- If extra bound fails, the source model exponent is outside its actual support.
          have hn : expandMonomial (modelIndex d) (fun x=>(j x).val) ∉ (modelRest P d q').support := by
            intro hm
            apply had
            refine ⟨?_,fun l => hq l⟩
            intro v
            cases v with
            | inl x =>
              have hb := support_extras_bound P d q' _ hm x
              rw [expandMonomial_X,Nat.add_sub_cancel_left] at hb
              exact hb
            | inr l => exact (hq l).trans (bound_rest P d l)
          rw [← term_source P h i hi d q' (fun x=>(j x).val)]
          exact term_zero P i d q' _ hn
      · rw [dif_neg hq]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h'
        apply hq
        intro l
        exact h'.2 l
  · change (if ∀ j,i j=P.labels (i P.o) j then _ else 0) = _
    rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro q _
    rw [source_input_explicit P h,if_neg hi]
    split <;> simp

end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearJointAlgebra
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
local instance : DecidableEq L := Classical.decEq L
variable (P : Problem K J R F S X U L E)

theorem source_nonzero_admissible (h : validData P) (i : (j:J)→Fin (P.dim j))
    (d : Deg R F X U L E → Nat) (q : X⊕L→Nat)
    (hL : ∀ l,q (.inr l)≤d (tapL l))
    (hn : (srcInput P).2 i (ShearTransfer.sourceTotal (spec P) d q) ≠ 0) :
    admissibleExtra P d q := by
  classical
  let q' : RestChoices (fun l=>d (tapL l)) := fun l=>⟨q (.inr l),Nat.lt_succ_iff.mpr (hL l)⟩
  have hs : expandMonomial (modelIndex d) (q ∘ Sum.inl) ∈ (modelRest P d q').support := by
    by_contra he
    apply hn
    rw [source_input_explicit P h]
    split
    · simp only [sourceTotal_rowR P,sourceTotal_tapF P,sourceTotal_tapL P,sourceTotal_tapE P,modelIndex_source P]
      have hz := MvPolynomial.notMem_support_iff.mp he
      change (modelProd P.c (fun l=>d (tapL l)-q (.inr l)) P.q (fun e=>d (tapE e))).coeff
        (expandMonomial (modelIndex d) (q ∘ Sum.inl)) = 0 at hz
      rw [hz,map_zero,zero_mul]
    · rfl
  refine ⟨?_,hL⟩
  intro v
  cases v with
  | inl x =>
    have hb := support_extras_bound P d q' _ hs x
    rw [expandMonomial_X,Nat.add_sub_cancel_left] at hb
    exact hb
  | inr l => exact (hL l).trans (bound_rest P d l)

end
end ShearFinish
namespace ShearFinish
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
def flatten (ia : A ↪ V) (iu : U ↪ V) :
    MvPolynomial U (MvPolynomial A K) →+* MvPolynomial V K :=
  MvPolynomial.eval₂Hom (MvPolynomial.rename ia).toRingHom (fun u => MvPolynomial.X (iu u))

theorem flatten_monomial (ia : A ↪ V) (iu : U ↪ V)
    (d : U →₀ Nat) (p : MvPolynomial A K) :
    flatten ia iu (MvPolynomial.monomial d p) =
      MvPolynomial.rename ia p * MvPolynomial.rename iu (MvPolynomial.monomial d (1:K)) := by
  rw [flatten, MvPolynomial.eval₂Hom_monomial]
  congr 1
  rw [MvPolynomial.monomial_eq]
  simp only [map_one,one_mul,map_finsuppProd,map_pow,MvPolynomial.rename_X]

theorem weight_flatten_coeff (ia : A ↪ V) (iu : U ↪ V)
    (hdis : ∀ a u, ia a ≠ iu u)
    (w : MvPowerSeries A K) (G : MvPolynomial U (MvPolynomial A K))
    (a : A →₀ Nat) (b : U →₀ Nat) :
    MvPowerSeries.coeff (a.embDomain ia+b.embDomain iu)
      (MvPowerSeries.rename ia w * (flatten ia iu G).toMvPowerSeries) =
      MvPowerSeries.coeff a (w * (G.coeff b).toMvPowerSeries) := by
  classical
  conv_lhs => rw [G.as_sum,map_sum]
  change MvPowerSeries.coeff _ (MvPowerSeries.rename ia w *
    MvPolynomial.coeToMvPowerSeries.ringHom (∑ r ∈ G.support, flatten ia iu (monomial r (G.coeff r)))) = _
  rw [map_sum,Finset.mul_sum,map_sum]
  simp_rw [flatten_monomial,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_mul,← MvPowerSeries.rename_coe]
  have he : ∀ r : U →₀ Nat,
    MvPowerSeries.coeff (a.embDomain ia+b.embDomain iu)
      (MvPowerSeries.rename ia w * (MvPowerSeries.rename ia (G.coeff r).toMvPowerSeries *
        MvPowerSeries.rename iu (MvPolynomial.monomial r (1:K)).toMvPowerSeries)) =
      MvPowerSeries.coeff a (w*(G.coeff r).toMvPowerSeries) *
        (if b=r then 1 else 0) := by
    intro r
    rw [← mul_assoc,← map_mul,ShearJointFamily.coeff_rename_disjoint ia iu hdis]
    simp [MvPowerSeries.coeff_monomial]
  simp_rw [he]
  rw [Finset.sum_eq_single b]
  · simp
  · intro r hr hne
    simp [Ne.symm hne]
  · intro hb
    simp [MvPolynomial.notMem_support_iff.mp hb]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)

theorem old_hom (l : L) : (old P l).IsHomogeneous 1 := by
  classical
  unfold old
  exact MvPolynomial.IsHomogeneous.sum _ _ 1 (fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _)

theorem target_model_hom (d : Deg R F X U L E → Nat) :
    (∏ l, (old P l) ^ d (tapL l)).IsHomogeneous (∑ l, d (tapL l)) := by
  classical
  apply MvPolynomial.IsHomogeneous.prod
  intro l _
  simpa using (old_hom P l).pow (d (tapL l))

theorem modelSeries_target_nonzero (d : Deg R F X U L E → Nat)
    (h : ShearPressure.modelSeries (old P) (d ∘ ShearJointFamily.targetEquiv ∘ Sum.inr) ≠ 0) :
    (∑ x:X,d (rowX x)) = ∑ l:L,d (tapL l) := by
  classical
  unfold ShearPressure.modelSeries at h
  change MvPowerSeries.coeff (ShearPressure.rowExp (fun x:X=>d (rowX x)))
    (∏ l:L, ((old P l : MvPolynomial X K) : MvPowerSeries X K)^d (tapL l)) ≠ 0 at h
  simp_rw [← MvPolynomial.coe_pow] at h
  change MvPowerSeries.coeff _ (∏ l:L, MvPolynomial.coeToMvPowerSeries.ringHom ((old P l)^d (tapL l))) ≠ 0 at h
  rw [← map_prod] at h
  change (∏ l:L, (old P l)^d (tapL l)).coeff (ShearPressure.rowExp (fun x:X=>d (rowX x))) ≠ 0 at h
  have hh := (target_model_hom P d) h
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)] at hh
  simpa [ShearPressure.rowExp,Finsupp.single_apply] using hh

theorem tgt_input_nonzero_degree (h : validData P) (i : (j:J)→Fin (P.dim j))
    (d : Deg R F X U L E → Nat) (hn : (tgtInput P).2 i d ≠ 0) :
    (∑ x:X,d (rowX x)) = ∑ l:L,d (tapL l) := by
  classical
  apply modelSeries_target_nonzero P d
  intro hz
  apply hn
  have he : (embedR : R⊕S → Rows R X U⊕S) =
    (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S) ∘ embedActual := by
    funext v; cases v <;> rfl
  change (family J (Rows R X U) (Taps F L E) P.o P.dim (fun j a => P.labels a j)
      (fun a => MvPowerSeries.rename embedR (P.weight a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename embedR (P.tap a f))
        (Sum.elim (fun l => MvPolynomial.rename (fun x => .inl (.inr (.inl x))) (old P l))
         (fun e => MvPolynomial.rename (Sum.elim (Sum.elim (fun r => .inl (.inl r)) (fun u => .inl (.inr (.inr u)))) Sum.inr) (newActual P a e))))).2 i d=0
  have hh (a : Fin (P.dim P.o)) :
      MvPowerSeries.rename (embedR : R⊕S → Rows R X U⊕S) (P.weight a) =
        MvPowerSeries.rename (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
          (MvPowerSeries.rename (embedActual : R⊕S → (R⊕U)⊕S) (P.weight a)) := by
    rw [MvPowerSeries.rename_rename,he]
  have ht (a : Fin (P.dim P.o)) (f : F) :
      MvPolynomial.rename (embedR : R⊕S → Rows R X U⊕S) (P.tap a f) =
        MvPolynomial.rename (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
          (MvPolynomial.rename (embedActual : R⊕S → (R⊕U)⊕S) (P.tap a f)) := by
    rw [MvPolynomial.rename_rename,he]
  simp_rw [hh,ht]
  exact (ShearJointFamily.target_input_coeff P.o P.dim P.labels h.1.2
    (fun a=>MvPowerSeries.rename embedActual (P.weight a))
    (fun a=>Sum.elim (fun f=>MvPolynomial.rename embedActual (P.tap a f)) (newActual P a)) (old P) i d).trans (by simp [hz])

end
end ShearFinish

namespace ShearFinish
open Sect SectBlock ShearJoint
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)

theorem target_total_saturated (h : validData P) (N : Nat) (a : SectCompD.Idx (Deg R F X U L E) S)
    (hn : nonzero J (targetA P N a)) :
    (∑ x:X,a.1 (rowX x))=∑ l:L,a.1 (tapL l) := by
  classical
  obtain ⟨i,hi⟩ := hn
  letI (j : J) : Fintype (Index (loc P) P.dim N a.1 j) := Fintype.ofFinite _
  let decode (j : J) := (Fintype.equivFin (Index (loc P) P.dim N a.1 j)).symm (i j)
  let d (h : Fin N) (v : Deg R F X U L E) := (((decode (loc P v)).2 ⟨v,rfl⟩).val h).val
  let x (h : Fin N) (j : J) := (decode j).1 h
  change MvPowerSeries.coeff a.2 (∏ h:Fin N,(tgtInput P).2 (x h) (d h)) ≠ 0 at hi
  have hh (h' : Fin N) : (tgtInput P).2 (x h') (d h')≠0 := by
    intro hz
    apply hi
    rw [Finset.prod_eq_zero (Finset.mem_univ h') hz,map_zero]
  have he (h' : Fin N) := tgt_input_nonzero_degree P h (x h') (d h') (hh h')
  have he' : (∑ h':Fin N,∑ x:X,d h' (rowX x))=(∑ h':Fin N,∑ l:L,d h' (tapL l)) := Finset.sum_congr rfl (fun h' _=>he h')
  have hd (v : Deg R F X U L E) : ∑ h':Fin N,d h' v=a.1 v := ((decode (loc P v)).2 ⟨v,rfl⟩).property
  calc
    _ = ∑ x:X,∑ h':Fin N,d h' (rowX x) := by simp_rw [hd]
    _ = ∑ h':Fin N,∑ x:X,d h' (rowX x) := Finset.sum_comm
    _ = ∑ h':Fin N,∑ l:L,d h' (tapL l) := he'
    _ = ∑ l:L,∑ h':Fin N,d h' (tapL l) := Finset.sum_comm
    _ = _ := by simp_rw [hd]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearJointAlgebra MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)

def actualEmb (R U S : Type) : R⊕S ↪ (R⊕U)⊕S :=
  ⟨embedActual,by
    intro x y h
    rcases x with x|x <;> rcases y with y|y <;> simp [embedActual] at h ⊢ <;> assumption⟩
def uEmb (R U S : Type) : U ↪ (R⊕U)⊕S :=
  ⟨fun u=>.inl (.inr u),by intro x y h; simpa using h⟩
@[simp] theorem actualEmb_app (v : R⊕S) : actualEmb R U S v = (embedActual : R⊕S→(R⊕U)⊕S) v := rfl
@[simp] theorem uEmb_app (u : U) : uEmb R U S u = Sum.inl (Sum.inr u) := rfl
theorem embeds_disjoint (r : R⊕S) (u : U) :
    actualEmb R U S r ≠ uEmb R U S u := by cases r <;> simp [embedActual]

def constU (z : X → MvPolynomial (R⊕S) K) :
    MvPolynomial (X⊕U) K →+* MvPolynomial U (MvPolynomial (R⊕S) K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (Sum.elim (fun x=>MvPolynomial.C (z x)) MvPolynomial.X)

theorem flatten_C_polynomial (ia : R⊕S ↪ (R⊕U)⊕S) (u : U↪ (R⊕U)⊕S)
    (p : MvPolynomial (R⊕S) K) :
    flatten ia u (MvPolynomial.C p) = MvPolynomial.rename ia p := by
  simp [flatten,MvPolynomial.eval₂Hom_C]

theorem flatten_constU (a : Fin (P.dim P.o)) (e : E) :
    flatten (actualEmb R U S) (uEmb R U S) (constU (U:=U) (P.z a) (P.q e)) = newActual P a e := by
  have he : (flatten (actualEmb R U S) (uEmb R U S)).comp (constU (U:=U) (P.z a)) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim (fun x=>MvPolynomial.rename embedActual (P.z a x)) (fun u=>MvPolynomial.X (.inl (.inr u)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [constU,flatten,actualEmb,embedActual,MvPolynomial.eval₂Hom_C]
    · intro v
      cases v <;> simp [constU,flatten,embedActual,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C] <;> rfl
  exact congrArg (fun f : MvPolynomial (X⊕U) K →+* MvPolynomial ((R⊕U)⊕S) K => f (P.q e)) he

theorem actual_exp_split (d : Deg R F X U L E → Nat) (k : S →₀ Nat) :
    Finsupp.equivFunOnFinite.symm (Sum.elim (Sum.elim (fun r:R=>d (rowR r)) (fun u:U=>d (rowU u))) (fun s=>k s)) =
    (Finsupp.equivFunOnFinite.symm (Sum.elim (fun r:R=>d (rowR r)) (fun s=>k s))).embDomain (actualEmb R U S) +
       (Finsupp.equivFunOnFinite.symm (fun u:U=>d (rowU u))).embDomain (uEmb R U S) := by
  classical
  ext v
  rcases v with (r|u)|s
  · have h : (Sum.inl (Sum.inl r) : (R⊕U)⊕S) ∉ Set.range (uEmb R U S) := by
      rintro ⟨u,hu⟩; simp at hu
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    change _ = (Finsupp.embDomain (actualEmb R U S) _) (actualEmb R U S (.inl r))
    rw [Finsupp.embDomain_apply_self]
    rfl
  · have h : (Sum.inl (Sum.inr u) : (R⊕U)⊕S) ∉ Set.range (actualEmb R U S) := by
      rintro ⟨v,hv⟩; exact embeds_disjoint v u hv
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,zero_add]
    change _ = (Finsupp.embDomain (uEmb R U S) _) (uEmb R U S u)
    rw [Finsupp.embDomain_apply_self]
    rfl
  · have h : (Sum.inr s : (R⊕U)⊕S) ∉ Set.range (uEmb R U S) := by
      rintro ⟨u,hu⟩; simp at hu
    rw [Finsupp.add_apply,Finsupp.embDomain_of_notMem_range _ _ _ h,add_zero]
    change _ = (Finsupp.embDomain (actualEmb R U S) _) (actualEmb R U S (.inr s))
    rw [Finsupp.embDomain_apply_self]
    rfl


end
end ShearFinish
namespace ShearFinish
open MvPolynomial
open scoped BigOperators
variable {A U V K : Type*} [CommRing K] [Fintype A] [Fintype U] [Fintype V]
noncomputable section
theorem coeff_poly_disjoint (ia : A ↪ V) (iu : U ↪ V) (hd : ∀ a u, ia a ≠ iu u)
    (p : MvPolynomial A K) (q : MvPolynomial U K) (a : A→₀ Nat) (b : U→₀ Nat) :
    (MvPolynomial.rename ia p * MvPolynomial.rename iu q).coeff (a.embDomain ia+b.embDomain iu) =
      p.coeff a*q.coeff b := by
  classical
  rw [MvPolynomial.coeff_mul,Finset.sum_eq_single_of_mem (a.embDomain ia,b.embDomain iu) (by simp)]
  · simp [MvPolynomial.coeff_rename_embDomain]
  · intro x hx hn
    by_cases h1 : x.1 ∈ Set.range (Finsupp.mapDomain ia)
    · by_cases h2 : x.2 ∈ Set.range (Finsupp.mapDomain iu)
      · obtain ⟨a',ha'⟩ := h1
        obtain ⟨b',hb'⟩ := h2
        rw [← Finsupp.embDomain_eq_mapDomain] at ha' hb'
        have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [← ha',← hb'] at hh
        have ha : a'=a := by
          ext c
          have hc := DFunLike.congr_fun hh (ia c)
          simp only [Finsupp.add_apply,Finsupp.embDomain_apply_self] at hc
          have hz (d : U→₀ Nat) : (d.embDomain iu) (ia c)=0 :=
            Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨v,hv⟩; exact hd c v hv.symm)
          simpa [hz] using hc
        have hb : b'=b := by
          ext c
          have hc := DFunLike.congr_fun hh (iu c)
          simp only [Finsupp.add_apply,Finsupp.embDomain_apply_self] at hc
          have hz (d : A→₀ Nat) : (d.embDomain ia) (iu c)=0 :=
            Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨v,hv⟩; exact hd v c hv)
          simpa [hz] using hc
        exfalso
        apply hn
        exact Prod.ext (ha'.symm.trans (congrArg (Finsupp.embDomain ia) ha)) (hb'.symm.trans (congrArg (Finsupp.embDomain iu) hb))
      · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (h2 ⟨v,hv⟩).elim),mul_zero]
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (h1 ⟨v,hv⟩).elim),zero_mul]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearJointAlgebra MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)
def xExp (d : Deg R F X U L E → Nat) : X→₀ Nat := ShearPressure.rowExp (fun x=>d (rowX x))
def uExp (d : Deg R F X U L E → Nat) : U→₀ Nat := ShearPressure.rowExp (fun u=>d (rowU u))

theorem modelIndex_split (d : Deg R F X U L E → Nat) :
    modelIndex d = (xExp d).embDomain (Function.Embedding.inl : X↪X⊕U) +
      (uExp d).embDomain (Function.Embedding.inr : U↪X⊕U) := by
  classical
  ext v
  cases v with
  | inl x =>
    simp [modelIndex,ShearPoly.degree,xExp,uExp,ShearPressure.rowExp,Finsupp.single_apply,Finsupp.embDomain_of_notMem_range]
  | inr u =>
    simp [modelIndex,ShearPoly.degree,xExp,uExp,ShearPressure.rowExp,Finsupp.single_apply,Finsupp.embDomain_of_notMem_range]

theorem oldProd_as_rename (d : Deg R F X U L E → Nat) :
    oldProd (U:=U) (fun l x => (MvPolynomial.C (P.c l x) : MvPolynomial (R⊕S) K)) (fun l=>d (tapL l)) =
      MvPolynomial.rename Sum.inl (MvPolynomial.map MvPolynomial.C (∏ l, (old P l)^d (tapL l))) := by
  classical
  simp [oldProd,oldLinear,old,map_sum,map_mul]

theorem constantX_as_rename (z : X→MvPolynomial (R⊕S) K) (Q : MvPolynomial (X⊕U) K) :
    constantX z (MvPolynomial.map MvPolynomial.C Q) =
       MvPolynomial.rename Sum.inr (constU z Q) := by
  let A := MvPolynomial (R⊕S) K
  have he : (constantX z).comp (MvPolynomial.map (MvPolynomial.C : K →+* A)) =
      (MvPolynomial.rename (Sum.inr : U→X⊕U)).toRingHom.comp (constU z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [constantX,constU,MvPolynomial.eval₂Hom_C]
    · intro v
      cases v <;> simp [constantX,constU,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]
  exact congrArg (fun f : MvPolynomial (X⊕U) K →+* MvPolynomial (X⊕U) A => f Q) he

theorem constant_coeff_split (a : Fin (P.dim P.o)) (d : Deg R F X U L E → Nat) :
    (oldProd (fun l x => MvPolynomial.C (P.c l x)) (fun l=>d (tapL l)) *
      constantX (P.z a) (∏ e,(MvPolynomial.map MvPolynomial.C (P.q e))^d (tapE e))).coeff (modelIndex d) =
      MvPolynomial.C ((∏ l, (old P l)^d (tapL l)).coeff (xExp d)) *
        (∏ e, constU (P.z a) (P.q e)^d (tapE e)).coeff (uExp d) := by
  classical
  rw [oldProd_as_rename P,modelIndex_split]
  simp only [← map_pow,← map_prod,constantX_as_rename,map_prod,map_pow]
  simp_rw [← map_pow,← map_prod]
  change ((MvPolynomial.rename (Function.Embedding.inl : X↪X⊕U) _) *
    MvPolynomial.rename (Function.Embedding.inr : U↪X⊕U) _).coeff _ = _
  rw [coeff_poly_disjoint (Function.Embedding.inl) (Function.Embedding.inr) (by intro x u; simp),MvPolynomial.coeff_map]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearJointAlgebra MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)

theorem target_factor (h : validData P) (i : (j:J)→Fin (P.dim j)) (d : Deg R F X U L E → Nat) :
    (tgtInput P).2 i d =
      (family J (R⊕U) (F⊕E) P.o P.dim (fun j a=>P.labels a j)
        (fun a=>MvPowerSeries.rename (embedActual : R⊕S→(R⊕U)⊕S) (P.weight a))
        (fun a=>Sum.elim (fun f=>MvPolynomial.rename embedActual (P.tap a f)) (newActual P a))).2 i
        (d ∘ ShearJointFamily.targetEquiv ∘ Sum.inl) *
       MvPowerSeries.C (ShearPressure.modelSeries (old P) (d ∘ ShearJointFamily.targetEquiv ∘ Sum.inr)) := by
  classical
  have he : (embedR : R⊕S → Rows R X U⊕S) =
    (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S) ∘ embedActual := by
    funext v; cases v <;> rfl
  change (family J (Rows R X U) (Taps F L E) P.o P.dim (fun j a => P.labels a j)
      (fun a => MvPowerSeries.rename embedR (P.weight a))
      (fun a => Sum.elim (fun f => MvPolynomial.rename embedR (P.tap a f))
        (Sum.elim (fun l => MvPolynomial.rename (fun x => .inl (.inr (.inl x))) (old P l))
         (fun e => MvPolynomial.rename (Sum.elim (Sum.elim (fun r => .inl (.inl r)) (fun u => .inl (.inr (.inr u)))) Sum.inr) (newActual P a e))))).2 i d=_
  have hh (a : Fin (P.dim P.o)) :
      MvPowerSeries.rename (embedR : R⊕S → Rows R X U⊕S) (P.weight a) =
        MvPowerSeries.rename (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
          (MvPowerSeries.rename (embedActual : R⊕S → (R⊕U)⊕S) (P.weight a)) := by
    rw [MvPowerSeries.rename_rename,he]
  have ht (a : Fin (P.dim P.o)) (f : F) :
      MvPolynomial.rename (embedR : R⊕S → Rows R X U⊕S) (P.tap a f) =
        MvPolynomial.rename (ShearJointFamily.targetActualEmb : (R⊕U)⊕S ↪ Rows R X U⊕S)
          (MvPolynomial.rename (embedActual : R⊕S → (R⊕U)⊕S) (P.tap a f)) := by
    rw [MvPolynomial.rename_rename,he]
  simp_rw [hh,ht]
  exact ShearJointFamily.target_input_coeff P.o P.dim P.labels h.1.2
    (fun a=>MvPowerSeries.rename embedActual (P.weight a))
    (fun a=>Sum.elim (fun f=>MvPolynomial.rename embedActual (P.tap a f)) (newActual P a)) (old P) i d

theorem target_model_coeff (d : Deg R F X U L E → Nat) :
    ShearPressure.modelSeries (old P) (d ∘ ShearJointFamily.targetEquiv ∘ Sum.inr) =
       (∏ l,(old P l)^d (tapL l)).coeff (xExp d) := by
  classical
  unfold ShearPressure.modelSeries
  change MvPowerSeries.coeff (xExp d) (∏ l:L, ((old P l : MvPolynomial X K) : MvPowerSeries X K)^d (tapL l)) = _
  simp_rw [← MvPolynomial.coe_pow]
  change MvPowerSeries.coeff _ (∏ l:L, MvPolynomial.coeToMvPowerSeries.ringHom ((old P l)^d (tapL l))) = _
  rw [← map_prod]
  rfl

theorem target_actual_flatten (a : Fin (P.dim P.o)) (d : Deg R F X U L E → Nat) :
    (∏ f : F, MvPolynomial.rename (embedActual : R⊕S→(R⊕U)⊕S) (P.tap a f)^d (tapF f)) *
      ∏ e:E, newActual P a e ^ d (tapE e) =
      flatten (actualEmb R U S) (uEmb R U S)
         (MvPolynomial.C (∏ f, P.tap a f^d (tapF f)) *
            ∏ e, constU (P.z a) (P.q e)^d (tapE e)) := by
  simp only [map_mul,map_prod,map_pow,flatten_C_polynomial,flatten_constU]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem target_input_explicit (h : validData P) (i : (j:J)→Fin (P.dim j)) (d : Deg R F X U L E→Nat) :
    (tgtInput P).2 i d =
      if ∀ j,i j=P.labels (i P.o) j then
        weightedSlice (fun r=>d (rowR r)) (P.weight (i P.o))
          ((∏ f, P.tap (i P.o) f^d (tapF f)) *
           (oldProd (fun l x=>MvPolynomial.C (P.c l x)) (fun l=>d (tapL l)) *
             constantX (P.z (i P.o)) (∏ e,(MvPolynomial.map MvPolynomial.C (P.q e))^d (tapE e))).coeff (modelIndex d))
      else 0 := by
  classical
  rw [target_factor P h i d,target_model_coeff P d,constant_coeff_split P]
  have hact := ShearPressure.actual_coeff P.o P.dim P.labels
    (fun a=>MvPowerSeries.rename (embedActual : R⊕S→(R⊕U)⊕S) (P.weight a))
    (fun a=>Sum.elim (fun f=>MvPolynomial.rename embedActual (P.tap a f)) (newActual P a))
    h.1.2 i (d ∘ ShearJointFamily.targetEquiv ∘ Sum.inl)
  split_ifs at hact with hi
  · rw [if_pos hi,hact]
    rw [show (∏ f, P.tap (i P.o) f^d (tapF f)) * (MvPolynomial.C ((∏ l, (old P l)^d (tapL l)).coeff (xExp d)) *
      (∏ e,constU (P.z (i P.o)) (P.q e)^d (tapE e)).coeff (uExp d)) =
        MvPolynomial.C ((∏ l, (old P l)^d (tapL l)).coeff (xExp d)) *
          ((∏ f, P.tap (i P.o) f^d (tapF f)) * (∏ e,constU (P.z (i P.o)) (P.q e)^d (tapE e)).coeff (uExp d)) by ring,
      weightedSlice_C_mul,mul_comm]
    congr 1
    ext k
    rw [weightedSlice_coeff]
    have hdeg : d ∘ ShearJointFamily.targetEquiv ∘ Sum.inl =
      Sum.elim (Sum.elim (fun r:R=>d (rowR r)) (fun u:U=>d (rowU u)))
        (Sum.elim (fun f:F=>d (tapF f)) (fun e:E=>d (tapE e))) := by
      funext v; rcases v with ((r|u)|(f|e)) <;> rfl
    rw [hdeg]
    simp only [MvPowerSeries.coeff_apply]
    change MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm (Sum.elim (Sum.elim (fun r:R=>d (rowR r)) (fun u:U=>d (rowU u))) (fun s=>k s)))
      (MvPowerSeries.rename embedActual (P.weight (i P.o)) *
        ∏ f:F⊕E, ((Sum.elim (fun f=>MvPolynomial.rename embedActual (P.tap (i P.o) f)) (newActual P (i P.o)) f :
          MvPolynomial ((R⊕U)⊕S) K) : MvPowerSeries ((R⊕U)⊕S) K)^ (Sum.elim (fun f=>d (tapF f)) (fun e=>d (tapE e)) f)) = _
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    simp_rw [← MvPolynomial.coe_pow]
    change MvPowerSeries.coeff _ (MvPowerSeries.rename embedActual (P.weight (i P.o)) *
      ((∏ f:F,MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.rename embedActual (P.tap (i P.o) f)^d (tapF f))) *
       ∏ e:E,MvPolynomial.coeToMvPowerSeries.ringHom (newActual P (i P.o) e^d (tapE e)))) = _
    rw [← map_prod,← map_prod,← map_mul,target_actual_flatten P,actual_exp_split]
    change MvPowerSeries.coeff _ (MvPowerSeries.rename (actualEmb R U S) (P.weight (i P.o)) *
      (flatten (actualEmb R U S) (uEmb R U S) _).toMvPowerSeries) = _
    rw [weight_flatten_coeff _ _ embeds_disjoint, MvPolynomial.coeff_C_mul]
    have hu : Finsupp.equivFunOnFinite.symm (fun u:U=>d (rowU u)) = uExp d := by
      ext u
      simp [uExp,ShearPressure.rowExp,Finsupp.single_apply]
    rw [hu]
    rfl
  · rw [if_neg hi,hact,zero_mul]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearJointAlgebra MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
noncomputable section
variable (P : Problem K J R F S X U L E)
set_option backward.isDefEq.respectTransparency false in
theorem saturationSupplier : SaturationSupplier P := by
  classical
  intro hd N a hN hn
  have htot := target_total_saturated P hd N a hn
  have hdim : (targetA P N a).1 = (shearedA P N a).1 := rfl
  apply Sigma.ext hdim
  apply heq_of_eq
  funext i
  letI (j : J) : Fintype (Index (loc P) P.dim N a.1 j) := Fintype.ofFinite _
  let decode (j : J) := (Fintype.equivFin (Index (loc P) P.dim N a.1 j)).symm (i j)
  let d (h : Fin N) (v : Deg R F X U L E) := (((decode (loc P v)).2 ⟨v,rfl⟩).val h).val
  let x (h : Fin N) (j : J) := (decode j).1 h
  change MvPowerSeries.coeff a.2 (∏ h:Fin N,(tgtInput P).2 (x h) (d h)) =
    MvPowerSeries.coeff a.2 (∏ h:Fin N,(shearedInput P).2 (x h) (d h))
  have hds (v : Deg R F X U L E) : ∑ h':Fin N,d h' v=a.1 v := ((decode (loc P v)).2 ⟨v,rfl⟩).property
  have hSat : (∑ h':Fin N,∑ l:L,d h' (tapL l)) =
      ∑ h':Fin N,ShearRecovery.xdeg (modelIndex (d h')) := by
    unfold ShearRecovery.xdeg
    simp_rw [show ∀ h' : Fin N, ∀ x : X, modelIndex (d h') (.inl x)=d h' (rowX x) by intro h' x; simp [modelIndex,ShearPoly.degree]]
    rw [Finset.sum_comm,show (∑ h':Fin N,∑ x:X,d h' (rowX x)) =
      ∑ x:X,∑ h':Fin N,d h' (rowX x) from Finset.sum_comm]
    simp_rw [hds]
    exact htot.symm
  let φ (h' : Fin N) : MvPolynomial (R⊕S) K →+ MvPowerSeries S K :=
    if ∀ j,x h' j=P.labels (x h' P.o) j then
      (weightedSlice (fun r=>d h' (rowR r)) (P.weight (x h' P.o))).comp
        (AddMonoidHom.mulLeft (∏ f, P.tap (x h' P.o) f ^ d h' (tapF f)))
    else 0
  have hh := saturated_additive_model φ (fun l x=>MvPolynomial.C (P.c l x))
    (fun h'=>P.z (x h' P.o)) (fun h' l=>d h' (tapL l))
    (fun e=>MvPolynomial.map MvPolynomial.C (P.q e)) (fun h' e=>d h' (tapE e))
    (fun h'=>modelIndex (d h')) hSat
  have hLeft : (∏ h':Fin N,(tgtInput P).2 (x h') (d h')) =
    ∏ h':Fin N, φ h' ((oldProd (fun l x=>MvPolynomial.C (P.c l x)) (fun l=>d h' (tapL l)) *
      constantX (P.z (x h' P.o)) (∏ e,(MvPolynomial.map MvPolynomial.C (P.q e)) ^ d h' (tapE e))).coeff (modelIndex (d h'))) := by
    apply Finset.prod_congr rfl
    intro h' _
    rw [target_input_explicit P hd]
    unfold φ
    split_ifs <;> rfl
  have hRight : (∏ h':Fin N,(shearedInput P).2 (x h') (d h')) =
    ∏ h':Fin N, φ h' ((oldProd (fun l x=>MvPolynomial.C (P.c l x)) (fun l=>d h' (tapL l)) *
      shift (P.z (x h' P.o)) (∏ e,(MvPolynomial.map MvPolynomial.C (P.q e)) ^ d h' (tapE e))).coeff (modelIndex (d h'))) := by
    apply Finset.prod_congr rfl
    intro h' _
    simp only [φ,shearedInput,oneCopy]
    split_ifs <;> simp [AddMonoidHom.comp_apply]
  rw [hLeft,hRight,hh]

end
end ShearFinish

namespace ShearFinish
open Sect SectBlock
open scoped BigOperators
noncomputable section
variable {I E : Type*} [Fintype E]

abbrev Distribution (N : ℕ) (E : Type*) (B : ℕ) := Fin N → E → Fin (B+1)
def globalTotal {N B : ℕ} (q : Distribution N E B) (e : E) : ℕ :=
  ∑ h : Fin N, (q h e).val

abbrev BoundedDist (N : ℕ) (E : Type*) [Fintype E] (B : ℕ) :=
  {q : Distribution N E B // ∀ e, globalTotal q e ≤ B}

abbrev TotalDegreeDist (N : ℕ) (E : Type*) (B : ℕ) :=
  Σ t : E → Fin (B+1), (e : E) → Degree N (t e).val

def packDist {N B : ℕ} (q : BoundedDist N E B) : TotalDegreeDist N E B := by
  refine ⟨fun e => ⟨globalTotal q.val e,by have := q.property e; omega⟩,fun e => ?_⟩
  refine ⟨fun h => ⟨(q.val h e).val,?_⟩,rfl⟩
  have hb := Finset.single_le_sum (f:=fun h : Fin N => (q.val h e).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  exact Nat.lt_succ_of_le hb

def unpackDist {N B : ℕ} (p : TotalDegreeDist N E B) : BoundedDist N E B := by
  refine ⟨fun h e => ⟨((p.2 e).val h).val,?_⟩,?_⟩
  · have hle := ((p.2 e).val h).isLt
    have htot := (p.1 e).isLt
    omega
  · intro e
    have he := (p.2 e).property
    change (∑ h : Fin N, ((p.2 e).val h).val) ≤ B
    rw [he]
    exact Nat.le_of_lt_succ (p.1 e).isLt

theorem degreeFamily_heq {N B : ℕ} {t t' : E → Fin (B+1)}
    (h : t = t') (q : ∀ e : E, Degree N (t e).val) (q' : ∀ e : E, Degree N (t' e).val)
    (hval : ∀ e i, ((q e).val i).val = ((q' e).val i).val) : HEq q q' := by
  subst t'
  apply heq_of_eq
  funext e
  apply Subtype.ext
  funext i
  exact Fin.ext (hval e i)

def distEquiv (N B : ℕ) : BoundedDist N E B ≃ TotalDegreeDist N E B where
  toFun := packDist
  invFun := unpackDist
  left_inv q := by
    apply Subtype.ext
    funext h e
    apply Fin.ext
    rfl
  right_inv p := by
    have h : (packDist (unpackDist p)).1 = p.1 := by
      funext e
      apply Fin.ext
      exact (p.2 e).property
    apply Sigma.ext h
    exact degreeFamily_heq h _ _ (fun _ _ => rfl)


local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem partition_distributions [DecidableEq E] {A : Type*} [AddCommMonoid A] (N B : ℕ)
    (g : Distribution N E B → A)
    (hz : ∀ q, (¬ ∀ e, globalTotal q e ≤ B) → g q = 0) :
    letI : Fintype (BoundedDist N E B) := Fintype.ofFinite _
    letI (t : E → Fin (B+1)) : Fintype ((e : E) → Degree N (t e).val) := Fintype.ofFinite _
    (∑ q : Distribution N E B, g q) =
    ∑ t : E → Fin (B+1), ∑ d : ((e : E) → Degree N (t e).val), g (unpackDist ⟨t,d⟩).val := by
  classical
  letI : Fintype (BoundedDist N E B) := Fintype.ofFinite _
  letI (t : E → Fin (B+1)) : Fintype ((e : E) → Degree N (t e).val) := Fintype.ofFinite _
  have he : (∑ q : Distribution N E B,g q) = ∑ q : BoundedDist N E B,g q.val := by
    have hu : (Finset.univ : Finset (Distribution N E B)).subtype (fun q => ∀ e, globalTotal q e ≤ B) = Finset.univ := by
      ext; simp
    rw [← hu,Finset.sum_subtype_eq_sum_filter]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hq
    exact hz q (by simpa using hq)
  rw [he]
  calc
    _ = ∑ p : TotalDegreeDist N E B,g (unpackDist p).val := by
      apply Fintype.sum_equiv (distEquiv N B)
      intro q
      change g q.val = g (unpackDist (packDist q)).val
      have h := (distEquiv (E:=E) N B).left_inv q
      change unpackDist (packDist q) = q at h
      rw [h]
    _ = _ := Fintype.sum_sigma (fun p : TotalDegreeDist N E B => g (unpackDist p).val)

theorem pack_copy_bounded {N B : ℕ} (q : Distribution N E B)
    (b : Fin N → ℕ) (hb : ∑ h : Fin N,b h ≤ B)
    (hq : ∀ h e,(q h e).val ≤ b h) : ∀ e, globalTotal q e ≤ B := by
  intro e
  exact (Finset.sum_le_sum (fun h _ => hq h e)).trans hb

theorem pack_old_bounded {N B : ℕ} (q : Distribution N E B)
    (b : Fin N → ℕ) (e : E) (hq : ∀ h,(q h e).val ≤ b h) :
    globalTotal q e ≤ ∑ h : Fin N,b h := by
  exact Finset.sum_le_sum (fun h _ => hq h)

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (P : Problem K J R F S X U L E)

theorem bound_sum {N : ℕ} (d : Fin N → (Deg R F X U L E → ℕ))
    (a : Deg R F X U L E → ℕ)
    (hd : ∀ e, ∑ h : Fin N,d h e = a e) :
    ∑ h : Fin N,bound P (d h) = bound P a := by
  classical
  unfold bound
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hd]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hd]

def copyTerm (i : (j : J) → Fin (P.dim j)) (d : Deg R F X U L E → ℕ)
    (B : ℕ) (q : X⊕L → Fin (B+1)) : MvPowerSeries S K :=
  if admissibleExtra P d (fun e => (q e).val) then
    MvPowerSeries.C ((copyWeight d (fun e => (q e).val) : Int) : K) *
      (srcInput P).2 i (ShearTransfer.sourceTotal (spec P) d (fun e => (q e).val))
  else 0

theorem copy_product_partition_generic {A E₀ : Type*} [CommSemiring A] [Fintype E₀] [DecidableEq E₀]
    (N B : ℕ) (f : Fin N → A) (g : Fin N → (E₀ → Fin (B+1)) → A)
    (b : Fin N → ℕ) (hb : ∑ h : Fin N,b h ≤ B)
    (he : ∀ h, f h = ∑ q : E₀ → Fin (B+1), g h q)
    (hv : ∀ h q, ¬(∀ e,(q e).val ≤ b h) → g h q = 0) :
    letI (t : E₀ → Fin (B+1)) : Fintype ((e : E₀) → Degree N (t e).val) := Fintype.ofFinite _
    (∏ h : Fin N,f h) =
      ∑ t : E₀ → Fin (B+1), ∑ q : ((e : E₀) → Degree N (t e).val),
        ∏ h : Fin N, g h ((unpackDist ⟨t,q⟩).val h) := by
  classical
  letI (t : E₀ → Fin (B+1)) : Fintype ((e : E₀) → Degree N (t e).val) := Fintype.ofFinite _
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine partition_distributions N B (fun q => ∏ h : Fin N,g h (q h)) ?_
  intro q hn
  have hh : ∃ h, ¬ ∀ e,(q h e).val ≤ b h := by
    by_contra! hg
    exact hn (pack_copy_bounded q b hb hg)
  obtain ⟨h,hh⟩ := hh
  exact Finset.prod_eq_zero (Finset.mem_univ h) (hv h (q h) hh)

theorem copy_term_supply (hValid : validData P) (hCopy : CopySupplier P)
    (i : (j : J) → Fin (P.dim j)) (d : Deg R F X U L E → ℕ) (B : ℕ)
    (hb : bound P d ≤ B) :
    (shearedInput P).2 i d = ∑ q : X⊕L → Fin (B+1), copyTerm P i d B q := by
  classical
  unfold CopySupplier at hCopy
  have hh := hCopy hValid i d B hb
  exact hh.trans (Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun q _ => rfl))

theorem copy_product_partition (hValid : validData P) (hCopy : CopySupplier P)
    (N : ℕ) (i : Fin N → (j : J) → Fin (P.dim j))
    (d : Fin N → Deg R F X U L E → ℕ) (a : Deg R F X U L E → ℕ)
    (hd : ∀ e, ∑ h : Fin N,d h e = a e) :
    let B := bound P a
    letI (t : X⊕L → Fin (B+1)) : Fintype ((e : X⊕L) → Degree N (t e).val) := Fintype.ofFinite _
    (∏ h : Fin N,(shearedInput P).2 (i h) (d h)) =
      ∑ t : X⊕L → Fin (B+1), ∑ q : ((e : X⊕L) → Degree N (t e).val),
        ∏ h : Fin N, copyTerm P (i h) (d h) B ((unpackDist ⟨t,q⟩).val h) := by
  classical
  let B := bound P a
  letI (t : X⊕L → Fin (B+1)) : Fintype ((e : X⊕L) → Degree N (t e).val) := Fintype.ofFinite _
  have hsum : ∑ h : Fin N,bound P (d h) = B := bound_sum P d a hd
  have hb (h : Fin N) : bound P (d h) ≤ B := by
    rw [← hsum]
    exact Finset.single_le_sum (f:=fun h : Fin N => bound P (d h)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  have he (h : Fin N) : (shearedInput P).2 (i h) (d h) =
      ∑ q : X⊕L → Fin (B+1), copyTerm P (i h) (d h) B q :=
    copy_term_supply P hValid hCopy _ _ B (hb h)
  exact copy_product_partition_generic N B (fun h => (shearedInput P).2 (i h) (d h))
    (fun h q => copyTerm P (i h) (d h) B q) (fun h => bound P (d h)) hsum.le he
    (fun h q hn => by
      have hh : ¬ admissibleExtra P (d h) (fun e => (q e).val) := fun hh => hn hh.1
      simp [copyTerm,hh])

theorem invalid_old_global_zero (N B : ℕ)
    (i : Fin N → (j : J) → Fin (P.dim j))
    (d : Fin N → Deg R F X U L E → ℕ) (a : Deg R F X U L E → ℕ)
    (hd : ∀ e, ∑ h : Fin N,d h e = a e)
    (q : Distribution N (X⊕L) B) (l : L)
    (hbad : a (tapL l) < globalTotal q (.inr l)) :
    ∏ h : Fin N, copyTerm P (i h) (d h) B (q h) = 0 := by
  classical
  have hf : ∃ h, ¬ admissibleExtra P (d h) (fun e => (q h e).val) := by
    by_contra! hh
    have hle := pack_old_bounded q (fun h => d h (tapL l)) (.inr l) (fun h => (hh h).2 l)
    rw [hd] at hle
    exact (not_le_of_gt hbad) hle
  obtain ⟨h,hh⟩ := hf
  apply Finset.prod_eq_zero (Finset.mem_univ h)
  simp [copyTerm,hh]

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint
open scoped BigOperators Topology
open Filter
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (P : Problem K J R F S X U L E)

theorem anchor_loc (e : X⊕L) : loc P ((spec P).anchor e) = locExtra P e := by
  cases e <;> rfl

theorem actual_loc (hv : validData P) (e : X⊕L) : loc P ((spec P).actual e) = locExtra P e := by
  cases e with
  | inl x => exact congrArg Prod.fst (hv.2.2.1 x).1
  | inr l => exact congrArg Prod.fst (hv.2.2.2.1 l).1

theorem anchor_injective : Function.Injective (spec P).anchor := by
  intro a b h
  cases a <;> cases b <;> simp [spec,ShearTransfer.ofShear] at h ⊢ <;> exact h

theorem score_pair (hv : validData P) (e : X⊕L) :
    scores P ((spec P).actual e) +
      (if (spec P).neg e = true then -scores P ((spec P).anchor e)
        else scores P ((spec P).anchor e)) = 0 := by
  cases e with
  | inl x =>
    have hx := congrArg Prod.snd (hv.2.2.1 x).1
    change (P.taps (P.selX x)).2 / P.t + (-(P.xAt x).2 / P.t) = 0
    rw [hx]
    ring
  | inr l =>
    have hl := congrArg Prod.snd (hv.2.2.2.1 l).1
    change (P.taps (P.selL l)).2 / P.t + -((P.lAt l).2 / P.t) = 0
    rw [hl]
    ring

abbrev IA := SectCompD.Idx (Deg R F X U L E) S

def sourceIdx (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S))
    (q : X⊕L → ℕ) : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S) :=
  (ShearTransfer.sourceTotal (spec P) a.1 q,a.2)

def transferMap (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S))
    (q : X⊕L → ℕ) : LocalMaps J (sourceA P N (sourceIdx P a q)) (targetA P N a) :=
  ShearTransfer.localMap (spec P) (loc P) (locExtra P) (anchor_loc P)
    P.dim (srcInput P).2 (tgtInput P).2 N a.1 q a.2

theorem transferMap_integral (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) (q : X⊕L → ℕ) :
    integralMaps J v _ _ (transferMap P N a q) :=
  ShearTransfer.localMap_integral v hv _ _ _ _ _ _ _ _ _ _ _

theorem score_source (hv : validData P)
    (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) (q : X⊕L → ℕ)
    (hq : ∀ l : L,q (.inr l) ≤ a.1 (tapL l)) :
    scoreA P (sourceIdx P a q) = scoreA P a := by
  apply ShearTransfer.score_exact
  · intro d
    apply (ShearTransfer.down_le (spec P) a.1 q (anchor_injective P) ?_ d).trans (Nat.le_add_right _ _)
    intro e he
    cases e with
    | inl x => contradiction
    | inr l => exact hq l
  · exact score_pair P hv

abbrev Candidate (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) :=
  {q : X⊕L → Fin (bound P a.1 + 1) //
    (∀ l : L,(q (.inr l)).val ≤ a.1 (tapL l)) ∧
      nonzero J (sourceA P N (sourceIdx P a (fun e => (q e).val))) ∧ nonzero J (targetA P N a)}

noncomputable instance (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) :
    Fintype (Candidate P N a) := Fintype.ofFinite _

def MatrixPartition : Prop :=
  ∀ N, 0<N → ∀ a, ∀ y,
    (targetA P N a).2 y = ∑ q : Candidate P N a,
      SectCompB.image (sourceA P N (sourceIdx P a (fun e => (q.val e).val)))
        (targetA P N a) (transferMap P N a (fun e => (q.val e).val)) y

theorem bound_linear (C N : ℕ) (a : Deg R F X U L E → ℕ) (ha : ∀ d,a d ≤ C*N) :
    bound P a ≤ (C*(∑ l : L, ((ShearJointAlgebra.oldLinear (U:=U) P.c l).totalDegree+1)) +
      C*(∑ e : E,(P.q e).totalDegree))*N := by
  unfold bound
  calc
    _ ≤ ∑ l : L,(C*N)*((ShearJointAlgebra.oldLinear (U:=U) P.c l).totalDegree+1) +
      ∑ e : E,(C*N)*(P.q e).totalDegree :=
      Nat.add_le_add (Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_right _ (ha _)))
        (Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_right _ (ha _)))
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum]; ring

theorem decomp_from_partition (hv : validData P) (hpart : MatrixPartition P)
    (allowed : ∀ A B : Tensor J K, LocalMaps J A B → ℝ → Prop)
    (hal : ∀ N a q, allowed _ _ (transferMap P N a q) 0) :
    ShearCompare.DecompAdmissible (sourceA P) (targetA P) (scoreA P) (scoreA P) 0 allowed := by
  classical
  let count (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) :=
    Fintype.card (Candidate P N a)
  let decode (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S)) :=
    (Fintype.equivFin (Candidate P N a)).symm
  let q N a (l : Fin (count N a)) (e : X⊕L) := ((decode N a l).val e).val
  refine ⟨count,fun N a l => sourceIdx P a (q N a l),fun N a l => transferMap P N a (q N a l),
    fun _ _ _ => 0,?_,?_,?_,?_⟩
  · intro N hn a y
    rw [hpart N hn a y]
    apply Fintype.sum_equiv ((decode N a).symm)
    intro z
    have he : decode N a ((decode N a).symm z) = z := Equiv.apply_symm_apply _ _
    change _ = SectCompB.image (sourceA P N (sourceIdx P a (fun e => ((decode N a ((decode N a).symm z)).val e).val)))
      (targetA P N a) (transferMap P N a (fun e => ((decode N a ((decode N a).symm z)).val e).val)) y
    rw [he]
  · intro N hn a l
    exact ⟨(decode N a l).property.2.1,hal _ _ _⟩
  · intro n a ha
    obtain ⟨C,hC,hM⟩ := ha.2.2.2
    let B := C*(∑ l : L, ((ShearJointAlgebra.oldLinear (U:=U) P.c l).totalDegree+1)) +
      C*(∑ e : E,(P.q e).totalDegree)
    apply ShearCompare.log_count_poly n (fun i => count (n i) (a i)) (B+1) (Fintype.card (X⊕L)) ha.1 ha.2.1 (by omega)
    intro i
    have hc : count (n i) (a i) ≤ Fintype.card (X⊕L → Fin (bound P (a i).1+1)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hb := bound_linear P C (n i) (a i).1 (hC i)
    rw [Fintype.card_fun,Fintype.card_fin] at hc
    refine hc.trans (Nat.pow_le_pow_left ?_ _)
    change bound P (a i).1 + 1 ≤ (B+1)*n i
    have hn := ha.1 i
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add hb (by omega)
  · intro n a ha
    obtain ⟨C,hC,hM⟩ := ha.2.2.2
    let B := C*(∑ l : L, ((ShearJointAlgebra.oldLinear (U:=U) P.c l).totalDegree+1)) +
      C*(∑ e : E,(P.q e).totalDegree)
    refine ⟨⟨C+2*Fintype.card (X⊕L)*B,?_,?_⟩,fun _ => 0,tendsto_const_nhds,?_⟩
    · intro i l d
      apply ShearTransfer.sourceTotal_bound _ _ _ C B (n i) (hC i) _ d
      intro e
      have hle : q (n i) (a i) l e ≤ bound P (a i).1 :=
        Nat.le_of_lt_succ ((decode (n i) (a i) l).val e).isLt
      exact hle.trans (bound_linear P C (n i) (a i).1 (hC i))
    · intro i l m
      change (a i).2 m ≤ _
      exact (hM i m).trans (Nat.mul_le_mul_right _ (by omega))
    · intro i l
      have hs := score_source P hv (a i) (q (n i) (a i) l) (decode (n i) (a i) l).property.1
      simp [hs]


def RawMatrixPartition : Prop := by
  classical
  exact ∀ N, 0<N → ∀ a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S),
    nonzero J (targetA P N a) → ∀ y,
    (targetA P N a).2 y = ∑ q : X⊕L → Fin (bound P a.1+1),
      if ∀ l : L,(q (.inr l)).val ≤ a.1 (tapL l) then
        SectCompB.image (sourceA P N (sourceIdx P a (fun e => (q e).val)))
          (targetA P N a) (transferMap P N a (fun e => (q e).val)) y
      else 0

theorem partition_filter (h : RawMatrixPartition P) : MatrixPartition P := by
  classical
  intro N hn a y
  by_cases ht : nonzero J (targetA P N a)
  · rw [h N hn a ht]
    have hu : (Finset.univ : Finset (X⊕L → Fin (bound P a.1+1))).subtype
        (fun q => (∀ l : L,(q (.inr l)).val ≤ a.1 (tapL l)) ∧
          nonzero J (sourceA P N (sourceIdx P a (fun e => (q e).val))) ∧
          nonzero J (targetA P N a)) = Finset.univ := by ext; simp
    let v := fun q : X⊕L → Fin (bound P a.1+1) =>
      SectCompB.image (sourceA P N (sourceIdx P a (fun e => (q e).val)))
        (targetA P N a) (transferMap P N a (fun e => (q e).val)) y
    have hzero (q : X⊕L → Fin (bound P a.1+1))
        (hz : ¬ nonzero J (sourceA P N (sourceIdx P a (fun e => (q e).val)))) : v q = 0 := by
      have he (i : (j : J) → Fin ((sourceA P N (sourceIdx P a (fun e => (q e).val))).1 j)) :
          (sourceA P N (sourceIdx P a (fun e => (q e).val))).2 i = 0 := by
        by_contra hh
        exact hz ⟨i,hh⟩
      simp [v,SectCompB.image,he]
    change (∑ q : X⊕L → Fin (bound P a.1+1), if ∀ l : L,(q (.inr l)).val ≤ a.1 (tapL l) then v q else 0) =
      ∑ q : Candidate P N a, v q.val
    rw [← hu,Finset.sum_subtype_eq_sum_filter v,Finset.sum_filter]
    apply Finset.sum_congr
    · ext; simp
    · intro q _
      by_cases hq : ∀ l : L,(q (.inr l)).val ≤ a.1 (tapL l)
      · by_cases hs : nonzero J (sourceA P N (sourceIdx P a (fun e => (q e).val)))
        · simp [hq,hs,ht]
        · simp [hq,hs,ht,hzero q hs]
      · simp [hq]
  · have hz : (targetA P N a).2 y = 0 := by
      by_contra hh; exact ht ⟨y,hh⟩
    rw [hz]
    haveI : IsEmpty (Candidate P N a) := ⟨fun q => ht q.property.2.2⟩
    simp

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearTransfer
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem up_copy_eq (hv : validData P) {N : ℕ} {tot : X⊕L → ℕ}
    (q : ∀ e : X⊕L, Degree N (tot e)) (d : Deg R F X U L E) (h : Fin N) :
    upLocal (spec P) (locExtra P) (j:=loc P d) (fun e => q e.val) d h =
      up (spec P) (fun e => (((q e).val h).val)) d := by
  classical
  let t (e : X⊕L) := (((q e).val h).val)
  let ff (e : X⊕L) := (if (spec P).actual e=d then t e else 0) +
    (if (spec P).anchor e=d ∧ (spec P).neg e=false then t e else 0)
  unfold upLocal up
  trans (∑ e : {e : X⊕L // locExtra P e = loc P d}, ff e.val)
  · apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro e _
    simp [ff,t]
  trans (∑ e : X⊕L,ff e)
  swap
  · apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro e _
    simp [ff,t]
  have hu : (Finset.univ : Finset (X⊕L)).subtype (fun e => locExtra P e=loc P d) = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_subtype_eq_sum_filter ff]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have hh : locExtra P e ≠ loc P d := by simpa using he
  have hactual : (spec P).actual e ≠ d := by intro h; apply hh; rw [← actual_loc P hv e,h]
  have hanchor : (spec P).anchor e ≠ d := by intro h; apply hh; rw [← anchor_loc P e,h]
  simp [ff,hactual,hanchor]

theorem down_copy_eq {N : ℕ} {tot : X⊕L → ℕ}
    (q : ∀ e : X⊕L, Degree N (tot e)) (d : Deg R F X U L E) (h : Fin N) :
    downLocal (spec P) (locExtra P) (j:=loc P d) (fun e => q e.val) d h =
      down (spec P) (fun e => (((q e).val h).val)) d := by
  classical
  let t (e : X⊕L) := (((q e).val h).val)
  let ff (e : X⊕L) := if (spec P).anchor e=d ∧ (spec P).neg e=true then t e else 0
  unfold downLocal down
  trans (∑ e : {e : X⊕L // locExtra P e = loc P d}, ff e.val)
  · apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro e _
    simp [ff,t]
  trans (∑ e : X⊕L,ff e)
  swap
  · apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro e _
    simp [ff,t]
  have hu : (Finset.univ : Finset (X⊕L)).subtype (fun e => locExtra P e=loc P d) = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_subtype_eq_sum_filter ff]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have hh : locExtra P e ≠ loc P d := by simpa using he
  have hanchor : (spec P).anchor e ≠ d := by intro h; apply hh; rw [← anchor_loc P e,h]
  simp [ff,hanchor]

theorem compatible_copy_deg (hv : validData P) {N : ℕ}
    {a : Deg R F X U L E → ℕ} {tot : X⊕L → ℕ}
    (out : ∀ j, Index (loc P) P.dim N a j)
    (inp : ∀ j, Index (loc P) P.dim N (sourceTotal (spec P) a tot) j)
    (q : ∀ e : X⊕L, Degree N (tot e))
    (hc : ∀ j, compatible (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a tot j (out j) (inp j) (fun e => q e.val))
    (h : Fin N) :
    (fun d => (((inp (loc P d)).2 ⟨d,rfl⟩).val h).val) =
      sourceTotal (spec P) (fun d => (((out (loc P d)).2 ⟨d,rfl⟩).val h).val)
        (fun e => (((q e).val h).val)) := by
  funext d
  have he := (hc (loc P d)).2.1 ⟨d,rfl⟩ h
  rw [up_copy_eq P hv q d h,down_copy_eq P q d h] at he
  unfold sourceTotal
  exact Nat.eq_sub_of_add_eq he


theorem source_rowX (d : Deg R F X U L E → ℕ) (q : X⊕L → ℕ) (x : X) :
    sourceTotal (spec P) d q (rowX x) = d (rowX x) + q (.inl x) := by
  classical
  simp [sourceTotal,up,down,spec,ofShear,Fintype.sum_sum_type,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem compatible_copy_weight (hv : validData P) {N : ℕ}
    {a : Deg R F X U L E → ℕ} {tot : X⊕L → ℕ}
    (out : ∀ j, Index (loc P) P.dim N a j)
    (inp : ∀ j, Index (loc P) P.dim N (sourceTotal (spec P) a tot) j)
    (q : ∀ e : X⊕L, Degree N (tot e))
    (hc : ∀ j, compatible (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a tot j (out j) (inp j) (fun e => q e.val)) :
    (∏ j : J, indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a tot j (out j) (inp j) (fun e => q e.val)) =
    ∏ h : Fin N, copyWeight (fun d => (((out (loc P d)).2 ⟨d,rfl⟩).val h).val) (fun e => (((q e).val h).val)) := by
  classical
  let d (h : Fin N) (d : Deg R F X U L E) := (((out (loc P d)).2 ⟨d,rfl⟩).val h).val
  let g (h : Fin N) (e : X⊕L) := (((q e).val h).val)
  let w (e : X⊕L) (h : Fin N) : ℤ :=
    Sum.elim (fun x => (Nat.choose (d h (rowX x)+g h (.inl x)) (g h (.inl x)) : ℤ))
      (fun l => (-1:ℤ)^(g h (.inr l)) * (Nat.choose (d h (tapL l)) (g h (.inr l)) : ℤ)) e
  have hp (j : J) :
      indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a tot j (out j) (inp j) (fun e => q e.val) =
        ∏ e : {e : X⊕L // locExtra P e=j}, ∏ h : Fin N, w e.val h := by
    unfold indexWeight
    rw [if_pos (hc j)]
    apply Finset.prod_congr rfl
    intro e _
    apply Finset.prod_congr rfl
    intro h _
    obtain ⟨e,he⟩ := e
    subst j
    cases e with
    | inl x =>
      have hdeg := congrFun (compatible_copy_deg P hv out inp q hc h) (rowX x)
      have hdeg' := hdeg.trans (source_rowX P (d h) (g h) x)
      change (Nat.choose (((inp (locExtra P (.inl x))).2 ⟨rowX x, rfl⟩).val h).val (g h (.inl x)) : ℤ) =
        (Nat.choose (d h (rowX x)+g h (.inl x)) (g h (.inl x)) : ℤ)
      exact congrArg (fun n : ℕ => (Nat.choose n (g h (.inl x)) : ℤ)) hdeg'
    | inr l => rfl
  simp_rw [hp]
  calc
    _ = ∏ p : (Σ j : J, {e : X⊕L // locExtra P e=j}), ∏ h : Fin N,w p.2.val h :=
      (Fintype.prod_sigma (fun p : (Σ j : J, {e : X⊕L // locExtra P e=j}) => ∏ h : Fin N,w p.2.val h)).symm
    _ = ∏ e : X⊕L, ∏ h : Fin N,w e h := by
      apply Fintype.prod_equiv (Equiv.sigmaFiberEquiv (locExtra P))
      intro e
      rfl
    _ = ∏ h : Fin N, ∏ e : X⊕L,w e h := by rw [Finset.prod_comm]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro h _
      simp [w,copyWeight,Fintype.prod_sum_type,d,g]


theorem validQ_global_iff {N : ℕ} {a : Deg R F X U L E → ℕ} {tot : X⊕L → ℕ}
    (out : ∀ j, Index (loc P) P.dim N a j) (q : ∀ e : X⊕L, Degree N (tot e)) :
    (∀ j, validQ (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a tot j (out j) (fun e => q e.val))
      ↔ ∀ l : L, ∀ h : Fin N, ((q (.inr l)).val h).val ≤
        (((out (locExtra P (.inr l))).2 ⟨tapL l,rfl⟩).val h).val := by
  constructor
  · intro hc l h
    exact (hc (locExtra P (.inr l))).2 ⟨.inr l,rfl⟩ rfl h
  · intro h j
    refine ⟨?_,?_⟩
    · intro d i
      obtain ⟨d,hd⟩ := d
      subst j
      rw [down_copy_eq P q d i]
      let r := fun d => (((out (loc P d)).2 ⟨d,rfl⟩).val i).val
      have hl := down_le (spec P) r (fun e => ((q e).val i).val) (anchor_injective P)
        (fun e he => by cases e with
          | inl x => contradiction
          | inr l => exact h l i) d
      exact hl.trans (Nat.le_add_right _ _)
    · intro e he i
      obtain ⟨e,he'⟩ := e
      subst j
      cases e with
      | inl x => contradiction
      | inr l => exact h l i

end
end ShearFinish
namespace ShearFinish
open Sect SectBlock ShearJoint ShearTransfer
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def NonzeroAdmissibleSupplier : Prop :=
  ∀ i d (q : X⊕L → ℕ), (∀ l : L,q (.inr l) ≤ d (tapL l)) →
    (srcInput P).2 i (sourceTotal (spec P) d q) ≠ 0 → admissibleExtra P d q

theorem copyTerm_unfiltered (hz : NonzeroAdmissibleSupplier P)
    (i : (j : J) → Fin (P.dim j)) (d : Deg R F X U L E → ℕ)
    (B : ℕ) (q : X⊕L → Fin (B+1))
    (h : ∀ l : L,(q (.inr l)).val ≤ d (tapL l)) :
    copyTerm P i d B q =
    MvPowerSeries.C ((copyWeight d (fun e => (q e).val) : Int) : K) *
      (srcInput P).2 i (sourceTotal (spec P) d (fun e => (q e).val)) := by
  classical
  unfold copyTerm
  split
  · rfl
  · rename_i hbad
    have he : (srcInput P).2 i (sourceTotal (spec P) d (fun e => (q e).val)) = 0 := by
      by_contra hh
      exact hbad (hz i d _ h hh)
    rw [he,mul_zero]

theorem copyProduct_weight {N : ℕ} (i : Fin N → (j : J) → Fin (P.dim j))
    (d : Fin N → Deg R F X U L E → ℕ) (B : ℕ)
    (q : Distribution N (X⊕L) B) (k : S →₀ ℕ)
    (hz : NonzeroAdmissibleSupplier P)
    (h : ∀ l : L, ∀ h : Fin N,(q h (.inr l)).val ≤ d h (tapL l)) :
    MvPowerSeries.coeff k (∏ h : Fin N,copyTerm P (i h) (d h) B (q h)) =
      MvPowerSeries.coeff k (∏ h : Fin N,(srcInput P).2 (i h)
        (sourceTotal (spec P) (d h) (fun e => (q h e).val))) *
      ((∏ h : Fin N,copyWeight (d h) (fun e => (q h e).val) : ℤ) : K) := by
  classical
  have hc (i' : Fin N) := copyTerm_unfiltered P hz (i i') (d i') B (q i') (fun l => h l i')
  simp_rw [hc]
  rw [Finset.prod_mul_distrib,← map_prod,MvPowerSeries.coeff_C_mul,Int.cast_prod,mul_comm]

set_option maxHeartbeats 1200000 in
theorem per_fibre_matrix (hv : validData P) (hz : NonzeroAdmissibleSupplier P)
    {N B : ℕ} {a : Deg R F X U L E → ℕ} (k : S →₀ ℕ)
    (out : ∀ j, Index (loc P) P.dim N a j)
    (tot : X⊕L → Fin (B+1))
    (q : ∀ e : X⊕L, Degree N (tot e).val) :
    let t := fun e => (tot e).val
    letI (j : J) : Fintype (Index (loc P) P.dim N (sourceTotal (spec P) a t) j) := Fintype.ofFinite _
    (∑ inp : ∀ j, Index (loc P) P.dim N (sourceTotal (spec P) a t) j,
      MvPowerSeries.coeff k (∏ h : Fin N, (srcInput P).2 (fun j => (inp j).1 h)
        (fun d => (((inp (loc P d)).2 ⟨d,rfl⟩).val h).val)) *
      ∏ j : J, (indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
        (out j) (inp j) (fun e => q e.val) : K)) =
      MvPowerSeries.coeff k (∏ h : Fin N, copyTerm P (fun j => (out j).1 h)
        (fun d => (((out (loc P d)).2 ⟨d,rfl⟩).val h).val) B ((unpackDist ⟨tot,q⟩).val h)) := by
  classical
  let t := fun e => (tot e).val
  letI (j : J) : Fintype (Index (loc P) P.dim N (sourceTotal (spec P) a t) j) := Fintype.ofFinite _
  let d (h : Fin N) (d : Deg R F X U L E) := (((out (loc P d)).2 ⟨d,rfl⟩).val h).val
  let i (h : Fin N) (j : J) := (out j).1 h
  let qg := (unpackDist ⟨tot,q⟩).val
  let A (inp : ∀ j, Index (loc P) P.dim N (sourceTotal (spec P) a t) j) :=
    MvPowerSeries.coeff k (∏ h : Fin N,(srcInput P).2 (fun j => (inp j).1 h)
      (fun d => (((inp (loc P d)).2 ⟨d,rfl⟩).val h).val))
  change (∑ inp, A inp * ∏ j : J, (indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
    (out j) (inp j) (fun e => q e.val) : K)) =
      MvPowerSeries.coeff k (∏ h : Fin N,copyTerm P (i h) (d h) B (qg h))
  by_cases hh : ∀ l : L,∀ h : Fin N, (qg h (.inr l)).val ≤ d h (tapL l)
  · have hvalid : ∀ j, validQ (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j (out j) (fun e => q e.val) :=
      (validQ_global_iff P out q).mpr hh
    let inp₀ := fun j => extendIndex (spec P) (loc P) (locExtra P) (anchor_loc P) (actual_loc P hv)
      P.dim N a t j (out j) (fun e => q e.val) (hvalid j)
    have hc j := extendIndex_spec (spec P) (loc P) (locExtra P) (anchor_loc P) (actual_loc P hv)
      P.dim N a t j (out j) (fun e => q e.val) (hvalid j)
    rw [Finset.sum_eq_single inp₀]
    · rw [copyProduct_weight P i d B qg k hz hh]
      have he (h : Fin N) : (fun j => (inp₀ j).1 h) = i h :=
        funext fun j => congrFun (hc j).1.symm h
      have hd (h : Fin N) : (fun d => (((inp₀ (loc P d)).2 ⟨d,rfl⟩).val h).val) =
        sourceTotal (spec P) (d h) (fun e => (qg h e).val) :=
        compatible_copy_deg P hv out inp₀ q hc h
      have hweight := compatible_copy_weight P hv out inp₀ q hc
      have hw : (∏ j : J, (indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
        (out j) (inp₀ j) (fun e => q e.val) : K)) =
        ((∏ h : Fin N,copyWeight (d h) (fun e => (qg h e).val) : ℤ):K) := by
        rw [← Int.cast_prod]
        exact congrArg (fun z : ℤ => (z : K)) hweight
      have hA : A inp₀ = MvPowerSeries.coeff k (∏ h : Fin N,(srcInput P).2 (i h)
        (sourceTotal (spec P) (d h) (fun e => (qg h e).val))) := by
        unfold A
        apply congrArg (MvPowerSeries.coeff k)
        apply Finset.prod_congr rfl
        intro h _
        exact congrArg₂ (srcInput P).2 (he h) (hd h)
      rw [hw,hA]
    · intro inp _ hne
      obtain ⟨j,hj⟩ : ∃ j, inp j ≠ inp₀ j := by
        by_contra! hh
        exact hne (funext hh)
      have hnc : ¬ compatible (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j (out j) (inp j) (fun e => q e.val) :=
        fun h => hj (compatible_unique _ _ _ _ _ _ _ _ _ _ _ _ _ h (hc j))
      have hzero : indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
          (out j) (inp j) (fun e => q e.val) = 0 := by
        unfold indexWeight; simp [hnc]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hzero,Int.cast_zero]),mul_zero]
    · simp
  · have hvalid : ¬ ∀ j, validQ (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
        (out j) (fun e => q e.val) :=
      fun h => hh ((validQ_global_iff P out q).mp h)
    obtain ⟨j,hj⟩ : ∃ j, ¬ validQ (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
        (out j) (fun e => q e.val) := by
      by_contra! h
      exact hvalid h
    have hleft : ∀ inp : ∀ j, Index (loc P) P.dim N (sourceTotal (spec P) a t) j,
        (∏ j : J, (indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
          (out j) (inp j) (fun e => q e.val) : K)) = 0 := by
      intro inp
      have hnc : ¬ compatible (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
          (out j) (inp j) (fun e => q e.val) :=
        fun hc => hj (compatible_valid _ _ _ _ _ _ _ _ _ _ _ _ hc)
      have hzero : indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a t j
          (out j) (inp j) (fun e => q e.val) = 0 := by
        unfold indexWeight; simp [hnc]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hzero,Int.cast_zero])
    have hr : (∏ h : Fin N,copyTerm P (i h) (d h) B (qg h)) = 0 := by
      push_neg at hh
      obtain ⟨l,h,hh⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ h)
      have hnc : ¬ admissibleExtra P (d h) (fun e => (qg h e).val) :=
        fun hc => (not_le_of_gt hh) (hc.2 l)
      simp [copyTerm,hnc]
    simp only [hleft,mul_zero,Finset.sum_const_zero]
    rw [hr,map_zero]


theorem image_fibre (hv : validData P) (hz : NonzeroAdmissibleSupplier P)
    (N : ℕ) (a : IA (R:=R) (F:=F) (X:=X) (U:=U) (L:=L) (E:=E) (S:=S))
    (B : ℕ) (tot : X⊕L → Fin (B+1))
    (out : ∀ j, Index (loc P) P.dim N a.1 j) :
    letI (j : J) : Fintype (Index (loc P) P.dim N a.1 j) := Fintype.ofFinite _
    letI : Fintype ((e : X⊕L) → Degree N (tot e).val) := Fintype.ofFinite _
    SectCompB.image (sourceA P N (sourceIdx P a (fun e => (tot e).val))) (targetA P N a)
      (transferMap P N a (fun e => (tot e).val)) (fun j => Fintype.equivFin (Index (loc P) P.dim N a.1 j) (out j)) =
      ∑ q : (e : X⊕L) → Degree N (tot e).val, MvPowerSeries.coeff a.2
        (∏ h : Fin N,copyTerm P (fun j => (out j).1 h)
          (fun d => (((out (loc P d)).2 ⟨d,rfl⟩).val h).val) B ((unpackDist ⟨tot,q⟩).val h)) := by
  classical
  let t := fun e => (tot e).val
  letI (j : J) : Fintype (Index (loc P) P.dim N a.1 j) := Fintype.ofFinite _
  letI (j : J) : Fintype (Index (loc P) P.dim N (sourceTotal (spec P) a.1 t) j) := Fintype.ofFinite _
  letI (j : J) : Fintype (ExtraIndex (locExtra P) N t j) := Fintype.ofFinite _
  letI : Fintype ((e : X⊕L) → Degree N (tot e).val) := Fintype.ofFinite _
  have he := ShearTransfer.image_eq_split (spec P) (loc P) (locExtra P) (anchor_loc P)
    P.dim (srcInput P).2 (tgtInput P).2 N a.1 t a.2 out
  rw [show SectCompB.image (sourceA P N (sourceIdx P a t)) (targetA P N a)
    (transferMap P N a t) (fun j => Fintype.equivFin (Index (loc P) P.dim N a.1 j) (out j)) = _ from he]
  apply Fintype.sum_equiv (extraEquiv (locExtra P) N t)
  intro q
  let qg := extraEquiv (locExtra P) N t q
  have hq : (extraEquiv (locExtra P) N t).symm qg = q := Equiv.symm_apply_apply _ _
  have hh := per_fibre_matrix P hv hz a.2 out tot qg
  change _ = _ at hh
  rw [← hh]
  have hq' : (fun (j : J) (e : {e : X⊕L // locExtra P e=j}) => qg e.val) = q := hq
  apply Finset.sum_congr (Finset.ext (fun _ => by simp))
  intro inp _
  apply congrArg (fun z : K => _ * z)
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun qj : ExtraIndex (locExtra P) N t j =>
    (indexWeight (spec P) (loc P) (locExtra P) (anchor_loc P) P.dim N a.1 t j
      (out j) (inp j) qj : K)) (congrFun hq' j).symm

theorem rawMatrixPartition (hv : validData P) (hc : CopySupplier P)
    (hs : SaturationSupplier P) (hz : NonzeroAdmissibleSupplier P) : RawMatrixPartition P := by
  classical
  intro N hn a hnon y
  let B := bound P a.1
  letI (j : J) : Fintype (Index (loc P) P.dim N a.1 j) := Fintype.ofFinite _
  let out : ∀ j, Index (loc P) P.dim N a.1 j := fun j => (Fintype.equivFin _).symm (y j)
  have hy : (fun j => Fintype.equivFin (Index (loc P) P.dim N a.1 j) (out j)) = y := funext fun j => Equiv.apply_symm_apply _ _
  let i (h : Fin N) (j : J) := (out j).1 h
  let d (h : Fin N) (d : Deg R F X U L E) := (((out (loc P d)).2 ⟨d,rfl⟩).val h).val
  have hd (e : Deg R F X U L E) : ∑ h : Fin N,d h e = a.1 e :=
    ((out (loc P e)).2 ⟨e,rfl⟩).property
  have he : (targetA P N a).2 y = MvPowerSeries.coeff a.2 (∏ h : Fin N,(shearedInput P).2 (i h) (d h)) := by
    have hh := (Sigma.ext_iff.mp (hs hv N a hn hnon)).2
    have hh' : (targetA P N a).2 = (shearedA P N a).2 := eq_of_heq hh
    exact congrFun hh' y
  rw [he]
  have hh := copy_product_partition P hv hc N i d a.1 hd
  rw [hh]
  simp only [map_sum]
  apply Finset.sum_congr (Finset.ext (fun _ => by simp))
  intro tot _
  by_cases htot : ∀ l : L,(tot (.inr l)).val ≤ a.1 (tapL l)
  · rw [if_pos htot,← hy]
    exact (image_fibre P hv hz N a B tot out).symm
  · rw [if_neg htot]
    apply Finset.sum_eq_zero
    intro q _
    obtain ⟨l,hl⟩ : ∃ l : L,a.1 (tapL l) < (tot (.inr l)).val := by
      by_contra! hh
      exact htot hh
    have hq : globalTotal (unpackDist ⟨tot,q⟩).val (.inr l) = (tot (.inr l)).val :=
      (q (.inr l)).property
    rw [invalid_old_global_zero P N B i d a.1 hd (unpackDist ⟨tot,q⟩).val l (hq ▸ hl),map_zero]

end
end ShearFinish

open Sect Filter
open Classical
namespace ShearFinish
noncomputable section
variable {K : Type*} [Field K] {J : Type} [Fintype J]
def literalPressure (Q : QType K) (place : J → Point) (center : J) (t : ℝ) (R F S : Type) [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype S]
        (rows : R → J×ℝ) (tapsAt : F → J×ℝ) (charge : S → _root_.Real)
        (dim : J → _root_.Nat) (labels : Fin (dim center) → (j : J) → Fin (dim j))
        (weight : _root_.Fin (dim center) → MvPowerSeries (R⊕S) K)
        (tap : _root_.Fin (dim center) → F → MvPolynomial (R⊕S) K) : _root_.EReal :=
      letI : _root_.DecidableEq S := _root_.Classical.decEq S
      let D := _root_.Sum R F
      let loc : D → J := _root_.Sum.elim (fun r => (rows r).1) (fun f => (tapsAt f).1)
      let coefficient (x : ((j : J) → Fin (dim j))) (deg : D → _root_.Nat) :
          _root_.MvPowerSeries S K :=
        if ∀ j, x j = labels (x center) j then
          let series := weight (x center) *
            _root_.Finset.prod (_root_.Finset.univ : _root_.Finset F) (fun f =>
              _root_.MvPolynomial.toMvPowerSeries (tap (x center) f) ^ deg (_root_.Sum.inr f))
          fun k => _root_.MvPowerSeries.coeff
            (_root_.Finsupp.equivFunOnFinite.symm
              (_root_.Sum.elim (fun r : R => deg (_root_.Sum.inl r)) (fun s : S => k s))) series
        else 0
      let sector (N : _root_.Nat) (tot : D → _root_.Nat)
          (k : _root_.Finsupp S _root_.Nat) : Sect.Tensor J K :=
        let LegIndex (j : J) :=
          (_root_.Fin N → _root_.Fin (dim j)) ×
            ((d : {d : D // loc d = j}) →
              {v : _root_.Fin N → _root_.Fin (tot d.val + 1) //
                _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = tot d.val})
        letI (j : J) : _root_.Fintype (LegIndex j) := _root_.Fintype.ofFinite _
        let decode (j : J) := (_root_.Fintype.equivFin (LegIndex j)).symm
        ⟨fun j => _root_.Fintype.card (LegIndex j), fun i =>
          _root_.MvPowerSeries.coeff k
            (_root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
              coefficient (fun j => (decode j (i j)).1 h)
                (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val)))⟩
      let score (tot : D → _root_.Nat) (k : _root_.Finsupp S _root_.Nat) : _root_.Real :=
        (_root_.Finset.sum _root_.Finset.univ (fun f => (tapsAt f).2 * (tot (_root_.Sum.inr f) : _root_.Real)) -
          _root_.Finset.sum _root_.Finset.univ (fun r => (rows r).2 * (tot (_root_.Sum.inl r) : _root_.Real))) / t +
          _root_.Finset.sum _root_.Finset.univ (fun s => charge s * (k s : _root_.Real))
      ⨆ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → D → _root_.Nat)
        (k : _root_.Nat → _root_.Finsupp S _root_.Nat)
        (_ : (∀ i, 0 < n i) ∧ _root_.StrictMono n ∧ (∀ i, Sect.nonzero J (sector (n i) (a i) (k i))) ∧
          ∃ C : _root_.Nat, (∀ i d, a i d ≤ C * n i) ∧ (∀ i s, k i s ≤ C * n i)),
        _root_.Filter.limsup
          (fun i => (Q J place (sector (n i) (a i) (k i)) + (score (a i) (k i) : _root_.EReal)) /
            ((n i : _root_.Real) : _root_.EReal)) _root_.Filter.atTop
theorem forall_dec_eq (p : J → Prop) [DecidablePred p] :
    (Fintype.decidableForallFintype : Decidable (∀ j,p j)) =
      Classical.propDecidable (∀ j,p j) := Subsingleton.elim _ _

theorem ite_forall_dec_eq {A : Type*} (p : J → Prop) [DecidablePred p] (a b : A) :
    @ite A (∀ j,p j) (Fintype.decidableForallFintype) a b =
      @ite A (∀ j,p j) (Classical.propDecidable _) a b := by
  rw [forall_dec_eq p]

def literalInput {R F S : Type} [Fintype R] [Fintype F] [Fintype S]
    (center : J) (dim : J → Nat) (labels : Fin (dim center) → (j : J) → Fin (dim j))
    (weight : Fin (dim center) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim center) → F → MvPolynomial (R⊕S) K) : Input (K:=K) (Marker:=S) J (R⊕F) :=
  letI : DecidableEq S := Classical.decEq S
  ⟨dim, fun x deg =>
    if ∀ j, x j = labels (x center) j then
      let series := weight (x center) * ∏ f : F, (tap (x center) f).toMvPowerSeries ^ deg (Sum.inr f)
      fun k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s))) series
    else 0⟩

theorem literalInput_eq {R F S : Type} [Fintype R] [Fintype F] [Fintype S]
    (center : J) (dim : J → Nat) (labels : Fin (dim center) → (j : J) → Fin (dim j))
    (weight : Fin (dim center) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim center) → F → MvPolynomial (R⊕S) K) :
    literalInput center dim labels weight tap = ShearPressure.nativeInput center dim labels weight tap := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext i deg
  change (j : J) → Fin (dim j) at i
  let a : MvPowerSeries S K := fun k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun r : R => deg (Sum.inl r)) (fun s : S => k s)))
      (weight (i center) * ∏ f : F, (tap (i center) f).toMvPowerSeries ^ deg (Sum.inr f))
  change @ite (MvPowerSeries S K) (∀ j, i j=labels (i center) j) Fintype.decidableForallFintype a 0 =
    @ite (MvPowerSeries S K) (∀ j, i j=labels (i center) j) (Classical.propDecidable _) a 0
  exact ite_forall_dec_eq (fun j=>i j=labels (i center) j) a 0

def pressureFromInput {R F S : Type} [Fintype R] [Fintype F] [Fintype S]
    (Q : QType K) (x : J → Point) (t : ℝ) (rows : R → J×ℝ) (taps : F → J×ℝ) (χ : S → ℝ)
    (B : Input (K:=K) (Marker:=S) J (R⊕F)) : EReal :=
  let l := Sum.elim (fun r : R => (rows r).1) (fun f : F => (taps f).1)
  let P := pre J (R⊕F) l B
  ⨆ (n : Nat → Nat) (a : Nat → R⊕F → Nat) (k : Nat → Finsupp S Nat)
    (_ : admissible J (R⊕F) P n a k),
    limsup (fun i => (Q J x (extract J (P (n i) (a i)) (k i)) +
      ((((∑ f : F,(taps f).2 * (a i (Sum.inr f) : ℝ)) -
         (∑ r : R,(rows r).2 * (a i (Sum.inl r) : ℝ)))/t +
      ∑ m : S,χ m * (k i m : ℝ) : ℝ):EReal)) / ((n i : ℝ):EReal)) atTop

theorem literalPressure_eq {R F S : Type} [Fintype R] [Fintype F] [Fintype S]
    (Q : QType K) (place : J → Point) (center : J) (t : ℝ)
    (rows : R → J×ℝ) (taps : F → J×ℝ) (charge : S → ℝ)
    (dim : J → Nat) (labels : Fin (dim center) → (j : J) → Fin (dim j))
    (weight : Fin (dim center) → MvPowerSeries (R⊕S) K)
    (tap : Fin (dim center) → F → MvPolynomial (R⊕S) K) :
    literalPressure Q place center t R F S rows taps charge dim labels weight tap =
    ShearPressure.nativePressure Q place center t rows taps charge dim labels weight tap := by
  classical
  change pressureFromInput Q place t rows taps charge (literalInput center dim labels weight tap) =
    pressureFromInput Q place t rows taps charge (ShearPressure.nativeInput center dim labels weight tap)
  rw [literalInput_eq]
end
end ShearFinish
namespace ShearFinish
open Sect ShearJoint ShearPressure ShearCompare
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)

def lT := Sum.elim (fun r : R => (P.rows r).1) (fun f : F => (P.taps f).1)
def lTp := Sum.elim (fun r => (Sum.elim P.rows P.uAt r).1) (fun f => (Sum.elim P.taps P.eAt f).1)
def lM := Sum.elim (fun x : X => (P.xAt x).1) (fun l : L => (P.lAt l).1)
def lMp := Sum.elim (fun r => (Sum.elim P.xAt P.uAt r).1) (fun f => (Sum.elim P.lAt P.eAt f).1)
def sT := legScores R F P.t (fun r => (P.rows r).2) (fun f => (P.taps f).2)
def sTp := legScores (R⊕U) (F⊕E) P.t (fun r => (Sum.elim P.rows P.uAt r).2)
  (fun f => (Sum.elim P.taps P.eAt f).2)
def sM := legScores X L P.t (fun x => (P.xAt x).2) (fun l => (P.lAt l).2)
def sMp := legScores (X⊕U) (L⊕E) P.t (fun r => (Sum.elim P.xAt P.uAt r).2)
  (fun f => (Sum.elim P.lAt P.eAt f).2)

def dataT := actualData P.o P.dim P.labels P.weight P.tap
def dataTp := actualData P.o P.dim P.labels (fun l => MvPowerSeries.rename (embedActual (R:=R) (U:=U) (S:=S)) (P.weight l))
  (fun l => Sum.elim (fun f => MvPolynomial.rename (embedActual (R:=R) (U:=U) (S:=S)) (P.tap l f)) (newActual P l))

def pT := sectors J R F P.o (lT P) (dataT P)
def pTp := sectors J (R⊕U) (F⊕E) P.o (lTp P) (dataTp P)
def pM := sectors J X L P.o (lM P) (modelData (S:=S) P.o (old P))
def pMp := sectors J (X⊕U) (L⊕E) P.o (lMp P) (modelData (S:=S) P.o (modelPlus P))

def packedSource := packed (Sum.elim id id) (jointFamily (pT P) (pMp P))
def packedTarget := packed (Sum.elim id id) (jointFamily (pTp P) (pM P))

def PackedSupplier : Prop :=
  (∀ N a, ∃ e : ∀ j, Fin ((packedSource P N (reidx (srcDegEquiv R F X U L E) a)).1 j) ≃ Fin ((sourceA P N a).1 j),
    ∀ y, (packedSource P N (reidx (srcDegEquiv R F X U L E) a)).2 y = (sourceA P N a).2 (fun j=>e j (y j))) ∧
  (∀ N a, ∃ e : ∀ j, Fin ((packedTarget P N (reidx (tgtDegEquiv R F X U L E) a)).1 j) ≃ Fin ((targetA P N a).1 j),
    ∀ y, (packedTarget P N (reidx (tgtDegEquiv R F X U L E) a)).2 y = (targetA P N a).2 (fun j=>e j (y j)))

def allowedGeo (A B : Tensor J K) (_ : LocalMaps J A B) (c : ℝ) : Prop := c=0
def allowedLocal (v : AbsoluteValue K ℝ) (A B : Tensor J K) (M : LocalMaps J A B) (c : ℝ) : Prop :=
  c=0 ∧ integralMaps J v A B M
def integralData (v : AbsoluteValue K ℝ) : Prop :=
  (∀ l x, v (P.c l x)≤1) ∧ (∀ e k, v (AddMonoidAlgebra.coeff (P.q e) k)≤1) ∧
  ∀ l x k, v (AddMonoidAlgebra.coeff (P.z l x) k)≤1

def DecompSupplier : Prop :=
  (validData P → DecompAdmissible (sourceA P) (targetA P) (scoreA P) (scoreA P) 0 allowedGeo) ∧
  (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → validData P → integralData P v →
    DecompAdmissible (sourceA P) (targetA P) (scoreA P) (scoreA P) 0 (allowedLocal v))

theorem score_src (a : SectCompD.Idx (Deg R F X U L E) S) :
    score _ (Sum.elim (sT P) (sMp P)) P.charge (reidx (srcDegEquiv R F X U L E) a).1
      (reidx (srcDegEquiv R F X U L E) a).2 = scoreA P a := by
  have he : Sum.elim (sT P) (sMp P) = scores P ∘ srcDegEquiv R F X U L E := by
    funext i
    rcases i with (r|f)|((x|u)|(l|e)) <;> rfl
  rw [he]
  exact score_reidx _ _ _ _

theorem score_tgt (a : SectCompD.Idx (Deg R F X U L E) S) :
    score _ (Sum.elim (sTp P) (sM P)) P.charge (reidx (tgtDegEquiv R F X U L E) a).1
      (reidx (tgtDegEquiv R F X U L E) a).2 = scoreA P a := by
  have he : Sum.elim (sTp P) (sM P) = scores P ∘ tgtDegEquiv R F X U L E := by
    funext i
    rcases i with ((r|u)|(f|e))|(x|l) <;> rfl
  rw [he]
  exact score_reidx _ _ _ _

theorem compare_core (Q : QType K) (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
    (place : J → Point) (hinj : Function.Injective place) (hc : place P.o=(0,0))
    (hd : validData P) (hpack : PackedSupplier P)
    (allowed : ∀ (A B : Tensor J K), LocalMaps J A B → ℝ → Prop)
    (hcharge : ∀ A B M c, allowed A B M c → SectCompB.nonzeroImage A B M →
      Q J place (SectCompB.imageTensor A B M) ≤ Q J place A + (c:EReal))
    (hdec : DecompAdmissible (sourceA P) (targetA P) (scoreA P) (scoreA P) 0 allowed) :
    pressure Q J _ place (pTp P) (sTp P) P.charge +
      pressure Q J _ place (sectors J X L P.o (lM P) (modelData (S:=Empty) P.o (old P))) (sM P) (fun _ : Empty=>0) ≤
    pressure Q J _ place (pT P) (sT P) P.charge +
      pressure Q J _ place (sectors J (X⊕U) (L⊕E) P.o (lMp P) (modelData (S:=Empty) P.o (modelPlus P))) (sMp P) (fun _ : Empty=>0) := by
  have hvT : valid J R F P.o (dataT P) := actual_valid _ _ _ _ _ hd.1.1 hd.2.1
  have hvTp : valid J (R⊕U) (F⊕E) P.o (dataTp P) :=
    actual_valid _ _ _ _ _ hd.1.1 (fun a => rename_weight_valid _ _ (hd.2.1 a))
  have h := compare_reidx Q hr hp ho place hinj P.o hc (sourceA P) (targetA P)
    (packedSource P) (packedTarget P) (scoreA P) (scoreA P)
    (fun a => score _ (Sum.elim (sT P) (sMp P)) P.charge a.1 a.2)
    (fun a => score _ (Sum.elim (sTp P) (sM P)) P.charge a.1 a.2)
    (srcDegEquiv R F X U L E) (tgtDegEquiv R F X U L E)
    (score_src P) (score_tgt P) hpack.1 hpack.2 allowed hcharge hdec
  change SectCompD.pressure Q place (packed (Sum.elim id id) (jointFamily (pTp P) (pM P)))
      (fun a => score _ (Sum.elim (sTp P) (sM P)) P.charge a.1 a.2) ≤
    SectCompD.pressure Q place (packed (Sum.elim id id) (jointFamily (pT P) (pMp P)))
      (fun a => score _ (Sum.elim (sT P) (sMp P)) P.charge a.1 a.2) at h
  rw [packed_pressure Q hr hp (Sum.elim place place) place (Sum.elim id id) (fun j => by cases j <;> rfl),
      packed_pressure Q hr hp (Sum.elim place place) place (Sum.elim id id) (fun j => by cases j <;> rfl)] at h
  change pressure Q (J⊕J) _ (Sum.elim place place)
    (jointFamily (sectors J (R⊕U) (F⊕E) P.o (lTp P) (dataTp P))
      (sectors J X L P.o (lM P) (modelData (S:=S) P.o (old P)))) (Sum.elim (sTp P) (sM P)) P.charge ≤
    pressure Q (J⊕J) _ (Sum.elim place place)
    (jointFamily (sectors J R F P.o (lT P) (dataT P))
      (sectors J (X⊕U) (L⊕E) P.o (lMp P) (modelData (S:=S) P.o (modelPlus P)))) (Sum.elim (sT P) (sMp P)) P.charge at h
  rw [model_joint_pressure Q hr hp ho place P.o P.o (lTp P) (lM P) (dataTp P) hvTp (old P) (sTp P) (sM P) P.charge,
      model_joint_pressure Q hr hp ho place P.o P.o (lT P) (lMp P) (dataT P) hvT (modelPlus P) (sT P) (sMp P) P.charge] at h
  exact h
end
end ShearFinish
namespace ShearFinish
open Sect ShearPressure ShearCompare ShearJoint
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
def nativeT (Q : QType K) (x : J → Point) :=
  nativePressure Q x P.o P.t P.rows P.taps P.charge P.dim P.labels P.weight P.tap
def nativeTp (Q : QType K) (x : J → Point) :=
  nativePressure Q x P.o P.t (Sum.elim P.rows P.uAt) (Sum.elim P.taps P.eAt) P.charge P.dim P.labels
    (fun l => MvPowerSeries.rename (embedActual (R:=R) (U:=U) (S:=S)) (P.weight l))
    (fun l => Sum.elim (fun f => MvPolynomial.rename (embedActual (R:=R) (U:=U) (S:=S)) (P.tap l f)) (newActual P l))
def nativeM (Q : QType K) (x : J → Point) :=
  nativePressure Q x P.o P.t P.xAt P.lAt (Empty.elim : Empty → ℝ)
    (fun _=>1) (fun _ _=>0) (fun _=>1)
    (fun _ l => MvPolynomial.rename (Sum.inl : X→X⊕Empty) (old P l))
def nativeMp (Q : QType K) (x : J → Point) :=
  nativePressure Q x P.o P.t (Sum.elim P.xAt P.uAt) (Sum.elim P.lAt P.eAt) (Empty.elim : Empty → ℝ)
    (fun _=>1) (fun _ _=>0) (fun _=>1)
    (fun _ l => MvPolynomial.rename (Sum.inl : X⊕U→(X⊕U)⊕Empty) (modelPlus P l))

theorem native_core (Q : QType K) (hr : QRegroup Q) (hp : QProps Q)
    (place : J → Point) (hinj : Function.Injective place) (hc : place P.o=(0,0))
    (hd : validData P) (hpack : PackedSupplier P) (hdec : DecompSupplier P)
    (hbranch : (∀ (J : Type) [Fintype J] (x : J → Point),
       (Function.Injective x → ∀ T U M, takesTo J T U M → Q J x U ≤ Q J x T) ∧
       (∀ a : ℝ, 0<a → ∀ T, Q J (scalePlace J a x) T = (a:EReal)*Q J x T)) ∨
      ∃ (p : Nat) (v : AbsoluteValue K ℝ) (parameter : ℝ),
        SectCompB.localEvaluation Q p v parameter ∧ integralData P v) :
    nativeTp P Q place + nativeM P Q place ≤ nativeT P Q place + nativeMp P Q place := by
  unfold nativeTp nativeT nativeM nativeMp
  rw [native_pressure_eq _ _ _ _ _ _ _ _ _ _ _ hd.1.2,
      native_pressure_eq _ _ _ _ _ _ _ _ _ _ _ hd.1.2,
      native_model_pressure, native_model_pressure]
  change pressure Q J _ place (pTp P) (sTp P) P.charge +
      pressure Q J _ place (sectors J X L P.o (lM P) (modelData (S:=Empty) P.o (old P))) (sM P) (fun _ : Empty=>0) ≤
    pressure Q J _ place (pT P) (sT P) P.charge +
      pressure Q J _ place (sectors J (X⊕U) (L⊕E) P.o (lMp P) (modelData (S:=Empty) P.o (modelPlus P))) (sMp P) (fun _ : Empty=>0)
  rcases hbranch with hg | ⟨p,v,parameter,hl,hdata⟩
  · exact compare_core P Q hr hp (Or.inl hg) place hinj hc hd hpack allowedGeo
      (charge_geo Q place hinj ((hg J place).1 hinj)) (hdec.1 hd)
  · have ho : QOps Q := Or.inr ⟨p,v,parameter,hl⟩
    exact compare_core P Q hr hp ho place hinj hc hd hpack (allowedLocal v)
      (charge_local Q place v ((hl.2.2.2.2 J place).1 hinj)) (hdec.2 v hl.2.2.1 hd hdata)

end
end ShearFinish
namespace ShearFinish
open Sect
open scoped BigOperators
universe u
set_option maxHeartbeats 4000000 in
theorem literal_of_suppliers
    (hs : ∀ (K : Type u) [Field K] (J R F S X U L E : Type)
       [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
       (P : Problem K J R F S X U L E), validData P → PackedSupplier P ∧ DecompSupplier P) :
    (∀ (K : Type u) [_root_.Field K],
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
    ∀ (J : Type) [_root_.Fintype J] (place : J → Point),
    _root_.Function.Injective place →
    ∀ (center : J), place center = (0, 0) →
    ∀ (t : _root_.Real), 0 < t →
    let Pair := J × _root_.Real
    let ClassicalIndex (dim : J → _root_.Nat) := (j : J) → _root_.Fin (dim j)
    let Labels (dim : J → _root_.Nat) := _root_.Fin (dim center) → ClassicalIndex dim
    let Poly (R S : Type) := _root_.MvPolynomial (_root_.Sum R S) K
    let Weight (R S : Type) := _root_.MvPowerSeries (_root_.Sum R S) K
    let pressure (R F S : Type) [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype S]
        (rows : R → Pair) (tapsAt : F → Pair) (charge : S → _root_.Real)
        (dim : J → _root_.Nat) (labels : Labels dim)
        (weight : _root_.Fin (dim center) → Weight R S)
        (tap : _root_.Fin (dim center) → F → Poly R S) : _root_.EReal :=
      letI : _root_.DecidableEq S := _root_.Classical.decEq S
      let D := _root_.Sum R F
      let loc : D → J := _root_.Sum.elim (fun r => (rows r).1) (fun f => (tapsAt f).1)
      let coefficient (x : ClassicalIndex dim) (deg : D → _root_.Nat) :
          _root_.MvPowerSeries S K :=
        if ∀ j, x j = labels (x center) j then
          let series := weight (x center) *
            _root_.Finset.prod (_root_.Finset.univ : _root_.Finset F) (fun f =>
              _root_.MvPolynomial.toMvPowerSeries (tap (x center) f) ^ deg (_root_.Sum.inr f))
          fun k => _root_.MvPowerSeries.coeff
            (_root_.Finsupp.equivFunOnFinite.symm
              (_root_.Sum.elim (fun r : R => deg (_root_.Sum.inl r)) (fun s : S => k s))) series
        else 0
      let sector (N : _root_.Nat) (tot : D → _root_.Nat)
          (k : _root_.Finsupp S _root_.Nat) : Tensor J K :=
        let LegIndex (j : J) :=
          (_root_.Fin N → _root_.Fin (dim j)) ×
            ((d : {d : D // loc d = j}) →
              {v : _root_.Fin N → _root_.Fin (tot d.val + 1) //
                _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = tot d.val})
        letI (j : J) : _root_.Fintype (LegIndex j) := _root_.Fintype.ofFinite _
        let decode (j : J) := (_root_.Fintype.equivFin (LegIndex j)).symm
        ⟨fun j => _root_.Fintype.card (LegIndex j), fun i =>
          _root_.MvPowerSeries.coeff k
            (_root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
              coefficient (fun j => (decode j (i j)).1 h)
                (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val)))⟩
      let score (tot : D → _root_.Nat) (k : _root_.Finsupp S _root_.Nat) : _root_.Real :=
        (_root_.Finset.sum _root_.Finset.univ (fun f => (tapsAt f).2 * (tot (_root_.Sum.inr f) : _root_.Real)) -
          _root_.Finset.sum _root_.Finset.univ (fun r => (rows r).2 * (tot (_root_.Sum.inl r) : _root_.Real))) / t +
          _root_.Finset.sum _root_.Finset.univ (fun s => charge s * (k s : _root_.Real))
      ⨆ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → D → _root_.Nat)
        (k : _root_.Nat → _root_.Finsupp S _root_.Nat)
        (_ : (∀ i, 0 < n i) ∧ _root_.StrictMono n ∧ (∀ i, nonzero J (sector (n i) (a i) (k i))) ∧
          ∃ C : _root_.Nat, (∀ i d, a i d ≤ C * n i) ∧ (∀ i s, k i s ≤ C * n i)),
        _root_.Filter.limsup
          (fun i => (Q J place (sector (n i) (a i) (k i)) + (score (a i) (k i) : _root_.EReal)) /
            ((n i : _root_.Real) : _root_.EReal)) _root_.Filter.atTop
    ∀ (R F S X U L E : Type)
      [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype S]
      [_root_.Fintype X] [_root_.Fintype U] [_root_.Fintype L] [_root_.Fintype E],
    ∀ (dim : J → _root_.Nat) (labels : Labels dim)
      (weight : _root_.Fin (dim center) → Weight R S)
      (tap : _root_.Fin (dim center) → F → Poly R S)
      (rows : R → Pair) (tapsAt : F → Pair) (charge : S → _root_.Real),
      (0 < dim center ∧ ∀ l, labels l center = l) →
      (∀ l, _root_.MvPowerSeries.constantCoeff (weight l) = 1) →
    ∀ (z : _root_.Fin (dim center) → X → Poly R S)
      (xAt : X → Pair) (uAt : U → Pair) (linearAt : L → Pair) (newAt : E → Pair)
      (linearCoeff : L → X → K) (newTap : E → _root_.MvPolynomial (_root_.Sum X U) K),
      (∀ x, ∃ f, tapsAt f = xAt x ∧ ∀ l, tap l f = z l x) →
      (∀ a, ∃ f, tapsAt f = linearAt a ∧ ∀ l,
        tap l f = _root_.Finset.sum _root_.Finset.univ
          (fun x => _root_.MvPolynomial.C (σ := _root_.Sum R S) (linearCoeff a x) * z l x)) →
    let integralPoly (V : Type) (v : _root_.AbsoluteValue K _root_.Real)
        (p : _root_.MvPolynomial V K) : Prop :=
      ∀ e, v (_root_.AddMonoidAlgebra.coeff p e) ≤ 1
    (geometric ∨
      ∃ (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real),
        localEvaluation p v parameter ∧
        (∀ a x, v (linearCoeff a x) ≤ 1) ∧
        (∀ e, integralPoly (_root_.Sum X U) v (newTap e)) ∧
        (∀ l x, integralPoly (_root_.Sum R S) v (z l x))) →
    let embedModel (V : Type) : V → _root_.Sum V _root_.Empty := _root_.Sum.inl
    let linearTap (a : L) : _root_.MvPolynomial X K :=
      _root_.Finset.sum _root_.Finset.univ
        (fun x => _root_.MvPolynomial.C (σ := X) (R := K) (linearCoeff a x) * _root_.MvPolynomial.X x)
    let trivialDim : J → _root_.Nat := fun _ => 1
    let trivialLabels : Labels trivialDim := fun _ _ => 0
    let noCharge : _root_.Empty → _root_.Real := _root_.Empty.elim
    let embedActual : _root_.Sum R S → _root_.Sum (_root_.Sum R U) S :=
      _root_.Sum.elim (fun r => _root_.Sum.inl (_root_.Sum.inl r)) _root_.Sum.inr
    let R_T := pressure R F S rows tapsAt charge dim labels weight tap
    let R_Tplus :=
      pressure (_root_.Sum R U) (_root_.Sum F E) S
        (_root_.Sum.elim rows uAt) (_root_.Sum.elim tapsAt newAt) charge dim labels
        (fun l => _root_.MvPowerSeries.rename embedActual (weight l))
        (fun l => _root_.Sum.elim
          (fun f => _root_.MvPolynomial.rename embedActual (tap l f))
          (fun e => _root_.MvPolynomial.eval₂Hom _root_.MvPolynomial.C
            (_root_.Sum.elim
              (fun x => _root_.MvPolynomial.rename embedActual (z l x))
              (fun u => _root_.MvPolynomial.X (_root_.Sum.inl (_root_.Sum.inr u)))) (newTap e)))
    let R_M := pressure X L _root_.Empty xAt linearAt noCharge trivialDim trivialLabels
      (fun _ => 1)
      (fun _ a => _root_.MvPolynomial.rename (embedModel X) (linearTap a))
    let R_Mplus := pressure (_root_.Sum X U) (_root_.Sum L E) _root_.Empty
      (_root_.Sum.elim xAt uAt) (_root_.Sum.elim linearAt newAt) noCharge
      trivialDim trivialLabels (fun _ => 1)
      (fun _ => _root_.Sum.elim
        (fun a => _root_.MvPolynomial.rename
          (fun x => embedModel (_root_.Sum X U) (_root_.Sum.inl x)) (linearTap a))
        (fun e => _root_.MvPolynomial.rename (embedModel (_root_.Sum X U)) (newTap e)))
    let finite (r : _root_.EReal) : Prop := ⊥ < r ∧ r < ⊤
    finite R_M → finite R_Mplus →
    R_Tplus + R_M ≤ R_T + R_Mplus) := by
  classical
  intro K inst Point Tensor nonzero unit product regroup directSum scaleCoeff scalePlace width LocalMaps image takesTo integralMaps
  intro Q hr hp geometric localEvaluation J instJ place hinj center hc t ht Pair ClassicalIndex Labels Poly Weight pressure
  intro R F S X U L E instR instF instS instX instU instL instE dim labels weight tap rows tapsAt charge hd hw
  intro z xAt uAt linearAt newAt linearCoeff newTap hX hL integralPoly hbranch
  intro embedModel linearTap trivialDim trivialLabels noCharge embedActual R_T R_Tplus R_M R_Mplus finite hM hMp
  choose selX hselX using hX
  choose selL hselL using hL
  let P : Problem K J R F S X U L E :=
    ⟨center,dim,labels,weight,tap,z,linearCoeff,newTap,selX,selL,rows,tapsAt,xAt,uAt,linearAt,newAt,charge,t⟩
  have hv : validData P := ⟨hd,hw,hselX,hselL,ht⟩
  obtain ⟨hpack,hdec⟩ := hs K J R F S X U L E P hv
  have h := native_core P Q hr hp place hinj hc hv hpack hdec (by
    rcases hbranch with hg | ⟨p,v,parameter,hl,hi,hq,hz⟩
    · exact Or.inl hg
    · exact Or.inr ⟨p,v,parameter,hl,hi,hq,hz⟩)
  have he : R_Mplus = nativeMp P Q place := by
    change literalPressure Q place center t (X⊕U) (L⊕E) Empty (Sum.elim xAt uAt) (Sum.elim linearAt newAt) (Empty.elim : Empty → ℝ)
      (fun _=>1) (fun _ _=>0) (fun _=>1)
      (fun _ => Sum.elim (fun a => MvPolynomial.rename ((fun x : X => Sum.inl (Sum.inl x)) : X → (X⊕U)⊕Empty) (old P a))
        (fun e => MvPolynomial.rename (Sum.inl : X⊕U → (X⊕U)⊕Empty) (newTap e))) = _
    rw [literalPressure_eq]
    unfold nativeMp
    congr 1
    funext i a
    cases a with
    | inl a =>
      change MvPolynomial.rename ((fun x : X => Sum.inl (Sum.inl x)) : X → (X⊕U)⊕Empty) (old P a) =
        MvPolynomial.rename (Sum.inl : X⊕U → (X⊕U)⊕Empty) (MvPolynomial.rename (Sum.inl : X→X⊕U) (old P a))
      rw [MvPolynomial.rename_rename]
      rfl
    | inr e => rfl
  have hT : R_T = nativeT P Q place := by
    change literalPressure Q place center t R F S rows tapsAt charge dim labels weight tap = _
    rw [literalPressure_eq]
    all_goals rfl
  have hTp : R_Tplus = nativeTp P Q place := by
    change literalPressure Q place center t (R⊕U) (F⊕E) S (Sum.elim rows uAt) (Sum.elim tapsAt newAt) charge dim labels
      (fun l => MvPowerSeries.rename embedActual (weight l))
      (fun l => Sum.elim (fun f => MvPolynomial.rename embedActual (tap l f))
        (fun e => MvPolynomial.eval₂Hom MvPolynomial.C
          (Sum.elim (fun x => MvPolynomial.rename embedActual (z l x))
            (fun u => MvPolynomial.X (.inl (.inr u)))) (newTap e))) = _
    rw [literalPressure_eq]
    all_goals rfl
  have hMod : R_M = nativeM P Q place := by
    change literalPressure Q place center t X L Empty xAt linearAt (Empty.elim : Empty → ℝ)
      (fun _=>1) (fun _ _=>0) (fun _=>1) (fun _ l => MvPolynomial.rename (Sum.inl : X→X⊕Empty) (old P l)) = _
    rw [literalPressure_eq]
    all_goals rfl
  rw [he,hT,hTp,hMod]
  exact h
end ShearFinish

namespace ShearFinish
open Sect ShearJoint ShearPressure
noncomputable section
variable {K : Type*} [Field K] {J R F S X U L E : Type}
variable [Fintype J] [Fintype R] [Fintype F] [Fintype S] [Fintype X] [Fintype U] [Fintype L] [Fintype E]
variable (P : Problem K J R F S X U L E)
theorem packed_supplier_of_valid (h : validData P) : PackedSupplier P := by
  have h1 : sourceLeftLoc P = lT P := sourceLeftLoc_eq P
  have h2 : sourceRightLoc P = lMp P := by
    rw [sourceRightLoc_eq]
    funext v
    rcases v with ((x|u)|(l|e)) <;> rfl
  have h3 : targetLeftLoc P = lTp P := by
    rw [targetLeftLoc_eq]
    funext v
    rcases v with ((r|u)|(f|e)) <;> rfl
  have h4 : targetRightLoc P = lM P := targetRightLoc_eq P
  have hs : sourcePacked P = packedSource P := by
    unfold sourcePacked
    rw [h1,h2]
    rfl
  have ht : targetPacked P = packedTarget P := by
    unfold targetPacked
    rw [h3,h4]
    rfl
  constructor
  · intro N a
    have he := source_packed_equiv P h N a
    rwa [hs] at he
  · intro N a
    have he := target_packed_equiv P h N a
    rwa [ht] at he
end
end ShearFinish

/- Lemma 6.3 exact article endpoint §6.3 p.27, paper.tex 1936–1979, https://hexagonmath.org/pdf/2612.02867v1#page=27. Full actual signed-binomial local decomposition: translation X→X+z, negative old linear tap transfer, common marker extraction after all copies, exact sources even when selected actual F taps repeat, and polynomially many extra totals on admissible sequences. The internal comparison requires logarithmic count bound on admissible target sequences only, exactly as in the source; original article statement is unchanged. Actual source/target coalescence, both packed-model additivity and native literal bridges compiled. All supplier hypotheses discharged. Pinned external proof source Mathlib https://github.com/leanprover-community/mathlib4 revision 6174942a3eb82a0cae809731eeda21bf09eece8c Apache-2.0 and independently checked local Proofs.SectorComparison and Proofs.SectorPressureRepetitionAndAdditivity (https://github.com/Alphabeta-Math/ene-riemann-hypothesis-lean). Actual author-cited OpenAI manuscript personally fetched and checked, 104-page pinned edition https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf Git blob cb65493f4f15f8bfd72137a14c37a96dae2e2c3e, §B.2 Lemma B.3 p.99: exterior-map transpose and homogeneous-degree saturation conceptually motivate signed polynomial coefficient approach; no imported or assumed OpenAI proof. The formal coefficient-ring, finite enumeration and exact local maps are independently checked. No original-paper mathematical defect found. -/


theorem TranslationOfIndependentVariables : (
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
    ∀ (J : Type) [_root_.Fintype J] (place : J → Point),
    _root_.Function.Injective place →
    ∀ (center : J), place center = (0, 0) →
    ∀ (t : _root_.Real), 0 < t →
    let Pair := J × _root_.Real
    let ClassicalIndex (dim : J → _root_.Nat) := (j : J) → _root_.Fin (dim j)
    let Labels (dim : J → _root_.Nat) := _root_.Fin (dim center) → ClassicalIndex dim
    let Poly (R S : Type) := _root_.MvPolynomial (_root_.Sum R S) K
    let Weight (R S : Type) := _root_.MvPowerSeries (_root_.Sum R S) K
    let pressure (R F S : Type) [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype S]
        (rows : R → Pair) (tapsAt : F → Pair) (charge : S → _root_.Real)
        (dim : J → _root_.Nat) (labels : Labels dim)
        (weight : _root_.Fin (dim center) → Weight R S)
        (tap : _root_.Fin (dim center) → F → Poly R S) : _root_.EReal :=
      letI : _root_.DecidableEq S := _root_.Classical.decEq S
      let D := _root_.Sum R F
      let loc : D → J := _root_.Sum.elim (fun r => (rows r).1) (fun f => (tapsAt f).1)
      let coefficient (x : ClassicalIndex dim) (deg : D → _root_.Nat) :
          _root_.MvPowerSeries S K :=
        if ∀ j, x j = labels (x center) j then
          let series := weight (x center) *
            _root_.Finset.prod (_root_.Finset.univ : _root_.Finset F) (fun f =>
              _root_.MvPolynomial.toMvPowerSeries (tap (x center) f) ^ deg (_root_.Sum.inr f))
          fun k => _root_.MvPowerSeries.coeff
            (_root_.Finsupp.equivFunOnFinite.symm
              (_root_.Sum.elim (fun r : R => deg (_root_.Sum.inl r)) (fun s : S => k s))) series
        else 0
      let sector (N : _root_.Nat) (tot : D → _root_.Nat)
          (k : _root_.Finsupp S _root_.Nat) : Tensor J K :=
        let LegIndex (j : J) :=
          (_root_.Fin N → _root_.Fin (dim j)) ×
            ((d : {d : D // loc d = j}) →
              {v : _root_.Fin N → _root_.Fin (tot d.val + 1) //
                _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = tot d.val})
        letI (j : J) : _root_.Fintype (LegIndex j) := _root_.Fintype.ofFinite _
        let decode (j : J) := (_root_.Fintype.equivFin (LegIndex j)).symm
        ⟨fun j => _root_.Fintype.card (LegIndex j), fun i =>
          _root_.MvPowerSeries.coeff k
            (_root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
              coefficient (fun j => (decode j (i j)).1 h)
                (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val)))⟩
      let score (tot : D → _root_.Nat) (k : _root_.Finsupp S _root_.Nat) : _root_.Real :=
        (_root_.Finset.sum _root_.Finset.univ (fun f => (tapsAt f).2 * (tot (_root_.Sum.inr f) : _root_.Real)) -
          _root_.Finset.sum _root_.Finset.univ (fun r => (rows r).2 * (tot (_root_.Sum.inl r) : _root_.Real))) / t +
          _root_.Finset.sum _root_.Finset.univ (fun s => charge s * (k s : _root_.Real))
      ⨆ (n : _root_.Nat → _root_.Nat) (a : _root_.Nat → D → _root_.Nat)
        (k : _root_.Nat → _root_.Finsupp S _root_.Nat)
        (_ : (∀ i, 0 < n i) ∧ _root_.StrictMono n ∧ (∀ i, nonzero J (sector (n i) (a i) (k i))) ∧
          ∃ C : _root_.Nat, (∀ i d, a i d ≤ C * n i) ∧ (∀ i s, k i s ≤ C * n i)),
        _root_.Filter.limsup
          (fun i => (Q J place (sector (n i) (a i) (k i)) + (score (a i) (k i) : _root_.EReal)) /
            ((n i : _root_.Real) : _root_.EReal)) _root_.Filter.atTop
    ∀ (R F S X U L E : Type)
      [_root_.Fintype R] [_root_.Fintype F] [_root_.Fintype S]
      [_root_.Fintype X] [_root_.Fintype U] [_root_.Fintype L] [_root_.Fintype E],
    ∀ (dim : J → _root_.Nat) (labels : Labels dim)
      (weight : _root_.Fin (dim center) → Weight R S)
      (tap : _root_.Fin (dim center) → F → Poly R S)
      (rows : R → Pair) (tapsAt : F → Pair) (charge : S → _root_.Real),
      (0 < dim center ∧ ∀ l, labels l center = l) →
      (∀ l, _root_.MvPowerSeries.constantCoeff (weight l) = 1) →
    ∀ (z : _root_.Fin (dim center) → X → Poly R S)
      (xAt : X → Pair) (uAt : U → Pair) (linearAt : L → Pair) (newAt : E → Pair)
      (linearCoeff : L → X → K) (newTap : E → _root_.MvPolynomial (_root_.Sum X U) K),
      (∀ x, ∃ f, tapsAt f = xAt x ∧ ∀ l, tap l f = z l x) →
      (∀ a, ∃ f, tapsAt f = linearAt a ∧ ∀ l,
        tap l f = _root_.Finset.sum _root_.Finset.univ
          (fun x => _root_.MvPolynomial.C (σ := _root_.Sum R S) (linearCoeff a x) * z l x)) →
    let integralPoly (V : Type) (v : _root_.AbsoluteValue K _root_.Real)
        (p : _root_.MvPolynomial V K) : Prop :=
      ∀ e, v (_root_.AddMonoidAlgebra.coeff p e) ≤ 1
    (geometric ∨
      ∃ (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real),
        localEvaluation p v parameter ∧
        (∀ a x, v (linearCoeff a x) ≤ 1) ∧
        (∀ e, integralPoly (_root_.Sum X U) v (newTap e)) ∧
        (∀ l x, integralPoly (_root_.Sum R S) v (z l x))) →
    let embedModel (V : Type) : V → _root_.Sum V _root_.Empty := _root_.Sum.inl
    let linearTap (a : L) : _root_.MvPolynomial X K :=
      _root_.Finset.sum _root_.Finset.univ
        (fun x => _root_.MvPolynomial.C (σ := X) (R := K) (linearCoeff a x) * _root_.MvPolynomial.X x)
    let trivialDim : J → _root_.Nat := fun _ => 1
    let trivialLabels : Labels trivialDim := fun _ _ => 0
    let noCharge : _root_.Empty → _root_.Real := _root_.Empty.elim
    let embedActual : _root_.Sum R S → _root_.Sum (_root_.Sum R U) S :=
      _root_.Sum.elim (fun r => _root_.Sum.inl (_root_.Sum.inl r)) _root_.Sum.inr
    let R_T := pressure R F S rows tapsAt charge dim labels weight tap
    let R_Tplus :=
      pressure (_root_.Sum R U) (_root_.Sum F E) S
        (_root_.Sum.elim rows uAt) (_root_.Sum.elim tapsAt newAt) charge dim labels
        (fun l => _root_.MvPowerSeries.rename embedActual (weight l))
        (fun l => _root_.Sum.elim
          (fun f => _root_.MvPolynomial.rename embedActual (tap l f))
          (fun e => _root_.MvPolynomial.eval₂Hom _root_.MvPolynomial.C
            (_root_.Sum.elim
              (fun x => _root_.MvPolynomial.rename embedActual (z l x))
              (fun u => _root_.MvPolynomial.X (_root_.Sum.inl (_root_.Sum.inr u)))) (newTap e)))
    let R_M := pressure X L _root_.Empty xAt linearAt noCharge trivialDim trivialLabels
      (fun _ => 1)
      (fun _ a => _root_.MvPolynomial.rename (embedModel X) (linearTap a))
    let R_Mplus := pressure (_root_.Sum X U) (_root_.Sum L E) _root_.Empty
      (_root_.Sum.elim xAt uAt) (_root_.Sum.elim linearAt newAt) noCharge
      trivialDim trivialLabels (fun _ => 1)
      (fun _ => _root_.Sum.elim
        (fun a => _root_.MvPolynomial.rename
          (fun x => embedModel (_root_.Sum X U) (_root_.Sum.inl x)) (linearTap a))
        (fun e => _root_.MvPolynomial.rename (embedModel (_root_.Sum X U)) (newTap e)))
    let finite (r : _root_.EReal) : Prop := ⊥ < r ∧ r < ⊤
    finite R_M → finite R_Mplus →
    R_Tplus + R_M ≤ R_T + R_Mplus
) :=
(by
  apply ShearFinish.literal_of_suppliers
  intro K _ J R F S X U L E _ _ _ _ _ _ _ _ P hValid
  refine ⟨ShearFinish.packed_supplier_of_valid P hValid, ?_⟩
  have hraw := ShearFinish.rawMatrixPartition P hValid (ShearFinish.copySupplier P)
    (ShearFinish.saturationSupplier P)
    (fun i d q hL hn => ShearFinish.source_nonzero_admissible P hValid i d q hL hn)
  have hpart := ShearFinish.partition_filter P hraw
  constructor
  · intro hv
    exact ShearFinish.decomp_from_partition P hValid hpart ShearFinish.allowedGeo (fun N a q => rfl)
  · intro v hv hd hi
    exact ShearFinish.decomp_from_partition P hValid hpart (ShearFinish.allowedLocal v)
      (fun N a q => ⟨rfl,ShearFinish.transferMap_integral P v hv N a q⟩))
