import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Polygon.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Topology

set_option maxHeartbeats 2000000

/- Source §12.4 p57, lines 4234–4242: regular-level crossings of the two monotone boundary chains, then equality of support functions. We justify the planar crossing bound by a supporting functional, then use finite cyclic variation via measure of disjoint ascending intervals, and compact convex separation for support equality. OpenAI Price/Joint/Convex.lean at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Git blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa; Apache-2.0 license blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64), checked by helpers from actual source, is only strategic inspiration for affine interpolation and convex geometry; its layout-price results furnish no proof here. No imported OpenAI code. -/

open Set
namespace PolygonFrontier
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev dot (x y : Plane) := @inner ℝ Plane inferInstance x y

theorem coords_eq (x y : Plane) (i j : Fin 2) (hij : i ≠ j) :
    dot x y = x i * y i + x j * y j := by
  change @inner ℝ Plane inferInstance x y = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

theorem scalar_zero_of_sandwich (k l dm dp fm fp : ℝ)
    (hdm : dm < 0) (hdp : 0 < dp) (hfm : fm ≤ 0) (hfp : fp ≤ 0)
    (hm : k * dm = l * fm) (hp : k * dp = l * fp) : k = 0 := by
  obtain hl | hl := le_or_gt 0 l
  · have hmn := mul_nonpos_of_nonneg_of_nonpos hl hfm
    have hpn := mul_nonpos_of_nonneg_of_nonpos hl hfp
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have := mul_pos_of_neg_of_neg hk hdm
      linarith
    · exact hk
    · have := mul_pos hk hdp
      linarith
  · have hmn := mul_nonneg_of_nonpos_of_nonpos hl.le hfm
    have hpn := mul_nonneg_of_nonpos_of_nonpos hl.le hfp
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have := mul_neg_of_neg_of_pos hk hdp
      linarith
    · exact hk
    · have := mul_neg_of_pos_of_neg hk hdm
      linarith

theorem ordered_frontier_impossible {K : Set Plane} (hK : Convex ℝ K)
    (hn : (interior K).Nonempty)
    {u xminus xplus a b c : Plane} {t : ℝ}
    (hm : xminus ∈ K) (hp : xplus ∈ K)
    (hmval : dot xminus u < t) (hpval : t < dot xplus u)
    (ha : a ∈ closure K) (hb : b ∉ interior K) (hc : c ∈ closure K)
    (haval : dot a u = t) (hbval : dot b u = t) (hcval : dot c u = t)
    (i j : Fin 2) (hij : i ≠ j) (hui : u i ≠ 0)
    (hab : a j < b j) (hbc : b j < c j) : False := by
  obtain ⟨f, hf, hsup⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hb hn
  have hsup' : ∀ z ∈ closure K, f z ≤ f b := by
    intro z hz
    exact closure_minimal (fun z hz => hsup z hz)
      (isClosed_Iic.preimage f.continuous) hz
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hfv (z : Plane) : f z = dot v z :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := z) (y := f)).symm
  have hv : v ≠ 0 := by
    intro h
    apply hf
    have h' := congrArg (InnerProductSpace.toDual ℝ Plane) h
    simpa [v] using h'
  have hcform (z : Plane) : f z = v i * z i + v j * z j := by
    rw [hfv, coords_eq _ _ i j hij]
  have huform (z : Plane) : dot z u = z i * u i + z j * u j :=
    coords_eq _ _ i j hij
  have mul_identity (z : Plane) (hz : dot z u = t) :
      (v j * u i - v i * u j) * (z j - b j) = u i * (f z - f b) := by
    rw [hcform z, hcform b]
    have hz' := hz.trans hbval.symm
    rw [huform z, huform b] at hz'
    linear_combination -v i * hz'
  have hdet := scalar_zero_of_sandwich (v j * u i - v i * u j) (u i)
    (a j - b j) (c j - b j) (f a - f b) (f c - f b)
    (sub_neg.mpr hab) (sub_pos.mpr hbc) (sub_nonpos.mpr (hsup' a ha))
    (sub_nonpos.mpr (hsup' c hc)) (mul_identity a haval) (mul_identity c hcval)
  have side_identity (z : Plane) :
      v i * (dot z u - t) = u i * (f z - f b) := by
    rw [← hbval, huform z, huform b, hcform z, hcform b]
    linear_combination -(z j - b j) * hdet
  have hvi := scalar_zero_of_sandwich (v i) (u i)
    (dot xminus u - t) (dot xplus u - t)
    (f xminus - f b) (f xplus - f b)
    (sub_neg.mpr hmval) (sub_pos.mpr hpval) (sub_nonpos.mpr (hsup xminus hm))
    (sub_nonpos.mpr (hsup xplus hp)) (side_identity xminus) (side_identity xplus)
  have hvj : v j = 0 := by
    have h := hdet
    rw [hvi, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hui
  apply hv
  ext k
  have hk : k = i ∨ k = j := by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
  rcases hk with rfl | rfl
  · exact hvi
  · exact hvj

theorem three_level_frontier_impossible {K : Set Plane} (hK : Convex ℝ K)
    (hn : (interior K).Nonempty)
    {u xminus xplus a b c : Plane} {t : ℝ}
    (hu : ‖u‖ = 1)
    (hm : xminus ∈ K) (hp : xplus ∈ K)
    (hmval : dot xminus u < t) (hpval : t < dot xplus u)
    (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hc : c ∈ frontier K)
    (haval : dot a u = t) (hbval : dot b u = t) (hcval : dot c u = t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hu' : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  obtain ⟨i, j, hij, hui⟩ : ∃ i j : Fin 2, i ≠ j ∧ u i ≠ 0 := by
    by_cases h : u 0 = 0
    · refine ⟨1, 0, by decide, ?_⟩
      intro h'
      apply hu'
      ext k
      fin_cases k
      · exact h
      · exact h'
    · exact ⟨0, 1, by decide, h⟩
  have injective_on_level (x y : Plane) (hx : dot x u = t)
      (hy : dot y u = t) (hxy : x j = y j) : x = y := by
    have h := hx.trans hy.symm
    rw [coords_eq _ _ i j hij, coords_eq _ _ i j hij, hxy] at h
    have h0 : (x i - y i) * u i = 0 := by linarith only [h]
    have hi : x i = y i := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hui)
    ext k
    have hk : k = i ∨ k = j := by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
    rcases hk with rfl | rfl
    · exact hi
    · exact hxy
  have hab' : a j ≠ b j := fun h => hab (injective_on_level a b haval hbval h)
  have hac' : a j ≠ c j := fun h => hac (injective_on_level a c haval hcval h)
  have hbc' : b j ≠ c j := fun h => hbc (injective_on_level b c hbval hcval h)
  have hordered (x y z : Plane)
      (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hz : z ∈ frontier K)
      (hxv : dot x u = t) (hyv : dot y u = t) (hzv : dot z u = t)
      (hxy : x j < y j) (hyz : y j < z j) : False := by
    exact ordered_frontier_impossible hK hn hm hp hmval hpval
      (frontier_subset_closure hx) hy.2 (frontier_subset_closure hz)
      hxv hyv hzv i j hij hui hxy hyz
  rcases lt_or_gt_of_ne hab' with h | h
  · rcases lt_or_gt_of_ne hbc' with h' | h'
    · exact hordered a b c ha hb hc haval hbval hcval h h'
    · rcases lt_or_gt_of_ne hac' with h'' | h''
      · exact hordered a c b ha hc hb haval hcval hbval h'' h'
      · exact hordered c a b hc ha hb hcval haval hbval h'' h
  · rcases lt_or_gt_of_ne hac' with h' | h'
    · exact hordered b a c hb ha hc hbval haval hcval h h'
    · rcases lt_or_gt_of_ne hbc' with h'' | h''
      · exact hordered b c a hb hc ha hbval hcval haval h'' h'
      · exact hordered c b a hc hb ha hcval hbval haval h'' h


end
end PolygonFrontier


open Set
open scoped InnerProductSpace
namespace PolygonCross

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma functional_eq_endpoints {K : Set Plane} {a b p : Plane}
    (f : StrongDual ℝ Plane) (hs : ∀ x ∈ K, f x ≤ f p)
    (ha : a ∈ K) (hb : b ∈ K) (hp : p ∈ openSegment ℝ a b) :
    f a = f p ∧ f b = f p := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  have hval : f (AffineMap.lineMap a b t) = (1-t)*f a + t*f b := by
    simp [AffineMap.lineMap_apply_module, smul_eq_mul]
  have hsa := hs a ha
  have hsb := hs b hb
  have hz : 0 < 1-t := by linarith
  constructor
  · by_contra! hn
    have hlt : f a < f (AffineMap.lineMap a b t) := lt_of_le_of_ne hsa hn
    have hh := mul_pos hz (sub_pos.mpr hlt)
    have hh' := mul_nonneg ht0.le (sub_nonneg.mpr hsb)
    nlinarith
  · by_contra! hn
    have hlt : f b < f (AffineMap.lineMap a b t) := lt_of_le_of_ne hsb hn
    have hh := mul_pos ht0 (sub_pos.mpr hlt)
    have hh' := mul_nonneg hz.le (sub_nonneg.mpr hsa)
    nlinarith

lemma on_support_line (f : StrongDual ℝ Plane) (hf : f ≠ 0)
    {a b c : Plane} (hab : a ≠ b) (hba : f b = f a) (hca : f c = f a) :
    ∃ r : ℝ, c = a + r • (b - a) := by
  let g : Plane →ₗ[ℝ] ℝ := f.toLinearMap
  have hg : g ≠ 0 := by
    intro h
    apply hf
    ext x
    simpa [g] using LinearMap.congr_fun h x
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hg
  have hk : Module.finrank ℝ (LinearMap.ker g) = 1 := by
    have hh : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [hh] at hker
    omega
  have hmem : b-a ∈ LinearMap.ker g := by
    simpa [g, map_sub, LinearMap.mem_ker] using sub_eq_zero.mpr hba
  have hs : LinearMap.ker g = ℝ ∙ (b-a) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hk hmem (sub_ne_zero.mpr hab.symm)
  have hc : c-a ∈ LinearMap.ker g := by
    simpa [g, map_sub, LinearMap.mem_ker] using sub_eq_zero.mpr hca
  rw [hs] at hc
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
  refine ⟨r, ?_⟩
  rw [hr]
  abel

lemma support_extreme_pair {K : Set Plane} (f : StrongDual ℝ Plane) (hf : f ≠ 0)
    {a b c : Plane}
    (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hc : c ∈ K.extremePoints ℝ) (hab : a ≠ b)
    (hba : f b = f a) (hca : f c = f a) : c = a ∨ c = b := by
  obtain ⟨r, hr⟩ := on_support_line f hf hab hba hca
  have haK := (mem_extremePoints.mp ha).1
  have hbK := (mem_extremePoints.mp hb).1
  have hcK := (mem_extremePoints.mp hc).1
  by_cases h0 : r = 0
  · left; simp [h0] at hr; exact hr
  by_cases h1 : r = 1
  · right; rw [h1, one_smul] at hr; simpa only [add_sub_cancel] using hr
  exfalso
  by_cases hrneg : r < 0
  · let t := -r / (1-r)
    have ht : t ∈ Ioo (0:ℝ) 1 := by
      have hh : 0 < 1-r := by linarith
      constructor
      · exact div_pos (by linarith) hh
      · exact (div_lt_one hh).2 (by linarith)
    have hcoef : (1-t)*r+t = 0 := by
      dsimp [t]
      field_simp
      ring
    have hlin : AffineMap.lineMap c b t = a := by
      rw [AffineMap.lineMap_apply_module, hr]
      calc
        (1-t) • (a + r • (b-a)) + t • b = a + ((1-t)*r+t) • (b-a) := by module
        _ = a := by simp [hcoef]
    have hmem := lineMap_mem_openSegment ℝ c b ht
    rw [hlin] at hmem
    exact hab ((mem_extremePoints.mp ha).2 c hcK b hbK hmem).2.symm
  · have hrpos : 0 < r := lt_of_le_of_ne (le_of_not_gt hrneg) (Ne.symm h0)
    by_cases hrlt : r < 1
    · have hl : AffineMap.lineMap a b r = c := by
        rw [AffineMap.lineMap_apply_module', hr]
        abel
      have hm := lineMap_mem_openSegment ℝ a b (show r ∈ Ioo (0:ℝ) 1 from ⟨hrpos, hrlt⟩)
      rw [hl] at hm
      obtain ⟨hca', hcb'⟩ := (mem_extremePoints.mp hc).2 a haK b hbK hm
      exact hab (hca'.trans hcb'.symm)
    · have hrgt : 1 < r := lt_of_le_of_ne (le_of_not_gt hrlt) (Ne.symm h1)
      let t := 1/r
      have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos one_pos hrpos, (div_lt_one hrpos).2 hrgt⟩
      have hcoef : t*r = 1 := by dsimp [t]; field_simp
      have hl : AffineMap.lineMap a c t = b := by
        rw [AffineMap.lineMap_apply_module, hr]
        calc
          (1-t) • a + t • (a+r • (b-a)) = a+(t*r) • (b-a) := by module
          _ = b := by simp [hcoef]
      have hm := lineMap_mem_openSegment ℝ a c ht
      rw [hl] at hm
      exact hab ((mem_extremePoints.mp hb).2 a haK c hcK hm).1

lemma segment_pair_eq {K : Set Plane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty)
    {a b c d p : Plane}
    (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hc : c ∈ K.extremePoints ℝ) (hd : d ∈ K.extremePoints ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hp : p ∉ interior K) (hpab : p ∈ openSegment ℝ a b)
    (hpcd : p ∈ openSegment ℝ c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain ⟨f,hf,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hp hint
  obtain ⟨haf,hbf⟩ := functional_eq_endpoints f hs (extremePoints_subset ha) (extremePoints_subset hb) hpab
  obtain ⟨hcf,hdf⟩ := functional_eq_endpoints f hs (extremePoints_subset hc) (extremePoints_subset hd) hpcd
  rcases support_extreme_pair f hf ha hb hc hab (hbf.trans haf.symm) (hcf.trans haf.symm) with hc' | hc'
  · rcases support_extreme_pair f hf ha hb hd hab (hbf.trans haf.symm) (hdf.trans haf.symm) with hd' | hd'
    · exact (hcd (hc'.trans hd'.symm)).elim
    · exact Or.inl ⟨hc'.symm,hd'.symm⟩
  · rcases support_extreme_pair f hf ha hb hd hab (hbf.trans haf.symm) (hdf.trans haf.symm) with hd' | hd'
    · exact Or.inr ⟨hd'.symm,hc'.symm⟩
    · exact (hcd (hc'.trans hd'.symm)).elim

lemma vertex_count_ge_three {n : ℕ} (v : Fin n → Plane) (i : Fin n)
    (hint : (interior (convexHull ℝ (range v))).Nonempty) : 3 ≤ n := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have htop := affineSpan_eq_top_of_nonempty_interior hint
  have hspan : vectorSpan ℝ (range v) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have h := finrank_vectorSpan_range_add_one_le ℝ v
  rw [hspan, finrank_top] at h
  simpa [Plane] using h

lemma rotate_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  letI := i.neZero
  intro h
  have h1 := congrArg Fin.val h
  simp only [finRotate_apply, Fin.val_add, Fin.val_one'] at h1
  have hval := i.isLt
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at h1
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at h1
    by_cases h2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at h1
      omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (show 1 < n by omega)] at h1
    omega

lemma edge_points_injective {n : ℕ} (poly : Polygon Plane n)
    (hinj : Function.Injective poly.vertices)
    (hext : range poly.vertices = (convexHull ℝ (range poly.vertices)).extremePoints ℝ)
    (hbd : Polygon.boundary ℝ poly = frontier (convexHull ℝ (range poly.vertices)))
    (hint : (0 : Plane) ∈ interior (convexHull ℝ (range poly.vertices)))
    (i j : Fin n) {p : Plane}
    (hp : p ∈ openSegment ℝ (poly i) (poly (finRotate n i)))
    (hq : p ∈ openSegment ℝ (poly j) (poly (finRotate n j))) : i = j := by
  have hn := vertex_count_ge_three poly.vertices i ⟨0,hint⟩
  have hi : poly i ≠ poly (finRotate n i) := by
    intro he
    have hh := hinj he
    apply rotate_twice_ne hn i
    exact (congrArg (finRotate n) hh.symm).trans hh.symm
  have hj : poly j ≠ poly (finRotate n j) := by
    intro he
    have hh := hinj he
    apply rotate_twice_ne hn j
    exact (congrArg (finRotate n) hh.symm).trans hh.symm
  have hfront : p ∈ frontier (convexHull ℝ (range poly.vertices)) := by
    rw [← hbd, Polygon.boundary]
    apply mem_iUnion.2
    refine ⟨i, ?_⟩
    change p ∈ affineSegment ℝ (poly i) (poly (finRotate n i))
    rw [affineSegment_eq_segment]
    exact openSegment_subset_segment _ _ _ hp
  have he (i : Fin n) : poly i ∈ (convexHull ℝ (range poly.vertices)).extremePoints ℝ := by
    rw [← hext]
    exact mem_range_self i
  rcases segment_pair_eq (convex_convexHull ℝ _) ⟨0,hint⟩
      (he i) (he (finRotate n i)) (he j) (he (finRotate n j)) hi hj
      (show p ∉ interior _ from hfront.2) hp hq with h | h
  · exact hinj h.1
  · have h₁ := hinj h.1
    have h₂ := hinj h.2
    exact False.elim (rotate_twice_ne hn j (by rw [← h₁,h₂]))

noncomputable def crossingPoint (a b u : Plane) (t : ℝ) : Plane :=
  AffineMap.lineMap a b ((t - ⟪a,u⟫_ℝ) / (⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ))

lemma crossingPoint_openSegment {a b u : Plane} {t : ℝ}
    (h : (⟪a,u⟫_ℝ < t ∧ t < ⟪b,u⟫_ℝ) ∨ (⟪b,u⟫_ℝ < t ∧ t < ⟪a,u⟫_ℝ)) :
    crossingPoint a b u t ∈ openSegment ℝ a b ∧ ⟪crossingPoint a b u t, u⟫_ℝ = t := by
  unfold crossingPoint
  let s := (t - ⟪a,u⟫_ℝ) / (⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ)
  have hn : ⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ ≠ 0 := by rcases h with h | h <;> linarith
  have hs : s ∈ Ioo (0:ℝ) 1 := by
    dsimp [s]
    rcases h with h | h
    · have hd : 0 < ⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ := by linarith
      exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
    · have hd : ⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ < 0 := by linarith
      constructor
      · exact div_pos_of_neg_of_neg (by linarith) hd
      · rw [div_lt_iff_of_neg hd]; linarith
  refine ⟨lineMap_mem_openSegment ℝ a b hs, ?_⟩
  rw [AffineMap.lineMap_apply_module', inner_add_left, real_inner_smul_left, inner_sub_left]
  field_simp [hn]
  ring

lemma crossingPoint_frontier {n : ℕ} (poly : Polygon Plane n)
    (hbd : Polygon.boundary ℝ poly = frontier (convexHull ℝ (range poly.vertices)))
    (u : Plane) (t : ℝ) (i : Fin n)
    (h : (⟪poly i,u⟫_ℝ < t ∧ t < ⟪poly (finRotate n i),u⟫_ℝ) ∨
      (⟪poly (finRotate n i),u⟫_ℝ < t ∧ t < ⟪poly i,u⟫_ℝ)) :
    crossingPoint (poly i) (poly (finRotate n i)) u t ∈
      frontier (convexHull ℝ (range poly.vertices)) ∧
      ⟪crossingPoint (poly i) (poly (finRotate n i)) u t,u⟫_ℝ = t := by
  obtain ⟨hseg,hproj⟩ := crossingPoint_openSegment h
  refine ⟨?_,hproj⟩
  rw [← hbd, Polygon.boundary]
  refine mem_iUnion.2 ⟨i, ?_⟩
  change _ ∈ affineSegment ℝ (poly i) (poly (finRotate n i))
  rw [affineSegment_eq_segment]
  exact openSegment_subset_segment _ _ _ hseg

lemma crossingPoint_injective {n : ℕ} (poly : Polygon Plane n)
    (hinj : Function.Injective poly.vertices)
    (hext : range poly.vertices = (convexHull ℝ (range poly.vertices)).extremePoints ℝ)
    (hbd : Polygon.boundary ℝ poly = frontier (convexHull ℝ (range poly.vertices)))
    (hint : (0 : Plane) ∈ interior (convexHull ℝ (range poly.vertices)))
    (u : Plane) (t : ℝ) (i j : Fin n)
    (hi : (⟪poly i,u⟫_ℝ < t ∧ t < ⟪poly (finRotate n i),u⟫_ℝ) ∨
      (⟪poly (finRotate n i),u⟫_ℝ < t ∧ t < ⟪poly i,u⟫_ℝ))
    (hj : (⟪poly j,u⟫_ℝ < t ∧ t < ⟪poly (finRotate n j),u⟫_ℝ) ∨
      (⟪poly (finRotate n j),u⟫_ℝ < t ∧ t < ⟪poly j,u⟫_ℝ))
    (heq : crossingPoint (poly i) (poly (finRotate n i)) u t =
      crossingPoint (poly j) (poly (finRotate n j)) u t) : i = j := by
  apply edge_points_injective poly hinj hext hbd hint i j
    (crossingPoint_openSegment hi).1
  rw [heq]
  exact (crossingPoint_openSegment hj).1

lemma crossingPoint_unique {a b u p : Plane} {t : ℝ}
    (h : (⟪a,u⟫_ℝ < t ∧ t < ⟪b,u⟫_ℝ) ∨ (⟪b,u⟫_ℝ < t ∧ t < ⟪a,u⟫_ℝ))
    (hp : p ∈ openSegment ℝ a b) (hproj : ⟪p,u⟫_ℝ = t) :
    p = crossingPoint a b u t := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨r,hr,rfl⟩ := hp
  rw [AffineMap.lineMap_apply_module', inner_add_left, real_inner_smul_left,
    inner_sub_left] at hproj
  have hn : ⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ ≠ 0 := by rcases h with h | h <;> linarith
  have he : r = (t - ⟪a,u⟫_ℝ) / (⟪b,u⟫_ℝ - ⟪a,u⟫_ℝ) :=
    (eq_div_iff hn).2 (by linarith)
  rw [he]
  rfl

end PolygonCross


open scoped BigOperators
open Set MeasureTheory

namespace PolygonCyclic

/-- On a regular level, upward and downward edge crossing counts coincide,
since the indicator of the sublevel set telescopes around the cycle. -/
theorem crossing_balance {n : Nat} (x : Fin n → ℝ) (t : ℝ)
    (hreg : ∀ i, x i ≠ t) :
    (Finset.univ.filter (fun i => x i < t ∧ t < x (finRotate n i))).card =
    (Finset.univ.filter (fun i => x (finRotate n i) < t ∧ t < x i)).card := by
  classical
  let U : Fin n → Prop := fun i => x i < t ∧ t < x (finRotate n i)
  let D : Fin n → Prop := fun i => x (finRotate n i) < t ∧ t < x i
  let q : Fin n → ℤ := fun i => if x i < t then 1 else 0
  have hterm (i : Fin n) : (if U i then (1 : ℤ) else 0) -
      (if D i then (1 : ℤ) else 0) = q i - q (finRotate n i) := by
    rcases lt_or_gt_of_ne (hreg i) with hi | hi
    · rcases lt_or_gt_of_ne (hreg (finRotate n i)) with hj | hj
      · simp [-finRotate_apply, U, D, q, hi, hj, not_lt_of_ge hi.le, not_lt_of_ge hj.le]
      · simp [-finRotate_apply, U, D, q, hi, hj, not_lt_of_ge hi.le, not_lt_of_ge hj.le]
    · rcases lt_or_gt_of_ne (hreg (finRotate n i)) with hj | hj
      · simp [-finRotate_apply, U, D, q, hi, hj, not_lt_of_ge hi.le, not_lt_of_ge hj.le]
      · simp [-finRotate_apply, U, D, q, hi, hj, not_lt_of_ge hi.le, not_lt_of_ge hj.le]
  have hsum : ((Finset.univ.filter U).card : ℤ) -
      ((Finset.univ.filter D).card : ℤ) = 0 := by
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin n, (q i - q (finRotate n i)) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate n) q, sub_self]
  change (Finset.univ.filter U).card = (Finset.univ.filter D).card
  exact_mod_cast (sub_eq_zero.mp hsum)

/-- At most two crossings and telescoping imply at most one upward edge. -/
theorem up_unique {n : Nat} (x : Fin n → ℝ) (t : ℝ)
    (hreg : ∀ i, x i ≠ t)
    (hcross : (Finset.univ.filter (fun i =>
      (x i < t ∧ t < x (finRotate n i)) ∨
      (x (finRotate n i) < t ∧ t < x i))).card ≤ 2) :
    ∀ i j, x i < t → t < x (finRotate n i) →
      x j < t → t < x (finRotate n j) → i = j := by
  classical
  let U := Finset.univ.filter (fun i => x i < t ∧ t < x (finRotate n i))
  let D := Finset.univ.filter (fun i => x (finRotate n i) < t ∧ t < x i)
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact (lt_asymm hi'.1 hj'.2)
  have hcard : U.card + D.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa only [U, D, Finset.filter_or] using hcross
  have hbal : U.card = D.card := crossing_balance x t hreg
  have hu : U.card ≤ 1 := by omega
  intro i j hi hj hk hl
  exact Finset.card_le_one.mp hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hl⟩)

/-- Two ascending open edge intervals cannot overlap. If they did, select a
regular level in their nonempty open intersection, outside the finite vertex values. -/
theorem up_disjoint {n : Nat} (x : Fin n → ℝ) (lo hi : ℝ)
    (hb : ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hc : ∀ t, lo < t → t < hi → (∀ i, x i ≠ t) →
      (Finset.univ.filter (fun i =>
        (x i < t ∧ t < x (finRotate n i)) ∨
        (x (finRotate n i) < t ∧ t < x i))).card ≤ 2) :
    Pairwise (fun i j => Disjoint (Ioo (x i) (x (finRotate n i)))
       (Ioo (x j) (x (finRotate n j)))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  have hlo : max (x i) (x j) < p := max_lt hp.1 hq.1
  have hhi : p < min (x (finRotate n i)) (x (finRotate n j)) := lt_min hp.2 hq.2
  obtain ⟨t, ht, htn⟩ := (Set.Ioo_infinite (hlo.trans hhi)).exists_notMem_finite
      (Set.finite_range x)
  have hi1 : x i < t := (le_max_left _ _).trans_lt ht.1
  have hj1 : x j < t := (le_max_right _ _).trans_lt ht.1
  have hi2 : t < x (finRotate n i) := ht.2.trans_le (min_le_left _ _)
  have hj2 : t < x (finRotate n j) := ht.2.trans_le (min_le_right _ _)
  have hreg : ∀ k, x k ≠ t := by
    intro k e
    exact htn ⟨k,e⟩
  exact hij (up_unique x t hreg
    (hc t ((hb i).1.trans_lt hi1) (hi2.trans_le (hb (finRotate n i)).2) hreg)
    i j hi1 hi2 hj1 hj2)

/-- Each regular level between the attained extrema is in an upward edge's
open interval. If no ascending crossing exists, the lower sublevel set is
closed under the cyclic permutation, contradicting its nonemptiness and
properness. -/
theorem exists_up {n : Nat} (x : Fin n → ℝ) (lo hi t : ℝ)
    (l u : Fin n) (hl : x l = lo) (hu : x u = hi)
    (hlt : lo < t) (hth : t < hi) (hreg : ∀ i, x i ≠ t) :
    ∃ i, x i < t ∧ t < x (finRotate n i) := by
  classical
  have hne : l ≠ u := by
    intro e
    rw [e, hu] at hl
    linarith
  have hn : 2 ≤ n := by
    by_contra hn
    have hn' : n ≤ 1 := by omega
    have hcard : Fintype.card (Fin n) ≤ 1 := by simpa using hn'
    exact hne (Fintype.card_le_one_iff.mp hcard l u)
  by_contra hnone
  push Not at hnone
  have hclose (i : Fin n) (h : x i < t) : x (finRotate n i) < t := by
    have he := hnone i h
    exact lt_of_le_of_ne he (hreg (finRotate n i))
  have hmov (i : Fin n) : finRotate n i ≠ i := by
    rw [← Equiv.Perm.mem_supportFinset_iff, supportFinset_finRotate_of_le hn]
    simp
  obtain ⟨p, hp⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (hmov l) (hmov u)
  have hpow (k : Nat) : x (((finRotate n)^k) l) < t := by
    induction k with
    | zero => simpa [hl] using hlt
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclose _ ih
  have hk := hpow p
  rw [hp, hu] at hk
  linarith

/-- Positive variation equals the range of the projection. This proof measures
the disjoint open upward intervals; their union differs from the open range
only by finitely many vertex levels, which have measure zero. The original
finite cyclic monotone-chain argument is thereby preserved without sorting
and repeatedly telescoping every distinct level. -/
theorem positive_variation {n : Nat} (x : Fin n → ℝ) (lo hi : ℝ)
    (l u : Fin n) (hl : x l = lo) (hu : x u = hi)
    (hb : ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hc : ∀ t, lo < t → t < hi → (∀ i, x i ≠ t) →
      (Finset.univ.filter (fun i =>
        (x i < t ∧ t < x (finRotate n i)) ∨
        (x (finRotate n i) < t ∧ t < x i))).card ≤ 2) :
    (∑ i, max (x (finRotate n i) - x i) 0) = hi - lo := by
  classical
  let I : Fin n → Set ℝ := fun i => Ioo (x i) (x (finRotate n i))
  have hle : lo ≤ hi := by simpa [hu] using (hb u).1
  have hsubset : (⋃ i, I i) ⊆ Ioo lo hi := by
    intro t ht
    obtain ⟨i, ht⟩ := Set.mem_iUnion.mp ht
    exact ⟨(hb i).1.trans_lt ht.1, ht.2.trans_le (hb (finRotate n i)).2⟩
  have hcover : Ioo lo hi \ Set.range x ⊆ ⋃ i, I i := by
    intro t ht
    have ht' : t ∈ Ioo lo hi := ht.1
    have hreg : ∀ i, x i ≠ t := by
      intro i e
      exact ht.2 ⟨i,e⟩
    obtain ⟨i,h⟩ := exists_up x lo hi t l u hl hu ht'.1 ht'.2 hreg
    exact Set.mem_iUnion.mpr ⟨i, h⟩
  have hrange_null : volume (Set.range x) = 0 :=
    (Set.finite_range x).countable.measure_zero volume
  have hvol : volume (⋃ i, I i) = volume (Ioo lo hi) := by
    apply le_antisymm (measure_mono hsubset)
    calc
      volume (Ioo lo hi) = volume (Ioo lo hi \ Set.range x) :=
        (measure_sdiff_null hrange_null).symm
      _ ≤ volume (⋃ i, I i) := measure_mono hcover
  have hdisj : Pairwise (fun i j => Disjoint (I i) (I j)) := up_disjoint x lo hi hb hc
  rw [measure_iUnion hdisj (fun i => measurableSet_Ioo), tsum_fintype,
    Real.volume_Ioo] at hvol
  change (∑ i, volume (Ioo (x i) (x (finRotate n i)))) =
    ENNReal.ofReal (hi-lo) at hvol
  simp_rw [Real.volume_Ioo] at hvol
  have hoff (i : Fin n) : ENNReal.ofReal (max (x (finRotate n i) - x i) 0) =
      ENNReal.ofReal (x (finRotate n i) - x i) := by
    by_cases h : 0 ≤ x (finRotate n i) - x i
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
      simp
  have hpos : 0 ≤ ∑ i, max (x (finRotate n i)-x i) 0 :=
    Finset.sum_nonneg (fun i _ => le_max_right _ _)
  apply (ENNReal.ofReal_eq_ofReal_iff hpos (sub_nonneg.mpr hle)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
  simp_rw [hoff]
  exact hvol

/-- A cyclic sequence has zero net increment, so positive variation equals
half the absolute variation, independently of the regular-level hypothesis. -/
theorem half_abs_eq_positive {n : Nat} (x : Fin n → ℝ) :
    (1/2 : ℝ) * (∑ i, |x (finRotate n i) - x i|) =
      ∑ i, max (x (finRotate n i) - x i) 0 := by
  have hzero : (∑ i, (x (finRotate n i) - x i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate n) x, sub_self]
  have hterm (i : Fin n) :
      |x (finRotate n i) - x i| + (x (finRotate n i) - x i) =
        2 * max (x (finRotate n i) - x i) 0 := by
    by_cases h : 0 ≤ x (finRotate n i) - x i
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]
      ring
  have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, add_zero] at hh
  linarith

theorem cyclic_variation {n : Nat} (x : Fin n → ℝ) (lo hi : ℝ)
    (l u : Fin n) (hl : x l = lo) (hu : x u = hi)
    (hb : ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hc : ∀ t, lo < t → t < hi → (∀ i, x i ≠ t) →
      (Finset.univ.filter (fun i =>
        (x i < t ∧ t < x (finRotate n i)) ∨
        (x (finRotate n i) < t ∧ t < x i))).card ≤ 2) :
    (hi-lo = (1/2 : ℝ) * (∑ i, |x (finRotate n i)-x i|)) ∧
      ((1/2 : ℝ) * (∑ i, |x (finRotate n i)-x i|) =
       ∑ i, max (x (finRotate n i)-x i) 0) := by
  have hp := positive_variation x lo hi l u hl hu hb hc
  have ha := half_abs_eq_positive x
  exact ⟨hp.symm.trans ha.symm, ha⟩

end PolygonCyclic


open scoped Pointwise BigOperators RealInnerProductSpace
open Set
namespace PolygonSupport
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def dot (x u : Plane) : ℝ := inner ℝ x u
noncomputable def sup (S : Set Plane) (u : Plane) : ℝ := sSup ((fun x => dot x u) '' S)

theorem sup_greatest (S : Set Plane) (u : Plane) (x : Plane)
    (hx : x ∈ S) (h : ∀ y ∈ S, dot y u ≤ dot x u) : sup S u = dot x u := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact h y hy⟩

theorem attained {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    ∃ x ∈ S, sup S u = dot x u ∧ ∀ y ∈ S, dot y u ≤ dot x u := by
  have hc : Continuous (fun x : Plane => dot x u) := by
    unfold dot
    fun_prop
  obtain ⟨x,hx,hm⟩ := hS.exists_isMaxOn hne hc.continuousOn
  exact ⟨x,hx,sup_greatest S u x hx (fun y hy => hm hy),fun y hy => hm hy⟩

theorem sup_add {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T)
    (hne : S.Nonempty) (hnt : T.Nonempty) (u : Plane) :
    sup (S+T) u = sup S u + sup T u := by
  obtain ⟨x,hx,hxs,hxm⟩ := attained hS hne u
  obtain ⟨y,hy,hys,hym⟩ := attained hT hnt u
  rw [hxs,hys]
  have ha : dot (x+y) u = dot x u + dot y u := by simp [dot, inner_add_left]
  rw [← ha]
  apply sup_greatest _ _ _ (Set.add_mem_add hx hy)
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change inner ℝ (a+b) u ≤ inner ℝ (x+y) u
  rw [inner_add_left,inner_add_left]
  exact add_le_add (hxm a ha) (hym b hb)

theorem sup_neg {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    sup (-S) u = sup S (-u) := by
  obtain ⟨x,hx,hxs,hxm⟩ := attained hS hne (-u)
  rw [hxs]
  have hh : dot x (-u) = dot (-x) u := by simp [dot]
  rw [hh]
  apply sup_greatest _ _ _ (Set.neg_mem_neg.mpr hx)
  intro y hy
  have hneg : -y ∈ S := by simpa using hy
  have hh := hxm (-y) hneg
  simpa [dot] using hh

theorem compact_seg (x : Plane) : IsCompact (segment ℝ (0 : Plane) x) := by
  rw [← convexHull_pair]
  exact ((Set.finite_singleton x).insert (0 : Plane)).isCompact_convexHull ℝ

theorem nonempty_seg (x : Plane) : (segment ℝ (0 : Plane) x).Nonempty :=
  ⟨0,left_mem_segment ℝ _ _⟩

theorem sup_segment (x u : Plane) : sup (segment ℝ (0 : Plane) x) u = max (dot x u) 0 := by
  have bound : ∀ y ∈ segment ℝ (0 : Plane) x, dot y u ≤ max (dot x u) 0 := by
    rintro y ⟨a,b,ha,hb,hab,rfl⟩
    simp only [smul_zero,zero_add,dot, real_inner_smul_left]
    change b * dot x u ≤ max (dot x u) 0
    have hb1 : b ≤ 1 := by linarith
    by_cases hh : dot x u ≤ 0
    · rw [max_eq_right hh]
      exact mul_nonpos_of_nonneg_of_nonpos hb hh
    · rw [max_eq_left (le_of_not_ge hh)]
      simpa using mul_le_mul_of_nonneg_right hb1 (le_of_not_ge hh)
  by_cases h : dot x u ≤ 0
  · rw [max_eq_right h]
    have hzero : dot (0 : Plane) u = 0 := by simp [dot]
    rw [← hzero]
    apply sup_greatest _ _ _ (left_mem_segment ℝ _ _)
    intro y hy
    rw [hzero]
    exact (bound y hy).trans_eq (max_eq_right h)
  · rw [max_eq_left (le_of_not_ge h)]
    apply sup_greatest _ _ _ (right_mem_segment ℝ _ _)
    intro y hy
    exact (bound y hy).trans_eq (max_eq_left (le_of_not_ge h))

theorem finite_segments {ι : Type*} (s : Finset ι) (e : ι → Plane) (u : Plane) :
    IsCompact (∑ i ∈ s, segment ℝ (0 : Plane) (e i)) ∧
    (∑ i ∈ s, segment ℝ (0 : Plane) (e i)).Nonempty ∧
    sup (∑ i ∈ s, segment ℝ (0 : Plane) (e i)) u =
      ∑ i ∈ s, max (dot (e i) u) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isCompact_singleton,⟨0,rfl⟩, by
      simp [sup,dot]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(compact_seg (e i)).add ih.1, (nonempty_seg (e i)).add ih.2.1,
      by rw [sup_add (compact_seg _) ih.1 (nonempty_seg _) ih.2.1,
        sup_segment, ih.2.2]⟩

theorem scaled_sup {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty)
    (u : Plane) (r : ℝ) (hr : 0 ≤ r) : sup S (r • u) = r * sup S u := by
  obtain ⟨x,hx,hxs,hxm⟩ := attained hS hne u
  rw [hxs]
  have hh : dot x (r • u) = r * dot x u := by simp [dot, real_inner_smul_right]
  rw [← hh]
  apply sup_greatest _ _ _ hx
  intro y hy
  simp only [dot, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hxm y hy) hr

theorem supports_all {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ u : Plane, ‖u‖ = 1 → sup S u = sup T u) :
    ∀ u : Plane, sup S u = sup T u := by
  intro u
  by_cases hu : u = 0
  · subst u
    obtain ⟨x,hx,heq,_⟩ := attained hS hs (0 : Plane)
    obtain ⟨y,hy,heq',_⟩ := attained hT ht (0 : Plane)
    rw [heq,heq']; simp [dot]
  · let v : Plane := ‖u‖⁻¹ • u
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hn.ne']
    have huv : ‖u‖ • v = u := by
      simp [v, smul_smul, mul_inv_cancel₀ hn.ne']
    rw [← huv,scaled_sup hS hs v ‖u‖ hn.le,scaled_sup hT ht v ‖u‖ hn.le,h v hv]

theorem support_eq_set {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T)
    (hs : S.Nonempty) (ht : T.Nonempty) (cs : Convex ℝ S) (ct : Convex ℝ T)
    (h : ∀ u : Plane, sup S u = sup T u) : S = T := by
  have incl {A B : Set Plane} (hA : IsCompact A) (hB : IsCompact B)
      (ha : A.Nonempty) (hb : B.Nonempty) (cb : Convex ℝ B)
      (hh : ∀ u : Plane, sup A u = sup B u) : A ⊆ B := by
    intro x hx
    by_contra hnot
    obtain ⟨f,c,bnd,ltx⟩ := geometric_hahn_banach_closed_point cb hB.isClosed hnot
    let u := (InnerProductSpace.toDual ℝ Plane).symm f
    have equiv (y : Plane) : dot y u = f y := by
      rw [dot, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    obtain ⟨a,ha',ea,ma⟩ := attained hA ha u
    obtain ⟨b,hb',eb,mb⟩ := attained hB hb u
    have he : dot a u = dot b u := by rw [← ea,← eb,hh]
    have hle : dot x u ≤ dot b u := (ma _ hx).trans_eq he
    rw [equiv,equiv] at hle
    exact (not_lt_of_ge hle) ((bnd b hb').trans ltx)
  exact Set.Subset.antisymm (incl hS hT hs ht ct h) (incl hT hS ht hs cs (fun u => (h u).symm))

theorem assemble {n : ℕ} (poly : Polygon Plane n)
    (h0 : (0 : Plane) ∈ interior (convexHull ℝ (Set.range poly.vertices)))
    (h : ∀ u : Plane, ‖u‖ = 1 →
      sup (convexHull ℝ (Set.range poly.vertices)) u +
      sup (convexHull ℝ (Set.range poly.vertices)) (-u) =
      ∑ i : Fin n, max (dot (poly.vertices (finRotate n i)-poly.vertices i) u) 0) :
    convexHull ℝ (Set.range poly.vertices) + (- convexHull ℝ (Set.range poly.vertices)) =
      ∑ i : Fin n, segment ℝ (0 : Plane) (poly.vertices (finRotate n i)-poly.vertices i) := by
  let K := convexHull ℝ (Set.range poly.vertices)
  let edge : Fin n → Plane := fun i => poly.vertices (finRotate n i)-poly.vertices i
  let T := ∑ i : Fin n, segment ℝ (0 : Plane) (edge i)
  have hc : IsCompact K := (Set.finite_range _).isCompact_convexHull ℝ
  have hn : K.Nonempty := ⟨0,interior_subset h0⟩
  have cv : Convex ℝ K := convex_convexHull _ _
  have ht := finite_segments Finset.univ edge (0 : Plane)
  have ct : Convex ℝ T := convex_sum _ (fun i _ => convex_segment _ _)
  apply support_eq_set (hc.add hc.neg) ht.1 (hn.add hn.neg) ht.2.1 (cv.add cv.neg) ct
  apply supports_all (hc.add hc.neg) ht.1 (hn.add hn.neg) ht.2.1
  intro u hu
  rw [sup_add hc hc.neg hn hn.neg,sup_neg hc hn]
  rw [(finite_segments Finset.univ edge u).2.2]
  exact h u hu
theorem sup_hull {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    sup (convexHull ℝ S) u = sup S u := by
  obtain ⟨x,hx,heq,hm⟩ := attained hS hne u
  rw [heq]
  apply sup_greatest _ _ _ (subset_convexHull ℝ S hx)
  have bound : convexHull ℝ S ⊆ {y : Plane | dot y u ≤ dot x u} := by
    apply convexHull_min (fun y hy => hm y hy)
    let f : Plane →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ Plane u).toLinearMap
    have he : ∀ y : Plane, f y = dot y u := by
      intro y
      change inner ℝ u y = inner ℝ y u
      rw [real_inner_comm]
    have hs : {y : Plane | dot y u ≤ dot x u} = f ⁻¹' Iic (dot x u) := by
      ext y
      simp [he]
    rw [hs]
    exact (convex_Iic (𝕜 := ℝ) (dot x u)).linear_preimage f
  exact fun y hy => bound hy

theorem sup_negdir_eq_neg_inf {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    sup S (-u) = -sInf ((fun x => dot x u) '' S) := by
  obtain ⟨x,hx,heq,hm⟩ := attained hS hne (-u)
  have hg : IsLeast ((fun x => dot x u) '' S) (dot x u) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hmy := hm y hy
    simp only [dot,inner_neg_right] at hmy ⊢
    exact neg_le_neg_iff.mp hmy
  rw [heq,hg.csInf_eq]
  simp [dot]

theorem vertex_sup {n : ℕ} (poly : Polygon Plane n) (h0 : (0 : Plane) ∈ interior (convexHull ℝ (Set.range poly.vertices))) (u : Plane) :
    ∃ i : Fin n,
      sup (convexHull ℝ (Set.range poly.vertices)) u = dot (poly.vertices i) u ∧
      ∀ j, dot (poly.vertices j) u ≤ dot (poly.vertices i) u := by
  have hn : (Set.range poly.vertices).Nonempty := convexHull_nonempty_iff.mp ⟨0,interior_subset h0⟩
  have hc : IsCompact (Set.range poly.vertices) := (Set.finite_range _).isCompact
  obtain ⟨x,⟨i,rfl⟩,heq,hm⟩ := attained hc hn u
  exact ⟨i,(sup_hull hc hn u).trans heq,fun j => hm _ (Set.mem_range_self j)⟩

theorem vertex_negdir {n : ℕ} (poly : Polygon Plane n)
    (h0 : (0 : Plane) ∈ interior (convexHull ℝ (Set.range poly.vertices))) (u : Plane) :
    sup (convexHull ℝ (Set.range poly.vertices)) (-u) =
      -sInf ((fun x => dot x u) '' Set.range poly.vertices) := by
  have hn : (Set.range poly.vertices).Nonempty := convexHull_nonempty_iff.mp ⟨0,interior_subset h0⟩
  have hc : IsCompact (Set.range poly.vertices) := (Set.finite_range _).isCompact
  rw [sup_hull hc hn]
  exact sup_negdir_eq_neg_inf hc hn u

theorem assemble_exact {n : ℕ} (poly : Polygon Plane n)
    (h0 : (0 : Plane) ∈ interior (convexHull ℝ (Set.range poly.vertices)))
    (h : ∀ u : Plane, ‖u‖ = 1 →
      (sup (convexHull ℝ (Set.range poly.vertices)) u +
        sup (convexHull ℝ (Set.range poly.vertices)) (-u) =
        (1/2 : ℝ) * ∑ i : Fin n, abs (dot (poly.vertices (finRotate n i)-poly.vertices i) u)) ∧
      ((1/2 : ℝ) * ∑ i : Fin n, abs (dot (poly.vertices (finRotate n i)-poly.vertices i) u) =
        ∑ i : Fin n, max (dot (poly.vertices (finRotate n i)-poly.vertices i) u) 0)) :
    (∀ u : Plane, ‖u‖ = 1 →
      (sup (convexHull ℝ (Set.range poly.vertices)) u +
        sup (convexHull ℝ (Set.range poly.vertices)) (-u) =
        (1/2 : ℝ) * ∑ i : Fin n, abs (dot (poly.vertices (finRotate n i)-poly.vertices i) u)) ∧
      ((1/2 : ℝ) * ∑ i : Fin n, abs (dot (poly.vertices (finRotate n i)-poly.vertices i) u) =
        ∑ i : Fin n, max (dot (poly.vertices (finRotate n i)-poly.vertices i) u) 0)) ∧
    (convexHull ℝ (Set.range poly.vertices) + (-convexHull ℝ (Set.range poly.vertices)) =
      ∑ i : Fin n, segment ℝ (0 : Plane) (poly.vertices (finRotate n i)-poly.vertices i)) :=
  ⟨h, assemble poly h0 (fun u hu => (h u hu).1.trans (h u hu).2)⟩

end PolygonSupport

namespace PolygonSupport
theorem endpoint_inline :
∀ (n : Nat) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
  let Plane := EuclideanSpace ℝ (Fin 2)
  let vertices := Polygon.vertices poly
  let K : Set Plane := convexHull ℝ (Set.range vertices)
  let edge : Fin n → Plane := fun i => vertices (finRotate n i) - vertices i
  let dot : Plane → Plane → ℝ := @inner ℝ Plane inferInstance
  let support : Plane → ℝ := fun u => sSup (Set.image (fun x => dot x u) K)
  letI : AddCommMonoid (Set Plane) := Set.addCommMonoid
  letI : Neg (Set Plane) := Set.involutiveNeg.toNeg
  Function.Injective vertices →
  Set.range vertices = Set.extremePoints ℝ K →
  Polygon.boundary ℝ poly = frontier K →
  (0 : Plane) ∈ interior K →
  (∀ u : Plane, Norm.norm u = 1 →
    (support u + support (-u) =
      (1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u))) ∧
    ((1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u)) =
      Finset.sum Finset.univ (fun i => max (dot (edge i) u) 0))) →
  (∀ u : Plane, Norm.norm u = 1 →
    (support u + support (-u) =
      (1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u))) ∧
    ((1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u)) =
      Finset.sum Finset.univ (fun i => max (dot (edge i) u) 0))) ∧
  (K + (-K) = Finset.sum Finset.univ (fun i => segment ℝ (0 : Plane) (edge i))) := by
  intro n poly
  dsimp only
  intro hinj hext hfront h0 hvariation
  exact assemble_exact poly h0 hvariation
end PolygonSupport

theorem PolygonDifferenceBody : (
∀ (n : Nat) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
  let Plane := EuclideanSpace ℝ (Fin 2)
  let vertices := Polygon.vertices poly
  let K : Set Plane := convexHull ℝ (Set.range vertices)
  let edge : Fin n → Plane := fun i => vertices (finRotate n i) - vertices i
  let dot : Plane → Plane → ℝ := @inner ℝ Plane inferInstance
  let support : Plane → ℝ := fun u => sSup (Set.image (fun x => dot x u) K)
  letI : AddCommMonoid (Set Plane) := Set.addCommMonoid
  letI : Neg (Set Plane) := Set.involutiveNeg.toNeg
  Function.Injective vertices →
  Set.range vertices = Set.extremePoints ℝ K →
  Polygon.boundary ℝ poly = frontier K →
  (0 : Plane) ∈ interior K →
  (∀ u : Plane, Norm.norm u = 1 →
    (support u + support (-u) =
      (1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u))) ∧
    ((1 / 2 : ℝ) * Finset.sum Finset.univ (fun i => abs (dot (edge i) u)) =
      Finset.sum Finset.univ (fun i => max (dot (edge i) u) 0))) ∧
  (K + (-K) = Finset.sum Finset.univ (fun i => segment ℝ (0 : Plane) (edge i)))
) :=
(by
  classical
  intro n poly
  dsimp only
  intro hinj hext hfront h0
  apply PolygonSupport.endpoint_inline n poly hinj hext hfront h0
  intro u hu
  obtain ⟨hi, hhi, hhib⟩ := PolygonSupport.vertex_sup poly h0 u
  obtain ⟨lo, hlo, hlob⟩ := PolygonSupport.vertex_sup poly h0 (-u)
  let x : Fin n → ℝ := fun i => inner ℝ (poly.vertices i) u
  have hlo' : ∀ i, x lo ≤ x i := by
    intro i
    have h := hlob i
    simp only [PolygonSupport.dot, inner_neg_right] at h
    exact neg_le_neg_iff.mp h
  have hhi' : ∀ i, x i ≤ x hi := hhib
  have hc : ∀ t, x lo < t → t < x hi → (∀ i, x i ≠ t) →
      (Finset.univ.filter (fun i =>
        (x i < t ∧ t < x (finRotate n i)) ∨
        (x (finRotate n i) < t ∧ t < x i))).card ≤ 2 := by
    intro t hlt hgt hreg
    by_contra! hn
    obtain ⟨i,j,k,hi',hj',hk',hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj' hk'
    let p (i : Fin n) := PolygonCross.crossingPoint (poly i) (poly (finRotate n i)) u t
    have hpf := PolygonCross.crossingPoint_frontier poly hfront u t i hi'
    have hqf := PolygonCross.crossingPoint_frontier poly hfront u t j hj'
    have hrf := PolygonCross.crossingPoint_frontier poly hfront u t k hk'
    have hin (l : Fin n) : poly.vertices l ∈ convexHull ℝ (Set.range poly.vertices) :=
      subset_convexHull ℝ _ (Set.mem_range_self l)
    exact PolygonFrontier.three_level_frontier_impossible
      (convex_convexHull ℝ _) ⟨0,h0⟩ hu (hin lo) (hin hi) hlt hgt
      hpf.1 hqf.1 hrf.1 hpf.2 hqf.2 hrf.2
      (fun e : p i = p j => hij (PolygonCross.crossingPoint_injective poly hinj hext hfront h0 u t i j hi' hj' e))
      (fun e : p i = p k => hik (PolygonCross.crossingPoint_injective poly hinj hext hfront h0 u t i k hi' hk' e))
      (fun e : p j = p k => hjk (PolygonCross.crossingPoint_injective poly hinj hext hfront h0 u t j k hj' hk' e))
  have hv := PolygonCyclic.cyclic_variation x (x lo) (x hi) lo hi rfl rfl
    (fun i => ⟨hlo' i,hhi' i⟩) hc
  change (PolygonSupport.sup _ u + PolygonSupport.sup _ (-u) = _) ∧ _
  rw [hhi,hlo]
  simp only [PolygonSupport.dot, inner_neg_right, inner_sub_left]
  change (x hi + -x lo = _) ∧ _
  rw [← sub_eq_add_neg]
  exact hv
)
