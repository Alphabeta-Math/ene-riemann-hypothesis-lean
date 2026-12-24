import Mathlib
import Proofs.OneWirePressure

set_option maxHeartbeats 2000000

/- Source §6.3, “The measure from one wire”, p.28, equation (6.4),
https://hexagonmath.org/pdf/2612.02867v1#page=28. All nine original conjuncts
proved against the literal reviewed lets. The actual radial Abel density
is constructed and shown monotone under scale from the hyperbolic ratio;
an explicit positive primitive provides the integrable major for dominated
convergence. Cartesian Tonelli and the semicircle arcsine integral give
the source Abel projection via a mathematically equivalent direct route.
The unit projection is extended by a norm-one real-linear rotation and
actual Jacobian scaling; the stop-loss integral gives the checked
OneWirePressure formula exactly. Uniqueness uses positive-tail ramps to
identify arbitrary off-zero projections and second moments; instead of
differentiating the compensated characteristic integral twice, exact
symmetric differences give finite weighted characteristic functions.
Mathlib finite-measure Fourier uniqueness and reciprocals of weight
functions recover the original measure off zero without assuming
sigma-finiteness. Actual dilation and polar Jacobian establish scaled
measure and limit; finite affine cutoff sums and stop-loss pressure
supply the same O(log(2+t)) bound as the source tail splitting.
Source inspected author-cited OpenAI Price/Defs.lean (blob
a626b6a3b82fd36b311228d1ad9aeb48b78b5acc) and Price/Movement.lean
(blob 7982d21b9c5d3a14d17ac613a61b0957db43401b), revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, orient the
wire/evaluation model only; no proof imported, adapted, or assumed from
OpenAI. All analytic arguments are source-faithful independently
checked Mathlib-based constructions. Only pinned Mathlib and actual
checked Proofs.OneWirePressure supply proofs. No source defect found.
Exact literal full endpoint compiled and audited standard axioms only. -/
noncomputable section
namespace WPM
abbrev Point := _root_.Real × _root_.Real
def dot (x P : Point) := x.1 * P.1 + x.2 * P.2
def radius (P : Point) := _root_.Real.sqrt (P.1 ^ 2 + P.2 ^ 2)
def dilate (t : _root_.Real) (P : Point) : Point := (t * P.1, t * P.2)
def punctured : _root_.Set Point := {P | P ≠ (0, 0)}
def lineVolume : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.MeasureTheory.MeasureSpace.volume
def area : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.prod lineVolume lineVolume
abbrev Degrees (N j : _root_.Nat) :=
  {d : _root_.Fin N → _root_.Fin (j + 1) //
    _root_.Finset.sum _root_.Finset.univ (fun h => (d h).val) = j}
def dimension (N j : _root_.Nat) := @_root_.Fintype.card (Degrees N j) (_root_.Fintype.ofFinite _)
def pressure (x : Point) (a : _root_.Real) : _root_.EReal :=
  _root_.iSup (fun copies : _root_.Nat → _root_.Nat =>
    _root_.iSup (fun degree : _root_.Nat → _root_.Nat =>
      _root_.iSup (fun _ : (∀ i, 0 < copies i) ∧ _root_.StrictMono copies ∧
        (∃ C : _root_.Nat, ∀ i, degree i ≤ C * copies i) =>
        _root_.Filter.limsup
          (fun i =>
            (((radius x * _root_.Real.log (dimension (copies i) (degree i) : _root_.Real) +
              (-a) * (degree i : _root_.Real)) / (copies i : _root_.Real) : _root_.Real) :
                _root_.EReal))
          _root_.Filter.atTop)))
def positivePart (x : Point) (a : _root_.Real) (P : Point) :=
  _root_.Max.max (dot x P - a) 0
def representsPressure (m : _root_.MeasureTheory.Measure Point) : Prop :=
  m ({(0, 0)} : _root_.Set Point) = 0 ∧
  ∀ (x : Point) (a : _root_.Real), 0 < a →
    _root_.MeasureTheory.Integrable (positivePart x a) m ∧
    ((_root_.MeasureTheory.integral m (positivePart x a) : _root_.Real) : _root_.EReal) = pressure x a
def g (s : _root_.Real) : _root_.Real := 1 / (4 * _root_.Real.sinh (s / 2) ^ 2)
def projectionDensity (t s : _root_.Real) := g (s / t) / t ^ 2
def radialDensity (t r : _root_.Real) : _root_.Real :=
  (1 / _root_.Real.pi) *
    _root_.MeasureTheory.integral
      (_root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ioi r))
      (fun s => -_root_.deriv (projectionDensity t) s / _root_.Real.sqrt (s ^ 2 - r ^ 2))
def scaled (t : _root_.Real) : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict area punctured)
    (fun P => _root_.ENNReal.ofReal (radialDensity t (radius P)))
def base := scaled 1
def limitingDensity (r : _root_.Real) : _root_.Real := 1 / (2 * r ^ 3)
def limiting : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict area punctured)
    (fun P => _root_.ENNReal.ofReal (limitingDensity (radius P)))
def angular : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.ENNReal.ofReal (1 / 2) •
    _root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ico 0 (2 * _root_.Real.pi))
def radial : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ioi 0))
    (fun r => _root_.ENNReal.ofReal (1 / r ^ 2))
def polar (rθ : _root_.Real × _root_.Real) : Point :=
  (rθ.1 * _root_.Real.cos rθ.2, rθ.1 * _root_.Real.sin rθ.2)
def offZeroLine := _root_.MeasureTheory.Measure.restrict lineVolume
  ({s : _root_.Real | s ≠ 0} : _root_.Set _root_.Real)
def projectedAwayFromZero (t : _root_.Real) (u : Point) :=
  _root_.MeasureTheory.Measure.restrict
    (_root_.MeasureTheory.Measure.map (dot u) (scaled t)) {s | s ≠ 0}
def affine (A : Point × _root_.Real) (P : Point) := dot A.1 P + A.2
def profile (f : Point → _root_.Real) : Prop :=
  _root_.Continuous f ∧
  ∃ (n : _root_.Nat) (halfspaces : _root_.Fin (n + 1) → _root_.List (Point × _root_.Real))
    (pieces : _root_.Fin (n + 1) → Point × _root_.Real),
    (∀ P, ∃ j, ∀ A ∈ halfspaces j, affine A P ≤ 0) ∧
    ∀ j P, (∀ A ∈ halfspaces j, affine A P ≤ 0) → f P = affine (pieces j) P
end WPM
end


/- Source §6.3 p.28, paper.tex measure from one wire: exact hyperbolic derivative and ratio monotonicity, then Abel integral limit. Actual primitive was computed independently as arccos(r/s)+(r/s)*sqrt(1-(r/s)^2) divided by r^3. Existing author-cited OpenAI local tensor geometry references orient the overall source; none supplies this scalar measure analysis, no code adapted or imported. Pinned Mathlib only. -/
set_option maxHeartbeats 2000000
namespace WPMScalar
open WPM Real Set Filter
open scoped Topology
noncomputable section

theorem g_series (s : ℝ) (hs : 0<s) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*Real.exp (-((n+1:ℕ):ℝ)*s)) ∧
      (∑' n : ℕ, ((n+1:ℕ):ℝ)*Real.exp (-((n+1:ℕ):ℝ)*s)) = g s := by
  let q := Real.exp (-s)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r:=q) (by rw [Real.norm_eq_abs,abs_of_pos hq]; exact hq')
  have he (n : ℕ) : ((n+1:ℕ):ℝ)*Real.exp (-((n+1:ℕ):ℝ)*s) = ((n+1:ℕ):ℝ)*q^(n+1) := by
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hform : q / (1-q)^2 = g s := by
    have hsinh : 0 < Real.sinh (s/2) := Real.sinh_pos_iff.mpr (by linarith)
    have hz : 1-q ≠ 0 := by linarith
    have he1 : Real.exp (s/2)*Real.exp (-(s/2))=1 := by rw [← Real.exp_add]; simp
    have he2 : Real.exp (-(s/2))^2=q := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hh : 4*(Real.sinh (s/2))^2*q=(1-q)^2 := by
      rw [Real.sinh_eq]
      change 4*((Real.exp (s/2)-Real.exp (-(s/2)))/2)^2*q=_
      rw [← he2]
      nlinarith [sq_nonneg (Real.exp (s/2)*Real.exp (-(s/2))-1)]
    unfold g
    field_simp
    linarith
  simp_rw [he]
  have hh' : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*q^(n+1)) (q/(1-q)^2) := by
    simpa using (hasSum_nat_add_iff' 1).mpr h
  exact ⟨hh'.summable,hh'.tsum_eq.trans hform⟩

theorem projection_hasDerivAt (t s : ℝ) (ht : 0<t) (hs:0<s) :
    HasDerivAt (projectionDensity t)
      (-Real.cosh (s/(2*t))/(4*t^3*Real.sinh (s/(2*t))^3)) s := by
  have ht0 := ne_of_gt ht
  have hst : 0<s/t/2 := by positivity
  have hsinh := (Real.sinh_pos_iff.mpr hst).ne'
  have hi := ((hasDerivAt_id s).div_const t).div_const 2
  have he := (hi.sinh).pow 2
  have h := ((hasDerivAt_const s (1:ℝ)).div (he.const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsinh))).div_const (t^2)
  convert h using 1
  · funext x
    rfl
  · have hEq : s/(2*t)=s/t/2 := by ring
    rw [hEq]
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat]
    field_simp [ht0,hsinh]
    <;> ring

theorem deriv_formula (t s : ℝ) (ht : 0<t) (hs:0<s) :
    -deriv (projectionDensity t) s =
      Real.cosh (s/(2*t))/(4*t^3*Real.sinh (s/(2*t))^3) := by
  rw [(projection_hasDerivAt t s ht hs).deriv]
  ring

theorem deriv_nonneg (t s : ℝ) (ht : 0<t) (hs:0<s) :
    0 ≤ -deriv (projectionDensity t) s := by
  rw [deriv_formula t s ht hs]
  positivity

theorem projection_le (t s : ℝ) (ht:0<t) (hs:0<s) :
    projectionDensity t s ≤ 1/s^2 := by
  have hy : 0 < s/t/2 := by positivity
  have h := Real.self_le_sinh_iff.mpr hy.le
  have hr : (s/t/2)^2 ≤ Real.sinh (s/t/2)^2 := by
    exact pow_le_pow_left₀ hy.le h _
  unfold projectionDensity g
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have he : 4 * (s/t/2)^2 * t^2 = s^2 := by field_simp; ring
  rw [← he]
  gcongr

def aux (y : ℝ) := y*Real.cosh y-Real.sinh y
def aux2 (y : ℝ) := y*(3+2*Real.sinh y^2)-3*Real.sinh y*Real.cosh y
def ratio (y : ℝ) := y^3*Real.cosh y/Real.sinh y^3

theorem aux_deriv (y : ℝ) : HasDerivAt aux (y*Real.sinh y) y := by
  convert ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y) using 1
  · funext x; rfl
  · simp only [id_eq]; ring

theorem aux_nonneg (y : ℝ) (hy : 0≤y) : 0 ≤ aux y := by
  have hm : MonotoneOn aux (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun y _ => (aux_deriv y).continuousAt.continuousWithinAt)
    · exact fun y _ => (aux_deriv y).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(aux_deriv z).deriv]
      have hz' : 0<z := by simpa using hz
      positivity
  have h := hm (show (0:ℝ)∈Ici 0 by simp) hy hy
  simpa [aux] using h

theorem aux2_deriv (y : ℝ) : HasDerivAt aux2 (4*Real.sinh y*aux y) y := by
  have hd := ((hasDerivAt_id y).mul ((hasDerivAt_const y (3:ℝ)).add
    (((Real.hasDerivAt_sinh y).pow 2).const_mul 2))).sub
    (((Real.hasDerivAt_sinh y).const_mul 3).mul (Real.hasDerivAt_cosh y))
  convert hd using 1
  · funext x; rfl
  · simp only [aux]
    simp only [Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat]
    ring_nf
    nlinarith [Real.cosh_sq_sub_sinh_sq y]

theorem aux2_nonneg (y : ℝ) (hy : 0≤y) : 0 ≤ aux2 y := by
  have hm : MonotoneOn aux2 (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (aux2_deriv y).continuousAt.continuousWithinAt
    · exact fun y _ => (aux2_deriv y).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(aux2_deriv z).deriv]
      have hz' : 0<z := by simpa using hz
      have ha := aux_nonneg z hz'.le
      positivity
  have h := hm (show (0:ℝ)∈Ici 0 by simp) hy hy
  simpa [aux2] using h

theorem ratio_deriv (y : ℝ) (hy : 0<y) :
    HasDerivAt ratio (-y^2*aux2 y/Real.sinh y^4) y := by
  have hsy := (Real.sinh_pos_iff.mpr hy).ne'
  have hd := (((hasDerivAt_id y).pow 3).mul (Real.hasDerivAt_cosh y)).div
    ((Real.hasDerivAt_sinh y).pow 3) (pow_ne_zero _ hsy)
  convert hd using 1
  · funext x; rfl
  · unfold aux2
    simp only [Pi.pow_apply,Pi.mul_apply,id_eq,Nat.cast_ofNat]
    field_simp [hsy]
    ring_nf
    have hpoly := Real.cosh_sq_sub_sinh_sq y
    nlinarith [congrArg (fun z : ℝ => z * (y^3*Real.sinh y^2)) hpoly, congrArg (fun z : ℝ => z * y^3) hpoly]

theorem ratio_anti : AntitoneOn ratio (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun y hy => (ratio_deriv y hy).continuousAt.continuousWithinAt
  · intro y hy
    exact (ratio_deriv y (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0<y := by simpa using hy
    rw [(ratio_deriv y hy').deriv]
    have ha := aux2_nonneg y hy'.le
    have hn : 0≤y^2*aux2 y := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem deriv_ratio (t s : ℝ) (ht:0<t) (hs:0<s) :
    -deriv (projectionDensity t) s=2/s^3*ratio (s/(2*t)) := by
  rw [deriv_formula t s ht hs]
  unfold ratio
  field_simp
  <;> ring

theorem deriv_mono (t u s : ℝ) (ht:0<t) (htu:t≤u) (hs:0<s) :
    -deriv (projectionDensity t) s ≤ -deriv (projectionDensity u) s := by
  have hu := lt_of_lt_of_le ht htu
  rw [deriv_ratio t s ht hs,deriv_ratio u s hu hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ratio_anti (show 0<s/(2*u) by positivity) (show 0<s/(2*t) by positivity)
  exact div_le_div_of_nonneg_left hs.le (mul_pos (show (0:ℝ)<2 by norm_num) ht) (mul_le_mul_of_nonneg_left htu (show (0:ℝ)≤2 by norm_num))
theorem ratio_limit : Tendsto ratio (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0<y := self_mem_nhdsWithin
  have he := Real.isEquivalent_sinh.mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hn : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), id y ≠ 0 := hpos.mono fun y hy => ne_of_gt hy
  have hq := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp he
  have hcos : Tendsto Real.cosh (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hh : ContinuousAt Real.cosh (0:ℝ) := Real.continuous_cosh.continuousAt
    simpa using hh.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hh := hcos.div (hq.pow 3) (by norm_num : (1:ℝ)^3 ≠ 0)
  convert hh.congr' (hpos.mono fun y hy => by
    change Real.cosh y / (Real.sinh y / y)^3 = ratio y
    unfold ratio
    field_simp [hy.ne', (Real.sinh_pos_iff.mpr hy).ne']
    <;> ring) using 1
  norm_num

theorem ratio_le_one (y : ℝ) (hy : 0<y) : ratio y ≤ 1 := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ratio_limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with x hx hxy
  exact ratio_anti hx hy hxy.le

theorem deriv_le (t s : ℝ) (ht:0<t) (hs:0<s) :
    -deriv (projectionDensity t) s ≤ 2/s^3 := by
  rw [deriv_ratio t s ht hs]
  simpa using mul_le_mul_of_nonneg_left (ratio_le_one _ (by positivity : 0<s/(2*t))) (by positivity : 0≤2/s^3)

theorem deriv_limit (s : ℝ) (hs : 0<s) :
    Tendsto (fun t => -deriv (projectionDensity t) s) atTop (𝓝 (2/s^3)) := by
  have hsmall : Tendsto (fun t : ℝ => s/(2*t)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul (s/2)
    convert h using 1
    · funext t; ring
    · ring
  have hp : Tendsto (fun t : ℝ => s/(2*t)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hsmall,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_pos hs (mul_pos (show (0:ℝ)<2 by norm_num) ht)
  have h := (ratio_limit.comp hp).const_mul (2/s^3)
  simpa only [mul_one] using h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht => (deriv_ratio t s ht hs).symm)

theorem radial_nonneg (t r : ℝ) (ht:0<t) (hr:0<r) : 0≤radialDensity t r := by
  unfold radialDensity lineVolume
  apply mul_nonneg (by positivity)
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro s hs
  have hs' : 0<s := lt_trans hr hs
  exact div_nonneg (deriv_nonneg t s ht hs') (Real.sqrt_nonneg _)

theorem radial_measurable (t : ℝ) : Measurable (radialDensity t) := by
  open MeasureTheory in
  unfold radialDensity lineVolume
  have h : Measurable (fun p : ℝ × ℝ => (if p.1 < p.2 then
      -deriv (projectionDensity t) p.2 / Real.sqrt (p.2^2-p.1^2) else 0)) := by
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    · exact ((measurable_deriv _).comp measurable_snd).neg.div
        (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)))
    · exact measurable_const
  have hi := h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  apply measurable_const.mul
  convert hi.measurable using 1
  funext r
  change (∫ s in Ioi r, -deriv (projectionDensity t) s / Real.sqrt (s^2-r^2)) = _
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : r < s <;> simp [hs]


open MeasureTheory

def primitive (r s : ℝ) := (Real.arccos (r/s)+(r/s)*Real.sqrt (1-(r/s)^2))/r^3

def major (r s : ℝ) := (2/s^3)/Real.sqrt (s^2-r^2)

theorem primitive_deriv (r s : ℝ) (hr:0<r) (hs:r<s) :
    HasDerivAt (primitive r) (major r s) s := by
  have hs0 := (lt_trans hr hs).ne'
  have hz : 0 < r/s := div_pos hr (lt_trans hr hs)
  have hz1 : r/s < 1 := (div_lt_one (lt_trans hr hs)).2 hs
  have hzz : 0<1-(r/s)^2 := by nlinarith
  have hq := (hasDerivAt_const s r).div (hasDerivAt_id s) hs0
  have harg := (hasDerivAt_const s (1:ℝ)).sub (hq.pow 2)
  have hsqrt := harg.sqrt hzz.ne'
  have hac := (Real.hasDerivAt_arccos (by linarith : r/s ≠ -1) (by linarith : r/s ≠ 1)).comp s hq
  have h := (hac.add (hq.mul hsqrt)).div_const (r^3)
  convert h using 1
  · funext x; rfl
  · let q := Real.sqrt (1-(r/s)^2)
    have hS : q*s=Real.sqrt (s^2-r^2) := by
      calc
        q*s = q*Real.sqrt (s^2) := by rw [Real.sqrt_sq (lt_trans hr hs).le]
        _ = Real.sqrt ((1-(r/s)^2)*s^2) := (Real.sqrt_mul hzz.le _).symm
        _ = _ := by congr 1; field_simp
    have hSq : q^2=1-(r/s)^2 := Real.sq_sqrt hzz.le
    have hSpos : 0<q := Real.sqrt_pos.2 hzz
    have hpoly : q^2*s^2=s^2-r^2 := by rw [hSq]; field_simp
    unfold major
    rw [← hS]
    change (2/s^3)/(q*s) =
      (-(1/q)*((0*s-r*1)/s^2) + (((0*s-r*1)/s^2)*q +
        (r/s)*((0-(2:ℝ)*(r/s)^((2:ℕ)-1)*((0*s-r*1)/s^2))/(2*q))))/r^3
    field_simp [hr.ne',hs0,hSpos.ne']
    ring_nf
    have hinv : s*s⁻¹=1 := mul_inv_cancel₀ hs0
    nlinarith [congrArg (fun z : ℝ => z*r) hpoly, congrArg (fun z : ℝ => z*r^3) hinv]

theorem major_nonneg (r s : ℝ) (hr : 0<r) (hs:r<s) : 0 ≤ major r s := by
  have hs' := lt_trans hr hs
  unfold major
  positivity

theorem primitive_continuous (r : ℝ) (hr : 0<r) :
    ContinuousWithinAt (primitive r) (Ici r) r := by
  unfold primitive
  have hd : ContinuousAt (fun s : ℝ => r/s) r := continuousAt_const.div continuousAt_id hr.ne'
  exact (((Real.continuous_arccos.continuousAt.comp hd).add
    (hd.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hd.pow 2))))).div_const _).continuousWithinAt

theorem primitive_lim (r : ℝ) :
    Tendsto (primitive r) atTop (𝓝 (Real.pi/2/r^3)) := by
  have hz : Tendsto (fun s : ℝ => r/s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul r
  have hac := Real.continuous_arccos.continuousAt.tendsto.comp hz
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub (hz.pow 2))
  have h := (hac.add (hz.mul hsq)).div_const (r^3)
  change Tendsto (fun s => (Real.arccos (r/s)+(r/s)*Real.sqrt (1-(r/s)^2))/r^3) atTop _
  simpa [Function.comp_def] using h

theorem major_integrable (r : ℝ) (hr:0<r) : IntegrableOn (major r) (Ioi r) :=
  integrableOn_Ioi_deriv_of_nonneg (primitive_continuous r hr)
    (fun s hs => primitive_deriv r s hr hs) (fun s hs => major_nonneg r s hr hs) (primitive_lim r)

theorem major_integral (r : ℝ) (hr:0<r) :
    (∫ s in Ioi r, major r s) = Real.pi/2/r^3 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (primitive_continuous r hr)
    (fun s hs => primitive_deriv r s hr hs) (fun s hs => major_nonneg r s hr hs) (primitive_lim r)]
  simp [primitive,hr.ne']

def kern (t r s : ℝ) := -deriv (projectionDensity t) s / Real.sqrt (s^2-r^2)

theorem kern_measurable (t r : ℝ) : Measurable (kern t r) :=
  (measurable_deriv _).neg.div (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const))

theorem kern_nonneg (t r s : ℝ) (ht:0<t) (hr:0<r) (hs:r<s) : 0≤kern t r s :=
  div_nonneg (deriv_nonneg t s ht (lt_trans hr hs)) (Real.sqrt_nonneg _)

theorem kern_le_major (t r s : ℝ) (ht:0<t) (hr:0<r) (hs:r<s) :
    kern t r s ≤ major r s :=
  div_le_div_of_nonneg_right (deriv_le t s ht (lt_trans hr hs)) (Real.sqrt_nonneg _)

theorem radial_integrable (t r : ℝ) (ht:0<t) (hr:0<r) : IntegrableOn (kern t r) (Ioi r) := by
  apply (major_integrable r hr).mono' (kern_measurable t r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (kern_nonneg t r s ht hr hs)]
  exact kern_le_major t r s ht hr hs

theorem radial_mono (t u r : ℝ) (ht:0<t) (htu:t≤u) (hr:0<r) :
    radialDensity t r ≤ radialDensity u r := by
  unfold radialDensity lineVolume
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on (radial_integrable t r ht hr)
    (radial_integrable u r (ht.trans_le htu) hr) measurableSet_Ioi
  intro s hs
  exact div_le_div_of_nonneg_right (deriv_mono t u s ht htu (hr.trans hs)) (Real.sqrt_nonneg _)

theorem radial_limit (r : ℝ) (hr:0<r) :
    Tendsto (fun t => radialDensity t r) atTop (𝓝 (limitingDensity r)) := by
  have hh : Tendsto (fun t => ∫ s in Ioi r, kern t r s) atTop (𝓝 (∫ s in Ioi r, major r s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (major r)
    · exact Filter.Eventually.of_forall (fun t => (kern_measurable t r).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (kern_nonneg t r s ht hr hs)]
      exact kern_le_major t r s ht hr hs
    · exact major_integrable r hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (deriv_limit s (lt_trans hr hs)).div_const _
  have h := hh.const_mul (1/Real.pi)
  rw [major_integral r hr] at h
  convert h using 1
  · funext t; rfl
  · unfold limitingDensity
    field_simp [Real.pi_ne_zero]

end
end WPMScalar

namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
theorem semicircle_kernel (R : ℝ) (hR : 0<R) :
    ∫⁻ y in Ioo (-R) R, ENNReal.ofReal (1 / Real.sqrt (R^2-y^2)) =
      ENNReal.ofReal Real.pi := by
  let f (y : ℝ) := Real.arcsin (y/R)
  let f' (y : ℝ) := 1/Real.sqrt (R^2-y^2)
  have hnorm (y : ℝ) (hy : y∈Ioo (-R) R) : -1<y/R ∧ y/R<1 := by
    constructor
    · apply (lt_div_iff₀ hR).2
      simpa using hy.1
    · apply (div_lt_iff₀ hR).2
      simpa using hy.2
  have hf' : ∀ y∈Ioo (-R) R, HasDerivWithinAt f (f' y) (Ioo (-R) R) y := by
    intro y hy
    obtain ⟨h1,h2⟩ := hnorm y hy
    have hd := (Real.hasDerivAt_arcsin h1.ne' h2.ne).comp y ((hasDerivAt_id y).div_const R)
    apply (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp [f']
    have hp : 0≤1-(y/R)^2 := by nlinarith
    have hs : Real.sqrt (R^2-y^2)=R*Real.sqrt (1-(y/R)^2) := by
      calc
        _ = Real.sqrt (R^2*(1-(y/R)^2)) := by congr 1; field_simp
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le]
    rw [hs]
    ring
  have hmono : MonotoneOn f (Ioo (-R) R) := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_arcsin.monotoneOn
    · exact ⟨(hnorm x hx).1.le,(hnorm x hx).2.le⟩
    · exact ⟨(hnorm y hy).1.le,(hnorm y hy).2.le⟩
    · exact div_le_div_of_nonneg_right hxy hR.le
  have himage : f '' Ioo (-R) R = Ioo (-(Real.pi/2)) (Real.pi/2) := by
    ext θ
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (hnorm y hy).1,Real.arcsin_lt_pi_div_two.mpr (hnorm y hy).2⟩
    · intro hθ
      have hs := Real.mapsTo_sin_Ioo hθ
      refine ⟨R*Real.sin θ,⟨?_,?_⟩,?_⟩
      · nlinarith [mul_lt_mul_of_pos_left hs.1 hR]
      · nlinarith [mul_lt_mul_of_pos_left hs.2 hR]
      · dsimp [f]
        rw [mul_comm,mul_div_cancel_right₀ _ hR.ne']
        exact Real.arcsin_sin hθ.1.le hθ.2.le
  have hh := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hf' hmono (fun _=>1)
  rw [himage] at hh
  simpa [f',Real.volume_Ioo,show Real.pi/2 - -(Real.pi/2)=Real.pi by ring] using hh.symm
theorem derivative_tail (t a : ℝ) (ha : 0<a)
    (hderiv : ∀ s>0, DifferentiableAt ℝ (WPM.projectionDensity t) s)
    (hn : ∀ s>0, 0 ≤ -deriv (WPM.projectionDensity t) s)
    (htend : Tendsto (WPM.projectionDensity t) atTop (𝓝 0)) :
    IntegrableOn (fun s => -deriv (WPM.projectionDensity t) s) (Ioi a) ∧
    (∫ s in Ioi a, -deriv (WPM.projectionDensity t) s) = WPM.projectionDensity t a := by
  have hd : ∀ s∈Ici a, HasDerivAt (fun s=> -WPM.projectionDensity t s) (-deriv (WPM.projectionDensity t) s) s :=
    fun s hs => (hderiv s (ha.trans_le hs)).hasDerivAt.neg
  have hp : ∀ s∈Ioi a, 0≤ -deriv (WPM.projectionDensity t) s := fun s hs=>hn s (ha.trans hs)
  have hl : Tendsto (fun s=> -WPM.projectionDensity t s) atTop (𝓝 0) := by simpa using htend.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl⟩
end
end WPMProjection

noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 3000000

def weight (t s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (-deriv (WPM.projectionDensity t) s)
def kernel (u s y : ℝ) : ℝ≥0∞ :=
  if WPM.radius (u,y) < s then ENNReal.ofReal (1/Real.sqrt (s^2-u^2-y^2)) else 0
lemma measurable_radius : Measurable WPM.radius := by unfold WPM.radius; fun_prop
lemma measurable_weight (t : ℝ) : Measurable (weight t) := by
  unfold weight
  exact (measurable_deriv (f:=WPM.projectionDensity t)).neg.ennreal_ofReal
lemma measurable_kernel (u : ℝ) : Measurable (fun p : ℝ×ℝ => kernel u p.2 p.1) := by
  unfold kernel
  apply Measurable.ite
  · exact measurableSet_lt (measurable_radius.comp (by fun_prop)) measurable_snd
  · fun_prop
  · fun_prop
lemma radius_ge_abs (u y : ℝ) : |u| ≤ WPM.radius (u,y) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs]
  change u^2 ≤ Real.sqrt (u^2+y^2)^2
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg y]
lemma radius_sq (u y : ℝ) : (WPM.radius (u,y))^2=u^2+y^2 := by
  unfold WPM.radius
  rw [Real.sq_sqrt (by positivity)]
lemma radius_pos_of_fst (u y : ℝ) (hu : u≠0) : 0<WPM.radius (u,y) :=
  (abs_pos.mpr hu).trans_le (radius_ge_abs u y)
theorem kernel_integral (u s : ℝ) :
    (∫⁻ y, kernel u s y) = if |u| < s then ENNReal.ofReal Real.pi else 0 := by
  classical
  by_cases hs : |u| < s
  · rw [if_pos hs]
    let R := Real.sqrt (s^2-u^2)
    have hs0 := (abs_nonneg u).trans_lt hs
    have hsq : u^2<s^2 := by
      rw [sq_lt_sq,abs_of_nonneg hs0.le]
      exact hs
    have hR : 0<R := Real.sqrt_pos.2 (sub_pos.mpr hsq)
    have hR2 : R^2=s^2-u^2 := Real.sq_sqrt (sub_nonneg.mpr hsq.le)
    have hcond (y : ℝ) : WPM.radius (u,y)<s ↔ y∈Ioo (-R) R := by
      rw [← sq_lt_sq₀ (show 0≤WPM.radius (u,y) from Real.sqrt_nonneg _) hs0.le,radius_sq]
      have he : u^2+y^2<s^2 ↔ y^2<R^2 := by rw [hR2]; constructor <;> intro h <;> linarith
      rw [he,sq_lt_sq,abs_of_nonneg hR.le,abs_lt]
      rfl
    have he : (fun y => kernel u s y) =
        (Ioo (-R) R).indicator (fun y=>ENNReal.ofReal (1/Real.sqrt (R^2-y^2))) := by
      funext y
      by_cases h : WPM.radius (u,y)<s
      · have hy := (hcond y).1 h
        simp [kernel,h,hy,hR2]
      · have hy : y∉Ioo (-R) R := fun hy=>h ((hcond y).2 hy)
        simp [kernel,h,hy]
    rw [he,lintegral_indicator measurableSet_Ioo]
    exact semicircle_kernel R hR
  · simp only [if_neg hs]
    have he (y : ℝ) : kernel u s y = 0 := by
      unfold kernel
      rw [if_neg (fun h => hs ((radius_ge_abs u y).trans_lt h))]
    simp [he]
lemma radial_lintegral (t u y : ℝ) (hu : u≠0)
    (hInt : ∀ r>0, IntegrableOn (fun s => -deriv (WPM.projectionDensity t) s / Real.sqrt (s^2-r^2)) (Ioi r))
    (hn : ∀ s>0, 0≤ -deriv (WPM.projectionDensity t) s) :
    ENNReal.ofReal (WPM.radialDensity t (WPM.radius (u,y))) =
      ENNReal.ofReal (1/Real.pi) * ∫⁻ s, weight t s * kernel u s y := by
  let r := WPM.radius (u,y)
  have hr : 0<r := radius_pos_of_fst u y hu
  have hi := hInt r hr
  have hnn : 0≤ᵐ[volume.restrict (Ioi r)] (fun s => -deriv (WPM.projectionDensity t) s/Real.sqrt (s^2-r^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact div_nonneg (hn s (hr.trans hs)) (Real.sqrt_nonneg _)
  unfold WPM.radialDensity WPM.lineVolume
  change ENNReal.ofReal ((1/Real.pi)*∫ s in Ioi r, -deriv (WPM.projectionDensity t) s/Real.sqrt (s^2-r^2)) = _
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi hnn, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  apply lintegral_congr
  intro s
  by_cases hs : r<s
  · rw [indicator_of_mem hs]
    unfold kernel weight
    rw [if_pos hs]
    have he : s^2-u^2-y^2=s^2-r^2 := by dsimp [r]; rw [radius_sq]; ring
    rw [he]
    change ENNReal.ofReal (-deriv (WPM.projectionDensity t) s/Real.sqrt (s^2-r^2)) = _
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (hn s (hr.trans hs)),one_div]
  · rw [indicator_of_notMem hs]
    simp [kernel,show ¬ WPM.radius (u,y)<s from hs]
theorem horizontal_marginal (t u : ℝ) (hu : u≠0)
    (hInt : ∀ r>0, IntegrableOn (fun s => -deriv (WPM.projectionDensity t) s / Real.sqrt (s^2-r^2)) (Ioi r))
    (hderiv : ∀ s>0, DifferentiableAt ℝ (WPM.projectionDensity t) s)
    (hn : ∀ s>0,0≤ -deriv (WPM.projectionDensity t) s)
    (htend : Tendsto (WPM.projectionDensity t) atTop (𝓝 0)) :
    (∫⁻ y,ENNReal.ofReal (WPM.radialDensity t (WPM.radius (u,y)))) =
      ENNReal.ofReal (WPM.projectionDensity t |u|) := by
  have hu' : 0 < |u| := abs_pos.mpr hu
  obtain ⟨hi,hval⟩ := derivative_tail t |u| hu' hderiv hn htend
  have hm : Measurable (fun p : ℝ×ℝ=>weight t p.2 * kernel u p.2 p.1) :=
    ((measurable_weight t).comp measurable_snd).mul (measurable_kernel u)
  have hinner (s : ℝ) : (∫⁻ y, weight t s * kernel u s y) =
      if |u| < s then weight t s * ENNReal.ofReal Real.pi else 0 := by
    rw [lintegral_const_mul' (weight t s) _ (by unfold weight; exact ENNReal.ofReal_ne_top),kernel_integral]
    split <;> simp
  have ht : (∫⁻ s in Ioi |u|, weight t s) = ENNReal.ofReal (WPM.projectionDensity t |u|) := by
    rw [← hval]
    symm
    apply ofReal_integral_eq_lintegral_ofReal hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hn s (hu'.trans hs)
  calc
    _ = ∫⁻ y, ENNReal.ofReal (1/Real.pi) * ∫⁻ s, weight t s * kernel u s y := by
      apply lintegral_congr
      intro y
      exact radial_lintegral t u y hu hInt hn
    _ = ENNReal.ofReal (1/Real.pi) * ∫⁻ s, ∫⁻ y, weight t s * kernel u s y := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hm.aemeasurable]
    _ = ENNReal.ofReal (1/Real.pi) * ∫⁻ s in Ioi |u|, weight t s * ENNReal.ofReal Real.pi := by
      congr 1
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro s
      rw [hinner]
      by_cases h : |u| < s <;> simp [h]
    _ = (ENNReal.ofReal (1/Real.pi)*ENNReal.ofReal Real.pi) * ∫⁻ s in Ioi |u|, weight t s := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ (by positivity : Real.pi≠0),ENNReal.ofReal_one,one_mul,ht]
end WPMProjection
end

noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 2000000
def rot (u P : WPM.Point) : WPM.Point :=
  (WPM.dot u P, -u.2*P.1+u.1*P.2)
lemma rot_measurable (u : WPM.Point) : Measurable (rot u) := by unfold rot WPM.dot; fun_prop
lemma norm_sq_unit (u : WPM.Point) (hu : WPM.radius u=1) : u.1^2+u.2^2=1 := by
  unfold WPM.radius at hu
  have hh := congrArg (fun x:ℝ=>x^2) hu
  rw [Real.sq_sqrt (by positivity)] at hh
  norm_num at hh
  exact hh
lemma rot_radius (u P : WPM.Point) (hu : WPM.radius u=1) : WPM.radius (rot u P)=WPM.radius P := by
  unfold WPM.radius rot WPM.dot
  dsimp
  congr 1
  calc
    _ = (u.1^2+u.2^2)*(P.1^2+P.2^2) := by ring
    _ = _ := by rw [norm_sq_unit u hu,one_mul]
lemma radius_zero (P : WPM.Point) : WPM.radius P=0 ↔ P=(0,0) := by
  unfold WPM.radius
  constructor
  · intro h
    have hh := congrArg (fun x:ℝ=>x^2) h
    rw [Real.sq_sqrt (by positivity)] at hh
    simp only [zero_pow (by decide : (2:Nat)≠0)] at hh
    exact Prod.ext (by nlinarith [sq_nonneg P.2]) (by nlinarith [sq_nonneg P.1])
  · rintro rfl
    norm_num
lemma rot_punctured (u P : WPM.Point) (hu : WPM.radius u=1) :
    rot u P ∈ WPM.punctured ↔ P∈WPM.punctured := by
  unfold WPM.punctured
  change rot u P≠(0,0) ↔ P≠(0,0)
  exact not_congr ((radius_zero (rot u P)).symm.trans ((by rw [rot_radius u P hu] : WPM.radius (rot u P)=0 ↔ WPM.radius P=0).trans (radius_zero P)))
def mulIso (a : ℂ) (ha : ‖a‖=1) : ℂ ≃ₗᵢ[ℝ] ℂ := by
  have hne : a≠0 := by intro h; simp [h] at ha
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z=>a*z
      invFun := fun z=>a⁻¹*z
      left_inv := fun z=>by change a⁻¹*(a*z)=z; rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]
      right_inv := fun z=>by change a*(a⁻¹*z)=z; rw [← mul_assoc,mul_inv_cancel₀ hne,one_mul]
      map_add' := fun x y=>mul_add _ _ _
      map_smul' := by intro r z; simp [Complex.real_smul,mul_left_comm] }
  exact { toLinearEquiv := e, norm_map' := fun z=>by change ‖a*z‖=‖z‖; rw [norm_mul,ha,one_mul] }
lemma rot_preserving (u : WPM.Point) (hu : WPM.radius u=1) :
    MeasurePreserving (rot u) WPM.area WPM.area := by
  let a : ℂ := ⟨u.1,-u.2⟩
  have ha : ‖a‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (u.1*u.1 + (-u.2)*(-u.2))=1
    rw [show u.1*u.1+(-u.2)*(-u.2)=u.1^2+u.2^2 by ring,norm_sq_unit u hu,Real.sqrt_one]
  have h := Complex.volume_preserving_equiv_real_prod.comp
    ((mulIso a ha).measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm)
  have he : (Complex.measurableEquivRealProd ∘ ((mulIso a ha) : ℂ→ℂ) ∘ Complex.measurableEquivRealProd.symm) = rot u := by
    funext P
    apply Prod.ext
    · change (a * (⟨P.1,P.2⟩ : ℂ)).re = WPM.dot u P
      simp [a,Complex.mul_re,WPM.dot]
    · change (a * (⟨P.1,P.2⟩ : ℂ)).im = -u.2*P.1+u.1*P.2
      simp [a,Complex.mul_im]
      ring
  rw [he] at h
  change MeasurePreserving (rot u) ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
  rw [← Measure.volume_eq_prod ℝ ℝ]
  exact h
lemma punctured_measurable : MeasurableSet WPM.punctured := by
  exact (measurableSet_singleton ((0,0):WPM.Point)).compl
lemma scaled_origin_zero (t : ℝ) : WPM.scaled t {(0,0)}=0 := by
  rw [WPM.scaled,withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _)]
  have he : ({(0,0)} : Set WPM.Point)∩WPM.punctured=∅ := by
    ext P
    simp [WPM.punctured]
  rw [he]
  simp
theorem rot_scaled (t : ℝ) (u : WPM.Point) (hu : WPM.radius u=1)
    (hρ : Measurable (WPM.radialDensity t)) :
    Measure.map (rot u) (WPM.scaled t) = WPM.scaled t := by
  have hm := rot_preserving u hu
  let f (P : WPM.Point) := ENNReal.ofReal (WPM.radialDensity t (WPM.radius P))
  have hf : Measurable f := ((hρ.comp (by unfold WPM.radius; fun_prop)).ennreal_ofReal)
  ext E hE
  rw [Measure.map_apply hm.measurable hE]
  unfold WPM.scaled
  rw [withDensity_apply _ (hm.measurable hE),withDensity_apply _ hE,Measure.restrict_restrict (hm.measurable hE),Measure.restrict_restrict hE]
  change (∫⁻ P in rot u ⁻¹' E∩WPM.punctured,f P ∂WPM.area) =
    ∫⁻ P in E∩WPM.punctured,f P ∂WPM.area
  have he : rot u ⁻¹' (E∩WPM.punctured) = rot u ⁻¹' E∩WPM.punctured := by
    ext P
    simp [rot_punctured u P hu]
  rw [← he]
  have hcomp := hm.setLIntegral_comp_preimage (hE.inter punctured_measurable) hf
  simpa [f,rot_radius u _ hu] using hcomp
end WPMProjection
end

noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 2000000

def q (s : ℝ) := Real.exp (-s)
def survival (s : ℝ) := q s/(1-q s)
def stopLoss (s : ℝ) := -Real.log (1-q s)
def stopPrimitive (a s : ℝ) := (s-a)*survival s+stopLoss s
lemma q_pos (s : ℝ) : 0<q s := Real.exp_pos _
lemma q_lt_one (s : ℝ) (hs : 0<s) : q s<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
lemma q_lim : Tendsto q atTop (𝓝 0) := by
  exact Real.tendsto_exp_neg_atTop_nhds_zero
lemma g_q (s : ℝ) (hs : 0<s) : WPM.g s=q s/(1-q s)^2 := by
  let e := Real.exp (s/2)
  have he : 1<e := Real.one_lt_exp_iff.mpr (by positivity)
  have he0 : 0<e := zero_lt_one.trans he
  have hq : q s=e⁻¹^2 := by
    unfold q
    dsimp [e]
    rw [← Real.exp_neg,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hsin : Real.sinh (s/2) = (e-e⁻¹)/2 := by rw [Real.sinh_eq,Real.exp_neg]
  unfold WPM.g
  rw [hsin,hq]
  have h1 : 0<e-e⁻¹ := by
    have hinv : e⁻¹<1 := inv_lt_one_of_one_lt₀ he
    linarith
  have h2 : 1-e⁻¹^2≠0 := by
    rw [← hq]
    exact (sub_pos.mpr (q_lt_one s hs)).ne'
  field_simp
  ring
lemma q_deriv (s : ℝ) : HasDerivAt q (-q s) s := by
  have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  rw [mul_neg_one] at h
  exact h
lemma survival_deriv (s : ℝ) (hs : 0<s) :
    HasDerivAt survival (-WPM.g s) s := by
  have hn : 1-q s≠0 := (sub_pos.mpr (q_lt_one s hs)).ne'
  have h := (q_deriv s).div ((hasDerivAt_const s (1:ℝ)).sub (q_deriv s)) hn
  refine h.congr_deriv ?_
  change (-q s*(1-q s)-q s*(0- -q s))/(1-q s)^2 = -WPM.g s
  rw [g_q s hs]
  ring
lemma stopLoss_deriv (s : ℝ) (hs : 0<s) :
    HasDerivAt stopLoss (-survival s) s := by
  have hn : 1-q s≠0 := (sub_pos.mpr (q_lt_one s hs)).ne'
  have h := ((Real.hasDerivAt_log hn).comp s ((hasDerivAt_const s (1:ℝ)).sub (q_deriv s))).neg
  refine h.congr_deriv ?_
  simp [survival,div_eq_mul_inv,mul_comm]
lemma stopPrimitive_deriv (a s : ℝ) (hs : 0<s) :
    HasDerivAt (stopPrimitive a) (-(s-a)*WPM.g s) s := by
  have h := (((hasDerivAt_id s).sub_const a).mul (survival_deriv s hs)).add (stopLoss_deriv s hs)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring
lemma stopPrimitive_lim (a : ℝ) : Tendsto (stopPrimitive a) atTop (𝓝 0) := by
  have hsq : Tendsto (fun s:ℝ=> s*q s) atTop (𝓝 0) := by
    simpa [q] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hprod : Tendsto (fun s:ℝ=> (s-a)*q s) atTop (𝓝 0) := by
    have h := hsq.sub (q_lim.const_mul a)
    simpa [sub_mul] using h
  have hden : Tendsto (fun s:ℝ=>1-q s) atTop (𝓝 1) := by simpa using q_lim.const_sub 1
  have hsurv : Tendsto (fun s:ℝ => (s-a)*survival s) atTop (𝓝 0) := by
    have h := hprod.div hden (by norm_num : (1:ℝ)≠0)
    convert h using 1
    · funext s; simp [survival,mul_div_assoc]
    · simp
  have hlog : Tendsto stopLoss atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hden).neg
    change Tendsto (fun s=> -Real.log (1-q s)) atTop (𝓝 0)
    simpa only [Function.comp_def,Real.log_one,neg_zero] using h
  change Tendsto (fun s=>(s-a)*survival s+stopLoss s) atTop (𝓝 0)
  simpa only [add_zero] using hsurv.add hlog
theorem stop_loss_integral (a : ℝ) (ha : 0<a) :
    IntegrableOn (fun s=> (s-a)*WPM.g s) (Ioi a) ∧
      (∫ s in Ioi a,(s-a)*WPM.g s)=stopLoss a := by
  have hd : ∀ s∈Ici a,HasDerivAt (stopPrimitive a) (-(s-a)*WPM.g s) s :=
    fun s hs=>stopPrimitive_deriv a s (ha.trans_le hs)
  have hn : ∀ s∈Ioi a,-(s-a)*WPM.g s≤0 := by
    intro s hs
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.le)) (by unfold WPM.g; positivity)
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd hn (stopPrimitive_lim a)
  have hv := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn (stopPrimitive_lim a)
  have he : (fun s=> -(s-a)*WPM.g s) = fun s=> -((s-a)*WPM.g s) := by funext s; ring
  rw [he] at hi hv
  refine ⟨integrable_neg_iff.mp hi,?_⟩
  rw [integral_neg] at hv
  simp [stopPrimitive] at hv
  linarith
end WPMProjection
end


noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 3000000
lemma projection_limit (t : ℝ)
    (hn : ∀ s>0,0≤WPM.projectionDensity t s)
    (hle : ∀ s>0,WPM.projectionDensity t s≤1/s^2) :
    Tendsto (WPM.projectionDensity t) atTop (𝓝 0) := by
  have hh : Tendsto (fun s:ℝ=>1/s^2) atTop (𝓝 0) := by
    simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (by filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs using hn s hs)
    (by filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs using hle s hs)
def nonzeroLine : Set ℝ := {s | s≠0}
lemma nonzeroLine_measurable : MeasurableSet nonzeroLine := (measurableSet_singleton (0:ℝ)).compl
theorem fst_projection (t : ℝ) (hρ : Measurable (WPM.radialDensity t))
    (hInt : ∀ r>0, IntegrableOn (fun s => -deriv (WPM.projectionDensity t) s / Real.sqrt (s^2-r^2)) (Ioi r))
    (hderiv : ∀ s>0,DifferentiableAt ℝ (WPM.projectionDensity t) s)
    (hn : ∀ s>0,0≤ -deriv (WPM.projectionDensity t) s)
    (htend : Tendsto (WPM.projectionDensity t) atTop (𝓝 0)) :
    (Measure.map Prod.fst (WPM.scaled t)).restrict nonzeroLine =
      WPM.offZeroLine.withDensity (fun s => ENNReal.ofReal (WPM.projectionDensity t |s|)) := by
  let f (P : WPM.Point) := ENNReal.ofReal (WPM.radialDensity t (WPM.radius P))
  have hf : Measurable f := (hρ.comp measurable_radius).ennreal_ofReal
  ext E hE
  let T := E∩nonzeroLine
  have hT : MeasurableSet T := hE.inter nonzeroLine_measurable
  have hpre : Prod.fst ⁻¹' T ⊆ WPM.punctured := by
    intro P hP hp
    exact hP.2 (congrArg Prod.fst hp)
  rw [Measure.restrict_apply hE,Measure.map_apply measurable_fst hT,WPM.scaled,withDensity_apply _ (measurable_fst hT),
    Measure.restrict_restrict_of_subset hpre,withDensity_apply _ hE,WPM.offZeroLine,Measure.restrict_restrict hE]
  change (∫⁻ P in Prod.fst ⁻¹' T,f P ∂WPM.area) =
    ∫⁻ s in T,ENNReal.ofReal (WPM.projectionDensity t |s|)
  rw [← lintegral_indicator (measurable_fst hT),← lintegral_indicator hT]
  change (∫⁻ P, (Prod.fst ⁻¹' T).indicator f P ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod _ ((hf.indicator (measurable_fst hT)).aemeasurable)]
  apply lintegral_congr
  intro u
  by_cases hu : u∈T
  · rw [indicator_of_mem hu]
    have he : (fun y : ℝ => (Prod.fst ⁻¹' T).indicator f (u,y)) = fun y=>f (u,y) := by
      funext y
      rw [indicator_of_mem (show (u,y) ∈ Prod.fst ⁻¹' T from hu)]
    rw [he]
    exact horizontal_marginal t u hu.2 hInt hderiv hn htend
  · rw [indicator_of_notMem hu]
    have he : (fun y : ℝ => (Prod.fst ⁻¹' T).indicator f (u,y)) = fun _=>0 := by
      funext y
      rw [indicator_of_notMem (show (u,y) ∉ Prod.fst ⁻¹' T from hu)]
    rw [he]
    simp
theorem unit_projection (t : ℝ) (u : WPM.Point) (hu : WPM.radius u=1)
    (hρ : Measurable (WPM.radialDensity t))
    (hInt : ∀ r>0, IntegrableOn (fun s => -deriv (WPM.projectionDensity t) s / Real.sqrt (s^2-r^2)) (Ioi r))
    (hderiv : ∀ s>0,DifferentiableAt ℝ (WPM.projectionDensity t) s)
    (hn : ∀ s>0,0≤ -deriv (WPM.projectionDensity t) s)
    (htend : Tendsto (WPM.projectionDensity t) atTop (𝓝 0)) :
    WPM.projectedAwayFromZero t u =
      WPM.offZeroLine.withDensity (fun s => ENNReal.ofReal (WPM.projectionDensity t |s|)) := by
  unfold WPM.projectedAwayFromZero
  have he : WPM.dot u = Prod.fst ∘ rot u := rfl
  rw [he,← Measure.map_map measurable_fst (rot_measurable u),rot_scaled t u hu hρ]
  exact fst_projection t hρ hInt hderiv hn htend
theorem inv_sq_tail (s₀ : ℝ) (hs₀ : 0<s₀) :
    (∫⁻ s in Ioi s₀, ENNReal.ofReal (1/s^2)) = ENNReal.ofReal (1/s₀) := by
  have hd : ∀ s∈Ici s₀, HasDerivAt (fun s:ℝ=> -(s⁻¹)) (1/s^2) s := by
    intro s hs
    have h0 : s≠0 := (hs₀.trans_le hs).ne'
    have hh := (hasDerivAt_inv h0).neg
    rw [neg_neg] at hh
    rw [one_div]
    exact hh
  have hp : ∀ s∈Ioi s₀,0≤1/s^2 := by intro s hs; positivity
  have hl : Tendsto (fun s:ℝ=> -(s⁻¹)) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero : Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp hl
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [hv]; simp [one_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hp s hs
theorem unit_tail (t : ℝ) (u : WPM.Point) (s₀ : ℝ) (hs₀ : 0<s₀)
    (hproj : WPM.projectedAwayFromZero t u =
      WPM.offZeroLine.withDensity (fun s => ENNReal.ofReal (WPM.projectionDensity t |s|)))
    (hdot : Measurable (WPM.dot u))
    (hle : ∀ s>0, WPM.projectionDensity t s ≤ 1/s^2) :
    WPM.scaled t {P | s₀<WPM.dot u P} ≤ ENNReal.ofReal (1/s₀) := by
  have he : WPM.projectedAwayFromZero t u (Ioi s₀) = WPM.scaled t {P|s₀<WPM.dot u P} := by
    unfold WPM.projectedAwayFromZero
    rw [Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (fun s hs => (hs₀.trans hs).ne'),Measure.map_apply hdot measurableSet_Ioi]
    rfl
  rw [← he,hproj,withDensity_apply _ measurableSet_Ioi,WPM.offZeroLine,Measure.restrict_restrict_of_subset (fun s hs=>(hs₀.trans hs).ne'),← inv_sq_tail s₀ hs₀]
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  rw [abs_of_pos (hs₀.trans hs)]
  exact ENNReal.ofReal_le_ofReal (hle s (hs₀.trans hs))
end WPMProjection
end

noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 3000000

def unitDir (u : WPM.Point) : WPM.Point := (u.1/WPM.radius u,u.2/WPM.radius u)
lemma unitDir_radius (u : WPM.Point) (hu : u≠(0,0)) : WPM.radius (unitDir u)=1 := by
  let r := WPM.radius u
  have hr : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun h => hu ((radius_zero u).1 h)))
  have hsq : r^2=u.1^2+u.2^2 := by rcases u with ⟨x,y⟩; exact radius_sq x y
  unfold WPM.radius unitDir
  change Real.sqrt ((u.1/r)^2+(u.2/r)^2)=1
  rw [div_pow,div_pow,← add_div,← hsq,div_self (pow_ne_zero _ hr.ne'),Real.sqrt_one]
lemma dot_unitDir (u P : WPM.Point) (hu : u≠(0,0)) :
    WPM.dot u P=WPM.radius u*WPM.dot (unitDir u) P := by
  have hr : WPM.radius u≠0 := fun h=>hu ((radius_zero u).1 h)
  unfold WPM.dot unitDir
  dsimp
  field_simp
lemma projectionDensity_measurable (t : ℝ) : Measurable (WPM.projectionDensity t) := by
  unfold WPM.projectionDensity WPM.g
  fun_prop
lemma arbitrary_density_bound (t r : ℝ) (hr : 0<r)
    (hn : ∀ s>0,0≤WPM.projectionDensity t s)
    (hle : ∀ s>0,WPM.projectionDensity t s≤1/s^2)
    (s : ℝ) (hs : s≠0) :
    0≤WPM.projectionDensity t |s/r|/r ∧ WPM.projectionDensity t |s/r|/r≤r/s^2 := by
  have hpos : 0 < |s/r| := abs_pos.2 (div_ne_zero hs hr.ne')
  refine ⟨div_nonneg (hn _ hpos) hr.le,?_⟩
  have hh := div_le_div_of_nonneg_right (hle _ hpos) hr.le
  refine hh.trans_eq ?_
  rw [sq_abs,div_pow]
  field_simp

theorem arbitrary_projection (t : ℝ) (u : WPM.Point) (hu : u≠(0,0))
    (hunit : WPM.projectedAwayFromZero t (unitDir u) =
      WPM.offZeroLine.withDensity (fun s=>ENNReal.ofReal (WPM.projectionDensity t |s|)))
    (hn : ∀ s>0,0≤WPM.projectionDensity t s)
    (hle : ∀ s>0,WPM.projectionDensity t s≤1/s^2) :
    ∃ density : ℝ→ℝ, Measurable density ∧
      (∀ s,s≠0 → 0≤density s ∧ density s≤WPM.radius u/s^2) ∧
      WPM.projectedAwayFromZero t u =
        WPM.offZeroLine.withDensity (fun s=>ENNReal.ofReal (density s)) := by
  let r := WPM.radius u
  have hr : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun h=>hu ((radius_zero u).1 h)))
  let density (s : ℝ) := WPM.projectionDensity t |s/r|/r
  refine ⟨density, ((projectionDensity_measurable t).comp (by fun_prop)).div_const r,
    arbitrary_density_bound t r hr hn hle,?_⟩
  ext E hE
  let T := E∩nonzeroLine
  have hT : MeasurableSet T := hE.inter nonzeroLine_measurable
  let V := (fun x:ℝ=>r*x) ⁻¹' T
  have hV : MeasurableSet V := (by fun_prop : Measurable (fun x:ℝ=>r*x)) hT
  have hVnz : V⊆nonzeroLine := by
    intro x hx hx0
    apply hx.2
    simp [hx0]
  have hd : WPM.dot u = fun P=>r*WPM.dot (unitDir u) P := funext fun P=>dot_unitDir u P hu
  have he : WPM.projectedAwayFromZero t u E = WPM.projectedAwayFromZero t (unitDir u) V := by
    unfold WPM.projectedAwayFromZero
    rw [Measure.restrict_apply hE,Measure.restrict_apply hV]
    change (Measure.map (WPM.dot u) (WPM.scaled t)) T =
      (Measure.map (WPM.dot (unitDir u)) (WPM.scaled t)) (V ∩ nonzeroLine)
    rw [inter_eq_left.mpr hVnz]
    rw [Measure.map_apply (by unfold WPM.dot; fun_prop) hT,
      Measure.map_apply (by unfold WPM.dot; fun_prop) hV,hd]
    rfl
  rw [he,hunit,withDensity_apply _ hV,WPM.offZeroLine,Measure.restrict_restrict_of_subset (show V ⊆ {s : ℝ | s ≠ 0} from hVnz)]
  rw [withDensity_apply _ hE,Measure.restrict_restrict hE]
  change (∫⁻ s in V,ENNReal.ofReal (WPM.projectionDensity t |s|)) =
    ∫⁻ s in T,ENNReal.ofReal (density s)
  have himage : (fun s:ℝ=>s/r) '' T = V := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change r*(x/r)∈T
      have he : r*(x/r)=x := by field_simp
      rwa [he]
    · intro hy
      refine ⟨r*y,hy,?_⟩
      field_simp
  have hmono : MonotoneOn (fun x:ℝ=>x/r) T := fun a ha b hb hab=>div_le_div_of_nonneg_right hab hr.le
  have hder : ∀ x∈T,HasDerivWithinAt (fun s:ℝ=>s/r) (1/r) T x :=
    fun x hx=>((hasDerivAt_id x).div_const r).hasDerivWithinAt
  have hh := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hT hder hmono
    (fun s=>ENNReal.ofReal (WPM.projectionDensity t |s|))
  rw [← himage,hh]
  apply setLIntegral_congr_fun hT
  intro s hs
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold density
  ring
end WPMProjection
end

noncomputable section
namespace WPMProjection
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
set_option maxHeartbeats 3000000
lemma pressure_closed (x : WPM.Point) (a : ℝ) (ha : 0<a) (hr : 0<WPM.radius x) :
    WPM.pressure x a = ((WPM.radius x * stopLoss (a/WPM.radius x):ℝ):EReal) := by
  have hh := ((OneWirePressure x a ha).2.1 hr).1
  change WPM.pressure x a = ((-WPM.radius x*Real.log (1-Real.exp (-a/WPM.radius x)):ℝ):EReal) at hh
  rw [hh]
  congr 1
  unfold stopLoss q
  rw [neg_div]
  ring
theorem stop_weight_lintegral (r a : ℝ) (hr : 0<r) (ha : 0<a) :
    (∫⁻ s : ℝ in nonzeroLine, ENNReal.ofReal (WPM.g |s|) *
      ENNReal.ofReal (max (r*s-a) 0)) = ENNReal.ofReal (r*stopLoss (a/r)) := by
  have hac : 0<a/r := div_pos ha hr
  obtain ⟨hi,hv⟩ := stop_loss_integral (a/r) hac
  have hi' : IntegrableOn (fun s=>r*((s-a/r)*WPM.g s)) (Ioi (a/r)) := hi.const_mul r
  have hv' : (∫ s in Ioi (a/r), r*((s-a/r)*WPM.g s))=r*stopLoss (a/r) := by rw [integral_const_mul,hv]
  have hn : 0≤ᵐ[volume.restrict (Ioi (a/r))] (fun s=>r*((s-a/r)*WPM.g s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg hr.le (mul_nonneg (sub_nonneg.mpr hs.le) (by unfold WPM.g; positivity))
  rw [← hv',ofReal_integral_eq_lintegral_ofReal hi' hn,
    ← lintegral_indicator nonzeroLine_measurable,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases h : a/r<s
  · have hs : 0<s := hac.trans h
    have hpos : 0<r*s-a := sub_pos.mpr (by nlinarith [(div_lt_iff₀ hr).mp h])
    rw [indicator_of_mem (show s∈nonzeroLine from hs.ne'),indicator_of_mem (show s∈Ioi (a/r) from h)]
    rw [abs_of_pos hs,max_eq_left hpos.le]
    rw [← ENNReal.ofReal_mul (by unfold WPM.g; positivity)]
    congr 1
    field_simp
  · have hle : r*s-a≤0 := sub_nonpos.mpr (by nlinarith [(le_div_iff₀ hr).mp (le_of_not_gt h)])
    rw [indicator_of_notMem (show s∉Ioi (a/r) from h)]
    by_cases hs0 : s∈nonzeroLine
    · rw [indicator_of_mem hs0,max_eq_right hle,ENNReal.ofReal_zero,mul_zero]
    · rw [indicator_of_notMem hs0]
theorem representsPressure_of_projection
    (hunit : ∀ u : WPM.Point,WPM.radius u=1 →
      WPM.projectedAwayFromZero 1 u =
        WPM.offZeroLine.withDensity (fun s=>ENNReal.ofReal (WPM.projectionDensity 1 |s|))) :
    WPM.representsPressure WPM.base := by
  refine ⟨scaled_origin_zero 1,?_⟩
  intro x a ha
  by_cases hx : x=(0,0)
  · subst x
    have he : WPM.positivePart (0,0) a = 0 := by
      funext P
      simp [WPM.positivePart,WPM.dot,max_eq_right (neg_nonpos.mpr ha.le)]
    rw [he]
    have hh := (OneWirePressure (0,0) a ha).2.2 (by norm_num)
    change WPM.pressure (0,0) a=0 at hh
    rw [hh]
    simp
  · let r := WPM.radius x
    have hr : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun h=>hx ((radius_zero x).1 h)))
    let u := unitDir x
    have hu : WPM.radius u=1 := unitDir_radius x hx
    let f (s : ℝ) := ENNReal.ofReal (max (r*s-a) 0)
    have hf : Measurable f := by unfold f; fun_prop
    have hdot : Measurable (WPM.dot u) := by unfold WPM.dot; fun_prop
    have hp (P : WPM.Point) : ENNReal.ofReal (WPM.positivePart x a P)=f (WPM.dot u P) := by
      unfold WPM.positivePart f u r
      rw [dot_unitDir x P hx]
    have hl : (∫⁻ P, ENNReal.ofReal (WPM.positivePart x a P) ∂WPM.base) =
        ENNReal.ofReal (r*stopLoss (a/r)) := by
      calc
        _ = ∫⁻ P,f (WPM.dot u P) ∂WPM.scaled 1 := by apply lintegral_congr; exact hp
        _ = ∫⁻ s,f s ∂Measure.map (WPM.dot u) (WPM.scaled 1) := (lintegral_map hf hdot).symm
        _ = ∫⁻ s,f s ∂WPM.projectedAwayFromZero 1 u := by
          unfold WPM.projectedAwayFromZero
          change (∫⁻ s,f s ∂Measure.map (WPM.dot u) (WPM.scaled 1)) =
            ∫⁻ s in nonzeroLine,f s ∂Measure.map (WPM.dot u) (WPM.scaled 1)
          rw [← lintegral_indicator nonzeroLine_measurable]
          apply lintegral_congr
          intro s
          by_cases hs : s=0
          · subst s
            rw [indicator_of_notMem (show (0:ℝ)∉nonzeroLine from by simp [nonzeroLine])]
            unfold f
            rw [mul_zero,zero_sub,max_eq_right (neg_nonpos.mpr ha.le),ENNReal.ofReal_zero]
          · rw [indicator_of_mem (show s∈nonzeroLine from hs)]
        _ = ∫⁻ s in nonzeroLine, ENNReal.ofReal (WPM.g |s|)*f s := by
          rw [hunit u hu,lintegral_withDensity_eq_lintegral_mul _ (by apply Measurable.ennreal_ofReal; exact (projectionDensity_measurable 1).comp measurable_abs) hf]
          simp [WPM.offZeroLine,nonzeroLine,WPM.projectionDensity,WPM.lineVolume]
        _ = _ := stop_weight_lintegral r a hr ha
    have hnn : 0≤ᵐ[WPM.base] WPM.positivePart x a := Filter.Eventually.of_forall fun P=>le_max_right _ _
    have hInt : Integrable (WPM.positivePart x a) WPM.base := by
      refine ⟨(show Measurable (WPM.positivePart x a) from by unfold WPM.positivePart WPM.dot; fun_prop).aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn,hl]
      exact ENNReal.ofReal_lt_top
    refine ⟨hInt,?_⟩
    have hEq := ofReal_integral_eq_lintegral_ofReal hInt hnn
    rw [hl] at hEq
    have hpos : 0≤r*stopLoss (a/r) := by
      apply mul_nonneg hr.le
      unfold stopLoss
      apply neg_nonneg.mpr
      exact Real.log_nonpos (sub_pos.mpr (q_lt_one _ (div_pos ha hr))).le (by linarith [q_pos (a/r)])
    have hreal : (∫ P,WPM.positivePart x a P ∂WPM.base)=r*stopLoss (a/r) := by
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hpos).mp hEq
    rw [hreal,pressure_closed x a ha hr]
end WPMProjection
end

namespace WPMUnique
open WPM MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
def tail (x : Point) (a : ℝ) : Set Point := {P | a < dot x P}
theorem measurable_dot (x : Point) : Measurable (dot x) := by
  unfold dot
  fun_prop
theorem tail_measurable (x : Point) (a : ℝ) : MeasurableSet (tail x a) :=
  measurableSet_lt measurable_const (measurable_dot x)

theorem tail_finite {m : Measure Point} (hm : representsPressure m) (x : Point) (a : ℝ) (ha : 0 < a) :
    m (tail x a) < ∞ := by
  have hi := (hm.2 x (a/2) (by linarith)).1.measure_norm_ge_lt_top (show 0 < a/2 by linarith)
  apply (measure_mono (s := tail x a) (t := {P | a/2 ≤ ‖positivePart x (a/2) P‖}) ?_).trans_lt hi
  intro P hP
  change a < dot x P at hP
  change a/2 ≤ |max (dot x P-a/2) 0|
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (show a/2 ≤ dot x P-a/2 by linarith).trans (le_max_left _ _)

theorem sigmaFinite {m : Measure Point} (hm : representsPressure m) : SigmaFinite m := by
  let T (n : ℕ) : Set Point :=
    {(0,0)} ∪ tail (1,0) (1/((n:ℝ)+1)) ∪ tail (-1,0) (1/((n:ℝ)+1)) ∪
      tail (0,1) (1/((n:ℝ)+1)) ∪ tail (0,-1) (1/((n:ℝ)+1))
  have hfin (n : ℕ) : m (T n) < ∞ := by
    have hp : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
    unfold T
    apply lt_of_le_of_lt (measure_union_le _ _)
    apply ENNReal.add_lt_top.2
    refine ⟨?_,tail_finite hm _ _ hp⟩
    apply lt_of_le_of_lt (measure_union_le _ _)
    refine ENNReal.add_lt_top.2 ⟨?_,tail_finite hm _ _ hp⟩
    apply lt_of_le_of_lt (measure_union_le _ _)
    refine ENNReal.add_lt_top.2 ⟨?_,tail_finite hm _ _ hp⟩
    apply lt_of_le_of_lt (measure_union_le _ _)
    exact ENNReal.add_lt_top.2 ⟨by rw [hm.1]; simp,tail_finite hm _ _ hp⟩
  refine Measure.sigmaFinite_of_countable (Set.countable_range T) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    exact hfin n
  · ext P
    simp only [Set.mem_sUnion,Set.mem_range,exists_exists_eq_and,Set.mem_univ,iff_true]
    by_cases hP : P = (0,0)
    · exact ⟨0,by simp [T,hP]⟩
    have h : 0 < |P.1| ∨ 0 < |P.2| := by
      by_contra! hh
      apply hP
      exact Prod.ext (abs_eq_zero.mp (le_antisymm hh.1 (abs_nonneg _)))
        (abs_eq_zero.mp (le_antisymm hh.2 (abs_nonneg _)))
    obtain h|h := h
    · obtain ⟨n,hn⟩ := exists_nat_gt (1/|P.1|)
      have ht : 1/((n:ℝ)+1) < |P.1| := by
        apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
        have hh := (div_lt_iff₀ h).1 hn
        nlinarith
      refine ⟨n,?_⟩
      simp [T,tail,dot]
      rw [one_div] at ht
      by_cases hx : 0 ≤ P.1
      · rw [abs_of_nonneg hx] at ht
        tauto
      · rw [abs_of_neg (lt_of_not_ge hx)] at ht
        tauto
    · obtain ⟨n,hn⟩ := exists_nat_gt (1/|P.2|)
      have ht : 1/((n:ℝ)+1) < |P.2| := by
        apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
        have hh := (div_lt_iff₀ h).1 hn
        nlinarith
      refine ⟨n,?_⟩
      simp [T,tail,dot]
      rw [one_div] at ht
      by_cases hx : 0 ≤ P.2
      · rw [abs_of_nonneg hx] at ht
        tauto
      · rw [abs_of_neg (lt_of_not_ge hx)] at ht
        tauto

def ramp (x : Point) (a : ℝ) (n : ℕ) (P : Point) : ℝ :=
  ((n:ℝ)+1)*(positivePart x a P - positivePart x (a+1/((n:ℝ)+1)) P)

theorem ramp_eq (x : Point) (a : ℝ) (n : ℕ) (P : Point) :
    ramp x a n P = min (((n:ℝ)+1)*positivePart x a P) 1 := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hcancel : ((n:ℝ)+1)*(1/((n:ℝ)+1))=1 := by field_simp
  unfold ramp positivePart
  by_cases h : dot x P ≤ a
  · rw [max_eq_right (by linarith)]
    have hp : 0 < 1/((n:ℝ)+1) := by positivity
    rw [max_eq_right (by linarith)]
    norm_num
  · have h' : 0 < dot x P-a := sub_pos.mpr (lt_of_not_ge h)
    rw [max_eq_left h'.le]
    by_cases ht : dot x P-a ≤ 1/((n:ℝ)+1)
    · rw [max_eq_right (by linarith),sub_zero,min_eq_left]
      calc
        _ ≤ ((n:ℝ)+1)*(1/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left ht hn.le
        _ = 1 := hcancel
    · rw [max_eq_left (by linarith [lt_of_not_ge ht])]
      rw [min_eq_right]
      · linarith [hcancel]
      · calc
          1 = _ := hcancel.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht)) hn.le

theorem ramp_limit {m : Measure Point} (hm : representsPressure m) (x : Point) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => ∫ P, ramp x a n P ∂m) atTop (𝓝 ((m (tail x a)).toReal)) := by
  have hi (n : ℕ) : Integrable (ramp x a n) m :=
    ((hm.2 x a ha).1.sub (hm.2 x (a+1/((n:ℝ)+1)) (by positivity)).1).const_mul _
  let f : Point → ℝ := (tail x a).indicator (fun _ => 1)
  have hfi : Integrable f m := by
    exact (integrableOn_const (tail_finite hm x a ha).ne).integrable_indicator (tail_measurable x a)
  have h := integral_tendsto_of_tendsto_of_monotone hi hfi
    (Eventually.of_forall fun P n n' hnn => by
      change ramp x a n P ≤ ramp x a n' P
      rw [ramp_eq,ramp_eq]
      apply min_le_min_right
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hnn 1) (le_max_right _ _))
    (Eventually.of_forall fun P => by
      by_cases hP : P∈tail x a
      · change a < dot x P at hP
        rw [show f P = 1 from Set.indicator_of_mem hP _]
        obtain ⟨N,hN⟩ := exists_nat_gt (1/(dot x P-a))
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [ramp_eq,positivePart,max_eq_left (sub_nonneg.mpr hP.le),min_eq_right]
        have hp := (div_lt_iff₀ (sub_pos.mpr hP)).1 hN
        have hn' : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
        nlinarith
      · change ¬ a < dot x P at hP
        have hz : f P = 0 := Set.indicator_of_notMem hP _
        rw [hz]
        apply tendsto_const_nhds.congr'
        filter_upwards [] with n
        rw [ramp_eq,positivePart,max_eq_right (by linarith [le_of_not_gt hP])]
        simp)
  have he : (∫ P, f P ∂m) = (m (tail x a)).toReal := by
    unfold f
    rw [integral_indicator (tail_measurable x a)]
    simp
    rfl
  rwa [he] at h

theorem tails_eq {m n : Measure Point} (hm : representsPressure m) (hn : representsPressure n)
    (x : Point) (a : ℝ) (ha : 0 < a) : m (tail x a) = n (tail x a) := by
  have hEq (b : ℝ) (hb : 0 < b) :
      ∫ P, positivePart x b P ∂m = ∫ P, positivePart x b P ∂n :=
    EReal.coe_injective ((hm.2 x b hb).2.trans (hn.2 x b hb).2.symm)
  have h (i : ℕ) : ∫ P, ramp x a i P ∂m = ∫ P, ramp x a i P ∂n := by
    unfold ramp
    rw [integral_const_mul,integral_const_mul,
      integral_sub (hm.2 x a ha).1 (hm.2 x _ (by positivity)).1,
      integral_sub (hn.2 x a ha).1 (hn.2 x _ (by positivity)).1,
      hEq a ha,hEq _ (by positivity)]
  have ht := tendsto_nhds_unique (ramp_limit hm x a ha)
    ((ramp_limit hn x a ha).congr' (Eventually.of_forall (fun i => (h i).symm)))
  exact (ENNReal.toReal_eq_toReal_iff' (tail_finite hm x a ha).ne (tail_finite hn x a ha).ne).mp ht
end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem map_tail_eq (m : Measure Point) (x : Point) (a : ℝ) :
    (m.map (dot x)) (Set.Ioi a) = m (tail x a) := by
  rw [Measure.map_apply (measurable_dot x) measurableSet_Ioi]
  rfl

theorem projection_restrict_eq {m n : Measure Point} (hm : representsPressure m) (hn : representsPressure n)
    (x : Point) (a : ℝ) (ha : 0 < a) :
    (m.map (dot x)).restrict (Set.Ioi a) = (n.map (dot x)).restrict (Set.Ioi a) := by
  haveI : IsFiniteMeasure ((m.map (dot x)).restrict (Set.Ioi a)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,map_tail_eq]
    exact tail_finite hm x a ha⟩
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  by_cases hab : a < b
  · have hs : Set.Iic b ∩ Set.Ioi a = Set.Ioi a \ Set.Ioi b := by ext t; simp; tauto
    rw [hs,measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
      (by rw [map_tail_eq]; exact (tail_finite hm x b (ha.trans hab)).ne),
      measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
      (by rw [map_tail_eq]; exact (tail_finite hn x b (ha.trans hab)).ne)]
    simp only [map_tail_eq,tails_eq hm hn x _ ha,tails_eq hm hn x _ (ha.trans hab)]
  · have hs : Set.Iic b ∩ Set.Ioi a = ∅ := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioi,Set.mem_empty_iff_false,iff_false]
      intro h
      exact hab (h.2.trans_le h.1)
    simp [hs]

theorem positive_projection_eq {m n : Measure Point} (hm : representsPressure m) (hn : representsPressure n)
    (x : Point) : (m.map (dot x)).restrict (Set.Ioi 0) = (n.map (dot x)).restrict (Set.Ioi 0) := by
  have h : Set.Ioi (0:ℝ) = ⋃ i : ℕ, Set.Ioi (1/((i:ℝ)+1)) := by
    ext t
    simp only [Set.mem_Ioi,Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨i,hi⟩ := exists_nat_gt (1/t)
      refine ⟨i,(div_lt_iff₀ (by positivity : 0 < (i:ℝ)+1)).2 ?_⟩
      have hh := (div_lt_iff₀ ht).1 hi
      nlinarith
    · rintro ⟨i,hi⟩
      exact (show 0 < (1:ℝ)/((i:ℝ)+1) by positivity).trans hi
  rw [h,Measure.restrict_iUnion_congr]
  intro i
  exact projection_restrict_eq hm hn x _ (by positivity)

theorem negative_projection_map (m : Measure Point) (x : Point) :
    (m.map (dot x)).restrict (Set.Iio 0) =
      Measure.map (fun s : ℝ => -s) ((m.map (dot (-x.1,-x.2))).restrict (Set.Ioi 0)) := by
  ext s hs
  have hneg : Measurable (fun s : ℝ => -s) := by fun_prop
  rw [Measure.restrict_apply hs,Measure.map_apply (measurable_dot x) (hs.inter measurableSet_Iio),
    Measure.map_apply hneg hs,Measure.restrict_apply (hneg hs),
    Measure.map_apply (measurable_dot (-x.1,-x.2)) ((hneg hs).inter measurableSet_Ioi)]
  congr 1
  ext P
  simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioi]
  have h : dot (-x.1,-x.2) P = -dot x P := by unfold dot; ring
  rw [h,neg_neg]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩

theorem offzero_projection_eq {m n : Measure Point} (hm : representsPressure m) (hn : representsPressure n)
    (x : Point) :
    (m.map (dot x)).restrict {s : ℝ | s ≠ 0} = (n.map (dot x)).restrict {s : ℝ | s ≠ 0} := by
  have he : {s : ℝ | s ≠ 0} = Set.Ioi 0 ∪ Set.Iio 0 := by ext s; simp
  rw [he,Measure.restrict_union_congr]
  exact ⟨positive_projection_eq hm hn x,by
    rw [negative_projection_map,negative_projection_map,positive_projection_eq hm hn (-x.1,-x.2)]⟩

end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
noncomputable section
theorem offzero_integrable_iff {m n : Measure Point}
    (hm : representsPressure m) (hn : representsPressure n) (x : Point)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → G) (hf : StronglyMeasurable f) (hz : f 0 = 0) :
    Integrable (fun P => f (dot x P)) m ↔ Integrable (fun P => f (dot x P)) n := by
  have hsupport : Function.support f ⊆ {s : ℝ | s ≠ 0} := by
    intro s hs he
    exact hs (he ▸ hz)
  change Integrable (f ∘ dot x) m ↔ Integrable (f ∘ dot x) n
  rw [← integrable_map_measure hf.aestronglyMeasurable (measurable_dot x).aemeasurable,
    ← integrable_map_measure hf.aestronglyMeasurable (measurable_dot x).aemeasurable,
    ← integrableOn_iff_integrable_of_support_subset hsupport,
    ← integrableOn_iff_integrable_of_support_subset hsupport]
  unfold IntegrableOn
  rw [offzero_projection_eq hm hn x]

theorem offzero_integral_eq {m n : Measure Point}
    (hm : representsPressure m) (hn : representsPressure n) (x : Point)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : ℝ → G) (hf : StronglyMeasurable f) (hz : f 0 = 0) :
    (∫ P, f (dot x P) ∂m) = ∫ P, f (dot x P) ∂n := by
  rw [← integral_map (measurable_dot x).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (measurable_dot x).aemeasurable hf.aestronglyMeasurable]
  have he : ({s : ℝ | s ≠ 0} : Set ℝ).indicator f = f := by
    funext s
    by_cases hs : s = 0
    · simp [hs,hz]
    · simp [hs]
  have hmeas : MeasurableSet ({s : ℝ | s ≠ 0} : Set ℝ) := (measurableSet_singleton 0).compl
  calc
    _ = ∫ s, ({s : ℝ | s ≠ 0} : Set ℝ).indicator f s ∂(m.map (dot x)) := by rw [he]
    _ = ∫ s, f s ∂((m.map (dot x)).restrict {s : ℝ | s ≠ 0}) := integral_indicator hmeas
    _ = ∫ s, f s ∂((n.map (dot x)).restrict {s : ℝ | s ≠ 0}) := by rw [offzero_projection_eq hm hn x]
    _ = _ := by rw [← integral_indicator hmeas,he]
end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
def compensated (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*Complex.I) - 1 - (s:ℂ)*Complex.I
def phase (x P : Point) : ℂ := Complex.exp ((dot x P : ℂ)*Complex.I)
def weight (x P : Point) : ℝ := 1 - Real.cos (dot x P)
def nnweight (x P : Point) : NNReal := Real.toNNReal (weight x P)

theorem weight_nonneg (x P : Point) : 0 ≤ weight x P := sub_nonneg.mpr (Real.cos_le_one _)
theorem weight_measurable (x : Point) : Measurable (weight x) := by unfold weight dot; fun_prop
theorem nnweight_measurable (x : Point) : Measurable (nnweight x) :=
  continuous_real_toNNReal.measurable.comp (weight_measurable x)
theorem nnweight_coe (x P : Point) : (nnweight x P : ℝ) = weight x P :=
  Real.coe_toNNReal _ (weight_nonneg x P)

theorem compensated_bound (s : ℝ) : ‖compensated s‖ ≤ 3*s^2 := by
  have hnorm : ‖(s:ℂ)*Complex.I‖ = |s| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : |s| ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=(s:ℂ)*Complex.I) (by rwa [hnorm])
    change ‖compensated s‖ ≤ _ at hh
    rw [hnorm,sq_abs] at hh
    nlinarith [sq_nonneg s]
  · calc
      ‖compensated s‖ ≤ ‖Complex.exp ((s:ℂ)*Complex.I) - 1‖ + ‖(s:ℂ)*Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((s:ℂ)*Complex.I)‖ + ‖(1:ℂ)‖) + ‖(s:ℂ)*Complex.I‖ :=
        by gcongr; exact norm_sub_le _ _
      _ = 2 + |s| := by rw [Complex.norm_exp_ofReal_mul_I,norm_one,hnorm]; norm_num
      _ ≤ 3*s^2 := by
        have hh : 1 ≤ |s| := le_of_lt (lt_of_not_ge h)
        rw [← sq_abs s]
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤ |s|+1 by positivity)]

theorem compensated_integrable {m : Measure Point}
    (h1 : Integrable (fun P : Point => P.1^2) m)
    (h2 : Integrable (fun P : Point => P.2^2) m) (x : Point) :
    Integrable (fun P => compensated (dot x P)) m := by
  have hi := (h1.const_mul (6*x.1^2)).add (h2.const_mul (6*x.2^2))
  apply hi.mono' (by unfold compensated dot; fun_prop)
  filter_upwards [] with P
  refine (compensated_bound _).trans ?_
  unfold dot
  change 3*(x.1*P.1+x.2*P.2)^2 ≤ 6*x.1^2*P.1^2+6*x.2^2*P.2^2
  nlinarith [sq_nonneg (x.1*P.1-x.2*P.2)]

theorem finite_difference (s t : ℝ) :
    compensated (s+t) + compensated (s-t) - 2*compensated s =
    (-2:ℂ)*(1-(Real.cos t:ℂ))*Complex.exp ((s:ℂ)*Complex.I) := by
  unfold compensated
  push_cast
  have hc := Complex.two_cos (t:ℂ)
  rw [show ((s:ℂ)+(t:ℂ))*Complex.I = (s:ℂ)*Complex.I+(t:ℂ)*Complex.I by ring,
    show ((s:ℂ)-(t:ℂ))*Complex.I = (s:ℂ)*Complex.I+(-(t:ℂ))*Complex.I by ring,
    Complex.exp_add,Complex.exp_add]
  linear_combination (Complex.exp ((s:ℂ)*Complex.I)) * (-hc)

theorem phase_weight_eq (x y P : Point) :
    (nnweight y P : ℝ) • phase x P =
      (-1/2:ℂ)*(compensated (dot (x+y) P)+compensated (dot (x-y) P)-2*compensated (dot x P)) := by
  have ha : dot (x+y) P = dot x P + dot y P := by unfold dot; simp; ring
  have hs : dot (x-y) P = dot x P - dot y P := by unfold dot; simp; ring
  rw [ha,hs,finite_difference]
  rw [nnweight_coe,Complex.real_smul]
  unfold phase weight
  push_cast
  ring

theorem weighted_finite {m : Measure Point}
    (hc : ∀ x : Point, Integrable (fun P => compensated (dot x P)) m) (y : Point) :
    IsFiniteMeasure (m.withDensity (fun P => (nnweight y P : ℝ≥0∞))) := by
  have hi : Integrable (fun P => (nnweight y P : ℝ) • phase (0,0) P) m := by
    have h := ((hc ((0,0)+y)).add (hc ((0,0)-y))).sub ((hc (0,0)).const_mul 2)
    exact (h.const_mul (-1/2:ℂ)).congr (Eventually.of_forall fun P => (phase_weight_eq (0,0) y P).symm)
  have he : Integrable (fun P => (1:ℂ)) (m.withDensity (fun P => (nnweight y P : ℝ≥0∞))) := by
    apply (integrable_withDensity_iff_integrable_smul (nnweight_measurable y)).2
    convert hi using 1
    funext P
    simp [phase,dot]
    change ((nnweight y P : ℝ) • (1:ℂ)) = _
    rw [Complex.real_smul,mul_one]
  exact (integrable_const_iff_isFiniteMeasure (show (1:ℂ)≠0 by norm_num)).mp he

theorem weighted_eq {m n : Measure Point}
    (hm : ∀ x : Point, Integrable (fun P => compensated (dot x P)) m)
    (hn : ∀ x : Point, Integrable (fun P => compensated (dot x P)) n)
    (hEq : ∀ x : Point, ∫ P, compensated (dot x P) ∂m = ∫ P, compensated (dot x P) ∂n)
    (y : Point) :
    m.withDensity (fun P => (nnweight y P : ℝ≥0∞)) =
      n.withDensity (fun P => (nnweight y P : ℝ≥0∞)) := by
  letI := weighted_finite hm y
  letI := weighted_finite hn y
  apply Measure.ext_of_charFunDual
  funext L
  let x : Point := (L (1,0),L (0,1))
  have hL (P : Point) : L P = dot x P := by
    have he : P = P.1 • ((1,0):Point) + P.2 • ((0,1):Point) := by ext <;> simp
    rw [he,L.map_add,L.map_smul,L.map_smul]
    unfold dot x
    simp [smul_eq_mul,mul_comm]
  rw [charFunDual_apply,charFunDual_apply]
  simp_rw [hL]
  rw [integral_withDensity_eq_integral_smul (nnweight_measurable y),
    integral_withDensity_eq_integral_smul (nnweight_measurable y)]
  change (∫ P, (nnweight y P : ℝ) • phase x P ∂m) =
      ∫ P, (nnweight y P : ℝ) • phase x P ∂n
  simp_rw [phase_weight_eq]
  have hsplit (μ : Measure Point) (hc : ∀ z : Point, Integrable (fun P => compensated (dot z P)) μ) :
      (∫ P, compensated (dot (x+y) P)+compensated (dot (x-y) P)-2*compensated (dot x P) ∂μ) =
      (∫ P, compensated (dot (x+y) P) ∂μ)+(∫ P, compensated (dot (x-y) P) ∂μ)-2*(∫ P, compensated (dot x P) ∂μ) := by
    rw [integral_sub (show Integrable (fun P => compensated (dot (x+y) P)+compensated (dot (x-y) P)) μ
         from (hc (x+y)).add (hc (x-y))) ((hc x).const_mul 2)]
    rw [integral_add (hc (x+y)) (hc (x-y)),integral_const_mul]
  rw [integral_const_mul,integral_const_mul,hsplit m hm,hsplit n hn,hEq (x+y),hEq (x-y),hEq x]

end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
def weightDensity (x : Point) (P : Point) : ℝ≥0∞ := nnweight x P

theorem density_measurable (x : Point) : Measurable (weightDensity x) := (nnweight_measurable x).coe_nnreal_ennreal
def weightSupport (x : Point) : Set Point := {P | weightDensity x P ≠ 0}
theorem support_measurable (x : Point) : MeasurableSet (weightSupport x) :=
  (measurableSet_eq_fun (density_measurable x) measurable_const).compl

theorem weighted_restrict_eq {m n : Measure Point} (x : Point)
    (h : m.withDensity (weightDensity x) = n.withDensity (weightDensity x)) :
    m.restrict (weightSupport x) = n.restrict (weightSupport x) := by
  have hr := congrArg (fun μ : Measure Point => μ.restrict (weightSupport x)) h
  rw [restrict_withDensity (support_measurable x),restrict_withDensity (support_measurable x)] at hr
  have ha (μ : Measure Point) : ∀ᵐ P ∂μ.restrict (weightSupport x), weightDensity x P ≠ 0 := by
    exact ae_restrict_mem (support_measurable x)
  have hx (μ : Measure Point) : ∀ᵐ P ∂μ.restrict (weightSupport x), weightDensity x P ≠ ∞ :=
    Eventually.of_forall (fun P => ENNReal.coe_ne_top)
  rw [← withDensity_inv_same (density_measurable x) (ha m) (hx m),
    ← withDensity_inv_same (density_measurable x) (ha n) (hx n),hr]

def freq (i : Bool × ℕ) : Point :=
  if i.1 then (1/((i.2:ℝ)+1),0) else (0,1/((i.2:ℝ)+1))

theorem support_cover : (⋃ i : Bool × ℕ, weightSupport (freq i)) = punctured := by
  ext P
  simp only [Set.mem_iUnion,punctured,Set.mem_setOf_eq]
  constructor
  · rintro ⟨i,hi⟩ hP
    simp [weightSupport,weightDensity,nnweight,weight,dot,hP] at hi
  · intro hP
    have h : P.1 ≠ 0 ∨ P.2 ≠ 0 := by
      by_contra! hh
      exact hP (Prod.ext hh.1 hh.2)
    have hex (s : ℝ) (hs : s ≠ 0) : ∃ n : ℕ, Real.cos (s/((n:ℝ)+1)) ≠ 1 := by
      obtain ⟨n,hn⟩ := exists_nat_gt |s|
      have hh : |s/((n:ℝ)+1)| < 2*Real.pi := by
        rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
        have h1 : |s|/((n:ℝ)+1) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
        linarith [Real.pi_gt_three]
      refine ⟨n,?_⟩
      intro hc
      have he := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hh).1 (abs_lt.mp hh).2).mp hc
      exact hs ((div_eq_zero_iff.mp he).resolve_right (by positivity))
    rcases h with h|h
    · obtain ⟨n,hn⟩ := hex P.1 h
      refine ⟨(true,n),?_⟩
      unfold weightSupport weightDensity nnweight weight freq dot
      change (↑(Real.toNNReal (1 - Real.cos (1/((n:ℝ)+1)*P.1+0*P.2))) : ℝ≥0∞) ≠ 0
      rw [zero_mul,add_zero,one_div,mul_comm,← div_eq_mul_inv]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hn))
    · obtain ⟨n,hn⟩ := hex P.2 h
      refine ⟨(false,n),?_⟩
      unfold weightSupport weightDensity nnweight weight freq dot
      change (↑(Real.toNNReal (1 - Real.cos (0*P.1+1/((n:ℝ)+1)*P.2))) : ℝ≥0∞) ≠ 0
      rw [zero_mul,zero_add,one_div,mul_comm,← div_eq_mul_inv]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hn))

theorem recover {m n : Measure Point} (hm : m ({(0,0)} : Set Point) = 0)
    (hn : n ({(0,0)} : Set Point) = 0)
    (h : ∀ x, m.withDensity (weightDensity x) = n.withDensity (weightDensity x)) : m = n := by
  have hs : m.restrict punctured = n.restrict punctured := by
    rw [← support_cover,Measure.restrict_iUnion_congr]
    intro i
    exact weighted_restrict_eq (freq i) (h (freq i))
  have hrest (μ : Measure Point) (hμ : μ ({(0,0)} : Set Point)=0) :
      μ.restrict punctured = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa [punctured] using hμ
  rwa [hrest m hm,hrest n hn] at hs

theorem uniqueness_compensated {m n : Measure Point} (hm0 : m ({(0,0)} : Set Point) = 0)
    (hn0 : n ({(0,0)} : Set Point) = 0)
    (hm : ∀ x : Point, Integrable (fun P => compensated (dot x P)) m)
    (hn : ∀ x : Point, Integrable (fun P => compensated (dot x P)) n)
    (hEq : ∀ x : Point, ∫ P, compensated (dot x P) ∂m = ∫ P, compensated (dot x P) ∂n) :
    m=n := recover hm0 hn0 (weighted_eq hm hn hEq)
end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
theorem g_bound (s : ℝ) (hs : 0 < s) : g s ≤ 1/s^2 := by
  have hh := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 2 from by linarith)
  have hp : (s/2)^2 ≤ Real.sinh (s/2)^2 := pow_le_pow_left₀ (by positivity) hh 2
  unfold g
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
theorem g_exp_form (s : ℝ) (hs : 0 < s) :
    g s = Real.exp (-s)/(1-Real.exp (-s))^2 := by
  let q := Real.exp (-s)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hsinh : 0 < Real.sinh (s/2) := Real.sinh_pos_iff.mpr (by linarith)
  have hz : 1-q ≠ 0 := by linarith
  have he1 : Real.exp (s/2)*Real.exp (-(s/2))=1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (-(s/2))^2=q := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hh : 4*(Real.sinh (s/2))^2*q=(1-q)^2 := by
    rw [Real.sinh_eq]
    change 4*((Real.exp (s/2)-Real.exp (-(s/2)))/2)^2*q=_
    rw [← he2]
    nlinarith [sq_nonneg (Real.exp (s/2)*Real.exp (-(s/2))-1)]
  change g s = q/(1-q)^2
  unfold g
  field_simp
  linarith

theorem g_tail_bound (s : ℝ) (hs : 1 ≤ s) :
    g s ≤ (1/(1-Real.exp (-1))^2)*Real.exp (-s) := by
  have h0 : 0 < 1-Real.exp (-1) := by
    have h := Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num)
    linarith
  have h : 1-Real.exp (-1) ≤ 1-Real.exp (-s) := by
    have hh := Real.exp_le_exp.mpr (show -s ≤ -1 by linarith)
    linarith
  rw [g_exp_form _ (by linarith)]
  have hb := one_div_le_one_div_of_le (show 0 < (1-Real.exp (-1))^2 by positivity)
    (pow_le_pow_left₀ h0.le h 2)
  rw [div_eq_mul_inv,one_div]
  rw [mul_comm (Real.exp (-s))]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hb) (Real.exp_pos _).le

def momentDensity : ℝ → ℝ := fun s => s^2*g |s|
theorem momentDensity_measurable : Measurable momentDensity := by unfold momentDensity g; fun_prop

theorem momentDensity_pos_integrable : IntegrableOn momentDensity (Ioi 0) := by
  have hsmall : IntegrableOn momentDensity (Ioc 0 1) := by
    apply (integrableOn_const (C:=(1:ℝ)) (by simp : volume (Ioc (0:ℝ) 1) ≠ ∞)).mono'
      momentDensity_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖s^2*g |s|‖ ≤ 1
    rw [abs_of_pos hs.1,Real.norm_eq_abs,abs_of_nonneg (by unfold g; positivity)]
    calc
      _ ≤ s^2*(1/s^2) := mul_le_mul_of_nonneg_left (g_bound s hs.1) (sq_nonneg _)
      _ = 1 := by field_simp [hs.1.ne']
  have hbig : IntegrableOn momentDensity (Ioi 1) := by
    have he : IntegrableOn (fun s : ℝ => s^2*Real.exp (-s)) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:=2) (by norm_num) (by norm_num)
      simpa [Real.rpow_one,Real.rpow_two] using h
    have hd := (he.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))).const_mul (1/(1-Real.exp (-1))^2)
    apply hd.mono' momentDensity_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 1 < s at hs
    change ‖s^2*g |s|‖ ≤ (1/(1-Real.exp (-1))^2)*(s^2*Real.exp (-s))
    rw [abs_of_pos (by linarith),Real.norm_eq_abs,abs_of_nonneg (by unfold g; positivity)]
    calc
      _ ≤ s^2*((1/(1-Real.exp (-1))^2)*Real.exp (-s)) := mul_le_mul_of_nonneg_left (g_tail_bound s hs.le) (sq_nonneg _)
      _ = _ := by ring
  have h : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext s
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro hs
      exact (le_or_gt s 1).elim (fun hl=>Or.inl ⟨hs,hl⟩) Or.inr
    · rintro (⟨hs,_⟩|hs) <;> linarith
  rw [h]
  exact hsmall.union hbig

theorem momentDensity_offzero_integrable : Integrable momentDensity offZeroLine := by
  change IntegrableOn momentDensity {s : ℝ | s≠0}
  have hn : IntegrableOn momentDensity (Iio 0) := by
    have h : IntegrableOn (fun s : ℝ => momentDensity (-s)) (Iio 0) :=
      (show IntegrableOn momentDensity (Ioi (-(0:ℝ))) from by simpa using momentDensity_pos_integrable).comp_neg_Iio
    exact h.congr_fun (fun s _ => by simp [momentDensity]) measurableSet_Iio
  have he : {s : ℝ | s≠0} = Ioi 0 ∪ Iio 0 := by
    ext s
    simp only [mem_setOf_eq,mem_union,mem_Ioi,mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  rw [he]
  exact momentDensity_pos_integrable.union hn

theorem g_second_moment :
    Integrable (fun s : ℝ => s^2)
      (offZeroLine.withDensity (fun s=>ENNReal.ofReal (g |s|))) := by
  apply (integrable_withDensity_iff (by unfold g; fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).2
  convert momentDensity_offzero_integrable using 1
  funext s
  unfold momentDensity
  rw [ENNReal.toReal_ofReal (by unfold g; positivity)]

end
end WPMUnique

namespace WPMUnique
open WPM MeasureTheory Set Filter
noncomputable section

theorem base_coordinate_moments
    (hproj : ∀ x : Point, radius x=1 → projectedAwayFromZero 1 x =
      Measure.withDensity offZeroLine (fun s=>ENNReal.ofReal (projectionDensity 1 |s|))) :
    Integrable (fun P : Point => P.1^2) base ∧ Integrable (fun P : Point => P.2^2) base := by
  have h (x : Point) (hx : radius x = 1) : Integrable (fun P => (dot x P)^2) base := by
    have hp := hproj x hx
    change (base.map (dot x)).restrict {s : ℝ | s ≠ 0} =
      Measure.withDensity offZeroLine (fun s=>ENNReal.ofReal (projectionDensity 1 |s|)) at hp
    have hi : Integrable (fun s : ℝ => s^2) ((base.map (dot x)).restrict {s : ℝ | s ≠ 0}) := by
      rw [hp]
      simpa [projectionDensity] using g_second_moment
    have hsupport : Function.support (fun s : ℝ => s^2) ⊆ {s : ℝ | s≠0} := by
      intro s hs he
      exact hs (by simp [he])
    have h' := (integrableOn_iff_integrable_of_support_subset hsupport).mp hi
    exact (integrable_map_measure (by fun_prop) (measurable_dot x).aemeasurable).mp h'
  exact ⟨by simpa [dot] using h (1,0) (by norm_num [radius]),
         by simpa [dot] using h (0,1) (by norm_num [radius])⟩

theorem uniqueness_from_projection (hb : representsPressure base)
    (hproj : ∀ x : Point, radius x=1 → projectedAwayFromZero 1 x =
      Measure.withDensity offZeroLine (fun s=>ENNReal.ofReal (projectionDensity 1 |s|)))
    (m : Measure Point) (hm : representsPressure m) : m=base := by
  obtain ⟨h1,h2⟩ := base_coordinate_moments hproj
  have hm1 : Integrable (fun P : Point => P.1^2) m := by
    have h := offzero_integrable_iff hm hb (1,0) (fun s : ℝ => s^2) (by fun_prop) (by norm_num)
    simpa [dot] using h.mpr (by simpa [dot] using h1)
  have hm2 : Integrable (fun P : Point => P.2^2) m := by
    have h := offzero_integrable_iff hm hb (0,1) (fun s : ℝ => s^2) (by fun_prop) (by norm_num)
    simpa [dot] using h.mpr (by simpa [dot] using h2)
  exact uniqueness_compensated hm.1 hb.1
    (compensated_integrable hm1 hm2) (compensated_integrable h1 h2)
    (fun x => offzero_integral_eq hm hb x compensated (by unfold compensated; fun_prop) (by simp [compensated]))

end
end WPMUnique



namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

theorem radius_dilate (t : ℝ) (ht : 0<t) (P : Point) :
    radius (dilate t P)=t*radius P := by
  unfold radius dilate
  dsimp
  rw [show (t*P.1)^2+(t*P.2)^2=t^2*(P.1^2+P.2^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

theorem deriv_scale (t s : ℝ) :
    deriv (projectionDensity t) s = t⁻¹ ^ 3 * deriv (projectionDensity 1) (s/t) := by
  have he : projectionDensity t = fun x=>g (t⁻¹*x)*(t^2)⁻¹ := by
    funext x
    simp [projectionDensity,div_eq_mul_inv,mul_comm]
  have h1 : projectionDensity 1 = g := by funext x; simp [projectionDensity]
  rw [he,h1,deriv_mul_const_field,deriv_comp_mul_left,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm s,inv_pow]
  ring

theorem radial_scale (t r : ℝ) (ht : 0<t) :
    radialDensity t r = t⁻¹^3*radialDensity 1 (r/t) := by
  let f (s : ℝ) := -deriv (projectionDensity 1) s / Real.sqrt (s^2-(r/t)^2)
  have h (s : ℝ) : -deriv (projectionDensity t) s / Real.sqrt (s^2-r^2) =
      (t⁻¹^4)*f (t⁻¹*s) := by
    rw [deriv_scale]
    have he : (s^2-r^2) = t^2*((t⁻¹*s)^2-(r/t)^2) := by
      field_simp
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
    dsimp [f]
    rw [show t⁻¹*s=s/t by rw [div_eq_mul_inv,mul_comm]]
    field_simp
  unfold radialDensity lineVolume
  simp only [h,integral_const_mul]
  rw [integral_comp_mul_left_Ioi f r (inv_pos.mpr ht), smul_eq_mul, inv_inv]
  change _ = t⁻¹^3*((1/Real.pi)*∫ s in Ioi (r/t), f s)
  rw [show t⁻¹*r=r/t by rw [div_eq_mul_inv,mul_comm]]
  field_simp

theorem measurable_dilate (t : ℝ) : Measurable (dilate t) := by
  unfold dilate
  fun_prop

theorem scale_integrals (t : ℝ) (ht : 0<t)
    (hmeasure : scaled t = ENNReal.ofReal (1/t) • Measure.map (dilate t) base)
    (f : Point→ℝ) (hf : Measurable f) :
    (Integrable (fun P=>f (dilate t P)/t) base ↔ Integrable f (scaled t)) ∧
    (Integrable f (scaled t) → (∫ P, f (dilate t P)/t ∂base) = ∫ P, f P ∂scaled t) := by
  have hi : ENNReal.ofReal (1/t) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hm := (measurable_dilate t).aemeasurable (μ:=base)
  have he : Integrable (fun P=>f (dilate t P)/t) base ↔
      Integrable (fun P=>f (dilate t P)) base := by
    simpa only [div_eq_mul_inv] using
      (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero ht.ne')) (fun P=>f (dilate t P)))
  refine ⟨?_,?_⟩
  · rw [he,hmeasure,integrable_smul_measure hi ENNReal.ofReal_ne_top]
    exact (integrable_map_measure hf.aestronglyMeasurable hm).symm
  · intro _
    rw [hmeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,integral_map hm hf.aestronglyMeasurable]
    simp only [div_eq_mul_inv,integral_mul_const,one_mul]
    ring

theorem scaled_mono (hmono : ∀ r>0, ∀ t u : ℝ, 0<t → t≤ u → radialDensity t r≤ radialDensity u r)
    (t u : ℝ) (ht : 0<t) (htu : t≤ u) : scaled t ≤ scaled u := by
  unfold scaled
  apply withDensity_mono
  change ∀ᵐ P ∂(area.restrict punctured), ENNReal.ofReal (radialDensity t (radius P)) ≤ ENNReal.ofReal (radialDensity u (radius P))
  rw [ae_restrict_iff' (by unfold punctured; exact measurableSet_singleton (0,0) |>.compl)]
  filter_upwards [] with P hP
  have hp : 0<radius P := by
    unfold radius
    apply Real.sqrt_pos.2
    by_contra! h
    have h1 : P.1=0 := by nlinarith [sq_nonneg P.1,sq_nonneg P.2]
    have h2 : P.2=0 := by nlinarith [sq_nonneg P.1,sq_nonneg P.2]
    exact hP (Prod.ext h1 h2)
  exact ENNReal.ofReal_le_ofReal (hmono (radius P) hp t u ht htu)

set_option maxHeartbeats 1200000 in
theorem profile_growth (f : Point→ℝ) (hf : profile f) :
    ∃ C : ℝ, 0≤ C ∧ ∀ P, |f P| ≤ C*(1+radius P) := by
  obtain ⟨_,n,halfspaces,pieces,hcover,heq⟩ := hf
  let C : ℝ := ∑ i, (|(pieces i).1.1| + |(pieces i).1.2| + |(pieces i).2|)
  have hn : 0≤ C := Finset.sum_nonneg (fun i _=>by positivity)
  refine ⟨C,hn,fun P=>?_⟩
  obtain ⟨i,hi⟩ := hcover P
  have hr : 0≤ radius P := Real.sqrt_nonneg _
  have hsq : radius P^2=P.1^2+P.2^2 := Real.sq_sqrt (by positivity)
  have h1 : |P.1|≤ radius P := by
    by_contra! h
    have hs := sq_lt_sq' (by linarith [abs_nonneg P.1]) h
    nlinarith [sq_abs P.1,sq_nonneg P.2]
  have h2 : |P.2|≤ radius P := by
    by_contra! h
    have hs := sq_lt_sq' (by linarith [abs_nonneg P.2]) h
    nlinarith [sq_abs P.2,sq_nonneg P.1]
  rw [heq i P hi]
  unfold affine dot
  have hc : |(pieces i).1.1| + |(pieces i).1.2| + |(pieces i).2| ≤ C :=
    Finset.single_le_sum (f:=fun j : Fin (n+1)=>|(pieces j).1.1| + |(pieces j).1.2| + |(pieces j).2|) (fun j _=>by positivity) (Finset.mem_univ i)
  calc
    _ ≤ |(pieces i).1.1*P.1+(pieces i).1.2*P.2| + |(pieces i).2| := abs_add_le _ _
    _ ≤ |(pieces i).1.1*P.1| + |(pieces i).1.2*P.2| + |(pieces i).2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |(pieces i).1.1| * radius P+|(pieces i).1.2| * radius P+|(pieces i).2| := by
      rw [abs_mul,abs_mul]
      gcongr
    _ ≤ (|(pieces i).1.1| + |(pieces i).1.2| + |(pieces i).2|)*(1+radius P) := by
      nlinarith [abs_nonneg (pieces i).1.1,abs_nonneg (pieces i).1.2,abs_nonneg (pieces i).2,
        mul_nonneg (abs_nonneg (pieces i).2) hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end
end WPMScale
namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
theorem punctured_measurable : MeasurableSet punctured := by
  unfold punctured
  exact (measurableSet_singleton (0,0)).compl

theorem punctured_preimage (t : ℝ) (ht : t≠0) :
    dilate t ⁻¹' punctured = punctured := by
  ext P
  change (dilate t P ≠ (0,0)) ↔ P ≠ (0,0)
  have he : dilate t P=(0,0) ↔ P=(0,0) := by
    constructor
    · intro h
      have h1 : t*P.1=0 := congrArg Prod.fst h
      have h2 : t*P.2=0 := congrArg Prod.snd h
      exact Prod.ext ((mul_eq_zero.mp h1).resolve_left ht) ((mul_eq_zero.mp h2).resolve_left ht)
    · rintro rfl
      simp [dilate]
  exact not_congr he

theorem area_map (t : ℝ) (ht : 0<t) :
    Measure.map (dilate t) area = ENNReal.ofReal (t⁻¹^2) • area := by
  change Measure.map (t • ·) (volume : Measure Point) = _
  rw [Measure.map_addHaar_smul _ ht.ne']
  simp [Module.finrank_prod,abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),inv_pow]
  rfl

theorem punctured_map (t : ℝ) (ht : 0<t) :
    Measure.map (dilate t) (area.restrict punctured) =
      ENNReal.ofReal (t⁻¹^2) • area.restrict punctured := by
  rw [← punctured_preimage t ht.ne',← Measure.restrict_map (measurable_dilate t) punctured_measurable,
    area_map t ht,Measure.restrict_smul]
  rw [punctured_preimage t ht.ne']

theorem scale_measure (t : ℝ) (ht : 0<t)
    (hm : Measurable (fun P=>radialDensity 1 (radius P))) :
    scaled t = ENNReal.ofReal (1/t) • Measure.map (dilate t) base := by
  let f : Point→ℝ≥0∞ := fun P=>ENNReal.ofReal (radialDensity 1 (radius (dilate t⁻¹ P)))
  have hf : Measurable f := hm.ennreal_ofReal.comp (measurable_dilate _)
  have hc : ∀ P, ENNReal.ofReal (radialDensity t (radius P)) =
      ENNReal.ofReal (t⁻¹^3)*f P := by
    intro P
    rw [radial_scale t _ ht,ENNReal.ofReal_mul (by positivity)]
    dsimp [f]
    rw [radius_dilate _ (inv_pos.mpr ht),div_eq_mul_inv,mul_comm (radius P)]
  ext E hE
  rw [Measure.smul_apply,Measure.map_apply (measurable_dilate t) hE]
  unfold base scaled
  rw [withDensity_apply _ hE,withDensity_apply _ (measurable_dilate t hE)]
  simp_rw [hc]
  rw [lintegral_const_mul _ hf]
  have hmap := @lintegral_map Point Point _ _ ((area.restrict punctured).restrict (dilate t ⁻¹' E)) f (dilate t) hf (measurable_dilate t)
  rw [← Measure.restrict_map (measurable_dilate t) hE,punctured_map t ht,Measure.restrict_smul,lintegral_smul_measure] at hmap
  have hcomp : ∀ P, f (dilate t P)=ENNReal.ofReal (radialDensity 1 (radius P)) := by
    intro P
    dsimp [f]
    have he : dilate t⁻¹ (dilate t P)=P := by
      apply Prod.ext <;> simp [dilate,←mul_assoc,ht.ne']
    rw [he]
  simp_rw [hcomp] at hmap
  rw [smul_eq_mul,← hmap]
  rw [smul_eq_mul,←mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end
end WPMScale
namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
theorem radius_pos_of_mem (P : Point) (hP : P ∈ punctured) : 0<radius P := by
  unfold radius
  apply Real.sqrt_pos.2
  by_contra! h
  have h1 : P.1=0 := by nlinarith [sq_nonneg P.1,sq_nonneg P.2]
  have h2 : P.2=0 := by nlinarith [sq_nonneg P.1,sq_nonneg P.2]
  exact hP (Prod.ext h1 h2)

theorem scaled_iSup
    (hmeas : ∀ t>0, Measurable (fun P=>radialDensity t (radius P)))
    (hmono : ∀ r>0, ∀ t u : ℝ, 0<t → t≤ u → radialDensity t r≤ radialDensity u r)
    (hlim : ∀ r>0, Tendsto (fun t => radialDensity t r) atTop (𝓝 (limitingDensity r))) :
    (⨆ t : {t:ℝ // 0<t}, scaled t.val) = limiting := by
  have hbound (t : ℝ) (ht : 0<t) (r : ℝ) (hr : 0<r) : radialDensity t r≤ limitingDensity r :=
    ge_of_tendsto (hlim r hr) (by filter_upwards [eventually_ge_atTop t] with u hu; exact hmono r hr t u ht hu)
  apply le_antisymm
  · apply iSup_le
    intro t
    unfold scaled limiting
    apply withDensity_mono
    change ∀ᵐ P ∂(area.restrict punctured), ENNReal.ofReal (radialDensity t.val (radius P)) ≤ ENNReal.ofReal (limitingDensity (radius P))
    rw [ae_restrict_iff' punctured_measurable]
    exact ae_of_all _ (fun P hP=>ENNReal.ofReal_le_ofReal (hbound t.val t.property _ (radius_pos_of_mem P hP)))
  · apply Measure.le_iff.mpr
    intro E hE
    let μ := (area.restrict punctured).restrict E
    let f (n : ℕ) (P : Point) := ENNReal.ofReal (radialDensity ((n:ℝ)+1) (radius P))
    let g (P : Point) := ENNReal.ofReal (limitingDensity (radius P))
    have hae : ∀ᵐ P ∂μ, P ∈ punctured :=
      ae_mono Measure.restrict_le_self (ae_restrict_mem punctured_measurable)
    have hfm : ∀ n, AEMeasurable (f n) μ := fun n=>
      (hmeas ((n:ℝ)+1) (by positivity)).ennreal_ofReal.aemeasurable
    have hmon : ∀ᵐ P ∂μ, Monotone (fun n=>f n P) := hae.mono (fun P hp i j hij=>
      ENNReal.ofReal_le_ofReal (hmono _ (radius_pos_of_mem P hp) _ _ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)))
    have hn : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hlim' : ∀ᵐ P ∂μ, Tendsto (fun n=>f n P) atTop (𝓝 (g P)) := hae.mono (fun P hp=>
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim _ (radius_pos_of_mem P hp)).comp hn))
    have hfin := lintegral_tendsto_of_tendsto_of_monotone hfm hmon hlim'
    have hb : ∀ᶠ n : ℕ in atTop, (∫⁻ P, f n P ∂μ) ≤ (⨆ t : {t:ℝ // 0<t}, scaled t.val) E :=
      Eventually.of_forall (fun n : ℕ=> by
        have ht : 0 < (n:ℝ)+1 := by positivity
        have h := le_iSup (fun t : {t:ℝ // 0<t}=>scaled t.val) ⟨(n:ℝ)+1,ht⟩
        have he := Measure.le_iff.mp h E hE
        unfold scaled at he
        rw [withDensity_apply _ hE] at he
        exact he)
    unfold limiting
    rw [withDensity_apply _ hE]
    exact le_of_tendsto hfin hb
end
end WPMScale
namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
def cutoffSum (a : ℝ) (P : Point) : ℝ :=
    positivePart (1,0) a P + positivePart (-1,0) a P +
    positivePart (0,1) a P + positivePart (0,-1) a P

theorem cutoff_lower (a : ℝ) (ha : 0<a) (P : Point)
    (hr : 4*a≤ radius P) : radius P/2≤ cutoffSum a P := by
  have hr0 : 0≤ radius P := Real.sqrt_nonneg _
  have hsq : radius P^2=P.1^2+P.2^2 := Real.sq_sqrt (by positivity)
  have hxy : radius P≤|P.1|+|P.2| := by
    by_contra! h
    have hp : 0≤|P.1|+|P.2| := by positivity
    have hs := sq_lt_sq' (by linarith) h
    nlinarith [sq_abs P.1,sq_abs P.2,mul_nonneg (abs_nonneg P.1) (abs_nonneg P.2)]
  have hh (x : ℝ) : |x|-a ≤ max (x-a) 0 + max (-x-a) 0 := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      linarith [le_max_left (x-a) (0:ℝ),le_max_right (-x-a) (0:ℝ)]
    · rw [abs_of_nonpos hx]
      linarith [le_max_right (x-a) (0:ℝ),le_max_left (-x-a) (0:ℝ)]
  unfold cutoffSum positivePart dot
  simp only [one_mul,zero_mul,add_zero,zero_add,neg_mul]
  linarith [hh P.1,hh P.2]

theorem profile_dominated (f : Point→ℝ) (hf : profile f)
    (a : ℝ) (ha : 0<a) (hz : ∀ P, radius P < 4*a → f P=0) :
    ∃ C : ℝ, 0≤ C ∧ ∀ P, |f P|≤ C*cutoffSum a P := by
  obtain ⟨C,hC,hbound⟩ := profile_growth f hf
  refine ⟨C*(2+1/(2*a)),by positivity,fun P=>?_⟩
  have hsum : 0≤ cutoffSum a P := by unfold cutoffSum positivePart; positivity
  by_cases hr : radius P < 4*a
  · rw [hz P hr,abs_zero]
    positivity
  have hl := cutoff_lower a ha P (le_of_not_gt hr)
  have hlarge : 1+radius P ≤ (2+1/(2*a))*cutoffSum a P := by
    have hc : 2*a≤ cutoffSum a P := by linarith
    have hd : 1≤ cutoffSum a P/(2*a) := (le_div_iff₀ (by positivity)).mpr (by simpa using hc)
    calc
      _ ≤ cutoffSum a P/(2*a)+2*cutoffSum a P := by linarith
      _ = _ := by ring
  exact (hbound P).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlarge hC)

theorem log_pressure_bound (a t : ℝ) (ha : 0<a) (ht : 1≤ t) :
    -Real.log (1-Real.exp (-a/t)) ≤ (1+|Real.log a|+|Real.log (1+a)|)*Real.log (2+t) := by
  have ht0 : 0<t := zero_lt_one.trans_le ht
  have hz : 0<a/t := div_pos ha ht0
  have he := Real.add_one_le_exp (a/t)
  have hpos : 0<1+a/t := by positivity
  have hb : Real.exp (-a/t) ≤ (1+a/t)⁻¹ := by
    rw [show -a/t=-(a/t) by ring,Real.exp_neg]
    exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr (by linarith)
  have hbound : a/(t+a) ≤ 1-Real.exp (-a/t) := by
    have hh : 1-(1+a/t)⁻¹=a/(t+a) := by field_simp; ring
    linarith
  have hlg := Real.log_le_log (by positivity : 0<a/(t+a)) hbound
  rw [Real.log_div ha.ne' (by positivity : t+a≠0)] at hlg
  have hs : t+a≤(2+t)*(1+a) := by nlinarith
  have hm := Real.log_le_log (by positivity : 0<t+a) hs
  rw [Real.log_mul (by positivity : 2+t≠0) (by positivity : 1+a≠0)] at hm
  have hlog : 1 ≤ Real.log (2+t) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hA : Real.log (1+a)≤|Real.log (1+a)| := le_abs_self _
  have hB : -Real.log a≤|Real.log a| := neg_le_abs _
  nlinarith [mul_nonneg (abs_nonneg (Real.log a)) (sub_nonneg.mpr hlog),
    mul_nonneg (abs_nonneg (Real.log (1+a))) (sub_nonneg.mpr hlog)]
end
end WPMScale
namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

theorem positivePart_scale (x : Point) (a t : ℝ) (ht : 0<t) (P : Point) :
    positivePart x a (dilate t P)/t = positivePart x (a/t) P := by
  unfold positivePart dot dilate
  dsimp
  have he : x.1*(t*P.1)+x.2*(t*P.2)-a=t*(x.1*P.1+x.2*P.2-a/t) := by
    field_simp
  rw [he]
  have hh := mul_max_of_nonneg (x.1*P.1+x.2*P.2-a/t) (0:ℝ) ht.le
  rw [mul_zero] at hh
  rw [←hh]
  field_simp

theorem cutoff_scaled (hbase : representsPressure base)
    (hscale : ∀ t>0, scaled t = ENNReal.ofReal (1/t) • Measure.map (dilate t) base)
    (hpressure : ∀ x : Point, radius x=1 → ∀ a>0,
      pressure x a = ((-Real.log (1-Real.exp (-a)):ℝ):EReal))
    (a t : ℝ) (ha : 0<a) (ht : 0<t) (x : Point) (hx : radius x=1) :
    Integrable (positivePart x a) (scaled t) ∧
    (∫ P, positivePart x a P ∂scaled t) = -Real.log (1-Real.exp (-a/t)) := by
  have hm : Measurable (positivePart x a) := by unfold positivePart dot; fun_prop
  obtain ⟨hif,heq⟩ := scale_integrals t ht (hscale t ht) (positivePart x a) hm
  have hbase' := hbase.2 x (a/t) (div_pos ha ht)
  have h : Integrable (positivePart x a) (scaled t) := by
    apply hif.mp
    simpa only [positivePart_scale x a t ht] using hbase'.1
  refine ⟨h,?_⟩
  have hi := heq h
  simp only [positivePart_scale x a t ht] at hi
  rw [←hi]
  have hv := hbase'.2
  rw [hpressure x hx (a/t) (div_pos ha ht)] at hv
  rw [show -a/t=-(a/t) by ring]
  exact_mod_cast hv

theorem profile_logarithmic (hbase : representsPressure base)
    (hscale : ∀ t>0, scaled t = ENNReal.ofReal (1/t) • Measure.map (dilate t) base)
    (hpressure : ∀ x : Point, radius x=1 → ∀ a>0,
      pressure x a = ((-Real.log (1-Real.exp (-a)):ℝ):EReal))
    (f : Point→ℝ) (hf : profile f)
    (hz : ∃ ε : ℝ, 0<ε ∧ ∀ P, radius P < ε → f P=0) :
    ∃ C : ℝ, 0≤ C ∧ ∀ t : ℝ, 1≤ t →
      Integrable f (scaled t) ∧ (∫ P, |f P| ∂scaled t) ≤ C*Real.log (2+t) := by
  obtain ⟨ε,hε,hzero⟩ := hz
  let a := ε/4
  have ha : 0<a := by positivity
  have hz' : ∀ P, radius P < 4*a → f P=0 := by
    intro P h
    apply hzero
    convert h using 1
    dsimp [a]
    ring
  obtain ⟨C,hC,hdom⟩ := profile_dominated f hf a ha hz'
  let B := 1+|Real.log a|+|Real.log (1+a)|
  have hB : 0≤ B := by positivity
  refine ⟨C*4*B,by positivity,fun t ht=>?_⟩
  have ht0 : 0<t := zero_lt_one.trans_le ht
  obtain ⟨h1,e1⟩ := cutoff_scaled hbase hscale hpressure a t ha ht0 (1,0) (by norm_num [radius])
  obtain ⟨h2,e2⟩ := cutoff_scaled hbase hscale hpressure a t ha ht0 (-1,0) (by norm_num [radius])
  obtain ⟨h3,e3⟩ := cutoff_scaled hbase hscale hpressure a t ha ht0 (0,1) (by norm_num [radius])
  obtain ⟨h4,e4⟩ := cutoff_scaled hbase hscale hpressure a t ha ht0 (0,-1) (by norm_num [radius])
  have hsum : Integrable (cutoffSum a) (scaled t) := ((h1.add h2).add h3).add h4
  have hCsum := hsum.const_mul C
  have hif : Integrable f (scaled t) := hCsum.mono' hf.1.aestronglyMeasurable
    (ae_of_all _ fun P=>by rw [Real.norm_eq_abs]; exact hdom P)
  refine ⟨hif,?_⟩
  have hm := integral_mono hif.abs hCsum hdom
  have hh : (∫ P, cutoffSum a P ∂scaled t) = 4*(-Real.log (1-Real.exp (-a/t))) := by
    change (∫ P, (((positivePart (1,0) a + positivePart (-1,0) a) + positivePart (0,1) a) + positivePart (0,-1) a) P ∂scaled t) = _
    rw [integral_add' ((h1.add h2).add h3) h4,integral_add' (h1.add h2) h3,integral_add' h1 h2,e1,e2,e3,e4]
    ring
  rw [integral_const_mul,hh] at hm
  have hlog := log_pressure_bound a t ha ht
  exact hm.trans (by dsimp [B]; nlinarith [mul_nonneg hC (sub_nonneg.mpr hlog)])
end
end WPMScale
namespace WPMScale
open WPM MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
def chart : Set Point := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
def chart' : Set Point := Ioi 0 ×ˢ Ioo 0 (2*Real.pi)
def angleShift (P : Point) : Point := (P.1,P.2+Real.pi)
theorem chart_meas : MeasurableSet chart := measurableSet_Ioi.prod measurableSet_Ioo
theorem chart'_meas : MeasurableSet chart' := measurableSet_Ioi.prod measurableSet_Ioo
theorem shift_meas : Measurable angleShift := by unfold angleShift; fun_prop
theorem polar_meas : Measurable polar := by unfold polar; fun_prop
theorem radius_meas : Measurable radius := by unfold radius; fun_prop
theorem angleShift_preimage : angleShift ⁻¹' chart' = chart := by
  ext P
  change (0 < P.1 ∧ 0 < P.2+Real.pi ∧ P.2+Real.pi<2*Real.pi) ↔
    (0<P.1 ∧ -Real.pi<P.2 ∧ P.2<Real.pi)
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩
theorem shift_area : Measure.map angleShift area = area := by
  unfold angleShift area lineVolume
  change Measure.map (Prod.map id (fun θ : ℝ=>θ+Real.pi)) (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,
    Measure.IsAddRightInvariant.map_add_right_eq_self]
theorem shift_chart :
    Measure.map angleShift (area.restrict chart) = area.restrict chart' := by
  rw [←angleShift_preimage,←Measure.restrict_map shift_meas chart'_meas,shift_area]
theorem polar_shift (P : Point) : polar (angleShift P) = -(polar P) := by
  simp [polar,angleShift,Real.cos_add_pi,Real.sin_add_pi]
theorem radius_polar (P : Point) (hp : 0<P.1) : radius (polar P)=P.1 := by
  unfold radius polar
  dsimp
  rw [show (P.1*Real.cos P.2)^2+(P.1*Real.sin P.2)^2=P.1^2 by
    nlinarith [Real.sin_sq_add_cos_sq P.2]]
  exact Real.sqrt_sq hp.le
theorem neg_area : Measure.map (fun P : Point=> -P) area = area := by
  rw [show (fun P : Point=> -P) = ((-1:ℝ) • ·) from funext (fun P=>(neg_one_smul ℝ P).symm)]
  change Measure.map ((-1:ℝ) • ·) (volume : Measure Point) = _
  rw [Measure.map_addHaar_smul _ (by norm_num : (-1:ℝ)≠0)]
  simp [Module.finrank_prod]
  rfl

theorem polar_limiting : limiting = Measure.map polar (radial.prod angular) := by
  ext E hE
  let F : Point→ℝ≥0∞ := (E ∩ punctured).indicator (fun P=>ENNReal.ofReal (limitingDensity (radius P)))
  have hFp : Measurable F := by
    apply Measurable.indicator _ (hE.inter punctured_measurable)
    unfold limitingDensity radius
    fun_prop
  have hleft : limiting E = ∫⁻ P, F P ∂area := by
    unfold limiting
    rw [withDensity_apply _ hE,Measure.restrict_restrict hE,lintegral_indicator (hE.inter punctured_measurable)]
  let G : Point→ℝ≥0∞ := fun P=> (polar ⁻¹' E).indicator (fun P=>ENNReal.ofReal (1/(2*P.1^2))) P
  have hG : Measurable G := by
    apply Measurable.indicator _ (polar_meas hE)
    fun_prop
  have hneg : (∫⁻ P, F (-P) ∂area) = ∫⁻ P, F P ∂area := by
    rw [←lintegral_map hFp (by fun_prop),neg_area]
  have hc : (∫⁻ P in chart, ENNReal.ofReal P.1 * F (-(polar P)) ∂area) = ∫⁻ P, F P ∂area := by
    have h := lintegral_comp_polarCoord_symm (fun P=>F (-P))
    change (∫⁻ P in chart, ENNReal.ofReal P.1 * F (-(polar P)) ∂area) =
      ∫⁻ P, F (-P) ∂area at h
    rw [h,hneg]
  have hchange : ∀ P ∈ chart, ENNReal.ofReal P.1*F (-(polar P)) = G (angleShift P) := by
    intro P hP
    have hp : 0<P.1 := hP.1
    have hr : radius (polar (angleShift P)) = P.1 := radius_polar _ hp
    have hn : polar (angleShift P) ∈ punctured := by
      intro h0
      rw [h0] at hr
      simp [radius] at hr
      exact hp.ne' hr.symm
    rw [←polar_shift]
    dsimp [F,G]
    by_cases he : polar (angleShift P) ∈ E
    · have hpE : polar (angleShift P) ∈ E ∩ punctured := ⟨he,hn⟩
      rw [indicator_of_mem hpE,indicator_of_mem (show angleShift P ∈ polar ⁻¹' E from he),hr]
      unfold limitingDensity
      rw [← ENNReal.ofReal_mul hp.le]
      congr 1
      field_simp
      change 1 = P.1 ^ 2 / P.1 ^ 2
      rw [div_self (pow_ne_zero _ hp.ne')]
    · have hpE : polar (angleShift P) ∉ E ∩ punctured := fun H=>he H.1
      rw [indicator_of_notMem hpE,indicator_of_notMem (show angleShift P ∉ polar ⁻¹' E from he),mul_zero]
  rw [← hc, setLIntegral_congr_fun chart_meas hchange,←lintegral_map hG shift_meas,shift_chart] at hleft
  have hrestrict : area.restrict (Ioi (0:ℝ) ×ˢ Ico 0 (2*Real.pi)) = area.restrict chart' := by
    unfold chart'
    change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
    rw [← Measure.prod_restrict,← Measure.prod_restrict]
    congr 1
    apply Measure.restrict_congr_set
    exact Ioo_ae_eq_Ico.symm
  rw [hleft,Measure.map_apply polar_meas hE]
  unfold radial angular lineVolume
  rw [Measure.prod_smul_right,prod_withDensity_left (by fun_prop),Measure.smul_apply,withDensity_apply _ (polar_meas hE)]
  rw [Measure.prod_restrict]
  change _ = ENNReal.ofReal (1/2) • ∫⁻ P in polar ⁻¹' E, ENNReal.ofReal (1/P.1^2) ∂area.restrict (Ioi 0 ×ˢ Ico 0 (2*Real.pi))
  rw [hrestrict]
  change (∫⁻ P in chart', G P ∂area) =
    ENNReal.ofReal (1/2)*∫⁻ P in polar ⁻¹' E, ENNReal.ofReal (1/P.1^2) ∂area.restrict chart'
  rw [←lintegral_const_mul _ (by fun_prop),←lintegral_indicator (polar_meas hE)]
  apply lintegral_congr
  intro P
  dsimp [G]
  by_cases h : P∈polar ⁻¹' E
  · rw [indicator_of_mem h,indicator_of_mem h,←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
    congr 1
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h]
end
end WPMScale

namespace WPMFinish
open WPM MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem unit_all (t : ℝ) (ht : 0<t) (u : Point) (hu : radius u=1) :
    projectedAwayFromZero t u =
      offZeroLine.withDensity (fun s=>ENNReal.ofReal (projectionDensity t |s|)) := by
  apply WPMProjection.unit_projection t u hu (WPMScalar.radial_measurable t)
  · exact fun r hr => WPMScalar.radial_integrable t r ht hr
  · exact fun s hs => (WPMScalar.projection_hasDerivAt t s ht hs).differentiableAt
  · exact fun s hs => WPMScalar.deriv_nonneg t s ht hs
  · apply WPMProjection.projection_limit t
    · intro s hs; unfold projectionDensity g; positivity
    · exact fun s hs => WPMScalar.projection_le t s ht hs

theorem rep_base : representsPressure base :=
  WPMProjection.representsPressure_of_projection (unit_all 1 (by norm_num))

theorem scale_all (t : ℝ) (ht : 0<t) :
    scaled t = ENNReal.ofReal (1/t) • Measure.map (dilate t) base :=
  WPMScale.scale_measure t ht ((WPMScalar.radial_measurable 1).comp WPMScale.radius_meas)

theorem unit_pressure (x : Point) (hx : radius x=1) (a : ℝ) (ha : 0<a) :
    pressure x a = ((-Real.log (1-Real.exp (-a)):ℝ):EReal) := by
  rw [WPMProjection.pressure_closed x a ha (by rw [hx]; norm_num)]
  simp [hx,WPMProjection.stopLoss,WPMProjection.q]

theorem mono_all (r : ℝ) (hr : 0<r) (t u : ℝ) (ht : 0<t) (htu : t≤u) :
    radialDensity t r≤radialDensity u r :=
  WPMScalar.radial_mono t u r ht htu hr

theorem finish : 
(∀ s : _root_.Real, 0 < s →
  let term (n : _root_.Nat) : _root_.Real :=
    ((n + 1 : _root_.Nat) : _root_.Real) *
      _root_.Real.exp (-((n + 1 : _root_.Nat) : _root_.Real) * s)
  _root_.Summable term ∧ _root_.tsum term = g s) ∧
representsPressure base ∧
(∀ m, representsPressure m → m = base) ∧
(∀ r : _root_.Real, 0 < r →
  (∀ t : _root_.Real, 0 < t → 0 ≤ radialDensity t r) ∧
  (∀ t u : _root_.Real, 0 < t → t ≤ u → radialDensity t r ≤ radialDensity u r) ∧
  _root_.Filter.Tendsto (fun t => radialDensity t r) _root_.Filter.atTop
    (_root_.nhds (limitingDensity r))) ∧
(∀ t : _root_.Real, 0 < t →
  (∀ E : _root_.Set Point, _root_.MeasurableSet E →
    scaled t E = _root_.ENNReal.ofReal (1 / t) * base (dilate t ⁻¹' E)) ∧
  (∀ u : Point, radius u = 1 →
    projectedAwayFromZero t u =
      _root_.MeasureTheory.Measure.withDensity offZeroLine
        (fun s => _root_.ENNReal.ofReal (projectionDensity t |s|))) ∧
  (∀ (u : Point) (s₀ : _root_.Real), radius u = 1 → 0 < s₀ →
    scaled t {P | s₀ < dot u P} ≤ _root_.ENNReal.ofReal (1 / s₀)) ∧
  (∀ u : Point, u ≠ (0, 0) →
    ∃ density : _root_.Real → _root_.Real,
      _root_.Measurable density ∧
      (∀ s, s ≠ 0 → 0 ≤ density s ∧ density s ≤ radius u / s ^ 2) ∧
      projectedAwayFromZero t u =
        _root_.MeasureTheory.Measure.withDensity offZeroLine
          (fun s => _root_.ENNReal.ofReal (density s))) ∧
  (∀ f : Point → _root_.Real, _root_.Measurable f →
    let rescaled (P : Point) := f (dilate t P) / t
    (_root_.MeasureTheory.Integrable rescaled base ↔
      _root_.MeasureTheory.Integrable f (scaled t)) ∧
    (_root_.MeasureTheory.Integrable f (scaled t) →
      _root_.MeasureTheory.integral base rescaled =
        _root_.MeasureTheory.integral (scaled t) f))) ∧
(∀ t u : _root_.Real, 0 < t → t ≤ u → scaled t ≤ scaled u) ∧
_root_.iSup (fun t : {t : _root_.Real // 0 < t} => scaled t.val) = limiting ∧
limiting = _root_.MeasureTheory.Measure.map polar
  (_root_.MeasureTheory.Measure.prod radial angular) ∧
(∀ f : Point → _root_.Real, profile f →
  (∃ ε : _root_.Real, 0 < ε ∧ ∀ P, radius P < ε → f P = 0) →
  ∃ C : _root_.Real, 0 ≤ C ∧ ∀ t : _root_.Real, 1 ≤ t →
    _root_.MeasureTheory.Integrable f (scaled t) ∧
    _root_.MeasureTheory.integral (scaled t) (fun P => |f P|) ≤
      C * _root_.Real.log (2 + t)) := by
  refine ⟨WPMScalar.g_series,rep_base,WPMUnique.uniqueness_from_projection rep_base (unit_all 1 (by norm_num)),?_,?_,?_,?_,WPMScale.polar_limiting,?_⟩
  · intro r hr
    exact ⟨fun t ht => WPMScalar.radial_nonneg t r ht hr,fun t u ht htu => WPMScalar.radial_mono t u r ht htu hr,WPMScalar.radial_limit r hr⟩
  · intro t ht
    refine ⟨?_,unit_all t ht,?_,?_,?_⟩
    · intro E hE
      rw [scale_all t ht,Measure.smul_apply,Measure.map_apply (WPMScale.measurable_dilate t) hE,smul_eq_mul]
    · intro u s₀ hu hs₀
      exact WPMProjection.unit_tail t u s₀ hs₀ (unit_all t ht u hu)
        (by unfold dot; fun_prop) (fun s hs => WPMScalar.projection_le t s ht hs)
    · intro u hu
      apply WPMProjection.arbitrary_projection t u hu
      · exact unit_all t ht _ (WPMProjection.unitDir_radius u hu)
      · intro s hs; unfold projectionDensity g; positivity
      · exact fun s hs => WPMScalar.projection_le t s ht hs
    · intro f hf
      exact WPMScale.scale_integrals t ht (scale_all t ht) f hf
  · exact WPMScale.scaled_mono mono_all
  · exact WPMScale.scaled_iSup (fun t _ => (WPMScalar.radial_measurable t).comp WPMScale.radius_meas)
      mono_all WPMScalar.radial_limit
  · exact WPMScale.profile_logarithmic rep_base scale_all unit_pressure
end
end WPMFinish


theorem WirePressureMeasure : (
let Point := _root_.Real × _root_.Real
let dot (x P : Point) := x.1 * P.1 + x.2 * P.2
let radius (P : Point) := _root_.Real.sqrt (P.1 ^ 2 + P.2 ^ 2)
let dilate (t : _root_.Real) (P : Point) : Point := (t * P.1, t * P.2)
let punctured : _root_.Set Point := {P | P ≠ (0, 0)}
let lineVolume : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.MeasureTheory.MeasureSpace.volume
let area : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.prod lineVolume lineVolume
let Degrees (N j : _root_.Nat) :=
  {d : _root_.Fin N → _root_.Fin (j + 1) //
    _root_.Finset.sum _root_.Finset.univ (fun h => (d h).val) = j}
letI (N j : _root_.Nat) : _root_.Fintype (Degrees N j) := _root_.Fintype.ofFinite _
let dimension (N j : _root_.Nat) := _root_.Fintype.card (Degrees N j)
let pressure (x : Point) (a : _root_.Real) : _root_.EReal :=
  _root_.iSup (fun copies : _root_.Nat → _root_.Nat =>
    _root_.iSup (fun degree : _root_.Nat → _root_.Nat =>
      _root_.iSup (fun _ : (∀ i, 0 < copies i) ∧ _root_.StrictMono copies ∧
        (∃ C : _root_.Nat, ∀ i, degree i ≤ C * copies i) =>
        _root_.Filter.limsup
          (fun i =>
            (((radius x * _root_.Real.log (dimension (copies i) (degree i) : _root_.Real) +
              (-a) * (degree i : _root_.Real)) / (copies i : _root_.Real) : _root_.Real) :
                _root_.EReal))
          _root_.Filter.atTop)))
let positivePart (x : Point) (a : _root_.Real) (P : Point) :=
  _root_.Max.max (dot x P - a) 0
let representsPressure (m : _root_.MeasureTheory.Measure Point) : Prop :=
  m ({(0, 0)} : _root_.Set Point) = 0 ∧
  ∀ (x : Point) (a : _root_.Real), 0 < a →
    _root_.MeasureTheory.Integrable (positivePart x a) m ∧
    ((_root_.MeasureTheory.integral m (positivePart x a) : _root_.Real) : _root_.EReal) = pressure x a
let g (s : _root_.Real) : _root_.Real := 1 / (4 * _root_.Real.sinh (s / 2) ^ 2)
let projectionDensity (t s : _root_.Real) := g (s / t) / t ^ 2
let radialDensity (t r : _root_.Real) : _root_.Real :=
  (1 / _root_.Real.pi) *
    _root_.MeasureTheory.integral
      (_root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ioi r))
      (fun s => -_root_.deriv (projectionDensity t) s / _root_.Real.sqrt (s ^ 2 - r ^ 2))
let scaled (t : _root_.Real) : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict area punctured)
    (fun P => _root_.ENNReal.ofReal (radialDensity t (radius P)))
let base := scaled 1
let limitingDensity (r : _root_.Real) : _root_.Real := 1 / (2 * r ^ 3)
let limiting : _root_.MeasureTheory.Measure Point :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict area punctured)
    (fun P => _root_.ENNReal.ofReal (limitingDensity (radius P)))
let angular : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.ENNReal.ofReal (1 / 2) •
    _root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ico 0 (2 * _root_.Real.pi))
let radial : _root_.MeasureTheory.Measure _root_.Real :=
  _root_.MeasureTheory.Measure.withDensity
    (_root_.MeasureTheory.Measure.restrict lineVolume (_root_.Set.Ioi 0))
    (fun r => _root_.ENNReal.ofReal (1 / r ^ 2))
let polar (rθ : _root_.Real × _root_.Real) : Point :=
  (rθ.1 * _root_.Real.cos rθ.2, rθ.1 * _root_.Real.sin rθ.2)
let offZeroLine := _root_.MeasureTheory.Measure.restrict lineVolume
  ({s : _root_.Real | s ≠ 0} : _root_.Set _root_.Real)
let projectedAwayFromZero (t : _root_.Real) (u : Point) :=
  _root_.MeasureTheory.Measure.restrict
    (_root_.MeasureTheory.Measure.map (dot u) (scaled t)) {s | s ≠ 0}
let affine (A : Point × _root_.Real) (P : Point) := dot A.1 P + A.2
let profile (f : Point → _root_.Real) : Prop :=
  _root_.Continuous f ∧
  ∃ (n : _root_.Nat) (halfspaces : _root_.Fin (n + 1) → _root_.List (Point × _root_.Real))
    (pieces : _root_.Fin (n + 1) → Point × _root_.Real),
    (∀ P, ∃ j, ∀ A ∈ halfspaces j, affine A P ≤ 0) ∧
    ∀ j P, (∀ A ∈ halfspaces j, affine A P ≤ 0) → f P = affine (pieces j) P
(∀ s : _root_.Real, 0 < s →
  let term (n : _root_.Nat) : _root_.Real :=
    ((n + 1 : _root_.Nat) : _root_.Real) *
      _root_.Real.exp (-((n + 1 : _root_.Nat) : _root_.Real) * s)
  _root_.Summable term ∧ _root_.tsum term = g s) ∧
representsPressure base ∧
(∀ m, representsPressure m → m = base) ∧
(∀ r : _root_.Real, 0 < r →
  (∀ t : _root_.Real, 0 < t → 0 ≤ radialDensity t r) ∧
  (∀ t u : _root_.Real, 0 < t → t ≤ u → radialDensity t r ≤ radialDensity u r) ∧
  _root_.Filter.Tendsto (fun t => radialDensity t r) _root_.Filter.atTop
    (_root_.nhds (limitingDensity r))) ∧
(∀ t : _root_.Real, 0 < t →
  (∀ E : _root_.Set Point, _root_.MeasurableSet E →
    scaled t E = _root_.ENNReal.ofReal (1 / t) * base (dilate t ⁻¹' E)) ∧
  (∀ u : Point, radius u = 1 →
    projectedAwayFromZero t u =
      _root_.MeasureTheory.Measure.withDensity offZeroLine
        (fun s => _root_.ENNReal.ofReal (projectionDensity t |s|))) ∧
  (∀ (u : Point) (s₀ : _root_.Real), radius u = 1 → 0 < s₀ →
    scaled t {P | s₀ < dot u P} ≤ _root_.ENNReal.ofReal (1 / s₀)) ∧
  (∀ u : Point, u ≠ (0, 0) →
    ∃ density : _root_.Real → _root_.Real,
      _root_.Measurable density ∧
      (∀ s, s ≠ 0 → 0 ≤ density s ∧ density s ≤ radius u / s ^ 2) ∧
      projectedAwayFromZero t u =
        _root_.MeasureTheory.Measure.withDensity offZeroLine
          (fun s => _root_.ENNReal.ofReal (density s))) ∧
  (∀ f : Point → _root_.Real, _root_.Measurable f →
    let rescaled (P : Point) := f (dilate t P) / t
    (_root_.MeasureTheory.Integrable rescaled base ↔
      _root_.MeasureTheory.Integrable f (scaled t)) ∧
    (_root_.MeasureTheory.Integrable f (scaled t) →
      _root_.MeasureTheory.integral base rescaled =
        _root_.MeasureTheory.integral (scaled t) f))) ∧
(∀ t u : _root_.Real, 0 < t → t ≤ u → scaled t ≤ scaled u) ∧
_root_.iSup (fun t : {t : _root_.Real // 0 < t} => scaled t.val) = limiting ∧
limiting = _root_.MeasureTheory.Measure.map polar
  (_root_.MeasureTheory.Measure.prod radial angular) ∧
(∀ f : Point → _root_.Real, profile f →
  (∃ ε : _root_.Real, 0 < ε ∧ ∀ P, radius P < ε → f P = 0) →
  ∃ C : _root_.Real, 0 ≤ C ∧ ∀ t : _root_.Real, 1 ≤ t →
    _root_.MeasureTheory.Integrable f (scaled t) ∧
    _root_.MeasureTheory.integral (scaled t) (fun P => |f P|) ≤
      C * _root_.Real.log (2 + t))
) :=
(by
  exact WPMFinish.finish)
