import OMAStatements.S_mo_436753

/-!
The sign of every chord equation is constant on a cell and the signs determine the cell.
A rectangle just inside a side supplies the lower bound. Parallel chords give a uniform
diameter bound. Rotating a chord near the centre, or a chord incident to a nearby vertex,
then confines a cell to a narrow strip. In the remaining region, approximating the
chord equation by lattice points in two separated angular sectors confines the cell to
a rectangle whose two side lengths are each of order n⁻¹ᐟ².
-/

open Set Metric MeasureTheory
open scoped ENNReal

namespace PolygonCells

open OMA.S_mo_436753

private noncomputable def a (n : ℕ) : ℝ := Real.pi / n
private noncomputable def R (n : ℕ) : ℝ := 1 / (2 * Real.sin (a n))
private noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
private noncomputable def coord (t : ℝ) (z : ℂ) : ℂ := rot (-t) * z
private noncomputable def proj (t : ℝ) (z : ℂ) : ℝ := (coord t z).re
private noncomputable def v (n : ℕ) (k : ℤ) : ℂ := (R n : ℂ) * rot (2 * a n * k)
private def hull (n : ℕ) : Set ℂ := convexHull ℝ (range fun k : Fin n => vertex n k)
private def cell (n : ℕ) (x : ℂ) : Set ℂ := connectedComponentIn (cutRegion n) x

private lemma a_pos {n : ℕ} (hn : 4 ≤ n) : 0 < a n :=
  div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))

private lemma a_le {n : ℕ} (hn : 4 ≤ n) : a n ≤ Real.pi / 4 := by
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  exact_mod_cast hn

private lemma R_pos {n : ℕ} (hn : 4 ≤ n) : 0 < R n := by
  have ha := a_pos hn
  have hb := a_le hn
  unfold R
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])))

private lemma sin_a_bounds {n : ℕ} (hn : 4 ≤ n) :
    2 / (n : ℝ) ≤ Real.sin (a n) ∧ Real.sin (a n) ≤ a n := by
  have ha := a_pos hn
  have hb := a_le hn
  have hp := Real.pi_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · have h := Real.mul_le_sin (x := a n) ha.le (by linarith)
    convert h using 1
    unfold a
    field_simp
  · exact Real.sin_le ha.le

private lemma R_bounds {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / (2 * Real.pi) ≤ R n ∧ R n ≤ (n : ℝ) / 4 := by
  have hs := sin_a_bounds hn
  have hsin : 0 < Real.sin (a n) := lt_of_lt_of_le (by positivity) hs.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold R
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (n : ℝ) / (2 * Real.pi) * 2 by positivity)
    convert h using 1
    · ring
    · unfold a
      field_simp
  · apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ (n : ℝ) / 4 * 2 by positivity)
    convert h using 1
    · field_simp
      norm_num
    · ring

private lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma rot_zero : rot 0 = 1 := by simp [rot]

private lemma rot_period (t : ℝ) (k : ℤ) : rot (t + 2 * Real.pi * k) = rot t := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [show ((↑(2 * Real.pi * (k : ℝ)) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma rot_re (t : ℝ) : (rot t).re = Real.cos t := by
  rw [rot, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos]

private lemma rot_im (t : ℝ) : (rot t).im = Real.sin t := by
  rw [rot, Complex.exp_mul_I]
  simp [← Complex.ofReal_sin]

private lemma norm_rot (t : ℝ) : ‖rot t‖ = 1 := by
  simp [rot, Complex.norm_exp, Complex.mul_re]

private lemma coord_norm (t : ℝ) (z : ℂ) : ‖coord t z‖ = ‖z‖ := by
  simp [coord, norm_rot]

private lemma coord_polar (t s r : ℝ) : coord t ((r : ℂ) * rot s) =
    (r : ℂ) * rot (s - t) := by
  rw [coord, sub_eq_neg_add, rot_add]
  ring

private lemma coord_cancel (t : ℝ) (z : ℂ) : coord (-t) (coord t z) = z := by
  simp only [coord, neg_neg, ← mul_assoc, ← rot_add, add_neg_cancel, rot_zero, one_mul]

private lemma proj_polar (t s r : ℝ) : proj t ((r : ℂ) * rot s) = r * Real.cos (s - t) := by
  simp [proj, coord_polar, Complex.mul_re, rot_re]

private lemma proj_sub (t : ℝ) (z w : ℂ) : proj t (z - w) = proj t z - proj t w := by
  simp [proj, coord, mul_sub]

private lemma proj_combo (t b c : ℝ) (z w : ℂ) :
    proj t (b • z + c • w) = b * proj t z + c * proj t w := by
  simp only [proj, coord, mul_add, Complex.real_smul, Complex.add_re]
  rw [show rot (-t) * (↑b * z) = ↑b * (rot (-t) * z) by ring,
      show rot (-t) * (↑c * w) = ↑c * (rot (-t) * w) by ring]
  simp [Complex.mul_re]

private lemma proj_zero (t : ℝ) : proj t 0 = 0 := by simp [proj, coord]

private lemma continuous_proj (t : ℝ) : Continuous (proj t) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

private lemma proj_bound (t : ℝ) (z : ℂ) : |proj t z| ≤ ‖z‖ := by
  rw [← coord_norm t z]
  exact Complex.abs_re_le_norm _

private lemma proj_eq_coords (s t : ℝ) (z : ℂ) :
    proj (s + t) z = Real.cos t * (coord s z).re + Real.sin t * (coord s z).im := by
  have h : coord (s + t) z = rot (-t) * coord s z := by
    simp [coord, neg_add_rev, rot_add, mul_assoc]
  simp [proj, h, Complex.mul_re, rot_re, rot_im]

private lemma proj_lip (s t : ℝ) (z : ℂ) :
    |proj s z - proj t z| ≤ ‖z‖ * |s - t| := by
  have hz : (‖z‖ : ℂ) * rot (Complex.arg z) = z := Complex.norm_mul_exp_arg_mul_I z
  conv_lhs => rw [← hz, proj_polar, proj_polar, ← mul_sub, abs_mul, abs_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := Real.abs_cos_sub_cos_le (Complex.arg z - s) (Complex.arg z - t)
  rwa [show Complex.arg z - s - (Complex.arg z - t) = -(s - t) by ring, abs_neg] at h

private lemma norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  nth_rw 1 [← Complex.re_add_im z]
  simpa [norm_mul, Real.norm_eq_abs] using
    (norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I))

private lemma v_nat (n k : ℕ) : v n (k : ℤ) = vertex n k := by
  simp only [v, vertex, R, a, rot, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]
  congr 2
  ring

private lemma v_period {n : ℕ} (hn : 4 ≤ n) (k l : ℤ) : v n (k + n * l) = v n k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold v
  push_cast
  rw [show 2 * a n * ((k : ℝ) + (n : ℝ) * (l : ℝ)) =
    2 * a n * k + 2 * Real.pi * l by unfold a; field_simp, rot_period]

private lemma v_index {n : ℕ} (hn : 4 ≤ n) (k : ℤ) :
    ∃ i : Fin n, v n k = vertex n i := by
  have hpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 := Int.emod_nonneg k hpos.ne'
  have h1 := Int.emod_lt_of_pos k hpos
  let i : Fin n := ⟨(k % n).toNat, by omega⟩
  refine ⟨i, ?_⟩
  rw [← v_nat]
  have hi : ((i : ℕ) : ℤ) = k % n := by dsimp [i]; omega
  rw [hi]
  conv_lhs => rw [← Int.emod_add_mul_ediv k n, v_period hn]

private lemma v_mem_hull {n : ℕ} (hn : 4 ≤ n) (k : ℤ) : v n k ∈ hull n := by
  obtain ⟨i, hi⟩ := v_index hn k
  rw [hi]
  exact subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma hull_in_disk {n : ℕ} (hn : 4 ≤ n) : hull n ⊆ closedBall 0 (R n) := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro z ⟨i, rfl⟩
  change vertex n i ∈ _
  rw [← v_nat, mem_closedBall_zero_iff, v, norm_mul, norm_rot, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R_pos hn)]

private lemma norm_lt_R {n : ℕ} (hn : 4 ≤ n) {x : ℂ} (hx : x ∈ interior (hull n)) :
    ‖x‖ < R n := by
  have h := interior_mono (hull_in_disk hn) hx
  rwa [interior_closedBall', mem_ball_zero_iff] at h

private lemma chord_proj {n : ℕ} (i j : ℤ) :
    proj (a n * (i + j)) (v n i) = R n * Real.cos (a n * (j - i)) ∧
    proj (a n * (i + j)) (v n j) = R n * Real.cos (a n * (j - i)) := by
  simp only [v, proj_polar]
  constructor
  · rw [show 2 * a n * (i : ℝ) - a n * (↑i + ↑j) = -(a n * (↑j - ↑i)) by ring,
      Real.cos_neg]
  · congr 2
    ring

private lemma chord_iff {n : ℕ} (hn : 4 ≤ n) (i j : ℤ) {z : ℂ} (hz : ‖z‖ < R n) :
    z ∈ segment ℝ (v n i) (v n j) ↔
      proj (a n * (i + j)) z = R n * Real.cos (a n * (j - i)) := by
  set t : ℝ := a n * (i + j)
  set d : ℝ := a n * (j - i)
  have hends := chord_proj (n := n) i j
  change _ = _ ∧ _ = _ at hends
  constructor
  · intro hm
    obtain ⟨b, c, hb, hc, hbc, rfl⟩ := hm
    rw [proj_combo, hends.1, hends.2, ← add_mul, hbc, one_mul]
  · intro he
    have hi : coord t (v n i) = (R n : ℂ) * rot (-d) := by
      rw [v, coord_polar]
      congr 2
      dsimp [t, d]
      ring
    have hj : coord t (v n j) = (R n : ℂ) * rot d := by
      rw [v, coord_polar]
      congr 2
      dsimp [t, d]
      ring
    have hi' : (coord t (v n i)).im = -(R n * Real.sin d) := by
      simp [hi, Complex.mul_im, rot_im, Real.sin_neg, mul_neg]
    have hj' : (coord t (v n j)).im = R n * Real.sin d := by
      simp [hj, Complex.mul_im, rot_im]
    have hz' : (coord t z).re = R n * Real.cos d := he
    have hsq : (coord t z).re ^ 2 + (coord t z).im ^ 2 = ‖z‖ ^ 2 := by
      rw [← coord_norm t z, Complex.sq_norm, Complex.normSq_apply]
      ring
    have htrig := Real.sin_sq_add_cos_sq d
    have hy : (coord t z).im ^ 2 < (R n * Real.sin d) ^ 2 := by
      rw [hz'] at hsq
      nlinarith [mul_lt_mul_of_pos_right hz (R_pos hn),
        mul_le_mul_of_nonneg_left hz.le (norm_nonneg z),
        congrArg (fun u : ℝ => R n ^ 2 * u) htrig]
    let Y := (coord t z).im
    let B := R n * Real.sin d
    have hB : B ≠ 0 := by
      intro h
      change Y ^ 2 < B ^ 2 at hy
      rw [h] at hy
      nlinarith
    let c : ℝ := (Y / B + 1) / 2
    have hc : |Y / B| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr hB)]
      exact (sq_lt_sq).mp hy
    refine ⟨1 - c, c, ?_, ?_, by ring, ?_⟩
    · have h := (abs_lt.mp hc).2
      dsimp [c]
      linarith
    · have h := (abs_lt.mp hc).1
      dsimp [c]
      linarith
    · apply_fun coord t
      · apply Complex.ext
        · change proj t ((1 - c) • v n i + c • v n j) = proj t z
          rw [proj_combo, hends.1, hends.2, he]
          ring
        · simp only [coord, Complex.real_smul, mul_add]
          rw [show rot (-t) * (↑(1 - c) * v n i) = ↑(1 - c) * coord t (v n i) by
              unfold coord; ring,
            show rot (-t) * (↑c * v n j) = ↑c * coord t (v n j) by
              unfold coord; ring]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, hi', hj']
          change (1 - c) * -B + c * B = Y
          dsimp [c]
          field_simp
          ring
      · intro w w' h
        have h' := congrArg (coord (-t)) h
        simpa only [coord_cancel] using h'

private lemma mem_cut_iff {n : ℕ} (hn : 4 ≤ n) {x : ℂ} :
    x ∈ cutRegion n ↔ x ∈ interior (hull n) ∧
      ∀ i j : ℤ, proj (a n * (i + j)) x ≠ R n * Real.cos (a n * (j - i)) := by
  constructor
  · intro hx
    refine ⟨hx.1, fun i j he => hx.2 ?_⟩
    have hm := (chord_iff hn i j (norm_lt_R hn hx.1)).mpr he
    obtain ⟨p, hp⟩ := v_index hn i
    obtain ⟨q, hq⟩ := v_index hn j
    rw [hp, hq] at hm
    exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, hm⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i j hij
    rw [← v_nat, ← v_nat] at hij
    exact h i j ((chord_iff hn _ _ (norm_lt_R hn hx)).1 hij)

private lemma cell_sign {n : ℕ} (hn : 4 ≤ n) {x y : ℂ} (hx : x ∈ cutRegion n)
    (hy : y ∈ cell n x) (i j : ℤ) :
    (proj (a n * (i + j)) y < R n * Real.cos (a n * (j - i)) ↔
      proj (a n * (i + j)) x < R n * Real.cos (a n * (j - i))) := by
  let t : ℝ := a n * (i + j)
  let c : ℝ := R n * Real.cos (a n * (j - i))
  have hfree : ∀ w ∈ cell n x, proj t w ≠ c :=
    fun w hw => (mem_cut_iff hn |>.1 (connectedComponentIn_subset _ _ hw)).2 i j
  have hcon : IsPreconnected (cell n x) := isPreconnected_connectedComponentIn
  have hx' : x ∈ cell n x := mem_connectedComponentIn hx
  constructor
  · intro h
    by_contra! h'
    obtain ⟨w, hw, he⟩ := hcon.intermediate_value hy hx' (continuous_proj t).continuousOn
      (show c ∈ Icc (proj t y) (proj t x) from ⟨h.le, h'⟩)
    exact hfree w hw he
  · intro h
    by_contra! h'
    obtain ⟨w, hw, he⟩ := hcon.intermediate_value hx' hy (continuous_proj t).continuousOn
      (show c ∈ Icc (proj t x) (proj t y) from ⟨h.le, h'⟩)
    exact hfree w hw he

private def pattern (n : ℕ) (x : ℂ) : Set (Fin n × Fin n) :=
  {ij | proj (a n * (ij.1.val + ij.2.val)) x <
    R n * Real.cos (a n * (ij.2.val - (ij.1.val : ℝ)))}

private lemma cell_eq_pattern {n : ℕ} (hn : 4 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n) :
    cell n x = {y | y ∈ cutRegion n ∧ pattern n y = pattern n x} := by
  ext y
  constructor
  · intro hy
    refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    ext ⟨i, j⟩
    simpa [pattern] using cell_sign hn hx hy i.val j.val
  · rintro ⟨hy, hpat⟩
    apply (convex_segment (𝕜 := ℝ) x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) _ (right_mem_segment ℝ x y)
    rintro z ⟨b, c, hb, hc, hbc, rfl⟩
    have hz : b • x + c • y ∈ interior (hull n) :=
      (convex_convexHull ℝ _).interior hx.1 hy.1 hb hc hbc
    refine ⟨hz, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i j hmem
    rw [← v_nat, ← v_nat] at hmem
    have h := (chord_iff hn _ _ (norm_lt_R hn hz)).mp hmem
    rw [proj_combo] at h
    let t := a n * ((i.val : ℝ) + j.val)
    let d := R n * Real.cos (a n * (j.val - (i.val : ℝ)))
    have hh : proj t y < d ↔ proj t x < d := by
      exact Set.ext_iff.mp hpat (i, j)
    have hnx : proj t x ≠ d := by
      simpa [t, d] using (mem_cut_iff hn |>.1 hx).2 i.val j.val
    have hny : proj t y ≠ d := by
      simpa [t, d] using (mem_cut_iff hn |>.1 hy).2 i.val j.val
    change b * proj t x + c * proj t y = d at h
    rcases lt_or_gt_of_ne hnx with hl | hl
    · have hly := hh.mpr hl
      have hh' : b * proj t x + c * proj t y ∈ Iio d :=
        (convex_Iio d) hl hly hb hc hbc
      rw [h] at hh'
      exact (lt_irrefl d) hh'
    · have hgy : d < proj t y := lt_of_le_of_ne (le_of_not_gt fun h' => (hh.mp h').not_gt hl) hny.symm
      have hh' : b * proj t x + c * proj t y ∈ Ioi d :=
        (convex_Ioi d) hl hgy hb hc hbc
      rw [h] at hh'
      exact (lt_irrefl d) hh'

private lemma finite_areas {n : ℕ} (hn : 4 ≤ n) : (nonCentreCellAreas n).Finite := by
  classical
  apply (finite_range (fun P : Set (Fin n × Fin n) =>
    (volume {y | y ∈ cutRegion n ∧ pattern n y = P}).toReal)).subset
  rintro A ⟨x, hx, _, rfl⟩
  refine ⟨pattern n x, ?_⟩
  change (volume {y | y ∈ cutRegion n ∧ pattern n y = pattern n x}).toReal = (volume (cell n x)).toReal
  rw [← cell_eq_pattern hn hx]

private noncomputable def coordIso (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := coord t
  invFun := coord (-t)
  left_inv := coord_cancel t
  right_inv z := by simpa only [neg_neg] using coord_cancel (-t) z
  map_add' x y := by simp [coord, mul_add]
  map_smul' c z := by simp [coord, Complex.real_smul]; ring
  norm_map' := coord_norm t

private lemma coord_volume (t : ℝ) {s u : Set ℝ}
    (hs : MeasurableSet s) (hu : MeasurableSet u) :
    volume {z : ℂ | (coord t z).re ∈ s ∧ (coord t z).im ∈ u} = volume s * volume u := by
  have hp := Complex.volume_preserving_equiv_real_prod.comp (coordIso t).measurePreserving
  change volume ((Complex.measurableEquivRealProd ∘ coordIso t) ⁻¹' (s ×ˢ u)) = _
  rw [hp.measure_preimage (hs.prod hu).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

private noncomputable def point (t u w : ℝ) : ℂ :=
  coord (-t) ((u : ℂ) + (w : ℂ) * Complex.I)

private lemma coord_point (t u w : ℝ) :
    coord t (point t u w) = (u : ℂ) + (w : ℂ) * Complex.I := by
  unfold point
  simpa only [neg_neg] using coord_cancel (-t) ((u : ℂ) + (w : ℂ) * Complex.I)

private lemma point_re (t u w : ℝ) : (coord t (point t u w)).re = u := by
  simp [coord_point]

private lemma point_im (t u w : ℝ) : (coord t (point t u w)).im = w := by
  simp [coord_point]

private lemma point_coords (t : ℝ) (z : ℂ) : point t (coord t z).re (coord t z).im = z := by
  rw [point, Complex.re_add_im, coord_cancel]

private lemma point_combo (t b c x y u w : ℝ) :
    b • point t x y + c • point t u w = point t (b * x + c * u) (b * y + c * w) := by
  simp only [point, coord, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma mem_convex_between {s : Set ℂ} (hs : Convex ℝ s) {t x y u w : ℝ}
    (h₁ : point t x y ∈ s) (h₂ : point t u w ∈ s) {c : ℝ} (hc : c ∈ Icc 0 1) :
    point t ((1 - c) * x + c * u) ((1 - c) * y + c * w) ∈ s := by
  rw [← point_combo]
  exact hs h₁ h₂ (sub_nonneg.mpr hc.2) hc.1 (by ring)

private lemma mem_convex_rect {s : Set ℂ} (hs : Convex ℝ s)
    {t l u e f g h : ℝ}
    (hl₁ : point t l e ∈ s) (hl₂ : point t l f ∈ s)
    (hu₁ : point t u g ∈ s) (hu₂ : point t u h ∈ s)
    (hl : e < f) (hu : g < h) (hlu : l < u)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy₁ : y ∈ Icc e f) (hy₂ : y ∈ Icc g h) :
    point t x y ∈ s := by
  have interp (a b z : ℝ) (hab : a < b) (hz : z ∈ Icc a b) :
      (z - a) / (b - a) ∈ Icc 0 1 ∧
        (1 - (z - a) / (b - a)) * a + (z - a) / (b - a) * b = z := by
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hz.2])⟩, ?_⟩
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  obtain ⟨hce, he⟩ := interp e f y hl hy₁
  obtain ⟨hcg, hg⟩ := interp g h y hu hy₂
  obtain ⟨hcl, hl'⟩ := interp l u x hlu hx
  have hleft := mem_convex_between hs hl₁ hl₂ hce
  rw [he, show (1 - (y - e) / (f - e)) * l + (y - e) / (f - e) * l = l by ring] at hleft
  have hright := mem_convex_between hs hu₁ hu₂ hcg
  rw [hg, show (1 - (y - g) / (h - g)) * u + (y - g) / (h - g) * u = u by ring] at hright
  have hf := mem_convex_between hs hleft hright hcl
  rwa [hl', show (1 - (x - l) / (u - l)) * y + (x - l) / (u - l) * y = y by ring] at hf

private lemma v_as_point (n : ℕ) (t : ℝ) (k : ℤ) :
    v n k = point t (R n * Real.cos (2 * a n * k - t)) (R n * Real.sin (2 * a n * k - t)) := by
  conv_lhs => rw [← point_coords t (v n k)]
  simp [v, coord_polar, Complex.mul_re, Complex.mul_im, rot_re, rot_im]

private lemma cell_finite_volume {n : ℕ} (hn : 4 ≤ n) (x : ℂ) : volume (cell n x) < ∞ := by
  apply lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0 : ℂ) (R n)) < ∞ from
    (isCompact_closedBall _ _).measure_lt_top)
  exact (connectedComponentIn_subset _ _).trans
    (fun z hz => hull_in_disk hn (interior_subset hz.1))

private noncomputable def edgeX (n : ℕ) := R n * Real.cos (a n)
private noncomputable def edgeL (n : ℕ) := R n * Real.cos (3 * a n)
private noncomputable def edgeY (n : ℕ) := R n * Real.sin (3 * a n)
private noncomputable def edgeWidth (n : ℕ) : ℝ := 1 / (16 * n)
private def edgeBox (n : ℕ) : Set ℂ :=
  {z | (coord (a n) z).re ∈ Ioo (edgeX n - edgeWidth n) (edgeX n) ∧
    (coord (a n) z).im ∈ Ioo (-(1/4 : ℝ)) (1/4)}

private lemma edge_sin {n : ℕ} (hn : 4 ≤ n) : R n * Real.sin (a n) = 1 / 2 := by
  have ha := a_pos hn
  have hb := a_le hn
  unfold R
  field_simp [Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos]) |>.ne']

private lemma edge_gap {n : ℕ} (hn : 4 ≤ n) : 4 / (n : ℝ) ≤ edgeX n - edgeL n := by
  have ha := a_pos hn
  have hb := a_le hn
  have hs := edge_sin hn
  have he : edgeX n - edgeL n = Real.sin (2 * a n) := by
    unfold edgeX edgeL
    rw [← mul_sub, Real.cos_sub_cos]
    convert congrArg (fun z : ℝ => 2 * z * Real.sin (2 * a n)) hs using 1
    · rw [show (a n + 3 * a n) / 2 = 2 * a n by ring,
        show (a n - 3 * a n) / 2 = -a n by ring, Real.sin_neg]
      ring
    · ring
  rw [he]
  have h := Real.mul_le_sin (x := 2 * a n) (by linarith) (by linarith)
  convert h using 1
  unfold a
  field_simp
  ring

private lemma edgeY_ge {n : ℕ} (hn : 4 ≤ n) : 1 / 2 ≤ edgeY n := by
  have ha := a_pos hn
  have hb := a_le hn
  have h := Real.sin_sub_sin (3 * a n) (a n)
  rw [show (3 * a n - a n) / 2 = a n by ring,
    show (3 * a n + a n) / 2 = 2 * a n by ring] at h
  have hc : 0 ≤ Real.cos (2 * a n) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos])
  have hd : Real.sin (a n) ≤ Real.sin (3 * a n) := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsin) hc
    nlinarith
  rw [← edge_sin hn]
  exact mul_le_mul_of_nonneg_left hd (R_pos hn).le

private lemma edge_vertices {n : ℕ} (hn : 4 ≤ n) :
    v n 0 = point (a n) (edgeX n) (-(1/2)) ∧ v n 1 = point (a n) (edgeX n) (1/2) ∧
    v n (-1) = point (a n) (edgeL n) (-edgeY n) ∧ v n 2 = point (a n) (edgeL n) (edgeY n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v_as_point n (a n), show 2 * a n * ((0 : ℤ) : ℝ) - a n = - a n by push_cast; ring]
    simp [edgeX, Real.sin_neg, edge_sin hn]
  · rw [v_as_point n (a n), show 2 * a n * ((1 : ℤ) : ℝ) - a n = a n by push_cast; ring]
    rw [edge_sin hn, edgeX]
  · rw [v_as_point n (a n), show 2 * a n * ((-1 : ℤ) : ℝ) - a n = -(3 * a n) by push_cast; ring]
    simp [edgeL, edgeY, Real.sin_neg]
  · rw [v_as_point n (a n), show 2 * a n * ((2 : ℤ) : ℝ) - a n = 3 * a n by push_cast; ring]
    rfl

private lemma edgeBox_interior {n : ℕ} (hn : 4 ≤ n) : edgeBox n ⊆ interior (hull n) := by
  have hopen : IsOpen (edgeBox n) := by
    change IsOpen ((Complex.measurableEquivRealProd ∘ coordIso (a n)) ⁻¹'
      (Ioo (edgeX n - edgeWidth n) (edgeX n) ×ˢ Ioo (-(1/4 : ℝ)) (1/4)))
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage
      ((Complex.continuous_re.prodMk Complex.continuous_im).comp (coordIso _).continuous)
  apply interior_maximal _ hopen
  intro z hz
  change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _ at hz
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hgap := edge_gap hn
  have hw : edgeWidth n < 4 / (n : ℝ) := by
    unfold edgeWidth
    rw [div_mul_eq_div_div]
    apply div_lt_div_of_pos_right (by norm_num) hnR
  have hpos : 0 < 4 / (n : ℝ) := by positivity
  have hl : edgeL n < edgeX n := by linarith
  have hy := edgeY_ge hn
  obtain ⟨hv0, hv1, hvL, hvR⟩ := edge_vertices hn
  nth_rw 1 [← point_coords (a n) z]
  apply mem_convex_rect (convex_convexHull ℝ _) (hvL ▸ v_mem_hull hn (-1))
    (hvR ▸ v_mem_hull hn 2) (hv0 ▸ v_mem_hull hn 0) (hv1 ▸ v_mem_hull hn 1)
    (by linarith) (by norm_num) hl
  · exact ⟨by linarith [hz.1.1], hz.1.2.le⟩
  · exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

private lemma edge_far {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : 2 ≤ i.val) :
    proj (a n) (vertex n i) ≤ edgeL n := by
  have ha := a_pos hn
  have hb := a_le hn
  have hi' : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hit : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hna : 2 * a n * n = 2 * Real.pi := by
    unfold a
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  set t := 2 * a n * (i.val : ℝ) - a n
  have h1 : 3 * a n ≤ t := by dsimp [t]; nlinarith
  have h2 : t ≤ 2 * Real.pi - 3 * a n := by dsimp [t]; nlinarith
  rw [← v_nat, v, proj_polar]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (R_pos hn).le
  change Real.cos t ≤ Real.cos (3 * a n)
  by_cases ht : t ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ht h1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

private lemma edge_side {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.val < 2) :
    proj (a n) (vertex n i) = edgeX n ∧ |(coord (a n) (vertex n i)).im| = 1/2 := by
  have he := edge_vertices hn
  rw [← v_nat]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · simp [h, he.1, proj, point_re, point_im]
  · simp [h, he.2.1, proj, point_re, point_im]

private lemma edge_slope {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : 2 ≤ i.val)
    {Y : ℝ} (hY : |Y| = 1/2) :
    |(coord (a n) (vertex n i)).im - Y| ≤ (n : ℝ) * (edgeX n - proj (a n) (vertex n i)) := by
  have hp := R_pos hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let d := edgeX n - proj (a n) (vertex n i)
  let y := (coord (a n) (vertex n i)).im
  have hd : 4 / (n : ℝ) ≤ d := by dsimp [d]; linarith [edge_far hn i hi, edge_gap hn]
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hW : edgeX n ≤ R n := mul_le_of_le_one_right hp.le (Real.cos_le_one _)
  have hWs : edgeX n ^ 2 + (1/2 : ℝ)^2 = R n ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq (a n)
    have hsin := congrArg (fun u : ℝ => u ^ 2) (edge_sin hn)
    unfold edgeX
    nlinarith [congrArg (fun u : ℝ => R n ^ 2 * u) hs]
  have hnorm : ‖coord (a n) (vertex n i)‖ = R n := by
    rw [coord_norm, ← v_nat, v, norm_mul, norm_rot, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp]
  have hysq : (edgeX n - d)^2 + y^2 = R n ^ 2 := by
    simp only [d, y, sub_sub_cancel]
    change (coord (a n) (vertex n i)).re ^ 2 + _ = _
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]
    ring
  have habs : |y| ≤ (1/2 : ℝ) + 2 * R n * d := by
    have hrd : 0 ≤ R n * d := mul_nonneg hp.le hd'.le
    have hs : y^2 ≤ ((1/2 : ℝ) + 2 * R n * d)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hW) hd'.le, sq_nonneg d,
        sq_nonneg (R n * d)]
    have hnon : 0 ≤ (1/2 : ℝ) + 2 * R n * d := by nlinarith
    rwa [sq_le_sq, abs_of_nonneg hnon] at hs
  have hRn := (R_bounds hn).2
  have hnd := (div_le_iff₀ hnR).1 hd
  have hsum : (1/2 : ℝ) + 2 * R n * d + 1/2 ≤ n * d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hRn) hd'.le]
  change |y - Y| ≤ n * d
  calc
    |y - Y| ≤ |y| + |Y| := by simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le y 0 Y
    _ ≤ n * d := by rw [hY]; linarith

private lemma edgeBox_in_cut {n : ℕ} (hn : 4 ≤ n) : edgeBox n ⊆ cutRegion n := by
  intro z hz
  refine ⟨edgeBox_interior hn hz, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro i j hmem
  obtain ⟨b, c, hb, hc, hbc, hrep⟩ := hmem
  change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _ at hz
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwidth : edgeWidth n * n = 1/16 := by unfold edgeWidth; field_simp
  have hgap := edge_gap hn
  have hsmall : (edgeX n - proj (a n) z) * n < 1 / 16 := by
    rw [← hwidth]
    exact mul_lt_mul_of_pos_right (by change edgeX n - (coord (a n) z).re < _; linarith [hz.1.1]) hnR
  have hstrict : proj (a n) z < edgeX n := hz.1.2
  have hX := congrArg (proj (a n)) hrep
  rw [proj_combo] at hX
  have hmix (p q : Fin n) (hp : p.val < 2) (hq : 2 ≤ q.val)
      (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1)
      (he : b • vertex n p + c • vertex n q = z) : False := by
    obtain ⟨hpX, hpY⟩ := edge_side hn p hp
    have hx := congrArg (proj (a n)) he
    rw [proj_combo, hpX] at hx
    have hdrop : c * (edgeX n - proj (a n) (vertex n q)) = edgeX n - proj (a n) z := by
      nlinarith [congrArg (fun w : ℝ => w * edgeX n) hbc]
    let Y := (coord (a n) (vertex n p)).im
    let V := (coord (a n) (vertex n q)).im
    have hy := congrArg (fun w : ℂ => (coordIso (a n) w).im) he
    rw [(coordIso (a n)).map_add, (coordIso (a n)).map_smul, (coordIso (a n)).map_smul] at hy
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.add_im] at hy
    change b * Y + c * V = (coord (a n) z).im at hy
    have hdY : (coord (a n) z).im - Y = c * (V - Y) := by
      nlinarith [congrArg (fun w : ℝ => w * Y) hbc]
    have hs := mul_le_mul_of_nonneg_left (edge_slope hn q hq hpY) hc
    change c * |V - Y| ≤ c * (n * (edgeX n - proj (a n) (vertex n q))) at hs
    rw [← abs_of_nonneg hc, ← abs_mul, ← hdY] at hs
    rw [abs_of_nonneg hc] at hs
    rw [show c * (n * (edgeX n - proj (a n) (vertex n q))) =
        (c * (edgeX n - proj (a n) (vertex n q))) * n by ring, hdrop] at hs
    have hy0 : |(coord (a n) z).im| < 1/4 := abs_lt.mpr hz.2
    have htriangle := abs_sub_le Y (coord (a n) z).im (0 : ℝ)
    rw [sub_zero, sub_zero, abs_sub_comm Y] at htriangle
    change |Y| = 1/2 at hpY
    linarith
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · rw [(edge_side hn i hi).1, (edge_side hn j hj).1, ← add_mul, hbc, one_mul] at hX
    linarith
  · exact hmix i j hi (by omega) b c hb hc hbc hrep
  · exact hmix j i hj (by omega) c b hc hb (by linarith) (by simpa [add_comm] using hrep)
  · have hh := add_le_add (mul_le_mul_of_nonneg_left (edge_far hn i (by omega)) hb)
      (mul_le_mul_of_nonneg_left (edge_far hn j (by omega)) hc)
    rw [hX, ← add_mul, hbc, one_mul] at hh
    have h := mul_le_mul_of_nonneg_right (show 4 / (n : ℝ) ≤ edgeX n - proj (a n) z by linarith) hnR.le
    rw [div_mul_cancel₀ _ hnR.ne'] at h
    linarith

private lemma edge_lower {n : ℕ} (hn : 4 ≤ n) :
    ∃ A ∈ nonCentreCellAreas n, (1/32 : ℝ) ≤ (n : ℝ) * A := by
  let x := point (a n) (edgeX n - edgeWidth n / 2) 0
  have hwidth : 0 < edgeWidth n := by unfold edgeWidth; positivity
  have hx : x ∈ edgeBox n := by
    simp only [x, edgeBox, mem_ofPred_eq, point_re, point_im, mem_Ioo]
    refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  have hxc := edgeBox_in_cut hn hx
  have hpre : IsPreconnected (edgeBox n) := by
    have hconv : Convex ℝ (edgeBox n) := by
      intro z hz w hw b c hb hc hbc
      change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _ at hz hw ⊢
      change (coordIso (a n) (b • z + c • w)).re ∈ _ ∧
        (coordIso (a n) (b • z + c • w)).im ∈ _
      rw [(coordIso (a n)).map_add, (coordIso (a n)).map_smul, (coordIso (a n)).map_smul]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]
      exact ⟨(convex_Ioo _ _) hz.1 hw.1 hb hc hbc, (convex_Ioo _ _) hz.2 hw.2 hb hc hbc⟩
    exact hconv.isPreconnected
  have hsubset := hpre.subset_connectedComponentIn hx (edgeBox_in_cut hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hside : proj (a n * ((0 : ℝ) + 2)) x > R n * Real.cos (a n * (2 - (0 : ℝ))) := by
    rw [show a n * ((0 : ℝ) + 2) = a n + a n by ring,
      show a n * (2 - (0 : ℝ)) = 2 * a n by ring, proj_eq_coords]
    simp only [x, point_re, point_im, mul_zero, add_zero]
    have hd : Real.cos (a n) * edgeX n - R n * Real.cos (2 * a n) = Real.sin (a n) / 2 := by
      rw [edgeX, Real.cos_two_mul]
      nlinarith [congrArg (fun w : ℝ => w * R n) (Real.sin_sq_add_cos_sq (a n)),
        congrArg (fun w : ℝ => w * Real.sin (a n)) (edge_sin hn)]
    have hb := (sin_a_bounds hn).1
    have hc := Real.cos_le_one (a n)
    have hw : edgeWidth n ≤ 1 / (n : ℝ) := by
      unfold edgeWidth
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by norm_num) hnR.le
    have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnR
    simp only [div_eq_mul_inv, one_mul] at hb hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwidth.le]
  have h0 : (0 : ℂ) ∉ cell n x := by
    intro h0
    have h := (cell_sign hn hxc h0 0 2).1
    have hneq := (mem_cut_iff hn |>.1 (connectedComponentIn_subset _ _ h0)).2 0 2
    have hc : 0 ≤ R n * Real.cos (2 * a n) := mul_nonneg (R_pos hn).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [a_pos hn, Real.pi_pos], by linarith [a_le hn]⟩)
    simp only [Int.cast_zero, Int.cast_ofNat, zero_add, sub_zero, proj_zero, mul_comm (a n) 2] at h hneq hside
    exact (h (lt_of_le_of_ne hc hneq)).not_gt hside
  refine ⟨(volume (cell n x)).toReal, ⟨x, hxc, h0, rfl⟩, ?_⟩
  have hv : volume (edgeBox n) = ENNReal.ofReal (edgeWidth n) * ENNReal.ofReal (1/2) := by
    rw [edgeBox, coord_volume _ measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      show edgeX n - (edgeX n - edgeWidth n) = edgeWidth n by ring,
      show (1/4 : ℝ) - -(1/4) = 1/2 by norm_num]
  have hle := ENNReal.toReal_mono (cell_finite_volume hn x).ne (measure_mono hsubset)
  rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hwidth.le,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)] at hle
  have hvalue : (n : ℝ) * (edgeWidth n * (1/2)) = 1/32 := by unfold edgeWidth; field_simp; norm_num
  rw [← hvalue]
  exact mul_le_mul_of_nonneg_left hle hnR.le

private lemma adjacent_sign (g : ℕ → ℝ) (M : ℕ) (hne : ∀ m ≤ M, g m ≠ 0)
    (h : g 0 * g M < 0) : ∃ m < M, g m * g (m + 1) < 0 := by
  induction M with
  | zero => nlinarith [sq_nonneg (g 0)]
  | succ M ih =>
    by_cases h' : g 0 * g M < 0
    · obtain ⟨m, hm, hs⟩ := ih (fun m hm => hne m (by omega)) h'
      exact ⟨m, by omega, hs⟩
    · refine ⟨M, by omega, ?_⟩
      rcases lt_or_gt_of_ne (hne 0 (by omega)) with h0 | h0 <;>
        rcases lt_or_gt_of_ne (hne M (by omega)) with hp | hp <;>
        rcases lt_or_gt_of_ne (hne (M + 1) (by omega)) with hm | hm <;>
        first | exact mul_neg_of_neg_of_pos hp hm | exact mul_neg_of_pos_of_neg hp hm |
          nlinarith [mul_pos_of_neg_of_neg h0 hm] | nlinarith [mul_pos h0 hm] |
          exact False.elim (h' (mul_neg_of_neg_of_pos h0 hp)) |
          exact False.elim (h' (mul_neg_of_pos_of_neg h0 hp))

/-- A graph has lattice points within a distance E below and above it over the interval. -/
private def bracket (F : ℝ → ℝ) (L N E : ℝ) : Prop :=
  (∃ k j : ℤ, (k : ℝ) ∈ Icc L (L + N) ∧ 0 < F k - j ∧ F k - j ≤ E) ∧
  (∃ k j : ℤ, (k : ℝ) ∈ Icc L (L + N) ∧ 0 < (j : ℝ) - F k ∧ (j : ℝ) - F k ≤ E)

private lemma progression_bracket (F : ℝ → ℝ) (L N E : ℝ)
    (hfree : ∀ k j : ℤ, F k ≠ j) (k₀ j₀ q p : ℤ) (M : ℕ)
    (hmem : ∀ m : ℕ, m ≤ M → ((k₀ + q * (m : ℤ) : ℤ) : ℝ) ∈ Icc L (L + N))
    (hbr : (F k₀ - j₀) * (F ((k₀ + q * (M : ℤ) : ℤ) : ℝ) - (j₀ + p * (M : ℤ) : ℤ)) < 0)
    (hstep : ∀ m : ℕ, m < M →
      |(F ((k₀ + q * (m + 1 : ℤ) : ℤ) : ℝ) - F ((k₀ + q * (m : ℤ) : ℤ) : ℝ)) - p| ≤ E) :
    bracket F L N E := by
  let k (m : ℕ) := k₀ + q * (m : ℤ)
  let j (m : ℕ) := j₀ + p * (m : ℤ)
  let g (m : ℕ) := F (k m) - j m
  have hh : g 0 * g M < 0 := by simpa [g, k, j] using hbr
  obtain ⟨m, hm, hs⟩ := adjacent_sign g M
    (fun m _ => sub_ne_zero.mpr (hfree (k m) (j m))) hh
  have hdiff : |g (m + 1) - g m| ≤ E := by
    have H := hstep m hm
    simp only [g, k, j, Int.natCast_succ]
    push_cast at H ⊢
    convert H using 2
    ring
  have h₁ := hmem m hm.le
  have h₂ := hmem (m + 1) (by omega)
  rcases (mul_neg_iff.mp hs) with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · have H := (abs_le.mp hdiff).1
    exact ⟨⟨k m, j m, h₁, hpos, by change g m ≤ E; linarith⟩,
      ⟨k (m + 1), j (m + 1), h₂, by rw [← neg_sub]; change 0 < -g (m + 1); linarith,
        by rw [← neg_sub]; change -g (m + 1) ≤ E; linarith⟩⟩
  · have H := (abs_le.mp hdiff).2
    exact ⟨⟨k (m + 1), j (m + 1), h₂, hpos, by change g (m + 1) ≤ E; linarith⟩,
      ⟨k m, j m, h₁, by rw [← neg_sub]; change 0 < -g m; linarith,
        by rw [← neg_sub]; change -g m ≤ E; linarith⟩⟩

private lemma slope_bounds {F D : ℝ → ℝ} {l u m M : ℝ}
    (hlu' : l ≤ u) (hD : ∀ x ∈ Icc l u, HasDerivAt F (D x) x)
    (hb : ∀ x ∈ Icc l u, m ≤ D x ∧ D x ≤ M) :
    m * (u - l) ≤ F u - F l ∧ F u - F l ≤ M * (u - l) := by
  by_cases hlu : l < u
  · have hcont : ContinuousOn F (Icc l u) :=
      fun x hx => (hD x hx).continuousAt.continuousWithinAt
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F D hlu hcont
      (fun x hx => hD x (Ioo_subset_Icc_self hx))
    have hb' := hb c (Ioo_subset_Icc_self hc)
    rw [he, le_div_iff₀ (sub_pos.mpr hlu), div_le_iff₀ (sub_pos.mpr hlu)] at hb'
    exact hb'
  · have he : l = u := le_antisymm hlu' (le_of_not_gt hlu)
    simp [he]

private lemma slope_between {F D : ℝ → ℝ} {L U l u m M : ℝ}
    (hD : ∀ x ∈ Icc L U, HasDerivAt F (D x) x)
    (hb : ∀ x ∈ Icc l u, m ≤ D x ∧ D x ≤ M)
    (hL : L ≤ l) (hU : u ≤ U) (hlu : l ≤ u) :
    m * (u - l) ≤ F u - F l ∧ F u - F l ≤ M * (u - l) := by
  exact slope_bounds hlu (fun x hx => hD x ⟨hL.trans hx.1, hx.2.trans hU⟩) hb

private lemma ceil_progression {x : ℝ} (k q : ℤ) (hq : 0 < q) (hk : (k : ℝ) ≤ x) :
    ∃ m : ℕ, x ≤ ((k + q * (m : ℤ) : ℤ) : ℝ) ∧ ((k + q * (m : ℤ) : ℤ) : ℝ) < x + q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let z := ⌈(x - k) / q⌉
  have hz : 0 ≤ z := Int.ceil_nonneg (div_nonneg (sub_nonneg.mpr hk) hq'.le)
  refine ⟨z.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hz]
  push_cast
  have h1 := (div_le_iff₀ hq').mp (Int.le_ceil ((x - k) / q))
  have h2 := (lt_div_iff₀ hq').mp (show (z : ℝ) - 1 < (x - k) / q by
    have h := Int.ceil_lt_add_one ((x - k) / q)
    change (z : ℝ) < _ at h
    linarith)
  constructor <;> linarith

private lemma modular_start (r : ℚ) (m : ℤ) (x : ℝ) :
    ∃ k j : ℤ, x ≤ (k : ℝ) ∧ (k : ℝ) < x + r.den ∧
      (j : ℝ) - (r : ℝ) * k = m / (r.den : ℝ) := by
  let p := r.num
  let q : ℤ := r.den
  have hq : 0 < q := by
    change (0 : ℤ) < (r.den : ℤ)
    exact_mod_cast r.den_pos
  have hg : Int.gcd p q = 1 := by rw [Int.gcd_def]; exact r.reduced
  have hb := Int.gcd_eq_gcd_ab p q
  rw [hg] at hb
  norm_num at hb
  let k₀ := ⌈x⌉
  let w := -m * Int.gcdA p q - k₀
  let k := k₀ + w % q
  let j := m * Int.gcdB p q - p * (w / q)
  have he : q * j - p * k = m := by
    dsimp [j, k]
    have hm := congrArg (fun z : ℤ => m * z) hb
    have hw := congrArg (fun z : ℤ => p * z) (Int.emod_add_mul_ediv w q)
    dsimp only [w] at hw
    linarith only [hm, hw]
  refine ⟨k, j, ?_, ?_, ?_⟩
  · have h₁ : (k₀ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show k₀ ≤ k from le_add_of_nonneg_right (Int.emod_nonneg _ hq.ne'))
    exact (Int.le_ceil x).trans h₁
  · have hw : w % q ≤ q - 1 := by have := Int.emod_lt_of_pos w hq; omega
    have hw' : ((w % q : ℤ) : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast hw
    have hk := Int.ceil_lt_add_one x
    change (k₀ : ℝ) < _ at hk
    dsimp only [k]
    push_cast
    change _ < x + (q : ℝ)
    linarith
  · have hq' : (r.den : ℝ) ≠ 0 := by positivity
    rw [Rat.cast_def]
    have he' : (r.den : ℝ) * j - (r.num : ℝ) * k = m := by exact_mod_cast he
    field_simp
    linarith

private lemma small_lattice {F D : ℝ → ℝ} {L N t : ℝ}
    (hN : 4 ≤ N) (ht : 0 < t) (hsize : 4096 ≤ t * N)
    (hD : ∀ x ∈ Icc L (L + N), HasDerivAt F (D x) x)
    (hfree : ∀ k j : ℤ, F k ≠ j)
    (e : ℤ) (he : (∀ x ∈ Icc L (L + N), t/4 ≤ D x - e ∧ D x - e ≤ 32*t) ∨
      (∀ x ∈ Icc L (L + N), -(32*t) ≤ D x - e ∧ D x - e ≤ -(t/4))) :
    bracket F L N (32*t) := by
  let k := ⌈L⌉
  let G (x : ℝ) := F x - e*x
  let G' (x : ℝ) := D x - e
  have hG (x) (hx : x ∈ Icc L (L+N)) : HasDerivAt G (G' x) x := by
    simpa [G, G', Pi.sub_def] using (hD x hx).sub ((hasDerivAt_id x).const_mul (e : ℝ))
  have hk₁ : L ≤ (k : ℝ) := Int.le_ceil L
  have hk₂ : (k : ℝ) < L + 1 := Int.ceil_lt_add_one L
  obtain ⟨M, hm₁, hm₂⟩ := ceil_progression (x := L + N - 1) k 1 (by norm_num) (by linarith)
  push_cast at hm₁ hm₂
  simp only [one_mul] at hm₁ hm₂
  have hmem (m : ℕ) (hm : m ≤ M) : ((k + 1 * (m : ℤ) : ℤ) : ℝ) ∈ Icc L (L + N) := by
    have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    constructor <;> push_cast <;> linarith
  have hM : (0 : ℝ) ≤ M := by positivity
  have hbig : 2 < t/4 * (M : ℝ) := by
    have hh : N/2 ≤ (M : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]
  have hstep : ∀ m : ℕ, m < M →
      |(F ((k + 1 * (m + 1 : ℤ) : ℤ) : ℝ) - F ((k + 1 * (m : ℤ) : ℤ) : ℝ)) - e| ≤ 32*t := by
    intro m hm
    have h1 := hmem m hm.le
    have h2 := hmem (m+1) (by omega)
    simp only [Int.natCast_succ] at h2
    push_cast at h1 h2 ⊢
    simp only [one_mul] at h1 h2 ⊢
    have hs := slope_between hG (m := -(32*t)) (M := 32*t)
      (fun x hx => by
        have hmem' : x ∈ Icc L (L+N) := ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩
        rcases he with h | h
        · exact ⟨by linarith [(h x hmem').1], (h x hmem').2⟩
        · exact ⟨(h x hmem').1, by linarith [(h x hmem').2]⟩)
      h1.1 h2.2 (by linarith)
    dsimp [G] at hs
    apply abs_le.mpr
    constructor <;> nlinarith [hs.1, hs.2]
  have h0 := hmem 0 (by omega)
  have hEnd := hmem M le_rfl
  push_cast at h0 hEnd
  simp only [add_zero, one_mul] at h0 hEnd
  rcases he with hp | hm
  · have hs := (slope_between hG (fun x hx => hp x ⟨h0.1.trans hx.1, hx.2.trans hEnd.2⟩)
      h0.1 hEnd.2 (show (k : ℝ) ≤ (k : ℝ) + M by linarith)).1
    have hdiff : 2 < G ((k : ℝ) + M) - G k := by nlinarith
    let j := ⌊G k⌋ + 1
    have h1 : G k < (j : ℝ) := by exact_mod_cast Int.lt_floor_add_one (G k)
    have h2 : (j : ℝ) ≤ G k + 1 := by dsimp only [j]; push_cast; linarith [Int.floor_le (G k)]
    apply progression_bracket F L N (32*t) hfree k (j+e*k) 1 e M hmem _ hstep
    push_cast
    simp only [one_mul]
    apply mul_neg_of_neg_of_pos
    · dsimp [G] at h1
      linarith
    · dsimp [G] at hdiff h2
      linarith
  · have hs := (slope_between hG (fun x hx => hm x ⟨h0.1.trans hx.1, hx.2.trans hEnd.2⟩)
      h0.1 hEnd.2 (show (k : ℝ) ≤ (k : ℝ) + M by linarith)).2
    have hdiff : 2 < G k - G ((k : ℝ) + M) := by nlinarith
    let j := ⌈G k⌉ - 1
    have h1 : (j : ℝ) < G k := by dsimp only [j]; push_cast; linarith [Int.ceil_lt_add_one (G k)]
    have h2 : G k - 1 ≤ (j : ℝ) := by dsimp only [j]; push_cast; linarith [Int.le_ceil (G k)]
    apply progression_bracket F L N (32*t) hfree k (j+e*k) 1 e M hmem _ hstep
    push_cast
    simp only [one_mul]
    apply mul_neg_of_pos_of_neg
    · dsimp [G] at h1
      linarith
    · dsimp [G] at hdiff h2
      linarith

-- Choose a rational slope in the range of the derivative. Along a lattice progression
-- of this slope, the graph crosses a lattice level near the point of tangency.
set_option maxHeartbeats 1000000 in
private lemma large_lattice {F D : ℝ → ℝ} {L N t : ℝ}
    (hN : 0 < N) (ht : 0 < t) (ht1 : t ≤ 1) (hsize : 4096 ≤ t * N)
    (htN : 1 ≤ t * Real.sqrt N)
    (hD : ∀ x ∈ Icc L (L + N), HasDerivAt F (D x) x)
    (hDD : ∀ x ∈ Icc L (L + N), ∃ d : ℝ,
      HasDerivAt D d x ∧ t / (4*N) ≤ d ∧ d ≤ 32*t/N)
    (hfree : ∀ k j : ℤ, F k ≠ j) :
    bracket F L N (100000 / Real.sqrt N) := by
  let B := L + N/2
  obtain ⟨DD, hDD⟩ := Classical.skolem.mp (show ∀ x : ℝ, ∃ d : ℝ,
      x ∈ Icc L (L+N) → HasDerivAt D d x ∧ t/(4*N) ≤ d ∧ d ≤ 32*t/N by
    intro x
    by_cases hx : x ∈ Icc L (L+N)
    · obtain ⟨d, hd⟩ := hDD x hx
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hx h).elim⟩)
  have HD (x) (hx : x ∈ Icc L (L+N)) := (hDD x hx).1
  have H (l u : ℝ) (hl : L ≤ l) (hu : u ≤ L+N) (hlu : l ≤ u) :
      t/(4*N)*(u-l) ≤ D u - D l ∧ D u - D l ≤ 32*t/N*(u-l) :=
    slope_between HD (fun x hx => (hDD x ⟨hl.trans hx.1, hx.2.trans hu⟩).2) hl hu hlu
  have hB : L ≤ B := by dsimp [B]; linarith
  have hB' : B ≤ L+N := by dsimp [B]; linarith
  have hinc : t/8 ≤ D B - D L := by
    have hh := (H L B le_rfl hB' hB).1
    rw [show t/(4*N)*(B-L) = t/8 by dsimp [B]; field_simp; ring] at hh
    exact hh
  let Q : ℤ := ⌈32/t⌉
  have hQ : 32/t ≤ (Q : ℝ) := Int.le_ceil _
  have hQ' : (Q : ℝ) ≤ 33/t := by
    have h := (Int.ceil_lt_add_one (32/t)).le
    change (Q : ℝ) ≤ _ at h
    have h1 := (div_le_div_iff_of_pos_right ht).2 ht1
    rw [div_self ht.ne'] at h1
    rw [show (33:ℝ)/t = 32/t + 1/t by ring]
    linarith
  have hQp : 0 < (Q : ℝ) := lt_of_lt_of_le (by positivity) hQ
  let P : ℤ := ⌊(Q : ℝ)* D L⌋ + 1
  let r : ℚ := Rat.divInt P Q
  have hr : (r : ℝ) = (P : ℝ) / Q := Rat.cast_divInt P Q
  have hr₁ : D L < (r : ℝ) := by
    rw [hr, lt_div_iff₀ hQp, mul_comm]
    simp [P, Int.lt_floor_add_one]
  have hr₂ : (r : ℝ) ≤ D B := by
    have h := Int.floor_le ((Q : ℝ)*D L)
    have hP : (P : ℝ) ≤ Q * D L + 1 := by dsimp only [P]; push_cast; linarith
    have hQt : 32 ≤ (Q : ℝ)*t := by
      have hh := (div_le_iff₀ ht).1 hQ
      linarith
    have hh := mul_le_mul_of_nonneg_right hinc hQp.le
    rw [hr, div_le_iff₀ hQp]
    nlinarith
  obtain ⟨x₀, hx, hrx⟩ := intermediate_value_Icc hB
    (fun x hx => (HD x ⟨hx.1, hx.2.trans hB'⟩).continuousAt.continuousWithinAt)
    (show (r : ℝ) ∈ Icc (D L) (D B) from ⟨hr₁.le, hr₂⟩)
  let q : ℤ := r.den
  let p : ℤ := r.num
  have hq : 0 < q := by
    change (0 : ℤ) < (r.den : ℤ)
    exact_mod_cast r.den_pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqQ : (q : ℝ) ≤ Q := by
    exact_mod_cast Int.le_of_dvd (show 0 < Q by exact_mod_cast hQp) (Rat.den_dvd P Q)
  have hqt : (q : ℝ)*t ≤ 33 := by
    have hh := (le_div_iff₀ ht).1 (hqQ.trans hQ')
    linarith
  have hrt : (r : ℝ)*(q : ℝ) = p := by
    simp [q, p, Rat.cast_def, div_mul_cancel₀ _ (show (r.den : ℝ) ≠ 0 by positivity)]
  let G (x : ℝ) := F x - (r : ℝ) * x
  let G' (x : ℝ) := D x - (r : ℝ)
  have hG (x) (hx : x ∈ Icc L (L+N)) : HasDerivAt G (G' x) x := by
    simpa [G, G', Pi.sub_def] using (hD x hx).sub ((hasDerivAt_id x).const_mul (r : ℝ))
  have hg (x : ℝ) (hl : x₀ ≤ x) (hu : x ≤ L+N) :
      t/(4*N)*(x-x₀) ≤ G' x ∧ G' x ≤ 32*t/N*(x-x₀) := by
    simpa only [G', hrx] using H x₀ x hx.1 hu hl
  have hgmono (x y : ℝ) (h₁ : x₀ ≤ x) (h₂ : x ≤ y) (h₃ : y ≤ L+N) : G x ≤ G y := by
    have hh := (slope_between hG (m := 0) (M := 32*t) (fun u hu => by
      obtain ⟨hl, hh⟩ := hg u (h₁.trans hu.1) (hu.2.trans h₃)
      refine ⟨(mul_nonneg (by positivity) (sub_nonneg.mpr (h₁.trans hu.1))).trans hl, ?_⟩
      have ht' : 0 ≤ 32*t/N := by positivity
      have hd : u-x₀ ≤ N := by linarith [hu.2, hx.1]
      calc
        G' u ≤ 32*t/N*(u-x₀) := hh
        _ ≤ 32*t/N*N := mul_le_mul_of_nonneg_left hd ht'
        _ = 32*t := div_mul_cancel₀ _ hN.ne') (hx.1.trans h₁) h₃ h₂).1
    linarith
  let s : ℝ := 8 * Real.sqrt (N / ((q : ℝ)*t))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 64*N/((q : ℝ)*t) := by
    unfold s
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hqN : 2*(q : ℝ) ≤ N/4 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h ht
    nlinarith only [hh, hqt, hsize]
  have hsN : s ≤ N/4 := by
    have hh : s^2 ≤ (N/4)^2 := by
      rw [hs2, div_le_iff₀ (mul_pos hq' ht)]
      have hN0 : 0 ≤ N^2 := sq_nonneg N
      have hbig := mul_le_mul_of_nonneg_right hsize hN.le
      have hq0 := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ t*N^2 by positivity)
      nlinarith only [hbig, hq0, hN0, hN]
    have hh' := (sq_le_sq.mp hh)
    rwa [abs_of_pos hs, abs_of_nonneg (by positivity)] at hh'
  have hend : x₀ + 2*q+s ≤ L+N := by dsimp [B] at hx; linarith [hx.2]
  let b := x₀+(q : ℝ)
  have hb : x₀ ≤ b := by dsimp [b]; linarith
  let m := ⌊(q : ℝ) * G b⌋ + 1
  have hm₁ : G b < (m : ℝ)/q := by
    rw [lt_div_iff₀ hq', mul_comm]
    simp [m, Int.lt_floor_add_one]
  have hm₂ : (m : ℝ)/q ≤ G b + 1/q := by
    rw [div_le_iff₀ hq', add_mul, div_mul_cancel₀ _ hq'.ne', mul_comm (G b)]
    have h := Int.floor_le ((q : ℝ) * G b)
    simpa [m] using add_le_add_right h (1:ℝ)
  obtain ⟨k₀, j₀, hk₁, hk₂, hj⟩ := modular_start r m x₀
  change (k₀ : ℝ) < b at hk₂
  change (j₀ : ℝ) - (r : ℝ)*k₀ = (m : ℝ)/q at hj
  obtain ⟨M, hM₁, hM₂⟩ := ceil_progression (x := b+s) k₀ q hq (by linarith)
  have hmem (i : ℕ) (hi : i ≤ M) :
      ((k₀+q*(i : ℤ) : ℤ) : ℝ) ∈ Icc x₀ (x₀+2*q+s) := by
    have hle : (i : ℝ) ≤ M := by exact_mod_cast hi
    have hm : 0 ≤ (i : ℝ) := by positivity
    push_cast at hM₂ ⊢
    exact ⟨by nlinarith [mul_nonneg hq'.le hm],
      by dsimp [b] at hM₂; nlinarith [mul_le_mul_of_nonneg_left hle hq'.le]⟩
  have hlo : G k₀ < (m : ℝ)/q :=
    (hgmono _ _ hk₁ hk₂.le (by dsimp [b]; linarith)).trans_lt hm₁
  have hbs : b+s ≤ L+N := by dsimp [b]; linarith
  have hmid : b ≤ b+s/2 := by linarith
  have hmid' : b+s/2 ≤ b+s := by linarith
  have hval : G b + 1/q < G (b+s) := by
    have hmono := hgmono b (b+s/2) hb hmid (hmid'.trans hbs)
    have hsl := (slope_between hG (m := t/(4*N)*(s/2)) (M := 32*t) (fun x hx' => by
      have hh := hg x (hb.trans (hmid.trans hx'.1)) (hx'.2.trans hbs)
      have hd : s/2 ≤ x-x₀ := by linarith [hx'.1]
      have hdt : x-x₀ ≤ N := by linarith [hx.1, hx'.2]
      refine ⟨(mul_le_mul_of_nonneg_left hd (by positivity)).trans hh.1, hh.2.trans ?_⟩
      calc
        32*t/N*(x-x₀) ≤ 32*t/N*N := mul_le_mul_of_nonneg_left hdt (by positivity)
        _ = 32*t := div_mul_cancel₀ _ hN.ne')
      (by linarith [hx.1]) hbs hmid').1
    rw [show t/(4*N)*(s/2)*(b+s-(b+s/2)) = (4:ℝ)/q by
      calc
        _ = (t/(16*N))*s^2 := by ring
        _ = _ := by rw [hs2]; field_simp; ring] at hsl
    have hpos : 0 < (1:ℝ)/q := by positivity
    simp only [div_eq_mul_inv, one_mul] at hpos ⊢ hsl hmono
    linarith
  have hhi : (m : ℝ)/q < G ((k₀+q*(M : ℤ) : ℤ) : ℝ) := calc
    _ ≤ G b + 1/q := hm₂
    _ < G (b+s) := hval
    _ ≤ _ := hgmono _ _ (by linarith) hM₁ ((hmem M le_rfl).2.trans hend)
  have hsqrt := Real.sqrt_pos.mpr hN
  have hsqrt2 := Real.sq_sqrt hN.le
  have hqsqrt : (q : ℝ) ≤ 33*Real.sqrt N := by
    have h := mul_le_mul_of_nonneg_left htN hq'.le
    have h' := mul_le_mul_of_nonneg_right hqt hsqrt.le
    nlinarith only [h, h']
  have hssqrt : (q : ℝ)*t*s ≤ 48*Real.sqrt N := by
    have hh : ((q : ℝ)*t*s)^2 ≤ (48*Real.sqrt N)^2 := by
      rw [show ((q : ℝ)*t*s)^2 = ((q : ℝ)*t)^2*s^2 by ring, hs2,
        show (48*Real.sqrt N)^2 = 48^2*N by rw [mul_pow, hsqrt2]]
      have he : ((q : ℝ)*t)^2 * (64*N/((q : ℝ)*t)) = 64*N*((q : ℝ)*t) := by
        field_simp
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left hqt hN.le, hN]
    have hh' := sq_le_sq.mp hh
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hh'
  have hstep : ∀ i : ℕ, i < M →
      |(F ((k₀+q*(i+1 : ℤ) : ℤ) : ℝ) - F ((k₀+q*(i : ℤ) : ℤ) : ℝ)) - p| ≤
        100000/Real.sqrt N := by
    intro i hi
    let x : ℝ := (k₀+q*(i : ℤ) : ℤ)
    let y : ℝ := (k₀+q*(i+1 : ℤ) : ℤ)
    have hxy : y = x+q := by dsimp [x,y]; push_cast; ring
    have hx' : x ∈ Icc x₀ (x₀+2*q+s) := hmem i hi.le
    have hy' : y ∈ Icc x₀ (x₀+2*q+s) := by simpa [y] using hmem (i+1) (by omega)
    have hl : x ≤ y := by rw [hxy]; linarith
    have hh := slope_between hG (m := 0) (M := 32*t/N*(2*q+s)) (fun w hw => by
      have hh := hg w (hx'.1.trans hw.1) (hw.2.trans (hy'.2.trans hend))
      refine ⟨(mul_nonneg (by positivity) (sub_nonneg.mpr (hx'.1.trans hw.1))).trans hh.1,
        hh.2.trans (mul_le_mul_of_nonneg_left (by linarith [hw.2, hy'.2]) (by positivity))⟩)
      (hx.1.trans hx'.1) (hy'.2.trans hend) hl
    have hd : F y - F x - p = G y - G x := by dsimp [G]; rw [hxy]; linarith only [hrt]
    change |F y - F x - p| ≤ _
    rw [hd, abs_of_nonneg (by linarith [hh.1])]
    apply hh.2.trans
    have hqq' : (q : ℝ)*t*(2*q) ≤ 2178*Real.sqrt N := by
      have h1 := mul_le_mul_of_nonneg_right hqt (show 0 ≤ 2*(q : ℝ) by positivity)
      linarith only [h1, hqsqrt]
    have htot : (q : ℝ)*t*(2*q+s) ≤ 3125*Real.sqrt N := by nlinarith only [hqq', hssqrt, hsqrt]
    rw [hxy, add_sub_cancel_left, show 32*t/N*(2*(q : ℝ)+s)*(q : ℝ) =
      32/N*((q : ℝ)*t*(2*q+s)) by ring]
    calc
      _ ≤ 32/N*(3125*Real.sqrt N) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = 100000/Real.sqrt N := by field_simp; nlinarith only [hsqrt2]
  apply progression_bracket F L N _ hfree k₀ j₀ q p M _ _ hstep
  · intro i hi
    exact ⟨hx.1.trans (hmem i hi).1, (hmem i hi).2.trans hend⟩
  · apply mul_neg_of_neg_of_pos
    · dsimp [G] at hlo
      linarith
    · dsimp [G] at hhi
      push_cast at hhi ⊢
      have hh := congrArg (fun x : ℝ => x * (M : ℝ)) hrt
      nlinarith only [hhi, hj, hh]

private noncomputable def rootD (ρ u : ℝ) := Real.sqrt (1 - (ρ * Real.cos u)^2)
private noncomputable def curvature (ρ : ℝ) := ρ * (1 - ρ^2)
private noncomputable def arcF (ρ δ β x : ℝ) := Real.arccos (ρ * Real.cos (δ*x+β)) / δ
private noncomputable def arcD (ρ δ β x : ℝ) := ρ * Real.sin (δ*x+β) / rootD ρ (δ*x+β)

private lemma arc_cos_abs {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (u : ℝ) :
    |ρ * Real.cos u| < 1 := by
  rw [abs_mul, abs_of_nonneg hρ]
  exact (mul_le_of_le_one_right hρ (Real.abs_cos_le_one _)).trans_lt hr

private lemma root_props {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (u : ℝ) :
    0 < rootD ρ u ∧ rootD ρ u ≤ 1 ∧ rootD ρ u ^ 2 = 1 - (ρ * Real.cos u)^2 := by
  have hh := arc_cos_abs hρ hr u
  have hh' : (ρ * Real.cos u)^2 < (1:ℝ)^2 := (sq_lt_sq).2 (by simpa using hh)
  have hp : 0 < 1 - (ρ * Real.cos u)^2 := by linarith
  exact ⟨Real.sqrt_pos.mpr hp,
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (ρ*Real.cos u)]), Real.sq_sqrt hp.le⟩

private lemma arc_deriv {ρ δ β : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (arcF ρ δ β) (arcD ρ δ β x) x := by
  let u := δ*x+β
  have hlin : HasDerivAt (fun x : ℝ => δ*x+β) δ x := by
    simpa using ((hasDerivAt_id x).const_mul δ).add_const β
  have hcos : HasDerivAt (fun x : ℝ => ρ * Real.cos (δ*x+β))
      (ρ * (-Real.sin u * δ)) x := by
    simpa only [Function.comp_apply] using ((Real.hasDerivAt_cos u).comp x hlin).const_mul ρ
  have ha := abs_lt.mp (arc_cos_abs hρ hr u)
  have hh := ((Real.hasDerivAt_arccos ha.1.ne' ha.2.ne).comp x hcos).div_const δ
  have hd : arcD ρ δ β x = (- (1 / rootD ρ u) * (ρ * (-Real.sin u * δ))) / δ := by
    change ρ * Real.sin u / rootD ρ u = _
    field_simp [(root_props hρ hr u).1.ne', hδ.ne']
  rw [hd]
  exact hh

private lemma arc_second {ρ δ β : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (x : ℝ) :
    HasDerivAt (arcD ρ δ β)
      (δ * curvature ρ * Real.cos (δ*x+β) / rootD ρ (δ*x+β)^3) x := by
  let u := δ*x+β
  have hlin : HasDerivAt (fun x : ℝ => δ*x+β) δ x := by
    simpa using ((hasDerivAt_id x).const_mul δ).add_const β
  have hcos : HasDerivAt (fun x : ℝ => ρ * Real.cos (δ*x+β))
      (ρ * (-Real.sin u * δ)) x := by
    simpa only [Function.comp_apply] using ((Real.hasDerivAt_cos u).comp x hlin).const_mul ρ
  have hsin : HasDerivAt (fun x : ℝ => ρ * Real.sin (δ*x+β))
      (ρ * (Real.cos u * δ)) x := by
    simpa only [Function.comp_apply] using ((Real.hasDerivAt_sin u).comp x hlin).const_mul ρ
  obtain ⟨hp, _, hsq⟩ := root_props hρ hr u
  have hne : 1 - (ρ*Real.cos u)^2 ≠ 0 := by rw [← hsq]; positivity
  have hden := ((hcos.pow 2).const_sub 1).sqrt hne
  have hden' : HasDerivAt (fun x : ℝ => rootD ρ (δ*x+β))
      (ρ^2 * Real.cos u * Real.sin u * δ / rootD ρ u) x := by
    have he : ρ^2 * Real.cos u * Real.sin u * δ / rootD ρ u =
        -(2 * (ρ*Real.cos u) ^ (2 - 1) * (ρ * (-Real.sin u * δ))) /
          (2 * rootD ρ u) := by
      norm_num
      field_simp [hp.ne']
    rw [he]
    simpa [rootD] using hden
  have hh := hsin.div hden' hp.ne'
  suffices he : δ * curvature ρ * Real.cos u / rootD ρ u^3 =
      ((ρ * (Real.cos u * δ)) * rootD ρ u - ρ * Real.sin u *
        (ρ^2 * Real.cos u * Real.sin u * δ / rootD ρ u)) / rootD ρ u^2 by
    change HasDerivAt _ (δ * curvature ρ * Real.cos u / rootD ρ u^3) x
    rw [he]
    exact hh
  have iden : rootD ρ u^2 - ρ^2 * Real.sin u^2 = 1 - ρ^2 := by
    rw [hsq]
    nlinarith only [congrArg (fun z : ℝ => ρ^2*z) (Real.sin_sq_add_cos_sq u)]
  unfold curvature
  have hclear : ((ρ * (Real.cos u * δ)) * rootD ρ u - ρ * Real.sin u *
        (ρ^2 * Real.cos u * Real.sin u * δ / rootD ρ u)) / rootD ρ u^2 =
      δ * ρ * Real.cos u * (rootD ρ u^2 - ρ^2 * Real.sin u^2) / rootD ρ u^3 := by
    field_simp [hp.ne']
  rw [hclear, iden]
  ring

private lemma angle_bounds {u : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 1) :
    1/4 ≤ Real.sin u ∧ 1/2 ≤ Real.cos u := by
  have hp := Real.pi_gt_three
  have hb := Real.pi_lt_four
  constructor
  · have H := Real.mul_le_sin (x := u) (by linarith [hu.1]) (by linarith [hu.2])
    have H' := mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ 2/Real.pi by positivity)
    have h : (1:ℝ)/4 ≤ 2/Real.pi * (1/2) := by
      rw [show 2/Real.pi*(1/2) = 1/Real.pi by ring]
      exact (le_div_iff₀ Real.pi_pos).2 (by linarith)
    exact h.trans (H'.trans H)
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith) (by linarith [hu.2])

private lemma root_ge_sin {ρ u : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hu : u ∈ Icc (1/2 : ℝ) 1) : Real.sin u ≤ rootD ρ u := by
  obtain ⟨hp, _, hsq⟩ := root_props hρ hr u
  have hsin := (angle_bounds hu).1
  have hsq' : Real.sin u ^ 2 ≤ rootD ρ u ^ 2 := by
    have hh : ρ^2 ≤ 1 := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hr.le)]
    nlinarith only [Real.sin_sq_add_cos_sq u, hsq,
      mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (Real.cos u))]
  have hh := sq_le_sq.mp hsq'
  rwa [abs_of_nonneg (by linarith), abs_of_pos hp] at hh

private lemma arc_d_bounds {ρ δ β x : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hu : δ*x+β ∈ Icc (1/2 : ℝ) 1) :
    (ρ ≤ 1/2 → curvature ρ / 4 ≤ arcD ρ δ β x ∧ arcD ρ δ β x ≤ 32*curvature ρ) ∧
    (1/2 ≤ ρ → -(32*curvature ρ) ≤ arcD ρ δ β x - 1 ∧
      arcD ρ δ β x - 1 ≤ -(curvature ρ / 4)) := by
  let u := δ*x+β
  let B := rootD ρ u
  obtain ⟨hB, hB1, hBsq⟩ := root_props hρ hr u
  have hs := (angle_bounds hu).1
  have hsd := root_ge_sin hρ hr hu
  have hB4 : 1/4 ≤ B := hs.trans hsd
  have hnon : 0 ≤ arcD ρ δ β x := div_nonneg (mul_nonneg hρ (by linarith)) hB.le
  have hupper : arcD ρ δ β x ≤ ρ := by
    unfold arcD
    exact (div_le_iff₀ hB).2 (mul_le_mul_of_nonneg_left hsd hρ)
  have hlower : ρ/4 ≤ arcD ρ δ β x := by
    unfold arcD
    apply (le_div_iff₀ hB).2
    exact (mul_le_of_le_one_right (by positivity) hB1).trans
      (by linarith only [mul_le_mul_of_nonneg_left hs hρ])
  have ht : curvature ρ ≤ ρ := by unfold curvature; nlinarith [mul_nonneg hρ (sq_nonneg ρ)]
  constructor
  · intro hm
    refine ⟨by linarith, hupper.trans ?_⟩
    unfold curvature
    have h : ρ^2 ≤ 1/4 := by nlinarith
    nlinarith only [mul_nonneg hρ (sub_nonneg.mpr h), hρ]
  · intro hm
    have hrt : curvature ρ ≤ 2*(1-ρ) := by
      unfold curvature
      have hh := mul_le_mul_of_nonneg_right hr.le (show 0 ≤ 1-ρ^2 by nlinarith)
      nlinarith only [hh, sq_nonneg (1-ρ)]
    refine ⟨?_, by linarith⟩
    let d := arcD ρ δ β x
    have hdsq : (1-d^2)*B^2 = 1-ρ^2 := by
      dsimp only [d, arcD]
      change (1 - (ρ * Real.sin u / B)^2)*B^2 = _
      rw [show (1 - (ρ * Real.sin u / B)^2)*B^2 = B^2 - ρ^2 * Real.sin u^2 by
        field_simp [hB.ne']]
      change B^2 = _ at hBsq
      rw [hBsq]
      nlinarith only [congrArg (fun z : ℝ => ρ^2*z) (Real.sin_sq_add_cos_sq u)]
    have hd : 1-d^2 ≤ 16*(1-ρ^2) := by
      have hBsq' : (1:ℝ)/16 ≤ B^2 := by nlinarith
      have hd' : d ≤ 1 := hupper.trans hr.le
      have hh : 0 ≤ 1-d^2 := by
        have hprod := mul_nonneg (show 0 ≤ d from hnon) (sub_nonneg.mpr hd')
        nlinarith only [hprod, hd']
      nlinarith only [mul_le_mul_of_nonneg_left hBsq' hh, hdsq]
    have hd₁ : 1-d ≤ 1-d^2 := by
      have h' : d ≤ 1 := hupper.trans hr.le
      nlinarith only [mul_nonneg (show 0 ≤ d from hnon) (sub_nonneg.mpr h')]
    have hρ' : 0 ≤ 1-ρ^2 := by nlinarith
    have hcut := mul_le_mul_of_nonneg_right hm hρ'
    change -(32*curvature ρ) ≤ d - 1
    unfold curvature
    nlinarith only [hd, hd₁, hcut]

private lemma arc_dd_bounds {ρ δ β x N : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hN : 0 < N) (he : δ * (2*N) = 1)
    (hu : δ*x+β ∈ Icc (1/2 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (arcD ρ δ β) d x ∧ curvature ρ/(4*N) ≤ d ∧ d ≤ 32*curvature ρ/N := by
  let u := δ*x+β
  let B := rootD ρ u
  let t := curvature ρ
  have ht : 0 ≤ t := mul_nonneg hρ (by nlinarith)
  obtain ⟨hB, hB1, _⟩ := root_props hρ hr u
  have hB4 : (1:ℝ)/4 ≤ B := (angle_bounds hu).1.trans (root_ge_sin hρ hr hu)
  have hBc₀ : (1:ℝ)/64 ≤ B^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hB4 3
    norm_num at h
    exact h
  have hBc₁ : B^3 ≤ 1 := pow_le_one₀ hB.le hB1
  have hδeq : δ = 1/(2*N) := (eq_div_iff (by positivity)).2 he
  refine ⟨δ*t*Real.cos u/B^3, arc_second hρ hr x, ?_, ?_⟩
  · rw [hδeq, le_div_iff₀ (pow_pos hB _)]
    have hlow := mul_le_mul_of_nonneg_left (angle_bounds hu).2 (show 0 ≤ 1/(2*N)*t by positivity)
    calc
      t/(4*N)*B^3 ≤ t/(4*N) := mul_le_of_le_one_right (by positivity) hBc₁
      _ = 1/(2*N)*t*(1/2) := by ring
      _ ≤ _ := hlow
  · rw [hδeq, div_le_iff₀ (pow_pos hB _)]
    calc
      1/(2*N)*t*Real.cos u ≤ 1/(2*N)*t :=
        mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
      _ = (32*t/N)*(1/64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBc₀ (by positivity)

private lemma arc_lattice {ρ δ β N : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hδ : 0 < δ) (hN : 4 ≤ N) (hmesh : δ * (2*N) = 1)
    (hsize : 4096 ≤ curvature ρ * N)
    (hfree : ∀ k j : ℤ, arcF ρ δ β k ≠ j) :
    bracket (arcF ρ δ β) ((1/2 - β)/δ) N (100000 / Real.sqrt N) := by
  let L := (1/2-β)/δ
  let t := curvature ρ
  have hNp : 0 < N := by linarith
  have htp : 0 < t := by
    by_contra! h
    nlinarith only [hsize, mul_nonpos_of_nonpos_of_nonneg h hNp.le]
  have ht1 : t ≤ 1 := by
    dsimp [t, curvature]
    nlinarith [mul_nonneg hρ (sq_nonneg ρ)]
  have hang (x : ℝ) (hx : x ∈ Icc L (L+N)) : δ*x+β ∈ Icc (1/2 : ℝ) 1 := by
    have hL : δ*L = 1/2-β := by dsimp [L]; field_simp
    constructor
    · nlinarith only [hL, mul_le_mul_of_nonneg_left hx.1 hδ.le]
    · nlinarith only [hL, hmesh, mul_le_mul_of_nonneg_left hx.2 hδ.le]
  by_cases hh : 1 ≤ t*Real.sqrt N
  · exact large_lattice hNp htp ht1 hsize hh (fun x _ => arc_deriv hρ hr hδ x)
      (fun x hx => arc_dd_bounds hρ hr hNp hmesh (hang x hx)) hfree
  · have hsmall : bracket (arcF ρ δ β) L N (32*t) := by
      by_cases h : ρ ≤ 1/2
      · exact small_lattice hN htp hsize (fun x _ => arc_deriv hρ hr hδ x) hfree 0
          (Or.inl (fun x hx => by simpa using (arc_d_bounds hρ hr (hang x hx)).1 h))
      · exact small_lattice hN htp hsize (fun x _ => arc_deriv hρ hr hδ x) hfree 1
          (Or.inr (fun x hx => by simpa using (arc_d_bounds hρ hr (hang x hx)).2 (le_of_not_ge h)))
    have hle : 32*t ≤ 100000/Real.sqrt N :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hNp)).2 (by nlinarith only [le_of_not_ge hh])
    obtain ⟨⟨k,j,hk,hj,he⟩,⟨k',j',hk',hj',he'⟩⟩ := hsmall
    exact ⟨⟨k,j,hk,hj,he.trans hle⟩,⟨k',j',hk',hj',he'.trans hle⟩⟩


private noncomputable def mesh (n : ℕ) : ℝ := 2 * a n

private lemma mesh_pos {n : ℕ} (hn : 4 ≤ n) : 0 < mesh n := by
  unfold mesh
  positivity [a_pos hn]

private lemma mesh_small {n : ℕ} (hn : 8 ≤ n) : mesh n ≤ Real.pi / 4 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mesh a
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (n : ℝ))]
  nlinarith [Real.pi_pos]

private lemma mesh_mul_R {n : ℕ} (hn : 4 ≤ n) : R n * mesh n ≤ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    R n * mesh n ≤ (n : ℝ) / 4 * mesh n :=
      mul_le_mul_of_nonneg_right (R_bounds hn).2 (mesh_pos hn).le
    _ = Real.pi / 2 := by unfold mesh a; field_simp; ring
    _ ≤ 2 := by linarith [Real.pi_lt_four]

private lemma grid_round {d : ℝ} (hd : 0 < d) (s : ℝ) :
    ∃ k : ℤ, |d * (k : ℝ) - s| ≤ d / 2 := by
  let k := ⌊s / d + 1/2⌋
  have h₁ : (k : ℝ) ≤ s / d + 1/2 := Int.floor_le _
  have h₂ : s / d + 1/2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl := mul_le_mul_of_nonneg_left h₁ hd.le
  have hu := mul_le_mul_of_nonneg_left h₂.le hd.le
  have he : d * (s / d) = s := by field_simp
  refine ⟨k, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith only [hl, hu, he]

private lemma grid_between {d u v : ℝ} (hd : 0 < d) (h : d < v - u) :
    ∃ k : ℤ, u < d * (k : ℝ) ∧ d * (k : ℝ) < v := by
  obtain ⟨k, hk⟩ := grid_round hd ((u+v)/2)
  exact ⟨k, by linarith [(abs_le.mp hk).1], by linarith [(abs_le.mp hk).2]⟩

private lemma grid_chord_sign {n : ℕ} (hn : 4 ≤ n) {x y : ℂ}
    (hx : x ∈ cutRegion n) (hy : y ∈ cell n x) (k j : ℤ) :
    (proj (mesh n * k) y < R n * Real.cos (mesh n * j) ↔
      proj (mesh n * k) x < R n * Real.cos (mesh n * j)) := by
  simpa only [Int.cast_sub, Int.cast_add,
    show ∀ k j : ℝ, a n * (k-j+(k+j)) = mesh n * k by intros; unfold mesh; ring,
    show ∀ k j : ℝ, a n * (k+j-(k-j)) = mesh n * j by intros; unfold mesh; ring]
      using cell_sign hn hx hy (k-j) (k+j)

private lemma grid_chord_free {n : ℕ} (hn : 4 ≤ n) {x : ℂ}
    (hx : x ∈ cutRegion n) (k j : ℤ) :
    proj (mesh n * k) x ≠ R n * Real.cos (mesh n * j) := by
  simpa only [Int.cast_sub, Int.cast_add,
    show ∀ k j : ℝ, a n * (k-j+(k+j)) = mesh n * k by intros; unfold mesh; ring,
    show ∀ k j : ℝ, a n * (k+j-(k-j)) = mesh n * j by intros; unfold mesh; ring]
      using (mem_cut_iff hn |>.1 hx).2 (k-j) (k+j)

-- Between successive chord levels with a fixed normal the projection changes by at
-- most the angular mesh times the circumradius.
private lemma grid_chord_distance {n : ℕ} (hn : 4 ≤ n) {x y : ℂ}
    (hx : x ∈ cutRegion n) (hy : y ∈ cell n x) (k : ℤ) :
    |proj (mesh n * k) (y-x)| ≤ R n * mesh n := by
  let t := mesh n * (k : ℝ)
  let r := R n
  let X := proj t x
  let Y := proj t y
  have hr := R_pos hn
  have hm := mesh_pos hn
  have hbound (z : ℂ) (hz : z ∈ cutRegion n) :
      |proj t z / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact (proj_bound t z).trans (norm_lt_R hn hz.1).le
  have hX := abs_le.mp (hbound x hx)
  have hY := abs_le.mp (hbound y (connectedComponentIn_subset _ _ hy))
  let θ := Real.arccos (X/r)
  let φ := Real.arccos (Y/r)
  have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hφ : φ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : r * Real.cos θ = X := by
    rw [Real.cos_arccos hX.1 hX.2, mul_comm, div_mul_cancel₀ _ hr.ne']
  have hcosφ : r * Real.cos φ = Y := by
    rw [Real.cos_arccos hY.1 hY.2, mul_comm, div_mul_cancel₀ _ hr.ne']
  change |proj t (y-x)| ≤ _
  rw [proj_sub]
  change |Y-X| ≤ r * mesh n
  have hle : |Y-X| ≤ r * |φ-θ| := by
    rw [← hcosφ, ← hcosθ, ← mul_sub, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le φ θ) hr.le
  suffices hh : |φ-θ| ≤ mesh n from hle.trans (mul_le_mul_of_nonneg_left hh hr.le)
  by_contra! h
  have hs (j : ℤ) : (Y < r * Real.cos (mesh n * j) ↔ X < r * Real.cos (mesh n * j)) :=
    grid_chord_sign hn hx hy k j
  rcases le_total θ φ with hh | hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
    obtain ⟨j, hj, hj'⟩ := grid_between hm h
    have hjm : mesh n * (j : ℝ) ∈ Icc 0 Real.pi := ⟨hθ.1.trans hj.le, hj'.le.trans hφ.2⟩
    have h₁ := Real.strictAntiOn_cos hθ hjm hj
    have h₂ := Real.strictAntiOn_cos hjm hφ hj'
    rw [← hcosφ, ← hcosθ] at hs
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h₁.le hr.le)) ((hs j).mp (mul_lt_mul_of_pos_left h₂ hr))
  · rw [abs_of_nonpos (sub_nonpos.mpr hh), neg_sub] at h
    obtain ⟨j, hj, hj'⟩ := grid_between hm h
    have hjm : mesh n * (j : ℝ) ∈ Icc 0 Real.pi := ⟨hφ.1.trans hj.le, hj'.le.trans hθ.2⟩
    have h₁ := Real.strictAntiOn_cos hφ hjm hj
    have h₂ := Real.strictAntiOn_cos hjm hθ hj'
    rw [← hcosφ, ← hcosθ] at hs
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h₁.le hr.le)) ((hs j).mpr (mul_lt_mul_of_pos_left h₂ hr))

private lemma coord_sub (t : ℝ) (x y : ℂ) : coord t (y-x) = coord t y - coord t x := by
  simp [coord, mul_sub]

private lemma cell_diameter {n : ℕ} (hn : 8 ≤ n) {x y : ℂ}
    (hx : x ∈ cutRegion n) (hy : y ∈ cell n x) : ‖y-x‖ ≤ 8 := by
  have hn' : 4 ≤ n := by omega
  obtain ⟨k, hk⟩ := grid_round (mesh_pos hn') (Real.pi/2)
  let w := y-x
  have h₁ := (grid_chord_distance hn' hx hy 0).trans (mesh_mul_R hn')
  simp only [Int.cast_zero, mul_zero, proj, coord, neg_zero, rot_zero, one_mul] at h₁
  have h₂ := (grid_chord_distance hn' hx hy k).trans (mesh_mul_R hn')
  have hp : proj (Real.pi/2) w = w.im := by
    have he := proj_eq_coords 0 (Real.pi/2) w
    simpa [coord, rot_zero] using he
  have hclose : |Real.pi/2 - mesh n * (k : ℝ)| ≤ 1/2 := by
    rw [abs_sub_comm]
    linarith [hk, mesh_small hn, Real.pi_lt_four]
  have h₃ := (proj_lip (Real.pi/2) (mesh n*k) w).trans
    (mul_le_mul_of_nonneg_left hclose (norm_nonneg w))
  rw [hp] at h₃
  have h₄ := (abs_sub_abs_le_abs_sub w.im (proj (mesh n*k) w)).trans h₃
  change |w.re| ≤ 2 at h₁
  change |proj (mesh n*k) w| ≤ 2 at h₂
  linarith only [norm_le_re_im w, h₁, h₂, h₄]

private lemma rectangle_area (t : ℝ) {S : Set ℂ} {X Y A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ z ∈ S, |(coord t z).re - X| ≤ A ∧ |(coord t z).im - Y| ≤ B)
    : (volume S).toReal ≤ 4*A*B := by
  let T : Set ℂ := {z | (coord t z).re ∈ Icc (X-A) (X+A) ∧
                        (coord t z).im ∈ Icc (Y-B) (Y+B)}
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := h z hz
    change _ ∈ Icc _ _ ∧ _ ∈ Icc _ _
    exact ⟨⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₁).2]⟩,
      ⟨by linarith [(abs_le.mp h₂).1], by linarith [(abs_le.mp h₂).2]⟩⟩
  have hT : volume T = ENNReal.ofReal (2*A) * ENNReal.ofReal (2*B) := by
    change volume {z : ℂ | (coord t z).re ∈ Icc (X-A) (X+A) ∧
      (coord t z).im ∈ Icc (Y-B) (Y+B)} = _
    rw [coord_volume _ measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      show X+A-(X-A) = 2*A by ring, show Y+B-(Y-B) = 2*B by ring]
  have hfin : volume T ≠ ∞ := by
    rw [hT]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [hT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hle
  linarith only [hle]


private lemma polar_proj (t : ℝ) (x : ℂ) :
    proj t x = ‖x‖ * Real.cos (t - Complex.arg x) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x]
  change proj t ((‖x‖ : ℂ) * rot (Complex.arg x)) = _
  rw [proj_polar, ← Real.cos_neg (t - Complex.arg x), neg_sub]

private noncomputable def window (n : ℕ) : ℝ := n / (4 * Real.pi)

private lemma window_pos {n : ℕ} (hn : 4 ≤ n) : 0 < window n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold window
  positivity

private lemma mesh_window {n : ℕ} (hn : 4 ≤ n) : mesh n * (2 * window n) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold mesh a window
  field_simp [Real.pi_ne_zero]
  ring

private lemma window_ge {n : ℕ} (hn : 64 ≤ n) : 4 ≤ window n := by
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  unfold window
  rw [le_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

private lemma n_le_window (n : ℕ) : (n : ℝ) ≤ 16 * window n := by
  have he : (n : ℝ) = (4*Real.pi) * window n := by
    unfold window
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by unfold window; positivity)

private lemma angle_window {δ β N k : ℝ} (hd : 0 < δ) (hN : δ * (2*N) = 1)
    (hk : k ∈ Icc ((1/2-β)/δ) ((1/2-β)/δ+N)) :
    δ*k+β ∈ Icc (1/2 : ℝ) 1 := by
  have he : δ * ((1/2-β)/δ) = 1/2-β := by field_simp
  exact ⟨by linarith only [he, mul_le_mul_of_nonneg_left hk.1 hd.le],
    by linarith only [he, hN, mul_le_mul_of_nonneg_left hk.2 hd.le]⟩

private lemma grid_round_bracket {L N E : ℝ} {f : ℝ → ℝ}
    (hfree : ∀ k j : ℤ, f k ≠ j) (hb : bracket f L N E) :
    (∃ k : ℤ, (k : ℝ) ∈ Icc L (L+N) ∧
      0 < f k - (⌊f k⌋ : ℝ) ∧ f k - (⌊f k⌋ : ℝ) ≤ E) ∧
    (∃ k : ℤ, (k : ℝ) ∈ Icc L (L+N) ∧
      0 < (⌈f k⌉ : ℝ) - f k ∧ (⌈f k⌉ : ℝ) - f k ≤ E) := by
  obtain ⟨⟨k,j,hk,hj,he⟩,⟨l,i,hl,hi,he'⟩⟩ := hb
  have hj' : j ≤ ⌊f k⌋ := Int.le_floor.mpr (by linarith)
  have hi' : ⌈f l⌉ ≤ i := Int.ceil_le.mpr (by linarith)
  have hj'' : (j : ℝ) ≤ (⌊f k⌋ : ℤ) := by exact_mod_cast hj'
  have hi'' : ((⌈f l⌉ : ℤ) : ℝ) ≤ i := by exact_mod_cast hi'
  refine ⟨⟨k,hk, ?_, by linarith only [hj'',he]⟩,⟨l,hl, ?_, by linarith only [hi'',he']⟩⟩
  · exact sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (hfree k _).symm)
  · exact sub_pos.mpr (lt_of_le_of_ne (Int.le_ceil _) (hfree l _))

private lemma bulk_sector {n : ℕ} (hn : 64 ≤ n) {x y : ℂ}
    (hx : x ∈ cutRegion n) (hy : y ∈ cell n x)
    (hsize : 4096 ≤ curvature (‖x‖ / R n) * window n)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    let E := 100000 / Real.sqrt (window n)
    let s := Complex.arg x
    (∃ u ∈ Icc (1/2 : ℝ) 1, proj (s+(e:ℝ)*u) (y-x) ≤ 2*E) ∧
    (∃ u ∈ Icc (1/2 : ℝ) 1, -2*E ≤ proj (s+(e:ℝ)*u) (y-x)) := by
  dsimp only
  have hn' : 4 ≤ n := by omega
  let δ := mesh n
  let N := window n
  let s := Complex.arg x
  let β := -(e : ℝ) * s
  let ρ := ‖x‖ / R n
  let E := 100000 / Real.sqrt N
  let f := arcF ρ δ β
  let u (k : ℤ) := δ * (k : ℝ) + β
  let t (k : ℤ) := δ * ((e*k : ℤ) : ℝ)
  let L := (1/2-β)/δ
  have hr := R_pos hn'
  have hd : 0 < δ := mesh_pos hn'
  have hN : 4 ≤ N := window_ge hn
  have hρ : 0 ≤ ρ := div_nonneg (norm_nonneg _) hr.le
  have hρ' : ρ < 1 := (div_lt_one hr).2 (norm_lt_R hn' hx.1)
  have hsize' : 4096 ≤ curvature ρ * N := hsize
  have hrρ : R n * ρ = ‖x‖ := by dsimp [ρ]; field_simp
  have hang (k : ℤ) (hk : (k : ℝ) ∈ Icc L (L+N)) : u k ∈ Icc (1/2 : ℝ) 1 :=
    angle_window hd (mesh_window hn') hk
  have ht (k : ℤ) : t k = s + (e:ℝ)*u k := by
    rcases he with rfl | rfl <;> simp only [t, u, β, Int.cast_mul, Int.cast_one, Int.cast_neg] <;> ring
  have hp (k : ℤ) : proj (t k) x = R n * (ρ * Real.cos (u k)) := by
    rw [polar_proj, ht, add_sub_cancel_left, ← mul_assoc, hrρ]
    rcases he with rfl | rfl <;> simp
  have hc (k : ℤ) : Real.cos (δ * f k) = ρ * Real.cos (u k) := by
    have hh := abs_lt.mp (arc_cos_abs hρ hρ' (u k))
    have hδf : δ * f k = Real.arccos (ρ * Real.cos (u k)) := by dsimp [f, arcF, u]; field_simp
    rw [hδf, Real.cos_arccos hh.1.le hh.2.le]
  have hfree (k j : ℤ) : f k ≠ j := by
    intro heq
    have he' : proj (t k) x = R n * Real.cos (δ*j) := by
      rw [hp, ← hc, heq]
    exact grid_chord_free hn' hx (e*k) j he'
  have hbr := arc_lattice hρ hρ' hd hN (mesh_window hn') hsize' hfree
  obtain ⟨⟨k,hk,hkl,hku⟩,⟨l,hl,hll,hlu⟩⟩ := grid_round_bracket hfree hbr
  have hangle (k : ℤ) (hk : (k : ℝ) ∈ Icc L (L+N)) :
      δ * f k ∈ Icc 0 (Real.pi/2) := by
    have hδf : δ * f k = Real.arccos (ρ * Real.cos (u k)) := by dsimp [f, arcF, u]; field_simp
    rw [hδf]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr
      (mul_nonneg hρ (by have h := (angle_bounds (hang k hk)).2; linarith))⟩
  have hgap (k j : ℤ) (hj : |f k - (j : ℝ)| ≤ E) :
      |R n * Real.cos (δ*j) - proj (t k) x| ≤ 2*E := by
    rw [hp, ← hc, ← mul_sub, abs_mul, abs_of_pos hr]
    have hcos := Real.abs_cos_sub_cos_le (δ*j) (δ*f k)
    rw [← mul_sub, abs_mul, abs_of_pos hd, abs_sub_comm (j:ℝ) (f k)] at hcos
    calc
      _ ≤ R n * (δ * |f k - (j : ℝ)|) := mul_le_mul_of_nonneg_left hcos hr.le
      _ = (R n * δ) * |f k - (j : ℝ)| := by ring
      _ ≤ 2 * |f k - (j : ℝ)| :=
        mul_le_mul_of_nonneg_right (mesh_mul_R hn') (abs_nonneg _)
      _ ≤ 2 * E := mul_le_mul_of_nonneg_left hj (by norm_num)
  refine ⟨⟨u k,hang k hk, ?_⟩,⟨u l,hang l hl, ?_⟩⟩
  · rw [← ht, proj_sub]
    let j := ⌊f k⌋
    have hk' := hangle k hk
    have h₁ : δ * (j : ℝ) < δ * f k := mul_lt_mul_of_pos_left (sub_pos.mp hkl) hd
    have h₂ : δ * (j : ℝ) ∈ Icc 0 Real.pi :=
      ⟨mul_nonneg hd.le (by
        exact_mod_cast Int.floor_nonneg.mpr (nonneg_of_mul_nonneg_right hk'.1 hd)),
        by linarith [hk'.2, Real.pi_pos]⟩
    have h₃ : δ * f k ∈ Icc 0 Real.pi := ⟨hk'.1, by linarith [hk'.2, Real.pi_pos]⟩
    have hcut : proj (t k) x < R n * Real.cos (δ*j) := by
      rw [hp, ← hc]
      exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos h₂ h₃ h₁) hr
    have hy' : proj (t k) y < R n * Real.cos (δ*j) := (grid_chord_sign hn' hx hy (e*k) j).2 hcut
    have hgap' := hgap k j (by
      rw [abs_of_pos hkl]; exact hku)
    exact (sub_le_sub_right hy'.le _).trans ((le_abs_self _).trans hgap')
  · rw [← ht, proj_sub]
    let j := ⌈f l⌉
    have hl' := hangle l hl
    have h₁ : δ * f l < δ * (j : ℝ) := mul_lt_mul_of_pos_left (sub_pos.mp hll) hd
    have h₂ : δ * f l ∈ Icc 0 Real.pi := ⟨hl'.1, by linarith [hl'.2, Real.pi_pos]⟩
    have h₃ : δ * (j : ℝ) ∈ Icc 0 Real.pi := by
      refine ⟨hl'.1.trans h₁.le, ?_⟩
      have hh := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (f l)).le hd.le
      linarith only [hh, hl'.2, mesh_small (show 8 ≤ n by omega), Real.pi_pos]
    have hcut : R n * Real.cos (δ*j) < proj (t l) x := by
      rw [hp, ← hc]
      exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos h₂ h₃ h₁) hr
    have hy' : R n * Real.cos (δ*j) ≤ proj (t l) y :=
      le_of_not_gt (fun h => hcut.not_gt ((grid_chord_sign hn' hx hy (e*l) j).1 h))
    have hgap' := hgap l j (by
      rw [abs_sub_comm, abs_of_pos hll]; exact hlu)
    linarith only [hy', (abs_le.mp hgap').1]

private lemma bulk_coordinates {n : ℕ} (hn : 64 ≤ n) {x y : ℂ}
    (hx : x ∈ cutRegion n) (hy : y ∈ cell n x)
    (hsize : 4096 ≤ curvature (‖x‖ / R n) * window n) :
    let E := 100000 / Real.sqrt (window n)
    let s := Complex.arg x
    |(coord s (y-x)).re| ≤ 8*E ∧ |(coord s (y-x)).im| ≤ 8*E := by
  dsimp only
  let E := 100000 / Real.sqrt (window n)
  let X := (coord (Complex.arg x) (y-x)).re
  let Y := (coord (Complex.arg x) (y-x)).im
  obtain ⟨⟨p,hp,hpu⟩,⟨q,hq,hql⟩⟩ := bulk_sector hn hx hy hsize 1 (Or.inl rfl)
  obtain ⟨⟨r,hr,hru⟩,⟨s,hs,hsl⟩⟩ := bulk_sector hn hx hy hsize (-1) (Or.inr rfl)
  push_cast at hpu hql hru hsl
  simp only [one_mul, neg_mul, sub_eq_add_neg] at hpu hql hru hsl
  simp only [proj_eq_coords, Real.cos_neg, Real.sin_neg] at hpu hql hru hsl
  have h₁ : Real.cos p * X + Real.sin p * Y ≤ 2*E := hpu
  have h₂ : -2*E ≤ Real.cos q * X + Real.sin q * Y := by
    change -(2*E) ≤ Real.cos q * X + Real.sin q * Y at hql
    linarith only [hql]
  have h₃ : Real.cos r * X + (-Real.sin r) * Y ≤ 2*E := hru
  have h₄ : -2*E ≤ Real.cos s * X + (-Real.sin s) * Y := by
    change -(2*E) ≤ Real.cos s * X + (-Real.sin s) * Y at hsl
    linarith only [hsl]
  have H (u B D : ℝ) (hu : u ∈ Icc (1/2 : ℝ) 1)
      (hB : 0 ≤ B) (hD : 0 ≤ D) (hh : Real.cos u * B + Real.sin u * D ≤ 2*E) :
      B ≤ 8*E ∧ D ≤ 8*E := by
    obtain ⟨hi,hj⟩ := angle_bounds hu
    have hj' : 1/4 ≤ Real.cos u := by linarith
    have hB' := mul_le_mul_of_nonneg_right hj' hB
    have hD' := mul_le_mul_of_nonneg_right hi hD
    constructor <;> linarith only [hh,hB',hD',hB,hD]
  change |X| ≤ 8*E ∧ |Y| ≤ 8*E
  by_cases hx' : 0 ≤ X <;> by_cases hy' : 0 ≤ Y
  · simpa only [abs_of_nonneg hx', abs_of_nonneg hy'] using H p X Y hp hx' hy' h₁
  · have hb := H r X (-Y) hr hx' (by linarith) (by linarith only [h₃])
    simpa only [abs_of_nonneg hx', abs_of_nonpos (le_of_not_ge hy')] using hb
  · have hb := H s (-X) Y hs (by linarith) hy' (by linarith only [h₄])
    simpa only [abs_of_nonpos (le_of_not_ge hx'), abs_of_nonneg hy'] using hb
  · have hb := H q (-X) (-Y) hq (by linarith) (by linarith) (by linarith only [h₂])
    simpa only [abs_of_nonpos (le_of_not_ge hx'), abs_of_nonpos (le_of_not_ge hy')] using hb

private lemma bulk_area {n : ℕ} (hn : 64 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n)
    (hsize : 4096 ≤ curvature (‖x‖ / R n) * window n) :
    (n : ℝ) * (volume (cell n x)).toReal ≤ 100000000000000 := by
  let E := 100000 / Real.sqrt (window n)
  let s := Complex.arg x
  have hN : 0 < window n := window_pos (by omega)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have harea := rectangle_area (S := cell n x) (X := (coord s x).re) (Y := (coord s x).im)
    s (A := 8*E) (B := 8*E) (by positivity) (by positivity) (fun y hy => by
      have hh := bulk_coordinates hn hx hy hsize
      simpa only [s, E, coord_sub, Complex.sub_re, Complex.sub_im] using hh)
  calc
    _ ≤ (n : ℝ) * (4*(8*E)*(8*E)) := mul_le_mul_of_nonneg_left harea (by positivity)
    _ ≤ (16*window n) * (4*(8*E)*(8*E)) :=
      mul_le_mul_of_nonneg_right (n_le_window n) (by positivity)
    _ ≤ _ := by
      have he : Real.sqrt (window n) ^ 2 = window n := Real.sq_sqrt hN.le
      have hnz : Real.sqrt (window n) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      rw [← he]
      dsimp only [E]
      field_simp [hnz]
      nlinarith only [sq_nonneg (Real.sqrt (window n))]


private lemma adjacent_sign_int (g : ℤ → ℝ) (hne : ∀ k, g k ≠ 0)
    (hpos : ∃ k, 0 < g k) (hneg : ∃ k, g k < 0) :
    ∃ k, g k * g (k+1) < 0 := by
  have H (l u : ℤ) (hlu : l ≤ u) (h : g l * g u < 0) : ∃ k, g k * g (k+1) < 0 := by
    let M := (u-l).toNat
    have hM : l+(M : ℤ) = u := by dsimp [M]; omega
    obtain ⟨m, _, hm⟩ := adjacent_sign (fun i : ℕ => g (l+(i:ℤ))) M
      (fun i _ => hne _) (by simpa only [Int.natCast_zero, add_zero, hM] using h)
    exact ⟨l+(m:ℤ), by simpa only [Int.natCast_succ, add_assoc] using hm⟩
  obtain ⟨p,hp⟩ := hpos
  obtain ⟨q,hq⟩ := hneg
  rcases le_total p q with h | h
  · exact H p q h (mul_neg_of_pos_of_neg hp hq)
  · exact H q p h (mul_neg_of_neg_of_pos hq hp)

private lemma grid_projection_signs {d : ℝ} (hd : 0 < d) (hd' : d ≤ Real.pi/2)
    (b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (∃ k : ℤ, 0 < proj (b+d*k) w) ∧ (∃ k : ℤ, proj (b+d*k) w < 0) := by
  obtain ⟨k,hk⟩ := grid_round hd (Complex.arg w-b)
  obtain ⟨l,hl⟩ := grid_round hd (Complex.arg w+Real.pi-b)
  have hn := norm_pos_iff.mpr hw
  have h₁ : b+d*k-Complex.arg w ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    exact ⟨by linarith [(abs_le.mp hk).1, Real.pi_pos], by linarith [(abs_le.mp hk).2, Real.pi_pos]⟩
  have h₂ : b+d*l-Complex.arg w-Real.pi ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    exact ⟨by linarith [(abs_le.mp hl).1, Real.pi_pos], by linarith [(abs_le.mp hl).2, Real.pi_pos]⟩
  refine ⟨⟨k, ?_⟩,⟨l, ?_⟩⟩
  · rw [polar_proj]
    exact mul_pos hn (Real.cos_pos_of_mem_Ioo h₁)
  · rw [polar_proj, show b+d*(l:ℝ)-Complex.arg w = (b+d*l-Complex.arg w-Real.pi)+Real.pi by ring,
      Real.cos_add_pi]
    exact mul_neg_of_pos_of_neg hn (neg_neg_of_pos (Real.cos_pos_of_mem_Ioo h₂))

-- Consecutive normals with opposite signs constrain the projection of the cell.
private lemma thin_area {n : ℕ} (hn : 8 ≤ n) {x v₀ : ℂ} (hx : x ∈ cutRegion n)
    {b d c D : ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (hp : ∃ k : ℤ, c < proj (b+d*k) (x-v₀))
    (hm : ∃ k : ℤ, proj (b+d*k) (x-v₀) < c)
    (hfree : ∀ k : ℤ, proj (b+d*k) (x-v₀) ≠ c)
    (hside : ∀ (k : ℤ) {z : ℂ}, z ∈ cell n x →
      (proj (b+d*k) (z-v₀) < c ↔ proj (b+d*k) (x-v₀) < c))
    (hnear : ∀ z ∈ cell n x, ‖z-v₀‖ ≤ D) :
    (volume (cell n x)).toReal ≤ 4*(D*d)*8 := by
  let g (k : ℤ) := proj (b+d*k) (x-v₀) - c
  obtain ⟨k,hk⟩ := adjacent_sign_int g (fun k => sub_ne_zero.mpr (hfree k))
    (by obtain ⟨k,hk⟩ := hp; exact ⟨k,sub_pos.mpr hk⟩)
    (by obtain ⟨k,hk⟩ := hm; exact ⟨k,sub_neg.mpr hk⟩)
  let t := b+d*(k:ℝ)
  let u := b+d*((k+1:ℤ):ℝ)
  have htu : |t-u| = d := by
    have hh : t-u = -d := by dsimp [t,u]; push_cast; ring
    rw [hh, abs_neg, abs_of_pos hd]
  refine rectangle_area t (X := proj t v₀+c) (Y := (coord t x).im) (by positivity) (by norm_num) ?_
  intro z hz
  have hh := proj_lip t u (z-v₀)
  rw [htu] at hh
  have hdif := hh.trans (mul_le_mul_of_nonneg_right (hnear z hz) hd.le)
  have h₁ : |proj t (z-v₀) - c| ≤ D*d := by
    rcases mul_neg_iff.mp hk with ⟨hpos,hneg⟩ | ⟨hneg,hpos⟩
    · have hleft : c ≤ proj t (z-v₀) := le_of_not_gt fun h =>
        (sub_pos.mp hpos).not_gt ((hside k hz).1 h)
      have hright : proj u (z-v₀) < c := (hside (k+1) hz).2 (sub_neg.mp hneg)
      rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
      linarith only [hright, (abs_le.mp hdif).2]
    · have hleft : proj t (z-v₀) < c := (hside k hz).2 (sub_neg.mp hneg)
      have hright : c ≤ proj u (z-v₀) := le_of_not_gt fun h =>
        (sub_pos.mp hpos).not_gt ((hside (k+1) hz).1 h)
      rw [abs_of_nonpos (sub_nonpos.mpr hleft.le)]
      linarith only [hright, (abs_le.mp hdif).1]
  have h₂ : |(coord t (z-x)).im| ≤ 8 := calc
    _ ≤ ‖coord t (z-x)‖ := Complex.abs_im_le_norm _
    _ = ‖z-x‖ := coord_norm _ _
    _ ≤ 8 := cell_diameter hn hx hz
  constructor
  · rw [proj_sub, sub_sub] at h₁
    exact h₁
  · simpa only [coord_sub, Complex.sub_im] using h₂

private lemma origin_interior {n : ℕ} (hn : 8 ≤ n) : (0 : ℂ) ∈ interior (hull n) := by
  have hn' : 4 ≤ n := by omega
  obtain ⟨k,hk⟩ := grid_round (mesh_pos hn') (Real.pi/3)
  obtain ⟨l,hl⟩ := grid_round (mesh_pos hn') (2*Real.pi/3)
  let α := mesh n * (k:ℝ)
  let β := mesh n * (l:ℝ)
  have hα : α ∈ Ioo 0 (Real.pi/2) :=
    ⟨by linarith [(abs_le.mp hk).1, mesh_small hn, Real.pi_pos],
      by linarith [(abs_le.mp hk).2, mesh_small hn, Real.pi_pos]⟩
  have hβ : β ∈ Ioo (Real.pi/2) Real.pi :=
    ⟨by linarith [(abs_le.mp hl).1, mesh_small hn, Real.pi_pos],
      by linarith [(abs_le.mp hl).2, mesh_small hn, Real.pi_pos]⟩
  let L := R n * Real.cos β
  let U := R n * Real.cos α
  let B := R n * Real.sin β
  let C := R n * Real.sin α
  have hr := R_pos hn'
  have hL : L < 0 := mul_neg_of_pos_of_neg hr
    (Real.cos_neg_of_pi_div_two_lt_of_lt hβ.1 (by linarith [hβ.2, Real.pi_pos]))
  have hU : 0 < U := mul_pos hr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
  have hB : 0 < B := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1, Real.pi_pos]) hβ.2)
  have hC : 0 < C := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos]))
  have hL₁ : point 0 L (-B) ∈ hull n := by
    simpa [L, B, β, mesh, v_as_point n 0 (-l), mul_neg] using v_mem_hull hn' (-l)
  have hL₂ : point 0 L B ∈ hull n := by
    simpa [L, B, β, mesh, v_as_point n 0 l] using v_mem_hull hn' l
  have hU₁ : point 0 U (-C) ∈ hull n := by
    simpa [U, C, α, mesh, v_as_point n 0 (-k), mul_neg] using v_mem_hull hn' (-k)
  have hU₂ : point 0 U C ∈ hull n := by
    simpa [U, C, α, mesh, v_as_point n 0 k] using v_mem_hull hn' k
  let S : Set ℂ := Complex.re ⁻¹' Ioo L U ∩ Complex.im ⁻¹' (Ioo (-B) B ∩ Ioo (-C) C)
  have hopen : IsOpen S := (isOpen_Ioo.preimage Complex.continuous_re).inter
    ((isOpen_Ioo.inter isOpen_Ioo).preimage Complex.continuous_im)
  have hzero : (0 : ℂ) ∈ S := by
    change (0 : ℂ).re ∈ Ioo L U ∧ (0 : ℂ).im ∈ Ioo (-B) B ∧ (0 : ℂ).im ∈ Ioo (-C) C
    simpa only [Complex.zero_re, Complex.zero_im] using
      (show 0 ∈ Ioo L U ∧ 0 ∈ Ioo (-B) B ∧ 0 ∈ Ioo (-C) C from
        ⟨⟨hL,hU⟩,⟨neg_neg_of_pos hB,hB⟩,⟨neg_neg_of_pos hC,hC⟩⟩)
  have hsub : S ⊆ hull n := by
    intro z hz
    change z.re ∈ Ioo L U ∧ z.im ∈ Ioo (-B) B ∧ z.im ∈ Ioo (-C) C at hz
    have hmem := mem_convex_rect (convex_convexHull ℝ _) hL₁ hL₂ hU₁ hU₂
      (by linarith) (by linarith) (hL.trans hU)
      (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2.1) (Ioo_subset_Icc_self hz.2.2)
    have he : point 0 z.re z.im = z := by simp [point, coord, rot_zero, Complex.re_add_im]
    exact he ▸ hmem
  exact interior_mono hsub (hopen.interior_eq.symm ▸ hzero)

private lemma centre_separation {n : ℕ} (hn : 8 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n)
    (h0 : (0 : ℂ) ∉ cell n x) :
    ∃ i j : ℤ, 0 ≤ R n * Real.cos (a n * (j-i)) ∧
      R n * Real.cos (a n * (j-i)) < proj (a n * (i+j)) x := by
  have hn' : 4 ≤ n := by omega
  have hfree := (mem_cut_iff hn' |>.1 hx).2
  obtain ⟨i,j,hij⟩ : ∃ i j : ℤ,
      (R n * Real.cos (a n * (j-i))) *
        (proj (a n * (i+j)) x - R n * Real.cos (a n * (j-i))) ≥ 0 := by
    by_contra! h
    have h0cut := (mem_cut_iff hn').2 ⟨origin_interior hn, fun i j he => by
      have hh := h i j
      rw [proj_zero] at he
      simp [← he] at hh⟩
    apply h0
    rw [cell_eq_pattern hn' hx]
    refine ⟨h0cut, ?_⟩
    ext ⟨i,j⟩
    have hh := h (i.val : ℤ) (j.val : ℤ)
    push_cast at hh
    simp only [pattern, mem_ofPred_eq, proj_zero]
    rcases mul_neg_iff.mp hh with ⟨hp,hm⟩ | ⟨hm,hp⟩
    · exact iff_of_true hp (sub_neg.mp hm)
    · exact iff_of_false hm.not_gt (sub_pos.mp hp).not_gt
  let t := a n * ((i:ℝ)+j)
  let c := R n * Real.cos (a n * ((j:ℝ)-i))
  change 0 ≤ c*(proj t x-c) at hij
  rcases lt_or_gt_of_ne (hfree i j) with hh | hh
  · have hc : c ≤ 0 := le_of_not_gt fun h => (mul_neg_of_pos_of_neg h (sub_neg.mpr hh)).not_ge hij
    have ha : a n * (n:ℝ) = Real.pi := by
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      unfold a
      field_simp
    have ht : a n * ((i:ℝ)+((j+(n:ℤ):ℤ):ℝ)) = t+Real.pi := by
      push_cast
      dsimp [t]
      linarith only [ha]
    have hc' : a n * (((j+(n:ℤ):ℤ):ℝ)-i) = a n * ((j:ℝ)-i) + Real.pi := by
      push_cast
      linarith only [ha]
    refine ⟨i,j+n, ?_, ?_⟩
    · rw [hc', Real.cos_add_pi, mul_neg]
      exact neg_nonneg.mpr hc
    · rw [ht, hc', Real.cos_add_pi, mul_neg, proj_eq_coords, Real.cos_pi, Real.sin_pi,
        zero_mul, add_zero, neg_one_mul]
      exact neg_lt_neg hh
  · have hc : 0 ≤ c := le_of_not_gt fun h => (mul_neg_of_neg_of_pos h (sub_pos.mpr hh)).not_ge hij
    exact ⟨i,j,hc,hh⟩


private lemma centre_area {n : ℕ} (hn : 8 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n)
    (h0 : (0 : ℂ) ∉ cell n x) (hnear : ‖x‖ ≤ 32768) :
    (volume (cell n x)).toReal ≤ 4*(40000*mesh n)*8 := by
  have hn' : 4 ≤ n := by omega
  obtain ⟨i,j,hc,hx'⟩ := centre_separation hn hx h0
  let b := a n * ((i:ℝ)+j)
  let c := R n * Real.cos (a n * ((j:ℝ)-i))
  have hangle (k : ℤ) :
      a n * (((i+k:ℤ):ℝ)+((j+k:ℤ):ℝ)) = b + mesh n*k := by
    push_cast
    dsimp [b,mesh]
    ring
  have hlevel (k : ℤ) :
      R n * Real.cos (a n * (((j+k:ℤ):ℝ)-((i+k:ℤ):ℝ))) = c := by
    push_cast
    rw [add_sub_add_right_eq_sub]
  have hx0 : x ≠ 0 := by
    intro he
    exact h0 (he ▸ mem_connectedComponentIn hx)
  obtain ⟨k,hk⟩ := (grid_projection_signs (mesh_pos hn')
    ((mesh_small hn).trans (by linarith [Real.pi_pos])) b hx0).2
  apply thin_area hn (v₀ := 0) hx (b := b) (c := c) (mesh_pos hn') (by norm_num)
  · refine ⟨0, ?_⟩
    simpa only [Int.cast_zero,mul_zero,add_zero,sub_zero] using hx'
  · exact ⟨k, by simpa only [sub_zero] using hk.trans_le hc⟩
  · intro l
    simpa only [sub_zero, ← hangle l, ← hlevel l] using (mem_cut_iff hn' |>.1 hx).2 (i+l) (j+l)
  · intro l z hz
    simpa only [sub_zero, ← hangle l, ← hlevel l] using cell_sign hn' hx hz (i+l) (j+l)
  · intro z hz
    rw [sub_zero]
    have h := (norm_add_le (z-x) x)
    rw [sub_add_cancel] at h
    linarith only [h, cell_diameter hn hx hz, hnear]

private lemma rot_lip (s t : ℝ) : ‖rot s - rot t‖ ≤ 2*|s-t| := by
  have h := norm_le_re_im (rot s - rot t)
  rw [Complex.sub_re, Complex.sub_im, rot_re, rot_re, rot_im, rot_im] at h
  linarith only [h, Real.abs_cos_sub_cos_le s t, Real.abs_sin_sub_sin_le s t]

private lemma near_vertex {n : ℕ} (hn : 4 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n) :
    ∃ i : ℤ, ‖x-v n i‖ ≤ R n - ‖x‖ + 2 := by
  let s := Complex.arg x
  let r := ‖x‖
  let R₀ := R n
  obtain ⟨i,hi⟩ := grid_round (mesh_pos hn) s
  let u := mesh n * (i:ℝ)
  let z : ℂ := (R₀ : ℂ) * rot s
  have hx' : (r : ℂ) * rot s = x := Complex.norm_mul_exp_arg_mul_I x
  have hv : (R₀ : ℂ) * rot u = v n i := rfl
  have hr : r ≤ R₀ := (norm_lt_R hn hx.1).le
  have h₁ : ‖x-z‖ = R₀-r := by
    rw [← hx']
    change ‖(r : ℂ) * rot s - (R₀ : ℂ) * rot s‖ = _
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_rot, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
  have h₂ : ‖z-v n i‖ ≤ 2 := by
    rw [← hv]
    change ‖(R₀ : ℂ) * rot s - (R₀ : ℂ) * rot u‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R_pos hn)]
    have hclose : 2*|s-u| ≤ mesh n := by
      rw [abs_sub_comm]
      linarith only [hi]
    exact (mul_le_mul_of_nonneg_left ((rot_lip s u).trans hclose) (R_pos hn).le).trans (mesh_mul_R hn)
  refine ⟨i, ?_⟩
  have hh := norm_add_le (x-z) (z-v n i)
  rw [show (x-z)+(z-v n i) = x-v n i by abel, h₁] at hh
  linarith only [hh,h₂]

private lemma boundary_area {n : ℕ} (hn : 8 ≤ n) {x : ℂ} (hx : x ∈ cutRegion n)
    (hnear : R n - ‖x‖ ≤ 32768) :
    (volume (cell n x)).toReal ≤ 4*(40000*mesh n)*8 := by
  have hn' : 4 ≤ n := by omega
  obtain ⟨i,hi⟩ := near_vertex hn' hx
  let b := a n * (i:ℝ)
  let d := a n
  have hangle (k : ℤ) : b+d*k = a n*((i:ℝ)+k) := by dsimp [b,d]; ring
  have hdiff : x-v n i ≠ 0 := by
    intro he
    have hh := norm_lt_R hn' hx.1
    rw [sub_eq_zero.mp he, v, norm_mul, norm_rot, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (R_pos hn')] at hh
    exact (lt_irrefl _) hh
  have hsign := grid_projection_signs (a_pos hn') ((a_le hn').trans (by linarith [Real.pi_pos])) b hdiff
  have hf (k : ℤ) : proj (b+d*k) (x-v n i) ≠ 0 := by
    rw [hangle,proj_sub,(chord_proj (n := n) i k).1,sub_ne_zero]
    exact (mem_cut_iff hn' |>.1 hx).2 i k
  have hs (k : ℤ) {z : ℂ} (hz : z ∈ cell n x) :
      proj (b+d*k) (z-v n i) < 0 ↔ proj (b+d*k) (x-v n i) < 0 := by
    simp only [hangle,proj_sub,(chord_proj (n := n) i k).1,sub_lt_zero]
    exact cell_sign hn' hx hz i k
  have hd (z : ℂ) (hz : z ∈ cell n x) : ‖z-v n i‖ ≤ (40000 : ℝ) := by
    have h := norm_add_le (z-x) (x-v n i)
    rw [show (z-x)+(x-v n i) = z-v n i by abel] at h
    linarith only [h,cell_diameter hn hx hz,hi,hnear]
  have hb := thin_area hn hx (a_pos hn') (by norm_num) hsign.1 hsign.2 hf hs hd
  apply hb.trans
  have he : a n ≤ mesh n := by unfold mesh; linarith [a_pos hn']
  linarith only [he]

private lemma curvature_small_area {n : ℕ} (hn : 64 ≤ n) {x : ℂ}
    (hx : x ∈ cutRegion n) (h0 : (0 : ℂ) ∉ cell n x)
    (hsize : curvature (‖x‖ / R n) * window n < 4096) :
    (n : ℝ) * (volume (cell n x)).toReal ≤ 100000000000000 := by
  have hn' : 4 ≤ n := by omega
  let r := ‖x‖
  let ρ := r / R n
  let t := curvature ρ
  have hρ : 0 ≤ ρ := div_nonneg (norm_nonneg _) (R_pos hn').le
  have hρ' : ρ < 1 := (div_lt_one (R_pos hn')).2 (norm_lt_R hn' hx.1)
  have he : ρ * R n = r := div_mul_cancel₀ _ (R_pos hn').ne'
  have ht : 0 ≤ t := by
    unfold t curvature
    have hh : 0 ≤ 1 - ρ^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hρ'.le) (show 0 ≤ 1+ρ by linarith)]
    exact mul_nonneg hρ hh
  have htn : t * (n : ℝ) ≤ 65536 := calc
    _ ≤ t*(16*window n) := mul_le_mul_of_nonneg_left (n_le_window n) ht
    _ ≤ _ := by change t * window n < 4096 at hsize; linarith only [hsize]
  have hb : (volume (cell n x)).toReal ≤ 4*(40000*mesh n)*8 := by
    by_cases hhalf : ρ ≤ 1/2
    · have hsq : 0 ≤ (1/4:ℝ)-ρ^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ 1/2+ρ by linarith)]
      have hh : ρ ≤ 2*t := by
        dsimp only [t,curvature]
        nlinarith only [mul_nonneg hρ hsq,hρ]
      apply centre_area (by omega) hx h0
      calc
        ‖x‖ = ρ * R n := he.symm
        _ ≤ (2*t) * R n := mul_le_mul_of_nonneg_right hh (R_pos hn').le
        _ ≤ (2*t) * ((n:ℝ)/4) := mul_le_mul_of_nonneg_left (R_bounds hn').2 (by positivity)
        _ ≤ _ := by linarith only [htn]
    · have hnon := sub_nonneg.mpr hρ'.le
      have hh : 1-ρ ≤ 2*t := by
        have h₁ := mul_nonneg (show 0 ≤ 2*ρ-1 by linarith only [le_of_not_ge hhalf]) hnon
        have h₂ := mul_nonneg (mul_nonneg hρ hρ) hnon
        dsimp only [t,curvature]
        nlinarith only [h₁,h₂]
      apply boundary_area (by omega) hx
      calc
        R n - ‖x‖ = (1-ρ) * R n := by linarith only [he]
        _ ≤ (2*t) * R n := mul_le_mul_of_nonneg_right hh (R_pos hn').le
        _ ≤ (2*t) * ((n:ℝ)/4) := mul_le_mul_of_nonneg_left (R_bounds hn').2 (by positivity)
        _ ≤ _ := by linarith only [htn]
  have hmesh : (n : ℝ)*mesh n = 2*Real.pi := by
    have hnz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    unfold mesh a
    field_simp
  calc
    _ ≤ (n:ℝ) * (4*(40000*mesh n)*8) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by linarith only [hmesh,Real.pi_lt_four]

private lemma small_polygon_area {n : ℕ} (hn : 4 ≤ n) (hn' : n < 64)
    {x : ℂ} :
    (n : ℝ) * (volume (cell n x)).toReal ≤ 100000000000000 := by
  have hnR : (n : ℝ) ≤ 64 := by exact_mod_cast hn'.le
  have harea := rectangle_area (S := cell n x) 0 (X := 0) (Y := 0) (A := 16) (B := 16)
    (by norm_num) (by norm_num) (fun z hz => by
      have h := norm_lt_R hn (connectedComponentIn_subset _ _ hz).1
      have h' : ‖coord 0 z‖ ≤ 16 := by rw [coord_norm]; linarith [h,(R_bounds hn).2]
      simp only [sub_zero]
      exact ⟨(Complex.abs_re_le_norm _).trans h', (Complex.abs_im_le_norm _).trans h'⟩)
  have hh := mul_le_mul_of_nonneg_left harea (show 0 ≤ (n : ℝ) by positivity)
  linarith only [hh,hnR]

private lemma cell_upper {n : ℕ} (hn : 4 ≤ n) {x : ℂ}
    (hx : x ∈ cutRegion n) (h0 : (0 : ℂ) ∉ cell n x) :
    (n : ℝ) * (volume (cell n x)).toReal ≤ 100000000000000 := by
  by_cases hn' : 64 ≤ n
  · by_cases hs : 4096 ≤ curvature (‖x‖ / R n) * window n
    · exact bulk_area hn' hx hs
    · exact curvature_small_area hn' hx h0 (lt_of_not_ge hs)
  · exact small_polygon_area hn (by omega)

end PolygonCells

theorem OMA.solution : type_of% @OMA.S_mo_436753.main := by
  refine ⟨1/32, 100000000000000, by norm_num, by norm_num, ?_⟩
  intro n hn
  obtain ⟨B,hB,hBlo⟩ := PolygonCells.edge_lower hn
  obtain ⟨A,hA⟩ := (PolygonCells.finite_areas hn).isCompact.exists_isGreatest ⟨B,hB⟩
  refine ⟨A,hA,hBlo.trans (mul_le_mul_of_nonneg_left (hA.2 hB) (by positivity)), ?_⟩
  obtain ⟨x,hx,h0,rfl⟩ := hA.1
  exact PolygonCells.cell_upper hn hx h0
