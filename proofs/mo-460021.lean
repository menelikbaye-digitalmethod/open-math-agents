import OMAStatements.S_mo_460021
import Mathlib

namespace LongestArcCore

open Real Set Filter
open scoped Topology

noncomputable section

abbrev Point := ℝ × ℝ

def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

def turn (x : Point) : Point := (-x.2, x.1)

def rotate (e : Point) (t : ℝ) : Point :=
  (cos t * e.1 - sin t * e.2, cos t * e.2 + sin t * e.1)

lemma rotate_unit {e : Point} (he : dot e e = 1) (t : ℝ) :
    dot (rotate e t) (rotate e t) = 1 := by
  have h : dot (rotate e t) (rotate e t) = (cos t ^ 2 + sin t ^ 2) * dot e e := by
    simp only [dot, rotate]
    ring
  rw [h, cos_sq_add_sin_sq, he, mul_one]

lemma rotate_dot {e : Point} (he : dot e e = 1) (t : ℝ) :
    dot e (rotate e t) = cos t := by
  calc
    dot e (rotate e t) = cos t * dot e e := by simp only [dot, rotate]; ring
    _ = cos t := by rw [he, mul_one]

lemma dot_basis_sq (e u : Point) :
    dot e u ^ 2 + dot (turn e) u ^ 2 = dot e e * dot u u := by
  simp only [dot, turn]
  ring

lemma eq_rotate_of_coords {e u : Point} (he : dot e e = 1) {t : ℝ}
    (hc : dot e u = cos t) (hs : dot (turn e) u = sin t) : u = rotate e t := by
  have h1 : dot e u * e.1 - dot (turn e) u * e.2 = dot e e * u.1 := by
    simp only [dot, turn]
    ring
  have h2 : dot e u * e.2 + dot (turn e) u * e.1 = dot e e * u.2 := by
    simp only [dot, turn]
    ring
  rw [he, hc, hs, one_mul] at h1 h2
  exact Prod.ext h1.symm h2.symm

lemma unit_cap_iff {e u : Point} (he : dot e e = 1) {a : ℝ}
    (ha : 0 ≤ a) (hap : a ≤ π) :
    dot u u = 1 ∧ cos a ≤ dot e u ↔ ∃ t ∈ Icc (-a) a, u = rotate e t := by
  constructor
  · rintro ⟨hu, hcap⟩
    let x := dot e u
    let y := dot (turn e) u
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      dsimp [x, y]
      rw [dot_basis_sq, he, hu, mul_one]
    have hx : |x| ≤ 1 := by
      have h : x ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg y]
      simpa using sq_le_sq.mp h
    obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
    let b := arccos x
    have hb₀ : 0 ≤ b := arccos_nonneg _
    have hbπ : b ≤ π := arccos_le_pi _
    have hbc : cos b = x := cos_arccos hx₀ hx₁
    have hba : b ≤ a := by
      by_contra! h
      have hlt := cos_lt_cos_of_nonneg_of_le_pi ha hbπ h
      rw [hbc] at hlt
      exact (not_lt_of_ge hcap) hlt
    have hbs : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb₀ hbπ
    have hsq : sin b ^ 2 = y ^ 2 := by
      have h := sin_sq_add_cos_sq b
      rw [hbc] at h
      linarith
    by_cases hy : 0 ≤ y
    · refine ⟨b, ⟨by linarith, hba⟩, eq_rotate_of_coords he hbc.symm ?_⟩
      have hsabs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      simpa only [abs_of_nonneg hy, abs_of_nonneg hbs] using hsabs.symm
    · refine ⟨-b, ⟨by linarith, by linarith⟩, eq_rotate_of_coords he ?_ ?_⟩
      · simpa only [cos_neg] using hbc.symm
      · have hy' : y ≤ 0 := (lt_of_not_ge hy).le
        have hsabs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
        rw [abs_of_nonneg hbs, abs_of_nonpos hy'] at hsabs
        rw [sin_neg, hsabs, neg_neg]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨rotate_unit he t, ?_⟩
    rw [rotate_dot he, ← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hap (abs_le.mpr ht)

lemma competingFullCircle_longer {r a : ℝ} (hr : 0 < r)
    (ha : π / 2 < a) (hap : a < π) :
    2 * r * a < 2 * (r * (1 - cos a) / 2) * π := by
  have h := mul_lt_sin (x := a - π / 2) (by linarith) (by linarith)
  rw [sin_sub_pi_div_two] at h
  have h' := (div_lt_iff₀ pi_pos).mp (show (2 * (a - π / 2)) / π < -cos a by
    convert h using 1
    ring)
  have hscale : 2 * a < (1 - cos a) * π := by linarith
  calc
    2 * r * a = r * (2 * a) := by ring
    _ < r * ((1 - cos a) * π) := mul_lt_mul_of_pos_left hscale hr
    _ = _ := by ring

def axial (e : Point) (x y : ℝ) : Point := (x * e.1 - y * e.2, x * e.2 + y * e.1)

lemma axial_bound {F e : Point} {x y k M : ℝ} (hy : -k ≤ y ∧ y ≤ k)
    (hplus : dot F (axial e x k) ≤ M) (hminus : dot F (axial e x (-k)) ≤ M) :
    dot F (axial e x y) ≤ M := by
  have expand (t : ℝ) : dot F (axial e x t) = x * dot F e + t * dot F (turn e) := by
    simp only [dot, axial, turn]
    ring
  simp only [expand] at hplus hminus ⊢
  by_cases h : 0 ≤ dot F (turn e)
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy.2 h)).trans hplus
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hy.1 (le_of_not_ge h))).trans hminus

/-- Every direction in the competing circle lies on a slice of the original cap's convex hull. -/
lemma circle_inside_cap_slices {e u : Point} (he : dot e e = 1) (hu : dot u u = 1)
    {q : ℝ} (hq : -1 ≤ q ∧ q ≤ 1) :
    let d := (1 + q) / 2
    let s := (1 - q) / 2
    let x := d + s * dot e u
    let y := s * dot (turn e) u
    let k := √(1 - x ^ 2)
    q ≤ x ∧ -k ≤ y ∧ y ≤ k ∧
      (∀ t : ℝ, t ^ 2 = k ^ 2 → dot (axial e x t) (axial e x t) = 1 ∧
        dot e (axial e x t) = x) := by
  dsimp only
  let d := (1 + q) / 2
  let s := (1 - q) / 2
  let v := dot e u
  let w := dot (turn e) u
  let x := d + s * v
  let y := s * w
  let k := √(1 - x ^ 2)
  change q ≤ x ∧ -k ≤ y ∧ y ≤ k ∧ _
  have hd : 0 ≤ d := by dsimp [d]; linarith [hq.1]
  have hs : 0 ≤ s := by dsimp [s]; linarith [hq.2]
  have hds : d + s = 1 := by dsimp [d, s]; ring
  have hdsub : d - s = q := by dsimp [d, s]; ring
  have hvw : v ^ 2 + w ^ 2 = 1 := by
    dsimp [v, w]
    rw [dot_basis_sq, he, hu, mul_one]
  have hvabs : |v| ≤ 1 := by
    have h : v ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg w]
    simpa using sq_le_sq.mp h
  obtain ⟨hvlo, hvhi⟩ := abs_le.mp hvabs
  have hxlo : q ≤ x := by
    have h := mul_le_mul_of_nonneg_left hvlo hs
    dsimp [x]
    linarith
  have hsum : x ^ 2 + y ^ 2 ≤ 1 := by
    calc
      _ = d ^ 2 + 2 * d * s * v + s ^ 2 * (v ^ 2 + w ^ 2) := by dsimp [x, y]; ring
      _ ≤ d ^ 2 + 2 * d * s + s ^ 2 := by
        rw [hvw, mul_one]
        have h := mul_le_mul_of_nonneg_left hvhi (show 0 ≤ 2 * d * s by positivity)
        linarith
      _ = (d + s) ^ 2 := by ring
      _ = 1 := by rw [hds, one_pow]
  have hk : k ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hy : |y| ≤ k := by
    have h : y ^ 2 ≤ k ^ 2 := by linarith
    have hkn : 0 ≤ k := Real.sqrt_nonneg _
    simpa only [abs_of_nonneg hkn] using sq_le_sq.mp h
  refine ⟨hxlo, (abs_le.mp hy).1, (abs_le.mp hy).2, ?_⟩
  intro t ht
  have hnorm : dot (axial e x t) (axial e x t) = (x ^ 2 + t ^ 2) * dot e e := by
    simp only [dot, axial]
    ring
  have hproj : dot e (axial e x t) = x * dot e e := by
    simp only [dot, axial]
    ring
  rw [hnorm, hproj, he, mul_one, mul_one, ht, hk]
  exact ⟨by ring, rfl⟩

lemma chord_bounds {r a m : ℝ} (hr : 0 < r) (ha : 0 < a) (hap : a ≤ π) (hm : 0 < m) :
    (1 - (π / m) ^ 2 / 6) * (2 * r * a) ≤ 2 * m * r * sin (a / m) ∧
      2 * m * r * sin (a / m) ≤ 2 * r * a := by
  have hβ : 0 < a / m := div_pos ha hm
  have hb : a / m ≤ π / m := div_le_div_of_nonneg_right hap hm.le
  have hsq := pow_le_pow_left₀ hβ.le hb 2
  have h₁ : (a / m) * (1 - (π / m) ^ 2 / 6) ≤ sin (a / m) := by
    calc
      _ ≤ (a / m) * (1 - (a / m) ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ.le
      _ = a / m - (a / m) ^ 3 / 6 := by ring
      _ ≤ _ := sin_ge_sub_cube hβ.le
  have h₂ := sin_le hβ.le
  have h₃ : (2 * m * r) * (a / m) = 2 * r * a := by field_simp
  have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm.le) hr.le
  constructor
  · calc
      _ = ((2 * m * r) * (a / m)) * (1 - (π / m) ^ 2 / 6) := by rw [h₃, mul_comm]
      _ = (2 * m * r) * ((a / m) * (1 - (π / m) ^ 2 / 6)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hmul
  · rw [← h₃]
    exact mul_le_mul_of_nonneg_left h₂ hmul

lemma chord_above_diameter {a m : ℝ} (ha : 0 < a) (haπ : a ≤ π) (hm : 1 < m) :
    sin a < m * sin (a / m) := by
  have hm₀ : 0 < m := by linarith
  have hμ : 0 < 1 / m := by positivity
  have hμ₁ : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm₀).mpr hm)
  have h := strictConcaveOn_sin_Icc.2 ⟨ha.le, haπ⟩ ⟨le_rfl, pi_pos.le⟩
    ha.ne' hμ hμ₁ (by ring : 1 / m + (1 - 1 / m) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at h
  have harg : 1 / m * a = a / m := by ring
  have hleft : 1 / m * sin a = sin a / m := by ring
  rw [harg, hleft] at h
  simpa only [mul_comm] using (div_lt_iff₀ hm₀).mp h

lemma exists_right_gt_of_deriv_pos {f : ℝ → ℝ} {x d b : ℝ}
    (hderiv : HasDerivAt f d x) (hd : 0 < d) (hb : x < b) :
    ∃ t ∈ Ioo x b, f x < f t := by
  have hSlope := (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).2
  have hPos : ∀ᶠ t in 𝓝[>] x, 0 < slope f x t :=
    hSlope (isOpen_Ioi.mem_nhds hd)
  have hRight : ∀ᶠ t in 𝓝[>] x, x < t := self_mem_nhdsWithin
  have hUpper : ∀ᶠ t in 𝓝[>] x, t < b :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hb)
  obtain ⟨t, hrt, hbt, hst⟩ := (hRight.and (hUpper.and hPos)).exists
  refine ⟨t, ⟨hrt, hbt⟩, ?_⟩
  rw [slope_def_field] at hst
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hrt)).mp hst)

lemma thin_triangle_angle_data :
    let b := arctan (1 / 4)
    let s := √(17 : ℝ)
    0 < b ∧ b < π / 2 ∧ b < 1 / 4 ∧ cos b = 4 / s ∧ sin b = 1 / s := by
  dsimp only
  have hβ : 0 < arctan (1 / 4) := arctan_pos.mpr (by norm_num)
  have hβπ := arctan_lt_pi_div_two (1 / 4)
  have hb := lt_tan hβ hβπ
  rw [tan_arctan] at hb
  have hrad : √(1 + (1 / 4 : ℝ) ^ 2) = √(17 : ℝ) / 4 := by
    rw [show (1 + (1 / 4 : ℝ) ^ 2) = 17 / 16 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 17)]
    norm_num
  refine ⟨hβ, hβπ, hb, ?_, ?_⟩
  · rw [cos_arctan, hrad]
    ring
  · rw [sin_arctan, hrad]
    ring

/-- A circle tangent to the two slanted sides can beat all arcs with an endpoint at a base vertex. -/
lemma thin_triangle_strict_witness :
    ∃ a : ℝ, 0 < a ∧ a < π / 2 ∧
      0 < √(17 : ℝ) / 4 - cos a ∧
      8 * √(17 : ℝ) * arctan (1 / 4) < 2 * a / (√(17 : ℝ) / 4 - cos a) := by
  let s := √(17 : ℝ)
  let b := arctan (1 / 4)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  obtain ⟨hb₀, hbπ, hbtan, hbc, hbs⟩ := thin_triangle_angle_data
  change 0 < b at hb₀
  change b < π / 2 at hbπ
  change b < 1 / 4 at hbtan
  change cos b = 4 / s at hbc
  change sin b = 1 / s at hbs
  have hg (x : ℝ) : 0 < s / 4 - cos x := by
    have hs4 : 4 < s := by nlinarith [sq_nonneg (s - 4)]
    linarith [cos_le_one x]
  have hgb : s / 4 - cos b = 1 / (4 * s) := by
    rw [hbc]
    field_simp [hs.ne']
    nlinarith
  let f (x : ℝ) := 2 * x / (s / 4 - cos x)
  have hg' : HasDerivAt (fun x : ℝ => s / 4 - cos x) (sin b) b := by
    simpa using (hasDerivAt_cos b).const_sub (s / 4)
  have hf' : HasDerivAt f
      ((2 * (s / 4 - cos b) - 2 * b * sin b) / (s / 4 - cos b) ^ 2) b := by
    simpa [f] using ((hasDerivAt_id b).const_mul 2).fun_div hg' (hg b).ne'
  have hsign : 0 < (2 * (s / 4 - cos b) - 2 * b * sin b) / (s / 4 - cos b) ^ 2 := by
    refine div_pos ?_ (sq_pos_of_pos (hg b))
    rw [hgb, hbs]
    have heq : 2 * (1 / (4 * s)) - 2 * b * (1 / s) = 2 * (1 / 4 - b) / s := by ring
    rw [heq]
    positivity
  obtain ⟨a, ha, hal⟩ := exists_right_gt_of_deriv_pos hf' hsign hbπ
  have hbval : f b = 8 * s * b := by
    dsimp [f]
    rw [hgb]
    field_simp [hs.ne']
    ring
  exact ⟨a, hb₀.trans ha.1, ha.2, hg a, hbval ▸ hal⟩

def InBaseWedge (p : Point) : Prop := 0 ≤ p.2 ∧ 4 * p.2 ≤ p.1

lemma isClosed_baseWedge : IsClosed {p : Point | InBaseWedge p} := by
  have h₁ : IsClosed {p : Point | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h₂ : IsClosed {p : Point | 4 * p.2 ≤ p.1} :=
    isClosed_le (continuous_const.mul continuous_snd) continuous_fst
  exact h₁.inter h₂

lemma dot_baseWedge_lower {v w : Point} (hv : dot v v = 1) (hw : dot w w = 1)
    (hvW : InBaseWedge v) (hwW : InBaseWedge w) : 4 / √(17 : ℝ) ≤ dot v w := by
  let d := dot v w
  let k := dot (turn v) w
  have hd : 0 ≤ d := by
    dsimp [d, dot]
    exact add_nonneg (mul_nonneg (by linarith [hvW.1, hvW.2]) (by linarith [hwW.1, hwW.2]))
      (mul_nonneg hvW.1 hwW.1)
  have hdk : d ^ 2 + k ^ 2 = 1 := by
    dsimp [d, k]
    rw [dot_basis_sq, hv, hw, mul_one]
  have h₁ : 4 * k ≤ d := by
    have h := mul_le_mul_of_nonneg_left hwW.2 (show 0 ≤ v.1 by linarith [hvW.1, hvW.2])
    dsimp [d, k, dot, turn]
    nlinarith [mul_nonneg hvW.1 hwW.1,
      mul_nonneg hvW.1 (show 0 ≤ w.1 by linarith [hwW.1, hwW.2])]
  have h₂ : -(4 * k) ≤ d := by
    have h := mul_le_mul_of_nonneg_left hvW.2 (show 0 ≤ w.1 by linarith [hwW.1, hwW.2])
    dsimp [d, k, dot, turn]
    nlinarith [mul_nonneg hvW.1 hwW.1,
      mul_nonneg hwW.1 (show 0 ≤ v.1 by linarith [hvW.1, hvW.2])]
  have hSq : (4 * k) ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) h₁
  have hDsq : (4 : ℝ) ^ 2 ≤ (√(17 : ℝ) * d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
    nlinarith only [hdk, hSq]
  have hD := sq_le_sq.mp hDsq
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd)] at hD
  exact (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr (by simpa only [mul_comm] using hD)

lemma thin_wedge_arc_upper {a r : ℝ} (ha : 0 < a) (haπ : a ≤ π / 2) (hr : 0 < r)
    (hcos : 4 / √(17 : ℝ) ≤ cos a) (hchord : 2 * r * sin a ≤ 8) :
    2 * r * a ≤ 8 * √(17 : ℝ) * arctan (1 / 4) := by
  let b := arctan (1 / 4)
  obtain ⟨hb₀, hbπ, _, hbc, hbs⟩ := thin_triangle_angle_data
  change 0 < b at hb₀
  change b < π / 2 at hbπ
  change cos b = 4 / √(17 : ℝ) at hbc
  change sin b = 1 / √(17 : ℝ) at hbs
  have hab : a ≤ b := by
    by_contra! h
    rw [← hbc] at hcos
    exact (not_lt_of_ge hcos) (cos_lt_cos_of_nonneg_of_le_pi hb₀.le
      (haπ.trans (by linarith [pi_pos])) h)
  have hsin : (a / b) * sin b ≤ sin a := by
    have h := strictConcaveOn_sin_Icc.concaveOn.2
      (show b ∈ Icc 0 π from ⟨hb₀.le, hbπ.le.trans (by linarith [pi_pos])⟩)
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show 0 ≤ a / b by positivity) (show 0 ≤ 1 - a / b by
        exact sub_nonneg.mpr ((div_le_one hb₀).mpr hab))
      (show a / b + (1 - a / b) = 1 by ring)
    have heq : a / b * b = a := by field_simp [hb₀.ne']
    simpa only [smul_eq_mul, mul_zero, add_zero, sin_zero, heq] using h
  have hden : 0 < √(17 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsb := sin_pos_of_pos_of_lt_pi hb₀ (hbπ.trans (by linarith [pi_pos]))
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2 * r by positivity)
  have haux : (2 * r * a) * (sin b / b) ≤ 8 := by
    calc
      _ = (2 * r) * ((a / b) * sin b) := by ring
      _ ≤ _ := hmul.trans hchord
  have haux' := (le_div_iff₀ (div_pos hsb hb₀)).mpr haux
  calc
    2 * r * a ≤ 8 / (sin b / b) := haux'
    _ = _ := by
      rw [hbs]
      field_simp [hden.ne', hb₀.ne']
      ring

/-- A positive gap above the diameter gives upper and lower bounds on the radius and angle. -/
lemma compact_radius_angle_bounds {D F : ℝ} (hD : 0 < D) (hF : D < F) :
    ∃ R : ℝ, 0 < R ∧ ∀ {r a : ℝ}, 0 < r → 0 < a → a ≤ π → F ≤ 2 * r * a →
      (π / 2 ≤ a → 2 * r ≤ D) → (a ≤ π / 2 → 2 * r * sin a ≤ D) →
      F / (2 * π) ≤ r ∧ r ≤ R ∧ F / (2 * R) ≤ a := by
  have hF₀ := hD.trans hF
  let e := (1 - D / F) / 2
  have he₀ : 0 < e := by dsimp [e]; linarith [(div_lt_one hF₀).mpr hF]
  have he₁ : e ≤ 1 / 2 := by dsimp [e]; linarith [div_nonneg hD.le hF₀.le]
  have heπ : e < π / 2 := by linarith [Real.two_le_pi]
  have hs : 0 < sin e := sin_pos_of_pos_of_lt_pi he₀ (heπ.trans (by linarith [pi_pos]))
  have hGap : D < F * (1 - e ^ 2 / 6) := by
    have he2 : e ^ 2 ≤ e := by nlinarith [mul_nonneg he₀.le (show 0 ≤ 1 - e by linarith)]
    have heF : F * (2 * e) = F - D := by dsimp [e]; field_simp [hF₀.ne']
    calc
      D = F * (1 - 2 * e) := by linarith [mul_sub F 1 (2 * e)]
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hF₀
  let R := D / (2 * sin e)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro r a hr ha hap hlen hmajor hminor
  have hRadius : r ≤ R := by
    apply (le_div_iff₀ (show 0 < 2 * sin e by positivity)).mpr
    by_cases h : a ≤ π / 2
    · have haE : e ≤ a := by
        by_contra! hsmall
        have hsq := pow_le_pow_left₀ ha.le hsmall.le 2
        have hfac : 0 ≤ 1 - e ^ 2 / 6 := by
          have h := pow_le_pow_left₀ he₀.le he₁ 2
          linarith
        have hsina := sin_ge_sub_cube ha.le
        have hcompare : a * (1 - e ^ 2 / 6) ≤ sin a := by
          calc
            _ ≤ a * (1 - a ^ 2 / 6) := mul_le_mul_of_nonneg_left (by linarith) ha.le
            _ = a - a ^ 3 / 6 := by ring
            _ ≤ _ := hsina
        have hcontr : D < D := calc
          D < F * (1 - e ^ 2 / 6) := hGap
          _ ≤ (2 * r * a) * (1 - e ^ 2 / 6) := mul_le_mul_of_nonneg_right hlen hfac
          _ = (2 * r) * (a * (1 - e ^ 2 / 6)) := by ring
          _ ≤ (2 * r) * sin a := mul_le_mul_of_nonneg_left hcompare (by positivity)
          _ ≤ D := hminor h
        exact (lt_irrefl D) hcontr
      have hsin := monotoneOn_sin ⟨by linarith [pi_pos], heπ.le⟩
        ⟨by linarith [pi_pos], h⟩ haE
      nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2 * r by positivity), hminor h]
    · have hsin := sin_le_one e
      nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2 * r by positivity),
        hmajor (le_of_not_ge h)]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, hRadius, (div_le_iff₀ (by positivity)).mpr ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hap (show 0 ≤ 2 * r by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_right hRadius (show 0 ≤ 2 * a by positivity)]

/-- A flat circular cap lies below a tent whose base is its diameter chord. -/
lemma shallow_cap_under_tent {d h C x y : ℝ} (hd : 0 < d) (hh : 0 < h) (hC : 0 < C)
    (hScale : C * h = d ^ 2) (hy : 0 ≤ y)
    (hCircle : x ^ 2 + (C + y) ^ 2 = C ^ 2 + d ^ 2) :
    |x| ≤ d ∧ y / h + |x| / d ≤ 1 := by
  have hxsq : x ^ 2 ≤ d ^ 2 := by
    nlinarith only [hCircle, sq_nonneg y, mul_nonneg hC.le hy]
  have hx : |x| ≤ d := by simpa only [abs_of_pos hd] using sq_le_sq.mp hxsq
  have hprod : C * y ≤ d * (d - |x|) := by
    have h₁ : 2 * C * y ≤ d ^ 2 - x ^ 2 := by nlinarith only [hCircle, sq_nonneg y]
    have h₂ : d ^ 2 - x ^ 2 ≤ 2 * d * (d - |x|) := by
      nlinarith only [sq_nonneg (d - |x|), sq_abs x]
    linarith only [h₁.trans h₂]
  refine ⟨hx, ?_⟩
  have hDiv : C * (y / h + |x| / d) ≤ C := by
    have heq : C * (y / h + |x| / d) * (h * d) = C * y * d + C * h * |x| := by
      field_simp [hd.ne', hh.ne']
    have hDiv' : C * (y / h + |x| / d) * (h * d) ≤ C * (h * d) := by
      rw [heq]
      have hprod' := mul_le_mul_of_nonneg_right hprod hd.le
      calc
        _ ≤ (d * (d - |x|)) * d + C * h * |x| := add_le_add hprod' le_rfl
        _ = _ := by linear_combination (|x| - d) * hScale
    exact le_of_mul_le_mul_right hDiv' (mul_pos hh hd)
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hDiv) hC

abbrev Parameters := Point × (Point × (ℝ × ℝ))

def atParameter (p : Parameters) (s : ℝ) : Point :=
  let c := p.1
  let u := rotate p.2.1 (p.2.2.2 * s)
  let r := p.2.2.1
  (c.1 + r * u.1, c.2 + r * u.2)

lemma isClosed_arc_fits {K : Set Point} (hK : IsClosed K) :
    IsClosed {p : Parameters | ∀ s ∈ Icc (-1 : ℝ) 1, atParameter p s ∈ K} := by
  have heq : {p : Parameters | ∀ s ∈ Icc (-1 : ℝ) 1, atParameter p s ∈ K} =
      ⋂ s : Icc (-1 : ℝ) 1, (fun p => atParameter p s) ⁻¹' K := by
    ext p
    simp
  rw [heq]
  refine isClosed_iInter fun s => hK.preimage ?_
  unfold atParameter rotate
  fun_prop

end
end LongestArcCore

namespace LongestArcProof

open OMA.S_mo_460021 LongestArcCore Real Set

noncomputable section

abbrev Point := OMA.S_mo_460021.Point

def params (A : CircularArc) : Parameters := (A.center, A.middle, A.r, A.a)

lemma fits_iff {P : Point → Prop} (A : CircularArc) :
    Fits P A ↔ ∀ s ∈ Icc (-1 : ℝ) 1, P (atParameter (params A) s) := by
  have he : dot A.middle A.middle = 1 := by
    simpa only [dot, pow_two] using A.unit
  constructor
  · intro h s hs
    apply h (rotate A.middle (A.a * s))
    · simpa only [dot, pow_two] using rotate_unit he (A.a * s)
    · change cos A.a ≤ dot A.middle (rotate A.middle (A.a * s))
      rw [rotate_dot he, ← cos_abs (A.a * s)]
      apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) A.angle.2
      rw [abs_mul, abs_of_pos A.angle.1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr hs) A.angle.1.le
  · intro h u hu hcap
    have hunit : dot u u = 1 := by simpa only [dot, pow_two] using hu
    obtain ⟨t, ht, htu⟩ := (unit_cap_iff he A.angle.1.le A.angle.2).mp ⟨hunit, hcap⟩
    have hs : t / A.a ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨(le_div_iff₀ A.angle.1).mpr ?_, (div_le_iff₀ A.angle.1).mpr ?_⟩
      · simpa using ht.1
      · simpa using ht.2
    have hscale : A.a * (t / A.a) = t := by field_simp [A.angle.1.ne']
    simpa only [params, atParameter, hscale, ← htu] using h (t / A.a) hs

lemma fullCircleRadiusPos {a : ℝ} (ha : π / 2 < a) (hap : a ≤ π) :
    0 < 1 - cos a := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hap
    (show 0 < a by linarith [pi_pos])
  simpa only [cos_zero, sub_pos] using h

def fullCircleInCap (A : CircularArc) (ha : π / 2 < A.a) : CircularArc :=
  { center := (A.center.1 + (A.r * ((1 + cos A.a) / 2)) * A.middle.1,
      A.center.2 + (A.r * ((1 + cos A.a) / 2)) * A.middle.2)
    middle := (1, 0)
    unit := by norm_num
    r := A.r * (1 - cos A.a) / 2
    pos := div_pos (mul_pos A.pos (fullCircleRadiusPos ha A.angle.2)) (by norm_num)
    a := π
    angle := ⟨pi_pos, le_rfl⟩ }

lemma fullCircleInCap_fits {n : ℕ} (p : Fin n → Halfplane)
    {A : CircularArc} (ha : π / 2 < A.a) (hA : Fits (region p) A) :
    Fits (region p) (fullCircleInCap A ha) := by
  intro u hu _ i
  let e := A.middle
  let c := A.center
  let r := A.r
  let q := cos A.a
  let d := (1 + q) / 2
  let s := (1 - q) / 2
  let x := d + s * dot e u
  let y := s * dot (turn e) u
  let k := √(1 - x ^ 2)
  let F : Point := ((p i).1, (p i).2.1)
  let M := (p i).2.2
  have he : dot e e = 1 := by simpa only [e, dot, pow_two] using A.unit
  have hu' : dot u u = 1 := by simpa only [dot, pow_two] using hu
  have hq : -1 ≤ q ∧ q ≤ 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hslices := circle_inside_cap_slices he hu' hq
  change q ≤ x ∧ -k ≤ y ∧ y ≤ k ∧ _ at hslices
  have hEnds (t : ℝ) (ht : t ^ 2 = k ^ 2) :
      dot F c + r * dot F (axial e x t) ≤ M := by
    obtain ⟨htnorm, htproj⟩ := hslices.2.2.2 t ht
    change dot (axial e x t) (axial e x t) = 1 at htnorm
    change dot e (axial e x t) = x at htproj
    have hpoint := hA (axial e x t) (by simpa only [dot, pow_two] using htnorm)
      (by change q ≤ dot e (axial e x t); rw [htproj]; exact hslices.1) i
    change dot F (c.1 + r * (axial e x t).1, c.2 + r * (axial e x t).2) ≤ M at hpoint
    simp only [dot] at hpoint ⊢
    nlinarith only [hpoint]
  have hr : 0 < r := A.pos
  have hnormalize (t : ℝ) (h : dot F c + r * dot F (axial e x t) ≤ M) :
      dot F (axial e x t) ≤ (M - dot F c) / r :=
    (le_div_iff₀ hr).mpr (by linarith [mul_comm r (dot F (axial e x t))])
  have h := axial_bound ⟨hslices.2.1, hslices.2.2.1⟩
    (hnormalize k (hEnds k rfl)) (hnormalize (-k) (hEnds (-k) (by ring)))
  have h' := (le_div_iff₀ hr).mp h
  have hdecomp : axial e x y = (d * e.1 + s * u.1, d * e.2 + s * u.2) := by
    have h₁ : e.1 * e.1 + e.2 * e.2 = 1 := he
    apply Prod.ext
    · change x * e.1 - y * e.2 = d * e.1 + s * u.1
      dsimp [x, y, dot, turn]
      linear_combination (s * u.1) * h₁
    · change x * e.2 + y * e.1 = d * e.2 + s * u.2
      dsimp [x, y, dot, turn]
      linear_combination (s * u.2) * h₁
  rw [hdecomp] at h'
  change dot F (c.1 + r * d * e.1 + (r * (1 - q) / 2) * u.1,
    c.2 + r * d * e.2 + (r * (1 - q) / 2) * u.2) ≤ M
  have hrad : r * (1 - q) / 2 = r * s := by dsimp [s]; ring
  rw [hrad]
  simp only [dot] at h' ⊢
  nlinarith only [h']

lemma longest_major_or_full {n : ℕ} (p : Fin n → Halfplane)
    {A : CircularArc} (hA : Longest (region p) A) : A.a ≤ π / 2 ∨ A.a = π := by
  by_cases ha' : A.a ≤ π / 2
  · exact Or.inl ha'
  have ha := lt_of_not_ge ha'
  right
  by_contra hne
  have hlt : A.a < π := lt_of_le_of_ne A.angle.2 hne
  have hlonger := competingFullCircle_longer A.pos ha hlt
  exact (not_lt_of_ge (hA.2 (fullCircleInCap A ha) (fullCircleInCap_fits p ha hA.1))) hlonger

def sqDistance (x y : Point) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

lemma closed_region {n : ℕ} (p : Fin n → Halfplane) : IsClosed {z | region p z} := by
  have heq : {z | region p z} = ⋂ i, {z : Point | (p i).1 * z.1 + (p i).2.1 * z.2 ≤ (p i).2.2} := by
    ext z
    simp [region]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma compact_region {n : ℕ} (p : Fin n → Halfplane) (hP : SolidBounded (region p)) :
    IsCompact {z | region p z} := by
  obtain ⟨R, hR⟩ := hP.2
  refine (isCompact_Icc (a := (-|R|, -|R|)) (b := (|R|, |R|))).of_isClosed_subset
    (closed_region p) ?_
  intro z hz
  have h := hR z hz
  have hxSq : z.1 ^ 2 ≤ R ^ 2 := by nlinarith only [h, sq_nonneg z.2]
  have hySq : z.2 ^ 2 ≤ R ^ 2 := by nlinarith only [h, sq_nonneg z.1]
  have hx := abs_le.mp (sq_le_sq.mp hxSq)
  have hy := abs_le.mp (sq_le_sq.mp hySq)
  exact ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩

lemma diameter_region {n : ℕ} (p : Fin n → Halfplane) (hP : SolidBounded (region p)) :
    ∃ (x y : Point) (D : ℝ), region p x ∧ region p y ∧ 0 < D ∧ sqDistance x y = D ^ 2 ∧
      ∀ a b, region p a → region p b → sqDistance a b ≤ D ^ 2 := by
  let K := {z | region p z}
  have hK : IsCompact K := compact_region p hP
  obtain ⟨z, ρ, hρ, hz⟩ := hP.1
  have hzP : z ∈ K := hz z (by simpa using sq_pos_of_pos hρ)
  let w : Point := (z.1 + ρ / 2, z.2)
  have hwP : w ∈ K := by
    apply hz w
    dsimp [w]
    nlinarith only [sq_pos_of_pos hρ]
  have hsep : 0 < sqDistance z w := by
    dsimp [sqDistance, w]
    nlinarith only [sq_pos_of_pos hρ]
  obtain ⟨xy, hxy, hmax⟩ := (hK.prod hK).exists_isMaxOn
    (show (K ×ˢ K).Nonempty from ⟨(z, z), hzP, hzP⟩)
    (f := fun s : Point × Point => sqDistance s.1 s.2) (by unfold sqDistance; fun_prop)
  have hpos : 0 < sqDistance xy.1 xy.2 :=
    hsep.trans_le (hmax (show (z, w) ∈ K ×ˢ K from ⟨hzP, hwP⟩))
  let D := √(sqDistance xy.1 xy.2)
  have hDs : sqDistance xy.1 xy.2 = D ^ 2 := (Real.sq_sqrt hpos.le).symm
  refine ⟨xy.1, xy.2, D, hxy.1, hxy.2, Real.sqrt_pos.2 hpos, hDs, ?_⟩
  intro a b ha hb
  rw [← hDs]
  exact hmax (show (a, b) ∈ K ×ˢ K from ⟨ha, hb⟩)

lemma area_convex_region {n : ℕ} (p : Fin n → Halfplane) : Convex ℝ {z | region p z} := by
  intro x hx y hy a b ha hb hab i
  change region p x at hx
  change region p y at hy
  have h₁ := mul_le_mul_of_nonneg_left (hx i) ha
  have h₂ := mul_le_mul_of_nonneg_left (hy i) hb
  have h₃ := congrArg (fun t : ℝ => t * (p i).2.2) hab
  change (p i).1 * (a * x.1 + b * y.1) + (p i).2.1 * (a * x.2 + b * y.2) ≤ (p i).2.2
  nlinarith only [h₁, h₂, h₃]

def atAngle (A : CircularArc) (t : ℝ) : Point :=
  (A.center.1 + A.r * (rotate A.middle t).1,
    A.center.2 + A.r * (rotate A.middle t).2)

lemma fits_atAngle {P : Point → Prop} {A : CircularArc} (hA : Fits P A) {t : ℝ}
    (ht : |t| ≤ A.a) : P (atAngle A t) := by
  have he : dot A.middle A.middle = 1 := by
    simpa only [dot, pow_two] using A.unit
  apply hA (rotate A.middle t)
  · simpa only [dot, pow_two] using rotate_unit he t
  · change cos A.a ≤ dot A.middle (rotate A.middle t)
    rw [rotate_dot he, ← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) A.angle.2 ht

lemma anglePair_sqDistance (A : CircularArc) (t : ℝ) :
    sqDistance (atAngle A t) (atAngle A (-t)) = (2 * A.r * sin t) ^ 2 := by
  calc
    _ = (2 * A.r * sin t) ^ 2 * (A.middle.1 ^ 2 + A.middle.2 ^ 2) := by
      simp only [sqDistance, atAngle, rotate, cos_neg, sin_neg]
      ring
    _ = _ := by rw [A.unit, mul_one]

lemma anglePair_bound {P : Point → Prop} {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a b, P a → P b → sqDistance a b ≤ D ^ 2)
    {A : CircularArc} (hA : Fits P A) {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ A.a) :
    2 * A.r * sin t ≤ D := by
  have h := diam _ _ (fits_atAngle hA (t := t) (by simpa only [abs_of_nonneg ht] using hta))
    (fits_atAngle hA (t := -t) (by simpa only [abs_neg, abs_of_nonneg ht] using hta))
  rw [anglePair_sqDistance] at h
  have hsin := sin_nonneg_of_nonneg_of_le_pi ht (hta.trans A.angle.2)
  have htotal : 0 ≤ 2 * A.r * sin t := mul_nonneg (mul_nonneg (by norm_num) A.pos.le) hsin
  simpa only [abs_of_nonneg htotal, abs_of_nonneg hD] using sq_le_sq.mp h

lemma abs_coord_bounds {x : Point} {R : ℝ} (h : x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2) :
    |x.1| ≤ |R| ∧ |x.2| ≤ |R| := by
  exact ⟨sq_le_sq.mp (by nlinarith only [h, sq_nonneg x.2]),
    sq_le_sq.mp (by nlinarith only [h, sq_nonneg x.1])⟩

lemma exists_max_arc {n : ℕ} (p : Fin n → Halfplane) {D : ℝ} (hD : 0 < D)
    (diam : ∀ a b, region p a → region p b → sqDistance a b ≤ D ^ 2)
    (regionBound : ∃ B, ∀ z, region p z → z.1 ^ 2 + z.2 ^ 2 ≤ B ^ 2)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (fun x : ℝ × ℝ => f x.1 x.2))
    (hLen : ∀ A : CircularArc, f A.r A.a ≤ length A)
    (witness : ∃ A : CircularArc, Fits (region p) A ∧ D < f A.r A.a) :
    ∃ A : CircularArc, Fits (region p) A ∧
      ∀ C : CircularArc, Fits (region p) C → f C.r C.a ≤ f A.r A.a := by
  obtain ⟨A₀, hA₀, hA₀D⟩ := witness
  let F₀ := f A₀.r A₀.a
  have hF₀ : 0 < F₀ := hD.trans hA₀D
  obtain ⟨B, hB⟩ := regionBound
  obtain ⟨R, hR, hBounds⟩ := compact_radius_angle_bounds hD hA₀D
  let rmin := F₀ / (2 * π)
  let amin := F₀ / (2 * R)
  have hrmin : 0 < rmin := by dsimp [rmin]; positivity
  have hamin : 0 < amin := by dsimp [amin]; positivity
  let Cbound := |B| + R
  let box : Set Parameters :=
    Icc (-Cbound, -Cbound) (Cbound, Cbound) ×ˢ
    (Icc (-1, -1) (1, 1) ×ˢ (Icc rmin R ×ˢ Icc amin π))
  have hBox : IsCompact box := by
    unfold box
    exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let FitsSet : Set Parameters := {v | ∀ s ∈ Icc (-1 : ℝ) 1, region p (atParameter v s)}
  let UnitSet : Set Parameters := {v | v.2.1.1 ^ 2 + v.2.1.2 ^ 2 = 1}
  let objective (v : Parameters) := f v.2.2.1 v.2.2.2
  let LevelSet : Set Parameters := {v | F₀ ≤ objective v}
  let feasible := box ∩ (FitsSet ∩ (UnitSet ∩ LevelSet))
  have hcont : Continuous objective := hf.comp (by fun_prop)
  have hfeas : IsCompact feasible := by
    apply hBox.inter_right
    exact (isClosed_arc_fits (closed_region p)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const hcont))
  have hmem {A : CircularArc} (hA : Fits (region p) A) (hAbove : F₀ ≤ f A.r A.a) :
      params A ∈ feasible := by
    have hLength : F₀ ≤ 2 * A.r * A.a := hAbove.trans (hLen A)
    obtain ⟨hMinR, hMaxR, hMinA⟩ := hBounds A.pos A.angle.1 A.angle.2 hLength
      (fun h => by simpa only [sin_pi_div_two, mul_one] using
        (anglePair_bound hD.le diam hA (t := π / 2) pi_div_two_pos.le h))
      (fun _ => anglePair_bound hD.le diam hA A.angle.1.le le_rfl)
    have hmid := fits_atAngle hA (show |(0 : ℝ)| ≤ A.a by simpa using A.angle.1.le)
    have hcenter := abs_coord_bounds (hB _ hmid)
    have hmiddir := abs_coord_bounds (show A.middle.1 ^ 2 + A.middle.2 ^ 2 ≤ (1 : ℝ) ^ 2 by simp [A.unit])
    have hcx : |A.center.1| ≤ Cbound := by
      have h := hcenter.1
      simp only [atAngle, rotate, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero] at h
      have hmul : |A.r * A.middle.1| ≤ R := by
        rw [abs_mul, abs_of_pos A.pos]
        simpa only [abs_one, mul_one] using
          (mul_le_mul_of_nonneg_left hmiddir.1 A.pos.le).trans (by simpa using hMaxR)
      calc
        _ = |(A.center.1 + A.r * A.middle.1) - (A.r * A.middle.1)| := by congr 1; ring
        _ ≤ |A.center.1 + A.r * A.middle.1| + |A.r * A.middle.1| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
            (A.center.1 + A.r * A.middle.1) (-(A.r * A.middle.1))
        _ ≤ _ := add_le_add h hmul
    have hcy : |A.center.2| ≤ Cbound := by
      have h := hcenter.2
      simp only [atAngle, rotate, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero] at h
      have hmul : |A.r * A.middle.2| ≤ R := by
        rw [abs_mul, abs_of_pos A.pos]
        simpa only [abs_one, mul_one] using
          (mul_le_mul_of_nonneg_left hmiddir.2 A.pos.le).trans (by simpa using hMaxR)
      calc
        _ = |(A.center.2 + A.r * A.middle.2) - (A.r * A.middle.2)| := by congr 1; ring
        _ ≤ |A.center.2 + A.r * A.middle.2| + |A.r * A.middle.2| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
            (A.center.2 + A.r * A.middle.2) (-(A.r * A.middle.2))
        _ ≤ _ := add_le_add h hmul
    have hx := abs_le.mp hcx
    have hy := abs_le.mp hcy
    have hx' := abs_le.mp (by simpa only [abs_one] using hmiddir.1)
    have hy' := abs_le.mp (by simpa only [abs_one] using hmiddir.2)
    exact ⟨⟨⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩, ⟨⟨⟨hx'.1, hy'.1⟩, ⟨hx'.2, hy'.2⟩⟩,
      ⟨⟨hMinR, hMaxR⟩, ⟨hMinA, A.angle.2⟩⟩⟩⟩, (fits_iff A).mp hA, A.unit, hAbove⟩
  obtain ⟨v, hv, hbest⟩ := hfeas.exists_isMaxOn ⟨params A₀, hmem hA₀ le_rfl⟩ hcont.continuousOn
  let A : CircularArc := ⟨v.1, v.2.1, hv.2.2.1, v.2.2.1, hrmin.trans_le hv.1.2.2.1.1,
    v.2.2.2, ⟨hamin.trans_le hv.1.2.2.2.1, hv.1.2.2.2.2⟩⟩
  refine ⟨A, (fits_iff A).mpr (?_ : ∀ s ∈ Icc (-1 : ℝ) 1, region p (atParameter v s)), ?_⟩
  · exact hv.2.1
  · intro C hC
    by_cases hvalue : F₀ ≤ f C.r C.a
    · exact hbest (hmem hC hvalue)
    · exact (lt_of_not_ge hvalue).le.trans hv.2.2.2

lemma cheb_eval_cos (θ : ℝ) (m : ℕ) : cheb (cos θ) m = cos ((m : ℝ) * θ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h₀ h₁ =>
      rw [cheb, h₁, h₀]
      let x : ℝ := ((n + 1 : ℕ) : ℝ) * θ
      have hx₀ : (n : ℝ) * θ = x - θ := by dsimp [x]; push_cast; ring
      have hx₂ : ((n + 2 : ℕ) : ℝ) * θ = x + θ := by dsimp [x]; push_cast; ring
      change 2 * cos θ * cos x - cos ((n : ℝ) * θ) = _
      rw [hx₀, hx₂, cos_add, cos_sub]
      ring

def chordObjective (m : ℕ) (r a : ℝ) : ℝ := 2 * (m : ℝ) * r * sin (a / m)

def chordData (m : ℕ) (A : CircularArc) : ChordData :=
  ⟨A.center, A.middle, A.r, cos (A.a / m), sin (A.a / m)⟩

lemma chordData_admissible {P : Point → Prop} {A : CircularArc} (hA : Fits P A)
    {m : ℕ} (hm : 2 ≤ m) : admissible P m (chordData m A) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ha := A.angle
  have hβ : 0 < A.a / (m : ℝ) := div_pos ha.1 hm₀
  have hπm : π / (m : ℝ) < π := (div_lt_iff₀ hm₀).mpr (by
    nlinarith [mul_pos pi_pos (sub_pos.mpr hm₁)])
  have hβπ : A.a / (m : ℝ) < π := (div_le_div_of_nonneg_right ha.2 hm₀.le).trans_lt hπm
  have hcos := cos_le_cos_of_nonneg_of_le_pi hβ.le hπm.le
    (div_le_div_of_nonneg_right ha.2 hm₀.le)
  refine ⟨A.unit, A.pos, sin_pos_of_pos_of_lt_pi hβ hβπ, cos_sq_add_sin_sq _, hcos, ?_⟩
  change capFits P A.center A.middle A.r (cheb (cos (A.a / (m : ℝ))) m)
  rw [cheb_eval_cos, show (m : ℝ) * (A.a / (m : ℝ)) = A.a by field_simp [hm₀.ne']]
  exact hA

lemma recoverChordData {P : Point → Prop} {m : ℕ} (hm : 2 ≤ m) {B : ChordData}
    (hB : admissible P m B) : ∃ A : CircularArc, Fits P A ∧ A.center = B.center ∧
      A.middle = B.middle ∧ A.r = B.r ∧ cos (A.a / m) = B.t ∧ sin (A.a / m) = B.s ∧
      chordObjective m A.r A.a = score m B := by
  obtain ⟨hu, hr, hs, hsq, ht, hfits⟩ := hB
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have htAbs : |B.t| < 1 := by
    have h : B.t ^ 2 < (1 : ℝ) ^ 2 := by nlinarith only [hsq, sq_pos_of_pos hs]
    simpa using sq_lt_sq.mp h
  let b := arccos B.t
  have hcos : cos b = B.t := cos_arccos (abs_lt.mp htAbs).1.le (abs_lt.mp htAbs).2.le
  have hb₀ : 0 < b := arccos_pos.mpr (abs_lt.mp htAbs).2
  have hbπ : b ≤ π := arccos_le_pi _
  have hb : b ≤ π / (m : ℝ) := by
    by_contra! h
    have hlt := cos_lt_cos_of_nonneg_of_le_pi (div_nonneg pi_pos.le hm₀.le) hbπ h
    rw [hcos] at hlt
    exact (not_lt_of_ge ht) hlt
  have hsin : sin b = B.s := by
    have h := sin_sq_add_cos_sq b
    rw [hcos] at h
    have heq : sin b ^ 2 = B.s ^ 2 := by linarith
    simpa only [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hb₀.le hbπ), abs_of_pos hs] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp heq
  have hangle : 0 < (m : ℝ) * b ∧ (m : ℝ) * b ≤ π :=
    ⟨mul_pos hm₀ hb₀, by simpa only [mul_comm] using (le_div_iff₀ hm₀).mp hb⟩
  let A : CircularArc := ⟨B.center, B.middle, hu, B.r, hr, (m : ℝ) * b, hangle⟩
  have hd : A.a / (m : ℝ) = b := by dsimp [A]; field_simp [hm₀.ne']
  have haf : Fits P A := by
    change capFits P B.center B.middle B.r (cos ((m : ℝ) * b))
    rwa [← cheb_eval_cos, hcos]
  refine ⟨A, haf, rfl, rfl, rfl, hd.symm ▸ hcos, hd.symm ▸ hsin, ?_⟩
  simp only [chordObjective, hd, hsin, score, A]

lemma chord_max_from_best {P : Point → Prop} {m : ℕ} (hm : 2 ≤ m) {A : CircularArc}
    (hA : Fits P A) (hbest : ∀ C : CircularArc, Fits P C →
      chordObjective m C.r C.a ≤ chordObjective m A.r A.a) :
    ∃ B : ChordData, admissible P m B ∧
      (∀ C : ChordData, admissible P m C → score m C ≤ score m B) ∧
      ∃ C : CircularArc, Fits P C ∧ C.center = B.center ∧ C.middle = B.middle ∧ C.r = B.r ∧
        cos (C.a / m) = B.t ∧ sin (C.a / m) = B.s ∧ score m B ≤ length C ∧
        ∀ E : CircularArc, Fits P E → (1 - (π / m) ^ 2 / 6) * length E ≤ score m B := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let B := chordData m A
  have hScore : score m B = chordObjective m A.r A.a := rfl
  refine ⟨B, chordData_admissible hA hm, ?_, A, hA, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro C hC
    obtain ⟨E, hE, _, _, _, _, _, hEscore⟩ := recoverChordData hm hC
    rw [← hEscore, hScore]
    exact hbest E hE
  · rw [hScore]
    exact (chord_bounds A.pos A.angle.1 A.angle.2 hm₀).2
  · intro E hE
    rw [hScore]
    exact (chord_bounds E.pos E.angle.1 E.angle.2 hm₀).1.trans (hbest E hE)

def triangleHalfplanes : Fin 3 → Halfplane := ![(0, -1, 0), (1, 4, 4), (-1, 4, 4)]

lemma region_triangle (x : Point) : region triangleHalfplanes x ↔ thinTriangle x := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [triangleHalfplanes] at h₀ h₁ h₂
    exact ⟨h₀, h₁, by linarith only [h₂]⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · simpa [triangleHalfplanes] using h₀
    · simpa [triangleHalfplanes] using h₁
    · simp [triangleHalfplanes]
      linarith only [h₂]

lemma triangle_bounds {x : Point} (hx : thinTriangle x) :
    0 ≤ x.2 ∧ x.2 ≤ 1 ∧ |x.1| ≤ 4 := by
  obtain ⟨h₀, h₁, h₂⟩ := hx
  exact ⟨h₀, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma triangle_solidBounded : SolidBounded (region triangleHalfplanes) := by
  constructor
  · refine ⟨(0, 1 / 2), 1 / 8, by norm_num, ?_⟩
    intro x hx
    apply (region_triangle x).mpr
    change (x.1 - 0) ^ 2 + (x.2 - 1 / 2) ^ 2 < (1 / 8 : ℝ) ^ 2 at hx
    have hx₀ : |x.1| < 1 / 8 := by
      have h : x.1 ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith only [hx, sq_nonneg (x.2 - 1 / 2)]
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] using sq_lt_sq.mp h
    have hx₁ : |x.2 - 1 / 2| < 1 / 8 := by
      have h : (x.2 - 1 / 2) ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith only [hx, sq_nonneg x.1]
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] using sq_lt_sq.mp h
    obtain ⟨hl, hh⟩ := abs_lt.mp hx₀
    obtain ⟨hl', hh'⟩ := abs_lt.mp hx₁
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨5, fun x hx => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := triangle_bounds ((region_triangle x).mp hx)
    have h₃ : x.1 ^ 2 ≤ (4 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using h₂)
    have h₄ := pow_le_pow_left₀ h₀ h₁ 2
    nlinarith only [h₃, h₄]

lemma triangle_radius_witness : ∃ A : CircularArc, Fits thinTriangle A ∧
    8 * √(17 : ℝ) * arctan (1 / 4) < length A := by
  obtain ⟨a, ha₀, hap, hd, hscore⟩ := thin_triangle_strict_witness
  let r := 1 / (√(17 : ℝ) / 4 - cos a)
  have hr : 0 < r := by dsimp [r]; positivity
  let A : CircularArc := ⟨(0, -(r * cos a)), (0, 1), by norm_num, r, hr,
    a, ha₀, hap.le.trans (by linarith [pi_pos])⟩
  have centerEq : -(r * cos a) = 1 - r * √(17 : ℝ) / 4 := by
    have hn : r * (√(17 : ℝ) / 4 - cos a) = 1 := one_div_mul_cancel hd.ne'
    linarith only [hn]
  refine ⟨A, ?_, ?_⟩
  · intro u hu hcap
    change cos a ≤ 0 * u.1 + 1 * u.2 at hcap
    have h₀ : cos a ≤ u.2 := by simpa using hcap
    have h₁ : u.1 + 4 * u.2 ≤ √(17 : ℝ) := by
      have hs : (u.1 + 4 * u.2) ^ 2 ≤ (√(17 : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        nlinarith only [hu, sq_nonneg (4 * u.1 - u.2)]
      exact (le_abs_self _).trans (by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hs)
    have h₂ : -u.1 + 4 * u.2 ≤ √(17 : ℝ) := by
      have hs : (-u.1 + 4 * u.2) ^ 2 ≤ (√(17 : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        nlinarith only [hu, sq_nonneg (4 * u.1 + u.2)]
      exact (le_abs_self _).trans (by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hs)
    have h₃ := mul_le_mul_of_nonneg_left h₀ hr.le
    have h₄ := mul_le_mul_of_nonneg_left h₁ hr.le
    have h₅ := mul_le_mul_of_nonneg_left h₂ hr.le
    change 0 ≤ -(r * cos a) + r * u.2 ∧
      0 + r * u.1 + 4 * (-(r * cos a) + r * u.2) ≤ 4 ∧
      -(0 + r * u.1) + 4 * (-(r * cos a) + r * u.2) ≤ 4
    refine ⟨by linarith only [h₃], ?_, ?_⟩ <;> rw [centerEq]
    · nlinarith only [h₄]
    · nlinarith only [h₅]
  · change 8 * √(17 : ℝ) * arctan (1 / 4) < 2 * r * a
    convert hscore using 1
    dsimp [r]
    ring

lemma triangle_witness_above_eight : ∃ A : CircularArc, Fits thinTriangle A ∧ 8 < length A := by
  obtain ⟨A, hA, hlen⟩ := triangle_radius_witness
  obtain ⟨hb, _, _, _, hsin⟩ := thin_triangle_angle_data
  have h := sin_lt hb
  rw [hsin] at h
  have hsqrt : 0 < √(17 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hmul := (div_lt_iff₀ hsqrt).mp h
  exact ⟨A, hA, (by nlinarith only [hmul] : (8 : ℝ) < 8 * √(17 : ℝ) * arctan (1 / 4)).trans hlen⟩

lemma full_triangle_length {A : CircularArc} (hA : Fits thinTriangle A) (ha : A.a = π) :
    length A ≤ π := by
  have hu : |A.middle.2| ≤ 1 := by
    have h := abs_coord_bounds (R := 1) (by linarith only [A.unit] :
      A.middle.1 ^ 2 + A.middle.2 ^ 2 ≤ 1 ^ 2)
    simpa only [abs_one] using h.2
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  have hp := hA (0, 1) (by norm_num) (by simpa only [ha, cos_pi, mul_zero, mul_one, zero_add] using hu₀)
  have hm := hA (0, -1) (by norm_num) (by
    simp only [ha, cos_pi, mul_zero, mul_neg, mul_one, zero_add]
    linarith only [hu₁])
  have hp' := (triangle_bounds hp).2.1
  have hm' := (triangle_bounds hm).1
  change A.center.2 + A.r * 1 ≤ 1 at hp'
  change 0 ≤ A.center.2 + A.r * (-1) at hm'
  unfold length
  rw [ha]
  exact (by nlinarith only [hp', hm'] : 2 * A.r ≤ 1) |> fun h => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h pi_pos.le

def signedSecant (A : CircularArc) (σ ρ t : ℝ) : Point :=
  let e := rotate A.middle (σ * (A.a - t))
  (ρ * σ * e.2, -σ * e.1)

lemma signedSecant_cont (A : CircularArc) (σ ρ : ℝ) : Continuous (signedSecant A σ ρ) := by
  unfold signedSecant rotate
  fun_prop

lemma signedSecant_unit (A : CircularArc) {σ ρ : ℝ} (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (t : ℝ) :
    dot (signedSecant A σ ρ t) (signedSecant A σ ρ t) = 1 := by
  have hu : dot A.middle A.middle = 1 := by simpa only [dot, pow_two] using A.unit
  have hv := rotate_unit hu (σ * (A.a - t))
  let e := rotate A.middle (σ * (A.a - t))
  change dot e e = 1 at hv
  change (ρ * σ * e.2) * (ρ * σ * e.2) + (-σ * e.1) * (-σ * e.1) = 1
  calc
    _ = ρ ^ 2 * σ ^ 2 * e.2 ^ 2 + σ ^ 2 * e.1 ^ 2 := by ring
    _ = _ := by rw [hρ, hσ]; simpa only [dot, pow_two, one_mul, add_comm] using hv

lemma dot_rotate_rotate {e : Point} (he : dot e e = 1) (s t : ℝ) :
    dot (rotate e s) (rotate e t) = cos (s - t) := by
  calc
    _ = cos (s - t) * dot e e := by simp only [dot, rotate, cos_sub]; ring
    _ = _ := by rw [he, mul_one]

lemma signedSecant_cos (A : CircularArc) {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ^ 2 = 1) :
    dot (signedSecant A σ ρ 0) (signedSecant A σ ρ A.a) = cos A.a := by
  have hu : dot A.middle A.middle = 1 := by simpa only [dot, pow_two] using A.unit
  have hh : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let e := rotate A.middle (σ * (A.a - 0))
  let v := rotate A.middle (σ * (A.a - A.a))
  have hv : dot e v = cos A.a := by
    dsimp [e, v]
    rw [dot_rotate_rotate hu]
    rcases hσ with rfl | rfl <;> simp [neg_mul]
  change (ρ * σ * e.2) * (ρ * σ * v.2) + (-σ * e.1) * (-σ * v.1) = cos A.a
  calc
    _ = ρ ^ 2 * σ ^ 2 * (e.2 * v.2) + σ ^ 2 * (e.1 * v.1) := by ring
    _ = _ := by rw [hρ, hh]; simpa only [dot, one_mul, add_comm] using hv

lemma signedSecant_displacement (A : CircularArc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ρ t : ℝ) :
    let x := atAngle A (σ * (A.a - 2 * t))
    let z := atAngle A (σ * A.a)
    let d := signedSecant A σ ρ t
    ρ * (x.1 - z.1) = (2 * A.r * sin t) * d.1 ∧
    x.2 - z.2 = (2 * A.r * sin t) * d.2 := by
  let b := σ * (A.a - t)
  have h₁ : σ * (A.a - 2 * t) = b - σ * t := by dsimp [b]; ring
  have h₂ : σ * A.a = b + σ * t := by dsimp [b]; ring
  dsimp only [atAngle]
  rw [h₁, h₂]
  change _ = (2 * A.r * sin t) * (ρ * σ * (rotate A.middle b).2) ∧
    _ = (2 * A.r * sin t) * (-σ * (rotate A.middle b).1)
  rcases hσ with rfl | rfl <;>
    simp only [rotate, cos_add, cos_sub, sin_add, sin_sub, one_mul, neg_mul, cos_neg, sin_neg] <;>
    constructor <;> ring

lemma baseVertex_upper {A : CircularArc} (hA : Fits thinTriangle A) (ha : A.a ≤ π / 2)
    {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (hv : atAngle A (σ * A.a) = (-4 * ρ, 0)) :
    length A ≤ 8 * √(17 : ℝ) * arctan (1 / 4) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hρ2 : ρ ^ 2 = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hstep {t : ℝ} (ht : t ∈ Ioc 0 A.a) : InBaseWedge (signedSecant A σ ρ t) ∧
      (2 * A.r * sin t) * ((signedSecant A σ ρ t).1 + 4 * (signedSecant A σ ρ t).2) ≤ 8 := by
    let x := atAngle A (σ * (A.a - 2 * t))
    have habs : |σ * (A.a - 2 * t)| ≤ A.a := by
      have h : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, h, one_mul]
      exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨hx₀, hx₁, hx₂⟩ := fits_atAngle hA habs
    change 0 ≤ x.2 at hx₀
    change x.1 + 4 * x.2 ≤ 4 at hx₁
    change -x.1 + 4 * x.2 ≤ 4 at hx₂
    obtain ⟨hd₁, hd₂⟩ := signedSecant_displacement A hσ ρ t
    change ρ * (x.1 - (atAngle A (σ * A.a)).1) = _ at hd₁
    change x.2 - (atAngle A (σ * A.a)).2 = _ at hd₂
    rw [hv] at hd₁ hd₂
    let d := signedSecant A σ ρ t
    let s := 2 * A.r * sin t
    have hs : 0 < s := by
      have hsin := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (ha.trans_lt (by linarith [pi_pos])))
      dsimp [s]
      exact mul_pos (mul_pos (by norm_num) A.pos) hsin
    have hd₁' : ρ * x.1 + 4 = s * d.1 := by
      change ρ * (x.1 - -4 * ρ) = s * d.1 at hd₁
      nlinarith only [hd₁, hρ2]
    have hd₂' : x.2 = s * d.2 := by simpa only [sub_zero] using hd₂
    have hleft : 4 * x.2 ≤ ρ * x.1 + 4 := by
      rcases hρ with rfl | rfl <;> nlinarith only [hx₁, hx₂]
    have hright : ρ * x.1 + 4 + 4 * x.2 ≤ 8 := by
      rcases hρ with rfl | rfl <;> nlinarith only [hx₁, hx₂]
    change (0 ≤ d.2 ∧ 4 * d.2 ≤ d.1) ∧ s * (d.1 + 4 * d.2) ≤ 8
    rw [hd₂', hd₁'] at hleft hright
    rw [hd₂'] at hx₀
    refine ⟨⟨nonneg_of_mul_nonneg_right hx₀ hs, ?_⟩, ?_⟩
    · apply le_of_mul_le_mul_left _ hs
      nlinarith only [hleft]
    · nlinarith only [hright]
  have hW₀ : InBaseWedge (signedSecant A σ ρ 0) := by
    let V := (signedSecant A σ ρ) ⁻¹' {v | InBaseWedge v}
    have hV : IsClosed V := isClosed_baseWedge.preimage (signedSecant_cont A σ ρ)
    have hsub : Ioc (0 : ℝ) A.a ⊆ V := fun t ht => (hstep ht).1
    have h₀ : 0 ∈ closure (Ioc (0 : ℝ) A.a) := by
      rw [closure_Ioc A.angle.1.ne]
      exact ⟨le_rfl, A.angle.1.le⟩
    exact closure_minimal hsub hV h₀
  have hEnd := hstep (show A.a ∈ Ioc (0 : ℝ) A.a from ⟨A.angle.1, le_rfl⟩)
  have hcos := dot_baseWedge_lower (signedSecant_unit A hσ2 hρ2 0)
    (signedSecant_unit A hσ2 hρ2 A.a) hW₀ hEnd.1
  rw [signedSecant_cos A hσ hρ2] at hcos
  let d := signedSecant A σ ρ A.a
  have hdy : 0 ≤ d.2 := hEnd.1.1
  have hdx : 0 ≤ d.1 := by linarith [hEnd.1.2]
  have hdu : dot d d = 1 := signedSecant_unit A hσ2 hρ2 A.a
  have habs : (1 : ℝ) ≤ d.1 + 4 * d.2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (d.1 + 4 * d.2) ^ 2 := by
      dsimp [dot] at hdu
      nlinarith only [hdu, mul_nonneg hdx hdy, sq_nonneg d.2]
    simpa only [abs_one, abs_of_nonneg (by positivity : 0 ≤ d.1 + 4 * d.2)] using sq_le_sq.mp hsq
  have hsin : 0 ≤ sin A.a := sin_nonneg_of_nonneg_of_le_pi A.angle.1.le A.angle.2
  have hchord : 2 * A.r * sin A.a ≤ 8 := by
    have htotal : 0 ≤ 2 * A.r * sin A.a := mul_nonneg (mul_nonneg (by norm_num) A.pos.le) hsin
    have h := mul_le_mul_of_nonneg_left habs htotal
    simpa only [mul_one] using h.trans hEnd.2
  exact thin_wedge_arc_upper A.angle.1 ha A.pos hcos hchord

lemma apex_upper {A : CircularArc} (hA : Fits thinTriangle A) (ha : A.a ≤ π / 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : atAngle A (σ * A.a) = (0, 1)) :
    length A < 8 := by
  let t := σ * A.a
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hta : |t| = A.a := by rw [show t = σ * A.a from rfl, abs_mul, habs, abs_of_pos A.angle.1, one_mul]
  have hfit : thinTriangle (atAngle A (-t)) :=
    fits_atAngle hA (by simp only [abs_neg, hta, le_refl])
  let x := atAngle A (-t)
  obtain ⟨hx₀, hx₁, hx₂⟩ := triangle_bounds hfit
  have hs₁ : x.1 ^ 2 ≤ 4 ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using hx₂)
  have hs₂ : (1 - x.2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith only [hx₁]) (by linarith only [hx₀]) 2
  have hsq : sqDistance ((0, 1) : Point) x ≤ 17 := by
    dsimp only [sqDistance]
    nlinarith only [hs₁, hs₂]
  have hsq' := anglePair_sqDistance A t
  change sqDistance (atAngle A (σ * A.a)) x = _ at hsq'
  rw [hv] at hsq'
  rw [hsq'] at hsq
  have htSin : (2 * A.r * sin t) ^ 2 = (2 * A.r * sin A.a) ^ 2 := by
    dsimp [t]
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_mul, one_mul, sin_neg]
      ring
  rw [htSin] at hsq
  have hs0 : 0 ≤ sin A.a := sin_nonneg_of_nonneg_of_le_pi A.angle.1.le A.angle.2
  have hchord : 2 * A.r * sin A.a ≤ √(17 : ℝ) := by
    have h : (2 * A.r * sin A.a) ^ 2 ≤ (√(17 : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; exact hsq
    have htotal : 0 ≤ 2 * A.r * sin A.a := mul_nonneg (mul_nonneg (by norm_num) A.pos.le) hs0
    simpa only [abs_of_nonneg htotal,
      abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp h
  have hJordan := mul_le_sin A.angle.1.le ha
  have haBound : A.a ≤ π / 2 * sin A.a := by
    have hh := (div_le_iff₀ pi_pos).mp (show (2 * A.a) / π ≤ sin A.a by
      convert hJordan using 1
      ring)
    linarith only [hh, mul_comm (sin A.a) π]
  have hfactor : 0 ≤ π / 2 := pi_div_two_pos.le
  have hsqrt : √(17 : ℝ) < 5 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)).mpr (by norm_num)
  calc
    length A = 2 * A.r * A.a := rfl
    _ ≤ 2 * A.r * (π / 2 * sin A.a) := mul_le_mul_of_nonneg_left haBound (by linarith only [A.pos])
    _ = (π / 2) * (2 * A.r * sin A.a) := by ring
    _ ≤ (π / 2) * √(17 : ℝ) := mul_le_mul_of_nonneg_left hchord hfactor
    _ ≤ (π / 2) * 5 := mul_le_mul_of_nonneg_left hsqrt.le hfactor
    _ < 8 := by linarith only [pi_lt_d2]

lemma endpoints_atAngle (A : CircularArc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    endpoints A σ = atAngle A (σ * A.a) := by
  rcases hσ with rfl | rfl <;>
    simp only [endpoints, atAngle, rotate, one_mul, neg_mul, cos_neg, sin_neg] <;>
    exact Prod.ext (by ring) (by ring)

lemma triangle_optimal_constraints {A : CircularArc} (hA : Longest thinTriangle A) :
    A.a < π ∧ ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1)) := by
  obtain ⟨B, hB, hBlen⟩ := triangle_radius_witness
  obtain ⟨C, hC, hClen⟩ := triangle_witness_above_eight
  have hlong : 8 < length A := hClen.trans_le (hA.2 C hC)
  have hne : A.a ≠ π := by
    intro heq
    linarith only [full_triangle_length hA.1 heq, hlong, pi_lt_four]
  have hA' : Longest (region triangleHalfplanes) A := by
    have hp : (region triangleHalfplanes : Point → Prop) = thinTriangle := by funext x; exact propext (region_triangle x)
    rw [hp]
    exact hA
  have ha : A.a ≤ π / 2 := (longest_major_or_full triangleHalfplanes hA').resolve_right hne
  have hcorner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ¬corner (endpoints A σ) := by
    rw [endpoints_atAngle A hσ]
    rintro (hl | hr | ht)
    · have hp := baseVertex_upper hA.1 ha hσ (Or.inl (rfl : (1 : ℝ) = 1)) (by norm_num at hl ⊢; exact hl)
      exact (not_lt_of_ge ((hA.2 B hB).trans hp)) hBlen
    · have hp := baseVertex_upper hA.1 ha hσ (Or.inr (rfl : (-1 : ℝ) = -1)) (by norm_num at hr ⊢; exact hr)
      exact (not_lt_of_ge ((hA.2 B hB).trans hp)) hBlen
    · exact (not_lt_of_ge hlong.le) (apex_upper hA.1 ha hσ ht)
  exact ⟨lt_of_le_of_ne A.angle.2 hne, hcorner (Or.inl rfl), hcorner (Or.inr rfl)⟩

end
end LongestArcProof

namespace LongestArcProof

open OMA.S_mo_460021 LongestArcCore Real Set

noncomputable section

def frame (o e : Point) (x y : ℝ) : Point :=
  (o.1 + (axial e x y).1, o.2 + (axial e x y).2)

def localX (o e q : Point) : ℝ := dot e (q.1 - o.1, q.2 - o.2)

def localY (o e q : Point) : ℝ := dot (turn e) (q.1 - o.1, q.2 - o.2)

lemma frame_inverse {o e q : Point} (hu : dot e e = 1) :
    frame o e (localX o e q) (localY o e q) = q := by
  have he : e.1 ^ 2 + e.2 ^ 2 = 1 := by simpa only [dot, pow_two] using hu
  apply Prod.ext
  · simp only [frame, axial, localX, localY, dot, turn]
    linear_combination (q.1 - o.1) * he
  · simp only [frame, axial, localX, localY, dot, turn]
    linear_combination (q.2 - o.2) * he

lemma frame_affine {o e : Point} {a b x y u v : ℝ} (hab : a + b = 1) :
    a • frame o e x y + b • frame o e u v = frame o e (a*x + b*u) (a*y + b*v) := by
  apply Prod.ext <;> simp only [frame, axial, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination o.1 * hab
  · linear_combination o.2 * hab

lemma frame_of_diameter_ends {x y : Point} {D : ℝ} (hD : 0 < D) (hxy : sqDistance x y = D ^ 2) :
    ∃ o e : Point, dot e e = 1 ∧ frame o e (-D/2) 0 = x ∧ frame o e (D/2) 0 = y := by
  let o : Point := ((x.1 + y.1) / 2, (x.2 + y.2) / 2)
  let e : Point := ((y.1 - x.1) / D, (y.2 - x.2) / D)
  refine ⟨o, e, ?_, ?_, ?_⟩
  · dsimp [o, e, dot]
    unfold sqDistance at hxy
    field_simp [hD.ne']
    nlinarith only [hxy]
  · apply Prod.ext <;> dsimp [frame, axial, o, e] <;> field_simp [hD.ne'] <;> ring
  · apply Prod.ext <;> dsimp [frame, axial, o, e] <;> field_simp [hD.ne'] <;> ring

lemma exists_frame_apex {P : Point → Prop} (hconv : Convex ℝ {q | P q})
    (hsolid : SolidBounded P) {o e : Point} (hu : dot e e = 1) {d : ℝ} (hd : 0 < d)
    (hleft : P (frame o e (-d) 0)) (hright : P (frame o e d 0)) :
    ∃ (sgn h : ℝ), (sgn = 1 ∨ sgn = -1) ∧ 0 < h ∧ P (frame o e 0 (sgn * h)) := by
  obtain ⟨z, r, hr, hz⟩ := hsolid.1
  have hzP : P z := hz z (by simpa using sq_pos_of_pos hr)
  obtain ⟨q, hqP, hqY⟩ : ∃ q, P q ∧ localY o e q ≠ 0 := by
    by_cases h : localY o e z = 0
    · let q : Point := (z.1 - (r / 2) * e.2, z.2 + (r / 2) * e.1)
      have he : e.1 ^ 2 + e.2 ^ 2 = 1 := by simpa only [dot, pow_two] using hu
      have hd : (q.1-z.1)^2 + (q.2-z.2)^2 = (r/2)^2 := by
        dsimp [q]
        linear_combination (r / 2) ^ 2 * he
      have hy : localY o e q = localY o e z + r / 2 := by
        dsimp [q, localY, dot, turn]
        linear_combination (r / 2) * he
      refine ⟨q, hz q ?_, ?_⟩
      · rw [hd]
        nlinarith only [sq_pos_of_pos hr]
      · rw [hy, h]
        linarith only [hr]
    · exact ⟨z, hzP, h⟩
  let x := localX o e q
  let y := localY o e q
  have hy : y ≠ 0 := hqY
  have hq : P (frame o e x y) := by simpa only [x, y, frame_inverse hu] using hqP
  let opposite := if 0 ≤ x then -d else d
  have hopposite : P (frame o e opposite 0) := by
    dsimp [opposite]
    split <;> assumption
  let a := d / (d + |x|)
  let b := |x| / (d + |x|)
  have hden : 0 < d + |x| := add_pos_of_pos_of_nonneg hd (abs_nonneg x)
  have ha : 0 < a := div_pos hd hden
  have hb : 0 ≤ b := div_nonneg (abs_nonneg x) hden.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']
  have hcancel : a * x + b * opposite = 0 := by
    by_cases hx : 0 ≤ x
    · dsimp [a, b, opposite]
      rw [if_pos hx, abs_of_nonneg hx]
      field_simp [show d + x ≠ 0 by linarith only [hd, hx]]
      ring
    · have hnx := le_of_not_ge hx
      dsimp [a, b, opposite]
      rw [if_neg hx, abs_of_nonpos hnx]
      field_simp [show d + -x ≠ 0 by linarith only [hd, hnx]]
      ring
  have h := hconv hq hopposite ha.le hb hab
  rw [frame_affine hab, hcancel, mul_zero, add_zero] at h
  change P (frame o e 0 (a * y)) at h
  by_cases hy₀ : 0 < y
  · exact ⟨1, a*y, Or.inl rfl, mul_pos ha hy₀, by simpa only [one_mul] using h⟩
  · have hy' : 0 < -y := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy₀) hy)
    exact ⟨-1, a * -y, Or.inr rfl, mul_pos ha hy', by
      simpa only [mul_neg, neg_mul, neg_neg, one_mul] using h⟩

lemma frame_tent_mem {P : Point → Prop} (hconv : Convex ℝ {q | P q})
    {o e : Point} {d h s x y : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hleft : P (frame o e (-d) 0)) (hright : P (frame o e d 0))
    (hapex : P (frame o e 0 (s*h))) (hy : 0 ≤ y)
    (hxy : y/h + |x|/d ≤ 1) : P (frame o e x (s*y)) := by
  let K := {q | P q}
  let t := y/h
  let v := x/d
  have ht : 0 ≤ t := div_nonneg hy hh.le
  have hlim : t + |v| ≤ 1 := by simpa only [v, abs_div, abs_of_pos hd] using hxy
  let a := (1-t-v)/2
  let b := (1-t+v)/2
  have hv := abs_le.mp (show |v| ≤ 1-t by linarith only [hlim])
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hv.2]
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hv.1]
  have hab : a + b + t = 1 := by dsimp [a, b]; ring
  by_cases hab₀ : a + b = 0
  · have ht1 : t = 1 := by linarith only [hab₀, hab]
    have hx : x = 0 := by
      have hv₀ : v = 0 := by linarith only [hv.1, hv.2, ht1]
      exact (div_eq_zero_iff.mp hv₀).resolve_right hd.ne'
    have hyh : y = h := (div_eq_one_iff_eq hh.ne').mp ht1
    rwa [hx, hyh]
  · have habp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab₀)
    let a' := a/(a+b)
    let b' := b/(a+b)
    have hs : a' + b' = 1 := by dsimp [a', b']; field_simp [hab₀]
    have hbase := hconv hleft hright (div_nonneg ha habp.le : 0 ≤ a') (div_nonneg hb habp.le : 0 ≤ b') hs
    rw [frame_affine hs, mul_zero, mul_zero, add_zero] at hbase
    have hhull := hconv hbase hapex habp.le ht hab
    rw [frame_affine hab, mul_zero, add_zero, mul_zero, zero_add] at hhull
    have hx : (a+b) * (a' * -d + b' * d) = x := by
      dsimp [a', b']
      field_simp [hab₀]
      have hvx : v * d = x := by dsimp [v]; field_simp [hd.ne']
      have heq : a * -d + b * d = v*d := by dsimp [a, b]; ring
      nlinarith only [heq, hvx]
    have hy' : t * (s*h) = s*y := by dsimp [t]; field_simp [hh.ne']
    rwa [hx, hy'] at hhull

lemma shallow_arc_beats_chord {P : Point → Prop} (hconv : Convex ℝ {q | P q})
    {o e : Point} (hu : dot e e = 1) {d h s : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hs : s = 1 ∨ s = -1) (hleft : P (frame o e (-d) 0)) (hright : P (frame o e d 0))
    (hapex : P (frame o e 0 (s*h))) :
    ∃ A : CircularArc, Fits P A ∧ A.r * sin A.a = d := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨o₁, o₂⟩ := o
  let e : Point := (e₁, e₂)
  let o : Point := (o₁, o₂)
  change dot e e = 1 at hu
  let C := d ^ 2/h
  have hC : 0 < C := div_pos (sq_pos_of_pos hd) hh
  have hScale : C*h = d^2 := by dsimp [C]; field_simp [hh.ne']
  let r := √(C^2+d^2)
  have hr₂ : r^2 = C^2+d^2 := Real.sq_sqrt (by positivity)
  have hr₀ : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrC : C < r := by
    have h : C ^ 2 < r ^ 2 := by nlinarith only [hr₂, sq_pos_of_pos hd]
    simpa only [abs_of_pos hC, abs_of_pos hr₀] using sq_lt_sq.mp h
  have hq₀ : 0 < C/r := div_pos hC hr₀
  have hq₁ : C/r < 1 := (div_lt_one hr₀).mpr hrC
  let a := arccos (C/r)
  have ha₀ : 0 < a := arccos_pos.mpr hq₁
  have haπ : a ≤ π := arccos_le_pi _
  have hac : cos a = C/r := cos_arccos (by linarith only [hq₀]) hq₁.le
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let m : Point := (-s*e₂, s*e₁)
  have hunit : m.1^2 + m.2^2 = 1 := by
    have he : e₁ ^ 2 + e₂ ^ 2 = 1 := by simpa only [dot, e, pow_two] using hu
    calc
      _ = s^2 * (e₁^2 + e₂^2) := by dsimp [m]; ring
      _ = _ := by rw [he, hs2, mul_one]
  let A : CircularArc := ⟨frame o e 0 (-s*C), m, hunit, r, hr₀, a, ha₀, haπ⟩
  refine ⟨A, ?_, ?_⟩
  · intro u huv hcap
    let x := r * dot e u
    let y := r * dot m u - C
    change cos a ≤ dot m u at hcap
    rw [hac, div_le_iff₀ hr₀] at hcap
    have hy : 0 ≤ y := by dsimp [y]; nlinarith only [hcap]
    have hmu : dot m u = s * dot (turn e) u := by simp only [m, e, dot, turn]; ring
    have hlen : dot e u ^ 2 + dot m u ^ 2 = 1 := by
      have hu' : dot u u = 1 := by simpa only [dot, pow_two] using huv
      rw [hmu, mul_pow, hs2, one_mul, dot_basis_sq, hu, hu', mul_one]
    have hcircle : x^2+(C+y)^2=C^2+d^2 := by
      calc
        _ = r^2*(dot e u^2 + dot m u^2) := by dsimp [x, y]; ring
        _ = _ := by rw [hlen, mul_one, hr₂]
    have hxy := (shallow_cap_under_tent hd hh hC hScale hy hcircle).2
    have h := frame_tent_mem hconv hd hh hleft hright hapex hy hxy
    have hpoint : (A.center.1 + r*u.1, A.center.2 + r*u.2) = frame o e x (s*y) := by
      have he : e₁^2 + e₂^2 = 1 := by simpa only [dot, e, pow_two] using hu
      apply Prod.ext
      · simp only [A, frame, axial, m, o, e, x, y, dot]
        linear_combination (-r*u.1) * he + (r*e₂*(u.2*e₁-u.1*e₂)) * hs2
      · simp only [A, frame, axial, m, o, e, x, y, dot]
        linear_combination (-r*u.2) * he + (-r*e₁*(u.2*e₁-u.1*e₂)) * hs2
    rwa [hpoint]
  · change r * sin a = d
    have hsin := sin_sq_add_cos_sq a
    rw [hac] at hsin
    have h₁ : r^2 * (C/r)^2 = C^2 := by field_simp [hr₀.ne']
    have h₂ : (r*sin a)^2 = d^2 := by
      nlinarith only [hr₂, h₁, congrArg (fun x : ℝ => r^2*x) hsin]
    have hp : 0 ≤ r * sin a := mul_nonneg hr₀.le (sin_nonneg_of_nonneg_of_le_pi ha₀.le haπ)
    simpa only [abs_of_nonneg hp, abs_of_pos hd] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h₂

lemma region_arc_above_diameter {n : ℕ} (p : Fin n → Halfplane) (hP : SolidBounded (region p)) :
    ∃ (D : ℝ), 0 < D ∧ (∀ a b, region p a → region p b → sqDistance a b ≤ D ^ 2) ∧
      ∃ A : CircularArc, Fits (region p) A ∧ 2 * A.r * sin A.a = D := by
  obtain ⟨x, y, D, hx, hy, hD, hxy, hdiam⟩ := diameter_region p hP
  obtain ⟨o, e, hu, hl, hr⟩ := frame_of_diameter_ends hD hxy
  let d := D / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hleft : region p (frame o e (-d) 0) := by
    rw [show -d = -D/2 by dsimp [d]; ring, hl]
    exact hx
  have hright : region p (frame o e d 0) := hr ▸ hy
  have hconv := area_convex_region p
  obtain ⟨s, h, hs, hh, hapex⟩ := exists_frame_apex hconv hP hu hd hleft hright
  obtain ⟨A, hA, hlen⟩ := shallow_arc_beats_chord hconv hu hd hh hs hleft hright hapex
  exact ⟨D, hD, hdiam, A, hA, by dsimp [d] at hlen; linarith only [hlen]⟩

lemma region_has_longest {n : ℕ} (p : Fin n → Halfplane) (hP : SolidBounded (region p)) :
    ∃ A, Longest (region p) A := by
  obtain ⟨D, hD, hdiam, W, hW, hchord⟩ := region_arc_above_diameter p hP
  have hlonger : D < 2 * W.r * W.a := by
    rw [← hchord]
    exact mul_lt_mul_of_pos_left (sin_lt W.angle.1) (by linarith only [W.pos])
  exact exists_max_arc p hD hdiam hP.2 (fun r a => 2*r*a) (by fun_prop)
    (fun _ => le_rfl) ⟨W, hW, hlonger⟩

lemma region_has_chord_max {n : ℕ} (p : Fin n → Halfplane) (hP : SolidBounded (region p))
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : ChordData, admissible (region p) m B ∧
      (∀ C : ChordData, admissible (region p) m C → score m C ≤ score m B) ∧
      ∃ A : CircularArc, Fits (region p) A ∧ A.center = B.center ∧
        A.middle = B.middle ∧ A.r = B.r ∧ cos (A.a/m) = B.t ∧
        sin (A.a/m) = B.s ∧ score m B ≤ length A ∧
        ∀ C : CircularArc, Fits (region p) C → (1 - (π / m)^2/6) * length C ≤ score m B := by
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm₀ : 0 < (m : ℝ) := by linarith only [hm₁]
  obtain ⟨D, hD, hdiam, W, hW, hchord⟩ := region_arc_above_diameter p hP
  have hlonger : D < chordObjective m W.r W.a := by
    rw [← hchord]
    have h := mul_lt_mul_of_pos_left (chord_above_diameter W.angle.1 W.angle.2 hm₁)
      (show 0 < 2 * W.r by linarith only [W.pos])
    unfold chordObjective
    nlinarith only [h]
  obtain ⟨A, hA, hbest⟩ := exists_max_arc p hD hdiam hP.2 (chordObjective m)
    (by unfold chordObjective; fun_prop)
    (fun A => (chord_bounds A.pos A.angle.1 A.angle.2 hm₀).2) ⟨W, hW, hlonger⟩
  exact chord_max_from_best hm hA hbest

end
end LongestArcProof

open OMA.S_mo_460021 LongestArcProof

theorem OMA.solution : type_of% @OMA.S_mo_460021.main := by
  refine ⟨?_, ?_, fun _ h => triangle_optimal_constraints h⟩
  · intro n p hP
    exact ⟨region_has_longest p hP, fun _ hA => longest_major_or_full p hA,
      fun _ hm => region_has_chord_max p hP hm⟩
  · have hp : (region triangleHalfplanes : OMA.S_mo_460021.Point → Prop) = thinTriangle := by
      funext x
      exact propext (region_triangle x)
    simpa only [hp] using region_has_longest triangleHalfplanes triangle_solidBounded
