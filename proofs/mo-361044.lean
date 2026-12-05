import OMAStatements.S_mo_361044

namespace OMA.Mo361044

open scoped ENNReal
open OMA.S_mo_361044 (lipConst)

variable {X : Type} [MetricSpace X]

/-- The slope required by the two intervals of radius `η` at `y` and `z`, as seen from `x`. -/
private noncomputable def pairSlope (f : X → ℝ) (η : ℝ) (x y z : X) : ℝ :=
  max 0 (f y - f z - 2 * η) / (dist x y + dist x z)

private noncomputable def slope (f : X → ℝ) (η : ℝ) (x : X) : ℝ :=
  ⨆ p : X × X, pairSlope f η x p.1 p.2

private lemma pairSlope_le {f : X → ℝ} {η L : ℝ} {x y z : X} (hL : 0 ≤ L)
    (hgap : f y - f z - 2 * η ≤ L * (dist x y + dist x z)) :
    pairSlope f η x y z ≤ L := by
  unfold pairSlope
  have hD : 0 ≤ dist x y + dist x z := add_nonneg dist_nonneg dist_nonneg
  rcases hD.eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    exact hL
  · exact (div_le_iff₀ hD).2 (max_le (mul_nonneg hL hD.le) hgap)

private lemma bddAbove_pairSlope {f : X → ℝ} (hf : Continuous f)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) (x : X) :
    BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2) := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt η hη
  refine ⟨1 / r, ?_⟩
  rintro _ ⟨⟨y, z⟩, rfl⟩
  have hL : 0 ≤ 1 / r := div_nonneg zero_le_one hr.le
  apply pairSlope_le hL
  by_cases h : dist x y + dist x z < r
  · have hy : dist y x < r := by
      rw [dist_comm y x]
      linarith [dist_nonneg (x := x) (y := z)]
    have hz : dist z x < r := by
      rw [dist_comm z x]
      linarith [dist_nonneg (x := x) (y := y)]
    have hy' := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hy)).2
    have hz' := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hz)).1
    have hmul := mul_nonneg hL (add_nonneg (dist_nonneg (x := x) (y := y))
      (dist_nonneg (x := x) (y := z)))
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL
    rw [div_mul_cancel₀ _ hr.ne'] at hmul
    linarith [(hRange y).2, (hRange z).1]

private lemma pairSlope_le_slope {f : X → ℝ} {η : ℝ}
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x y z : X) :
    pairSlope f η x y z ≤ slope f η x :=
  le_ciSup (hb x) (y, z)

private lemma slope_nonneg {f : X → ℝ} {η : ℝ}
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x : X) :
    0 ≤ slope f η x :=
  (show 0 ≤ pairSlope f η x x x by simp [pairSlope]).trans (pairSlope_le_slope hb x x x)

private lemma gap_le_slope {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x y z : X) :
    f y - f z - 2 * η ≤ slope f η x * (dist x y + dist x z) := by
  by_cases h : 0 < dist x y + dist x z
  · exact (le_max_right _ _).trans ((div_le_iff₀ h).1 (pairSlope_le_slope hb x y z))
  · have hy : x = y := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)])
    have hz : x = z := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)])
    subst y z
    simpa using hη.le

private noncomputable def lowerCone (f : X → ℝ) (η L : ℝ) (x : X) : ℝ :=
  ⨆ y, f y - η - L * dist x y

private noncomputable def upperCone (f : X → ℝ) (η L : ℝ) (x : X) : ℝ :=
  ⨅ y, f y + η + L * dist x y

private lemma le_lowerCone {f : X → ℝ} {η L : ℝ} (hL : 0 ≤ L)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x y : X) :
    f y - η - L * dist x y ≤ lowerCone f η L x := by
  refine le_ciSup (f := fun z => f z - η - L * dist x z) ⟨1 - η, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  change f z - η - L * dist x z ≤ 1 - η
  linarith [(hRange z).2, mul_nonneg hL (dist_nonneg (x := x) (y := z))]

private lemma upperCone_le {f : X → ℝ} {η L : ℝ} (hL : 0 ≤ L)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x y : X) :
    upperCone f η L x ≤ f y + η + L * dist x y := by
  refine ciInf_le ⟨η, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  change η ≤ f z + η + L * dist x z
  linarith [(hRange z).1, mul_nonneg hL (dist_nonneg (x := x) (y := z))]

private lemma lowerCone_le_upperCone {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x : X) :
    lowerCone f η (slope f η x) x ≤ upperCone f η (slope f η x) x := by
  let : Nonempty X := ⟨x⟩
  apply le_ciInf
  intro z
  apply ciSup_le
  intro y
  have h := gap_le_slope hη hb x y z
  rw [mul_add] at h
  linarith

/-- At a positive least slope the cones meet, since a positive gap permits decreasing the slope. -/
private lemma cones_eq {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2))
    (x : X) (hs : 0 < slope f η x) :
    lowerCone f η (slope f η x) x = upperCone f η (slope f η x) x := by
  let : Nonempty X := ⟨x⟩
  apply (lowerCone_le_upperCone hη hb x).antisymm
  by_contra! h
  let e := upperCone f η (slope f η x) x - lowerCone f η (slope f η x) x
  have he : 0 < e := sub_pos.mpr h
  have he' : 0 < 1 + e := by linarith
  have hsmaller : slope f η x ≤ slope f η x / (1 + e) := by
    apply ciSup_le
    rintro ⟨y, z⟩
    apply pairSlope_le (div_nonneg hs.le he'.le)
    have hgap : f y - f z - 2 * η ≤ slope f η x * (dist x y + dist x z) - e := by
      dsimp [e]
      have hy := le_lowerCone (η := η) hs.le hRange x y
      have hz := upperCone_le (η := η) hs.le hRange x z
      rw [mul_add]
      linarith
    have hone : f y - f z - 2 * η ≤ 1 := by linarith [(hRange y).2, (hRange z).1]
    have hscaled := mul_le_mul_of_nonneg_left hone he.le
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ he').2 (by nlinarith only [hgap, hscaled])
  exact (not_le_of_gt ((div_lt_iff₀ he').2 (by nlinarith only [mul_pos hs he]))) hsmaller

private noncomputable def smoothed (f : X → ℝ) (η : ℝ) (x : X) : ℝ :=
  (lowerCone f η (slope f η x) x + upperCone f η (slope f η x) x) / 2

private lemma smoothed_between {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x : X) :
    lowerCone f η (slope f η x) x ≤ smoothed f η x ∧
      smoothed f η x ≤ upperCone f η (slope f η x) x := by
  have h := lowerCone_le_upperCone hη hb x
  unfold smoothed
  constructor <;> linarith

private lemma smoothed_close {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x : X) :
    f x - η ≤ smoothed f η x ∧ smoothed f η x ≤ f x + η := by
  have hl := le_lowerCone (η := η) (slope_nonneg hb x) hRange x x
  have hu := upperCone_le (η := η) (slope_nonneg hb x) hRange x x
  simp only [dist_self, mul_zero, sub_zero, add_zero] at hl hu
  exact ⟨hl.trans (smoothed_between hη hb x).1, (smoothed_between hη hb x).2.trans hu⟩

/-- The value at the larger slope lies in the cone about the value at the smaller slope. -/
private lemma smoothed_dist_of_le {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2))
    (x y : X) (hxy : slope f η x ≤ slope f η y) :
    |smoothed f η x - smoothed f η y| ≤ slope f η x * dist x y := by
  have hx := slope_nonneg hb x
  have hy := slope_nonneg hb y
  by_cases hy0 : slope f η y = 0
  · have hx0 : slope f η x = 0 := by linarith
    simp [smoothed, hx0, hy0, lowerCone, upperCone]
  let : Nonempty X := ⟨x⟩
  have heq := cones_eq hη hRange hb y (lt_of_le_of_ne hy (Ne.symm hy0))
  have hl : lowerCone f η (slope f η y) y = smoothed f η y := by
    unfold smoothed
    rw [← heq]
    ring
  have hu : upperCone f η (slope f η y) y = smoothed f η y := heq.symm.trans hl
  have hl' : lowerCone f η (slope f η y) y ≤ lowerCone f η (slope f η x) x +
      slope f η x * dist x y := by
    apply ciSup_le
    intro z
    have hz := le_lowerCone (η := η) hx hRange x z
    have hd := mul_le_mul_of_nonneg_left (dist_triangle x y z) hx
    have hmul := mul_le_mul_of_nonneg_right hxy (dist_nonneg (x := y) (y := z))
    rw [mul_add] at hd
    linarith
  have hu' : upperCone f η (slope f η x) x - slope f η x * dist x y ≤
      upperCone f η (slope f η y) y := by
    apply le_ciInf
    intro z
    have hz := upperCone_le (η := η) hx hRange x z
    have hd := mul_le_mul_of_nonneg_left (dist_triangle x y z) hx
    have hmul := mul_le_mul_of_nonneg_right hxy (dist_nonneg (x := y) (y := z))
    rw [mul_add] at hd
    linarith
  rw [hl] at hl'
  rw [hu] at hu'
  obtain ⟨h₁, h₂⟩ := smoothed_between hη hb x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lipConst_le_ofReal_iff {g : X → ℝ} {x : X} {L : ℝ} (hL : 0 ≤ L) :
    lipConst g x ≤ ENNReal.ofReal L ↔ ∀ y, |g x - g y| ≤ L * dist x y := by
  unfold lipConst
  constructor
  · intro h y
    by_cases hy : y = x
    · subst y
      simp
    have hterm : ENNReal.ofReal (|g x - g y| / dist x y) ≤
        ⨆ (z : X) (_ : z ≠ x), ENNReal.ofReal (|g x - g z| / dist x z) :=
      le_iSup_of_le y (le_iSup (fun _ : y ≠ x => ENNReal.ofReal (|g x - g y| / dist x y)) hy)
    exact (div_le_iff₀ (dist_pos.mpr (Ne.symm hy))).1
      ((ENNReal.ofReal_le_ofReal_iff hL).1 (hterm.trans h))
  · intro h
    apply iSup_le
    intro y
    exact iSup_le fun hy =>
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ (dist_pos.mpr (Ne.symm hy))).2 (h y))

private lemma two_point_bound {g : X → ℝ} {x : X} {L : ℝ}
    (h : ∀ y, |g x - g y| ≤ L * dist x y) (y z : X) :
    g y - g z ≤ L * (dist x y + dist x z) := by
  calc
    g y - g z = (g y - g x) + (g x - g z) := by ring
    _ ≤ |g x - g y| + |g x - g z| := by
      rw [abs_sub_comm (g x) (g y)]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ L * (dist x y + dist x z) := by
      rw [mul_add]
      exact add_le_add (h y) (h z)

/-- The smoothed function realizes the least slope at every point. -/
private lemma lipConst_smoothed {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hRange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) (x : X) :
    lipConst (smoothed f η) x = ENNReal.ofReal (slope f η x) := by
  have h₁ : lipConst (smoothed f η) x ≤ ENNReal.ofReal (slope f η x) := by
    apply (lipConst_le_ofReal_iff (slope_nonneg hb x)).2
    intro y
    rcases le_total (slope f η x) (slope f η y) with h | h
    · exact smoothed_dist_of_le hη hRange hb x y h
    · rw [abs_sub_comm, dist_comm x y]
      exact (smoothed_dist_of_le hη hRange hb y x h).trans
        (mul_le_mul_of_nonneg_right h dist_nonneg)
  have hfinite : lipConst (smoothed f η) x ≠ ∞ :=
    (h₁.trans_lt ENNReal.ofReal_lt_top).ne
  let L := (lipConst (smoothed f η) x).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hp := (lipConst_le_ofReal_iff (g := smoothed f η) (x := x) hL).1
    (by change _ ≤ ENNReal.ofReal (lipConst (smoothed f η) x).toReal
        rw [ENNReal.ofReal_toReal hfinite])
  have hs : slope f η x ≤ L := by
    let : Nonempty X := ⟨x⟩
    apply ciSup_le
    rintro ⟨y, z⟩
    apply pairSlope_le hL
    have h := two_point_bound hp y z
    linarith [(smoothed_close hη hRange hb y).1, (smoothed_close hη hRange hb z).2]
  apply h₁.antisymm
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal hs

/-- For a positive numerator, the slack gives a lower bound on the denominator in terms of `M`. -/
private lemma pairSlope_le_add {f : X → ℝ} {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) {x w : X}
    (hx : ∀ y, |f x - f y| ≤ M * dist x y) (hw : ∀ y, |f w - f y| ≤ M * dist w y)
    (y z : X) :
    pairSlope f η x y z ≤ pairSlope f η w y z + η⁻¹ * dist x w * M ^ 2 := by
  let A := f y - f z - 2 * η
  let Dx := dist x y + dist x z
  let Dw := dist w y + dist w z
  have hd : 0 ≤ dist x w := dist_nonneg
  change max 0 A / Dx ≤ max 0 A / Dw + _
  by_cases hA : 0 < A
  · have hgapx : A + 2 * η ≤ M * Dx := by
      dsimp [A, Dx]
      linarith only [two_point_bound hx y z]
    have hgapw : A + 2 * η ≤ M * Dw := by
      dsimp [A, Dw]
      linarith only [two_point_bound hw y z]
    have hDx : 0 < Dx := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hM h]
    have hDw : 0 < Dw := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hM h]
    have hratio : A / Dw ≤ M := (div_le_iff₀ hDw).2 (by linarith)
    have hdelta : Dw - Dx ≤ 2 * dist x w := by
      have hy := dist_triangle w x y
      have hz := dist_triangle w x z
      rw [dist_comm w x] at hy hz
      dsimp [Dw, Dx]
      linarith
    have hmul : (A / Dw) * (Dw - Dx) ≤ M * (2 * dist x w) := calc
      _ ≤ (A / Dw) * (2 * dist x w) :=
        mul_le_mul_of_nonneg_left hdelta (div_nonneg hA.le hDw.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
    have hdiff : A / Dx - A / Dw ≤ η⁻¹ * dist x w * M ^ 2 := calc
      _ = ((A / Dw) * (Dw - Dx)) / Dx := by
        field_simp [hDx.ne', hDw.ne']
      _ ≤ (M * (2 * dist x w)) / Dx := div_le_div_of_nonneg_right hmul hDx.le
      _ ≤ M ^ 2 * dist x w / η := by
        apply (div_le_div_iff₀ hDx hη).2
        have hprod := mul_le_mul_of_nonneg_right (show 2 * η ≤ M * Dx by linarith)
          (mul_nonneg hM hd)
        nlinarith only [hprod]
      _ = _ := by ring
    simp only [max_eq_right hA.le]
    linarith only [hdiff]
  · have hzero : max 0 A = 0 := max_eq_left (le_of_not_gt hA)
    simp only [hzero, zero_div, zero_add]
    positivity

private lemma slope_le_add {f : X → ℝ} {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hb : ∀ x, BddAbove (Set.range fun p : X × X => pairSlope f η x p.1 p.2)) {x w : X}
    (hx : ∀ y, |f x - f y| ≤ M * dist x y) (hw : ∀ y, |f w - f y| ≤ M * dist w y) :
    slope f η x ≤ slope f η w + η⁻¹ * dist x w * M ^ 2 := by
  let : Nonempty X := ⟨x⟩
  apply ciSup_le
  rintro ⟨y, z⟩
  exact (pairSlope_le_add hη hM hx hw y z).trans (add_le_add_left (pairSlope_le_slope hb w y z) _)

end OMA.Mo361044

open scoped ENNReal
open OMA.Mo361044 OMA.S_mo_361044 in
theorem OMA.solution : type_of% @OMA.S_mo_361044.main := by
  intro X _ f hf hRange η hη
  have hb (x : X) := bddAbove_pairSlope hf hRange hη x
  let h (x : X) := (smoothed f η x - f x) / η
  have hadd : (fun y => f y + η * h y) = smoothed f η := by
    funext y
    dsimp [h]
    rw [mul_div_cancel₀ _ hη.ne']
    ring
  refine ⟨h, ?_, ?_⟩
  · intro x
    obtain ⟨hl, hu⟩ := smoothed_close hη hRange hb x
    exact ⟨(le_div_iff₀ hη).2 (by linarith), (div_le_iff₀ hη).2 (by linarith)⟩
  rw [hadd]
  have hsm (x : X) := lipConst_smoothed hη hRange hb x
  constructor
  · intro x
    rw [hsm]
    by_cases htop : lipConst f x = ∞
    · rw [htop]
      exact le_top
    let L := (lipConst f x).toReal
    have hL : 0 ≤ L := ENNReal.toReal_nonneg
    have hEq : ENNReal.ofReal L = lipConst f x := ENNReal.ofReal_toReal htop
    have hbound := (lipConst_le_ofReal_iff (g := f) (x := x) hL).1 hEq.ge
    rw [← hEq]
    apply ENNReal.ofReal_le_ofReal
    let : Nonempty X := ⟨x⟩
    apply ciSup_le
    rintro ⟨y, z⟩
    exact pairSlope_le hL (by linarith only [two_point_bound hbound y z, hη])
  · intro x y _
    rw [hsm x, hsm y]
    by_cases hxy : x = y
    · subst y
      simp
    have hc : 0 < η⁻¹ * dist x y := mul_pos (inv_pos.mpr hη) (dist_pos.mpr hxy)
    by_cases htop : max (lipConst f x) (lipConst f y) = ∞
    · rw [htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      exact le_top
    let M := (max (lipConst f x) (lipConst f y)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hEq : ENNReal.ofReal M = max (lipConst f x) (lipConst f y) :=
      ENNReal.ofReal_toReal htop
    have hx := (lipConst_le_ofReal_iff (g := f) (x := x) hM).1 ((le_max_left _ _).trans hEq.ge)
    have hy := (lipConst_le_ofReal_iff (g := f) (x := y) hM).1 ((le_max_right _ _).trans hEq.ge)
    rw [← hEq, ← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_sub _ (slope_nonneg hb y), ← ENNReal.ofReal_sub _ (slope_nonneg hb x)]
    apply max_le <;> apply ENNReal.ofReal_le_ofReal
    · linarith only [slope_le_add hη hM hb hx hy]
    · have hrev := slope_le_add hη hM hb hy hx
      rw [dist_comm y x] at hrev
      linarith only [hrev]
