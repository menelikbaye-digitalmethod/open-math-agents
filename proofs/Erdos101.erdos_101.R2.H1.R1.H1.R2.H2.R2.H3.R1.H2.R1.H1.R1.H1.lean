import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

open EuclideanGeometry

private noncomputable def wedge101 (y b x : ℝ²) : ℝ :=
  (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0)

private theorem wedge101_combo (y b x a : ℝ²) (t : ℝ) :
    wedge101 y b (t • x + (1 - t) • a) =
    t * wedge101 y b x + (1 - t) * wedge101 y b a := by
  simp only [wedge101, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem wedge101_ratio (x a y b z : ℝ²) (u v : ℝ)
    (hx : z = u • x + (1-u) • y) (ha : z = v • a + (1-v) • b) (hv : v ≠ 0) :
    wedge101 y b a = (u/v) * wedge101 y b x := by
  have eq := congrArg (wedge101 y b) (hx.symm.trans ha)
  rw [wedge101_combo, wedge101_combo] at eq
  have sy : wedge101 y b y = 0 := by simp [wedge101]
  have sb : wedge101 y b b = 0 := by unfold wedge101; ring
  simp only [sy, sb, mul_zero, add_zero] at eq
  field_simp [hv]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using eq.symm

-- The coordinate calculation is adapted from @sarrazola's private
-- area_zero_line in the parent reduction (PR #103548).
private theorem incidence_area_zero_mem_line (x y b : ℝ²) (hxy : x ≠ y)
    (h : (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0) = 0) :
    b ∈ line[ℝ, x, y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  have build (i j : Fin 2) :
      (y i - x i) * (b j - x j) = (b i - x i) * (y j - x j) := by
    fin_cases i <;> fin_cases j
    · ring
    · change (y 0 - x 0) * (b 1 - x 1) = (b 0 - x 0) * (y 1 - x 1)
      linear_combination -h
    · change (y 1 - x 1) * (b 0 - x 0) = (b 1 - x 1) * (y 0 - x 0)
      linear_combination h
    · ring
  have coord : ∃ i : Fin 2, y i - x i ≠ 0 := by
    by_contra! hall
    exact hxy (by ext i; exact (sub_eq_zero.mp (hall i)).symm)
  obtain ⟨i, hi⟩ := coord
  refine ⟨(b i - x i) / (y i - x i), ?_⟩
  ext j
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hi]
  linear_combination -(build i j)

private theorem incidence_side_nonzero (x a y b z : ℝ²) (hxy : x ≠ y) (hbz : b ≠ z)
    (hzxy : z ∈ line[ℝ, x, y]) (hzab : z ∈ line[ℝ, a, b])
    (hdistinct : line[ℝ, x, y] ≠ line[ℝ, a, b]) :
    (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0) ≠ 0 := by
  intro h
  have hbxy := incidence_area_zero_mem_line x y b hxy h
  have h₁ : line[ℝ, b, z] = line[ℝ, x, y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hbxy hzxy hbz
  have h₂ : line[ℝ, b, z] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hzab hbz
  exact hdistinct (h₁.symm.trans h₂)

private theorem affine_common_root_iff {K : Type u} [Lean.Grind.Field K]
    (A B a b r s : K) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : a = r * A) (hb : b = s * B) :
    ((A = a ∧ B = b) ∨ ∃ t : K,
      t * A + (1 - t) * a = 0 ∧ t * B + (1 - t) * b = 0) ↔ r = s := by
  subst a
  subst b
  have iA := Lean.Grind.Field.mul_inv_cancel hA
  have iB := Lean.Grind.Field.mul_inv_cancel hB
  constructor
  · rintro (⟨ea, eb⟩ | ⟨t, ea, eb⟩)
    · grind
    · have ht : 1 - t ≠ 0 := by
        intro hz
        have : t = 1 := by grind
        grind
      have it := Lean.Grind.Field.mul_inv_cancel ht
      grind
  · rintro rfl
    by_cases h : r = 1
    · left
      grind
    · right
      have hden : r - 1 ≠ 0 := by grind
      have ir := Lean.Grind.Field.mul_inv_cancel hden
      refine ⟨r * (r - 1)⁻¹, ?_, ?_⟩ <;> grind

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro x a y b Y B z Z u v U V hxy hxY hbz hBZ hzx hza hZx hZa
    hlines hLines hux hva hUx hVa hv hV
  change ((wedge101 y b x = wedge101 y b a ∧ wedge101 Y B x = wedge101 Y B a) ∨
    ∃ t : ℝ, wedge101 y b (t • x + (1-t) • a) = 0 ∧
      wedge101 Y B (t • x + (1-t) • a) = 0) ↔ u / v = U / V
  simp only [wedge101_combo]
  exact affine_common_root_iff _ _ _ _ _ _
    (incidence_side_nonzero x a y b z hxy hbz hzx hza hlines)
    (incidence_side_nonzero x a Y B Z hxY hBZ hZx hZa hLines)
    (wedge101_ratio x a y b z u v hux hva hv)
    (wedge101_ratio x a Y B Z U V hUx hVa hV)
