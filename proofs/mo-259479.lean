import OMAStatements.S_mo_259479

/-!
# mo-259479: the ratio set of `1 + A` has measure at most `3/2`

For `x, y ∈ [0, 1]`, `(1 + x)/(1 + y) ∈ [1/2, 2]`, an interval of length `3/2`.
-/

-- Problem: MathOverflow 259479
-- Credit: @SulkBash

open OMA.S_mo_259479 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_259479.main := by
  intro A hA
  have hsub : quotients A ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx0, hx1⟩ := hA hx
    obtain ⟨hy0, hy1⟩ := hA hy
    have hpos : (0 : ℝ) < 1 + y := by linarith
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  calc volume (quotients A) ≤ volume (Set.Icc (1 / 2 : ℝ) 2) := measure_mono hsub
    _ = ENNReal.ofReal (3 / 2) := by rw [Real.volume_Icc]; norm_num
