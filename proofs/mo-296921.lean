import OMAStatements.S_mo_296921


open OMA.S_mo_296921

theorem OMA.solution : type_of% @OMA.S_mo_296921.main := by
  classical
  let T : ℝ → ℝ := fun x => if Irrational x then 0 else x
  refine ⟨T, ⟨Real.sqrt 2, 1, ?_⟩, ?_⟩
  · simp [T, irrational_sqrt_two, ne_of_lt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  · intro N hN a u
    by_cases h : Irrational u
    · obtain ⟨v, hv, hv₁, hv₂⟩ := exists_irrational_btwn (lt_add_of_pos_right (a*u) hN)
      refine ⟨v, max_le ?_ ?_⟩
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · simpa [T, h, hv] using hN.le
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (a*u) hN)
      have he : ‖a*u - (q : ℝ)‖ ≤ N := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      exact ⟨q, max_le he (by simpa [T, h] using he)⟩
