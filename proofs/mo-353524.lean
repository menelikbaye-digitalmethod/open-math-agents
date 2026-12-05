import OMAStatements.S_mo_353524

-- Problem: golden ratio case of MathOverflow 353524.
-- Proof (Lucia's comment): with θ = n φ - m ∈ (0, 1) and φ² = φ + 1,
-- m φ = m + n - θ (φ - 1), and 0 < θ (φ - 1) < 1, so ⌊m φ⌋ = m + n - 1, which is odd.

theorem OMA.solution : type_of% @OMA.S_mo_353524.main := by
  intro n hn hm
  set m := ⌊(n : ℝ) * Real.goldenRatio⌋₊
  obtain ⟨j, hj⟩ := hn
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h1 : (m : ℝ) < n * Real.goldenRatio :=
    lt_of_le_of_ne (Nat.floor_le (by positivity))
      ((Real.goldenRatio_irrational.natCast_mul (m := n) (by omega)).ne_nat m).symm
  have ha := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hφ1)
  have hb := mul_lt_one_of_nonneg_of_lt_one_left (sub_nonneg.mpr h1.le)
    (Nat.self_sub_floor_lt_one _) (show Real.goldenRatio - 1 ≤ 1 by linarith)
  have key := congrArg (fun x => (n : ℝ) * x) Real.goldenRatio_sq
  have hfl : ⌊(m : ℝ) * Real.goldenRatio⌋₊ = m + 2 * j := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hnj : (n : ℝ) = 2 * j + 1 := by exact_mod_cast hj
    push_cast
    constructor <;> nlinarith
  rw [hfl]
  exact hm.add_even (even_two_mul j)
