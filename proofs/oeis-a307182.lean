import OMAStatements.S_oeis_a307182

-- The original Lean proof is by @timlantin.
open OMA.S_oeis_a307182

private theorem signEven (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
  rw [Int.pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, Int.one_pow]

private theorem halves (k : ℤ) :
    (2 * k - 3) / 2 = k - 2 ∧ (2 * k - 2) / 2 = k - 1 ∧ (2 * k - 1) / 2 = k - 1 ∧
    (2 * k) / 2 = k ∧ (2 * k + 1) / 2 = k := by omega

theorem OMA.solution : type_of% @OMA.S_oeis_a307182.main := by
  intro n _
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  all_goals have hf := halves (k : ℤ)
  · simp only [a, Z, signEven, Int.natCast_mul]
    refine ⟨fun _ => ?_, fun ⟨j, hj⟩ => by omega, ?_⟩
    · grind only
    · apply Int.ediv_eq_of_eq_mul_left (by decide)
      grind only
  · simp only [a, Z, Int.pow_succ (-1) (2 * k), signEven, Int.natCast_mul, Int.natCast_add]
    refine ⟨fun ⟨j, hj⟩ => by omega, fun _ => ?_, ?_⟩
    · grind only
    · apply Int.ediv_eq_of_eq_mul_left (by decide)
      grind only
