import Mathlib

/-!
# A104148: distance to the previous prime or square

Source: https://oeis.org/A104148

For `n ≥ 2`, A104148 is the difference between `n^3` and the largest
positive integer below it that is either prime or a square.  The OEIS entry
conjectures that this difference is `O(log^2 n)`.

The sequence is indexed below by `n + 2` so that every definition is total
on `ℕ`; this only shifts the index and does not change the conjecture.
-/

namespace OMA.S_oeis_a104148

/-- The largest positive prime or square strictly below `(n + 2)^3`. -/
noncomputable def previousPrimeOrSquare (n : ℕ) : ℕ :=
  by
    classical
    exact
      ((Finset.Icc 1 ((n + 2) ^ 3 - 1)).filter fun m =>
          m.Prime ∨ ∃ k : ℕ, m = k ^ 2).max' ⟨1, by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · constructor
          · norm_num
          · have h2 : 2 ≤ n + 2 := by omega
            have h8 : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left h2 3
            norm_num at h8
            omega
        · exact Or.inr ⟨1, rfl⟩⟩

/-- The A104148 value at index `n + 2`. -/
noncomputable def gap (n : ℕ) : ℕ :=
  (n + 2) ^ 3 - previousPrimeOrSquare n

/-- The OEIS conjecture: the gap is bounded by a constant multiple of
`log^2 n` for all sufficiently large `n`. -/
theorem main : ∃ C : ℝ, 0 ≤ C ∧
    Filter.Eventually (fun n : ℕ =>
      (gap n : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 2) Filter.atTop := by
  sorry

end OMA.S_oeis_a104148
