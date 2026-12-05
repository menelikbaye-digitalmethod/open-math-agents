import OMAReductions.R_oeis_a329931_R2

/-!
# Reduction oeis-a329931.R2.H1.R1: a prime in `(n^3-n, n^3)` at n = 14 vs n ≥ 15

The parent asks for a prime strictly between `n^3 - n` and `n^3` for every
`n ≥ 14`. That family splits into the seed order `n = 14` (H1) and the
tail `n ≥ 15` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a329931_R2_H1_R1

/-- There is a prime strictly between `14^3 - 14` and `14^3`. -/
def H1 : Prop := ∃ p : ℕ, p.Prime ∧ 14 ^ 3 - 14 < p ∧ p < 14 ^ 3

/-- There is a prime strictly between `n^3 - n` and `n^3` for every `n ≥ 15`. -/
def H2 : Prop := ∀ n : ℕ, 15 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a329931_R2.H1 := by
  intro h14 hrest n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact h14
  · have : 15 ≤ n := by omega
    exact hrest n this

end OMA.R_oeis_a329931_R2_H1_R1
