import OMAStatements.S_oeis_a122537

-- Reduction oeis-a122537.R1 of A122537.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A122537 to a finite check and a tail statement

The listed exceptions are all at most `10`, so the statement splits into the finite range
`1 ≤ n ≤ 20` (H1, a computation) and the claim that `n ^ 2` never divides `a n` for `n > 20` (H2).
-/

namespace OMA.R_oeis_a122537_R1

open OMA.S_oeis_a122537

/-- The finite range `1 ≤ n ≤ 20`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ))

/-- The tail: `¬ n ^ 2 ∣ a n` for every `n > 20`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ¬ n ^ 2 ∣ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122537.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 20
  · exact h1 n hn hN
  · have := h2 n (by omega)
    constructor
    · intro h; exact absurd h this
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

end OMA.R_oeis_a122537_R1
