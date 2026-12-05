import OMAStatements.S_oeis_a199331

-- Reduction oeis-a199331.R1 of A199331.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A199331 to a finite check and a tail statement

The listed exceptions are all at most `33`, so the statement splits into the finite range
`1 ≤ n ≤ 100` (H1, a kernel computation) and the claim that every `n > 100` is a sum of two
semiprimes (H2).
-/

namespace OMA.R_oeis_a199331_R1

open OMA.S_oeis_a199331

/-- The finite range `1 ≤ n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ))

/-- The tail: every `n > 100` is a sum of two semiprimes. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199331.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 100
  · exact h1 n hn hN
  · have := h2 n (by omega)
    constructor
    · intro h; exact absurd this h
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

end OMA.R_oeis_a199331_R1
