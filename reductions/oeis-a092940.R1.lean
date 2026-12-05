import OMAStatements.S_oeis_a092940

-- Reduction oeis-a092940.R1 of A092940.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A092940 to a finite check and a tail statement

The statement splits into the finite range `1 ≤ n ≤ 100` (H1, a kernel computation) and the
claim that for every `n > 100` the largest prime `p` with `2 * prime n - p` prime differs from
`prime n` (H2).
-/

namespace OMA.R_oeis_a092940_R1

open OMA.S_oeis_a092940

/-- The finite range `1 ≤ n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (a n = prime n ↔ n = 1 ∨ n = 2)

/-- The tail: `a n ≠ prime n` for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → a n ≠ prime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092940.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 100
  · exact h1 n hn hN
  · have := h2 n (by omega)
    constructor
    · intro h; exact absurd h this
    · intro h; omega

end OMA.R_oeis_a092940_R1
