import OMAStatements.S_oeis_a075409

-- Reduction oeis-a075409.R1 of A075409: for every n ≥ 2 some m < n! makes n! - m and n! + m both prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `8`. `H1` is the finite range, with least witnesses `m = 0, 1, 5, 7, 19, 19, 31`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a075409_R1

open OMA.S_oeis_a075409

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 8 → ∃ m : ℕ, m < n.factorial ∧ Nat.Prime (n.factorial - m) ∧ Nat.Prime (n.factorial + m)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → ∃ m : ℕ, m < n.factorial ∧ Nat.Prime (n.factorial - m) ∧ Nat.Prime (n.factorial + m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075409.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a075409_R1
