import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A274332: Balanced tournaments for 2n+1 players

Source: https://oeis.org/A274332

A274332 lists team sizes `n` for which there exists a balanced tournament for
`2n + 1` players in `2n + 1` matches: in each match one player rests and the
remaining `2n` players are partitioned into two equal teams of size `n`, such
that every pair of distinct players plays on the same team in exactly `n - 1`
matches and on opposite teams in exactly `n` matches.

The OEIS entry conjectures that this sequence is identical to A005097, i.e.,
the positive integers `n` for which `2n + 1` is prime.
-/

namespace OMA.S_oeis_a274332

/-- Existence of a balanced tournament for team size `n`: `2n + 1` players play
`2n + 1` matches, represented by `role m p : Option Bool` (`none` = resting,
`some true` = Team 1, `some false` = Team 2). -/
def HasBalancedTournament (n : ℕ) : Prop :=
  ∃ role : Fin (2 * n + 1) → Fin (2 * n + 1) → Option Bool,
    (∀ m,
      (Finset.univ.filter fun p => role m p = none).card = 1 ∧
      (Finset.univ.filter fun p => role m p = some true).card = n ∧
      (Finset.univ.filter fun p => role m p = some false).card = n) ∧
    (∀ p q, p ≠ q →
      (Finset.univ.filter fun m =>
        (role m p = some true ∧ role m q = some true) ∨
        (role m p = some false ∧ role m q = some false)).card = n - 1 ∧
      (Finset.univ.filter fun m =>
        (role m p = some true ∧ role m q = some false) ∨
        (role m p = some false ∧ role m q = some true)).card = n)

theorem main : ∀ n : ℕ, 1 ≤ n → (HasBalancedTournament n ↔ Nat.Prime (2 * n + 1)) := by
  sorry

end OMA.S_oeis_a274332
