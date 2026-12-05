import OMAStatements.S_oeis_a159802
import Mathlib

/-!
# Reduction oeis-a159802.R1: a prime in the first half of the gap after an even square, up to 500 and the open tail

The statement asks for a prime `p` with `4 m ^ 2 + 1 ≤ p < (2 m + 1) ^ 2 - 2 m` for every
`m ≥ 1`, a half of Oppermann's conjecture at even squares. The cut separates a verified range,
as the reduction `LegendreConjecture.legendre_conjecture.R1` of this repository does for
Legendre's conjecture.

* `H1`: `1 ≤ m ≤ 500`, a finite search among numbers below `1001 ^ 2`.
* `H2`: `m > 500`, the open tail.
-/

-- Reduction oeis-a159802.R1 of oeis-a159802
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a159802_R1

/-- The prime exists for `1 ≤ m ≤ 500`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 500 → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

/-- The prime exists for `m > 500`: the open tail. -/
def H2 : Prop := ∀ m : ℕ, 500 < m → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159802.main := by
  intro h1 h2 m hm
  by_cases c : m ≤ 500
  · exact h1 m hm c
  · exact h2 m (by omega)

end OMA.R_oeis_a159802_R1
