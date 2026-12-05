import Mathlib

/-!
# OEIS A216063: highest power of n with no two identical digits in succession

Source: https://oeis.org/A216063
Credit: Sudharsan Rajendiran

A216063(n) (offset 2) is the (conjectured) highest exponent k such that the decimal expansion of
n^k has no two identical digits in succession; data 126, 133, 63, 32, 26, 27, 42, 33, 1, 16, ...
Charles R. Greathouse IV (Sep 17 2012) suggests, from a naive heuristic, the weaker conjecture
that this sequence is bounded.

We state that conjecture: there is a single bound B such that for every n ≥ 2 and every k, if the
decimal expansion of n^k has no two identical adjacent digits then k ≤ B. (In particular every
term is well defined, i.e. each n ≥ 2 has only finitely many such powers.)

Conventions: digits are taken from Nat.digits 10 (least significant first); having two identical
adjacent digits does not depend on the reading direction. The exponent k = 0 (n^0 = 1) is allowed,
matching the terms a(n) = 0.
-/

namespace OMA.S_oeis_a216063

/-- The decimal expansion of m has no two identical digits in succession. -/
def NoAdjEqDigits (m : ℕ) : Prop :=
  ∀ i : ℕ, i + 1 < (Nat.digits 10 m).length →
    (Nat.digits 10 m).getD i 0 ≠ (Nat.digits 10 m).getD (i + 1) 0

/-- Greathouse's conjecture: A216063 is bounded. -/
theorem main : ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, NoAdjEqDigits (n ^ k) → k ≤ B := by
  sorry

end OMA.S_oeis_a216063
