import Mathlib

/-!
# OEIS A355041: numbers k with A152763(2^k) < A152763(2^k - 1)

Source: https://oeis.org/A355041
Credit: Sudharsan Rajendiran

A355041 lists the numbers `k` such that `A152763(2^k) < A152763(2^k - 1)`, where A152763(n) is the
number of divisors of the Catalan number `C(n)` (A000108): 14, 18, 30, 42, ... Jianing Song
conjectured that there is no prime in this sequence. We state this conjecture: for every prime `p`,
`tau(C(2^p)) ≥ tau(C(2^p - 1))`.

Conventions: `catalan` is Mathlib's Catalan number, and `tau m = (Nat.divisors m).card`.
-/

namespace OMA.S_oeis_a355041

/-- A152763(n): the number of divisors of the Catalan number `C(n)`. -/
def A152763 (n : ℕ) : ℕ := (Nat.divisors (catalan n)).card

theorem main : ∀ p : ℕ, p.Prime → A152763 (2 ^ p - 1) ≤ A152763 (2 ^ p) := by
  sorry

end OMA.S_oeis_a355041
