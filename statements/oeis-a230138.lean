import Mathlib

/-!
# A230138: List of those primes p with p + 2 and 2*p - 5 both prime

Source: https://oeis.org/A230138
Credit: @eltociear

The entry lists the primes `p` for which `p + 2` and `2*p - 5` are prime, and points to
the conjectures of Zhi-Wei Sun in A230140 and A230141. Part (i) of the conjecture in
A230140 says that every `n > 2` is a sum of three terms of A230138, and that entry notes:
"Note that part (i) of this conjecture implies that there are infinitely many primes in
A230138." `main` states that consequence: the set of terms of A230138 is infinite.

Checked numerically: the first 58 terms below 5000 are
5, 11, 17, 29, 59, 71, 101, 137, 149, 179, ... (matching the OEIS data).
-/

namespace OMA.S_oeis_a230138

/-- `p` is a term of A230138: `p`, `p + 2` and `2p - 5` are prime. -/
def InA230138 (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime ∧ (2 * p - 5).Prime

theorem main : Set.Infinite {p : ℕ | InA230138 p} := by
  sorry

end OMA.S_oeis_a230138
