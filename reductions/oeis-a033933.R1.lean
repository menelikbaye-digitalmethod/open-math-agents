import OMAStatements.S_oeis_a033933
import Mathlib

/-!
Reduction oeis-a033933.R1: the least `m` with `n! - m` prime has no prime factor `≤ n`.

Let `n ≥ 3` and let `m` be least with `n! - m` prime.  If a prime `q ≤ n` divided `m`, it would
divide `n!` and hence the prime `n! - m`, forcing `n! - m = q ≤ n`.  But Bertrand's postulate gives
a prime `r` with `n < r ≤ 2n ≤ n!`, and `k = n! - r` is a smaller admissible offset.  So every
prime factor of `m` exceeds `n`, and a composite `m` satisfies `m ≥ (minFac m)² ≥ (n + 1)²`.  This
classical sieve argument (the one behind Fortunate numbers) is H1.

H2 is the open core: the largest prime below `n!` lies within `(n + 1)²` of it.
-/

namespace OMA.R_oeis_a033933_R1

/-- The least offset is `1`, a prime, or at least `(n + 1)²`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → IsLeast {k : ℕ | (n.factorial - k).Prime} m →
    m = 1 ∨ m.Prime ∨ (n + 1) ^ 2 ≤ m

/-- The least offset is below `(n + 1)²`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m < (n + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033933.main := by
  intro h1 h2 n m hn hm
  rcases h1 n m hn hm with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h2 n m hn hm) (not_lt.mpr h)

end OMA.R_oeis_a033933_R1
