import Mathlib

/-!
# OEIS A361322: binary encoding of the prime divisors of A361321(n)

Source: https://oeis.org/A361322
Credit: Sudharsan Rajendiran

A361321 is the lexicographically earliest infinite sequence of distinct elements of A000469
(1 and the nonprime squarefree numbers) such that, for `n > 2`, a(n) has a common factor with
a(n-1) but not with a(n-2). The entry for A361321 records the theorem that a(1) = 1, a(2) = 6, and
thereafter a(n) is the smallest nonprime squarefree number `m` not yet in the sequence such that
(i) gcd(m, a(n-1)) > 1, (ii) gcd(m, a(n-2)) = 1, and (iii) `m` does not divide a(n-1); we use this
greedy description as the definition. A361322(n) is the number whose binary expansion specifies
which primes divide A361321(n): bit `i - 1` is set iff the `i`-th prime divides A361321(n).

The entry conjectures that A361322 is a permutation of A057716, the nonpowers of 2 (0, 3, 5, 6, 7,
9, ...; it contains 0, and a(1) = 0). We state this as a bijection from the indices `n ≥ 1` onto
`{m | m is not a power of 2}`.

Conventions: `terms k` is the list `[A361321(k+2), ..., A361321(1)]` (newest first). The `i`-th prime
`p` has index `Nat.primeCounting p = i`, so it contributes `2 ^ (Nat.primeCounting p - 1)`. The
definitions reproduce the listed data of A361321 and A361322 (checked numerically).
-/

namespace OMA.S_oeis_a361322

/-- The next term of A361321 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | Squarefree m ∧ ¬ m.Prime ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 0 0) ∧
    Nat.gcd m (l.getD 1 0) = 1 ∧ ¬ m ∣ l.getD 0 0}

/-- `terms k = [A361321(k+2), ..., A361321(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [6, 1]
  | k + 1 => next (terms k) :: terms k

/-- A361321(n) for `n ≥ 1` (the value at `0` is junk). -/
noncomputable def A361321 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

/-- The binary encoding of the set of prime divisors of `m`. -/
def enc (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, 2 ^ (Nat.primeCounting p - 1)

/-- A361322(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := enc (A361321 n)

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | ∀ k : ℕ, m ≠ 2 ^ k} := by
  sorry

end OMA.S_oeis_a361322
