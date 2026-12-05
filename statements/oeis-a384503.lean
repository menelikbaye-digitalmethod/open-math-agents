import Mathlib

/-!
# OEIS A384503: least novel k sharing a factor with a(n-2) or coprime to a(n-1)

Source: https://oeis.org/A384503
Credit: Sudharsan Rajendiran

A384503 (offset 1) starts `1, 2, 3`; thereafter, with `i = a(n-2)` and `j = a(n-1)`, `a(n)` is the
smallest positive integer `k` not already in the sequence such that `gcd(i, k) > 1` if
`gcd(i, j) = 1`, and `gcd(j, k) = 1` if `gcd(i, j) > 1`. David James Sycamore (May 2025)
conjectures that the sequence is a permutation of the positive integers, with the primes occurring
in increasing order.

Conventions: the admissible set is always nonempty (it contains all large multiples of `i`, resp.
all large primes), so the next term is its `sInf`; this greedy sequence is the lexicographically
earliest infinite one. `terms k` lists the first `k + 3` terms, newest first. A permutation of the
positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; primes in order means that
prime terms increase with the index.
-/

namespace OMA.S_oeis_a384503

/-- The term following the earlier terms `l` (listed newest first; `l` has at least 2 entries). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let j := l.getD 0 0
  let i := l.getD 1 0
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    ((Nat.gcd i j = 1 ∧ 1 < Nat.gcd i k) ∨ (1 < Nat.gcd i j ∧ Nat.gcd j k = 1))}

/-- The first `k + 3` terms of A384503, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A384503(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n := by
  sorry

end OMA.S_oeis_a384503
