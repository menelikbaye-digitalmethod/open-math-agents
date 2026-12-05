import Mathlib

/-!
# A374717: a Doudna-like recursion over the primes prime(2^k)

Source: https://oeis.org/A374717
Author of the entry: David James Sycamore, Jul 17 2024.

Name: "For n a power of 2, a(n) = n. Otherwise let k = n - 2^j (> 0) where 2^j is the
greatest power of 2 not exceeding n, then a(n) = least novel m*a(k); m a term in A033844."

Conjecture (from the entry): "Conjectured to be a permutation of A318400, numbers whose
prime factorization consists only of primes with indices 2^k (terms in A033844)."

Formalization notes.
* Offset 1: `a n` is A374717(n) for `n ≥ 1`.
* `P i` is A033844(i) = prime(2^i) for `i ≥ 0` (2, 3, 7, 19, 53, ...). `Nat.nth Nat.Prime k`
  is the (k+1)-th prime, so prime(2^i) is `Nat.nth Nat.Prime (2^i - 1)`.
* `vals n` is the list [a(1), ..., a(n)]. `next n L` computes a(n) from L = [a(1), ..., a(n-1)]:
  if n = 2^j with j = floor(log2 n) then a(n) = n; otherwise k = n - 2^j and a(n) is the least
  number of the form P i * a(k) that does not occur in L ("least novel"). `L.getD (k-1) 0`
  is a(k).
* A318400 (which starts 1, 2, 3, 4, 6, 7, ...) is the set of positive m all of whose prime
  factors are of the form prime(2^i); `InA318400` expresses this.
* "Permutation of A318400": the map n ↦ a(n) on n ≥ 1 is injective and its range is exactly
  A318400.
-/

namespace OMA.S_oeis_a374717

/-- A033844(i) = prime(2^i). -/
noncomputable def P (i : ℕ) : ℕ := Nat.nth Nat.Prime (2 ^ i - 1)

/-- a(n) computed from the list L = [a(1), ..., a(n-1)]. -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  if n = 2 ^ Nat.log 2 n then n
  else sInf {v : ℕ | (∃ i, v = P i * L.getD (n - 2 ^ Nat.log 2 n - 1) 0) ∧ v ∉ L}

/-- `vals n` = [a(1), ..., a(n)]. -/
noncomputable def vals : ℕ → List ℕ
  | 0 => []
  | n + 1 => vals n ++ [next (n + 1) (vals n)]

/-- A374717(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (vals n).getD (n - 1) 0

/-- Membership in A318400: all prime factors are primes with index a power of 2. -/
def InA318400 (m : ℕ) : Prop := 0 < m ∧ ∀ p ∈ m.primeFactors, ∃ i, p = P i

theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ v : ℕ, InA318400 v ↔ ∃ n, 1 ≤ n ∧ a n = v) := by
  sorry

end OMA.S_oeis_a374717
