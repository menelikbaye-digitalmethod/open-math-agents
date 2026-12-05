import Mathlib

/-!
# A321992: a(n) is the least prime q different from p = prime(n) such that 2^(q-1) == 1 (mod p), or 0 if no such prime exists.

Source: https://oeis.org/A321992
Credit: @ivillar

Status: false as stated (counterexample n = 2: p = 3, a(2) = 5, while A014664(2)^2 = 2^2 = 4;
also n = 4: p = 7, a(4) = 13 and A014664(4)^2 = 9), kept as the target of a disproof.

Conjecture (Thomas Ordowski, Mar 15 2019), in the comments of A321992:
a(n) is the smallest prime q <> p such that q == 1 (mod ord_{p}(2)), where
ord_{p}(2) = A002326((p-1)/2) = A014664(n). Strong conjecture: a(n) < A014664(n)^2.

A321992 (offset 1, M. F. Hasler, Mar 15 2019): data 0, 5, 13, 13, 31, 37, 41, 37, 67, 113, 11,
73, ...
A014664 (offset 2): order of 2 modulo the n-th prime; data 2, 4, 3, 10, 12, 8, 18, 11, ...

Formalization notes:
* prime(n) is `Nat.nth Nat.Prime (n - 1)` (so prime(1) = 2). a(n) is the infimum of the set of
  primes q ≠ prime(n) with 2^(q-1) ≡ 1 (mod prime(n)); `sInf` of the empty set is 0, which is
  the convention "or 0 if no such prime exists" of the name.
* A014664(n) is the multiplicative order of 2 in `ZMod (prime(n))`, for n ≥ 2 (offset 2).
* The strong conjecture is stated for every n ≥ 2, the range of A014664 (no range is given). On
  the data it fails exactly at n = 2 and n = 4 and holds for the other listed n.
-/

namespace OMA.S_oeis_a321992

/-- prime(n), n ≥ 1. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A321992(n): the least prime q ≠ prime(n) with 2^(q-1) ≡ 1 (mod prime(n)), or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ q ≠ prime n ∧ 2 ^ (q - 1) ≡ 1 [MOD prime n]}

/-- A014664(n): the order of 2 modulo prime(n) (n ≥ 2). -/
noncomputable def A014664 (n : ℕ) : ℕ := orderOf (2 : ZMod (prime n))

/-- Ordowski's strong conjecture, for every n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n < A014664 n ^ 2 := by
  sorry

end OMA.S_oeis_a321992
