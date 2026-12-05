import Mathlib

/-!
# A090520: no term is zero

Source: https://oeis.org/A090520
Credit: @ivillar

Status: open conjecture (Amarnath Murthy, Dec 07 2003), as listed in the entry.

A090520 (offset 1, Amarnath Murthy, Dec 07 2003): primes arising in A090519, or 0 if
A090519(n) = 0; data 5, 7, 43, 769, 1123, 52631, 1428571, ...
A090519 (offset 1): smallest prime p such that floor((10^n)/p) is prime, or 0 if no such number
exists.

Comment of the entry: Conjecture: No term is zero.

Formalization notes:
* `A090519 n` is the smallest prime p with floor(10^n / p) prime (`Nat.find`), or 0 if there is
  none; floor(10^n / p) is the natural division `10 ^ n / p`.
* `a n` is the prime arising, floor(10^n / A090519(n)), when such a p exists, and 0 otherwise.
* `main` is the conjecture: a(n) is not 0, for every n >= 1 (the offset is 1).
-/

namespace OMA.S_oeis_a090520

open Classical in
/-- A090519(n): the smallest prime p such that floor(10^n / p) is prime, or 0 if none. -/
noncomputable def A090519 (n : ℕ) : ℕ :=
  if h : ∃ p : ℕ, p.Prime ∧ (10 ^ n / p).Prime then Nat.find h else 0

open Classical in
/-- A090520(n): the prime floor(10^n / A090519(n)) arising in A090519, or 0 if A090519(n) = 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  if ∃ p : ℕ, p.Prime ∧ (10 ^ n / p).Prime then 10 ^ n / A090519 n else 0

/-- Murthy's conjecture: no term is zero. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a090520
