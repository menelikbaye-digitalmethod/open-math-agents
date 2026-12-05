import Mathlib

/-!
# A129598: a(n) = n * A111089(n)

Source: https://oeis.org/A129598
Related: https://oeis.org/A111089, https://oeis.org/A050399, https://oeis.org/A009195

Conjecture 2 of the entry (Antti Karttunen, May 01 2007), quoted:
"Conjecture 2: for all n > 1, a(n) divides A050399(n)."

Formalization notes.
* A111089(n) is the largest prime factor of 2n (offset 1). It is written as the supremum of the
  prime factors of `2 * n`, so A111089(1) = 2 as in the data.
* a(n) = n * A111089(n), offset 1 (data 2, 4, 9, 8, 25, 18, ...).
* A009195(k) = gcd(phi(k), k).
* A050399(n) is the least k >= 1 with A009195(k) = n (offset 1). It is written as `sInf` of
  that set of positive integers.
* The entry also states a Conjecture 1, that a(n) differs from A050399(n) exactly at the
  positions in A089966. Its own example list contains n = 30 (a(30) = 150, A050399(30) = 450),
  while 30 is not in A089966 (omega(30) = 3, gpf(30) mod lpf(30) = 1), so that claim has no
  consistent literal reading and is not formalized here. Only the precise Conjecture 2 is.
-/

namespace OMA.S_oeis_a129598

/-- A111089: largest prime factor of `2 * n`. -/
def A111089 (n : ℕ) : ℕ := (2 * n).primeFactors.sup id

/-- A129598: `n * A111089 n`. -/
def a (n : ℕ) : ℕ := n * A111089 n

/-- A009195: `gcd (φ k) k`. -/
def A009195 (k : ℕ) : ℕ := Nat.gcd (Nat.totient k) k

/-- A050399: least `k ≥ 1` with `A009195 k = n`. -/
noncomputable def A050399 (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ A009195 k = n}

/-- Conjecture 2 of A129598. -/
theorem main : ∀ n : ℕ, 1 < n → a n ∣ A050399 n := by
  sorry

end OMA.S_oeis_a129598
