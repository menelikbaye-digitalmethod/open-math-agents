import Mathlib

/-!
# A370388: First appearance of prime_i in A369797 or 0 if no such appearance occurs, with p_0 being 1.

Source: https://oeis.org/A370388
Credit: @xor2k

Ridouane Oudra (Apr 26 2025), in the formula section of A370388:
  Conjectures:
  a(n) = (2/3) mod prime(n), for n>2.
  a(n) = (prime(n)*A039701(n) + 2)/3, for n>2.
  a(n) = A008864(n) - A283419(n), for n>2.
All three formulas of the block are stated (one conjunction, for every n > 2).

Definitions (each sequence by the name of its own entry):
* A369797 (offset 3): Denominator of the continued fraction
  1/(2-3/(3-4/(4-5/(...(n-1)-n/(n+2))))). Here `g k j` is the tail that starts at level k and has
  j further levels: `g k 0 = k + 2` and `g k (j+1) = k - (k+1)/g (k+1) j`, so that
  `g 2 (n-2) = 2-3/(3-4/(...(n-1)-n/(n+2)))` and `cf n = 1/g 2 (n-2)` is the value of the fraction,
  a rational number; A369797(n) is its denominator in lowest terms (`Rat.den`).
  Division in ℚ by 0 gives 0 in Lean, but this never happens here: every tail is a positive
  rational number for n ≥ 3 (checked exactly in Python for 3 ≤ n < 700).
* A370388 (offset 0): a(n) is the least index m ≥ 3 with A369797(m) = p_n, where p_0 = 1 and
  p_n = prime(n) for n ≥ 1, or 0 if there is no such index (`sInf` of the empty set of naturals
  is 0, which is exactly this convention).
* prime(n) is the n-th prime with prime(1) = 2: `Nat.nth Nat.Prime (n - 1)`.
* A039701(n) = n-th prime modulo 3.
* A008864(n) = prime(n) + 1.
* A283419(n) is the multiplicative inverse of 3 modulo the n-th prime (or 0 if none exists):
  the representative in [0, prime(n)) of the inverse of 3 in ZMod (prime n); the inverse of a
  non-unit of ZMod is 0 in Lean, which gives the value 0 for prime(2) = 3 as in the entry.

Reading choices:
* (2/3) mod prime(n) is read as the representative in [0, prime(n)) of 2 * 3^(-1) in the field
  ZMod (prime n) (for n > 2 the prime is at least 5, so 3 is invertible).
* The second formula uses the division of natural numbers (it is exact).
* The third formula is stated in ℤ.

Numerical check: a Python copy of the definitions gives
A369797(3..) = 7, 5, 13, 2, 19, 11, 5, 1, 31, 17, 37, 1, 43, 23, 1, 1, 1, 29, 61, 1, ... (compared with
DATA: identical for all 69 terms) and
a(0..) = 10, 6, 0, 4, 3, 8, 5, 12, 7, 16, 20, 11, 13, 28, 15, 32, 36, 40, 21, 23, ... (compared with
DATA: identical for all 67 terms, searching indices below 700).
-/

namespace OMA.S_oeis_a370388

/-- The tail of the continued fraction starting at level k with j further levels. -/
def g : ℕ → ℕ → ℚ
  | k, 0 => (k : ℚ) + 2
  | k, j + 1 => (k : ℚ) - ((k : ℚ) + 1) / g (k + 1) j

/-- The continued fraction 1/(2-3/(3-4/(4-5/(...(n-1)-n/(n+2))))), for n ≥ 3. -/
def cf (n : ℕ) : ℚ := 1 / g 2 (n - 2)

/-- A369797 (offset 3): the denominator of the continued fraction. -/
def A369797 (n : ℕ) : ℕ := (cf n).den

/-- prime(n), the n-th prime, prime(1) = 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A370388 (offset 0): first appearance of p_n in A369797 (p_0 = 1), or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 3 ≤ m ∧ A369797 m = (if n = 0 then 1 else prime n)}

/-- A039701 (offset 1): n-th prime modulo 3. -/
noncomputable def A039701 (n : ℕ) : ℕ := prime n % 3

/-- A008864 (offset 1): prime(n) + 1. -/
noncomputable def A008864 (n : ℕ) : ℕ := prime n + 1

/-- A283419 (offset 1): the multiplicative inverse of 3 modulo the n-th prime (or 0 if none exists). -/
noncomputable def A283419 (n : ℕ) : ℕ := ((3 : ZMod (prime n))⁻¹).val

/-- Oudra's three conjectured formulas, for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n →
    a n = ((2 : ZMod (prime n)) * (3 : ZMod (prime n))⁻¹).val ∧
    a n = (prime n * A039701 n + 2) / 3 ∧
    (a n : ℤ) = (A008864 n : ℤ) - (A283419 n : ℤ) := by
  sorry

end OMA.S_oeis_a370388
