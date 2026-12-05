import Mathlib

/-!
# A260371: difference between A260351(n) and the largest metadrome in base n

Source: https://oeis.org/A260371
-- Credit: @julianibarz

Statement:
Conjecture: a(3k+1) = 3k.

Conventions:
- Offset 2: the sequence is defined for bases n >= 2, with initial terms
  a(2) = 0, a(3) = 0, a(4) = 3, a(5) = 20, a(6) = 0, a(7) = 6, a(8) = 56, a(9) = 0, a(10) = 9.
- Because the offset is 2, the conjecture a(3k+1) = 3k is quantified over all k >= 1
  (so 3k + 1 >= 4 >= 2).
- The base-n digits of x are [0] when x = 0 and Nat.digits n x when x > 0.
- largestMissingDigit n x is the largest digit d < n not appearing among the base-n digits of x
  (or 0 if all digits below n appear in x). Thus orbitStep n x = x + largestMissingDigit n x is
  nondecreasing and fixes x precisely when every nonzero digit 1, ..., n - 1 appears in x.
- A260351(n) is defined as sSup of the orbit { (orbitStep n)^[k] 0 | k : N }; for every n >= 2,
  this orbit is nondecreasing and bounded above (by n * A023811(n) + n), hence eventually constant,
  so sSup equals its limit.
- A023811(n), the largest metadrome in base n (base-n digits 1, 2, ..., n - 1 in strictly ascending
  order), is defined as sum_{j=1}^{n-1} j * n^(n - 1 - j), matching the entry's Mathematica code.
- a(n) is defined in Z as (a260351 n : Z) - (a023811 n : Z) to avoid N-subtraction truncation.
- Note: OEIS A260371's own terms satisfy a(3k+1) = 3k for k = 1, 2, 3, 4 (a(4) = 3, a(7) = 6,
  a(10) = 9, a(13) = 12), while later terms added in Aug 2015 list a(16) = 270 and a(19) = 124182;
  the statement here faithfully translates the conjecture as recorded in the OEIS entry.
-/

namespace OMA.S_oeis_a260371

/-- The base-`n` digits of `x`, with `0` represented by `[0]` and positive `x` by `Nat.digits n x`. -/
def baseDigits (n x : ℕ) : List ℕ :=
  if x = 0 then [0] else Nat.digits n x

/-- The largest base-`n` digit `< n` not appearing in `baseDigits n x` (or `0` if all digits appear). -/
def largestMissingDigit (n x : ℕ) : ℕ :=
  ((Finset.range n).filter (fun d => d ∉ baseDigits n x)).sup id

/-- One step of the map `x ↦ x + (largest digit not in x)` in base `n`. -/
def orbitStep (n x : ℕ) : ℕ :=
  x + largestMissingDigit n x

/-- OEIS A260351: the limit of the orbit of `0` under `orbitStep n` in base `n`. -/
noncomputable def a260351 (n : ℕ) : ℕ :=
  sSup (Set.range (fun k : ℕ => (orbitStep n)^[k] 0))

/-- OEIS A023811: the largest metadrome in base `n` (base-`n` digits `1, 2, ..., n - 1`). -/
def a023811 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 n, j * n ^ (n - 1 - j)

/-- OEIS A260371: `a(n) = A260351(n) - A023811(n)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  (a260351 n : ℤ) - (a023811 n : ℤ)

/-- Conjecture in OEIS A260371: `a(3k + 1) = 3k` for all `k ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → a (3 * k + 1) = (3 * k : ℤ) := by
  sorry

end OMA.S_oeis_a260371
