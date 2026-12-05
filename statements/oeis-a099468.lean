import Mathlib

/-!
# A099468: Numbers n such that there are no primes < 2n in the sequence m(0)=n, m(k+1)=m(k)+4k

Source: https://oeis.org/A099468
Credit: @trnorga

The entry's comment (T. D. Noe) records:

  No others < 10^8. Note that 3 divides all these n > 1. This sequence is conjectured to be
  complete.

`main` states that completeness: any `n` with the defining property is one of the listed terms.

Translation notes.

* `m n k` is the sequence `m(0) = n`, `m(k+1) = m(k) + 4k`, closed form `m(k) = n + 2k(k-1)`
  (the entry uses this in its EXAMPLE: for `n = 45` the values are `45, 49, 57, 69, 85`).
* `Good n` says: no term `m(k)` below `2n` is prime — exactly the defining condition.
* Parity: `m(k) = n + 2k(k-1)` is congruent to `n` modulo 2, so for even `n ≥ 4` every term of
  the sequence is even and the condition holds vacuously (only `n = 2` fails, at `m(0) = 2`).
  The data line therefore lists odd terms only, which is the intended sequence (the entry's
  own MATHEMATICA scans `m` in steps of 2); `main` is stated for odd `n`, and the odd terms
  below 200000 are exactly the 18 terms listed, `1, 21, 45, 51, 81, 213, ..., 5133`.
-/

namespace OMA.S_oeis_a099468

/-- The sequence `m(0) = n`, `m(k+1) = m(k) + 4k`, in closed form `m(k) = n + 2k(k-1)`. -/
def m (n k : ℕ) : ℕ := n + 2 * k * (k - 1)

/-- `n` has the defining property of the sequence: there are no primes `< 2n` among
`m(0), m(1), m(2), ...`. -/
def Good (n : ℕ) : Prop := ∀ k : ℕ, m n k < 2 * n → ¬ (m n k).Prime

/-- The terms of A099468 as listed in the entry's data line. -/
def terms : Finset ℕ :=
  {1, 21, 45, 51, 81, 213, 249, 315, 477, 525, 681, 891, 1143, 1221, 1851, 1965, 2415, 5133}

/-- Conjecture of OEIS A099468: the sequence is complete. -/
theorem main : ∀ n : ℕ, Odd n → Good n → n ∈ terms := by
  sorry

end OMA.S_oeis_a099468
