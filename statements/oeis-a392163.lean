import Mathlib

/-!
# A392163: Terms of A055932 that are products of two or more consecutive composite integers

Source: https://oeis.org/A392163
Credit: @Cameron-Lyons

Definition (OEIS, verbatim): "Terms of A055932 that are products of two or more consecutive
composite integers." A055932 consists of 1 and the "prime-complete" numbers: "it has a complete
contiguous set of prime divisors from 2 to its greatest prime divisor."

Comment (verbatim in the entry): "This sequence is the finite sequence of all prime-complete
products of k consecutive composite integers. It comprises exactly 33 terms." The keywords are
`fini,full`, and the 33 terms are the listed data. `main` states this completeness claim: the
set of numbers in A055932 that are products of `k ≥ 2` consecutive composite integers is exactly
the set of the 33 listed terms.

## Encoding

* `m, m + 1, ..., m + k - 1` are `k` consecutive integers, each composite (`1 < m + i` and not
  prime), and their product is `∏ i ∈ Finset.range k, (m + i)`.
* `N` is in A055932 iff every prime `p` that is at most some prime divisor `q` of `N` also divides
  `N` (for `N = 1` this holds vacuously, matching the convention that 1 is a term of A055932).
-/

namespace OMA.S_oeis_a392163

/-- `N` has a complete contiguous set of prime divisors from 2 to its greatest prime divisor
(the terms of A055932). -/
def IsPrimeComplete (N : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q ∣ N → p ≤ q → p ∣ N

/-- `N` is a product of `k ≥ 2` consecutive composite integers. -/
def IsConsecutiveCompositeProduct (N : ℕ) : Prop :=
  ∃ m k : ℕ, 2 ≤ k ∧ (∀ i < k, 1 < m + i ∧ ¬ (m + i).Prime) ∧
    N = ∏ i ∈ Finset.range k, (m + i)

/-- A392163 is finite with exactly the 33 listed terms. -/
theorem main :
    {N : ℕ | IsPrimeComplete N ∧ IsConsecutiveCompositeProduct N} =
      {72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750, 50400, 117600, 147840,
        166320, 194040, 291060, 510510, 970200, 2942940, 4324320, 5762400, 9147600, 17297280,
        19136250, 43243200, 85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580} := by
  sorry

end OMA.S_oeis_a392163
