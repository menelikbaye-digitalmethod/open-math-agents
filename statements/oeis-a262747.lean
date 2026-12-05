import Mathlib

/-!
# OEIS A262747: writing n as x^2 + y^2 + phi(z^2) with 2 | x*y*z

Source: https://oeis.org/A262747
Credit: Sudharsan Rajendiran

A262747(n) is the number of ordered ways to write `n` as `x^2 + y^2 + phi(z^2)` with
`0 ≤ x ≤ y`, `z > 0`, `2 | x*y*z`, and a restriction on `z` requiring `phi(k^2)` to be bounded by
`n` for all `0 < k < z`, where `phi` is Euler's totient function (offset 1). Zhi-Wei Sun
conjectured (Sep 30 2015) that `a(n) > 0` for all `n > 0`, and `a(n) = 1` only for
`n = 1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759, 923,
1443, 1551, 1839, 2739, 2883`.

Conventions: the OEIS name writes the restriction as `phi(k^2) < n for all 0 < k < z`, but the
Mathematica program in the entry (which produced the data) only stops at the first `z` with
`phi(z^2) > n`, i.e. it uses `phi(k^2) ≤ n for all 0 < k < z`; the strict version disagrees with the
listed data (at `n = 20`, the data value is 3). We follow the data and use `≤`. The conjecture is
stated as `0 < a n` for `n > 0`, and `a(n) = 1 only for n in L` as the implication
`a n = 1 → n ∈ L`. Triples are counted with `x, y ≤ n` and `1 ≤ z ≤ n`, which loses nothing since
`z ≤ z * phi z = phi(z^2) ≤ n`.
-/

namespace OMA.S_oeis_a262747

/-- A262747(n): the number of `(x, y, z)` with `x^2 + y^2 + phi(z^2) = n`, `x ≤ y`, `z > 0`,
`2 | x*y*z`, and `phi(k^2) ≤ n` for all `0 < k < z`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.Icc 1 n).filter
    (fun q => q.1 ^ 2 + q.2.1 ^ 2 + Nat.totient (q.2.2 ^ 2) = n ∧ q.1 ≤ q.2.1 ∧
      2 ∣ q.1 * q.2.1 * q.2.2 ∧ ∀ k ∈ Finset.Ioo 0 q.2.2, Nat.totient (k ^ 2) ≤ n)).card

/-- Sun's conjecture: `a(n) > 0` for all `n > 0`, and `a(n) = 1` only for the listed `n`. -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    (∀ n : ℕ, a n = 1 →
      n ∈ ({1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759,
        923, 1443, 1551, 1839, 2739, 2883} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a262747
