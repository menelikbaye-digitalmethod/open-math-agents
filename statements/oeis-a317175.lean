import Mathlib

/-!
# OEIS A317175: least multiplier making m * n contain k as a substring

Source: https://oeis.org/A317175
Credit: Sudharsan Rajendiran

A317175 is the square array `T(n, k)`, `n > 0`, `k > 0`, where `T(n, k)` is the least `m > 0` such
that the decimal representation of `m * n` contains that of `k` as a substring. The entry shows
that every column is bounded (`T(n, k) ≤ 10 k`) and states that the conjectured maximum values of
the first 9 columns are `5, 12, 17, 32, 25, 24, 35, 32, 72`. We state: for each `k = 1, ..., 9`,
the maximum of `T(n, k)` over all `n > 0` exists and equals the listed value (it is attained and is
an upper bound), as `IsGreatest`.

Conventions: substrings are compared on the little-endian digit lists `Nat.digits 10`; being a
contiguous sublist (`List.IsInfix`) is invariant under reversing both lists, and `k > 0` has no
leading zeros, so this is the usual substring relation. `T` is defined with `sInf` (the set is
nonempty, as shown in the entry).
-/

namespace OMA.S_oeis_a317175

/-- `T(n, k)`: the least `m > 0` such that the decimal digits of `k` occur as a substring of
those of `m * n`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Nat.digits 10 k <:+: Nat.digits 10 (m * n)}

/-- The conjectured maxima of the columns `k = 1, ..., 9` (index `k - 1`). -/
def colMax : List ℕ := [5, 12, 17, 32, 25, 24, 35, 32, 72]

/-- Conjecture: for `1 ≤ k ≤ 9`, the maximum of column `k` is `colMax[k-1]`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
    IsGreatest {t : ℕ | ∃ n : ℕ, 0 < n ∧ T n k = t} (colMax.getD (k - 1) 0) := by
  sorry

end OMA.S_oeis_a317175
