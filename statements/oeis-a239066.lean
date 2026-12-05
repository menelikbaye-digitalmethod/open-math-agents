import Mathlib

/-!
# A239066: Triangle read by rows: row n lists the smallest positive ideal multigrade of degree n, or 2n+2 zeros if none.

Source: https://oeis.org/A239066
Credit: @gawydion

A positive multigrade of degree `n` and size `s` is a pair of distinct multisets of positive
integers `X` and `Y`, each of cardinality `s`, with equal `k`-th power sums for all
`1 ≤ k ≤ n`. It is ideal when `s = n + 1`. Following Borwein, Lisonek, and Percival (2003)
and the rows tabulated in OEIS A239066, size/smallness is measured by the maximum element
of the multigrade. OEIS A239066 conjectures that the listed positive ideal multigrades of
degrees 5, 6, 7, 8, and 9 (with maximum elements 17, 85, 51, 199, and 627 respectively) are
the smallest possible. (The OEIS comment also mentions degree 10, though no ideal multigrade
of degree 10 / size 11 is known and the OEIS table ends at row 9.)
-/

namespace OMA.S_oeis_a239066

/-- A pair `(X, Y)` of distinct multisets of positive integers of cardinality `n + 1`
    whose `k`-th power sums agree for all `1 ≤ k ≤ n`. -/
def IsPositiveIdealMultigrade (n : ℕ) (X Y : Multiset ℕ) : Prop :=
  X.card = n + 1 ∧
  Y.card = n + 1 ∧
  X ≠ Y ∧
  (∀ x ∈ X, 0 < x) ∧
  (∀ y ∈ Y, 0 < y) ∧
  ∀ k ∈ Finset.Icc 1 n, (X.map (· ^ k)).sum = (Y.map (· ^ k)).sum

/-- `M` is the smallest possible maximum element of a positive ideal multigrade of degree `n`. -/
def IsSmallestMaxIdealMultigrade (n M : ℕ) : Prop :=
  (∃ X Y : Multiset ℕ,
    IsPositiveIdealMultigrade n X Y ∧ (∀ x ∈ X, x ≤ M) ∧ (∀ y ∈ Y, y ≤ M)) ∧
  (∀ X Y : Multiset ℕ,
    IsPositiveIdealMultigrade n X Y → (∃ x ∈ X, M ≤ x) ∨ (∃ y ∈ Y, M ≤ y))

/-- OEIS A239066 conjectures that the listed rows for degrees 5, 6, 7, 8, and 9 attain the
    smallest maximum element (17, 85, 51, 199, and 627). Its prose mentions degree 10, but no
    ideal multigrade of degree 10 / size 11 is known and the table ends at row 9. -/
theorem main :
    IsSmallestMaxIdealMultigrade 5 17 ∧
    IsSmallestMaxIdealMultigrade 6 85 ∧
    IsSmallestMaxIdealMultigrade 7 51 ∧
    IsSmallestMaxIdealMultigrade 8 199 ∧
    IsSmallestMaxIdealMultigrade 9 627 := by
  sorry

end OMA.S_oeis_a239066
