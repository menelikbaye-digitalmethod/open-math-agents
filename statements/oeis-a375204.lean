import Mathlib

/-!
# OEIS A375204: Record values in A375202

Source: https://oeis.org/A375204
Credit: Sudharsan Rajendiran

A375202(n) (offset 0) is the least integer `x ≥ 0` such that `n = x^2 + y^2 + z^2` for some integers
`y, z`, or -1 if there is no such `x`. A375204 lists its record values: the numbers `k` such that
`k = A375202(m)` for some `m` with `A375202(j) < k` for all `j < m` (0, 1, 2, 3, 4, 5, 6, 8, 9, ...).
Chai Wah Wu conjectured (Oct 2024): all powers of 2, all 3*(powers of 2) and all 5*(powers of 2)
are terms, and all terms are 5-smooth. We state all four claims, as a conjunction.

Conventions: `a n : ℤ` uses `Nat.find` for the least `x` (with `open Classical`). The first term
0 (= A375202(0)) is not 5-smooth in the usual sense, so the 5-smoothness claim is stated for the
positive terms: their prime factors lie in `{2, 3, 5}`.
-/

namespace OMA.S_oeis_a375204

open Classical in
/-- A375202(n): the least `x ≥ 0` with `n = x^2 + y^2 + z^2`, or -1 if none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 then (Nat.find h : ℤ) else -1

/-- `v` is a record value of A375202. -/
def IsRecord (v : ℤ) : Prop := ∃ m : ℕ, a m = v ∧ ∀ j : ℕ, j < m → a j < v

theorem main :
    (∀ k : ℕ, IsRecord ((2 : ℤ) ^ k)) ∧
    (∀ k : ℕ, IsRecord (3 * (2 : ℤ) ^ k)) ∧
    (∀ k : ℕ, IsRecord (5 * (2 : ℤ) ^ k)) ∧
    (∀ v : ℕ, 1 ≤ v → IsRecord (v : ℤ) → v.primeFactors ⊆ {2, 3, 5}) := by
  sorry

end OMA.S_oeis_a375204
