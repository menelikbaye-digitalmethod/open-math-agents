import Mathlib

/-!
# OEIS A282350: Expansion of (Sum_{k>=0} x^(k*(5*k^2-5*k+2)/2))^15

Source: https://oeis.org/A282350
Credit: Sudharsan Rajendiran

A282350(n) (offset 0) is the coefficient of `x^n` in `(Sum_{k>=0} x^(k(5k^2-5k+2)/2))^15`, i.e. the
number of ways to write `n` as an ordered sum of 15 icosahedral numbers `k(5k^2-5k+2)/2` (A006564,
`k ≥ 0`). The entry recalls that Pollock conjectured that every number is the sum of at most 5
tetrahedral numbers and that every number is the sum of at most 7 octahedral numbers, and
conjectures that `a(n) > 0` for all `n ≥ 0` (extended conjecture: every number is the sum of at
most 15 icosahedral numbers). We state all three conjectures, as a conjunction.

Conventions: tetrahedral numbers are `k(k+1)(k+2)/6`, octahedral numbers `k(2k^2+1)/3`, icosahedral
numbers `k(5k^2-5k+2)/2`, all for `k ≥ 0` (the divisions are exact). Since 0 is such a number (at
`k = 0`), a sum of at most `m` of them is a sum of exactly `m` of them, written with
`f : Fin m → ℕ`. In `a n` the indices range over `0..n`, which suffices because the `k`-th
icosahedral number is at least `k`.
-/

namespace OMA.S_oeis_a282350

/-- The `k`-th icosahedral number (A006564). -/
def ico (k : ℕ) : ℕ := k * (5 * k ^ 2 - 5 * k + 2) / 2

/-- The `k`-th tetrahedral number. -/
def tet (k : ℕ) : ℕ := k * (k + 1) * (k + 2) / 6

/-- The `k`-th octahedral number. -/
def octa (k : ℕ) : ℕ := k * (2 * k ^ 2 + 1) / 3

/-- A282350(n): the number of ordered ways to write `n` as a sum of 15 icosahedral numbers. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin 15 → Fin (n + 1) => ∑ i, ico (f i) = n).card

theorem main :
    (∀ n : ℕ, ∃ f : Fin 5 → ℕ, n = ∑ i, tet (f i)) ∧
    (∀ n : ℕ, ∃ f : Fin 7 → ℕ, n = ∑ i, octa (f i)) ∧
    (∀ n : ℕ, 0 < a n) := by
  sorry

end OMA.S_oeis_a282350
