import Mathlib

/-!
# A267840: symmetric-difference-closed 4-sets of matchings

Source: https://oeis.org/A267840 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`a(n)` is the number of symmetric-difference-closed 4-sets consisting of the empty set and sets
of pairwise disjoint 2-subsets of `{1, 2, ..., n}`. Offset `1`, data
`0, 0, 0, 3, 15, 105, 525, 3255, 17703, 112455, 669735, ...`.

Conjecture (Vaclav Kotesovec, Apr 10 2016): for `n ≥ 6`,
`(n-4)(n-2) a(n) = 3(n^2-5n+5) a(n-1) + (n-1)(4n^2-27n+41) a(n-2) - (n-2)(n-1)(8n-29) a(n-3)
  - (n-3)(n-2)(n-1)(3n-16) a(n-4) + 3(n-4)(n-3)(n-2)(n-1) a(n-5)`.

Conventions. The ground set is `Fin n`. A matching is a set `A` of 2-subsets of `Fin n` whose
distinct members are disjoint. `a n` counts the 4-element sets `S` of matchings with `∅ ∈ S`
that are closed under symmetric difference. The identity is stated over `ℤ`.
-/

namespace OMA.S_oeis_a267840

/-- The matchings on `Fin n`: sets of pairwise disjoint 2-subsets. -/
def matchings (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset.filter fun A =>
    ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f

/-- A267840: symmetric-difference-closed 4-sets of matchings containing the empty set. -/
def a (n : ℕ) : ℕ :=
  (((matchings n).powersetCard 4).filter fun S =>
    ∅ ∈ S ∧ ∀ A ∈ S, ∀ B ∈ S, symmDiff A B ∈ S).card

/-- Kotesovec's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 6 ≤ n →
    ((n : ℤ) - 4) * ((n : ℤ) - 2) * (a n : ℤ) =
      3 * ((n : ℤ) ^ 2 - 5 * n + 5) * (a (n - 1) : ℤ)
      + ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 27 * n + 41) * (a (n - 2) : ℤ)
      - ((n : ℤ) - 2) * ((n : ℤ) - 1) * (8 * (n : ℤ) - 29) * (a (n - 3) : ℤ)
      - ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (3 * (n : ℤ) - 16) * (a (n - 4) : ℤ)
      + 3 * ((n : ℤ) - 4) * ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (a (n - 5) : ℤ) := by
  sorry

end OMA.S_oeis_a267840
