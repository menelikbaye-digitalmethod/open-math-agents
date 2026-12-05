import Mathlib

/-!
# OEIS A135908: clique number of the commuting graph of the symmetric group S_n

Source: https://oeis.org/A135908
Credit: Sudharsan Rajendiran

A135908(n) is the clique number of the commuting graph of the symmetric group `S_n` (offset 0;
the graph is empty for `n = 0, 1, 2`, and `a(n) = 0` there by the OEIS convention). Colin Barker
conjectured (Jul 2013) the recurrence `a(n) = a(n-1) + 3a(n-3) - 3a(n-4)` for `n > 7` and the g.f.
`-x^3 (3x^3 - 2x^2 - x - 2) / ((x - 1)(3x^3 - 1))`. We state both, the recurrence over `ℤ` and the
g.f. as an identity of formal power series over `ℤ` with the denominator multiplied across.

Conventions: the commuting graph of a group `G` has as vertices the noncentral elements of `G`
(those `g` with `g * h ≠ h * g` for some `h`), two distinct vertices being adjacent when they
commute. A clique is thus a finite set of noncentral permutations of `Fin n` that pairwise commute,
and `a n` is the largest size of such a set (`0` when there are no noncentral elements). This
matches the OEIS data, e.g. `a 3 = 2`, `a 4 = 3`, `a 5 = 5`.
-/

namespace OMA.S_oeis_a135908

/-- A135908(n): the maximum size of a set of pairwise commuting noncentral elements of the
symmetric group on `Fin n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))).filter (fun s =>
    (∀ g ∈ s, ∃ h : Equiv.Perm (Fin n), g * h ≠ h * g) ∧
      ∀ g ∈ s, ∀ h ∈ s, g * h = h * g)).sup Finset.card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (PowerSeries.mk fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      -X ^ 3 * (3 * X ^ 3 - 2 * X ^ 2 - X - 2) := by
  sorry

end OMA.S_oeis_a135908
