import Mathlib

/-!
# Difficult examples for Frankl's union-closed conjecture

Source: https://mathoverflow.net/questions/47419 (asked by gowers): examples of union-closed
families that defeat natural strengthenings of Frankl's union-closed conjecture.

Call an element abundant in a family `A` if it lies in at least half of the members of `A`.
If `A` contains a singleton `{x}` then `x` is abundant, and if `A` contains a two-element set
`{x, y}` then `x` or `y` is abundant. This suggests the strengthening "a smallest non-empty
member of a finite union-closed family contains an abundant element", which the answer
(Poonen's example, from the survey of Bruhn and Schaudt) shows is false. This file states that
refutation: the strengthening fails for some finite union-closed family of subsets of a finite
ground set `Fin n`.
-/

namespace OMA.S_mo_47419

theorem main : ¬ ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    (∀ S ∈ A, ∀ T ∈ A, S ∪ T ∈ A) →
    ∀ S ∈ A, S.Nonempty → (∀ T ∈ A, T.Nonempty → S.card ≤ T.card) →
      ∃ x ∈ S, A.card ≤ 2 * (A.filter (fun T => x ∈ T)).card := by
  sorry

end OMA.S_mo_47419
