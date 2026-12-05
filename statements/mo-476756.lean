import Mathlib

/-!
# A nonsingularity test for the elementary-symmetric coefficient matrix

Source: https://mathoverflow.net/questions/476756

A column consists of the coefficients of ∏(X − a) for its chosen set, up to row
reversal and an overall sign. A sufficient condition for nonsingularity is that the
sets admit an ordering in which every set after the first omits an element common
to all earlier sets. This works over any field, hence for subsets of the multiplicative
subgroup in the question.
-/

namespace OMA.S_mo_476756

open Polynomial
open scoped BigOperators

noncomputable def polynomial {K : Type*} [Field K] (S : Finset K) : K[X] :=
  ∏ a ∈ S, (X - C a)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (S : Fin (n+1) → Finset K),
      (∀ j, (S j).card = n) →
      (∀ j : Fin (n+1), j ≠ 0 → ∃ a : K, a ∉ S j ∧ ∀ i < j, a ∈ S i) →
      (Matrix.of (fun i j : Fin (n+1) => (polynomial (S j)).coeff i)).det ≠ 0 := by
  sorry

end OMA.S_mo_476756
