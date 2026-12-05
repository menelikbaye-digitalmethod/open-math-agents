import Mathlib

/-!
# General points plus a few arbitrary points imposing independent conditions

Source: https://mathoverflow.net/questions/203462
Credit: @zarnab222-dev

The source recalls: it is known that a small number (at most d+1) points always impose
independent conditions (without genericity assumptions) on plane curves of degree d. Stated here
over any field K: for m <= d+1 distinct points of P^2(K), given by nonzero representatives in
K^3 no two of which are proportional, and any prescribed values y_1, ..., y_m in K, some
homogeneous polynomial of degree d in three variables takes the value y_i at the i-th
representative. That is, evaluation from degree-d forms onto K^m is surjective, which is what
imposing independent conditions means (it does not depend on the chosen representatives).
-/

namespace OMA.S_mo_203462

theorem main : ∀ (K : Type) [Field K] (d m : ℕ), m ≤ d + 1 →
    ∀ p : Fin m → (Fin 3 → K), (∀ i, p i ≠ 0) → (∀ i j, i ≠ j → ∀ c : K, p i ≠ c • p j) →
    ∀ y : Fin m → K, ∃ F : MvPolynomial (Fin 3) K,
      F.IsHomogeneous d ∧ ∀ i, MvPolynomial.eval (p i) F = y i := by
  sorry

end OMA.S_mo_203462
