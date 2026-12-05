import Mathlib

/-!
# A question related to the separable quotient problem

Source: https://mathoverflow.net/questions/413266 (S Argyros, CC BY-SA 4.0).
Credit: @jeremyfo

The source: does every infinite dimensional Banach space `X` have an infinite dimensional
quotient `Y` which is isomorphic to a subspace of `ℓ^∞`? (A positive answer would reduce the
general separable quotient problem to the subspaces of `ℓ^∞`.)

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers.
* A quotient of `X` is `X ⧸ N` for a closed linear subspace `N`, with the quotient norm.
* `Y` is isomorphic to a subspace of `ℓ^∞` when there is a bounded linear map `S : Y → ℓ^∞`
  that is bounded below (`c ‖y‖ ≤ ‖S y‖` for some `c > 0`), that is, an isomorphism of `Y`
  onto its range. Here `ℓ^∞` is the space of bounded real sequences (Mathlib's `lp` with
  exponent `∞`).

Status (not part of the statement): no answer was posted under the source; the comments
discuss the relation to the separable quotient problem, which is open.

Not stated here: the equivalent form given in the source (the dual `X*` has an infinite
dimensional weak* closed subspace whose unit ball is weak* separable).
-/

namespace OMA.S_mo_413266

universe u

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ¬ FiniteDimensional ℝ X →
      ∃ N : Submodule ℝ X, IsClosed (N : Set X) ∧ ¬ FiniteDimensional ℝ (X ⧸ N) ∧
        ∃ (S : (X ⧸ N) →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) (c : ℝ), 0 < c ∧
          ∀ y : X ⧸ N, c * ‖y‖ ≤ ‖S y‖ := by
  sorry

end OMA.S_mo_413266
