import Mathlib

/-!
# Do any two closed, countable, homeomorphic subsets of ℝ³ have homeomorphic complements?

Source: https://mathoverflow.net/questions/423898 (Agelos, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `A, B` be two closed, countable, topological subspaces of `ℝ³` homeomorphic
to each other. Must their complements `ℝ³ - A`, `ℝ³ - B` be homeomorphic to each other?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)`. Subsets and complements carry the subspace topology.

Status, from the answer under the source (not part of the statement): the answer says that
the answer is yes and refers to a preprint of Georgakopoulos, Every countable compact subset
of S^n is tame.
-/

namespace OMA.S_mo_423898

theorem main :
    ∀ A B : Set (EuclideanSpace ℝ (Fin 3)),
      IsClosed A → IsClosed B → A.Countable → B.Countable →
      Nonempty (A ≃ₜ B) → Nonempty ((Aᶜ : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ
        (Bᶜ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  sorry

end OMA.S_mo_423898
