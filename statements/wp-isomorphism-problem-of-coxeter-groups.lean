import Mathlib

namespace OMA.S_wp_isomorphism_problem_of_coxeter_groups

/-- Read the finite Coxeter matrix row by row, with zero encoding infinite order. -/
def encode {n : ℕ} (A : CoxeterMatrix (Fin n)) : List (List ℕ) :=
  List.ofFn (fun i => List.ofFn (fun j => A i j))

/-- There is one total algorithm deciding abstract Coxeter-group isomorphism. -/
theorem main :
    ∃ decision : (List (List ℕ) × List (List ℕ)) → Bool,
      Computable decision ∧
      ∀ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
        decision (encode A, encode B) = true ↔ Nonempty (A.Group ≃* B.Group) := by
  sorry

end OMA.S_wp_isomorphism_problem_of_coxeter_groups
