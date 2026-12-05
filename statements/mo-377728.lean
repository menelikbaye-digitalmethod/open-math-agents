import Mathlib

/-! # Umbilic points of minimal hypersurfaces
Source: https://mathoverflow.net/questions/377728

The isolation assertion, already restricted to smooth isometrically parametrized
minimal surfaces in Euclidean three-space. The second fundamental form is
computed from a smooth unit normal by h(u,v) = -<dN(u),dF(v)>.
Minimality is the vanishing of its trace in the orthonormal coordinate frame.
Isolation is expressed in the parameter-space topology (the induced metric is
Euclidean). A counterexample to this restricted assertion also disproves the
proposed general assertion; no assertion about failure of distributional
Simons inequalities is intended.
-/
namespace OMA.S_mo_377728
noncomputable section
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def second (F N : E2 → E3) (p u v : E2) : ℝ :=
  - inner ℝ (fderiv ℝ N p u) (fderiv ℝ F p v)
theorem main :
  ∀ (F N : E2 → E3), ContDiff ℝ (⊤ : WithTop ℕ∞) F → ContDiff ℝ (⊤ : WithTop ℕ∞) N →
  Function.Injective F →
  (∀ p u v, inner ℝ (fderiv ℝ F p u) (fderiv ℝ F p v) = inner ℝ u v) →
  (∀ p, ‖N p‖ = 1) →
  (∀ p u, inner ℝ (N p) (fderiv ℝ F p u) = 0) →
  (∀ p, ∑ i : Fin 2, second F N p (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) = 0) →
  ∀ p, (∀ u v, second F N p u v = 0) →
    ∃ r : ℝ, 0 < r ∧ ∀ q, dist q p < r →
      (∀ u v, second F N q u v = 0) → q = p := by sorry
end
end OMA.S_mo_377728
