import Mathlib

/-! # Factorizing vector fields near manifolds of singularities
https://mathoverflow.net/questions/363801

Obstruction for a prescribed transverse complement. The manifold is given locally
as a regular level set; the tangent space is the kernel of a local defining submersion.
-/
namespace OMA.S_mo_363801
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Regular {n : ℕ} (M : Set (E n)) (T : E n → Submodule ℝ (E n)) (r : ℕ) : Prop :=
  ∀ p ∈ M, ∃ (U : Set (E n)) (g : E n → E r), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧
    (∀ q ∈ U, q ∈ M ↔ g q = 0) ∧ Function.Surjective (fderiv ℝ g p) ∧ (fderiv ℝ g p).ker = T p

theorem main : ∀ (n k : ℕ), 1 ≤ k → k < n → ∀ (M : Set (E n)) (T F : E n → Submodule ℝ (E n))
  (V : E n → E n), Regular M T (n-k) → ContDiff ℝ ⊤ V → (∀ p ∈ M, V p = 0) →
  (∀ p ∈ M, (fderiv ℝ V p).ker = T p ∧ IsCompl (T p) (fderiv ℝ V p).range ∧ IsCompl (T p) (F p)) →
  ∀ p ∈ M, F p ≠ (fderiv ℝ V p).range → ¬ ∃ (U : Set (E n)) (W : E n → E (n-k) →L[ℝ] E n) (X : E n → E (n-k)),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ⊤ W U ∧ ContDiffOn ℝ ⊤ X U ∧
    (∀ q ∈ U, V q = W q (X q) ∧ Function.Injective (W q)) ∧
    (∀ q ∈ M ∩ U, X q = 0 ∧ (fderiv ℝ X q).ker = T q ∧ (W q).range = F q) := by sorry
end OMA.S_mo_363801
