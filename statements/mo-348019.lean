import Mathlib

/-!
# Finding the linear symmetry group of a finite point set

Source: https://mathoverflow.net/questions/348019

Test the finitely many permutations of the points against their Gram matrix.
Each passing permutation determines a unique isometry on the span. The
orthogonal complement permits arbitrary orthogonal action.
-/

namespace OMA.S_mo_348019

open Set
open scoped InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ (d m : ℕ) (v : Fin m → Space d), Function.Injective v →
    (∀ T : Space d ≃ₗᵢ[ℝ] Space d,
      T '' range v = range v ↔ ∃ σ : Equiv.Perm (Fin m), ∀ i, T (v i) = v (σ i)) ∧
    (∀ σ : Equiv.Perm (Fin m),
      (∀ i j, ⟪v (σ i), v (σ j)⟫_ℝ = ⟪v i, v j⟫_ℝ) ↔
        ∃ T : Space d ≃ₗᵢ[ℝ] Space d, ∀ i, T (v i) = v (σ i)) ∧
    (∀ T U : Space d ≃ₗᵢ[ℝ] Space d,
      (∀ i, T (v i) = U (v i)) →
        ∀ x ∈ Submodule.span ℝ (range v), T x = U x) := by
  sorry

end OMA.S_mo_348019
