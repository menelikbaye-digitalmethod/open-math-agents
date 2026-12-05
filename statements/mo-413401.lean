import Mathlib

/-!
# Weak-star hereditarily indecomposable Banach duals

Source: https://mathoverflow.net/questions/413401

Question I asks for a nonseparable Banach space with a weak-star
hereditarily indecomposable dual. The scalar field is unspecified, so
the existence statement allows a real or a complex Banach space. Subspace
closedness is for the weak-star topology, while the spheres and the
distance between them use the operator norm.
-/

namespace OMA.S_mo_413401

theorem main :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜) (E : Type) (_ : NormedAddCommGroup E)
      (_ : NormedSpace 𝕜 E) (_ : CompleteSpace E),
        ¬ TopologicalSpace.SeparableSpace E ∧
          ∀ Y Z : Submodule 𝕜 (WeakDual 𝕜 E),
            IsClosed (Y : Set (WeakDual 𝕜 E)) → IsClosed (Z : Set (WeakDual 𝕜 E)) →
            ¬ FiniteDimensional 𝕜 Y → ¬ FiniteDimensional 𝕜 Z →
            ∀ ε : ℝ, 0 < ε → ∃ y z : WeakDual 𝕜 E,
              y ∈ Y ∧ z ∈ Z ∧ ‖y.toStrongDual‖ = 1 ∧ ‖z.toStrongDual‖ = 1 ∧
                ‖y.toStrongDual - z.toStrongDual‖ < ε := by
  sorry

end OMA.S_mo_413401
