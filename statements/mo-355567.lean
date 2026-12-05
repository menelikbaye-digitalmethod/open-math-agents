import Mathlib

/-!
# Extension of sphere isometries in real inner product spaces

Source: https://mathoverflow.net/questions/355567
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question concerns Banach spaces. We formalize the real inner product
space case, where every surjective isometry of unit spheres extends to a
surjective isometry of the full spaces.
-/

namespace OMA.S_mo_355567

abbrev Sphere (V : Type) [Norm V] := {x : V // ‖x‖ = 1}

theorem main :
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y]
      [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] (f : Sphere X → Sphere Y),
      Isometry f → Function.Surjective f →
      ∃ F : X → Y, Isometry F ∧ Function.Surjective F ∧
        ∀ x : Sphere X, F x.val = (f x).val := by
  sorry

end OMA.S_mo_355567