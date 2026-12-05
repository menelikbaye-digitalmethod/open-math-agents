import Mathlib

namespace OMA.S_mo_71040

theorem main : ∀ (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X →L[ℝ] Y) (φ : StrongDual ℝ Y),
    f.dualMap φ = InnerProductSpace.toDual ℝ X
      (f.adjoint ((InnerProductSpace.toDual ℝ Y).symm φ)) := by
  sorry

end OMA.S_mo_71040
