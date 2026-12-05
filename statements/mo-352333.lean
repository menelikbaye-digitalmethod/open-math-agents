import Mathlib

/-! # What is the left adjoint to base change of schemes?
https://mathoverflow.net/questions/352333 -/

open CategoryTheory AlgebraicGeometry Opposite

namespace OMA.S_mo_352333

theorem main : ∀ (R S : CommRingCat) (φ : R ⟶ S),
    Nonempty (Over.map (Scheme.Spec.map φ.op) ⊣ Over.pullback (Scheme.Spec.map φ.op)) := by
  sorry

end OMA.S_mo_352333
