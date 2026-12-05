import Mathlib

/-! Source: https://mathoverflow.net/questions/284846 -/

namespace OMA.S_mo_284846

def rightAnnihilator {R : Type} [Ring R] (f : R) : Set R :=
  {g | f * g = 0}

/-- Right annihilators of powers stabilize in right Noetherian real group algebras, with the group order as a uniform bound for finite groups. -/
theorem main : ∀ (G : Type) [Group G] (f : MonoidAlgebra ℝ G),
  ((IsNoetherianRing (MonoidAlgebra ℝ G)ᵐᵒᵖ) →
    ∃ n : ℕ, ∀ m ≥ n, rightAnnihilator (f ^ m) = rightAnnihilator (f ^ n)) ∧
  (∀ [Fintype G] (m : ℕ), Fintype.card G ≤ m →
    rightAnnihilator (f ^ m) = rightAnnihilator (f ^ Fintype.card G)) := by sorry

end OMA.S_mo_284846
