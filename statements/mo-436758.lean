import Mathlib
/-! # Projective dimension of group ring
https://mathoverflow.net/questions/436758

For the global-dimension interpretation, left global dimension at most one is equivalent to every left ideal being projective. Test the proposed bound already on the rational points of the split reductive torus GL₁ over finite prime fields.
-/
namespace OMA.S_mo_436758
theorem main : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Field R]
  (I : Ideal (MonoidAlgebra R (ZMod p)ˣ)), Module.Projective (MonoidAlgebra R (ZMod p)ˣ) I := by sorry
end OMA.S_mo_436758
