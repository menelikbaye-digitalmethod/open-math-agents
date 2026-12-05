import Mathlib
/-! # Connection and reduction of the structure group
https://mathoverflow.net/questions/208013

Local-coordinate form of the compatibility of the flat connection in a reduced frame.
We represent matrices by operators on real coordinate space, and the tangent space of
an embedded matrix group by velocities of curves in the group through the identity.
-/
namespace OMA.S_mo_208013
open Filter Topology
abbrev Op (p : ℕ) := (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)
def inGroup {p : ℕ} (H : Subgroup (Op p)ˣ) (A : Op p) : Prop :=
  ∃ g ∈ H, (g : Op p) = A
def lieSpace {p : ℕ} (H : Subgroup (Op p)ˣ) : Set (Op p) :=
  {B | ∃ c : ℝ → Op p, c 0 = 1 ∧ (∀ᶠ t in 𝓝 0, inGroup H (c t)) ∧ HasDerivAt c B 0}
theorem main : ∀ (p : ℕ) (_ : 0 < p) (H : Subgroup (Op p)ˣ) (_ : IsClosed (H : Set (Op p)ˣ))
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set X) (_ : IsOpen U)
    (φ : X → Op p) (_ : ∀ y ∈ U, inGroup H (φ y)) (x : X) (_ : x ∈ U)
    (dφ : X →L[ℝ] Op p) (_ : HasFDerivAt φ dφ x) (g : (Op p)ˣ) (_ : (g : Op p) = φ x),
    ∀ v : X, -((dφ v) * (↑(g⁻¹) : Op p)) ∈ lieSpace H := by sorry
end OMA.S_mo_208013
