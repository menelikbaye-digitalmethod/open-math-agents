import Mathlib

/-! # Can a symplectic manifold be recovered from its Lagrangians?
Source: https://mathoverflow.net/questions/194860

Test the proposed reconstruction principle on open submanifolds of the plane with positive constant multiples of dx ∧ dy (smooth closed nondegenerate forms). We even give pointwise Lagrangian tangent-plane data: an embedded submanifold is Lagrangian exactly when every tangent space passes this test. Maps on the open set are represented by ambient functions with conditions only on the set.
-/
namespace OMA.S_mo_194860
abbrev Plane := Fin 2 → ℝ

def omega (a : ℝ) (u v : Plane) : ℝ := a * (u 0 * v 1 - u 1 * v 0)

def lag (a : ℝ) (T : Submodule ℝ Plane) : Prop :=
  Module.finrank ℝ T = 1 ∧ ∀ u ∈ T, ∀ v ∈ T, omega a u v = 0

def Symplectomorphic (U : Set Plane) (a b : ℝ) : Prop :=
  ∃ f g : Plane → Plane, Set.BijOn f U U ∧ Set.MapsTo g U U ∧
    Set.LeftInvOn g f U ∧ Set.RightInvOn g f U ∧
    ContDiffOn ℝ ⊤ f U ∧ ContDiffOn ℝ ⊤ g U ∧
    ∀ x ∈ U, ∀ u v, omega b (fderiv ℝ f x u) (fderiv ℝ f x v) = omega a u v

theorem main : ∀ (U : Set Plane), IsOpen U → ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ T, lag a T ↔ lag b T) → Symplectomorphic U a b := by sorry
end OMA.S_mo_194860
