import Mathlib

/-!
# A nonisotropic Hamiltonian rotation orbit

Source: https://mathoverflow.net/questions/304416

The question assumes that orbits of a Hamiltonian action are isotropic. For
the rotation action on the unit sphere, the Hamiltonian for an infinitesimal
rotation about an axis is the height in that direction, using the standard
area form and the convention that contraction with the area form is the
differential. At the north pole, two rotation velocities have area pairing one.
-/

open scoped Matrix

namespace OMA.S_mo_304416

abbrev Vec := Fin 3 → ℝ

def area (x u v : Vec) : ℝ :=
  x ⬝ᵥ (u ⨯₃ v)

def rotationField (axis x : Vec) : Vec :=
  axis ⨯₃ x

def orbitVelocity (x v : Vec) : Prop :=
  ∃ curve : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ t, curve t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    curve 0 = 1 ∧ HasDerivAt (fun t => (curve t).mulVec x) v 0

theorem main :
    (∀ x axis v : Vec, x ⬝ᵥ x = 1 → x ⬝ᵥ v = 0 →
      area x (rotationField axis x) v = axis ⬝ᵥ v) ∧
    (∃ x axis₁ axis₂ : Vec, x ⬝ᵥ x = 1 ∧
      orbitVelocity x (rotationField axis₁ x) ∧
      orbitVelocity x (rotationField axis₂ x) ∧
      area x (rotationField axis₁ x) (rotationField axis₂ x) = 1) := by
  sorry

end OMA.S_mo_304416
