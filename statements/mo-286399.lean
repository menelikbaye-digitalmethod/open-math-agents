import Mathlib

/-! Source: https://mathoverflow.net/questions/286399 -/

namespace OMA.S_mo_286399

open Matrix

/-- A continuous nonnegative objective can acquire a spurious local
minimum at gimbal lock under the Z-Y-Z Euler-angle parametrization.
Its pullback has a local minimum at zero, while the identity rotation
is not a local minimum on SO(3). -/
theorem main :
    let Rz := fun t : ℝ => !![Real.cos t, -Real.sin t, 0;
      Real.sin t, Real.cos t, 0; 0, 0, 1]
    let Ry := fun t : ℝ => !![Real.cos t, 0, Real.sin t;
      0, 1, 0; -Real.sin t, 0, Real.cos t]
    let euler := fun a : ℝ × ℝ × ℝ => Rz a.1 * Ry a.2.1 * Rz a.2.2
    let SO := (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (∀ a, euler a ∈ SO) ∧
      ∃ f : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
        Continuous f ∧ (∀ R ∈ SO, 0 ≤ f R) ∧ IsLocalMin (f ∘ euler) 0 ∧
        ¬ IsLocalMinOn f SO 1 := by sorry

end OMA.S_mo_286399
