import Mathlib

/-! # A (possible) Lie algebra extension of the Lie algebra of a foliation
https://mathoverflow.net/questions/455029

Test the proposed closure on the flat cylinder `ℝ × (ℝ / 2πℤ)`, foliated by the compact circles of constant first coordinate. Use the standard periodic-lift description: the two components are in the orthonormal frame `(∂x, ∂θ)`. The positive unit normal is `∂x`, and arclength is `dθ`.
-/
namespace OMA.S_mo_455029
noncomputable section
abbrev Field := (ℝ × ℝ) → ℝ × ℝ

def CylinderField (X : Field) : Prop := ContDiff ℝ ⊤ X ∧ ∀ x θ : ℝ, X (x, θ + 2 * Real.pi) = X (x, θ)

def flux (X : Field) (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, (X (x, θ)).1

def Uniform (X : Field) : Prop := ∀ x y, flux X x = flux X y

/-- Component of `[X,Y] = X·∇Y − Y·∇X` in the unit normal direction. -/
def bracketNormal (X Y : Field) (x θ : ℝ) : ℝ :=
  (X (x,θ)).1 * deriv (fun t => (Y (t,θ)).1) x +
  (X (x,θ)).2 * deriv (fun t => (Y (x,t)).1) θ -
  (Y (x,θ)).1 * deriv (fun t => (X (t,θ)).1) x -
  (Y (x,θ)).2 * deriv (fun t => (X (x,t)).1) θ

/-- The uniform-bracket claim specialized to the flat cylinder, a necessary instance of the proposed Lie algebra property. -/
theorem main : ∀ X Y : Field, CylinderField X → CylinderField Y → Uniform X → Uniform Y →
  ∀ x y : ℝ, (∫ θ in (0 : ℝ)..2 * Real.pi, bracketNormal X Y x θ) =
    ∫ θ in (0 : ℝ)..2 * Real.pi, bracketNormal X Y y θ := by sorry

end
end OMA.S_mo_455029
