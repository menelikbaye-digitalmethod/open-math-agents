import Mathlib

/-! Source: https://mathoverflow.net/questions/310648 -/

namespace OMA.S_mo_310648

open Set
open scoped BigOperators

/-- A finite system of weak linear inequalities. -/
abbrev Bounds (V : Type) [AddCommGroup V] [Module ℝ V] := Finset ((V →ₗ[ℝ] ℝ) × ℝ)

/-- Feasible points of a finite system. -/
def feasible {V : Type} [AddCommGroup V] [Module ℝ V] (B : Bounds V) : Set V :=
  {x | ∀ b ∈ B, b.1 x ≤ b.2}

/-- Linear equations obtained by making a subset of inequalities tight. -/
def tight {V : Type} [AddCommGroup V] [Module ℝ V] (B : Bounds V) : Set V :=
  {x | ∀ b ∈ B, b.1 x = b.2}

def simplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def translatedCone {d k : ℕ} (a : Fin k → Fin d → ℝ) (y : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {z | ∃ l : Fin k → ℝ, (∀ j, 0 ≤ l j) ∧ z = y + ∑ j, l j • (a j - y)}

/-- Fourier–Motzkin elimination computes finite half-space descriptions of the translated cone. The vertices of its intersection with the simplex are exactly the feasible unique solutions of tight subsystems. -/
theorem main : ∀ {d k : ℕ} (a : Fin k → Fin d → ℝ) (y : Fin d → ℝ),
  (∀ j, a j ∈ simplex d) → y ∈ simplex d →
  ∃ B T : Bounds (Fin d → ℝ), feasible B = translatedCone a y ∧
    feasible T = simplex d ∩ translatedCone a y ∧
    (∀ x, x ∈ (feasible T).extremePoints ℝ ↔
      x ∈ feasible T ∧ ∃ A ⊆ T, tight A = {x}) ∧
    ((feasible T).extremePoints ℝ).Finite := by sorry

end OMA.S_mo_310648
