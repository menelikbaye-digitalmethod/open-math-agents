import Mathlib

/-!
# Uniform Schrödinger and pure-state Heisenberg continuity are equivalent

Source: https://mathoverflow.net/questions/301163.
No spectral representation is necessary. The equivalence holds for any
family of complex-linear isometries, provided just one unit vector has
continuous evolution at zero. For differences of projections onto two
unit vectors, the trace norm is twice the operator norm: the difference
is self-adjoint of rank at most two and its nonzero eigenvalues are opposite.
Thus `heisenberg` below uses the exact pure-state trace distance without
requiring a trace-class API for a general infinite-dimensional space.
-/
namespace OMA.S_mo_301163
open InnerProductSpace

abbrev Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := ℝ → E →ₗᵢ[ℂ] E

def pointDisp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Family E) (a : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ‖U t a - a‖ ≤ ε

def schrodinger {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Family E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : E, ‖x‖ = 1 → ‖U t x - x‖ ≤ ε

def heisenberg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Family E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : E, ‖x‖ = 1 →
    2 * ‖rankOne ℂ (U t x) (U t x) - rankOne ℂ x x‖ ≤ ε

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Family E) (a : E), ‖a‖ = 1 → pointDisp U a →
    (schrodinger U ↔ heisenberg U) := by
  sorry
end OMA.S_mo_301163
