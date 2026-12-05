import Mathlib

namespace OMA.S_wp_margulis

open MeasureTheory Filter
open scoped Pointwise

noncomputable section

abbrev SL (k : ℕ) := Matrix.SpecialLinearGroup (Fin k) ℝ

def integerSubgroup (k : ℕ) : Subgroup (SL k) :=
  (Matrix.SpecialLinearGroup.map (n := Fin k) (Int.castRingHom ℝ)).range

abbrev LatticeSpace (k : ℕ) := SL k ⧸ integerSubgroup k

local instance (k : ℕ) : MeasurableSpace (LatticeSpace k) := borel (LatticeSpace k)

/-- The positive real split Cartan subgroup of the special linear group. -/
def IsPositiveDiagonal {k : ℕ} (a : SL k) : Prop :=
  (∀ i j, i ≠ j → a.1 i j = 0) ∧ ∀ i, 0 < a.1 i i

def LeftInvariant {k : ℕ} (μ : Measure (LatticeSpace k)) (a : SL k) : Prop :=
  Measure.map (fun x : LatticeSpace k => a • x) μ = μ

def CartanErgodic {k : ℕ} (μ : Measure (LatticeSpace k)) : Prop :=
  ∀ S : Set (LatticeSpace k), MeasurableSet S →
    (∀ a : SL k, IsPositiveDiagonal a →
      (fun x : LatticeSpace k => a • x) ⁻¹' S =ᵐ[μ] S) →
    μ S = 0 ∨ μ S = 1

def IsHomogeneous {k : ℕ} (μ : Measure (LatticeSpace k)) : Prop :=
  ∃ (L : Subgroup (SL k)) (x : LatticeSpace k),
    IsClosed (L : Set (SL k)) ∧ IsConnected (L : Set (SL k)) ∧
    (∀ a : SL k, IsPositiveDiagonal a → a ∈ L) ∧
    (∀ a ∈ L, LeftInvariant μ a) ∧
    let orbit := {y : LatticeSpace k | ∃ a ∈ L, a • x = y}
    IsClosed orbit ∧ μ orbit = 1

/-- Margulis's measure classification conjecture for the full positive
diagonal group on the space of unimodular lattices, in the formulation
of Einsiedler, Katok and Lindenstrauss, Conjecture 1.1. -/
theorem main :
    ∀ (k : ℕ), 3 ≤ k → ∀ μ : Measure (LatticeSpace k),
      IsProbabilityMeasure μ →
      (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
      CartanErgodic μ → IsHomogeneous μ := by
  sorry

end

end OMA.S_wp_margulis
