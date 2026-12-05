import Mathlib

namespace OMA.S_mo_134188

abbrev Vec (n : ℕ) := Fin (n + 1) → ℝ
abbrev Mat (n : ℕ) := Fin (n + 1) → Fin (n + 1) → ℝ

def rowForm {n : ℕ} (φ : Mat n) (X y : Vec n) (i : Fin (n + 1)) : ℝ :=
  ∑ j, φ i j * X j * y j

/-- The original divisions must all be defined. -/
def solves {n : ℕ} (φ : Mat n) (X Φ Ω : Vec n) : Prop :=
  (∀ i, Φ i ≠ 0 ∧ Ω i ≠ 0) ∧
    (∀ i, Φ i = ∑ j, φ i j * X j / Ω j) ∧
    (∀ j, Ω j = ∑ i, φ i j * X i / Φ i)

/-- Clear the remaining denominators after eliminating Φ using reciprocal
variables y for Ω. The tests excluding zero denominators are retained. -/
def polynomialSystem {n : ℕ} (φ : Mat n) (X y : Vec n) : Prop :=
  (∀ j, y j ≠ 0) ∧ (∀ i, rowForm φ X y i ≠ 0) ∧
  ∀ j, y j * (∑ i, φ i j * X i *
    ∏ h ∈ Finset.univ.erase i, rowForm φ X y h) = ∏ i, rowForm φ X y i

/-- All solutions come from the normalized polynomial system in one vector
of unknowns, followed by the displayed reconstruction and a free common
scaling. Thus one coordinate can be set to one before polynomial solving. -/
theorem main :
    ∀ (n : ℕ) (φ : Mat n) (X Φ Ω : Vec n),
      solves φ X Φ Ω ↔ ∃ (y : Vec n) (c : ℝ), c ≠ 0 ∧ y 0 = 1 ∧
        polynomialSystem φ X y ∧
        (∀ i, Φ i = c * rowForm φ X y i) ∧
        (∀ j, Ω j = (c * y j)⁻¹) := by
  sorry

end OMA.S_mo_134188
