import Mathlib

namespace OMA.S_mo_427684

open scoped BigOperators

noncomputable def support {n : ℕ} (p : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => 0 < p i

def solvent {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : Prop :=
  ∀ i ∈ support p, 0 < 1 + b i * f

noncomputable def growth {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : ℝ :=
  ∑ i ∈ support p, p i * Real.log (1 + b i * f)

/-- The numerator after clearing the positive wealth factors. -/
noncomputable def numerator {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : ℝ :=
  ∑ i ∈ support p, p i * b i * ∏ j ∈ (support p).erase i, (1 + b j * f)

theorem main : ∀ (n : ℕ) (p b : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∃ f ∈ Set.Icc (0 : ℝ) 1, solvent p b f ∧
      ∀ g ∈ Set.Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f) ∧
    (∀ f ∈ Set.Icc (0 : ℝ) 1, solvent p b f →
      ((∀ g ∈ Set.Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f) ↔
        (f = 0 ∧ numerator p b f ≤ 0) ∨
        (0 < f ∧ f < 1 ∧ numerator p b f = 0) ∨
        (f = 1 ∧ 0 ≤ numerator p b f))) := by sorry

end OMA.S_mo_427684
