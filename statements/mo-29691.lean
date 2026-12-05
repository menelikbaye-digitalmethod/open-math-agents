import Mathlib

/-!
# Maximizing the volume in a family of subsets of a cube

Source: https://mathoverflow.net/questions/29691
Credit: @zarnab222-dev

For a measurable A in I^n, I = [0, 1], the source sets
hat A = {x in I^(n+1) : (x_1, ..., x_n) in A, (x_2, ..., x_(n+1)) not in A} and
lambda_n = sup over measurable A of the measure of hat A, and asserts: If n = 1, we have
|hat A| = |A| (1 - |A|), whence lambda_1 = 1/4. This states lambda_1 = 1/4 (the case n = 1
only). For n = 1, hat A = {(x_1, x_2) in I^2 : x_1 in A, x_2 not in A}; A ranges over measurable
subsets of I = Set.Icc 0 1 in ℝ, the measure is Lebesgue measure (volume) on ℝ × ℝ, and the
supremum is taken in [0, infinity].
-/

namespace OMA.S_mo_29691

/-- hat A for n = 1. -/
def hatA (A : Set ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1 ∈ A ∧ x.2 ∉ A}

/-- lambda_1, the supremum of the measure of hat A over measurable A in [0, 1]. -/
noncomputable def lambda1 : ENNReal :=
  ⨆ (A : Set ℝ) (_ : MeasurableSet A) (_ : A ⊆ Set.Icc (0 : ℝ) 1),
    MeasureTheory.volume (hatA A)

theorem main : lambda1 = 1 / 4 := by
  sorry

end OMA.S_mo_29691
