import Mathlib

/-! Source: https://mathoverflow.net/questions/208019 -/

namespace OMA.S_mo_208019

open scoped BigOperators

/-- Cauchy transform of a finite spectrum, including multiplicities. -/
noncomputable def cauchy {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ i, 1 / (z - a i)

/-- The largest value of a nonempty finite spectrum. -/
noncomputable def edge {n : ℕ} (a : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image a).max' ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩

/-- The right-hand level of the transform with value e. -/
def IsLevel {n : ℕ} (a : Fin (n + 1) → ℝ) (e z : ℝ) : Prop :=
  edge a < z ∧ cauchy a z = e

/-- Recovering the largest eigenvalue from the Cauchy transform and bounding the error in threshold shifts. -/
theorem main : ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ),
    ((∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) → edge a = edge b) ∧
    ∀ e > 0, (∃! z, IsLevel a e z) ∧
      ∀ x y, IsLevel a e x → IsLevel b e y →
        |(y - x) - (edge b - edge a)| ≤ (n : ℝ) / e := by sorry

end OMA.S_mo_208019
