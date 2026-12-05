import Mathlib

/-! Source: https://mathoverflow.net/questions/400698 (the sparse-perturbation conjecture). -/

namespace OMA.S_mo_400698

open Matrix

noncomputable def radius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

def binary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

theorem main : ∀ t : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ (n : ℕ), N ≤ n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    binary A → binary B → A.IsIrreducible → (A + B).IsIrreducible →
    (∀ i j, B i j = 1 → A i j = 0) →
    Set.ncard {ij : Fin n × Fin n | B ij.1 ij.2 = 1} ≤ t →
    |radius (A + B) - radius A| ≤ C * (t : ℝ) / n := by sorry

end OMA.S_mo_400698
