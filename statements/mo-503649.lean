import Mathlib

namespace OMA.S_mo_503649

/-- The five basis functions on (0, ∞) for a real parameter r > 1. -/
noncomputable def basis (r : ℝ) : Fin 5 → ℝ → ℝ
  | 0, _ => 1
  | 1, x => (x + 4) ^ r
  | 2, x => (x + 4) ^ r * (x + 3) ^ r
  | 3, x => (x + 4) ^ r * (x + 3) ^ r * (x + 2) ^ r
  | 4, x => (x + 4) ^ r * (x + 3) ^ r * (x + 2) ^ r * (x + 1) ^ r

/-- For any real parameter r > 1 and any 0 < x₀ < x₁ < x₂ < x₃ < x₄,
the collocation matrix [basis r j (x i)] has nonzero determinant,
meaning the five functions form a Chebyshev T-system on (0, ∞). -/
theorem main :
    ∀ (r : ℝ), 1 < r →
      ∀ (x : Fin 5 → ℝ), StrictMono x → (∀ i, 0 < x i) →
        (Matrix.of fun i j : Fin 5 => basis r j (x i)).det ≠ 0 := by
  sorry

end OMA.S_mo_503649
