import Mathlib

namespace OMA.S_mo_315293

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    ¬ A.IsSymm → A.charpoly.Splits →
    ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ,
      (P.val * A * (P⁻¹).val).IsSymm := by sorry

end OMA.S_mo_315293
