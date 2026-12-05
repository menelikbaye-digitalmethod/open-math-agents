import Mathlib

open Matrix

namespace OMA.S_mo_326299

noncomputable def gap {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.log (∏ i, M i i) - Real.log M.det

-- Source https://mathoverflow.net/questions/326299.
-- Full column rank makes the Gram matrix positive definite. Away from diagonal
-- Gram matrices, a strict decrease is possible in every neighborhood of I.
theorem main :
    ∀ (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ),
      (Wᵀ * W).PosDef → (∃ a b, a ≠ b ∧ (Wᵀ * W) a b ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ R : Matrix (Fin m) (Fin m) ℝ,
        Rᵀ * R = 1 ∧ (∀ i j, |R i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| < ε) ∧
        gap ((W * R)ᵀ * (W * R)) < gap (Wᵀ * W) := by sorry

end OMA.S_mo_326299
