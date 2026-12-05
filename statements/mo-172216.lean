import Mathlib

open Matrix

namespace OMA.S_mo_172216

-- Source https://mathoverflow.net/questions/172216 (math110).
theorem main :
    ∀ (n m : ℕ) (A B : Matrix (Fin n) (Fin m) ℝ),
      (1 - A * Aᵀ).PosDef → (1 - B * Bᵀ).PosDef →
      let P := 1 - A * Aᵀ
      let Q := 1 - B * Bᵀ
      let R := 1 - A * Bᵀ
      let C := R⁻¹ * P * (1 - B * Aᵀ)⁻¹
      let L := P⁻¹.trace * Q⁻¹.trace - R⁻¹.trace ^ 2
      let K := P⁻¹.trace * ((A - B)ᵀ * C ^ 2 * (A - B)).trace
      K ≤ L ∧ (L = K ↔ A = B) := by sorry

end OMA.S_mo_172216
