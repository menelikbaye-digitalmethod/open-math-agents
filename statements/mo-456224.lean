import Mathlib

/-! Source: https://mathoverflow.net/questions/456224 -/

namespace OMA.S_mo_456224

open Matrix

/-- Rational least-squares correction via the row Gram matrix. -/
noncomputable def corrected {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (v : Fin n → ℚ) : Fin n → ℚ :=
  v + A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec (b - A.mulVec v))

def sqdist {n : ℕ} (x y : Fin n → ℚ) : ℚ := dotProduct (x - y) (x - y)

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (v : Fin n → ℚ), A.rank = m →
    A.mulVec (corrected A b v) = b ∧
    ∀ y, A.mulVec y = b → sqdist (corrected A b v) v ≤ sqdist y v := by sorry

end OMA.S_mo_456224
