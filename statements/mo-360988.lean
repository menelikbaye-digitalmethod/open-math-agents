import Mathlib

namespace OMA.S_mo_360988

abbrev overRat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
    A.det ≠ 0 → B.det ≠ 0 →
    ((∃ C : Matrix (Fin n) (Fin n) ℤ, overRat C = overRat A * (overRat B)⁻¹) ↔
      ∀ i j, B.det ∣ (A * B.adjugate) i j) := by sorry

end OMA.S_mo_360988
