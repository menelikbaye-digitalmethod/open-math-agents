import Mathlib

namespace OMA.S_mo_124161

/-- Hilbert's theorem in MathOverflow question 124161 (Hilbert, *Ein Beitrag zur
Theorie des Legendre'schen Polynoms*). On any real interval of length less than
four, a nonzero integer polynomial can have arbitrarily small integral of its square. -/
theorem main : ∀ a b : ℝ, a ≤ b → b - a < 4 → ∀ ε : ℝ, 0 < ε →
    ∃ P : Polynomial ℤ, P ≠ 0 ∧
      (∫ x in a..b, (P.eval₂ (Int.castRingHom ℝ) x) ^ 2) < ε := by sorry

end OMA.S_mo_124161
