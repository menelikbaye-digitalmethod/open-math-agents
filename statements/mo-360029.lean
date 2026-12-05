import Mathlib

/-! Source: https://mathoverflow.net/questions/360029 -/

namespace OMA.S_mo_360029

/-- The diagonal Jacobi sum over the field of order p², expressed in terms
of the finite-field Gauss sums. For the nontrivial quadratic character the
answer simplifies to −1. -/
theorem main :
    ∀ (p : ℕ) (F : Type) [Field F] [Fintype F],
      p.Prime → Fintype.card F = p ^ 2 →
      ∀ χ : MulChar F ℂ, χ ≠ 1 →
        let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
        (∑ a : F, χ a * χ (1 - a)) =
          if χ * χ = 1 then -1 else (gaussSum χ ψ) ^ 2 / gaussSum (χ * χ) ψ := by sorry

end OMA.S_mo_360029
