import Mathlib

/-!
# Prove a certain function maps to upper half plane

Source: https://mathoverflow.net/questions/292280
Credit: @marcusbuffett

A sufficient cross-resolvent condition is g = P†P f for a bounded
operator P commuting with M, with P f nonzero. This includes g = f³
whenever the same condition holds for that pair of vectors. The
identity is valid on any complex Hilbert space, including weighted L².
The inner product is written with Lean's convention, linear in the
second argument.
-/

namespace OMA.S_mo_292280

open scoped InnerProductSpace

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M P : H →L[ℂ] H), IsSelfAdjoint M → Commute P M →
      ∀ (f g : H), g = P.adjoint (P f) → P f ≠ 0 →
      ∀ z : ℂ, 0 < z.im →
        let u := (-resolvent M z) f
        (M - z • (1 : H →L[ℂ] H)) u = f ∧
          (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 ∧
          0 < (⟪g, u⟫_ℂ).im := by
  sorry

end OMA.S_mo_292280
