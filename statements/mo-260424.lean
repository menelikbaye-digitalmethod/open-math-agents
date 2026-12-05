import Mathlib

/-!
# Restriction can increase the absolute value of a normal functional

Source: MathOverflow question 260424 (https://mathoverflow.net/questions/260424).
A counterexample already occurs for the diagonal subalgebra of two-by-two
complex matrices. For the functional X ↦ tr(A X), the positive density of
its absolute value is B = (Aᴴ A)^(1/2). On restriction, the absolute value
instead has diagonal density with entries ‖Aᵢᵢ‖. Testing on a diagonal
coordinate projection gives the strict reverse of the proposed inequality.
-/

namespace OMA.S_mo_260424

open Matrix
open scoped ComplexOrder

theorem main :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ), B.PosSemidef ∧
      B * B = Aᴴ * A ∧ ∃ i : Fin 2, (B i i).re < ‖A i i‖ := by
  sorry

end OMA.S_mo_260424
