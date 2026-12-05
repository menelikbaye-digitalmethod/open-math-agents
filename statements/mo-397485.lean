import Mathlib

namespace OMA.S_mo_397485

open scoped ComplexOrder ComplexConjugate

noncomputable def vacuum {H : Type*} [NormedAddCommGroup H] (z : H) : ℂ :=
  (Real.exp (-(‖z‖^2) / 4) : ℂ)

noncomputable def phase {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z w : H) : ℂ :=
  Complex.exp (Complex.I * ((inner ℂ w z).im / 2 : ℝ))

theorem main : ∀ (H : Type*) [hH : NormedAddCommGroup H] [hI : InnerProductSpace ℂ H]
    [hC : CompleteSpace H] (n : ℕ) (z : Fin n → H) (a : Fin n → ℂ),
    0 ≤ ∑ j, ∑ k, vacuum (z j - z k) * phase (z j) (z k) * conj (a k) * a j := by
  sorry

end OMA.S_mo_397485
