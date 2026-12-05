import Mathlib

/-! Source: https://mathoverflow.net/questions/129351 -/

namespace OMA.S_mo_129351

/-- Even for the two free modules of rank one over the full algebra of
bounded operators, flipping a tensor can increase the proposed norm by an
arbitrarily large factor on a fixed infinite-dimensional Hilbert space.
Here (a_i,b_i) specify the terms of the tensor and (X,Y) are the test
contractions. The reversed sum is evaluated at the identity contractions. -/
theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ℕ → H), Orthonormal ℂ v → ∀ n : ℕ,
    ∃ a b : Fin (n + 1) → (H →L[ℂ] H),
      (∀ X Y : H →L[ℂ] H, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖∑ i, a i * X * b i * Y‖ ≤ 1) ∧
      (n + 1 : ℝ) ≤ ‖∑ i, b i * a i‖ := by sorry

end OMA.S_mo_129351
