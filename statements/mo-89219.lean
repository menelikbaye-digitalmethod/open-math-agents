import Mathlib

/-!
# Strictly decreasing increments for iterated minimax integrals

MathOverflow question 89219 asks whether the increments of the integrals of
the iterated minimax distribution functions strictly decrease. The original
question takes integer parameters c ≥ 2 and n ≥ 1.
Source: https://mathoverflow.net/questions/89219
-/

namespace OMA.S_mo_89219

noncomputable def distribution (c n : ℕ) : ℝ → ℝ :=
  (fun y : ℝ => (1 - (1 - y) ^ c) ^ c)^[n]

noncomputable def integralValue (c n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, distribution c n x

theorem main :
    ∀ c n : ℕ, 2 ≤ c → 1 ≤ n →
      integralValue c (n + 2) - integralValue c (n + 1) <
        integralValue c (n + 1) - integralValue c n := by
  sorry

end OMA.S_mo_89219
