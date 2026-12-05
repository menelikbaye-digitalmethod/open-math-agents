import Mathlib

/-!
# A 3 by 3 generalized Vandermonde matrix at distinct positive reals is invertible

Source: https://mathoverflow.net/questions/73260
Credit: @t1c1

The question asks when the generalized Vandermonde matrix with rows 1, x^(m_1), ..., x^(m_n)
is invertible, and states that over the reals it is invertible when the x_i are distinct and
positive (the Schur function is then positive, hence nonzero). `main` states this claim in the
3 by 3 case V_3 used in the question's examples: rows 1, x^(m_1), x^(m_2) with natural exponents
0 < m_1 < m_2. Convention: entry (i, j) is x_j raised to the exponent of row i.
-/

namespace OMA.S_mo_73260

theorem main : ∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
    Function.Injective x →
      (Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det ≠ 0 := by
  sorry

end OMA.S_mo_73260
