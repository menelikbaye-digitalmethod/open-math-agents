import Mathlib

/-!
# Palindromic identities for the Hecke-algebra coefficients of weaving knots W(3, n)

Source: https://arxiv.org/abs/1902.01819, the Theorem labelled `palindromes` (Rama Mishra and
Ross Staffeldt, "Polynomial Invariants, Knot Homologies, and Higher Twist Numbers of Weaving
Knots W(3,n)").

The paper writes `ρ((T₁T₂⁻¹)ⁿ) = q⁻ⁿ (C_{n,0} + C_{n,1} T₁ + C_{n,2} T₂ + C_{n,12} T₁T₂ +
C_{n,21} T₂T₁ + C_{n,121} T₁T₂T₁)` in the Hecke algebra of `S₃`, with integer polynomials
`C_{n,*}(q)`, and proves (its Theorem `heckerecursion`) the recursion
`C_{n,0} = q² C_{n-1,21} - q(q-1) C_{n-1,1}`,
`C_{n,1} = -(q-1)² C_{n-1,1} - (q-1) C_{n-1,0} + q² C_{n-1,121}`,
`C_{n,2} = q C_{n-1,1}`, `C_{n,12} = (q-1) C_{n-1,1} + C_{n-1,0}`,
`C_{n,21} = -(q-1) C_{n-1,2} + q C_{n-1,12} - (q-1)² C_{n-1,21} + q(q-1) C_{n-1,121}`,
`C_{n,121} = C_{n-1,2} + (q-1) C_{n-1,21}`.
The theorem: `C_{n,0}(q) = q^{2n} C_{n,0}(q⁻¹)`, `C_{n,1}(q) = -q^{2n-1} C_{n,1}(q⁻¹)`,
`C_{n,2}(q) = -q^{2n-1} C_{n,2}(q⁻¹)`, `C_{n,12}(q) = q^{2n-2} C_{n,12}(q⁻¹)`,
`C_{n,21}(q) = q^{2n-2} C_{n,21}(q⁻¹)`.

Conventions: instead of the Hecke algebra, `Coef n` is defined by the paper's recursion
starting from `ρ(1) = 1`, i.e. `C_{0,0} = 1` and the other five `0`; this gives the paper's
initial values `C_{1,1} = -(q-1)`, `C_{1,12} = 1` and the others `0`. The index `i : Fin 6`
runs over `0, 1, 2, 12, 21, 121` in this order. The identities are stated for `n ≥ 1` (where
`2n - 1` and `2n - 2` are exponents) and for every nonzero rational `q`, evaluating the
integer polynomials with `Polynomial.aeval`.

Credit: @yhay81

Not stated: the coefficient form of the identities, the paper's results on Khovanov homology
and the conjecture on the asymptotic normality of the ranks.
-/

namespace OMA.S_arxiv_1902_01819

open Polynomial

/-- `Coef n i` is `C_{n,i}` for `i = 0, 1, 2, 12, 21, 121` (in this order). -/
noncomputable def Coef : ℕ → Fin 6 → ℤ[X]
  | 0 => ![1, 0, 0, 0, 0, 0]
  | n + 1 =>
    ![X ^ 2 * Coef n 4 - X * (X - 1) * Coef n 1,
      -(X - 1) ^ 2 * Coef n 1 - (X - 1) * Coef n 0 + X ^ 2 * Coef n 5,
      X * Coef n 1,
      (X - 1) * Coef n 1 + Coef n 0,
      -(X - 1) * Coef n 2 + X * Coef n 3 - (X - 1) ^ 2 * Coef n 4 + X * (X - 1) * Coef n 5,
      Coef n 2 + (X - 1) * Coef n 4]

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ q : ℚ, q ≠ 0 →
    aeval q (Coef n 0) = q ^ (2 * n) * aeval q⁻¹ (Coef n 0) ∧
    aeval q (Coef n 1) = -q ^ (2 * n - 1) * aeval q⁻¹ (Coef n 1) ∧
    aeval q (Coef n 2) = -q ^ (2 * n - 1) * aeval q⁻¹ (Coef n 2) ∧
    aeval q (Coef n 3) = q ^ (2 * n - 2) * aeval q⁻¹ (Coef n 3) ∧
    aeval q (Coef n 4) = q ^ (2 * n - 2) * aeval q⁻¹ (Coef n 4) := by
  sorry

end OMA.S_arxiv_1902_01819
