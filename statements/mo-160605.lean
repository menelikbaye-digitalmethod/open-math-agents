import Mathlib

/-!
# Absolute convergence of the logarithm of a pgf with decreasing coefficients

Source: https://mathoverflow.net/questions/160605
Credit: Sudharsan Rajendiran

The asker (MathOverflow question 160605) considers a probability generating function
G(z) = ∑ p_i z^i with 0 ≤ p_i ≤ 1 and ∑ p_i = 1, and writes ln G(z) = ∑ q_i z^i.
They ask to show (or refute) that if p_0 > p_1 > p_2 > ⋯ then ∑ |q_i| < ∞.
We state the claim in the direction the asker asks to show.

Formalization conventions: the coefficients q_i of ln G are the Taylor coefficients at 0 of the
branch of ln G with ln G(0) = ln p_0 (real, since p_0 > 0). They are characterised without
analysis by q_0 = ln p_0 and the coefficient form of G' = G · (ln G)', namely
n p_n = ∑_{k=1}^{n} k q_k p_{n-k} for all n ≥ 1, which determines q uniquely since p_0 ≠ 0.
-/

namespace OMA.S_mo_160605

/-- The coefficient sequence q is the coefficient sequence of the formal logarithm of
the power series with coefficients p: q 0 = ln (p 0) and n p n = ∑_{k=1}^n k q k p (n-k). -/
def IsLogCoeff (p q : ℕ → ℝ) : Prop :=
  q 0 = Real.log (p 0) ∧
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) * p n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * q k * p (n - k)

theorem main :
    ∀ p q : ℕ → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → HasSum p 1 → StrictAnti p →
      IsLogCoeff p q → Summable (fun i => |q i|) := by
  sorry

end OMA.S_mo_160605
