import Mathlib

/-!
# Proving bounds for function set with similarities to Legendre polynomials

Source: https://mathoverflow.net/questions/507483
Credit: @zarnab222-dev

This states the cases n <= 4 of the bound the question asks for.
The source asks to prove |f_n(x)| <= 1 for x in [0,1], where
f_n(x) = 1 + sum_{j=1}^n k_{n,j} x^(1/j) and k_{n,j} = (-1)^(n+j+1) binom(n,j) binom(n+j,j).
Here n ranges over 0, 1, 2, 3, 4 only; the general n is not stated.
The root x^(1/j) is the real power with exponent 1/j, so 0^(1/j) = 0 for j >= 1.
-/

namespace OMA.S_mo_507483

/-- The coefficient k_{n,j} = (-1)^(n+j+1) binom(n,j) binom(n+j,j). -/
def k (n j : ℕ) : ℤ := (-1) ^ (n + j + 1) * (n.choose j : ℤ) * ((n + j).choose j : ℤ)

/-- f_n(x) = 1 + sum over j from 1 to n of k_{n,j} x^(1/j). -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * x ^ ((1 : ℝ) / (j : ℝ))

theorem main : ∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f n x| ≤ 1 := by
  sorry

end OMA.S_mo_507483
