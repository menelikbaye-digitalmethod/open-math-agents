import Mathlib

/-!
# Inequalities for Motzkin polynomials

Source: https://mathoverflow.net/questions/423958
Credit: @JeremyDevs

Question (MathOverflow 423958, 2022). Denote by `M_n(t)` the `n`-th Motzkin polynomial, defined
by `M_1(t) = M_2(t) = 1` and
`M_n(t) = ∑_{i=0}^{⌊n/2⌋} (1/(n-1-i)) binom(n-1-i, i) binom(n-1, i+1) t^i` for `n ≥ 2`
(OEIS A055151). Conjecture: for every `1 ≤ k ≤ n - 1` the inequality
`M_k(t) M_{n-k}(t) ≤ M_{n-1}(t)` is true coefficient-wise.

`main` states the conjecture.

Conventions:
* `M n : ℚ[X]` is given by the formula for `n ≥ 2` and `M 1 = 1` (also `M 0 = 1`, not used);
  in the formula a term with `n - 1 - i = 0` vanishes (its binomial coefficient is `0`), in
  agreement with Lean's `1 / 0 = 0`.
* Coefficient-wise inequality is stated for every coefficient index.
-/

namespace OMA.S_mo_423958

open Polynomial in
/-- The Motzkin polynomials `M_1 = M_2 = 1, M_3 = 1 + t, M_4 = 1 + 3t, ...`. -/
noncomputable def M (n : ℕ) : ℚ[X] :=
  if n ≤ 1 then 1 else
    ∑ i ∈ Finset.range (n / 2 + 1),
      C ((1 : ℚ) / ((n : ℚ) - 1 - i) * ((n - 1 - i).choose i : ℚ) * ((n - 1).choose (i + 1) : ℚ))
        * X ^ i

/-- For `1 ≤ k ≤ n - 1`, `M_k M_{n-k} ≤ M_{n-1}` coefficient-wise. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
    ∀ i : ℕ, (M k * M (n - k)).coeff i ≤ (M (n - 1)).coeff i := by
  sorry

end OMA.S_mo_423958
