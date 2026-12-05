import Mathlib

/-!
# Log-convexity of Lassalle's sequence

Source: https://mathoverflow.net/questions/385491
Credit: @JeremyDevs

Question (MathOverflow 385491, T. Amdeberhan, 2021). Lassalle's sequence is defined by the
recurrence `A_1 := 1` and for `n ≥ 2`,
`A_n = (-1)^{n-1} C_n + (-1)^{n-1} ∑_{j=1}^{n-1} (-1)^j binom(2n-1, 2j-1) A_j C_{n-j}`,
where `C_k = binom(2k,k)/(k+1)` are the Catalan numbers. Is it true that `A_n` is log-convex,
i.e. `A_{n+1} A_{n-1} - A_n^2 ≥ 0`?

`main` states the affirmative answer.

Conventions:
* `A : ℕ → ℤ` follows the recurrence for `n ≥ 2` and `A 1 = 1`; the value `A 0 = 1` is a junk
  value that is not used. The sum over `j = 1, ..., n - 1` is written as a sum over `j : Fin n`
  with the term for `j = 0` set to `0`. `C_k` is Mathlib's `catalan k`.
* The inequality is stated for `n ≥ 2`, the indices for which `A_{n-1}`, `A_n`, `A_{n+1}` are all
  terms of the sequence (which starts at `A_1`).
-/

namespace OMA.S_mo_385491

/-- Lassalle's sequence `A_1 = 1, A_2 = 1, A_3 = 5, A_4 = 56, ...` (with a junk value at `0`). -/
def A : ℕ → ℤ
  | n => if n ≤ 1 then 1 else
      (-1) ^ (n - 1) * (catalan n : ℤ) + (-1) ^ (n - 1) * ∑ j : Fin n,
        if (j : ℕ) = 0 then 0 else
          (-1) ^ (j : ℕ) * (Nat.choose (2 * n - 1) (2 * j - 1) : ℤ) * A j * (catalan (n - j) : ℤ)
  decreasing_by exact j.2

/-- Lassalle's sequence is log-convex. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 ≤ A (n + 1) * A (n - 1) - A n ^ 2 := by
  sorry

end OMA.S_mo_385491
