import Mathlib

/-!
# Proving non-negativity of a hypergeometric type sum

Source: https://mathoverflow.net/questions/92122
Credit: @JeremyDevs

Question (MathOverflow 92122, 2012). The asker is trying to prove the inequality
`∑_{k=0}^m (a)_k (a+μ)_{m-k} / ((c)_k (c+μ)_{m-k}) · binom(m,k) · (m - 2k + μ) ≥ 0`,
where `(a)_0 = 1`, `(a)_k = a(a+1)⋯(a+k-1)` is the rising factorial and `a ≥ c ≥ 1/2`, `μ ≥ 0`.
(It is easy for `c ≥ a > 0`, and proved for integer `μ`.)

`main` states the inequality for all `m ∈ ℕ`.

Conventions:
* `a, c, μ` are real, `m` is a natural number, and `rf a k = ∏_{i<k} (a + i)` is the rising
  factorial.
-/

namespace OMA.S_mo_92122

/-- The rising factorial `(a)_k = a (a+1) ⋯ (a+k-1)`. -/
noncomputable def rf (a : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (a + i)

/-- For `a ≥ c ≥ 1/2` and `μ ≥ 0`,
`∑_{k=0}^m (a)_k (a+μ)_{m-k} / ((c)_k (c+μ)_{m-k}) binom(m,k) (m - 2k + μ) ≥ 0`. -/
theorem main : ∀ (m : ℕ) (a c μ : ℝ), 1 / 2 ≤ c → c ≤ a → 0 ≤ μ →
    0 ≤ ∑ k ∈ Finset.range (m + 1),
      rf a k * rf (a + μ) (m - k) / (rf c k * rf (c + μ) (m - k)) * (m.choose k : ℝ) *
        ((m : ℝ) - 2 * k + μ) := by
  sorry

end OMA.S_mo_92122
