import Mathlib

/-!
# An elementary inequality for a recursive double sequence

Source: https://mathoverflow.net/questions/232317
Credit: @jarrettbranch

Define `σ_n(m) = 0` if `min{m, n} = 0`; otherwise take the integers `K ≥ 1` and `j ∈ [0, n-1]` with
`K^{n-j} (K+1)^j ≤ m < K^{n-j-1} (K+1)^{j+1}`, write `m = K^{n-j}(K+1)^j + R`, and set
`σ_n(m) = (Kn + n - j) K^{n-j-1} (K+1)^{j-1} + σ_{n-1}(R)` (the first term is the formal derivative
`d/dK K^{n-j}(K+1)^j`). The question asks: *Is it true that for all `k, n, m_1, …, m_k ≥ 1`, we have
`σ_n(m_1 + ⋯ + m_k) ≤ σ_{n-1}(m_1) + ⋯ + σ_{n-1}(m_k) + max{m_1, …, m_k}`?*

Conventions:
* `K` is the largest `K` with `K^n ≤ m` and `j` the largest `j ≤ n - 1` with
  `K^{n-j}(K+1)^j ≤ m`; these are the integers described above. For `j = 0` the derivative is
  `n K^{n-1}` (the formula's `(K+1)^{-1}` cancels).
* `m_1, …, m_k` is a function `Fin k → ℕ`; `main` states the affirmative answer.
-/

namespace OMA.S_mo_232317

/-- The derivative term `d/dK K^{n-j} (K+1)^j`. -/
def deriv (n K j : ℕ) : ℕ :=
  if j = 0 then n * K ^ (n - 1) else (K * n + n - j) * K ^ (n - j - 1) * (K + 1) ^ (j - 1)

/-- The double sequence `σ_n(m)`. -/
def σ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m =>
    if m = 0 then 0 else
      let K := Nat.findGreatest (fun K => K ^ (n + 1) ≤ m) m
      let j := Nat.findGreatest (fun j => K ^ (n + 1 - j) * (K + 1) ^ j ≤ m) n
      deriv (n + 1) K j + σ n (m - K ^ (n + 1 - j) * (K + 1) ^ j)

/-- The question of mo-232317, in the affirmative. -/
theorem main : ∀ (k n : ℕ) (m : Fin k → ℕ), 1 ≤ k → 1 ≤ n → (∀ i, 1 ≤ m i) →
    σ n (∑ i, m i) ≤ ∑ i, σ (n - 1) (m i) + Finset.univ.sup m := by
  sorry

end OMA.S_mo_232317
