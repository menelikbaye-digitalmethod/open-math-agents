import Mathlib

/-!
# Lower bound on p-adic valuation of binomial sum

Source: https://mathoverflow.net/questions/510730
Credit: @JeremyDevs

Question (MathOverflow 510730, 2026). Conjecture. Let `p > 2` be an odd prime, and let `a_m` be
given by the discrete sum
`a_m = ∑_{j=0}^{m-1} (-1)^{m + ⌊(j+1)/p⌋ + j} binom(m-1, j) (p(j+1))! / (p^{j+1} (j+1)!)`.
For all `m ≥ 1`, `v_p(a_m) ≥ ⌊(m-2)/(p-1)⌋`.

`main` states the conjecture.

Conventions:
* `(p(j+1))! / (p^{j+1} (j+1)!)` is an integer; it is written with natural-number division
  (which is exact) and `a p m` is an integer.
* `v_p(a_m) ≥ e` is stated as `p^e ∣ a_m` (this also covers a vanishing `a_m`, whose valuation
  is `+∞`). For `m = 1` the bound `⌊-1/(p-1)⌋ = -1` is vacuous, and so is the bound `p^0 ∣ a_1`
  obtained from the truncated natural-number expression `(m - 2) / (p - 1) = 0`.
-/

namespace OMA.S_mo_510730

/-- `a_m = ∑_{j<m} (-1)^{m+⌊(j+1)/p⌋+j} binom(m-1,j) (p(j+1))!/(p^{j+1}(j+1)!)`. -/
def a (p m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m + (j + 1) / p + j) * ((m - 1).choose j : ℤ) *
    (((p * (j + 1)).factorial / (p ^ (j + 1) * (j + 1).factorial) : ℕ) : ℤ)

/-- For an odd prime `p` and `m ≥ 1`: `v_p(a_m) ≥ ⌊(m-2)/(p-1)⌋`. -/
theorem main : ∀ p m : ℕ, p.Prime → 2 < p → 1 ≤ m →
    (p : ℤ) ^ ((m - 2) / (p - 1)) ∣ a p m := by
  sorry

end OMA.S_mo_510730
