import Mathlib

/-!
# Linear congruences for biregular overpartitions

Dazhao Tang, *A conjecture of Nadji, Ahmia and Ramírez on congruences for
biregular overpartitions*, Conjecture 3.1, https://arxiv.org/abs/2503.18574v1.
Equation (3.9) is in v1. The withdrawal notice in v2 concerns Theorem 1.1.
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2503_18574

open scoped BigOperators

/-- The number of `(4,3)`-biregular overpartitions of weight `n` using parts at most
`m`, counted in the integers. Each allowed part occurring with positive multiplicity
has exactly two choices for whether its first occurrence is overlined. -/
def countUpTo : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n =>
    if (m + 1) % 4 ≠ 0 ∧ (m + 1) % 3 ≠ 0 then
      countUpTo m n + 2 * ∑ i ∈ Finset.range (n / (m + 1)),
        countUpTo m (n - (i + 1) * (m + 1))
    else countUpTo m n

/-- The paper's overpartition function `B̄₄,₃(n)`. -/
def overpartitionCount (n : ℕ) : ℤ := countUpTo n n

/-- Conjecture 3.1 (equation (3.9)). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℤ, 0 < c ∧ Int.ModEq 8 c 0 ∧
      ∀ n : ℕ, Int.ModEq (2 ^ (7 * k + 12))
        (overpartitionCount (2 ^ (k + 4) * n) -
          c * overpartitionCount (2 ^ (k + 3) * n) + c - 1) 0 := by
  sorry

end OMA.S_arxiv_2503_18574
