import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2
import Mathlib

/-!
# Arbitrarily large `k` suffice (`Erdos396.R3.H2.R3.H2.R2.H3.R1`)

The step is an implication: from two carry-counting facts it concludes that for every `k` some
`n > k` has, at every prime `p`, total valuation of `n, n - 1, …, n - k` at most the Legendre
quotient sum `∑ j, (⌊2n / p^j⌋ - 2 ⌊n / p^j⌋)`.

One `n` serves a whole initial segment of `k`: if `n` works for `k` it works for every `k' ≤ k`,
because the total over `i ≤ k'` is a sub-sum of the total over `i ≤ k` and the right side does
not depend on `k`. This is `H1`.

`H2` is the conclusion for a cofinal set of `k` only: the open core, free to skip any finite or
sparse set of lengths. It gives the step without using the two premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1

open Finset

/-- Downward closure in `k` of the Legendre-sum criterion at a fixed `n`. -/
def H1 : Prop :=
  ∀ k k' n : ℕ, k' ≤ k →
    (∀ p : ℕ, p.Prime →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))) →
    (∀ p : ℕ, p.Prime →
      ∑ i ∈ range (k' + 1), padicValNat p (n - i) ≤
        ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

/-- The Legendre-sum criterion is solvable for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2.H3 := by
  intro h1 h2 _ _ k'
  obtain ⟨k, hk, n, hkn, h⟩ := h2 k'
  exact ⟨n, lt_of_le_of_lt hk hkn, h1 k k' n hk h⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1
