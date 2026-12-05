import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
# Arbitrarily large `k` suffice for the valuation form (`Erdos396.R3.H2.R3.H2.R1.H2.R1`)

The step asks, for every `k`, for some `n > k` such that at every prime `p` the total valuation
`v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most `v_p(C(2n, n))`.

One `n` serves a whole initial segment of `k`: if `n` works for `k` it works for every `k' ≤ k`,
because the total over `i ≤ k'` is a sub-sum of the total over `i ≤ k` (all terms are
non-negative) and the right side does not depend on `k`. This is `H1`.

So the step only needs solutions for a cofinal set of `k`, which is `H2`: the open core, free to
skip any finite or sparse set of lengths.
-/

-- Credit: @LordMike
-- Port of reductions/Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1

open Finset

/-- Downward closure in `k` of the valuation criterion at a fixed `n`. -/
def H1 : Prop :=
  ∀ k k' n : ℕ, k' ≤ k →
    (∀ p : ℕ, p.Prime →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p) →
    (∀ p : ℕ, p.Prime →
      ∑ i ∈ range (k' + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

/-- The valuation criterion is solvable for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 k'
  obtain ⟨k, hk, n, hkn, h⟩ := h2 k'
  exact ⟨n, lt_of_le_of_lt hk hkn, h1 k k' n hk h⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
