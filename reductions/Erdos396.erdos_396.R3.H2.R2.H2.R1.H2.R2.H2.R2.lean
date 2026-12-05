import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# The small-prime block sum is the valuation of the falling factorial (`Erdos396.R3.H2.R2.H2.R1.H2.R2.H2.R2`)

The step asks, for arbitrarily large `k`, for some `n > k` such that at each prime `p ≤ k + 1`
the total valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most `v_p(C(2n, n))`, and at
each prime `p > k + 1` every single `v_p(n - i)` (`i ≤ k`) is at most `v_p(C(2n, n))`.

For `k < n` the numbers `n, n - 1, …, n - k` are positive, so the total valuation at a prime `p`
is the exponent of `p` in their product, the falling factorial `n (n - 1) ⋯ (n - k)`
(`Nat.descFactorial n (k + 1)`). This is `H1`.

`H2` is the step with the small-prime clause stated directly as
`v_p(n (n - 1) ⋯ (n - k)) ≤ v_p(C(2n, n))`: the open core with the block sum folded into one
valuation. The large-prime clause is unchanged.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2

open Finset

/-- For `k < n` the total `p`-adic valuation of `n, n - 1, …, n - k` is the exponent of `p` in
the falling factorial `n (n - 1) ⋯ (n - k)`. -/
def H1 : Prop :=
  ∀ p n k : ℕ, p.Prime → k < n →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = (Nat.descFactorial n (k + 1)).factorization p

/-- The cofinal split criterion with the small-prime block sum replaced by the valuation of the
falling factorial. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, fun p hp hpk => ?_, hlarge⟩
  rw [h1 p n k hp hkn]
  exact hsmall p hp hpk

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2
