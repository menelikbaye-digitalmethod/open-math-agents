import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# The block sums are valuations of the falling factorial (`Erdos396.R3.H2.R1.H2.R3.H3.R1.H2.R2`)

The step asks, for arbitrarily large `k`, for a bound `B`, an `n > k` and exponents `L p` such
that the total valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most `L p` with
`p ^ L p ∣ n + 1` at each prime `p ≤ B`, and at most the carry count at each prime `p > B`.

For `k < n` the numbers `n, n - 1, …, n - k` are positive, so the total valuation at a prime `p`
is the exponent of `p` in their product, the falling factorial `n (n - 1) ⋯ (n - k)`
(`Nat.descFactorial n (k + 1)`). This is `H1`.

`H2` is the step with every block sum replaced by `v_p(n (n - 1) ⋯ (n - k))`: the open core with
the block sums folded into one valuation each.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2

open Finset

/-- For `k < n` the total `p`-adic valuation of `n, n - 1, …, n - k` is the exponent of `p` in
the falling factorial `n (n - 1) ⋯ (n - k)`. -/
def H1 : Prop :=
  ∀ p n k : ℕ, p.Prime → k < n →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = (Nat.descFactorial n (k + 1)).factorization p

/-- The cofinal smooth-prefix carry criterion stated with the falling factorial. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ (Nat.descFactorial n (k + 1)).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      (Nat.descFactorial n (k + 1)).factorization p ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hkn, L, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, B, n, hkn, L, fun p hp hpB => ?_, fun p hp hBp => ?_⟩
  · rw [h1 p n k hp hkn]
    exact hsmall p hp hpB
  · rw [h1 p n k hp hkn]
    exact hlarge p hp hBp

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2
