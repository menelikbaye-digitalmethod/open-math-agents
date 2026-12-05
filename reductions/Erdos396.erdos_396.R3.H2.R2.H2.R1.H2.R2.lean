import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib

/-!
# The carry counts are the valuations of `C(2n, n)` (`Erdos396.R3.H2.R2.H2.R1.H2.R2`)

The step asks, for arbitrarily large `k`, for some `n > k` meeting a carry bound on the total
valuation at each small prime `p ≤ k + 1` and a pointwise carry bound at each large prime
`p > k + 1`, where the carry count is the number of positions `1 ≤ j ≤ log_p (2n)` with
`p ^ j ≤ 2 (n % p ^ j)`.

By Kummer's theorem (Mathlib: `Nat.factorization_choose'`) that carry count is exactly the
exponent of `p` in the central binomial coefficient `C(2n, n)`. This is `H1`.

`H2` is the step with each carry count replaced by `(Nat.centralBinom n).factorization p`: the
open core stated as a divisibility-type condition on `C(2n, n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2

open Finset

/-- Kummer: the carry count in the window `1 ≤ j ≤ log_p (2n)` equals `v_p(C(2n, n))`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
      (Nat.centralBinom n).factorization p

/-- The cofinal split criterion with the carry counts replaced by valuations of `C(2n, n)`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, fun p hp hpk => ?_, fun p hp hkp i hi => ?_⟩
  · rw [h1 n p hp]
    exact hsmall p hp hpk
  · rw [h1 n p hp]
    exact hlarge p hp hkp i hi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2
