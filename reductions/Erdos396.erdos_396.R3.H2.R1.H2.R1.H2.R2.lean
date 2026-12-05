import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
import Mathlib

/-!
# The carry counts are the valuations of `C(2n, n)` (`Erdos396.R3.H2.R1.H2.R1.H2.R2`)

The step asks, for arbitrarily large `k`, for a bound `B`, an `n > k` and exponents `L p` such
that the total valuation of `n, n - 1, …, n - k` at each prime `p ≤ B` is at most `L p` with
`p ^ L p ∣ n + 1`, and at each prime `p > B` is at most the number of positions
`1 ≤ j ≤ 2n` with `p ^ j ≤ 2 (n % p ^ j)`.

By Kummer's theorem (Mathlib: `Nat.factorization_choose'`) that carry count is exactly the
exponent of `p` in the central binomial coefficient `C(2n, n)`. This is `H1`.

`H2` is the step with the carry count replaced by `(Nat.centralBinom n).factorization p`: the
open core with the large-prime clause stated on `C(2n, n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2

open Finset

/-- Kummer: the carry count in the window `1 ≤ j ≤ 2n` equals `v_p(C(2n, n))`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
      (Nat.centralBinom n).factorization p

/-- The cofinal smooth-prefix criterion with large primes bounded by `v_p(C(2n, n))`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hkn, L, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, B, n, hkn, L, hsmall, fun p hp hBp => ?_⟩
  rw [h1 n p hp]
  exact hlarge p hp hBp

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2
