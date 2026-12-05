import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib

/-!
# Large primes against the central binomial (`R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2`)

The step asks for arbitrarily large `k` and `n > k` with prescribed small-prime powers dividing
`n + 1`, such that at every prime `p > B` the valuation of the block product
`n (n - 1) ... (n - k)` is at most the number of carry places `j ∈ [1, 2 n]` of `n + n`.

`H1` is one direction of Kummer's theorem: `v_p(C(2n, n))` is at most the number of carry
places `j ∈ [1, 2 n]` with `p ^ j ≤ 2 (n % p ^ j)`.

`H2` is the step with the carry count at the large primes replaced by `v_p(C(2n, n))`. By `H1`
the bound of `H2` gives the bound of the step. (By Kummer's theorem the two are in fact equal.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R2

open Finset

/-- Kummer: the valuation of the central binomial coefficient is at most the carry count. -/
def H1 : Prop :=
  ∀ p X : ℕ, p.Prime → (Nat.centralBinom X).factorization p ≤
    ((Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card

/-- The step with the large-prime bound stated against the central binomial coefficient. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ (Nat.descFactorial n (k + 1)).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hkn, L, hc1, hc2⟩ := h2 K
  exact ⟨k, hK, B, n, hkn, L, hc1, fun p hp hBp => (hc2 p hp hBp).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R2
