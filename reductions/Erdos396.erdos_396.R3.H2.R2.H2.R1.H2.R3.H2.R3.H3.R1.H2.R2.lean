import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
# Block valuations through the factorization (`R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R1.H2.R2`)

The step asks for `n` with `n + 1 = t ((k + 1)!) ^ (k + 1)` such that the `p`-adic valuations
`v_p(n - i)` of the block terms are bounded at the large primes `p`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the prime factorization:
for a prime `p`, `m.factorization p = padicValNat p m`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R1_H2_R2

open Finset

/-- At a prime `p`, the exponent of `p` in the factorization of `m` is the `p`-adic valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

/-- The step with the block valuations written through the factorization. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, t, n, ht, hkn, hc⟩ := h2 K
  refine ⟨k, hK, t, n, ht, hkn, fun p hp hkp i hi hd => ?_⟩
  rw [← h1 p (n - i) hp]
  exact hc p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R1_H2_R2
