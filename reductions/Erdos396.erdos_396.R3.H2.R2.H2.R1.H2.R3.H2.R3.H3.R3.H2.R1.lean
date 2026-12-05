import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Block valuations through the factorization (`R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H2.R1`)

The step asks for arbitrarily large `k` and `n` with small-prime powers dividing `n + 1` such that the `p`-adic valuations of the block terms are at most the carry counts of `n + n` at the primes `p > k + 1`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the prime factorization:
for a prime `p`, `m.factorization p = padicValNat p m`.

`H2` is the step with every `padicValNat p (n - i)` written as `(n - i).factorization p`. By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1

open Finset

/-- At a prime `p`, the exponent of `p` in the factorization of `m` is the `p`-adic valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, h0, hc⟩ := h2 K
  refine ⟨k, hK, n, hkn, h0, fun p hp hkp i hi hd => ?_⟩
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
  simp only [e]
  exact hc p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1
