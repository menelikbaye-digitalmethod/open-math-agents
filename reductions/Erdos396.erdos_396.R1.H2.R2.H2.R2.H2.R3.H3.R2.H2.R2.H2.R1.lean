import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2
import Mathlib

/-!
# Block valuations as p-adic valuations (`R1.H2.R2.H2.R2.H2.R3.H3.R2.H2.R2.H2.R1`)

The step asks for `n` with prescribed small-prime powers dividing `n + 1` such that the
exponents `(n - i).factorization p` of the block terms are bounded by the carry counts of
`n + n` at the primes `p > k + 1`.

`H1` identifies the exponent of a prime in the factorization with the `p`-adic valuation:
for a prime `p`, `padicValNat p m = m.factorization p`.

`H2` is the step with each `(n - i).factorization p` written as `padicValNat p (n - i)`.
By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2_H2_R1

open Finset
open scoped BigOperators

/-- At a prime `p`, the `p`-adic valuation of `m` is the exponent of `p` in its factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the block exponents written as `p`-adic valuations. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hL, hc⟩ := h2 k hk
  refine ⟨n, hkn, hL, fun p hp hkp i hi hd => ?_⟩
  rw [← h1 p (n - i) hp]
  exact hc p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2_H2_R1
