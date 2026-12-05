import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1
import Mathlib

/-!
# Block valuations as p-adic valuations (`R1.H2.R2.H2.R3.H2.R1.H2.R3.H4.R1.H2.R2`)

The step asks for `n` with `n + 1 = t ((k + 1)!) ^ (k + 1)` such that the exponents
`(n - i).factorization p` of the block terms are bounded by quotient-difference sums at the
primes `p > k + 1`.

`H1` identifies the exponent of a prime in the factorization with the `p`-adic valuation:
for a prime `p`, `padicValNat p m = m.factorization p`.

`H2` is the step with each `(n - i).factorization p` written as `padicValNat p (n - i)`.
By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2

open Finset

/-- At a prime `p`, the `p`-adic valuation of `m` is the exponent of `p` in its factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the block exponents written as `p`-adic valuations. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ padicValNat p (n - i)))),
          ((2 * ((n - i) / p ^ padicValNat p (n - i))) / p ^ j -
            2 * (((n - i) / p ^ padicValNat p (n - i)) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨t, n, ht, hkn, hc1, hc2⟩ := h2 k hk
  refine ⟨t, n, ht, hkn, fun p hp hkp hp2 i hi => ?_, fun p hp hkp i hi hd => ?_⟩
  · rw [← h1 p (n - i) hp]
    exact hc1 p hp hkp hp2 i hi
  · rw [← h1 p (n - i) hp]
    exact hc2 p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2
