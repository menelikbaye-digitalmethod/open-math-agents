import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2
import Mathlib

/-!
# Block valuations through the factorization (`R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R3`)

The step asks for `n` such that the `p`-adic valuations of the block terms `n - i` are bounded by digit counts at the primes `p > k`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the prime factorization:
for a prime `p`, `m.factorization p = padicValNat p m`.

`H2` is the step with every `padicValNat p (n - i)` written as `(n - i).factorization p`. By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R3

open Finset

/-- At a prime `p`, the exponent of `p` in the factorization of `m` is the `p`-adic valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ (n - i).factorization p) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ (n - i).factorization p) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, h0, hc1, hc2⟩ := h2 k hk
  refine ⟨n, hkn, h0, fun p hp hkp hp2 i hi hd => ?_, fun p hp hkp i hi hd => ?_⟩
  · have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
    simp only [e]
    exact hc1 p hp hkp hp2 i hi hd
  · have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
    simp only [e]
    exact hc2 p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R3
