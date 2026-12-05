import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2
import Mathlib

/-!
# Block valuations through the factorization (`R1.H2.R3.H2.R1.H2.R2.H3.R1.H2.R2.H2.R1`)

The step asks for `n` such that the `p`-adic valuations of the block terms (summed at the small primes) are at most the carry counts of `n + n`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the prime factorization:
for a prime `p`, `m.factorization p = padicValNat p m`.

`H2` is the step with every `padicValNat p (n - i)` written as `(n - i).factorization p`. By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2

open Finset
open scoped BigOperators

/-- At a prime `p`, the exponent of `p` in the factorization of `m` is the `p`-adic valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hc1, hc2⟩ := h2 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, fun p hp hkp i hi hd => ?_⟩
  · have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
    simp only [e]
    exact hc1 p hp hpk
  · have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
    simp only [e]
    exact hc2 p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2
