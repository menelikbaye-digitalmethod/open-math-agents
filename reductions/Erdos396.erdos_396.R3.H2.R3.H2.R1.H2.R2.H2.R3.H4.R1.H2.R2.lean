import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1
import Mathlib

/-!
# Block valuations through the factorization (`R3.H2.R3.H2.R1.H2.R2.H2.R3.H4.R1.H2.R2`)

The step asks for `n` with `n + 1 = t ((k + 1)!) ^ (k + 1)` such that the summed `p`-adic valuations of the block terms are at most `v_p(C(2n, n))` at the primes `k + 1 < p ≤ n`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the prime factorization:
for a prime `p`, `m.factorization p = padicValNat p m`.

`H2` is the step with every `padicValNat p (n - i)` written as `(n - i).factorization p`. By `H1` the two agree at every prime, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2

open Finset

/-- At a prime `p`, the exponent of `p` in the factorization of `m` is the `p`-adic valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n →
      ∑ i ∈ range (k + 1), (n - i).factorization p ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1.H2 := by
  intro h1 h2 k
  obtain ⟨t, n, ht, hkn, hc⟩ := h2 k
  refine ⟨t, n, ht, hkn, fun p hp hkp hpn => ?_⟩
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (h1 p m hp).symm
  simp only [e]
  exact hc p hp hkp hpn

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2
