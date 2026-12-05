import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1
import Mathlib

/-!
# Valuations through the factorization (`R1.H2.R3.H2.R3.H3.R1.H3.R1.H2.R3`)

The step asks for `n > k` with `p ^ (k + 1) ∣ n + 1` at the primes `p ≤ k`, and bounds the `p`-adic valuation
of each factor `n - i` at the primes `p > k` dividing it by a count of large base-`p` digits.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3

open Finset

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hn, ha, hb⟩ := h2 k hk
  exact ⟨n, hn, ha, fun p hp hkp i hi hd => by rw [h1 p (n - i) hp]; exact hb p hp hkp i hi hd⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3
