import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# Valuation bounds as non-divisibility (`R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H2.R2`)

The step asks, for every `k`, for `n` with `n + 1 = t ((k + 1)!) ^ (k + 1)` and `n > k` such
that every prime `p > k + 1` dividing a block term `n - i` (`i ≤ k`) has
`v_p(n - i) ≤ v_p(C(2n, n))`.

`H1` is the divisibility form of a valuation bound: if `p ^ (v + 1)` does not divide `m`, then
`v_p(m) ≤ v`, since `p ^ v_p(m)` divides `m`.

`H2` is the step with each valuation bound written as `¬ p ^ (v_p(C(2n, n)) + 1) ∣ n - i`.
By `H1` this gives the bound of the step, so `H2` gives the step. (For `n - i > 0` the two
conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2

open Finset

/-- If `p ^ (v + 1)` does not divide `m`, then the `p`-adic valuation of `m` is at most `v`. -/
def H1 : Prop :=
  ∀ p m v : ℕ, p.Prime → ¬ p ^ (v + 1) ∣ m → padicValNat p m ≤ v

/-- The step with the valuation bounds written as non-divisibility by a prime power. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      ¬ p ^ ((Nat.centralBinom n).factorization p + 1) ∣ n - i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨t, n, ht, hk, h⟩ := h2 k
  refine ⟨t, n, ht, hk, fun p hp hkp i hi hd => ?_⟩
  exact h1 p (n - i) _ hp (h p hp hkp i hi hd)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R2
