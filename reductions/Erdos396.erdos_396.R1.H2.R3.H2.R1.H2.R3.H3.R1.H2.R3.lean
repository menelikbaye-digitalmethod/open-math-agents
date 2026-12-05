import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Peeling one factor of `p` from a block term (`R1.H2.R3.H2.R1.H2.R3.H3.R1.H2.R3`)

The step contains a large-prime clause: for primes `p` dividing a block term `n - i` (`i ≤ k < n`),
the valuation `v_p(n - i)` is bounded by a carry or valuation count.

`H1` is the valuation peeling identity: if `p` is prime, `p ∣ m` and `m ≠ 0`, then
`v_p(m) = v_p(m / p) + 1` (write `m = p * q` and use `padicValNat.mul`). Since `i ≤ k < n`,
every block term `n - i` is nonzero, so `H1` applies to it.

`H2` is the step with that clause stated for the cofactor: `v_p((n - i) / p) + 1` in place of
`v_p(n - i)`; everything else is unchanged. Given `H1`, `H2` is equivalent to the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3

open Finset
open scoped BigOperators

/-- Peeling one factor: for a prime `p` dividing a nonzero `m`, `v_p(m) = v_p(m / p) + 1`. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 → padicValNat p m = padicValNat p (m / p) + 1

/-- The step with the large-prime clause stated through the cofactor `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p ((n - i) / p) + 1 ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 k hk
  have key : ∀ n i p k X : ℕ, k < n → p.Prime → p ∣ n - i → i ≤ k →
      padicValNat p ((n - i) / p) + 1 ≤ X → padicValNat p (n - i) ≤ X :=
    fun n i p k X hn hp hd hi h => (h1 (n - i) p hp hd (by omega)).trans_le h
  obtain ⟨n, hn, hA, hB⟩ := h2 k hk
  exact ⟨n, hn, hA, fun p hp hc i hi hd => key n i p k _ hn hp hd hi (hB p hp hc i hi hd)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3
