import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1
import Mathlib

/-!
# Peeling one factor of `p` from a block term (`R1.H2.R2.H2.R3.H2.R1.H2.R3.H4.R1.H2.R3`)

The step contains a large-prime clause: for primes `p` dividing a block term `n - i` (`i ≤ k < n`),
the valuation `v_p(n - i)` is bounded by a carry or valuation count.

`H1` is the valuation peeling identity: if `p` is prime, `p ∣ m` and `m ≠ 0`, then
`v_p(m) = v_p(m / p) + 1` (write `m = p * q` and use `Nat.factorization_mul`). Since `i ≤ k < n`,
every block term `n - i` is nonzero, so `H1` applies to it.

`H2` is the step with that clause stated for the cofactor: `v_p((n - i) / p) + 1` in place of
`v_p(n - i)` (as `Nat.factorization`); everything else is unchanged. Given `H1`, `H2` is equivalent to the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R3

open Finset

/-- Peeling one factor: for a prime `p` dividing a nonzero `m`, `v_p(m) = v_p(m / p) + 1`. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 → m.factorization p = (m / p).factorization p + 1

/-- The step with the large-prime clause stated through the cofactor `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
          ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
            2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 k hk
  have key : ∀ n i p k X : ℕ, k < n → p.Prime → p ∣ n - i → i ≤ k →
      ((n - i) / p).factorization p + 1 ≤ X → (n - i).factorization p ≤ X :=
    fun n i p k X hn hp hd hi h => (h1 (n - i) p hp hd (by omega)).trans_le h
  obtain ⟨t, n, hE, hn, hM, hB⟩ := h2 k hk
  exact ⟨t, n, hE, hn, hM, fun p hp hc i hi hd => key n i p k _ hn hp hd hi (hB p hp hc i hi hd)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R3
