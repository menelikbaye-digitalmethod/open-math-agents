import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-!
# Peeling one factor of `p` from a block term (`R1.H2.R2.H2.R1.H2.R4.H2.R3.H2.R1`)

The step asks for `n ≥ k + 1` meeting three clauses; the third says that for every prime
`p > 2 * k` dividing a block term `n - i` (`i ≤ k`), the valuation `v_p((n - i) / p) + 1` is at most
the base-`p` carry count of the cofactor `(n - i) / p`.

`H1` is the valuation peeling identity: if `p` is prime, `p ∣ m` and `m ≠ 0`, then
`v_p(m) = v_p(m / p) + 1` (write `m = p * q` and use `Nat.factorization_mul`).
Since `i ≤ k < n`, every block term `n - i` is nonzero, so `H1` applies.

`H2` is the step with the third clause written with `v_p(n - i)` in place of `v_p((n - i) / p) + 1`;
the first two clauses are unchanged. Given `H1`, `H2` is equivalent to the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1

/-- Peeling one factor: for a prime `p` dividing a nonzero `m`, `v_p(m) = v_p(m / p) + 1`. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 →
    m.factorization p = (m / p).factorization p + 1

/-- The step with the large-prime clause stated with the full valuation `v_p(n - i)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  refine ⟨n, hnk, hsmall, hmid, fun p hp hpk i hik hd => ?_⟩
  rw [← h1 (n - i) p hp hd (by omega)]
  exact hbig p hp hpk i hik hd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1
