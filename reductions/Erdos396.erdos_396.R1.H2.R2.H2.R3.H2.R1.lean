import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1
-- Credit: @Salofe

/-!
# Erdős 396, node `R1.H2.R2.H2.R3.H2`: the primes above `2 k` on the cofactor

Write `L p m` for Legendre's quotient-difference sum
`∑ j ∈ Finset.Icc 1 (Nat.log p (2 * m)), ((2 * m) / p ^ j - 2 * (m / p ^ j))`
(written out inline below). Each term is `0` or `1`, and it is `1` exactly when adding `m` to
itself in base `p` carries out of the `j`-th digit, so `L p m` is the number of carries.

The node asks for `n ≥ k + 1` with a bound at the primes `p ≤ k + 1` and, at every prime
`p > k + 1` and every `i ≤ k`, the bound `v_p(n - i) ≤ L p n`.

* `H1` (a lemma on base-`p` digits): if `2 i < p` and `v ≥ 1`, then `p ^ v * m + i` and `m`
  have the same Legendre sum. The last digit `i` of `p ^ v * m + i` does not carry since
  `2 i < p`, the next `v - 1` digits are `0` and do not carry either, and the digits above are
  those of `m` with no incoming carry.
* `H2` (the remaining core, equivalent to the node given `H1`): the node with its large-prime
  clause split at `2 k`. For primes `k + 1 < p ≤ 2 k` the clause is kept as it is. For primes
  `p > 2 k` with `p ∣ n - i`, write `n - i = p ^ v * m` with `v = v_p(n - i) ≥ 1`; then
  `n = p ^ v * m + i` with `2 i < p`, so by `H1` the sum `L p n` equals the sum of the cofactor
  `m = (n - i) / p ^ v`, and the clause asks `v ≤ L p m`. For `p ∤ n - i` the clause is trivial.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1

open Finset

/-- A power-of-`p` shift with a small last digit keeps Legendre's quotient-difference sum. -/
def H1 : Prop :=
  ∀ p i v m : ℕ, p.Prime → 2 * i < p → 0 < v →
    ∑ j ∈ Icc 1 (Nat.log p (2 * (p ^ v * m + i))),
        ((2 * (p ^ v * m + i)) / p ^ j - 2 * ((p ^ v * m + i) / p ^ j)) =
      ∑ j ∈ Icc 1 (Nat.log p (2 * m)), ((2 * m) / p ^ j - 2 * (m / p ^ j))

/-- The node with the clause at the primes `p > 2 k` stated on the cofactor of `n - i`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
          ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
            2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  refine ⟨n, hnk, hsmall, ?_⟩
  intro p hp hpk i hi
  by_cases hp2 : p ≤ 2 * k
  · exact hmid p hp hpk hp2 i hi
  · by_cases hdvd : p ∣ n - i
    · have hpv : p ^ (n - i).factorization p ∣ n - i := Nat.ordProj_dvd (n - i) p
      have hv : 0 < (n - i).factorization p :=
        hp.factorization_pos_of_dvd (by omega) hdvd
      have hmul : p ^ (n - i).factorization p * ((n - i) / p ^ (n - i).factorization p) =
          n - i := Nat.mul_div_cancel' hpv
      have hn : p ^ (n - i).factorization p * ((n - i) / p ^ (n - i).factorization p) + i =
          n := by omega
      have hc := h1 p i ((n - i).factorization p) ((n - i) / p ^ (n - i).factorization p) hp
        (by omega) hv
      rw [hn] at hc
      rw [hc]
      exact hbig p hp (by omega) i hi hdvd
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
