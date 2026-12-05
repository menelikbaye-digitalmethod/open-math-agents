import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R1
-- Credit: @Salofe

/-!
# Erdős 396, node `R1.H2.R2.H2`: the large primes above `2 k`

Write `carries p m` for the Kummer carry count
`((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card`
(written out inline below).

* `H1`: a base-p digit shift. If the last base-p digit `r = n % p` of `n` satisfies `2 r < p`,
  then the carry count of `n` equals the carry count of `n / p`: the term `j = 1` is absent,
  and `p ^ (j + 1) ≤ 2 (n % p ^ (j + 1))` holds exactly when `p ^ j ≤ 2 ((n / p) % p ^ j)`.
* `H2`: the node statement with its large-prime clause split at `2 k`. For primes
  `k + 1 < p ≤ 2 k` the clause is kept as it is. For primes `p > 2 k` and `p ∣ n - i` with
  `i ≤ k`, the last base-p digit of `n` is `i` and `2 i < p`, so by `H1` the carry count of `n`
  may be read off `(n - i) / p = n / p`; the clause asks for that form.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1

/-- Dropping the last base-p digit `r` of `n` keeps the Kummer carry count when `2 r < p`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 2 * (n % p) < p →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      ((Finset.Icc 1 (Nat.log p (2 * (n / p)))).filter
        (fun j => p ^ j ≤ 2 * ((n / p) % p ^ j))).card

/-- The node statement with the large-prime clause split at `2 * k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  refine ⟨n, hnk, hsmall, ?_⟩
  intro p hp hpk i hi
  by_cases hp2 : p ≤ 2 * k
  · exact hmid p hp hpk hp2 i hi
  · have hp2' : 2 * k < p := by omega
    by_cases hdvd : p ∣ n - i
    · have hbig' := hbig p hp hp2' i hi hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hp0 : 0 < p := hp.pos
      have hn : n = i + p * c := by omega
      have hmod : n % p = i := by
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hq : (n - i) / p = n / p := by
        rw [hc, Nat.mul_div_cancel_left c hp0, hn, Nat.add_mul_div_left i c hp0,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hc] at hbig'
      rw [hc, h1 p n hp (by omega), ← hq, hc]
      exact hbig'
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1
