import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Factorial-Square Small-Prime Elimination & Upper-Half Digit Reduction (`R4`) for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3`

We discharge the entire small-prime (`p ≤ k + 1`) valuation inequality unconditionally on the
factorial-square progression `(k + 1)! ^ 2 ∣ n + 1`, and convert the large-prime Legendre
quotient-difference sum into an explicit upper-half base-`p` digit count:
1. (`H1`) On `(k + 1)! ^ 2 ∣ n + 1` with `k + 1 ≤ n`, every prime `p ≤ k + 1` satisfies
   `(k + 1)!.factorization p + (n.choose (k + 1)).factorization p ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
2. (`H2`) For every prime `p` and `n : ℕ`, the count of upper-half base-`p` digits of `n`
   is at most `∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4

open Finset

/-- Factorial-square small-prime elimination: `(k + 1)! ^ 2 ∣ n + 1` discharges the
small-prime valuation bound for all primes `p ≤ k + 1`. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k + 1 ≤ n → (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 → p.Prime → p ≤ k + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Upper-half base-`p` digit count lower-bounds the Legendre quotient-difference sum. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Open core: factorial-square aligned `n ≥ k + 1` with large-prime (`p > k + 1`)
upper-half base-`p` digit certificates. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3 _ _ k hk
  obtain ⟨n, hkn, hfac, hlarge⟩ := h3 k hk
  refine ⟨n, hkn, fun p hp hpk => h1 k n p hkn hfac hp hpk, fun p hp hkp i hik => ?_⟩
  exact (hlarge p hp hkp i hik).trans (h2 p n hp)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4
