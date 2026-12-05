import OMAReductions.R_Erdos396_erdos_396_R9
import Mathlib

/-!
# Erdős 396 (`R9.H2.R2`): Dyadic Trailing-Ones Popcount & Odd-Prime Local Transfer Reduction

We decompose the binary-popcount / odd-prime core `R9.H2` into four distinct number-theoretic steps:
1. `H1`: Dyadic trailing-ones popcount theorem — whenever `2 ^ (v_2((k + 1)!) + 1) ∣ n + 1`, the
   lowest binary digits of `n` are all `1` while the 2-adic valuation of the window equals
   `v_2((k + 1)!)`, unconditionally settling the `p = 2` popcount inequality.
2. `H2`: Small odd-prime (`p ≤ 2k`, `p ≠ 2`) elimination via `(k + 1)! * primorial(2k) ∣ n + 1`.
3. `H3`: Odd large-prime (`p > 2k`) quadratic-smoothness cutoff together with local
   shifted-quotient central-binomial valuation transfer
   `v_p(C(2n, n)) = v_p(C(2u, u))` where `u = (n - i) / p ^ v_p(n - i)`.
4. `H4`: The reduced odd-prime local self-divisibility core completely free of `p = 2` and all
   small primes `p ≤ 2k`.
-/

namespace OMA.R_Erdos396_erdos_396_R9_H2_R2

open Finset

def H1 : Prop :=
  ∀ k n : ℕ, k < n → 2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum

def H2 : Prop :=
  ∀ k n : ℕ, k < n →
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2 * k →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

def H3 : Prop :=
  ∀ k n p : ℕ, p.Prime → p ≠ 2 → k < n → 2 * k < p →
    (2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) →
    (p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p) →
    (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

def H4 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R9.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨n, hkn, hdiv, hpow2, hbig, hmed⟩ := h4 k
  refine ⟨n, hkn, h1 k n hkn hpow2, ?_⟩
  intro p hp hp2
  by_cases hp2k : p ≤ 2 * k
  · exact h2 k n hkn hdiv p hp hp2 hp2k
  · have h2kp : 2 * k < p := by omega
    exact h3 k n p hp hp2 hkn h2kp (hbig p hp hp2 h2kp) (hmed p hp hp2 h2kp)

end OMA.R_Erdos396_erdos_396_R9_H2_R2
