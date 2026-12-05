import OMAReductions.R_Erdos396_erdos_396_R8
import Mathlib

/-!
# Erdős 396 (`R8.H2.R3`): Factorial-Square Binomial Unit Theorem & Base-`p` Digit-Carry Reduction

We decompose the quadratic-smoothness core `R8.H2` into four distinct mathematical components:
1. `H1`: Base-`p` single-digit carry lower bound — every base-`p` digit `d_r = (n / p ^ r) % p`
   with `p ≤ 2 * d_r` forces a distinct carry in `n + n`, bounding
   `(Nat.centralBinom n).factorization p` from below.
2. `H2`: Factorial-square binomial `p`-adic unit theorem — whenever `(2k)! ^ 2 ∣ n + 1` and `p ≤ 2k`,
   the binomial coefficient `Nat.choose n (k + 1)` is coprime to `p` (`factorization p = 0`) while
   `(k + 1)!` is dominated at `p` by `Nat.centralBinom n`.
3. `H3`: Factorization decomposition `v_p(descFactorial n (k + 1)) = v_p((k + 1)!) + v_p(choose n (k + 1))`
   together with single-divisor collapse for primes `p > 2k`.
4. `H4`: The reduced factorial-square quadratic-smooth base-`p` digit-carry core.
-/

namespace OMA.R_Erdos396_erdos_396_R8_H2_R3

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      (Nat.centralBinom n).factorization p

def H2 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n → p ≤ 2 * k → (2 * k).factorial ^ 2 ∣ n + 1 →
    (Nat.choose n (k + 1)).factorization p = 0 ∧
      (Nat.factorial (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

def H3 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n →
    (Nat.descFactorial n (k + 1)).factorization p =
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ∧
    (2 * k < p → ∀ m : ℕ, (∀ i ≤ k, p ∣ n - i → (n - i).factorization p ≤ m) →
      (Nat.descFactorial n (k + 1)).factorization p ≤ m)

def H4 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (2 * k).factorial ^ 2 ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R8.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨n, hkn, hdiv, hbig, hmed⟩ := h4 k
  refine ⟨n, hkn, ?_, hbig⟩
  intro p hp hrange
  by_cases hp2k : p ≤ 2 * k
  · obtain ⟨hch0, hfac_le⟩ := h2 k n p hp hkn hp2k hdiv
    rw [(h3 k n p hp hkn).1, hch0, add_zero]
    exact hfac_le
  · have h2kp : 2 * k < p := by omega
    have hsq : p ^ 2 ≤ 2 * n := hrange.resolve_left hp2k
    have hle_dig := (h3 k n p hp hkn).2 h2kp
      ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card
      (hmed p hp h2kp hsq)
    exact hle_dig.trans (h1 p n hp)

end OMA.R_Erdos396_erdos_396_R8_H2_R3
