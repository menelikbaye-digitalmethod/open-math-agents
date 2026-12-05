import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

/-!
# Erdős 396 (`R7.H2.R3`): Base-`p` Single-Digit Carry Bound & Quadratic-Smoothness Cutoff

We decompose the Legendre base-`p` digit-sum core `R7.H2` into four genuinely distinct theorems:
1. `H1`: Base-`p` single-digit carry lower bound: every base-`p` digit `d_r = (n / p ^ r) % p`
   satisfying `p ≤ 2 * d_r` contributes at least `p - 1` to the digit-sum excess
   `2 * s_p(n) - s_p(2n)`.
2. `H2`: Small-prime (`p ≤ 2k`) elimination via `(k + 1)! * primorial(2k) ∣ n + 1`.
3. `H3`: Quadratic-smoothness obstruction (`2n < p^2` with `2k < p` forces zero carries and
   violates the digit-sum bound) together with single-divisor collapse across the `p^2 ≤ 2n` cutoff.
4. `H4`: The reduced quadratic-smooth base-`p` single-digit carry core for primes `2k < p ≤ √(2n)`.
-/

namespace OMA.R_Erdos396_erdos_396_R7_H2_R3

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (p - 1) * ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card +
      (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H2 : Prop :=
  ∀ k n : ℕ, k < n →
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
        (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H3 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → 2 * k < p →
    (2 * n < p ^ 2 → (∃ i ≤ k, p ∣ n - i) →
      2 * (Nat.digits p n).sum <
        (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
          (Nat.digits p (2 * n)).sum) ∧
    ((2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) →
     (p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →
     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m)

def H4 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R7.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨n, hkn, hdiv, hbig, hmed⟩ := h4 k
  refine ⟨n, hkn, ?_⟩
  intro p hp _
  by_cases hp2k : p ≤ 2 * k
  · exact h2 k n hkn hdiv p hp hp2k
  · have h2kp : 2 * k < p := by omega
    set c := ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card
    have hsum_le : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ c :=
      (h3 k n p c hp hkn h2kp).2 (hbig p hp h2kp) (hmed p hp h2kp)
    have hdig := h1 p n hp
    have hmul : (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) ≤ (p - 1) * c :=
      Nat.mul_le_mul_left (p - 1) hsum_le
    dsimp only [c] at hmul
    omega

end OMA.R_Erdos396_erdos_396_R7_H2_R3
