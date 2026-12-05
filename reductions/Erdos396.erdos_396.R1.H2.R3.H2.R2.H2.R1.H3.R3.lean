import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# Two-lemma split of the small primes for `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3`

For primes `p ≤ k + 1` the step's bound is factored through the congruence `p ^ (k + 1) ∣ n + 1`:
* `H1` (Legendre): if `p ^ (k + 1) ∣ n + 1` then `n - i ≡ -(i + 1) (mod p ^ (k + 1))`, so
  `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1`.
* `H2` (Kummer): `p ^ a ∣ n + 1` forces the low `a` base-`p` digits of `n` to be `p - 1`, so
  `a ≤` the Kummer carry count of `n + n` in base `p`.
* `H3` is the remaining core: one `n` with `p ^ (k + 1) ∣ n + 1` for every small `p` (a CRT
  condition) whose large primes still satisfy the step's bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3

open Finset

/-- Legendre bound for the window below `n + 1` when `p ^ (k + 1) ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

/-- Kummer: a prime-power divisor of `n + 1` is dominated by the carries of `n + n`. -/
def H2 : Prop :=
  ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card

/-- Remaining core. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 k hk
  obtain ⟨n, hkn, hsmall, hl0, hl1⟩ := h3 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, hl0, hl1⟩
  have hdv := hsmall p hp hpk
  exact (h1 p k n hp hkn hdv).trans (h2 p (k + 1) n hp (by omega) hdv)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3
