import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Two-lemma split of the small primes for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2`

For primes `p ≤ k + 1` the step's bound is factored through the congruence `p ^ (k + 1) ∣ n + 1`:
* `H1` (Legendre): if `p ^ (k + 1) ∣ n + 1` then `n - i ≡ -(i + 1) (mod p ^ (k + 1))`, so
  `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1`.
* `H2` (Kummer): `p ^ a ∣ n + 1` forces the low `a` base-`p` digits of `n` to be `p - 1`, so
  `a ≤` the Kummer carry count of `n + n` in base `p`.
* `H3` is the remaining core: one `n` with `p ^ (k + 1) ∣ n + 1` for every small `p` (a CRT
  condition) whose large primes still satisfy the step's bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2

open Finset

/-- Legendre bound for the window below `n + 1` when `p ^ (k + 1) ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k + 1 ≤ n → p ^ (k + 1) ∣ n + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1

/-- Kummer: a prime-power divisor of `n + 1` is dominated by the carries of `n + n`. -/
def H2 : Prop :=
  ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Remaining core. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
          ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
            2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨n, hkn, hsmall, hl0, hl1⟩ := h3 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, hl0, hl1⟩
  have hdv := hsmall p hp hpk
  exact (h1 p k n hp hkn hdv).trans (h2 p (k + 1) n hp (by omega) hdv)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2
