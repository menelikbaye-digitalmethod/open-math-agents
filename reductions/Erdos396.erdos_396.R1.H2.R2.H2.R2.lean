import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

/-!
# Smooth-Prefix Carry Lower Bound on `Icc 1 (Nat.log p (2 * n))` for `Erdos396.R1.H2.R2.H2.R2`

When `p ^ L ∣ n + 1` with `0 < n`, we have `L ≤ Nat.log p (2 * n)` and `n % p ^ j = p ^ j - 1`
for every `1 ≤ j ≤ L`, producing at least `L` base-`p` carries in `Finset.Icc 1 (Nat.log p (2 * n))`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2

open Finset

/-- Prefix all-`(p - 1)` carry theorem within the logarithmic horizon `Icc 1 (Nat.log p (2 * n))`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Existence of `n ≥ k + 1` (`k ≥ 5`) with smooth-prefix divisibility `p ^ L(p) ∣ n + 1` at small
primes `p ≤ k + 1` and logarithmic-window Kummer carries at large primes `p > k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

lemma pos_of_ge_succ {k n : ℕ} (h : k + 1 ≤ n) : 0 < n := by omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, ⟨L, hsmall⟩, hlarge⟩ := h2 k hk5
  refine ⟨n, hnk, fun p hp hpk => ?_, hlarge⟩
  obtain ⟨hdvd, hval⟩ := hsmall p hp hpk
  exact hval.trans (h1 p n (L p) hp (pos_of_ge_succ hnk) hdvd)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2
