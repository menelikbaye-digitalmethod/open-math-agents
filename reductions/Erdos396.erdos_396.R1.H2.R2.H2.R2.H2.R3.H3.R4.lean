import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Factorial-Square Prefix & Cofactor Carry Lifting (`R4`) for `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3`

We discharge the small-prime prefix existential `∃ L` unconditionally and shift the large-prime
carry condition onto the cofactor `(n - i) / p`:
1. (`H1`) Factorial-square small-prime prefix: whenever `k + 1 ≤ n` and `(k + 1)! ^ 2 ∣ n + 1`,
   `L p = padicValNat p (k + 1)! + 1` satisfies `p ^ L p ∣ n + 1` and
   `(k + 1)!.factorization p + (n.choose (k + 1)).factorization p ≤ L p` for every prime `p ≤ k + 1`.
2. (`H2`) Cofactor-to-`n` carry lifting: whenever `p.Prime`, `i < p`, `i ≤ n`, and `p ∣ n - i`,
   the carry count of `q = (n - i) / p` in `Icc 1 (Nat.log p (2 * q))` injects via `j ↦ j + 1`
   into the carry count of `n` in `Icc 1 (Nat.log p (2 * n))`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4

open Finset

/-- Factorial-square prefix stability: `(k + 1)! ^ 2 ∣ n + 1` supplies `L p` for all `p ≤ k + 1`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k + 1 ≤ n → (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 →
    ∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p

/-- Cofactor carry lifting: carries of `q = (n - i) / p` lift to carries of `n` via `j ↦ j + 1`. -/
def H2 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    let q := (n - i) / p
    ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Open core: factorial-square aligned `n ≥ k + 1` with large-prime cofactor carry bounds. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      let q := (n - i) / p
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 _ _ k hk
  obtain ⟨n, hkn, hfac, hlarge⟩ := h3 k hk
  refine ⟨n, hkn, h1 k n hkn hfac, fun p hp hkp i hik => ?_⟩
  by_cases hpdvd : p ∣ n - i
  · exact (hlarge p hp hkp i hik hpdvd).trans (h2 p n i hp (by omega) (by omega) hpdvd)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4
