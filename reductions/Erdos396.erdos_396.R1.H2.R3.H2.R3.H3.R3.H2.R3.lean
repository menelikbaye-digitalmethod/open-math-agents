import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Legendre-Carry and Upper-Half Digit Reduction (`R3`) for `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2`

For odd `k ≥ 5` on the factorial-square progression `(k + 1)! ^ 2 ∣ n + 1`, we replace the
Legendre quotient-difference sum by upper-half base-`p` digits:
1. (`H1`) Exact identity between the Legendre quotient-difference sum
   `∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))` and the Kummer
   carry-position count `((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card`.
2. (`H2`) Base-`p` upper-half digit-to-carry injection: every digit position `r ≤ Nat.log p n`
   with `p ≤ 2 * ((n / p ^ r) % p)` injects via `r ↦ r + 1` into a carry position in
   `Icc 1 (Nat.log p (2 * n))`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3

open Finset

/-- Exact identity between the Legendre quotient-difference sum and the Kummer carry count. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Upper-half base-`p` digits inject into Kummer carry positions via `r ↦ r + 1`. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Open core for odd `k ≥ 5`: factorial-square alignment with upper-half base-`p` digit
bounds at all primes `p > k` dividing the block `n - i`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro h1 h2 h3 k hk hodd
  obtain ⟨n, hkn, hdvd, hdig⟩ := h3 k hk hodd
  refine ⟨n, hkn, hdvd, fun p hp hkp i hik hpdvd => ?_⟩
  calc padicValNat p (n - i)
      ≤ ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card :=
        hdig p hp hkp i hik hpdvd
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        h2 p n hp
    _ = ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        h1 p n hp

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3
