import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R3 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1

/-!
# Legendre-Carry Equivalence and Upper-Half Digit Reduction for Even `k` (`R3`)

Reduces `OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1` into three distinct components:
1. `H1`: Exact identity equating the Legendre quotient-jump sum
   `∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))` with the Kummer
   carry-count cardinality `((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card`.
2. `H2`: Base-`p` upper-half digit-to-carry injection for `1 ≤ n`.
3. `H3`: Remaining even-`k` core on `((k + 1)!) ^ 2 ∣ n + 1` expressed via upper-half base-`p` digits.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3

open Finset

/-- Exact equality between the Legendre quotient-jump sum and the Kummer carry count. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Upper-half base-`p` digits of `n` inject into Kummer carries of `n + n`. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 1 ≤ n →
    ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Remaining even-`k` (`6 ≤ k`) core in upper-half base-`p` digit count form. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 h3 k hk6 heven
  obtain ⟨n, hkn, hdiv, hdig⟩ := h3 k hk6 heven
  refine ⟨n, hkn, hdiv, fun p hp hkp i hik hpi => ?_⟩
  rw [← h1 p n hp]
  exact (hdig p hp hkp i hik hpi).trans (h2 p n hp (by omega))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R3
