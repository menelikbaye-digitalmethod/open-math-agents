import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R4 of step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3

/-!
# Digit-Sum Drop and Legendre Quotient-Jump Extraction for `R2.H2.R1.H2.R3.H3` (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H3` into three distinct number-theoretic parts:
1. `H1`: Strict base-`p` digit-sum drop `(Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum`
   forces at least one upper-half base-`p` digit `p ≤ 2 * ((n / p ^ r) % p)`.
2. `H2`: Existence of a Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` (`j ≥ 1`)
   forces an upper-half base-`p` digit `p ≤ 2 * ((n / p ^ r) % p)`.
3. `H3`: Remaining core splitting large primes at `p ^ 2 ≤ n` (digit-sum drop) vs `n < p ^ 2`
   (Legendre quotient jump).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4

open Finset

/-- Strict base-`p` digit-sum subadditivity forces an upper-half base-`p` digit of `n`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum →
    ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)

/-- A Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` forces an upper-half digit of `n`. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j) →
    ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)

/-- Remaining core splitting `p ^ 2 ≤ n` (digit-sum drop) and `n < p ^ 2` (Legendre quotient jump). -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ^ 2 ≤ M * (t + 1) - 1 →
          (Nat.digits p (2 * (M * (t + 1) - 1))).sum < 2 * (Nat.digits p (M * (t + 1) - 1)).sum) ∧
        (M * (t + 1) - 1 < p ^ 2 →
          ∃ j : ℕ, 1 ≤ j ∧ 2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 _ _ k
  obtain ⟨B, hB2, hkB, hM⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hsm
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hpi => ?_⟩
  obtain ⟨hdig, hjump⟩ := hG t ht p hp hBp i hik hpi
  by_cases hle : p ^ 2 ≤ M * (t + 1) - 1
  · exact h1 p (M * (t + 1) - 1) hp (hdig hle)
  · exact h2 p (M * (t + 1) - 1) hp (hjump (by omega))

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4
