import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R4 of step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3

/-!
# Cofactor Central-Binomial Extraction and Quadratic-Shell Split for `R2.H2.R1.H2.R2.H3` (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2.H3` into three clean number-theoretic parts:
1. `H1`: Prime divisibility of `q.centralBinom` forces an upper-half base-`p` digit of `q`,
   which lifts to an upper-half base-`p` digit of `p * q + i` for any `i < p`.
2. `H2`: Quadratic-shell automatic upper-half digit: for `p ∣ m`, `i < p`, `m < p ^ 2`, and
   `p * (p + 1) ≤ 2 * m`, `(m + i) / p` is already an upper-half base-`p` digit of `m + i`.
3. `H3`: Remaining core separating quadratic-shell primes (`n - i < p ^ 2`) from deeper primes
   (`p ^ 2 ≤ n - i`, handled via `p ∣ ((n - i) / p).centralBinom`).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4

open Finset

/-- Prime divisibility of `q.centralBinom` lifts to an upper-half base-`p` digit of `p * q + i`. -/
def H1 : Prop :=
  ∀ p q i : ℕ, p.Prime → i < p → p ∣ q.centralBinom →
    ∃ r : ℕ, p ≤ 2 * (((p * q + i) / p ^ r) % p)

/-- Quadratic-shell automatic upper-half base-`p` digit of `m + i`. -/
def H2 : Prop :=
  ∀ p m i : ℕ, p.Prime → i < p → p ∣ m → m < p ^ 2 → p * (p + 1) ≤ 2 * m →
    ∃ r : ℕ, p ≤ 2 * (((m + i) / p ^ r) % p)

/-- Remaining core splitting quadratic-shell primes `n - i < p ^ 2` from deeper primes `p ^ 2 ≤ n - i`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (M * (t + 1) - 1 - i < p ^ 2 → p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i)) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i → p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 _ _ k
  obtain ⟨B, hB2, hkB, hM⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hsm
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hpi => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hin : i ≤ M * (t + 1) - 1 := by omega
  obtain ⟨hquad, hdeep⟩ := hG t ht p hp hBp i hik hpi
  by_cases hlt : M * (t + 1) - 1 - i < p ^ 2
  · have hdig := h2 p (M * (t + 1) - 1 - i) i hp (by omega) hpi hlt (hquad hlt)
    rw [Nat.sub_add_cancel hin] at hdig
    exact hdig
  · have hnq : p * ((M * (t + 1) - 1 - i) / p) + i = M * (t + 1) - 1 := by
      have hmul : p * ((M * (t + 1) - 1 - i) / p) = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hpi
      omega
    have hdig := h1 p ((M * (t + 1) - 1 - i) / p) i hp (by omega) (hdeep (by omega))
    rw [hnq] at hdig
    exact hdig

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4
