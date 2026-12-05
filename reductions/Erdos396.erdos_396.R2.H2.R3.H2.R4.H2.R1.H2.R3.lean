import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R3 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2

/-!
# Cofactor Carry Lift, Quadratic-Shell Carry, and Digit-Sum Drop for `R2.H2.R3.H2.R4.H2.R1.H2` (`R3`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H2` into four distinct components:
1. `H1`: Cofactor carry shift: every `j ≥ 1` carry of `q` shifts up to a `j + 1 ≥ 2` carry of `p * q + i`
   for any `i < p`.
2. `H2`: Quadratic-shell automatic `j = 2` carry: when `2 * i < p`, `p ∣ m`, `m < p ^ 2`, and
   `p * (p + 1) ≤ 2 * m`, we have `p ^ 2 ≤ 2 * ((m + i) % p ^ 2)`.
3. `H3`: Strict base-`p` digit-sum drop for `q` guarantees a `j ≥ 1` carry `p ^ j ≤ 2 * (q % p ^ j)`.
4. `H4`: Remaining core separating `n - i < p ^ 2` (quadratic shell) and `p ^ 2 ≤ n - i` (cofactor
   digit-sum drop).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3

open Finset

/-- Shifting a cofactor carry `j ≥ 1` of `q` to a higher-scale carry `j + 1 ≥ 2` of `p * q + i`. -/
def H1 : Prop :=
  ∀ p q i j : ℕ, p.Prime → i < p → 1 ≤ j → p ^ j ≤ 2 * (q % p ^ j) →
    2 ≤ j + 1 ∧ p ^ (j + 1) ≤ 2 * ((p * q + i) % p ^ (j + 1))

/-- Automatic `j ≥ 2` carry on the quadratic shell `m < p ^ 2` with `p * (p + 1) ≤ 2 * m`. -/
def H2 : Prop :=
  ∀ p m i : ℕ, p.Prime → 2 * i < p → p ∣ m → m < p ^ 2 → p * (p + 1) ≤ 2 * m →
    ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((m + i) % p ^ j)

/-- A strict base-`p` digit-sum drop for `q` yields a Kummer carry at some `j ≥ 1`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → (Nat.digits p (2 * q)).sum < 2 * (Nat.digits p q).sum →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

/-- Remaining core splitting quadratic-shell primes `n - i < p ^ 2` from deeper primes `p ^ 2 ≤ n - i`. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (M * (t + 1) - 1 - i < p ^ 2 → p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i)) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i →
          (Nat.digits p (2 * ((M * (t + 1) - 1 - i) / p))).sum <
            2 * (Nat.digits p ((M * (t + 1) - 1 - i) / p)).sum)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hkB, hM⟩ := h4 k
  refine ⟨B, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hsm
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hpi => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hin : i ≤ M * (t + 1) - 1 := by omega
  obtain ⟨hquad, hdeep⟩ := hG t ht p hp hBp i hik hpi
  by_cases hlt : M * (t + 1) - 1 - i < p ^ 2
  · have hc := h2 p (M * (t + 1) - 1 - i) i hp (by omega) hpi hlt (hquad hlt)
    rw [Nat.sub_add_cancel hin] at hc
    exact hc
  · obtain ⟨j, hj1, hjc⟩ := h3 p ((M * (t + 1) - 1 - i) / p) hp (hdeep (by omega))
    have hnq : p * ((M * (t + 1) - 1 - i) / p) + i = M * (t + 1) - 1 := by
      have hmul : p * ((M * (t + 1) - 1 - i) / p) = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hpi
      omega
    have hlift := h1 p ((M * (t + 1) - 1 - i) / p) i j hp (by omega) hj1 hjc
    rw [hnq] at hlift
    exact ⟨j + 1, hlift⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3
