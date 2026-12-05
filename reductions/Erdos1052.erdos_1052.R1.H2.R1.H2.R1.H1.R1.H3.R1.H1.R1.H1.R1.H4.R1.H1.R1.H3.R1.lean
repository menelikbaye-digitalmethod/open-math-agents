import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-!
# Split branch degree by the parity of the dyadic part of q + 1

The even-valuation class is the branch where the extra repeated prime `r` is
forced. The odd-valuation class is the remaining bypass.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1

def H1 : Prop := ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ F, p.Prime ∧ 2100 ≤ p ∧ p ≠ 3967 ∧ 0 < e p ∧
      (e p = 1 → 5057 ≤ p) ∧ (p % 3 = 2 → Even (e p))) →
    let R := F.filter (fun p => 2 ≤ e p)
    let P := F.filter (fun p => e p = 1)
    (∀ z ∈ R, R.card + 3 ≤ z) →
    (∏ z ∈ R, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (R.card : ℚ)))) ≤ 2101 / 2097 →
    let M := ∏ p ∈ F, p ^ e p
    let U := ∏ p ∈ F, (1 + p ^ e p)
    let t := U.factorization 2
    let a := 29 + t
    let D := 2 ^ a + 1
    t % 256 = 99 → 536977087 * M = 2 ^ 29 * U + U / 2 ^ t →
    (∃ z ∈ R, z % 3 = 2 ∧ z % 512 = 1 ∧ z ∣ Nat.fermatNumber 7 ∧ z ∣ D) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ), ∃ p ∈ F, Odd (e p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ e p) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1 + p ^ e p).factorization 2))).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → 2 * p ≤ q + 1 ∧
      (q % 4 = 3 → 8 * p ≤ q + 1) ∧ (q % 8 = 3 → 20 * p ≤ q + 1)) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → Even ((q + 1).factorization 2) →
      let v := (q + 1).factorization 2
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ p ∧ r ∣ q + 1 ∧ Odd ((ordCompl[2] (q + 1)).factorization r) ∧
        2 ^ v * p * r ≤ q + 1 ∧ (2100 * 2 ^ v) * p ≤ q + 1) →
    ∀ q ∈ P, Even ((q + 1).factorization 2) →
      (P.filter (fun p => p ∣ q + 1)).card ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ F, p.Prime ∧ 2100 ≤ p ∧ p ≠ 3967 ∧ 0 < e p ∧
      (e p = 1 → 5057 ≤ p) ∧ (p % 3 = 2 → Even (e p))) →
    let R := F.filter (fun p => 2 ≤ e p)
    let P := F.filter (fun p => e p = 1)
    (∀ z ∈ R, R.card + 3 ≤ z) →
    (∏ z ∈ R, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (R.card : ℚ)))) ≤ 2101 / 2097 →
    let M := ∏ p ∈ F, p ^ e p
    let U := ∏ p ∈ F, (1 + p ^ e p)
    let t := U.factorization 2
    let a := 29 + t
    let D := 2 ^ a + 1
    t % 256 = 99 → 536977087 * M = 2 ^ 29 * U + U / 2 ^ t →
    (∃ z ∈ R, z % 3 = 2 ∧ z % 512 = 1 ∧ z ∣ Nat.fermatNumber 7 ∧ z ∣ D) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ), ∃ p ∈ F, Odd (e p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ e p) →
    (Even F.card ∧ Odd (F.filter (fun p => Even ((1 + p ^ e p).factorization 2))).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → 2 * p ≤ q + 1 ∧
      (q % 4 = 3 → 8 * p ≤ q + 1) ∧ (q % 8 = 3 → 20 * p ≤ q + 1)) →
    (∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → Even ((q + 1).factorization 2) →
      let v := (q + 1).factorization 2
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ p ∧ r ∣ q + 1 ∧ Odd ((ordCompl[2] (q + 1)).factorization r) ∧
        2 ^ v * p * r ≤ q + 1 ∧ (2100 * 2 ^ v) * p ≤ q + 1) →
    ∀ q ∈ P, ¬ Even ((q + 1).factorization 2) →
      (P.filter (fun p => p ∣ q + 1)).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, ?_⟩
  intro F e hF R P hR hprod M U t a D ht hbal hfermat hforced hparity hsmall hextra q hqP
  have hb1 := h1 F e hF hR hprod ht hbal hfermat hforced hparity hsmall hextra q hqP
  have hb2 := h2 F e hF hR hprod ht hbal hfermat hforced hparity hsmall hextra q hqP
  by_cases hq : Even ((q + 1).factorization 2)
  · exact (hb1 hq).trans (le_max_left B1 B2)
  · exact (hb2 hq).trans (le_max_right B1 B2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
