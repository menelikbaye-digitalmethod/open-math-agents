import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-!
# Split repeated-parent children by the exponent parity of their parent

This separates simple primes supplied by an even-exponent repeated component
from those supplied by an odd-exponent repeated component.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1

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
    (∀ p ∈ F, p ∣ D → (∃ q ∈ ({223, 607, 3967} : Finset ℕ), q ∣ 1 + p ^ e p) →
      let T := ({223, 607, 3967} : Finset ℕ).filter (fun q => q ∣ 1 + p ^ e p)
      ∃ s ∈ F, s % 128 ≠ 1 ∧ ¬ s ∣ D ∧ s ∣ 1 + p ^ e p ∧
        (Odd T.card → s % 4 = 3) ∧ 2 * (∏ q ∈ T, q) * s ≤ 1 + p ^ e p) →
    (∀ q ∈ F, Even ((1 + q ^ e q).factorization 2) →
      q % 3 = 1 ∧ q % 4 = 3 ∧ Odd (e q) ∧ ¬ q ∣ D ∧
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ q ∧ r ∣ 1 + q ^ e q ∧ Odd ((1 + q ^ e q).factorization r)) →
    (P.filter (fun p => ∃ q ∈ R, Even (e q) ∧ p ∣ 1 + q ^ e q)).card ≤ B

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
    (∀ p ∈ F, p ∣ D → (∃ q ∈ ({223, 607, 3967} : Finset ℕ), q ∣ 1 + p ^ e p) →
      let T := ({223, 607, 3967} : Finset ℕ).filter (fun q => q ∣ 1 + p ^ e p)
      ∃ s ∈ F, s % 128 ≠ 1 ∧ ¬ s ∣ D ∧ s ∣ 1 + p ^ e p ∧
        (Odd T.card → s % 4 = 3) ∧ 2 * (∏ q ∈ T, q) * s ≤ 1 + p ^ e p) →
    (∀ q ∈ F, Even ((1 + q ^ e q).factorization 2) →
      q % 3 = 1 ∧ q % 4 = 3 ∧ Odd (e q) ∧ ¬ q ∣ D ∧
      ∃ r ∈ R, r % 3 = 2 ∧ r ≠ q ∧ r ∣ 1 + q ^ e q ∧ Odd ((1 + q ^ e q).factorization r)) →
    (P.filter (fun p => ∃ q ∈ R, ¬ Even (e q) ∧ p ∣ 1 + q ^ e q)).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨B1 + B2, ?_⟩
  intro F e hF R P hR hprod M U t a D ht hbal hfermat hforced hparity hdetect hEven
  let Q : ℕ → Prop := fun p => ∃ q ∈ R, p ∣ 1 + q ^ e q
  have hsub : P.filter Q ⊆
      (P.filter (fun p => ∃ q ∈ R, Even (e q) ∧ p ∣ 1 + q ^ e q)) ∪
        (P.filter (fun p => ∃ q ∈ R, ¬ Even (e q) ∧ p ∣ 1 + q ^ e q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    obtain ⟨hpP, q, hqR, hpq⟩ := hp
    by_cases he : Even (e q)
    · exact Or.inl ⟨hpP, q, hqR, he, hpq⟩
    · exact Or.inr ⟨hpP, q, hqR, he, hpq⟩
  have hb1 := h1 F e hF hR hprod ht hbal hfermat hforced hparity hdetect hEven
  have hb2 := h2 F e hF hR hprod ht hbal hfermat hforced hparity hdetect hEven
  change (P.filter (fun p => ∃ q ∈ R, Even (e q) ∧ p ∣ 1 + q ^ e q)).card ≤ B1 at hb1
  change (P.filter (fun p => ∃ q ∈ R, ¬ Even (e q) ∧ p ∣ 1 + q ^ e q)).card ≤ B2 at hb2
  calc
    (P.filter Q).card ≤
        (P.filter (fun p => ∃ q ∈ R, Even (e q) ∧ p ∣ 1 + q ^ e q)).card +
          (P.filter (fun p => ∃ q ∈ R, ¬ Even (e q) ∧ p ∣ 1 + q ^ e q)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ B1 + B2 := Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
