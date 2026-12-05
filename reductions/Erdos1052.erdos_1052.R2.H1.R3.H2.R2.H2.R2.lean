import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2

/-!
# Rational abundancy `16 / 9` bound and integer simple-prime subcriticality for R2.H1.R3.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2` into three steps:
- `H1`: `3 ≤ a`, rational abundancy factorization over `2`, `R`, `P`, and `16 / 9` lower bound.
- `H2`: strict upper bounds `< 2` and integer subcriticality `∏ p ∈ P, (1 + p) < 2 * ∏ p ∈ P, p`.
- `H3`: omitted-prime reachability bound carrying `16 / 9 ≤ prod_R * prod_P < 2` and subcriticality.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2

/-- `3 ≤ a`, rational abundancy splitting over `2`, `R`, `P`, and `16 / 9` lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card →
    3 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) = 2 ∧
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹))

/-- Strict upper bounds `< 2` and integer simple-prime subcriticality `∏ p ∈ P, (1 + p) < 2 * ∏ p ∈ P, p`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ P, (1 + p) < 2 * ∏ p ∈ P, p

/-- Omitted-prime reachability bound carrying `16 / 9 ≤ prod_R * prod_P < 2` and integer subcriticality. -/
def H3 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A →
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ P, (1 + p) < 2 * ∏ p ∈ P, p →
      (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
        (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 c A
  obtain ⟨B, hB⟩ := h3 c A
  refine ⟨B, fun n hn => ?_⟩
  dsimp only
  intro h4 U hUR hc hord hne hcut hdyad
  obtain ⟨ha3, hrat, h16⟩ := h1 n hn h4
  obtain ⟨hlt2, _, hsubcrit⟩ := h2 n hn ha3 hrat
  exact hB n hn h4 U hUR hc hord hne hcut hdyad h16 hlt2 hsubcrit

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2
