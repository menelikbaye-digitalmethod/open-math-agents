import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2

/-!
# Rational abundancy `16 / 9` bound and integer simple-prime subcriticality for Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3` into three steps:
- `H1`: `3 ≤ n.factorization 2`, exact rational abundancy factorization over `2`, `R`, `S`, and
  lower bound `(16 / 9 : ℚ)` on the odd abundancy product.
- `H2`: strict upper bounds `< 2` on the odd abundancy product and on `∏_{p ∈ S} (1 + p⁻¹)`,
  plus integer subcriticality `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`.
- `H3`: target bound carrying the `16 / 9` lower bound, `< 2` upper bound, and integer subcriticality.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2

/-- `3 ≤ a`, rational abundancy splitting over `2`, `R`, `S`, and `16 / 9` lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 ∧
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))

/-- Strict upper bounds `< 2` on the odd and simple-prime abundancy products and integer
subcriticality `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

/-- Target bound carrying `16 / 9 ≤ prod_R * prod_S < 2` and `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (∀ q ∈ R, 2 ≤ n.factorization q) →
    (∏ q ∈ R, q) ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) →
    (∀ q ∈ R, q ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∀ p ∈ S, p ≤ (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro h4 ha3 hRcnt he2 hrad hq2 hSbd
  obtain ⟨ha3', hrat', h16⟩ := h1 n hn h4
  obtain ⟨hlt2, _, hsubcrit⟩ := h2 n hn ha3' hrat'
  exact hB n hn h4 ha3 hRcnt he2 hrad hq2 hSbd h16 hlt2 hsubcrit

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2
