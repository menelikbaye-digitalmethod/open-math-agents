import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

/-!
# Split 2-adic balance, repeated-prime mod-4 surplus, and odd-demand divisibility for Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3` into three steps:
- `H1`: `3 ≤ a`, exact split 2-adic balance `a + 1 = ∑_{q ∈ R} v_2(1 + q ^ e_q) + ∑_{p ∈ S} v_2(1 + p)`,
  and `2 ≤ v_2(1 + q ^ e_q)` for every `q ∈ R` with `q % 4 = 3 ∧ Odd (n.factorization q)`.
- `H2`: refined `R`-class mod-4 weight inequality
  `(R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤ a + 1`
  and odd-demand divisibility `(∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ e_q) * (∏ p ∈ S, p)`.
- `H3`: target bound carrying the refined `R`-class mod-4 weight inequality and odd-demand divisibility.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3

/-- Split 2-adic valuation balance across `R` and `S` and `2 ≤ v_2(1 + q ^ e_q)` for `q ∈ R`
with `q % 4 = 3 ∧ Odd (n.factorization q)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) ∧
    (∀ p ∈ S, 1 ≤ (1 + p).factorization 2) ∧
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2)

/-- Refined `R`-class mod-4 weight inequality and odd-demand divisibility of simple prime shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) →
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (∀ p ∈ S, 1 ≤ (1 + p).factorization 2) →
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 ∧
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)

/-- Target bound carrying the refined `R`-class mod-4 weight bound and odd-demand divisibility. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    4 ≤ S.card →
    Odd c →
    S ⊆ Finset.Icc 3 u →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S) →
    (∏ q ∈ R, q) ^ 2 ≤ c →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H3 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro h4 hodd hSsub huniq hrad hRle hrat43
  obtain ⟨ha3', hsumRS, hgeR, hgeS, hR3⟩ := h1 n hn h4
  obtain ⟨hRwt, hodd_dem⟩ := h2 n hn ha3' hsumRS hgeR hgeS hR3
  exact hB n hn h4 hodd hSsub huniq hrad hRle hrat43 hRwt hodd_dem

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3
