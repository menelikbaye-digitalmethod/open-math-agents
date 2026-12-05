import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3

/-!
# Split 2-adic balance, repeated-prime mod-4 surplus, and odd-demand divisibility for Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3` into three steps:
- `H1`: `3 ≤ a`, split 2-adic balance over `R` and `S`, and `2 ≤ v_2(1 + q ^ e_q)` on `q % 4 = 3 ∧ Odd e_q`.
- `H2`: refined `R`-class mod-4 weight inequality and odd-demand divisibility over `S`.
- `H3`: uniform relative deficit gap carrying these 2-adic and odd-demand invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3

/-- Split 2-adic valuation balance across `R` and `S` and `2 ≤ v_2` on `3 (mod 4)` odd-exponent `q ∈ R`. -/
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

/-- Uniform relative deficit gap carrying the refined `R`-class mod-4 weight bound and odd-demand divisibility. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
        n.factorization 2 + 1 →
      (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
      w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 c
  obtain ⟨D, hD⟩ := h3 c
  refine ⟨D, fun n hn h4 => ?_⟩
  dsimp only
  intro U hUR hc hord ha3 hcnt hcut hw
  obtain ⟨ha3', hsumRS, hgeR, hgeS, hR3⟩ := h1 n hn h4
  obtain ⟨hRwt, hodd_dem⟩ := h2 n hn ha3' hsumRS hgeR hgeS hR3
  exact hD n hn h4 U hUR hc hord ha3 hcnt hcut hw hRwt hodd_dem

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3
