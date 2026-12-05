import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2

/-!
# Split 2-adic balance, repeated-prime mod-4 surplus, and odd-demand divisibility for R2.H1.R3.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2` into three steps:
- `H1`: `3 ≤ a`, split 2-adic balance over `R` and `P`, and `2 ≤ v_2(1 + q ^ e_q)` on `q % 4 = 3 ∧ Odd e_q`.
- `H2`: refined `R`-class mod-4 weight inequality and odd-demand divisibility over `P`.
- `H3`: omitted-prime reachability bound carrying these 2-adic and odd-demand invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3

/-- Split 2-adic valuation balance across `R` and `P` and `2 ≤ v_2` on `3 (mod 4)` odd-exponent `q ∈ R`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card →
    3 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) ∧
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) ∧
    (∀ p ∈ P, 1 ≤ (1 + p).factorization 2) ∧
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2)

/-- Refined `R`-class mod-4 weight inequality and odd-demand divisibility of simple prime shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    3 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) →
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (∀ p ∈ P, 1 ≤ (1 + p).factorization 2) →
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + P.card ≤
      n.factorization 2 + 1 ∧
    (∏ p ∈ P, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ P, p)

/-- Omitted-prime reachability bound carrying the refined `R`-class mod-4 weight bound and odd-demand divisibility. -/
def H3 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A →
      (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + P.card ≤
        n.factorization 2 + 1 →
      (∏ p ∈ P, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ P, p) →
      (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
        (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 c A
  obtain ⟨B, hB⟩ := h3 c A
  refine ⟨B, fun n hn => ?_⟩
  dsimp only
  intro h4 U hUR hc hord hne hcut hdyad
  obtain ⟨ha3, hsumRP, hgeR, hgeP, hR3⟩ := h1 n hn h4
  obtain ⟨hRwt, hodd_dem⟩ := h2 n hn ha3 hsumRP hgeR hgeP hR3
  exact hB n hn h4 U hUR hc hord hne hcut hdyad hRwt hodd_dem

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3
