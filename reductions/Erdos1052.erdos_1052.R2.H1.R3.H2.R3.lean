import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-!
# Two-adic omitted-support cap and cutoff tail bound reduction for R2.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2` by isolating:
- `H1`: two-adic support cardinality constraint `(R \ U).card + U.card + 3 ≤ v_2(n)`,
  `3 ≤ v_2(n)`, and prime-power structure `q.Prime ∧ 3 ≤ q ∧ 2 ≤ v_q(n)` for every `q ∈ R \ U`.
- `H2`: quantitative tail inequality via `omitted_product`: whenever every omitted component
  `q ∈ R \ U` satisfies `Y ^ 2 ≤ q ^ e_q` (`3 ≤ Y`), the omitted product is at most
  `1 + 3 / (2 * Y - 3)` and `2 ≤ w * (1 + 3 / (2 * Y - 3))`.
- `H3`: uniform relative gap `w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2` given these two-adic and
  cutoff-tail constraints.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3

/-- Two-adic cardinality bound `(R \ U).card + U.card + 3 ≤ v_2(n)` and prime-power structure
on the omitted set `R \ U`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R →
      3 ≤ n.factorization 2 ∧
      (R \ U).card + U.card + 3 ≤ n.factorization 2 ∧
      ∀ q ∈ R \ U, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q

/-- Quantitative omitted-product cutoff bound: if all omitted components exceed `Y ^ 2` (`3 ≤ Y`),
then `∏_{R \ U} (1 + 1 / q ^ e_q) ≤ 1 + 3 / (2 * Y - 3)` and `2 ≤ w * (1 + 3 / (2 * Y - 3))`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R →
      (∀ q ∈ R \ U, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q) →
      ∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q)) ≤ 1 + 3 / (2 * (Y : ℚ) - 3) ∧
      (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))

/-- Uniform relative deficit gap under the two-adic omitted-support cap and cutoff tail bound. -/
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
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 := by
  intro h1 h2 h3 c
  obtain ⟨D, hD⟩ := h3 c
  refine ⟨D, fun n hn h4 => ?_⟩
  dsimp only
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro U hUR hc hord hw
  obtain ⟨ha3, hcnt, hqpr⟩ := h1 n hn h4 U hUR
  have hcut : ∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
      (2 : ℚ) ≤ (∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        (1 + 3 / (2 * (Y : ℚ) - 3)) :=
    fun Y hY hge => (h2 n hn h4 U hUR hqpr Y hY hge).2
  exact hD n hn h4 U hUR hc hord ha3 hcnt hcut hw

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
