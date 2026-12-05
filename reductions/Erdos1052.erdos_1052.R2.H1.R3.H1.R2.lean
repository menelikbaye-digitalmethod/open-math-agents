import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-!
# Rational unitary abundancy splitting and odd-square tail pinching for R2.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H1` (bounding `R.card`) via the rational abundancy ratio:
- `H1`: exact rational abundancy factorization over `2 ^ a`, repeated odd primes `R`, and
  simple odd primes `S`.
- `H2`: `3 ≤ v_2(n)`, `∏ q ∈ R, (1 + q ^ (-e_q)) ≤ 4 / 3`, and `(4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + p ^ (-1))`.
- `H3`: uniform bound `R.card ≤ K` given these rational abundancy invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

/-- Exact rational unitary abundancy factorization separating `2`, `R`, and `S`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2

/-- Analytic abundancy pinching: `3 ≤ v_2(n)`, repeated-prime product bounded by `4 / 3`,
and simple-prime product bounded below by `4 / 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    3 ≤ n.factorization 2 ∧
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹)

/-- Uniform bound on `R.card` under rational abundancy factorization and pinching bounds. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    R.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn h4 => ?_⟩
  obtain ⟨_, hrat⟩ := h1 n hn h4
  obtain ⟨ha3, hRle, hSge⟩ := h2 n hn h4 hrat
  exact hK n hn h4 ha3 hrat hRle hSge

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2
