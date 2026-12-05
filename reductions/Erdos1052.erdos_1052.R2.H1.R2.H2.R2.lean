import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

/-!
# Rational unitary abundancy splitting and odd-square tail pinching reduction

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H2` via the rational unitary abundancy ratio `σ*(n) / n = 2`:
- `H1`: exact rational abundancy factorization separating `2 ^ a`, the repeated odd primes `R`,
  and the simple odd primes `S`, together with `1 ≤ a`.
- `H2`: two-adic lower bound `3 ≤ a`, telescoping odd-square tail upper bound
  `∏ q ∈ R, (1 + q ^ (-e_q)) ≤ 4 / 3`, and complementary simple-prime lower bound
  `4 / 3 ≤ ∏ p ∈ S, (1 + p ^ (-1))`.
- `H3`: uniform bound on repeated odd prime exponents under the rational abundancy identity
  and pinching bounds.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2

/-- Exact rational unitary abundancy factorization over `2`, repeated odd primes `R`, and
simple odd primes `S`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2

/-- Analytic abundancy pinching: `3 ≤ v_2(n)`, repeated odd prime product bounded by `4 / 3`,
and simple odd prime product bounded below by `4 / 3`. -/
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

/-- Uniform bound on repeated odd prime exponents under the rational abundancy equation
and pinching inequalities. -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    ∀ p ∈ R, n.factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨E, hE⟩ := h3
  refine ⟨E, fun n hn h4 p hp => ?_⟩
  obtain ⟨_, hrat⟩ := h1 n hn h4
  obtain ⟨ha3, hRle, hSge⟩ := h2 n hn h4 hrat
  exact hE n hn h4 ha3 hrat hRle hSge p hp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2
