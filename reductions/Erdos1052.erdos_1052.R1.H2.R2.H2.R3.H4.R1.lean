import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4
-- Credit: @tsik2011-dev

/-!
# Split of `a % 4 = 2`, `5 ∣ n` non-squarefree regime by `25 ∣ n` vs `v_5(n) = 1`

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H4` into four steps:
- `H1`: non-squarefreeness of `n / 2 ^ a` and `¬ 2 ≤ v_5(n)` forces `v_5(n) = 1` and an odd prime
  `r ≠ 5` with `r ^ 2 ∣ n`.
- `H2`: when `a % 4 = 2` and `2 ≤ v_5(n)`, `(1 + 2^(-a)) * (1 + 5^(-v_5(n))) ≤ 13 / 10` sharpens
  the remaining odd abundancy lower bound from `4 / 3` to `20 / 13`.
- `H3`: `25 ∣ n` (`2 ≤ n.factorization 5`) branch carrying the sharpened `20 / 13` bound.
- `H4`: `n.factorization 5 = 1` branch carrying the explicit squared odd prime witness `r ≠ 5`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1

open scoped BigOperators

/-- Extraction of `n.factorization 5 = 1` and an odd prime `r ≠ 5` with `r ^ 2 ∣ n` when
`n / 2 ^ a` is not squarefree and `¬ 2 ≤ n.factorization 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    5 ∣ n → ¬ 2 ≤ n.factorization 5 →
    n.factorization 5 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n

/-- Sharpened remaining odd abundancy lower bound `20 / 13` when `a % 4 = 2` and `25 ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, padicValNat 2 n % 4 = 2 → 2 ≤ n.factorization 5 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Subcase `25 ∣ n` (`2 ≤ n.factorization 5`) with sharpened `20 / 13` odd abundancy bound. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

/-- Subcase `n.factorization 5 = 1` with an explicit odd prime `r ≠ 5` satisfying `r ^ 2 ∣ n`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 4 = 2 → n.factorization 5 = 1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H4 := by
  intro h1 h2 ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A3 A4, fun n hn hnsq hmod h5n hq4 hrat hsub hcard h43 => ?_⟩
  by_cases he5 : 2 ≤ n.factorization 5
  · exact (h3 n hn hnsq hmod h5n he5 hq4 hrat hsub hcard (h2 n hmod he5 hrat)).trans (le_max_left _ _)
  · obtain ⟨h5eq, hexr⟩ := h1 n hn hnsq h5n he5
    exact (h4 n hn hmod h5eq hexr hq4 hrat hsub hcard h43).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1
