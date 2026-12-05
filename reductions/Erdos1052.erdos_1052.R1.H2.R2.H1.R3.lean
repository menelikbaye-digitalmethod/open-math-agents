import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Rational abundancy extraction at 2 and 3, Fermat-type prime support, and tail bound for R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H1` (odd 2-adic exponent branch with `3 ∣ n`) into four steps:
- `H1`: exact rational unitary abundancy splitting isolating both `2 ^ a` and `3 ^ e_3`.
- `H2`: every prime factor of `2 ^ a + 1` lies in `n.primeFactors.erase 2`, bounding
  `(2 ^ a + 1).primeFactors.card ≤ padicValNat 2 n + 1`.
- `H3`: `n.primeFactors.card ≤ padicValNat 2 n + 2`, and whenever `3 ≤ padicValNat 2 n`, the
  remaining odd abundancy product over `(n.primeFactors.erase 2).erase 3` is at least `4 / 3`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these rational abundancy and support invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

/-- Exact rational unitary abundancy splitting extracting `2 ^ a` and `3 ^ e_3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2

/-- Every prime factor of `2 ^ a + 1` lies in `n.primeFactors.erase 2`, capping its distinct
prime factor count at `padicValNat 2 n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1

/-- Total prime-factor count bound `n.primeFactors.card ≤ a + 2` and lower bound `4 / 3` on the
remaining odd abundancy product once `3 ≤ padicValNat 2 n`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 ∧
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))

/-- Uniform bound on `padicValNat 2 n` under rational abundancy splitting at `2, 3`, prime-factor
support of `2 ^ a + 1`, and remaining odd abundancy pinching. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq hodd h3n hq8 => ?_⟩
  have hrat := h1 n hn h3n
  obtain ⟨hsub, _⟩ := h2 n hn
  obtain ⟨hcard, h43⟩ := h3 n hn h3n hrat
  exact hA n hn hnsq hodd h3n hq8 hrat hsub hcard h43

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3
