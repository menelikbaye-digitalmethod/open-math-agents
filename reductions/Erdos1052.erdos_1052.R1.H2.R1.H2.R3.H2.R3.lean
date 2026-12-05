import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Rational abundancy extraction at 2 and 3 and strict Fermat-factor support for R1.H2.R1.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2` (composite odd-cofactor branch) into three steps:
- `H1`: exact rational abundancy factorization isolating `2 ^ a` and `3 ^ 1`, yielding
  `(24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ (-e_p))`.
- `H2`: from `4 ∣ a` and `3 ≤ ordCompl[2] a`, we have `3 * 2 ^ a.factorization 2 ≤ padicValNat 2 n`,
  `2 ≤ a.factorization 2`, and `(2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3

/-- Rational abundancy splitting extracting `2 ^ a` and `3 ^ 1`, forcing `24 / 17` lower bound
on the remaining odd abundancy product. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Strict Fermat-factor prime support embedding into `n.primeFactors.erase 2` and exponent
inequality `3 * 2 ^ a.factorization 2 ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n ∧
    2 ≤ (padicValNat 2 n).factorization 2 ∧
    (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2

/-- Uniform bound on `padicValNat 2 n` in the composite odd-cofactor branch with the `24 / 17`
abundancy bound, `3 * 2 ^ s ≤ a`, and strict Fermat prime support embedding. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n →
    (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hz => ?_⟩
  obtain ⟨_, h24⟩ := h1 n hn ha4 h3
  obtain ⟨h3mul, _, hsub⟩ := h2 n hn ha4 h4a hu3 hferm
  exact hA₂ n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hz h24 h3mul hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3
