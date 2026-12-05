import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Rational abundancy extraction at 2 and 3 and power-of-two exponent structure for R1.H2.R1.H2.R3.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1` (Fermat-power branch) into three steps:
- `H1`: exact rational abundancy factorization isolating `2 ^ a` and `3 ^ 1`, yielding
  `(24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ (-e_p))` (since `4 ≤ a`).
- `H2`: from `4 ≤ a`, `4 ∣ a`, and `ordCompl[2] a = 1`, we have `a = 2 ^ a.factorization 2`
  with `2 ≤ a.factorization 2`, and `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₁` carrying these rational and Fermat-number invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3

/-- Rational abundancy splitting extracting `2 ^ a` and `3 ^ 1`, forcing `24 / 17` lower bound
on the remaining odd abundancy product. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Power-of-two exponent identity `a = 2 ^ a.factorization 2` (`2 ≤ a.factorization 2`) and
embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 →
    padicValNat 2 n = 2 ^ (padicValNat 2 n).factorization 2 ∧
    2 ≤ (padicValNat 2 n).factorization 2 ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2

/-- Uniform bound on `padicValNat 2 n` in the Fermat-power branch with the `24 / 17` abundancy
bound, explicit power-of-two form `a = 2 ^ s`, and Fermat prime support embedding. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n = 2 ^ (padicValNat 2 n).factorization 2 →
    2 ≤ (padicValNat 2 n).factorization 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h3
  refine ⟨A₁, fun n hn hnsq S hS hS128 hSprod ha4 h4a hord h3 hz => ?_⟩
  obtain ⟨_, h24⟩ := h1 n hn ha4 h3
  obtain ⟨hpow, hs2, hsub⟩ := h2 n hn ha4 h4a hord
  exact hA₁ n hn hnsq S hS hS128 hSprod ha4 h4a hord h3 hz h24 hpow hs2 hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3
