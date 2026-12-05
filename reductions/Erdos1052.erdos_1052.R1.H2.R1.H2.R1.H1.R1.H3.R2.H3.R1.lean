import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-! Splits the uniform-bound problem into two exponent ranges and a separate finite-prime graph obstruction. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

-- Other 2-adic layers: t = 4, t = 6, or t ≥ 8.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n)) →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 16 ∣ n ∧
      (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n)) →
    padicValNat 2 n % 42656 ≠ 21328 → padicValNat 2 n % 38272 ≠ 19136 →
    padicValNat 2 n % 26880 ≠ 13440 →
    padicValNat 2 n % 256 ≠ 128 → padicValNat 2 n ≤ A

-- Rich repeated kernel at the t = 7 layer.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n)) →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 16 ∣ n ∧
      (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n)) →
    padicValNat 2 n % 42656 ≠ 21328 → padicValNat 2 n % 38272 ≠ 19136 →
    padicValNat 2 n % 26880 ≠ 13440 →
    padicValNat 2 n % 256 = 128 → 3 ≤ S.card → padicValNat 2 n ≤ A

-- Normalization: transfer the remaining unitary-perfect branch to a finite simple successor graph.
-- The transfer can use the independent exclusion of 3967-absent by the small-kernel gap.
def H3 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    128 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    S.card = 2 → 59649589127497217 ^ 16 ∣ n →
    (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n) →
    ∃ R : ℕ, (R = 5704689200685129054721 ∨ R = 407477800048937789623) ∧ ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ p ≠ 59649589127497217 ∧ p ≠ R) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 ∨ q = 59649589127497217 ∨ q = R) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) ∧
    (((536977087 / 536870912 : ℚ) / ((1 + 1 / (2 : ℚ)^128) *
      (1 + 1 / (59649589127497217 : ℚ)^2) * (1 + 1 / (R : ℚ)^2))) ≤ (∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ))) ∧
    ((∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ)) ≤ 536977087 / 536870912)

-- Abstract packing obstruction: no unitary-perfect number, exponent or valuations in this leaf.
def H4 : Prop := ∀ R : ℕ, (R = 5704689200685129054721 ∨ R = 407477800048937789623) → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ p ≠ 59649589127497217 ∧ p ≠ R) →
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 ∨ q = 59649589127497217 ∨ q = R) →
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) →
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) →
    ((536977087 / 536870912 : ℚ) / ((1 + 1 / (2 : ℚ)^128) *
      (1 + 1 / (59649589127497217 : ℚ)^2) * (1 + 1 / (R : ℚ)^2))) ≤ (∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ)) →
    (∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ)) ≤ 536977087 / 536870912 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ hTransfer hPacking
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h607 hcard
    h64 h128 h42656 h38272 h26880
  by_cases h7eq : padicValNat 2 n % 256 = 128
  · by_cases hlarge : 3 ≤ S.card
    · exact le_trans (hB n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
        h607 hcard h64 h128 h42656 h38272 h26880 h7eq hlarge) (le_max_right _ _)
    · have htwo : S.card = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlarge)) hcard
      have hlo : 128 ≤ padicValNat 2 n := by
        have hp := Nat.mod_le (padicValNat 2 n) 256
        omega
      obtain ⟨hQ,hRtot⟩ := h128 h7eq
      obtain ⟨R,hR,P,hV,hT,hJ,hK,hL,hU⟩ :=
        hTransfer n hn S hS hsize hprod hlo h16 h3 h5 h7 h19 h31 h607 hsmall htwo hQ hRtot
      exact False.elim (hPacking R hR P hV hT hJ hK hL hU)
  · exact le_trans (hA n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall
      h607 hcard h64 h128 h42656 h38272 h26880 h7eq) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1
