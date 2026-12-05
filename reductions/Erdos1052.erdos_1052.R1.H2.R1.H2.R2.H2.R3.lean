import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

/-!
# Exact 2-adic balance, exclusion of `3`, and rational abundancy bound for R1.H2.R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2` into three steps:
- `H1`: `4 ≤ padicValNat 2 n`, `n.factorization 3 = 1`, exact 2-adic valuation balance over
  `n.primeFactors.erase 2`, and `3` does not lie in the non-Mersenne filter.
- `H2`: rational abundancy lower bound `(24 / 17 : ℚ)` on `(n.primeFactors.erase 2).erase 3`,
  `S.Nonempty`, and `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`.
- `H3`: uniform bound on non-Mersenne simple odd primes carrying these 2-adic and rational invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3

/-- `4 ≤ a`, `n.factorization 3 = 1`, exact 2-adic sum identity, and `3` excluded from the
non-Mersenne filter. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n → 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → (∀ z ∈ S, 128 ≤ z) →
    4 ≤ padicValNat 2 n ∧ n.factorization 3 = 1 ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    3 ∉ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)

/-- Rational abundancy lower bound `24 / 17` after extracting `2 ^ a` and `3 ^ 1`, `S.Nonempty`,
and `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
    S.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2

/-- Uniform bound on non-Mersenne simple odd primes equipped with exact 2-adic balance,
`3 ∉ O`, the `24 / 17` abundancy bound, `S.Nonempty`, and Fermat prime embedding. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∉ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn hnsq S hS hS128 hSprod h4a h3n hN => ?_⟩
  obtain ⟨ha4, hf3, hsum2, h3notO⟩ := h1 n hn h4a h3n S hS (fun z hz => (hS128 z hz).1)
  obtain ⟨h24, hSne, hsub⟩ := h2 n hn hnsq ha4 hf3 S hS
  exact hK n hn hnsq S hS hS128 hSprod h4a h3n hN ha4 hf3 hsum2 h3notO h24 hSne hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3
