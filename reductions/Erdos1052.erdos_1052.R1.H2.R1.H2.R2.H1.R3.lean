import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

/-!
# Rational abundancy extraction at 2 and 3 and mod-4 Mersenne filter structure for R1.H2.R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1` into three steps:
- `H1`: `4 ≤ padicValNat 2 n`, `n.factorization 3 = 1`, exact rational abundancy factorization
  isolating `2 ^ a` and `3 ^ 1`, and lower bound `(24 / 17 : ℚ)` on the remaining odd product.
- `H2`: `S.Nonempty`, `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, and every Mersenne-like
  simple odd prime satisfies `2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3`.
- `H3`: uniform bound on Mersenne-like simple odd primes carrying these rational and mod-4 invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3

/-- Rational abundancy splitting extracting `2 ^ a` (`4 ≤ a`) and `3 ^ 1`, forcing `24 / 17`
lower bound on the remaining odd abundancy product. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n → 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → (∀ z ∈ S, 128 ≤ z) →
    4 ≤ padicValNat 2 n ∧ n.factorization 3 = 1 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Nonemptiness of `S`, Fermat-divisor prime embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`,
and 2-adic / mod-4 structure `2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3` for every Mersenne-like prime. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    ∀ p ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2),
      2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3

/-- Uniform bound on Mersenne-like simple odd primes carrying the `24 / 17` abundancy bound,
`S.Nonempty`, Fermat prime embedding, and `p % 4 = 3` weight constraint. -/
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
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2),
      2 ≤ (p + 1).factorization 2 ∧ p % 4 = 3) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn hnsq S hS hS128 hSprod h4a h3n hN => ?_⟩
  obtain ⟨ha4, _, _, h24⟩ := h1 n hn h4a h3n S hS (fun z hz => (hS128 z hz).1)
  obtain ⟨hSne, hsub, hm4⟩ := h2 n hn hnsq ha4 S hS
  exact hK n hn hnsq S hS hS128 hSprod h4a h3n hN h24 hSne hsub hm4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3
