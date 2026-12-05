import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

/-!
# Exact 2-adic valuation balance and forced Mersenne-like prime 3 for R1.H2.R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1` into three steps:
- `H1`: `4 ≤ padicValNat 2 n` and exact 2-adic balance
  `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`.
- `H2`: from `3 ∣ n` and `∀ z ∈ S, 128 ≤ z`, we have `n.factorization 3 = 1`,
  `3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)`,
  and `(1 + 3 ^ n.factorization 3).factorization 2 = 2`.
- `H3`: uniform bound on Mersenne-like simple odd primes carrying these 2-adic invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2

/-- `4 ≤ a` and exact 2-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →
    4 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Simplicity of `3`, membership of `3` in the Mersenne-like filter, and `v_2(1 + 3 ^ e_3) = 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 3 ∣ n →
    n.factorization 3 = 1 ∧
    3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2) ∧
    (1 + 3 ^ n.factorization 3).factorization 2 = 2

/-- Uniform bound on Mersenne-like simple odd primes equipped with exact 2-adic balance and
the distinguished Mersenne-like prime `3`. -/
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
    3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn hnsq S hS hS128 hSprod h4a h3n hN => ?_⟩
  obtain ⟨ha4, hsum2, _⟩ := h1 n hn h4a
  obtain ⟨hf3, h3mem, _⟩ := h2 n hn S hS (fun z hz => (hS128 z hz).1) h3n
  exact hK n hn hnsq S hS hS128 hSprod h4a h3n hN ha4 hf3 hsum2 h3mem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2
