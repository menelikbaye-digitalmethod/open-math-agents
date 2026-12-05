import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3

/-!
# Exact 2-adic balance and seed-prime embedding into simple primes for R1.H2.R1.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2` (seed-decoupled non-admissible branch) into:
- `H1`: `1 ≤ padicValNat 2 n` and exact 2-adic valuation balance over `n.primeFactors.erase 2`.
- `H2`: `S.Nonempty`, `(2 ^ a + 1).primeFactors ⊆ P`, and `((2 ^ a + 1).primeFactors).card + S.card ≤ a + 1`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these 2-adic and disjoint-support invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

/-- `1 ≤ a` and exact 2-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Nonemptiness of `S`, embedding of `(2 ^ a + 1).primeFactors` into simple odd primes `P`,
and disjoint prime-count bound `((2 ^ a + 1).primeFactors).card + S.card ≤ a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    S.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1

/-- Uniform bound on `padicValNat 2 n` in the seed-decoupled branch equipped with exact 2-adic
balance, `S.Nonempty`, `(2 ^ a + 1).primeFactors ⊆ P`, and disjoint prime count `≤ a + 1`. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd => ?_⟩
  obtain ⟨ha1, hsum2, hge1⟩ := h1 n hn
  obtain ⟨hSne, hsubP, hcnt⟩ := h2 n hn hnsq ha1 S hS hsimp hsum2 hge1
  exact hA₂ n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2
