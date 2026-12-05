import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1.R2.H2.R1

Decomposes `Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1.R2.H2` into:
- `H1`: finite-regime elimination for `10 ≤ v_2(n) ≤ 24` via prime-factor cardinality finiteness;
- `H2`: exact 2-adic valuation balance, Fermat-factor odd-part divisibility, and unitary prime closure;
- `H3`: exact rational unitary abundancy identity, self-coprime cross-divisibility, and refined mod-4/mod-8 2-adic prime-counting bound;
- `H4`: residual high-valuation regime `25 ≤ v_2(n)` enriched with all invariants from `H2` and `H3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∃ M₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) → 10 ≤ padicValNat 2 n → padicValNat 2 n ≤ 24 →
    n / 2 ^ padicValNat 2 n ≤ M₁

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) → 10 ≤ padicValNat 2 n →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) → 10 ≤ padicValNat 2 n →
    (∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) ∧
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1)

def H4 : Prop :=
  ∃ M₄ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) → 25 ≤ padicValNat 2 n →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) →
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q) →
    (∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1) →
    n / 2 ^ padicValNat 2 n ≤ M₄

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨M₁, hM₁⟩ := h1
  obtain ⟨M₄, hM₄⟩ := h4
  refine ⟨max M₁ M₄, fun n hn hnsq S hS hsmall h10 => ?_⟩
  by_cases hle : padicValNat 2 n ≤ 24
  · exact (hM₁ n hn hnsq S hS hsmall h10 hle).trans (le_max_left M₁ M₄)
  · have h25 : 25 ≤ padicValNat 2 n := by omega
    obtain ⟨hferm, hbal, hclos⟩ := h2 n hn hnsq S hS hsmall h10
    obtain ⟨habund, hcross, hcard⟩ := h3 n hn hnsq S hS hsmall h10
    exact (hM₄ n hn hnsq S hS hsmall h25 hferm hbal hclos habund hcross hcard).trans (le_max_right M₁ M₄)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1
