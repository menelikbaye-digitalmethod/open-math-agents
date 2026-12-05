import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# 2-Adic Valuation Budget, Shift-Product Square Embedding, and Rational Abundancy Decomposition

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H2` into four mathematical obligations:
- `H1`: Additive 2-adic valuation budget and odd-prime cardinality bound for unitary perfect `n`.
- `H2`: Shift product `w = (2^a + 1)(z^e + 1)` divides `2 * n` and embeds its odd square prime
  factors together with `z` into the repeated-prime core `S`, with `1 ≤ a` and `2 ≤ e`.
- `H3`: Rational unitary abundancy identity `= 2` and repeated-core product bound `≤ 4 / 3`.
- `H4`: Exponent bound strengthened with all three structural invariants on the witness `(n, S)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

def H2 : Prop :=
  ∀ n z a e : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    z ∈ S → n.factorization 2 = a → n.factorization z = e →
    let w : ℕ := (2 ^ a + 1) * (z ^ e + 1)
    1 ≤ a ∧ 2 ≤ e ∧ w ∣ 2 * n ∧
    insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q ^ 2 ∣ w) ⊆ S

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
      (∏ q ∈ S, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3

def H4 : Prop :=
  ∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2 ^ a + 1) * (z ^ e + 1);
    (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q ^ 2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = padicValNat 2 n + 1 ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ a ∧ 2 ≤ e ∧ (2 ^ a + 1) * (z ^ e + 1) ∣ 2 * n ∧
    insert z (((2 ^ a + 1) * (z ^ e + 1)).primeFactors.filter fun q => q ≠ 2 ∧ q ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1)) ⊆ S ∧
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (∏ q ∈ S, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3) → min a e ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H2 := by
  intro h1 h2 h3 h4 K z
  obtain ⟨M, hM⟩ := h4 K z
  refine ⟨M, fun a e hw ⟨n, hn, hnsq, S, hS, hnadm, hSK, hz, ha, he⟩ => ?_⟩
  obtain ⟨hsum, hcard⟩ := h1 n hn
  obtain ⟨ha1, he2, hwdvd, hembed⟩ := h2 n z a e hn S hS hz ha he
  obtain ⟨hab, hcore⟩ := h3 n hn S hS
  exact hM a e hw ⟨n, hn, hnsq, S, hS, hnadm, hSK, hz, ha, he, hsum, hcard, ha1, he2, hwdvd, hembed, hab, hcore⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2
