import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# Mod-4 Parity Valuation Law, Subbarao-Warren Surplus Inequality, and Cross-Divisibility Decomposition

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H2` via mod-4 2-adic valuation structure and cross-divisibility:
- `H1`: Mod-4 parity classification of `v_2(1 + p^e)` for odd primes `p`.
- `H2`: Subbarao-Warren `p ≡ 3 (mod 4)` simple-prime surplus inequality `(P3).card + P.card + S.card ≤ v_2(n) + 1`.
- `H3`: Cross-divisibility for every odd prime power of a unitary perfect number.
- `H4`: Exponent bound strengthened with all three invariants on `(n, S, z, e)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 →
    ((Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) ∧
    ((Odd e ∧ p % 4 = 3) → 2 ≤ (1 + p ^ e).factorization 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S)
    (P.filter (fun p => p % 4 = 3)).card + P.card + S.card ≤ n.factorization 2 + 1

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
      1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)

def H4 : Prop :=
  ∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2 ^ a + 1) * (z ^ e + 1);
    (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q ^ 2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    ((Even e ∨ z % 4 = 1) → (1 + z ^ e).factorization 2 = 1) ∧
    ((Odd e ∧ z % 4 = 3) → 2 ≤ (1 + z ^ e).factorization 2) ∧
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S)).filter (fun p => p % 4 = 3)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S)).card + S.card ≤ n.factorization 2 + 1 ∧
    z ^ e ∣ ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) ∧
    1 + z ^ e ∣ 2 * (n / z ^ e)) → min a e ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H2 := by
  intro h1 h2 h3 h4 K z
  obtain ⟨M, hM⟩ := h4 K z
  refine ⟨M, fun a e hw ⟨n, hn, hnsq, S, hS, hnadm, hSK, hz, ha, he⟩ => ?_⟩
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
  have hmod := h1 z e hzp hz2
  have hsurp := h2 n hn S hS
  have hzm : z ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hn.2.ne'⟩⟩
  obtain ⟨hc1, hc2⟩ := h3 n hn z hzm
  rw [he] at hc1 hc2
  exact hM a e hw ⟨n, hn, hnsq, S, hS, hnadm, hSK, hz, ha, he, hmod.1, hmod.2, hsurp, hc1, hc2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3
