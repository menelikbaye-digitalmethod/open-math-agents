import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib.Tactic

/-!
Reduce the uniform upper bound on odd prime factors of unitary perfect numbers
with at least four distinct prime factors to the largest odd prime factor and
its unitary divisor supplier. A simple odd prime below the largest odd prime
cannot supply it because adding 1 to a smaller odd prime stays strictly below
the largest odd prime. Hence the largest odd prime must divide either the
binary seed factor 1 + 2^a (excluding residue 7 modulo 8) or 1 + q^e for a
smaller odd prime power with exponent at least 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2

open Finset Nat

/-- Supplier dichotomy for the largest odd prime factor of a unitary perfect
number with at least four distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ p) →
      (2 ≤ n.factorization 2 ∧ p ∣ 1 + 2 ^ n.factorization 2 ∧ p % 8 ≠ 7) ∨
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q < p ∧ 2 ≤ n.factorization q ∧
        2 * p ∣ 1 + q ^ n.factorization q)

/-- Uniform upper bound when the largest odd prime factor divides the binary
seed factor 1 + 2^a and avoids residue 7 modulo 8. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ p) →
      2 ≤ n.factorization 2 → p ∣ 1 + 2 ^ n.factorization 2 → p % 8 ≠ 7 → p ≤ P

/-- Uniform upper bound when the largest odd prime factor is supplied by a
smaller odd prime power of exponent at least 2. -/
def H3 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ p) →
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q < p ∧ 2 ≤ n.factorization q ∧
        2 * p ∣ 1 + q ^ n.factorization q) → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H1 := by
  rintro hSupply ⟨P2, hBin⟩ ⟨P3, hPow⟩
  refine ⟨max P2 P3, ?_⟩
  intro n hn h4 p hpn hp2
  let O := n.primeFactors.erase 2
  have hpO : p ∈ O := Finset.mem_erase.mpr ⟨hp2, hpn⟩
  let pmax := O.max' ⟨p, hpO⟩
  have hpmaxO : pmax ∈ O := Finset.max'_mem O ⟨p, hpO⟩
  obtain ⟨hpmax2, hpmaxN⟩ := Finset.mem_erase.mp hpmaxO
  have hp_le_max : p ≤ pmax := Finset.le_max' O p hpO
  have hmax : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ pmax := fun r hrn hr2 =>
    Finset.le_max' O r (Finset.mem_erase.mpr ⟨hr2, hrn⟩)
  rcases hSupply n hn h4 pmax hpmaxN hpmax2 hmax with ⟨h2ge, hdvd, hmod8⟩ | hpow
  · exact hp_le_max.trans ((hBin n hn h4 pmax hpmaxN hpmax2 hmax h2ge hdvd hmod8).trans
      (le_max_left P2 P3))
  · exact hp_le_max.trans ((hPow n hn h4 pmax hpmaxN hpmax2 hmax hpow).trans
      (le_max_right P2 P3))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2
