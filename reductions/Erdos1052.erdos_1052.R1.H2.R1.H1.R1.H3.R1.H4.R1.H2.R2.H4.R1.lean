import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2
import Mathlib

/-!
2-power bound and minimal unitary perfect lower bound (6 ≤ n) for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H4.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H4_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ padicValNat 2 n = n.factorization 2

def H2 : Prop :=
  ∀ n B : ℕ, 0 < n → 2 ^ n.factorization 2 ≤ B → n.factorization 2 ≤ Nat.log 2 B

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    16 ∣ n.factorization 17 → (n.factorization 17 % 32 = 16 → 257 ∈ S) →
    2 ^ n.factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2.H4 := by
  rintro h1 h2 h3 ⟨B, hB⟩
  refine ⟨Nat.log 2 B, fun n hn => ?_⟩
  have hstep := hB n hn (h3 n hn)
  have htrans : 2 ^ n.factorization 2 ≤ B → padicValNat 2 n ≤ Nat.log 2 B := fun hpow => by
    rw [(h1 n hn.2).2]
    exact h2 n B hn.2 hpow
  intros
  exact htrans (by apply hstep <;> assumption)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H4_R1
