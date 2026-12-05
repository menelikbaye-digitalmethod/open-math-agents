import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
import Mathlib

/-!
2-power bound and minimal unitary perfect lower bound (6 ≤ n) for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ padicValNat 2 n = n.factorization 2

def H2 : Prop :=
  ∀ n B : ℕ, 0 < n → 2 ^ n.factorization 2 ≤ B → n.factorization 2 ≤ Nat.log 2 B

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 5 ∣ p + 1 → 619 ≤ p) →
    2 ^ n.factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1.H4 := by
  rintro h1 h2 h3 ⟨B, hB⟩
  refine ⟨Nat.log 2 B, fun n hn => ?_⟩
  have hstep := hB n hn (h3 n hn)
  have htrans : 2 ^ n.factorization 2 ≤ B → padicValNat 2 n ≤ Nat.log 2 B := fun hpow => by
    rw [(h1 n hn.2).2]
    exact h2 n B hn.2 hpow
  intros
  exact htrans (by apply hstep <;> assumption)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1
