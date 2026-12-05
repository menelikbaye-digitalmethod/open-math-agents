import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
import Mathlib

/-!
Prime-power exclusion and global finiteness bound (n ≤ B) for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ 2 ^ padicValNat 2 n ≤ n

def H2 : Prop :=
  ∀ n B : ℕ, 0 < n → 2 ^ padicValNat 2 n ≤ n → n ≤ B → padicValNat 2 n ≤ Nat.log 2 B

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p k : ℕ, p.Prime → n ≠ p ^ k

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 5 ∣ p + 1 → 619 ≤ p) →
    n ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1.H4 := by
  rintro h1 h2 h3 ⟨B, hB⟩
  refine ⟨Nat.log 2 B, fun n hn => ?_⟩
  have hstep := hB n hn (h3 n hn)
  have htrans : n ≤ B → padicValNat 2 n ≤ Nat.log 2 B := fun hle =>
    h2 n B hn.2 (h1 n hn.2).2 hle
  intros
  exact htrans (by apply hstep <;> assumption)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3
