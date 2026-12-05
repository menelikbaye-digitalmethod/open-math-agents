import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
import Mathlib

/-!
Odd-part decomposition, non-primality, and 2^a+1 bound for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 2 ^ padicValNat 2 n * ordCompl[2] n ∧ Odd (ordCompl[2] n)

def H2 : Prop :=
  ∀ a B : ℕ, 2 ^ a + 1 ≤ B → a ≤ Nat.log 2 B

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ n.Prime

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ n.Prime → Odd (ordCompl[2] n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 5 ∣ p + 1 → 619 ≤ p) →
    2 ^ padicValNat 2 n + 1 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1.H4 := by
  rintro h1 h2 h3 ⟨B, hB⟩
  refine ⟨Nat.log 2 B, fun n hn => ?_⟩
  have hstep := hB n hn (h3 n hn) (h1 n hn.2).2
  have htrans : 2 ^ padicValNat 2 n + 1 ≤ B → padicValNat 2 n ≤ Nat.log 2 B := fun hpow =>
    h2 (padicValNat 2 n) B hpow
  intros
  exact htrans (by apply hstep <;> assumption)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2
