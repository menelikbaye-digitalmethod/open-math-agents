import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

/-!
Decompose exclusion of odd-order nonabelian simple groups of order at least 1000 with at least
three distinct prime divisors into bounded intervals up to 26000 and the remaining tail at least
26000.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[1000, 10000)`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    1000 ≤ Nat.card S → Nat.card S < 10000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[10000, 18000)`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    10000 ≤ Nat.card S → Nat.card S < 18000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[18000, 26000)`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    18000 ≤ Nat.card S → Nat.card S < 26000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order at least 26000. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    26000 ≤ Nat.card S →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 S _ _ _ hnc hodd hcube hge1000 hex3
  by_cases hlt10000 : Nat.card S < 10000
  · exact h1 S hnc hodd hcube hge1000 hlt10000 hex3
  · have hge10000 : 10000 ≤ Nat.card S := Nat.le_of_not_lt hlt10000
    by_cases hlt18000 : Nat.card S < 18000
    · exact h2 S hnc hodd hcube hge10000 hlt18000 hex3
    · have hge18000 : 18000 ≤ Nat.card S := Nat.le_of_not_lt hlt18000
      by_cases hlt26000 : Nat.card S < 26000
      · exact h3 S hnc hodd hcube hge18000 hlt26000 hex3
      · exact h4 S hnc hodd hcube (Nat.le_of_not_lt hlt26000) hex3

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
