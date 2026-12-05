import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
H1 bounds the number of distinct prime factors of a positive integer by
one plus the number in its odd part. H2 retains the open prime-factor-count
bound for odd parts of unitary perfect numbers with at least seven prime
factors. Main adds one to that bound and applies H1. The number-theoretic
boundedness core remains open; H1 is the elementary support decomposition.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    n.primeFactors.card ≤ (n / 2 ^ padicValNat 2 n).primeFactors.card + 1

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    (n / 2 ^ padicValNat 2 n).primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2.H2 := by
  rintro count ⟨K, hK⟩
  refine ⟨K + 1, ?_⟩
  intro n hn h7
  exact (count n hn.2).trans (Nat.add_le_add_right (hK n hn h7) 1)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1
