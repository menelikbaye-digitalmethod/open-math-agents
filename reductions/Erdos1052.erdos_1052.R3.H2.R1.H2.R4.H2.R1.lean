import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4
import Mathlib

/-!
H1 reconstructs a positive integer from its canonical prime-power parts:
if every part is at most B, their product is at most B raised to the number
of distinct prime factors. H2 retains uniform bounds on both the number
and size of the odd part's prime-power parts. Main combines them using H1
to obtain a uniform bound for the odd part. These arithmetic boundedness
requirements remain open; the reconstruction inequality is proved here.
-/
-- Credit: @weed1231
-- Reuses weed1231's prime-power reconstruction reduction from PR 65362 on a distinct parent.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1

def H1 : Prop :=
  ∀ n B : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B) →
    n ≤ B ^ n.primeFactors.card

def H2 : Prop :=
  ∃ K B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    let m := n / 2 ^ padicValNat 2 n
    m.primeFactors.card ≤ K ∧ ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H2 := by
  rintro product_bound ⟨K, B, hB, hcore⟩
  refine ⟨B ^ K, ?_⟩
  intro n hn h4
  let m := n / 2 ^ padicValNat 2 n
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)
  obtain ⟨hcard, hparts⟩ := hcore n hn h4
  exact (product_bound m B hm hparts).trans (Nat.pow_le_pow_right hB hcard)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1
