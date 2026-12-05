import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

/-!
H1 bounds a square divisor by the integer square root of a positive core.
H2 retains the single-large-seed-prime core with a numerical gcd-overlap
budget in place of square divisibility. Main derives that numerical budget
from the parent's divisibility premise using H1. H2 is a sufficient core
with a weaker premise; the open prime-count estimate is not proved here.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1

def H1 : Prop :=
  ∀ d c : ℕ, 0 < c → d ^ 2 ∣ c → d ≤ Nat.sqrt c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H2 := by
  intro sqrt_bound core c hc hpower
  obtain ⟨B, hB⟩ := core c hc hpower
  refine ⟨B, ?_⟩
  intro a S b u ha hsize hinter hsupport hbalance hsquare
  exact hB a S ha hsize hinter hsupport hbalance (sqrt_bound _ c hc.pos hsquare)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1
