import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
H1 is a generic product-balance lemma. If a support prime p divides none
of the successor factors 1+q, then the identity u*prod(1+q)=v*prod(q)
forces p to divide u. H2 retains the pointwise bound for nonmaximum
sources with an outgoing edge, replacing the no-incoming-edge condition
by the divisibility p divides u. H1 supplies exactly this divisibility.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ) (p u v : ℕ), p.Prime → p ∈ S →
    u * (∏ q ∈ S, (1 + q)) = v * (∏ q ∈ S, q) →
    (∀ q ∈ S, ¬ p ∣ 1 + q) → p ∣ u

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      ∀ p ∈ S, c < p → (∃ r ∈ S, p < r) → p ∣ u →
      (∃ q ∈ S, q ∣ 1 + p) → p ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro hsource hcore c hc hpower
  obtain ⟨B, hB⟩ := hcore c hc hpower
  refine ⟨B, ?_⟩
  intro a S b u ha hsize hinter hsupport hbalance p hp hcp hlarger hno hchild
  apply hB a S ha hsize hinter hsupport hbalance p hp hcp hlarger
  · exact hsource S p u (2 * b) (hsupport p hp).1 hp hbalance hno
  · exact hchild

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1
