import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Solvable

/-! Only orders with at least three prime divisors contribute nonsolvable groups. -/
-- Credit: @alexbesp18

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R3

/-- The solvability conclusion of Burnside's two-prime theorem. -/
def H1 : Prop := ∀ (G : Type) [Group G] [Finite G],
  (Nat.card G).primeFactors.card ≤ 2 → Group.IsSolvable G

/-- Estimate nonsolvable groups at orders having at least three prime divisors. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m),
  3 ≤ n.primeFactors.card →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G}).ncard ≤
    2 ^ (m - 3) * g (2 ^ (m - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1.H2 := by
  intro solvable bound
  filter_upwards [bound] with m hm
  intro n hn _
  by_cases hlarge : 3 ≤ n.primeFactors.card
  · exact hm n hn hlarge
  · have hsmall : n.primeFactors.card ≤ 2 := Nat.lt_succ_iff.mp (lt_of_not_ge hlarge)
    have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro G ⟨hG, hnot⟩
      exact hnot (solvable G (by simpa only [hG] using hsmall))
    simp [hempty]

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R3
