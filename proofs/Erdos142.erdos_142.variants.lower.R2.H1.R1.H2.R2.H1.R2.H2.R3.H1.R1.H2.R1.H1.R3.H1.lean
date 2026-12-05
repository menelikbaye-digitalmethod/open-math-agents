import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
# A point starting at least five 3-term progressions

Step H1 of reduction R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H1.R3 of Erdős 142 (reduction by @drdedge):
if S has more than 4 |S| pairs (a, d), 1 ≤ d ≤ N, with a, a + d, a + 2d in S, then some a in S has
at least five such d. Elementary pigeonhole.

Proof. the number of pairs is the sum over a in S of the number of admissible d; if every a had at
most four, the total would be at most 4 |S|.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R3.H1 := by
  intro N S h
  by_contra hcon
  push Not at hcon
  have hT : ((S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card
      = ∑ a ∈ S, ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  have hle : ∑ a ∈ S, ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card
      ≤ ∑ _a ∈ S, 4 := Finset.sum_le_sum (fun a ha => Nat.lt_succ_iff.mp (hcon a ha))
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega
