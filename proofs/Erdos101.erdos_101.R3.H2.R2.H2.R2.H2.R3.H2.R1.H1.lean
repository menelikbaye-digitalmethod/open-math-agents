import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1
-- Credit: @dogaozden

namespace ODLeaf_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1
  exact (fun s hs T B hT => by
    intro U hU h3 hcov hle
    constructor
    · have hUpos : 0 < U.card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hUpos
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, -⟩ := hcov p hp
      have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c, d} : Finset ℝ²).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair_eq_two_iff.mpr hcd]
        · simp [hbc, hbd]
        · simp [hab, hac, had]
      calc 4 = ({a, b, c, d} : Finset ℝ²).card := hcard.symm
        _ ≤ B.card := Finset.card_le_card hsub
    · rcases Nat.eq_zero_or_pos (linesWithPointsFor 4 (U : Set ℝ²)).ncard with h0 | h0
      · rw [h0, mul_zero] at h3
        have h1 : 0 < T.card ^ 2 := pow_pos hT 2
        omega
      · exact h0)

end ODLeaf_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := ODLeaf_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1_H1.leaf
