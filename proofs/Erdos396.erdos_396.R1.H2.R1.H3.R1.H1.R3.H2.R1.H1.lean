import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2.R1
-- Credit: @futurum-dev

/-! The hypothesis says that the interval [1, L] is contained in the carry set, so the carry set has at least
L elements. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1.H1 := by
  intro p n L hp hn hdiv h
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact h j h1 h2
  have h3 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h3
  exact le_trans (by omega) h3
