import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3
-- Credit: @cipherianable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H2 := by
  classical
  intro η hη S W0 hS hW0 B hcard
  let E := (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)
  let Ep := fun p => (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ p ∈ P.1 ∧ p ∈ P.2)
  have hsub : E ⊆ W0.biUnion Ep := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPB, hne, p, hpW, hp1, hp2⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpW, Finset.mem_filter.mpr ⟨hPB, hne, hp1, hp2⟩⟩
  have hle_nat : E.card ≤ ∑ p ∈ W0, (Ep p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle_real : (E.card : ℝ) ≤ ∑ p ∈ W0, ((Ep p).card : ℝ) := by
    exact_mod_cast hle_nat
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hpos : 0 < (η ^ 3 / 2) * (S.card : ℝ) ^ 3 := by positivity
  have hW0_ne : W0.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hE0 : E.card = 0 := by
      have : E = ∅ := Finset.subset_empty.mp (by simpa [hempty] using hsub)
      simp [this]
    have hcard' : (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ (E.card : ℝ) := by
      convert hcard using 2
    rw [hE0, Nat.cast_zero] at hcard'
    linarith
  by_contra hall
  push Not at hall
  have hlt : ∑ p ∈ W0, ((Ep p).card : ℝ) < ∑ _p ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hW0_ne (fun p hp => ?_)
    have hltp := hall p hp
    convert hltp using 2
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hW0S : (W0.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hW0
  have hnonneg : 0 ≤ (η ^ 3 / 2) * (S.card : ℝ) ^ 2 := by positivity
  have hmul : (W0.card : ℝ) * ((η ^ 3 / 2) * (S.card : ℝ) ^ 2) ≤ (η ^ 3 / 2) * (S.card : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hW0S hnonneg
    linarith [show (S.card : ℝ) * ((η ^ 3 / 2) * (S.card : ℝ) ^ 2) = (η ^ 3 / 2) * (S.card : ℝ) ^ 3 by ring]
  have hcard' : (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ (E.card : ℝ) := by
    convert hcard using 2
  linarith
