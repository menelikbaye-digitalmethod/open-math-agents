import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

open CategoryTheory

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro G hodd hns hmin N hN
  haveI := hN
  by_contra hcon
  have hbot : N ≠ ⊥ := fun h => hcon (Or.inl h)
  have htop : N ≠ ⊤ := fun h => hcon (Or.inr h)
  have hcard : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index (H := N)
  have h1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot (H := N)).mpr hbot
  have h2 : N.index ≠ 1 := fun h => htop ((Subgroup.index_eq_one (H := N)).mp h)
  have h3 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite (H := N)
  have h4 : 1 < N.index := by omega
  have hlt1 : Nat.card N < Nat.card G := by nlinarith
  have hlt2 : N.index < Nat.card G := by nlinarith
  have hodd1 : Odd (Nat.card N) := Odd.of_dvd_nat hodd (Dvd.intro _ hcard)
  have hodd2 : Odd N.index := Odd.of_dvd_nat hodd (Dvd.intro_left _ hcard)
  have hQ : Nat.card (G ⧸ N) = N.index := (Subgroup.index_eq_card (H := N)).symm
  have hlt2' : Nat.card (G ⧸ N) < Nat.card G := by rw [hQ]; exact hlt2
  have hodd2' : Odd (Nat.card (G ⧸ N)) := by rw [hQ]; exact hodd2
  have hsN : Group.IsSolvable N := hmin (FiniteGrp.of N) hlt1 hodd1
  have hsQ : Group.IsSolvable (G ⧸ N) := hmin (FiniteGrp.of (G ⧸ N)) hlt2' hodd2'
  exact hns ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hsN, hsQ⟩)
