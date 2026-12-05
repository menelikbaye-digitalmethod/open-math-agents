import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H2.R3.H2

Double counting ordered pairs of distinct points on 4-point lines.
-/

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3.H2 := by
  classical
  intro S A hA
  let pairsOn : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hcard12 : ∀ L ∈ A, (pairsOn L).card = 12 := by
    intro L hL
    have hmem := hA L hL
    have hset :
        (((S.filter (fun p => p ∈ L)) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
          (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp [and_comm]
    have hc4 : (S.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset, hmem.2]
    dsimp only [pairsOn]
    rw [Finset.offDiag_card, hc4]
  have hdisj :
      (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint pairsOn := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [pairsOn] at hx₁ hx₂
    rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    rcases hx₁ with ⟨⟨_, hx1L₁⟩, ⟨_, hx2L₁⟩, hxne⟩
    rcases hx₂ with ⟨⟨_, hx1L₂⟩, ⟨_, hx2L₂⟩, _⟩
    rcases (hA L₁ hL₁).1 with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hA L₂ hL₂).1 with ⟨a₂, _, b₂, _, _, rfl⟩
    have eq₁ : affineSpan ℝ {x.1, x.2} = affineSpan ℝ {a₁, b₁} :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx1L₁ hx2L₁ hxne
    have eq₂ : affineSpan ℝ {x.1, x.2} = affineSpan ℝ {a₂, b₂} :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx1L₂ hx2L₂ hxne
    exact hne (eq₁.symm.trans eq₂)
  have hsub : A.biUnion pairsOn ⊆ S.offDiag := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨L, _, hxL⟩
    dsimp only [pairsOn] at hxL
    rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter] at hxL
    exact Finset.mem_offDiag.mpr ⟨hxL.1.1, hxL.2.1.1, hxL.2.2⟩
  have hunion : (A.biUnion pairsOn).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hcard12, mul_comm]
  have hle : (A.biUnion pairsOn).card ≤ S.offDiag.card :=
    Finset.card_le_card hsub
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega
