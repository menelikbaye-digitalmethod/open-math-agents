import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

-- Two applications of Cauchy-Schwarz to the graph of incident pairs.
def H1 : Prop :=
  ∀ T : Finset ℝ², ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T) →
    Disjoint (U 0) (U 1) → ∀ F : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ i : Fin 4, ∃ p ∈ U i, p ∈ L) →
    ∀ R : ℝ² → ℝ² → Prop, (∀ x ∈ U 0, ∀ y ∈ U 1, R x y ↔ ∃ L ∈ F, x ∈ L ∧ y ∈ L) →
    F.card ^ 4 ≤ T.card ^ 4 * ((U 0 ×ˢ U 0).sum fun xx => ((U 1).filter (fun y => R xx.1 y ∧ R xx.2 y)).card ^ 2)

-- Count ordered rectangles, allowing repeated vertices on either side.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16,
    (∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2) →
    ∀ U : Fin 4 → Finset ℝ²,
      (∀ i, U i ⊆ T \ B) →
      (∀ i, ∀ p ∈ U i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) →
      ∀ F : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
            ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
          ∀ i : Fin 4, ∃ p ∈ U i, p ∈ L) →
        (∀ i : Fin 4, ∀ p ∈ U i, T.card ≤ (2 * s) * (F.filter (fun L => p ∈ L)).card) →
        ∀ R : ℝ² → ℝ² → Prop, (∀ x ∈ U 0, ∀ y ∈ U 1, R x y ↔ ∃ L ∈ F, x ∈ L ∧ y ∈ L) →
          (2 * s) ^ 4 * ((U 0 ×ˢ U 0).sum fun xx => ((U 1).filter (fun y => R xx.1 y ∧ R xx.2 y)).card ^ 2) < T.card ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.H2 := by
  intro count sparse s hs
  obtain ⟨N, hN⟩ := sparse s hs
  refine ⟨N, ?_⟩
  intro T B hn hnc hb hsize W hw c hc U hu hrole F hf hd
  let R := fun x y : ℝ² => ∃ L ∈ F, x ∈ L ∧ y ∈ L
  have lower := count T U (fun i => (hu i).trans Finset.sdiff_subset)
    (OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.role_classes_disjoint hrole 0 1 (by decide))
    F (fun L hL => ⟨(hf L hL).1, (hf L hL).2.2.2⟩) R (fun _ _ _ _ => Iff.rfl)
  have upper := hN T B hn hnc hb hsize W hw c hc U hu hrole F hf hd R (fun _ _ _ _ => Iff.rfl)
  by_contra! bad
  have hpow := Nat.pow_le_pow_left bad 4
  rw [mul_pow] at hpow
  have bound := (Nat.mul_le_mul_left ((2 * s) ^ 4) lower)
  rw [← Nat.mul_assoc, Nat.mul_comm ((2 * s) ^ 4) (T.card ^ 4), Nat.mul_assoc] at bound
  have pos : 0 < T.card ^ 4 := lt_of_le_of_lt (Nat.zero_le _) upper
  have strict := Nat.mul_lt_mul_of_pos_left upper pos
  have eqpow : (T.card ^ 2) ^ 4 = T.card ^ 4 * T.card ^ 4 := by ring
  rw [eqpow] at hpow
  exact (Nat.not_lt_of_ge (hpow.trans bound)) strict

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2
