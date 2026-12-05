import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2.H3.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2.H3
-- Credit: @mfmiami

/-!
# Nondegenerate-Triangle & Real-Valued Ratio Reduction for `Erdos101.R2.H1.R2.H2.R3.H2.R2.H3`

Separates `Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2.H3` into:
1. `H1`: Unconditional affine-geometry lemma showing that for any 3-partite configuration
   with pairwise disjoint `V0, V1, V2` where each line meets each part in a unique point,
   the Menelaus ratio `(1 - t2) * (t1 / (1 - t1)) / t3` is always nonzero, and equals `1`
   whenever any two of `L1, L2, L3` coincide (degenerate triangles).
2. `H2`: The genuine nondegenerate-triangle inverse statement (`L1 ≠ L2 ∧ L1 ≠ L3 ∧ L2 ≠ L3`)
   with plain `K : Finset ℝ` and the density cap `12 * ρ ≤ 1` already established.
In `main`, the vacuous regime `1 < 12 * ρ` is discharged directly from the pair bound
`12 * A.card ≤ S.card * S.card - S.card`, and `K : Finset ℝ` is lifted to `K' : Finset ℝˣ`
by adjoining `1` for degenerate triangles.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Menelaus parameter non-vanishing and degenerate-triangle identity. -/
def H1 : Prop :=
  ∀ (S V0 V1 V2 : Finset ℝ²),
    V0 ⊆ S → V1 ⊆ S → V2 ⊆ S →
    Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
    ∀ L1 L2 L3 : AffineSubspace ℝ ℝ²,
      L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      L3 ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (V0.filter (fun p => p ∈ L1)).card = 1 →
      (V1.filter (fun p => p ∈ L1)).card = 1 →
      (V2.filter (fun p => p ∈ L1)).card = 1 →
      (V0.filter (fun p => p ∈ L2)).card = 1 →
      (V1.filter (fun p => p ∈ L2)).card = 1 →
      (V2.filter (fun p => p ∈ L2)).card = 1 →
      (V0.filter (fun p => p ∈ L3)).card = 1 →
      (V1.filter (fun p => p ∈ L3)).card = 1 →
      (V2.filter (fun p => p ∈ L3)).card = 1 →
      ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
        x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
        x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
        w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
        ∀ t1 t2 t3 : ℝ,
          w1 = (1 - t1) • x + t1 • y →
          z = (1 - t2) • x + t2 • w2 →
          z = (1 - t3) • w3 + t3 • y →
          (1 - t2) * (t1 / (1 - t1)) / t3 ≠ 0 ∧
          ((L1 = L2 ∨ L1 = L3 ∨ L2 = L3) → (1 - t2) * (t1 / (1 - t1)) / t3 = 1)

/-- Nondegenerate-triangle Menelaus ratio finiteness over `Finset ℝ` under `12 * ρ ≤ 1`. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ ρ : ℝ, 0 < ρ → 12 * ρ ≤ 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ρ * (S.card : ℝ) ≤ V0.card →
  ρ * (S.card : ℝ) ≤ V1.card →
  ρ * (S.card : ℝ) ≤ V2.card →
  ρ * (S.card : ℝ) ≤ V3.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (V0.filter (fun p => p ∈ L)).card = 1 ∧
  (V1.filter (fun p => p ∈ L)).card = 1 ∧
  (V2.filter (fun p => p ∈ L)).card = 1 ∧
  (V3.filter (fun p => p ∈ L)).card = 1) →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V0, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ K : Finset ℝ, K.card ≤ k ∧
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  L1 ≠ L2 → L1 ≠ L3 → L2 ≠ L3 →
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  (1 - t2) * (t1 / (1 - t1)) / t3 ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 hpair hdeg ρ hρ
  by_cases hρ12 : 12 * ρ ≤ 1
  · obtain ⟨k, η, hη, N, hmain⟩ := h2 hpair hdeg ρ hρ hρ12
    refine ⟨k + 1, η, hη, N, ?_⟩
    intro S hSN hnc V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
      hρ0 hρ1 hρ2 hρ3 A hA hAL he0 he1 he2 he3
    obtain ⟨B, hBA, hBcard, K, hKcard, hK⟩ :=
      hmain S hSN hnc V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
        hρ0 hρ1 hρ2 hρ3 A hA hAL he0 he1 he2 he3
    let Kpos := K.filter (fun r : ℝ => r ≠ 0)
    let toUnit : {r : ℝ // r ∈ Kpos} → ℝˣ := fun r => Units.mk0 r.1 (Finset.mem_filter.mp (show r.1 ∈ K.filter (fun x : ℝ => x ≠ 0) from r.2)).2
    let Ku : Finset ℝˣ := insert 1 (Kpos.attach.image toUnit)
    refine ⟨B, hBA, hBcard, Ku, ?_, ?_⟩
    · calc
        Ku.card ≤ (Kpos.attach.image toUnit).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ Kpos.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Kpos.card + 1 := by rw [Finset.card_attach]
        _ ≤ K.card + 1 := Nat.add_le_add_right (Finset.card_filter_le K _) 1
        _ ≤ k + 1 := Nat.add_le_add_right hKcard 1
    · intro L1 hL1 L2 hL2 L3 hL3 x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
        hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
      have hA1 := hAL L1 (hBA hL1)
      have hA2 := hAL L2 (hBA hL2)
      have hA3 := hAL L3 (hBA hL3)
      obtain ⟨hneq0, hdegen⟩ :=
        h1 S V0 V1 V2 hV0 hV1 hV2 h01 h02 h12 L1 L2 L3
          hA1.1 hA2.1 hA3.1
          hA1.2.1 hA1.2.2.1 hA1.2.2.2.1
          hA2.2.1 hA2.2.2.1 hA2.2.2.2.1
          hA3.2.1 hA3.2.2.1 hA3.2.2.2.1
          x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
          hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
      by_cases hd : L1 = L2 ∨ L1 = L3 ∨ L2 = L3
      · refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
        simp [hdegen hd]
      · push_neg at hd
        have hmemK : (1 - t2) * (t1 / (1 - t1)) / t3 ∈ K :=
          hK L1 hL1 L2 hL2 L3 hL3 hd.1 hd.2.1 hd.2.2
            x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
            hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
        have hmemP : (1 - t2) * (t1 / (1 - t1)) / t3 ∈ Kpos :=
          Finset.mem_filter.mpr ⟨hmemK, hneq0⟩
        refine ⟨Units.mk0 ((1 - t2) * (t1 / (1 - t1)) / t3) hneq0, ?_, rfl⟩
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        exact ⟨⟨_, hmemP⟩, Finset.mem_attach _ _, rfl⟩
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hSN _ V0 V1 V2 V3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hA hAL _ _ _ _
    exfalso
    have hpb : 12 * A.card ≤ S.card * S.card - S.card := hpair S A (fun L hL => (hAL L hL).1)
    have hle_sub : S.card * S.card - S.card ≤ S.card * S.card := Nat.sub_le _ _
    have h12A : 12 * A.card ≤ S.card * S.card := hpb.trans hle_sub
    have h12A_r : (12 : ℝ) * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have : ((12 * A.card : ℕ) : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by exact_mod_cast h12A
      push_cast at this
      linarith
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSN
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by nlinarith
    have hgt : 1 < 12 * ρ := lt_of_not_ge hρ12
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1
