import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2
import Mathlib

/-!
# Rainbow Linear-Part-Size & Cauchy-Schwarz Cherry Reduction for `Erdos101.R2.H1.R2.H2.R3`

Enriches `OMA.R_Erdos101_erdos_101_R2_H1_R2.H2` (intrinsic affine Menelaus-ratio concentration)
with linear part-size lower bounds `ρ * |S| ≤ |V_i|` and Cauchy-Schwarz cubic cherry-energy
lower bounds `ρ^2 * |S|^3 ≤ ∑_{p ∈ V_i} deg_A(p)^2` across all four rainbow parts.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Rainbow two-point incidence double-counting and Cauchy-Schwarz cubic cherry bound. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ S V0 V1 : Finset ℝ²,
    V0 ⊆ S → V1 ⊆ S → Disjoint V0 V1 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      ρ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1 ∧
        (V1.filter (fun p => p ∈ L)).card = 1) →
      (∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
        p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2) →
      ρ * (S.card : ℝ) ≤ V0.card ∧
      ρ * (S.card : ℝ) ≤ V1.card ∧
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤
        ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2

/-- Affine Menelaus-ratio concentration on 4-partite rainbow configurations with linear part sizes
and cubic cherry-energy bounds across all four parts. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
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
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨k, η, hη, N, hN⟩ := h2 ρ hρ
  refine ⟨k, η, hη, N, fun S hNS hcol V0 V1 V2 V3 hV0S hV1S hV2S hV3S
    hd01 hd02 hd03 hd12 hd13 hd23 A hAcard hArain => ?_⟩
  have huniq : ∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
      p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2 := by
    intro L1 hL1 L2 hL2 p q hpq hp1 hq1 hp2 hq2
    rw [← line_eq_of_mem_linesWithPointsFor (hArain L1 hL1).1 hp1 hq1 hpq,
      ← line_eq_of_mem_linesWithPointsFor (hArain L2 hL2).1 hp2 hq2 hpq]
  obtain ⟨hV0, hV1, hch1⟩ := h1 ρ hρ S V0 V1 hV0S hV1S hd01 A hAcard
    (fun L hL => ⟨(hArain L hL).2.1, (hArain L hL).2.2.1⟩) huniq
  obtain ⟨_, _, hch0⟩ := h1 ρ hρ S V1 V0 hV1S hV0S hd01.symm A hAcard
    (fun L hL => ⟨(hArain L hL).2.2.1, (hArain L hL).2.1⟩) huniq
  obtain ⟨hV2, hV3, hch3⟩ := h1 ρ hρ S V2 V3 hV2S hV3S hd23 A hAcard
    (fun L hL => ⟨(hArain L hL).2.2.2.1, (hArain L hL).2.2.2.2⟩) huniq
  obtain ⟨_, _, hch2⟩ := h1 ρ hρ S V0 V2 hV0S hV2S hd02 A hAcard
    (fun L hL => ⟨(hArain L hL).2.1, (hArain L hL).2.2.2.1⟩) huniq
  exact hN S hNS hcol V0 V1 V2 V3 hV0S hV1S hV2S hV3S hd01 hd02 hd03 hd12 hd13 hd23
    hV0 hV1 hV2 hV3 A hAcard hArain hch0 hch1 hch2 hch3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3
