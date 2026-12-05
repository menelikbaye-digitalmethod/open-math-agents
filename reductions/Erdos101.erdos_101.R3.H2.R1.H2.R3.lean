import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1
import Mathlib

/-!
# Rainbow Linear-Part-Size & Cauchy-Schwarz Cherry Reduction for `Erdos101.R3.H2.R1.H2.R3`

Assuming `η * |V|^2 ≤ |A|` towards a contradiction, two-point line determination on
`linesWithPointsFor 4` combined with rainbow double-counting and Cauchy-Schwarz yields
linear part-size bounds `η * |V| ≤ |V_i|` and cubic cherry-energy lower bounds
`η^2 * |V|^3 ≤ ∑_{p ∈ V_i} deg_A(p)^2` across all four parts `V0, V1, V2, V3`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Rainbow two-point incidence double-counting and Cauchy-Schwarz cubic cherry bound. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ V V0 V1 : Finset ℝ²,
    V0 ⊆ V → V1 ⊆ V → Disjoint V0 V1 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      η * (V.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1 ∧
        (V1.filter (fun p => p ∈ L)).card = 1) →
      (∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
        p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2) →
      η * (V.card : ℝ) ≤ V0.card ∧
      η * (V.card : ℝ) ≤ V1.card ∧
      η ^ 2 * (V.card : ℝ) ^ 3 ≤
        ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2

/-- Anchor-generated 4-partite rainbow obstruction enriched with linear part sizes and cubic cherry bounds. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card →
      η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card →
      η * (V.card : ℝ) ≤ V3.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V2, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V3, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        False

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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1.H2 := by
  intro h1 h2 K η hη
  obtain ⟨N, hN⟩ := h2 K η hη
  refine ⟨N, fun V B hNV hVB hcol hB2 hcap hanch V0 V1 V2 V3 hsub hdisj A hA hdeg0 => ?_⟩
  by_contra! hge
  have huniq : ∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p q : ℝ², p ≠ q →
      p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 → L1 = L2 := by
    intro L1 hL1 L2 hL2 p q hpq hp1 hq1 hp2 hq2
    rw [← line_eq_of_mem_linesWithPointsFor (hA L1 hL1).1 hp1 hq1 hpq,
      ← line_eq_of_mem_linesWithPointsFor (hA L2 hL2).1 hp2 hq2 hpq]
  obtain ⟨hV0, hV1, hch1⟩ := h1 η hη V V0 V1 hsub.1 hsub.2.1 hdisj.1 A hge
    (fun L hL => ⟨(hA L hL).2.1, (hA L hL).2.2.1⟩) huniq
  obtain ⟨hV2, hV3, hch3⟩ := h1 η hη V V2 V3 hsub.2.2.1 hsub.2.2.2 hdisj.2.2.2.2.2 A hge
    (fun L hL => ⟨(hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩) huniq
  obtain ⟨_, _, hch2⟩ := h1 η hη V V0 V2 hsub.1 hsub.2.2.1 hdisj.2.1 A hge
    (fun L hL => ⟨(hA L hL).2.1, (hA L hL).2.2.2.1⟩) huniq
  exact hN V B hNV hVB hcol hB2 hcap hanch V0 V1 V2 V3 hsub hdisj
    hV0 hV1 hV2 hV3 A hge hA hdeg0 hch1 hch2 hch3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3
