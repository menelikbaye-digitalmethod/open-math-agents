import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3
import Mathlib

/-!
# Four-Anchor Distinctness & Cauchy-Schwarz Triangle-Energy Reduction (`R3.H2.R3.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R3_H2_R3.H2` into three hypotheses:
1. `H1`: Four-anchor distinctness (`|W(p)| = 4` for every `p ∈ T \ B` defined by two distinct
   anchor lines through `{a, b}` and `{c₁, d}`).
2. `H2`: Cauchy-Schwarz second-moment lower bound `9 * |Δ|^2 ≤ |U| * ∑_{v ∈ U} deg_Δ(v)^2`
   for any 3-uniform hypergraph `Δ ⊆ U.powersetCard 3`.
3. `H3`: Clean 16-anchor obstruction under exact 4-element witness sets `|W(p)| = 4` and
   quintic second-moment triangle energy `9 * |T|^5 ≤ c^2 * ∑_{v ∈ T \ B} deg_Δ(v)^2`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Four-anchor distinctness for points outside `B` lying on two distinct anchor lines. -/
def H1 : Prop :=
  ∀ (B : Finset ℝ²) (p a b c₁ d : ℝ²),
    p ∉ B → a ∈ B → b ∈ B → c₁ ∈ B → d ∈ B →
    a ≠ b → c₁ ≠ d → line[ℝ, a, b] ≠ line[ℝ, c₁, d] →
    p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c₁, d] →
    ({a, b, c₁, d} : Finset ℝ²).card = 4

/-- Cauchy-Schwarz vertex-degree second-moment bound for 3-uniform hypergraphs. -/
def H2 : Prop :=
  ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
    Δ ⊆ U.powersetCard 3 →
    9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2

/-- Quintic second-moment obstruction with verified 4-element anchor witness sets. -/
def H3 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5

lemma clean_triangles_eq_sdiff (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) :
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))) =
    ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q))) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsT, hsc⟩, hnc, hall⟩
    refine ⟨⟨fun x hx => Finset.mem_sdiff.mpr ⟨hsT hx, fun hxB => ?_⟩, hsc⟩, hnc, hall⟩
    have herase : 0 < (s.erase x).card := by
      rw [Finset.card_erase_of_mem hx, hsc]; norm_num
    obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
    rw [Finset.mem_erase] at hy
    exact (hall x hx y hy.2 hy.1.symm).2.1 x hxB (left_mem_affineSpan_pair ℝ x y)
  · rintro ⟨⟨hsU, hsc⟩, hnc, hall⟩
    exact ⟨⟨hsU.trans Finset.sdiff_subset, hsc⟩, hnc, hall⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3.H2 := by
  intro h1 h2 h3 c C hc
  obtain ⟨K, N0, hN0⟩ := h3 c C hc
  refine ⟨K, max N0 1, fun T B hNT hcol hBT hB2 hord W hW => ?_⟩
  by_contra! hge
  have hN0_le : N0 ≤ T.card := (le_max_left _ _).trans hNT
  have hT_pos : 0 < T.card := (le_max_right _ _).trans hNT
  have hW4 : ∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d] := by
    intro p hp
    obtain ⟨a, ha, b, hb, c₁, hc₁, d, hd, hWp, hab, hcd, hln, hpab, hpcd⟩ := hW p hp
    have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
    have hcard4 : (W p).card = 4 := by
      rw [hWp]
      exact h1 B p a b c₁ d hpB ha hb hc₁ hd hab hcd hln hpab hpcd
    exact ⟨hcard4, a, ha, b, hb, c₁, hc₁, d, hd, hWp, hab, hcd, hln, hpab, hpcd⟩
  rw [clean_triangles_eq_sdiff T B W] at hge
  set Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  have hcs := h2 (T \ B) Δ (Finset.filter_subset _ _)
  have hU_le : (T \ B).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  have hcs_T : 9 * Δ.card ^ 2 ≤ T.card * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 :=
    hcs.trans (Nat.mul_le_mul_right _ hU_le)
  have hsq : (T.card ^ 3) ^ 2 ≤ (c * Δ.card) ^ 2 := Nat.pow_le_pow_left hge 2
  have hmul : T.card * (9 * T.card ^ 5) ≤
      T.card * (c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2) := by
    calc
      T.card * (9 * T.card ^ 5) = 9 * (T.card ^ 3) ^ 2 := by ring
      _ ≤ 9 * (c * Δ.card) ^ 2 := Nat.mul_le_mul_left 9 hsq
      _ = c ^ 2 * (9 * Δ.card ^ 2) := by ring
      _ ≤ c ^ 2 * (T.card * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2) :=
        Nat.mul_le_mul_left (c ^ 2) hcs_T
      _ = T.card * (c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2) := by ring
  have hge5 : 9 * T.card ^ 5 ≤ c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul hT_pos
  have hlt := hN0 T B hN0_le hcol hBT hB2 hord W hW4
  change c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5 at hlt
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
