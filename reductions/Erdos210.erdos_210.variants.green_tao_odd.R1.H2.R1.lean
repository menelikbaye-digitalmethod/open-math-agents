import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1

open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1

-- Credit: @AmfixXx (Symetria)
-- Separate the pair-count and convex-hull arguments for the off-line
-- general-position case from configurations with a rich off-line secant.

-- Let X count ordinary lines containing a point of the distinguished line.
-- If no three off-line points are collinear, X = 2Y where Y counts all
-- other ordinary lines. This gives 3X = 2(X+Y).
def H1 : Prop :=
  ∀ (s : Finset ℝ²) (a b : ℝ²), 7 ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1 →
    (∀ p q : ℝ², p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s →
      q ∉ line[ℝ,a,b] → p ≠ q →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) →
    3 * ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card =
      2 * (ordinaryLines s).card

-- Parity of the directional fibers and the two supporting hull edges
-- consumed by each direction with no singleton fiber give this bound.
def H2 : Prop :=
  ∀ (s : Finset ℝ²) (a b : ℝ²), 7 ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1 →
    (∀ p q : ℝ², p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s →
      q ∉ line[ℝ,a,b] → p ≠ q →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) →
    2 * (s.card / 4) ≤ ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card

-- The remaining case: some off-line secant has at least three off-line
-- points. This requires additional geometric input, not just parity.
def H3 : Prop :=
  ∃ N : ℕ, ∀ (s : Finset ℝ²) (a b : ℝ²), N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1 →
    (¬ ∀ p q : ℝ², p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s →
      q ∉ line[ℝ,a,b] → p ≠ q →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) →
    3 * (s.card / 4) ≤ (ordinaryLines s).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1.H2 := by
  classical
  intro hcount hcross hrich
  obtain ⟨N, hN⟩ := hrich
  refine ⟨max 7 N, ?_⟩
  intro s a b hs hnc hsize
  have h7 : 7 ≤ s.card := le_trans (le_max_left 7 N) hs
  have hlarge : N ≤ s.card := le_trans (le_max_right 7 N) hs
  by_cases hfree : ∀ p q : ℝ², p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s →
    q ∉ line[ℝ,a,b] → p ≠ q →
    (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2
  · have hc := hcount s a b h7 hnc hsize hfree
    have hb := hcross s a b h7 hnc hsize hfree
    omega
  · exact hN s a b hlarge hnc hsize hfree

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1
