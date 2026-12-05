import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2
-- Credit: @mht77
-- Reused code: the statement of the second hypothesis of n_five_le.R1.H3.R3.H1.R1 by @bnb9001,
-- which itself reuses the refined count of n_five_le.R1.H3.R3 and, through it, @ivillar,
-- @Genbox, Marcus Buffett and @lettucrisp.

/-! # Erdős 827, a vertex with two dense radii: two more linear inequalities

Notation for 37 points in general position. For a vertex `a` and a radius `r`, the fan is the
graph on the other 36 points whose edges are the pairs `{b, c}` with circumradius of `a b c`
equal to `r`; it has `e` edges, maximum degree two, and `t` points of degree two.

* `E1 = Σ e (e - 1)` over all fans: the number of ordered pairs of distinct triangles with a
  common vertex and a common circumradius. In the statements it is the double sum of
  `(class size) - 1` over the 630 triangles at each vertex.
* `D`: the number of four-sets with two faces of equal circumradius.
* `Def'`: the doubled pair deficit of `n_five_le.R1.H3.R3.H1.R1`, `Σ_B (34 - 2 p_B)`.

The first hypothesis is a second count of the five-sets that are not rainbow, through the common
vertex or the common edge of an equal pair (link budget) instead of the refined vertex count:
with no rainbow five-set, `778554 ≤ 46 D + E1`. It is a different inequality from
`EX ≥ 23310 + 21 Def'` already in the statement: that one weighs the classes above twelve
against the pair deficit, this one weighs all classes against the four-sets.

The second hypothesis holds for every configuration. In one fan, `2 e ≤ 36 + t` because the
degrees are at most two, hence `e (e - 1) ≤ 17 e + 18 t` (for `e ≤ 18` trivially, and for
`18 ≤ e ≤ 36` from `e (e - 18) ≤ 36 (e - 18) ≤ 18 t`). The points of degree two of all fans
are counted by the ordered equal pairs on a common edge, `22644 - Def'`, so
`E1 + 18 Def' ≤ 17 * 23310 + 18 * 22644 = 803862`. A fan without points of degree two (a
matching) never exceeds the baseline `17 e`.

The third hypothesis is the step itself with both inequalities added. Together with
`2 D ≤ 22644 - Def'` they give `Def' ≤ 13320` there. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Weighted link count: either five points with distinct circumradii exist, or
`778554 ≤ 46 D + E1`, where `D` is the number of four-sets without distinct circumradii and
`E1` adds, for each vertex `a` and each triangle `T` at `a`, the number of other triangles at
`a` with the circumradius of `T`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)

/-- Fan bound: `E1 + 18 * (doubled pair deficit) ≤ 803862` for every 37 points in general
position. The summand for a pair `B` is `34` minus the number of ordered pairs of distinct
triangles through `B` with a common circumradius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862

/-- The configurations of `n_five_le.R1.H3.R3.H1.R1` (second hypothesis: a vertex with two
distinct dense radii, the counting inequality and the hull bound), with the weighted link
inequality `778554 ≤ 46 D + E1` and the fan bound `E1 + 18 Def' ≤ 803862` added. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H2 := by
  intro weighted fan core X size gp count hull two
  rcases weighted X size gp with found | energy
  · exact found
  · exact core X size gp count hull energy (fan X size gp) two

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
