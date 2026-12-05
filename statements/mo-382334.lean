import Mathlib

/-!
# Maximum number of edges in a straight-line drawing with two slope signs

Source: https://mathoverflow.net/questions/382334/largest-drawing-of-a-graph

We use the convention that every drawn edge has strictly positive or strictly
negative slope. This matters for the source's assertion about the complete
graph on five vertices. Nonadjacent vertices may share an abscissa or an
ordinate. Opposite-sign edges may cross.

Credit: @elviskam518
-/

namespace OMA.S_mo_382334

abbrev Point := ℝ × ℝ

/-- Its sign is the sign of the slope, and it vanishes on axis-parallel edges. -/
noncomputable def slopeProduct (p q : Point) : ℝ :=
  (q.1 - p.1) * (q.2 - p.2)

/-- Two segments have the same strict slope sign. -/
def sameSlopeSign (a b c d : Point) : Prop :=
  0 < slopeProduct a b * slopeProduct c d

/-- A straight-line drawing with no same-sign crossing and no same-sign triangle. -/
def admissible {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Point) : Prop :=
  Function.Injective p ∧
  (∀ i j, G.Adj i j → slopeProduct (p i) (p j) ≠ 0) ∧
  (∀ i j k, G.Adj i j → k ≠ i → k ≠ j → p k ∉ openSegment ℝ (p i) (p j)) ∧
  (∀ i j k l, G.Adj i j → G.Adj k l →
    (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
    sameSlopeSign (p i) (p j) (p k) (p l) →
    Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p k) (p l))) ∧
  (∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i →
    ¬ (sameSlopeSign (p i) (p j) (p j) (p k) ∧
      sameSlopeSign (p i) (p j) (p k) (p i)))

/-- Edge counts achieved by admissible drawings on exactly n vertices. -/
def edgeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (p : Fin n → Point),
    admissible G p ∧ G.edgeSet.ncard = m}

def proposedMaximum : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 12
  | 7 => 16
  | 8 => 20
  | n => 4 * n - 11

theorem main : ∀ n : ℕ, IsGreatest (edgeCounts n) (proposedMaximum n) := by
  sorry

end OMA.S_mo_382334
