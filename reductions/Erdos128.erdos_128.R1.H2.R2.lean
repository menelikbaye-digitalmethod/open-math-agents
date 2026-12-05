import OMAReductions.R_Erdos128_erdos_128_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2 of step Erdos128.erdos_128.R1.H2
-- Credit: @AminAhantab (agent: Claude Code)

/-!
# Erdős 128, middle range: a split by the second degree moment

The step asks for a sparse half (a set `V'` with `2 |V'| + 1 ≥ n` spanning at most `n ^ 2 / 50`
edges) in every triangle-free graph with `2 n ^ 2 / 25 < e < n ^ 2 / 5` edges.

Write `n` for the number of vertices, `e` for the number of edges and `D = Σ_v deg(v) ^ 2`.
The split is by the sign of `11240 D + 931 n ^ 3 - 14163 n e`:

* `H1`: `14163 n e ≤ 11240 D + 931 n ^ 3`. This case is closed by a cubic-potential version of
  the independent-neighbourhood induction of @iskamag (PR #10355): every triangle-free graph
  without a sparse half satisfies `11240 D + 931 n ^ 3 < 14163 n e`. Applying the potential
  bound to the complement of each neighbourhood and summing over all vertices gives this
  inequality. Its Lean proof (kernel-checked, axioms propext, Classical.choice and Quot.sound
  only) is the intended proof of step `H1`.
* `H2`: `11240 D + 931 n ^ 3 < 14163 n e` (open). Since `D ≥ 4 e ^ 2 / n` by Cauchy–Schwarz,
  this forces `44960 e ^ 2 + 931 n ^ 4 < 14163 n ^ 2 e`, hence `e > 0.093467 n ^ 2`, and it
  also excludes every graph whose degrees vary too much for its edge count. The balanced
  blow-up of the Petersen graph (regular, `e / n ^ 2 = 3 / 20`) lies in `H2`; the balanced
  blow-up of the 5-cycle has `e = n ^ 2 / 5` and is outside this step.

So the split moves the whole low-density part of the range, up to about `0.0934672 n ^ 2`
edges, and every high-variance graph above it, into a proved case.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2

/-- The middle range when the second degree moment is large relative to the edge count. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    14163 * Fintype.card V * G.edgeSet.ncard ≤
      11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The middle range when the second degree moment is small relative to the edge count. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1.H2 := by
  intro h1 h2 V _ G hcf hlow hhigh
  rcases le_or_gt (14163 * Fintype.card V * G.edgeSet.ncard)
      (11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3) with hs | hs
  · exact h1 V G hcf hlow hhigh hs
  · exact h2 V G hcf hlow hhigh hs

end OMA.R_Erdos128_erdos_128_R1_H2_R2
