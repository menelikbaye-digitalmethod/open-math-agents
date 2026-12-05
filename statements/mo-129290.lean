import Mathlib

/-!
# How quickly can we test if a graph is distance-regular?

Source: https://mathoverflow.net/questions/129290
Credit: @marcusbuffett
-/

namespace OMA.S_mo_129290

open scoped BigOperators

open Matrix

/-- Entries count neighbors one step farther from or one step closer to the root. -/
noncomputable def neighborCounts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (offset : ℤ) : ℤ :=
  ∑ z : V, if G.Adj y z ∧ (G.dist x z : ℤ) = (G.dist x y : ℤ) + offset then 1 else 0

/-- Once the distances are known, two matrix products recover both intersection
numbers at all ordered pairs, independently of the diameter. Comparing the
recovered entries at equal distances is the distance-regularity test. -/
theorem main : ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    let D : Matrix V V ℤ := Matrix.of fun x y => (G.dist x y : ℤ)
    let A := G.adjMatrix ℤ
    let M := D * A
    let Q := (D.map fun z => z ^ 2) * A
    ∀ x y : V,
      let d := D x y
      let deg := ∑ z, A z y
      let first := M x y - d * deg
      let second := Q x y - 2 * d * M x y + d ^ 2 * deg
      2 * neighborCounts G x y 1 = second + first ∧
      2 * neighborCounts G x y (-1) = second - first := by
  sorry

end OMA.S_mo_129290
