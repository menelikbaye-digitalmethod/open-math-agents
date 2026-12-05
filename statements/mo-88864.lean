import Mathlib

/-!
# One more coloring question

Source: https://mathoverflow.net/questions/88864

We state the first question, asking for an infinite bounded-degree graph whose powers need
more than any constant multiple of some positive power of their dimension to color at a
fixed scale with uniformly bounded monochromatic simple path lengths. The graph powers use
the Cartesian graph metric, the sum of the coordinate distances, as in the linked lattice
examples. The scale can be an integer since all finite graph distances are integral.
-/

open Filter
open scoped BigOperators

namespace OMA.S_mo_88864

/-- Distance in the Cartesian graph power, including infinite distance between components. -/
noncomputable def powerDist {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (x y : Fin n → V) : ℕ∞ :=
  ∑ i, G.edist (x i) (y i)

/-- The least number of colors with uniformly bounded monochromatic simple path lengths
at the given scale. A path indexed by `Fin (m + 1)` has `m + 1` vertices. -/
noncomputable def colorCount {V : Type*} (G : SimpleGraph V) (n scale : ℕ) : ℕ :=
  sInf {k | ∃ (c : (Fin n → V) → Fin k) (bound : ℕ),
    ∀ (m : ℕ) (p : Fin (m + 1) ↪ (Fin n → V)),
      (∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ scale) →
      (∀ i j, c (p i) = c (p j)) → m + 1 ≤ bound}

/-- Positive answer to the existence question about the growth of the coloring numbers. -/
theorem main : ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V) (degreeBound scale : ℕ)
    (exponent : ℝ),
    (∀ v, (G.neighborSet v).encard ≤ degreeBound) ∧ 0 < scale ∧ 0 < exponent ∧
    Tendsto (fun n : ℕ => (colorCount G n scale : ℝ) / (n : ℝ) ^ exponent) atTop atTop := by
  sorry

end OMA.S_mo_88864
