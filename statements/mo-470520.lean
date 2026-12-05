import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# When are increasing functions on posets (specifically, lattices) the CDF of a probability measure?

Source: https://mathoverflow.net/questions/470520 (Roger, 2024).
Credit: @yhay81

For a probability measure `μ` on a poset `X`, the question defines its CDF by
`f p = μ {q | q ≤ p}`. This function is increasing, tends to `1` along chains whose lower sets
exhaust `X`, and tends to `0` along chains whose lower sets shrink to the empty set. The
question asks when, conversely, a function with these properties is the CDF of a probability
measure, in particular on a lattice where each element covers only finitely many others.

Stated here: the converse in its plainest form, on finite lattices (where every element
covers finitely many others). On a finite lattice the limit conditions say exactly that
`f ⊤ = 1`: a chain whose lower sets exhaust `X` eventually reaches `⊤`, and lower sets
`{q | q ≤ p}` are never empty, so the second condition is vacuous. We also assume
`0 ≤ f ≤ 1`. A probability measure on a finite set is a function `μ ≥ 0` with total mass `1`.
The claim is that every such `f` is the CDF of some probability measure. A comment by Iosif
Pinelis on the question suggests the grid `{0, …, n}²` with `f (x, y) = max x y / n` against it.

Not stated here: infinite lattices, extra regularity conditions such as the cadlag condition
suggested in the comments, and the positivity criterion via Möbius inversion.
-/

namespace OMA.S_mo_470520

/-- On every finite lattice, every increasing `f` with values in `[0, 1]` and `f ⊤ = 1` is the
CDF `p ↦ ∑_{q ≤ p} μ q` of a probability measure `μ`. -/
theorem main :
    ∀ (X : Type) [Fintype X] [Lattice X] [BoundedOrder X] [DecidableLE X] (f : X → ℝ),
      Monotone f → (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) → f ⊤ = 1 →
        ∃ μ : X → ℝ, (∀ q, 0 ≤ μ q) ∧ ∑ q, μ q = 1 ∧
          ∀ p, f p = ∑ q ∈ Finset.univ.filter (fun q => q ≤ p), μ q := by
  sorry

end OMA.S_mo_470520
