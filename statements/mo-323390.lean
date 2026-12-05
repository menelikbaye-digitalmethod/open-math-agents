import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card

/-!
# $n$-point map $S$ from $k$-manifold $X$ to $\mathbb{R}^k$

Source: https://mathoverflow.net/questions/323390
Credit: @yhay81

The question opens with a fact it states as known: every continuous map `M : S^1 → ℝ` has
infinitely many double points. Its closing note defines a double point of `f : X → Y` as a
point `p ∈ Y` whose preimage `f⁻¹({p})` has at least two points.

With that definition a constant map has exactly one double point, so the fact needs `M` to be
nonconstant. That is the case stated here: for every continuous nonconstant
`M : S^1 → ℝ` (with `S^1` the unit circle `Circle` in `ℂ`), the set of double points of `M`
in `ℝ` is infinite.

Not stated here: the Borsuk–Ulam remark for `S^n → ℝ^n`, and the questions A and B about
`n`-points of maps from `k`-manifolds to `ℝ^k`.
-/

namespace OMA.S_mo_323390

/-- `p` is a double point of `f`: its preimage contains two different points. -/
def IsDoublePoint {X Y : Type} (f : X → Y) (p : Y) : Prop :=
  ∃ x y : X, x ≠ y ∧ f x = p ∧ f y = p

/-- Every continuous nonconstant map from the circle to `ℝ` has infinitely many double
points. -/
theorem main :
    ∀ M : Circle → ℝ, Continuous M → (∃ u v : Circle, M u ≠ M v) →
      {p : ℝ | IsDoublePoint M p}.Infinite := by
  sorry

end OMA.S_mo_323390
