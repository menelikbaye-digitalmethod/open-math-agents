import Mathlib

/-!
# MathOverflow 41068: Are packing-homogeneous spaces homogeneous?

Source: https://mathoverflow.net/questions/41068
Credit: @YevhenDiachenko0

The question defines, for a metric space M, the packing function P(x, R, r) as the maximum number
of non-intersecting balls of radius r with centers in the ball B(x, R), calls M packing-homogeneous
if P does not depend on the base point x, and states the

Conjecture: a complete connected packing-homogeneous space M is homogeneous, i.e. the group of
isometries acts transitively on M.

`main` is this conjecture, for an arbitrary metric space (no dimension or compactness assumption,
as in the question). Conventions: all balls are open balls (`Metric.ball`); `packing M x R r` is
the supremum in `ℕ∞` (so it may be infinite) of the cardinalities `Set.encard C` of sets `C` of
centers contained in `B(x, R)` such that the balls `B(c, r)` for distinct `c` in `C` are pairwise
disjoint; packing-homogeneity is required for all radii `R, r > 0`; an isometry of `M` is a
bijective distance-preserving self-map (`M ≃ᵢ M`); `M` ranges over types in `Type`.
-/

namespace OMA.S_mo_41068

/-- The packing function `P(x, R, r)`: the supremum (in `ℕ∞`) of the number of points of a set `C`
of centers inside the open ball `B(x, R)` such that the open balls of radius `r` around distinct
points of `C` are pairwise disjoint. -/
noncomputable def packing (M : Type) [MetricSpace M] (x : M) (R r : ℝ) : ℕ∞ :=
  ⨆ C : {C : Set M // C ⊆ Metric.ball x R ∧ C.PairwiseDisjoint (fun c => Metric.ball c r)},
    (C : Set M).encard

theorem main : ∀ (M : Type) [MetricSpace M] [CompleteSpace M] [ConnectedSpace M],
    (∀ x y : M, ∀ R r : ℝ, 0 < R → 0 < r → packing M x R r = packing M y R r) →
    ∀ x y : M, ∃ e : M ≃ᵢ M, e x = y := by
  sorry

end OMA.S_mo_41068
