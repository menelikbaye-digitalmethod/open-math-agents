import Mathlib

/-!
# Planar arc on a topologically embedded sphere or disk in ℝ³

Source: https://mathoverflow.net/questions/322332
Credit: ＠StanislavHronek94
Problem by Wlodek Kuperberg (MathOverflow; CC BY-SA 4.0).

The question: *An arc is a set homeomorphic to the unit interval [0,1]; an arc in ℝ³ is planar
if it is contained in some plane. ... Question 1. Does every topologically embedded sphere in ℝ³
necessarily contain a planar arc? ... Question 2. Does every topologically embedded disk in ℝ³
necessarily contain a planar arc?* This file states the affirmative answer to Question 1.
Question 2 (which would imply Question 1, as the source remarks) is not stated here.

Conventions: ℝ³ is `EuclideanSpace ℝ (Fin 3)`. A topologically embedded sphere is the image of
a topological embedding `f` of the unit sphere `Metric.sphere 0 1` of ℝ³ (`IsEmbedding f`). An
arc in it is the image of a topological embedding `γ` of `unitInterval` with values in the
sphere's image. A plane is a set `{x | ⟪v, x⟫ = c}` with `v ≠ 0`; the arc is planar if it lies
in such a set.
-/

namespace OMA.S_mo_322332

theorem main : ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
    Topology.IsEmbedding f →
    ∃ γ : unitInterval → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding γ ∧
      Set.range γ ⊆ Set.range f ∧
      ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), v ≠ 0 ∧ ∀ t, inner ℝ v (γ t) = c := by
  sorry

end OMA.S_mo_322332
