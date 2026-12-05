import Mathlib

/-!
# A generalized ellipse

Source: https://mathoverflow.net/questions/230671
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

An ellipse is the locus of the points `z` of the plane with `|z - a| + |z - b| = λ`. For three
points `a, b, c` of the plane, let `A_λ = {z : |z - a| + |z - b| + |z - c| = λ}`. The source asks:
is `A_λ` a closed curve, at least when `λ` is very large? More generally, for a compact
topological group `G` with Haar measure `μ`, topologically embedded in the plane, let
`A_λ = {z : ∫_G |z - g| dμ = λ}`. Is the topology of `A_λ` independent of `λ`, for all
sufficiently large `λ`? `main` states the affirmative answers: in both settings, every level set
`A_λ` with `λ` large enough is homeomorphic to a circle. For the group this is stronger than the
literal question: any two such level sets are homeomorphic to each other, and each is a closed
curve, so they are not, for instance, all empty. The opening request for a "geometric
description" of `A_λ` (for instance, which levels are empty or a single point) is not part of
`main`.

What is known: the question has no answer post. A comment by S. Goette sketches why such level
sets are boundaries of compact convex sets, for any compactly supported finite measure. For finitely
many foci this is classical: n-ellipses are closed convex curves (Erdős–Vincze 1982; Sekino 1999;
Nie–Parrilo–Sturmfels 2008). Level sets of averaged distance functions of measures ("generalized
conics") are treated by Gross–Strempel (1998) and Vincze–Nagy (2012).

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`, and `|z - a|` is `dist z a`.
* A closed curve is read as a simple closed curve: a subset homeomorphic to the unit circle
  `Metric.sphere 0 1`.
* The three points are arbitrary and may coincide.
* `G` is a compact topological group with its Borel σ-algebra and any Haar measure `μ`. Another
  normalization of `μ` only rescales `λ`. `e : G → ℝ²` is a topological embedding, and the
  integral is `∫ g, dist z (e g) ∂μ`.
-/

namespace OMA.S_mo_230671

open MeasureTheory

/-- The level set `A_λ` for three foci. -/
def levelThree (a b c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | dist z a + dist z b + dist z c = t}

/-- The level set `A_λ` for a compact group embedded in the plane by `e`. -/
noncomputable def levelGroup {G : Type} [MeasurableSpace G] (μ : Measure G)
    (e : G → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∫ g, dist z (e g) ∂μ = t}

/-- For large `λ`, the level sets are closed curves, both for three foci and for an embedded
compact group with Haar measure. -/
theorem main :
    (∀ a b c : EuclideanSpace ℝ (Fin 2), ∃ T : ℝ, ∀ t ≥ T,
      Nonempty (levelThree a b c t ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (e : G → EuclideanSpace ℝ (Fin 2)), Topology.IsEmbedding e →
      ∃ T : ℝ, ∀ t ≥ T,
        Nonempty (levelGroup μ e t ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  sorry

end OMA.S_mo_230671
