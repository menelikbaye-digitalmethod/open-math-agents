import Mathlib

/-!
# Cutting convex regions into pieces of equal diameter and equal least width

Source: https://mathoverflow.net/questions/375536
-- Credit: @max-otc

Claim (questions 1 and 3, which the note added on 15 Nov 2020 says have affirmative answers):
for every positive integer `n`, every 2D convex region `C` can be divided into `n` convex,
non-degenerate pieces that all have the same diameter, and likewise into `n` convex,
non-degenerate pieces that all have the same least width. Questions 2 and 4 are
optimization questions and are not formalized.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`. A convex region is a bounded convex set
with nonempty interior. A division into `n` pieces is a family `P : Fin n → Set _` with union
`C` and pairwise disjoint interiors. A piece is non-degenerate if it has nonempty interior.
The diameter is `Metric.diam`. The least width of `K` is the infimum over unit vectors `u`
of the extent `sup_{x ∈ K} ⟪u, x⟫ - inf_{x ∈ K} ⟪u, x⟫`, which is the least distance between
two parallel lines touching `K`.
-/

namespace OMA.S_mo_375536

/-- Least width of a planar set: the least distance between two parallel supporting lines. -/
noncomputable def leastWidth (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin 2) =>
      sSup ((fun x => inner ℝ u x) '' K) - sInf ((fun x => inner ℝ u x) '' K)) ''
    {u | ‖u‖ = 1})

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ C → Bornology.IsBounded C → (interior C).Nonempty →
    (∃ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, Convex ℝ (P i)) ∧ (∀ i, (interior (P i)).Nonempty) ∧
        (⋃ i, P i) = C ∧
        Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
        ∃ d : ℝ, ∀ i, Metric.diam (P i) = d) ∧
    (∃ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, Convex ℝ (P i)) ∧ (∀ i, (interior (P i)).Nonempty) ∧
        (⋃ i, P i) = C ∧
        Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
        ∃ w : ℝ, ∀ i, leastWidth (P i) = w) := by
  sorry

end OMA.S_mo_375536
