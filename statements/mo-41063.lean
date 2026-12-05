import Mathlib

/-!
# Quantifying that near a point on a smooth hypersurface, it looks like a tangent hyperplane

Source: https://mathoverflow.net/questions/41063
Credit: @xor2k

The post: 'Suppose C is a smoothly bounded convex body (*) in R^d, and p is a point on the
boundary of C. Let r>0 and let B(r) denote the ball of radius r centered at p.
Is it true that vol (B(r) ∩ C) / vol (B(r)) → 1/2 as r → 0?'
with the footnote
'(*) My understanding is that 'smoothly bounded convex body' means a compact, convex set, with
nonempty interior, with a unique supporting hyperplane at each point.'

`main` is the positive claim as asked, with the footnote's definition of a smoothly bounded
convex body. It is true; the proof file is a solution.

Reading choices.
* `R^d` is `EuclideanSpace ℝ (Fin d)` for an arbitrary `d : ℕ`, and `vol` is Lebesgue measure
  (`MeasureTheory.volume`).
* A supporting hyperplane of `C` at `q` is a set `H = {x | ⟪u, x⟫ = a}` with `u ≠ 0` that
  contains `q` and has `C` in the closed half-space `{x | ⟪u, x⟫ ≤ a}` (taking `-u, -a` covers
  the other side). 'A unique supporting hyperplane at each point' is read as: at each point `q`
  of the boundary (`frontier C`) there is exactly one such set `H`. Points of the interior have
  no supporting hyperplane, so 'each point' can only mean each boundary point.
* `B(r)` is the open ball `Metric.ball p r` (the closed ball differs by a null set).
* The quotient is formed from the real numbers `(volume _).toReal`; both volumes are finite.
  The limit `r → 0` is taken over `r > 0`, as the post says 'Let r>0': the filter `𝓝[>] 0`.

Not stated here: the guesses at the end of the post (no convexity, smoothly embedded
hypersurfaces, class C^2), which the post does not make precise.

The dump of April 2024 used here contained no answers to this question; later answers were not
available.
-/

namespace OMA.S_mo_41063

open MeasureTheory Filter Topology Metric

/-- `H` is a supporting hyperplane of `C` at the point `q`: a hyperplane `{x | ⟪u, x⟫ = a}`
with `u ≠ 0` through `q` such that `C` lies in the closed half-space `{x | ⟪u, x⟫ ≤ a}`. -/
def IsSupportingHyperplaneAt {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ),
    u ≠ 0 ∧ H = {x | inner ℝ u x = a} ∧ q ∈ H ∧ ∀ x ∈ C, inner ℝ u x ≤ a

/-- For a compact convex set `C` in `R^d` with nonempty interior and a unique supporting
hyperplane at each boundary point, and `p` on the boundary of `C`,
`vol (B(p, r) ∩ C) / vol (B(p, r)) → 1/2` as `r → 0+`. -/
theorem main :
    ∀ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact C → Convex ℝ C → (interior C).Nonempty →
      (∀ q ∈ frontier C, ∃! H, IsSupportingHyperplaneAt C q H) →
      ∀ p ∈ frontier C,
        Tendsto (fun r : ℝ => (volume (ball p r ∩ C)).toReal / (volume (ball p r)).toReal)
          (𝓝[>] 0) (𝓝 (1 / 2)) := by
  sorry

end OMA.S_mo_41063
