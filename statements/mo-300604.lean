import Mathlib

/-!
# Almost monochromatic point sets

Source: https://mathoverflow.net/questions/300604
Credit: @JeremyDevs

Question (MathOverflow 300604). Is there always an almost monochromatic copy (homothetic or
isometric) of any finite `(S, s₀)` with `s₀ ∉ conv(S)` in a non-monochromatic finite coloring of
`ℝ^d`? Here an almost monochromatic copy of `(S, s₀)` is a copy in which all points of `S` get
the same color while `s₀` gets a different color.

`main` states that the answer is no, in every dimension `d ≥ 1`.

Conventions:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`; a finite coloring is a map `c` to `Fin k`, and it is
  non-monochromatic when two points get different colors.
* `S` is a `Finset`, and `conv(S)` is `convexHull ℝ S`.
* A copy of `(S, s₀)` is the image under a map `f` that is either a homothety
  `x ↦ a • x + b` with `a ≠ 0` (any nonzero real ratio is allowed) or an isometry of `ℝ^d`.
  The copy is almost monochromatic when `c ∘ f` is constant on `S` and `c (f s₀)` differs from
  the color of every point of `f '' S`.
-/

namespace OMA.S_mo_300604

/-- For every `d ≥ 1` there is a non-monochromatic finite coloring of `ℝ^d` and a finite
configuration `(S, s₀)` with `s₀ ∉ conv S` that has no almost monochromatic homothetic or
isometric copy. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ¬ ∀ (k : ℕ) (c : EuclideanSpace ℝ (Fin d) → Fin k),
    (∃ x y, c x ≠ c y) →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))) (s₀ : EuclideanSpace ℝ (Fin d)),
      s₀ ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ((∃ a : ℝ, a ≠ 0 ∧ ∃ b : EuclideanSpace ℝ (Fin d), ∀ x, f x = a • x + b) ∨
          Isometry f) ∧
        (∀ s ∈ S, ∀ t ∈ S, c (f s) = c (f t)) ∧ ∀ s ∈ S, c (f s₀) ≠ c (f s) := by
  sorry

end OMA.S_mo_300604
