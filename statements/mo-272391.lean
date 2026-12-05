import Mathlib

/-!
# Can a closed rectifiable curve be 'bad' in all directions?

Source: https://mathoverflow.net/questions/272391
Credit: @xor2k

The question (MathOverflow 272391) reads:
  How can one tell whether a point P not on a closed rectifiable curve C is inside or outside C?
  [...]
  Now, if C is merely rectifiable then it's not clear that the number of intersections between C
  and R is going to be finite. Thus the questions:
  Is it possible for a rectifiable curve C and a point P be in such position that for a ray R the
  number of intersections between C and R will be infinite (apart of line segments of C lying on
  R)?
  Is it possible for the above travesty to happen for every ray R from a fixed point P?

What is stated: the answer YES to the first question. The second question (every ray from P) is
not stated here.

Conventions and reading choices:
* The plane is `ℂ` with its Euclidean metric. A closed rectifiable curve is a map `γ : ℝ → ℂ`
  continuous on a parameter interval `[a, b]` with `a < b`, `γ a = γ b`, and finite length, that
  is finite variation `eVariationOn γ (Icc a b)`. As in the first sentence of the post, which
  asks about inside and outside, the curve is closed and simple: `γ` is injective on the
  half-open parameter interval `[a, b)`. `C` is its image `γ '' Icc a b`, and `P` is not on `C`.
* A ray from `P` is the set of the points `P + s v` with `s ≥ 0` for a direction `v ≠ 0`.
* Apart of line segments of C lying on R: only the points of `C ∩ R` that lie on no
  non-degenerate segment contained in `C ∩ R` are counted (`isolatedHits`); there must be
  infinitely many of them.
-/

namespace OMA.S_mo_272391

open Set

/-- The ray from `P` in the direction `v`: the points `P + s v` with `s ≥ 0`. -/
def ray (P v : ℂ) : Set ℂ := {z | ∃ s : ℝ, 0 ≤ s ∧ z = P + (s : ℂ) * v}

/-- The intersection points of `C` and `R` apart from line segments of `C` lying on `R`: the
points of `C ∩ R` that lie on no non-degenerate segment contained in `C ∩ R`. -/
def isolatedHits (C R : Set ℂ) : Set ℂ :=
  {z | z ∈ C ∩ R ∧ ¬ ∃ x y : ℂ, x ≠ y ∧ z ∈ segment ℝ x y ∧ segment ℝ x y ⊆ C ∩ R}

/-- There are a closed rectifiable curve `C`, a point `P` not on `C` and a ray `R` from `P` such
that `C` and `R` meet in infinitely many points not lying on segments of `C` inside `R`. -/
theorem main : ∃ (γ : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧
    Set.InjOn γ (Set.Ico a b) ∧ eVariationOn γ (Icc a b) ≠ ⊤ ∧ ∃ P : ℂ, P ∉ γ '' Icc a b ∧
    ∃ v : ℂ, v ≠ 0 ∧ (isolatedHits (γ '' Icc a b) (ray P v)).Infinite := by
  sorry

end OMA.S_mo_272391
