import Mathlib

/-!
# The minimum distance along an orbit of a free isometric action on a sphere

Source: https://mathoverflow.net/questions/288103
Credit: @xor2k

Title of the post: 'On the minimum distance along an orbit'

The post, quoted (formulas transcribed to plain text):

'Let Gamma be a nontrivial group of isometries of S^n, n >= 2, acting properly discontinuously.
For p in S^n, define
r(p) = min_{g in Gamma minus {e}} d(p, g(p)),
that is, r(p) is the minimum distance to p of a point in its orbit. As the sphere is a homogeneous
manifold, I expect r to be a constant function, although I couldn't prove it. Any thoughts on it?'

The April 2024 data dump contains no answer to this question; later answers were not available.

`main` is the expectation of the post as a claim: for every such `Gamma`, the function `r` is
constant on the sphere. The claim is false (lens spaces), so the companion file is a disproof.

Reading choices.
* `S^n` is the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))` with its round metric: the distance
  of two unit vectors `p`, `q` is the angle `Real.arccos ⟪p, q⟫`. (The chordal distance `‖p - q‖`
  is an increasing function of the angle, so `r` is constant for one iff it is for the other.)
* The isometries of the round sphere are exactly the restrictions of the linear isometries of the
  ambient space (the orthogonal group), so `Gamma` is a subgroup of the group of linear isometric
  equivalences of `EuclideanSpace ℝ (Fin (n + 1))`.
* 'acting properly discontinuously' is read in the classical sense of covering space theory (every
  point has a neighbourhood disjoint from all its other translates). On the compact sphere this
  holds iff `Gamma` is finite and acts freely, which is what is assumed: `Gamma` is a finite set
  and no element other than the identity fixes a point of the sphere. Freeness must be part of the
  reading: with fixed points allowed `r` vanishes exactly at the fixed points and the claim fails
  for trivial reasons (a reflection).
* 'nontrivial' is `Gamma ≠ ⊥`. Then the set of values `d(p, g(p))`, `g` in `Gamma` minus the
  identity, is finite and nonempty, its minimum exists and equals its infimum, and `r` is defined
  with `sInf`.
* 'r is a constant function': `r p = r q` for all points `p`, `q` of the sphere.
-/

namespace OMA.S_mo_288103

open scoped RealInnerProductSpace

/-- The ambient Euclidean space of the sphere `S^n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- `r(p)`: the least angular distance from `p` to `g p`, over the elements `g ≠ 1` of `Γ`. -/
noncomputable def r {n : ℕ} (Γ : Subgroup (E n ≃ₗᵢ[ℝ] E n)) (p : E n) : ℝ :=
  sInf {d : ℝ | ∃ g ∈ Γ, g ≠ 1 ∧ d = Real.arccos ⟪p, g p⟫}

/-- For every `n ≥ 2` and every nontrivial finite group `Γ` of linear isometries acting freely on
the unit sphere `S^n`, the function `r` is constant on the sphere. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ Γ : Subgroup (E n ≃ₗᵢ[ℝ] E n),
      Γ ≠ ⊥ → (Γ : Set (E n ≃ₗᵢ[ℝ] E n)).Finite →
      (∀ g ∈ Γ, ∀ p ∈ Metric.sphere (0 : E n) 1, g p = p → g = 1) →
      ∀ p ∈ Metric.sphere (0 : E n) 1, ∀ q ∈ Metric.sphere (0 : E n) 1, r Γ p = r Γ q := by
  sorry

end OMA.S_mo_288103
