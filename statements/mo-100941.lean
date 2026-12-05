import Mathlib

/-!
# Bonnesen's inequality for non-simple curves

Source: https://mathoverflow.net/questions/100941
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

For a simple closed curve in the plane of length `L` that encloses a region `Ω` of area `A`,
Bonnesen's inequality says `L² − 4πA ≥ π² (R_out − R_in)²`, where `R_in` is the supremum of the
radii of the balls contained in `Ω` and `R_out` is the infimum of the radii of the balls that
contain `Ω`. The source asks whether the inequality still holds without the assumption that the
curve is simple, and in particular whether it holds for any connected, rectifiable set. `main`
states the second claim in its affirmative form: for every connected set `K` in the plane of
finite length `L` that encloses a nonempty region `Ω` of area `A`, with the radii of `Ω` as above,
`L² − 4πA ≥ π² (R_out − R_in)²`.

Not stated: the first sub-question, about closed curves that are not simple, where `L` is the
length of the parametrized curve, so that a piece traversed twice counts twice. The image of such
a curve is a connected set whose one-dimensional measure is at most the curve's length, and with
the enclosed region read as below, `main` implies that claim. The two claims are not the same.

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`. The length of `K` is its one-dimensional Hausdorff
  measure `μH[1] K`, and rectifiable is read as `μH[1] K < ∞`. `K` need not be closed.
* The region `K` encloses (the source's `Int`) is `inside K`: the points off `K` whose connected
  component in the complement of `K` is bounded, that is, the union of the bounded components of
  the complement. For a simple closed curve this is its interior in the sense of the Jordan curve
  theorem. `A` is the Lebesgue measure of `inside K`.
* `R_in = sup { r : B_r ⊆ Ω }` over open balls with any centre, and `R_out = inf { R : Ω ⊆ B_R }`
  over closed balls with any centre, both for `Ω = inside K`, as in the source. A connected set of
  finite length is bounded, and then so is `inside K`, so `A`, `R_in` and `R_out` are finite values
  (no junk values of `toReal`, `sSup` or `sInf` occur under the hypotheses).
* The constant is `π²`, as in the source's final text (a comment under the question notes that
  Bonnesen's constant is `π²` rather than `π`).
* Sets that enclose nothing are left out (`inside K` must be nonempty): for them `A = 0` and the
  source's radii are not defined.
* The update at the end of the source adds countably many small circles inside a simple closed
  curve. For small `ε` that set is not connected, so it lies outside the hypotheses of `main`.
-/

namespace OMA.S_mo_100941

open MeasureTheory Real

/-- The region enclosed by `K`: the points off `K` whose connected component in the complement of
`K` is bounded (the union of the bounded components of the complement). -/
def inside (K : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

/-- The inner radius `R_in = sup { r : B_r ⊆ Ω }`. -/
noncomputable def inRadius (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {r : ℝ | ∃ c, Metric.ball c r ⊆ Ω}

/-- The outer radius `R_out = inf { R : Ω ⊆ B_R }`. -/
noncomputable def outRadius (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {R : ℝ | ∃ c, Ω ⊆ Metric.closedBall c R}

/-- Bonnesen's inequality `L² − 4πA ≥ π² (R_out − R_in)²` holds for every connected set of finite
length that encloses a nonempty region. -/
theorem main :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsConnected K → μH[1] K < ⊤ → (inside K).Nonempty →
      π ^ 2 * (outRadius (inside K) - inRadius (inside K)) ^ 2 ≤
        (μH[1] K).toReal ^ 2 - 4 * π * (volume (inside K)).toReal := by
  sorry

end OMA.S_mo_100941
