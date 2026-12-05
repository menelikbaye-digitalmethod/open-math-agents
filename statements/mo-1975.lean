import Mathlib

/-!
# Is a smooth closed surface in Euclidean 3-space rigid?

Source: https://mathoverflow.net/questions/1975

Question (Deane Yang): by Cohn-Vossen's theorem a closed convex surface in Euclidean 3-space
cannot be deformed isometrically, while Connelly found a closed polyhedral surface that can.
Is an arbitrary, not necessarily convex, smooth closed surface in Euclidean 3-space rigid?
`main` states the positive answer: every smooth isometric deformation of a smooth closed
surface only moves it by rigid motions.

Conventions:
* A smooth closed surface is the zero set `S = Φ⁻¹(0)` of a smooth function `Φ : ℝ³ → ℝ` such
  that `S` is nonempty, compact and connected and `dΦ` does not vanish on `S`. Every compact
  connected smooth surface embedded in `ℝ³` is of this form (it separates space, and a smoothed
  signed distance function cuts it out), and every such zero set is one. Connectedness matters:
  the components of a disconnected surface could be moved independently of each other.
* The tangent plane of `S` at `x ∈ S` is the kernel of `dΦ(x)`.
* A smooth isometric deformation of `S` is a family of maps `H t : ℝ³ → ℝ³`, `t ∈ ℝ`, depending
  smoothly on `(t, x)` jointly, with `H 0` the identity on `S`, such that every `H t` preserves
  the first fundamental form of `S`: `‖dH_t(x) v‖ = ‖v‖` for all `x ∈ S` and all tangent
  vectors `v` of `S` at `x`. Smooth families of maps defined on `S` only extend to `ℝ³` (use a
  tubular neighbourhood), so this is no restriction. Every `H t` is then an isometric immersion
  of `S`; a nontrivial deformation through immersions gives one through embeddings (restart it
  at the last time at which it is congruent), so the two versions of the question agree.
* The deformation is trivial when every `H t` agrees on `S` with an isometry of `ℝ³`.
* Deformations are smooth in `t` as well. The question is about smooth (at least `C²`)
  surfaces and deformations: by Kuiper's `C¹` isometric embedding theorem no smooth closed
  surface is rigid among `C¹` deformations.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_1975

open scoped ContDiff

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `Φ` cuts out a smooth closed surface `Φ⁻¹(0)`: `Φ` is smooth, its zero set is nonempty,
compact and connected, and the differential of `Φ` does not vanish on it. -/
def IsSmoothClosedSurface (Φ : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ IsCompact (Φ ⁻¹' {0}) ∧ IsConnected (Φ ⁻¹' {0}) ∧
    ∀ x ∈ Φ ⁻¹' {0}, fderiv ℝ Φ x ≠ 0

/-- `H` is a smooth isometric deformation of the surface `Φ⁻¹(0)`: it is smooth in `(t, x)`,
`H 0` is the identity on the surface, and every `H t` preserves the length of every tangent
vector of the surface. -/
def IsIsometricDeformation (Φ : E3 → ℝ) (H : ℝ → E3 → E3) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × E3 => H p.1 p.2) ∧ (∀ x ∈ Φ ⁻¹' {0}, H 0 x = x) ∧
    ∀ t : ℝ, ∀ x ∈ Φ ⁻¹' {0}, ∀ v : E3, fderiv ℝ Φ x v = 0 →
      ‖fderiv ℝ (H t) x v‖ = ‖v‖

theorem main :
    ∀ (Φ : E3 → ℝ) (H : ℝ → E3 → E3), IsSmoothClosedSurface Φ → IsIsometricDeformation Φ H →
      ∀ t : ℝ, ∃ A : E3 ≃ᵃⁱ[ℝ] E3, ∀ x ∈ Φ ⁻¹' {0}, H t x = A x := by
  sorry

end OMA.S_mo_1975
