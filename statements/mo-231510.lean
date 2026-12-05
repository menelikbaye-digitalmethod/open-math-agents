import Mathlib

/-!
# A volume-preserving Hartman–Grobman theorem

Source: https://mathoverflow.net/questions/231510

Question: by the Hartman–Grobman theorem, a `C¹` germ of diffeomorphism `f` of `ℝⁿ` at a fixed
point `x` whose differential `Df(x)` is hyperbolic is `C⁰`-conjugate to its differential: there is
a germ of homeomorphism `h` with `h ∘ f ∘ h⁻¹ = Df(x)`. If `f` preserves the standard volume, can
one find a conjugating map `h` that preserves volume? `main` states that one can.

Conventions:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`. A linear map is hyperbolic
  when no complex root of its characteristic polynomial has modulus `1`.
* `f` is `C¹` near `x` (`ContDiffAt ℝ 1`), fixes `x`, and preserves volume near `x`: some
  neighborhood `U` of `x` has `vol (f(S)) = vol (S)` for every measurable `S ⊆ U`. This forces
  `|det Df(x)| = 1`, so `Df(x)` is invertible and `f` is a germ of diffeomorphism at `x`.
* The germ of homeomorphism `h` is an `OpenPartialHomeomorph` (a homeomorphism between open sets)
  whose source contains `x`, with `h(x) = 0`. It preserves volume when `vol (h(S)) = vol (S)` for
  every measurable `S` in its source. The germ identity `h ∘ f ∘ h⁻¹ = Df(x)` is the equation
  `h (f y) = Df(x) (h y)` for every `y` such that `y` and `f y` lie in the source of `h`; it holds
  on a neighborhood of `x`, and conversely a conjugacy on a neighborhood of `x` gives one of this
  form after shrinking the source.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_231510

open MeasureTheory Topology

/-- A linear endomorphism `A` of `ℝⁿ` is hyperbolic: no complex root of its characteristic
polynomial has modulus `1`. -/
def IsHyperbolic {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → Polynomial.aeval z (LinearMap.charpoly A.toLinearMap) ≠ 0

theorem main :
    ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ 1 f x → f x = x → IsHyperbolic (fderiv ℝ f x) →
      (∃ U ∈ 𝓝 x, ∀ S ⊆ U, MeasurableSet S → volume (f '' S) = volume S) →
        ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          x ∈ h.source ∧ h x = 0 ∧
            (∀ S ⊆ h.source, MeasurableSet S → volume (h '' S) = volume S) ∧
            ∀ y ∈ h.source, f y ∈ h.source → h (f y) = fderiv ℝ f x (h y) := by
  sorry

end OMA.S_mo_231510
