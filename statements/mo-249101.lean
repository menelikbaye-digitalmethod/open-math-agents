import Mathlib

/-!
# Fourier series and regular distribution

Formalizes MathOverflow question 249101: if $K$ is a distribution on the torus
$\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$ such that
$\sum_{n=-\infty}^{\infty} |K(e_n)|^2 < \infty$ where $e_n(t) = e^{int}$ is the
Fourier basis, then $K$ is a regular distribution given by some $f \in L^2(\mathbb{T})$,
i.e., $K(g) = \int_{\mathbb{T}} f g$ for all smooth functions $g \in C^\infty(\mathbb{T})$.

Source: https://mathoverflow.net/questions/249101
Credit: @CydeWeys
-/

namespace OMA.S_mo_249101

open MeasureTheory AddCircle

/-- The one-dimensional torus `ℝ / 2πℤ`. -/
abbrev Torus : Type := AddCircle (2 * Real.pi)

/-- A complex-valued function on `Torus` is smooth (`C^∞`) when its periodic lift to `ℝ`
is `ContDiff ℝ (⊤ : ℕ∞)`. -/
def SmoothOnTorus (g : Torus → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g (t : Torus))

/-- A complex-valued distribution on the torus `Torus`, i.e., a `ℂ`-linear functional on
smooth functions `C^∞(Torus)` continuous with respect to some finite `C^m` seminorm. -/
structure TorusDistribution where
  toFun : (Torus → ℂ) → ℂ
  map_add' : ∀ f g, SmoothOnTorus f → SmoothOnTorus g → toFun (f + g) = toFun f + toFun g
  map_smul' : ∀ (c : ℂ) f, SmoothOnTorus f → toFun (c • f) = c * toFun f
  continuous' : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ f, SmoothOnTorus f →
      ‖toFun f‖ ≤ C * ∑ j ∈ Finset.range (m + 1),
        ⨆ t : ℝ, ‖iteratedDeriv j (fun x : ℝ => f (x : Torus)) t‖

instance : CoeFun TorusDistribution (fun _ => (Torus → ℂ) → ℂ) :=
  ⟨TorusDistribution.toFun⟩

/-- A distribution `K` on the torus `ℝ / 2πℤ` whose Fourier coefficients `K(e_n)` are
square-summable is regular, i.e., represented by integration against an `L^2` function. -/
theorem main :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∀ K : TorusDistribution,
      Summable (fun n : ℤ => ‖K (fourier (T := 2 * Real.pi) n)‖ ^ 2) →
        ∃ f : Lp ℂ 2 (haarAddCircle : Measure Torus),
          ∀ g : Torus → ℂ, SmoothOnTorus g →
            K g = ∫ t : Torus, f t * g t ∂haarAddCircle := by
  sorry

end OMA.S_mo_249101
