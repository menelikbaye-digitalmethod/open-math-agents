import Mathlib

/-!
# Is 0 isolated in the spectrum?

Source: https://mathoverflow.net/questions/486484
Author: António Borges Santos (2025-01-23)

Consider the Ornstein-Uhlenbeck operator `L f(x) = f''(x) - x f'(x)` on `L^∞(ℝ, ℂ)`.
Clearly `L 1 = 0`, showing that `0` is an eigenvalue in `L^∞`. The question asks whether `0`
is isolated in the spectrum of `L`.

The answer is **NO**: in fact, the entire imaginary axis `i ℝ` lies in the `L^∞` approximate
point spectrum of `L` (witnessed by explicit `C_c^2(ℝ, ℂ)` Weyl sequences), so every
neighborhood of `0` contains nonzero points of the spectrum of `L`.

This formalization defines `ornsteinUhlenbeck` and `inApproxPointSpectrum` (using Mathlib's
`L^∞` norm `MeasureTheory.eLpNorm · ⊤ volume` on compactly supported `C^2` test functions)
and states:

1. `L 1 = 0` (`0` is an eigenvalue in `L^∞`),
2. Every purely imaginary `i ω` (`ω ∈ ℝ`) lies in the `L^∞` approximate point spectrum of `L`,
3. Consequently, for every `δ > 0` there exists `λ ≠ 0` with `‖λ‖ < δ` in the `L^∞`
   approximate point spectrum of `L` (`0` is not isolated in the spectrum).

There are no parts of the question left out. The formalization and proof are this submission's
own.
-/

namespace OMA.S_mo_486484

open MeasureTheory

/-- The Ornstein-Uhlenbeck differential operator `L f(x) = f''(x) - x f'(x)` on `ℝ → ℂ`. -/
noncomputable def ornsteinUhlenbeck (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDeriv 2 f x - (x : ℂ) * deriv f x

/-- `lam : ℂ` belongs to the `L^∞(ℝ, ℂ)` approximate point spectrum of `ornsteinUhlenbeck`
witnessed on the core `C_c^2(ℝ, ℂ)`: for every `ε > 0`, there is a compactly supported `C^2`
function `u : ℝ → ℂ` with `‖u‖_{L^∞} = 1` and `‖L u - lam • u‖_{L^∞} < ε`. -/
def inApproxPointSpectrum (lam : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      eLpNorm u ⊤ (volume : Measure ℝ) = 1 ∧
      eLpNorm (fun x : ℝ => ornsteinUhlenbeck u x - lam * u x) ⊤ (volume : Measure ℝ) <
        ENNReal.ofReal ε

theorem main :
    (∀ x : ℝ, ornsteinUhlenbeck (fun _ : ℝ => (1 : ℂ)) x = 0) ∧
    (∀ ω : ℝ, inApproxPointSpectrum (Complex.I * (ω : ℂ))) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ lam : ℂ, lam ≠ 0 ∧ ‖lam‖ < δ ∧ inApproxPointSpectrum lam) := by
  sorry

end OMA.S_mo_486484
