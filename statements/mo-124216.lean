import Mathlib

/-!
# Algebraicity of the outer boundary of the Mandelbrot set along algebraic rays

Source: https://mathoverflow.net/questions/124216

Let `M` be the Mandelbrot set, and let `λ ∈ M` and `μ ∈ ℂ` be algebraic numbers. Put
`t_{λ,μ} = sup { t ∈ ℝ : λ + t μ ∈ M }`. The question asks whether `t_{λ,μ}` is always an
algebraic number. Since the question asks whether this holds, the statement formalized here is
the affirmative claim; a refutation would be filed as a disproof.

Conventions:
* The Mandelbrot set is the set of `c ∈ ℂ` such that the orbit of `0` under `z ↦ z ^ 2 + c`
  is bounded.
* Algebraic means algebraic over `ℚ` (`IsAlgebraic ℚ`), for complex numbers and for the
  real number `t_{λ,μ}` alike.
* We require `μ ≠ 0`: for `μ = 0` the set `{ t : λ + t μ ∈ M }` is all of `ℝ` (as `λ ∈ M`),
  so the supremum is `+∞` and `t_{λ,μ}` is not a real number; the question implicitly
  assumes `μ ≠ 0`. For `μ ≠ 0` the set contains `0` and is bounded (since `M` is bounded),
  so the supremum `sSup` in `ℝ` is the genuine real supremum.
-/

namespace OMA.S_mo_124216

/-- The Mandelbrot set: parameters `c` for which the orbit of `0` under `z ↦ z ^ 2 + c`
is bounded. -/
def mandelbrot : Set ℂ :=
  {c : ℂ | ∃ R : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ R}

theorem main : ∀ lam mu : ℂ, IsAlgebraic ℚ lam → IsAlgebraic ℚ mu → lam ∈ mandelbrot →
    mu ≠ 0 → IsAlgebraic ℚ (sSup {t : ℝ | lam + (t : ℂ) * mu ∈ mandelbrot}) := by
  sorry

end OMA.S_mo_124216
