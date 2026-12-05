import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# 1D inhomogeneous linear Schrödinger equation

Source: https://mathoverflow.net/questions/236354/1d-inhomogeneous-linear-schrodinger-equation
(Sriram Nagaraj, 15 April 2016; CC BY-SA 3.0).
Credit: @dzako

Question: Consider the 1D inhomogeneous linear Schrödinger equation
  `i u_t - u_xx = f` on `[0, L] × [0, T]`
with Dirichlet boundary conditions `u(0, t) = u(L, t) = 0` and zero initial data `u(x, 0) = 0`
(with finite time horizon `t ∈ [0, T]`, as clarified by the author in the comments).
Is it possible to control the space-time `L²` norm `‖u_x‖_{L²((0,L)×(0,T))}` by `‖f‖_{L²((0,L)×(0,T))}`,
i.e., does there exist a constant `C` (depending only on `L` and `T`) such that
`‖u_x‖_{L²((0,L)×(0,T))} ≤ C ‖f‖_{L²((0,L)×(0,T))}` for all smooth solutions `(u, f)`?

Conventions:
* `u, f : ℝ × ℝ → ℂ` are smooth (`C^∞`) complex-valued functions of `(x, t)`.
* Partial derivatives are defined as `ut u x t = ∂_t u(x, t)`, `ux u x t = ∂_x u(x, t)`, and
  `uxx u x t = ∂_x² u(x, t)` via `deriv`.
* Space-time `L²` norms on `[0, L] × [0, T]` are expressed via iterated interval integrals:
  `‖g‖_{L²} = √(∫ t in 0..T, ∫ x in 0..L, ‖g(x, t)‖²)`.
* `main` states the affirmative answer: for all `L > 0` and `T > 0`, there exists `C : ℝ` such that
  every smooth pair `(u, f)` solving `i u_t - u_xx = f` on `[0, L] × [0, T]` with
  `u(0, t) = u(L, t) = 0` and `u(x, 0) = 0` satisfies `‖u_x‖_{L²} ≤ C ‖f‖_{L²}`.
-/

namespace OMA.S_mo_236354

open scoped ContDiff

/-- Time partial derivative `∂_t u(x, t)`. -/
noncomputable def ut (u : ℝ × ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s : ℝ => u (x, s)) t

/-- Space partial derivative `∂_x u(x, t)`. -/
noncomputable def ux (u : ℝ × ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y : ℝ => u (y, t)) x

/-- Second space partial derivative `∂_x² u(x, t)`. -/
noncomputable def uxx (u : ℝ × ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y : ℝ => ux u y t) x

/-- Space-time `L²` norm `√(∫ t in 0..T, ∫ x in 0..L, ‖g(x, t)‖²)`. -/
noncomputable def spaceTimeL2 (L T : ℝ) (g : ℝ × ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, ‖g (x, t)‖ ^ 2)

/-- Affirmative answer to MathOverflow 236354: on `[0, L] × [0, T]`, the space-time `L²` norm of
`u_x` is controlled by a constant multiple of the space-time `L²` norm of `f` for smooth solutions
of `i u_t - u_xx = f` with `u(0, t) = u(L, t) = 0` and `u(x, 0) = 0`. -/
theorem main :
    ∀ (L T : ℝ), 0 < L → 0 < T →
      ∃ C : ℝ, ∀ (u f : ℝ × ℝ → ℂ),
        ContDiff ℝ ∞ u →
        ContDiff ℝ ∞ f →
        (∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
          Complex.I * ut u x t - uxx u x t = f (x, t)) →
        (∀ t ∈ Set.Icc 0 T, u (0, t) = 0 ∧ u (L, t) = 0) →
        (∀ x ∈ Set.Icc 0 L, u (x, 0) = 0) →
        spaceTimeL2 L T (fun p => ux u p.1 p.2) ≤ C * spaceTimeL2 L T f := by
  sorry

end OMA.S_mo_236354
