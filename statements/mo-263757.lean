import Mathlib

/-!
# Uniqueness of 1-dimensional heat-equation with dynamic boundary condition

Source: https://mathoverflow.net/questions/263757
Credit: @dzako

Given initial conditions $v(0) \ge 0$ and $u(0, x) \ge 0$, consider the coupled 1D heat equation
on the half-line with a time-varying Robin boundary condition at the origin:
$$
\begin{aligned}
u_t(t, x) &= \tfrac{1}{2} u_{xx}(t, x) + v(t) u_x(t, x), \qquad x > 0, \\
u_x(t, 0) &= 2 v(t) u(t, 0), \\
\frac{d}{dt} v(t) &= \tfrac{1}{2} u(t, 0).
\end{aligned}
$$
We formalize classical $C^{1,2}$ solutions $(u(t, x), v(t))$ on $[0, T] \times [0, \infty)$ with
at most exponential spatial growth $|u(t, x)| + |u_x(t, x)| \le M e^{A x}$ (covering all
bounded, $L^2$, and polynomial-growth classical solutions) and state that:
1. Initial data $(u(0, \cdot), v(0))$ uniquely determine $(u(t, x), v(t))$ on
   $[0, T] \times [0, \infty)$;
2. Nonnegative initial data $v(0) \ge 0$ and $u(0, x) \ge 0$ ($x \ge 0$) preserve nonnegativity
   $u(t, x) \ge 0$ and monotonicity $v(t) \ge v(0) \ge 0$ for all $t \in [0, T]$ and $x \ge 0$.
-/

namespace OMA.S_mo_263757

/-- A classical $C^{1,2}$ solution $(u(t, x), v(t))$ on $[0, T] \times [0, \infty)$ of the coupled
1D heat equation with dynamic Robin boundary condition at $x = 0$, having at most exponential
spatial growth $|u(t, x)| + |u_x(t, x)| \le M e^{A x}$. -/
def IsClassicalSolution (T : ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∃ (ut ux uxx : ℝ → ℝ → ℝ),
    ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
    ContinuousOn v (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s => u s x) (ut t x) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun y => u t y) (ux t x) (Set.Ici 0) x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y => ux t y) (uxx t x) x) ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt v ((1 / 2 : ℝ) * u t 0) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioi (0 : ℝ),
      ut t x = (1 / 2 : ℝ) * uxx t x + v t * ux t x) ∧
    (∀ t ∈ Set.Icc 0 T, ux t 0 = 2 * v t * u t 0) ∧
    (∃ M A : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      |u t x| + |ux t x| ≤ M * Real.exp (A * x))

/-- Uniqueness and positivity preservation for classical solutions of the 1D heat equation with
dynamic Robin boundary condition on $[0, T] \times [0, \infty)$. -/
theorem main :
    (∀ (T : ℝ), 0 < T →
      ∀ (u₁ u₂ : ℝ → ℝ → ℝ) (v₁ v₂ : ℝ → ℝ),
        IsClassicalSolution T u₁ v₁ →
        IsClassicalSolution T u₂ v₂ →
        v₁ 0 = v₂ 0 →
        (∀ x ∈ Set.Ici (0 : ℝ), u₁ 0 x = u₂ 0 x) →
        (∀ t ∈ Set.Icc 0 T, v₁ t = v₂ t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), u₁ t x = u₂ t x)) ∧
    (∀ (T : ℝ), 0 < T →
      ∀ (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
        IsClassicalSolution T u v →
        0 ≤ v 0 →
        (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u 0 x) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u t x) ∧
        (∀ t ∈ Set.Icc 0 T, v 0 ≤ v t)) := by
  sorry

end OMA.S_mo_263757
