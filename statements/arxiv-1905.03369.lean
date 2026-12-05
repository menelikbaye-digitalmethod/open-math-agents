import Mathlib

/-!
# Miura transformation: solutions of mKdV give solutions of KdV

Source: https://arxiv.org/abs/1905.03369 (A. Minakov, On the solution of the Zakharov-Shabat system,
which arises in the analysis of the largest real eigenvalue in the real Ginibre ensemble, Section 8
(One-pager on modified Korteweg-de Vries equation), also used in Section 1 for `u = q^2 - q_x`)

> The (defocusing) MKdV equation, $q=q(x,t),$ $q_t-6q^2q_x+q_{xxx} = 0$ [...]
> Functions $u(x,t) = q^2-q_x,$ $\widehat u = q^2+q_x$ are solutions to KdV

where KdV is (Section 7) $u_t(x,t)-6u(x,t)\,u_x(x,t)+u_{xxx}(x,t)=0$.

What is stated: for every smooth (`C^∞`) real function `q(x, t)` on `ℝ × ℝ` that solves the defocusing
mKdV equation at every point, both `u = q^2 - q_x` and `û = q^2 + q_x` solve the KdV equation at every
point. This is the part of the remark about the equations themselves; the claims about the spectral
functions `a, b, R` are not stated here.

Conventions: `q x t` is `q(x, t)`; smoothness is `ContDiff ℝ ∞` of `(x, t) ↦ q x t` on `ℝ × ℝ`.
Partial derivatives are one-variable derivatives with the other variable frozen:
`dx f x t = ∂f/∂x (x, t)`, `dt f x t = ∂f/∂t (x, t)`, `dxxx f x t = ∂³f/∂x³ (x, t)` (via `deriv` and
`iteratedDeriv`).
-/

namespace OMA.S_arxiv_1905_03369

/-- `∂f/∂x (x, t)`. -/
noncomputable def dx (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y => f y t) x

/-- `∂f/∂t (x, t)`. -/
noncomputable def dt (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s => f x s) t

/-- `∂³f/∂x³ (x, t)`. -/
noncomputable def dxxx (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := iteratedDeriv 3 (fun y => f y t) x

/-- `q` solves the defocusing mKdV equation `q_t - 6 q^2 q_x + q_xxx = 0` everywhere. -/
def IsMKdV (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, dt q x t - 6 * q x t ^ 2 * dx q x t + dxxx q x t = 0

/-- `u` solves the KdV equation `u_t - 6 u u_x + u_xxx = 0` everywhere. -/
def IsKdV (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, dt u x t - 6 * u x t * dx u x t + dxxx u x t = 0

theorem main : ∀ q : ℝ → ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2) → IsMKdV q →
    IsKdV (fun x t => q x t ^ 2 - dx q x t) ∧ IsKdV (fun x t => q x t ^ 2 + dx q x t) := by
  sorry

end OMA.S_arxiv_1905_03369
