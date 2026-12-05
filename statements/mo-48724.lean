import Mathlib

/-!
# Convergence of centered finite differences for a nonlinear boundary-value ODE

Source: https://mathoverflow.net/questions/48724 (John Jiang).
Credit: @matteson

This states the convergence question under the explicitly permitted assumption
of a unique twice differentiable solution. Uniqueness means equality on [0,1],
not equality of arbitrary extensions outside the interval. Derivatives at the
endpoints are one-sided. Lipschitz continuity is required only on R × [0,1].
There are n+1 equal subintervals, including both prescribed boundary values.
The assertion concerns every family of exact discrete solutions; it does not
assume convergence of a Newton iteration or add a small Lipschitz constant.
The source's additional question about nonunique continuous solutions gives
no particular convergence claim and is not assigned an invented answer here.
-/

namespace OMA.S_mo_48724

def IsSolution (f : ℝ → ℝ → ℝ) (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = a ∧ y 1 = b ∧
    ∃ v : ℝ → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (v x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v (f (y x) x) (Set.Icc 0 1) x

def IsDiscreteSolution (f : ℝ → ℝ → ℝ) (a b : ℝ)
    (n : ℕ) (u : ℕ → ℝ) : Prop :=
  u 0 = a ∧ u (n + 1) = b ∧
    ∀ i : ℕ, 0 < i → i < n + 1 →
      u (i + 1) - 2 * u i + u (i - 1) =
        (1 / (n + 1 : ℝ)) ^ 2 * f (u i) ((i : ℝ) / (n + 1 : ℝ))

noncomputable def maxError (y : ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  (Finset.range (n + 2)).sup' (by simp)
    (fun i => |y ((i : ℝ) / (n + 1 : ℝ)) - u i|)

theorem main :
    ∀ (f : ℝ → ℝ → ℝ),
    (∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ => f p.1 p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) →
    ∀ (a b : ℝ) (y : ℝ → ℝ), IsSolution f a b y →
    (∀ z : ℝ → ℝ, IsSolution f a b z → Set.EqOn z y (Set.Icc 0 1)) →
    ∀ u : ℕ → ℕ → ℝ, (∀ n, IsDiscreteSolution f a b n (u n)) →
      Filter.Tendsto (fun n => maxError y n (u n)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_48724
