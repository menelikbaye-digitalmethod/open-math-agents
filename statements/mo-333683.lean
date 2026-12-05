import Mathlib

/-!
# Space derivative of flow of ODE with monotone source

Source: https://mathoverflow.net/questions/333683 (Jay, 10 June 2019).

Consider the 1D initial value problem
$$\partial_t \Phi(t, x) = f(t, \Phi(t, x)) \quad (t \ge 0), \qquad \Phi(0, x) = x \quad (x \in \mathbb{R}),$$
where $y \mapsto f(t, y)$ is non-increasing (`Antitone`) in the second variable without assuming
Lipschitz continuity or differentiability of $f$.

We formalize five main results answering the question:
1. Forward uniqueness, comparison principle, order preservation, 1-Lipschitz space contraction,
   difference-quotient monotonicity in time, derivative bounds $0 \le \partial_x \Phi(t, x) \le 1$,
   and the exponential dissipative refinement when $f(t, \cdot)$ is $\mu(t)$-strongly decreasing.
2. Semigroup property and exact non-smooth autonomous space-derivative formula: if $f : \mathbb{R} \to \mathbb{R}$
   is continuous and non-increasing, then at every $x$ with $f(x) \ne 0$ and every $t \ge 0$,
   $\Phi(t, \cdot)$ is differentiable at $x$ with exact derivative
   $\partial_x \Phi(t, x) = f(\Phi(t, x)) / f(x)$ (requiring no differentiability of $f$).
3. Extension to separable non-autonomous equations $f(t, y) = g(t) h(y)$ with $g \ge 0$ continuous
   and $h$ continuous non-increasing.
4. Classical smooth variational exponential formula: when $w(t) = \partial_x \Phi(t, x)$ solves the
   variational ODE $w'(s) = \mathrm{df}_y(s) w(s)$ with $w(0) = 1$ and $\mathrm{df}_y \le 0$ continuous,
   $w(t) = \exp(\int_0^t \mathrm{df}_y(s)\,ds) \in (0, 1]$.
5. Canonical non-Lipschitz monotone coalescence example $f(y) = -2\,\mathrm{sgn}(y)\sqrt{|y|}$:
   explicit global monotone flow $\Phi$, non-Lipschitzness near $0$, finite-time coalescence on
   $[-t^2, t^2]$ where $\partial_x \Phi(t, x) = 0$, and exact agreement of the direct derivative
   $1 - t/\sqrt{|x|}$, the autonomous ratio $f(\Phi(t, x))/f(x)$, and the variational exponential
   formula for $|x| > t^2$.
-/

open Filter Topology

namespace OMA.S_mo_333683

/-- A global forward flow `Φ : ℝ → ℝ → ℝ` for the 1D ODE `∂_t Φ(t, x) = f(t, Φ(t, x))`,
`Φ(0, x) = x`, with monotone non-increasing source `f(t, ·)`. -/
def IsMonotoneFlow (f : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Antitone (f t)) ∧
  (∀ x, Φ 0 x = x) ∧
  (∀ x t, 0 ≤ t → HasDerivAt (fun s => Φ s x) (f t (Φ t x)) t)

/-- Canonical non-Lipschitz strictly decreasing source `y ↦ -2 * sign(y) * √|y|`. -/
noncomputable def sqrtSource (y : ℝ) : ℝ :=
  if 0 ≤ y then -2 * Real.sqrt y else 2 * Real.sqrt (-y)

/-- Explicit global flow of `y' = sqrtSource y` exhibiting finite-time coalescence at `0`. -/
noncomputable def sqrtFlow (t x : ℝ) : ℝ :=
  if 0 ≤ x then (max 0 (Real.sqrt x - t)) ^ 2 else -(max 0 (Real.sqrt (-x) - t)) ^ 2

/-- Complete space-derivative theory for 1D ODE flows with monotone non-increasing source. -/
theorem main :
    -- (1) Uniqueness, comparison, 1-Lipschitz contraction, derivative bound, dissipative refinement
    ((∀ (f : ℝ → ℝ → ℝ) (y₁ y₂ : ℝ → ℝ),
        (∀ t, 0 ≤ t → Antitone (f t)) →
        (∀ t, 0 ≤ t → HasDerivAt y₁ (f t (y₁ t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt y₂ (f t (y₂ t)) t) →
        (∀ t, 0 ≤ t → |y₂ t - y₁ t| ≤ |y₂ 0 - y₁ 0|) ∧
        (y₁ 0 = y₂ 0 → ∀ t, 0 ≤ t → y₁ t = y₂ t) ∧
        (y₁ 0 ≤ y₂ 0 → ∀ t, 0 ≤ t → y₁ t ≤ y₂ t)) ∧
      (∀ (f Φ : ℝ → ℝ → ℝ), IsMonotoneFlow f Φ →
        (∀ x₁ x₂ s t, x₁ ≤ x₂ → 0 ≤ s → s ≤ t →
          0 ≤ Φ t x₂ - Φ t x₁ ∧ Φ t x₂ - Φ t x₁ ≤ Φ s x₂ - Φ s x₁ ∧
            Φ s x₂ - Φ s x₁ ≤ x₂ - x₁) ∧
        (∀ t x d, 0 ≤ t → HasDerivAt (Φ t) d x → 0 ≤ d ∧ d ≤ 1) ∧
        (∀ μ : ℝ → ℝ, ContinuousOn μ (Set.Ici 0) →
          (∀ t, 0 ≤ t → ∀ y₁ y₂, y₁ ≤ y₂ → f t y₂ - f t y₁ ≤ -(μ t) * (y₂ - y₁)) →
          (∀ x₁ x₂ t, x₁ ≤ x₂ → 0 ≤ t →
            0 ≤ Φ t x₂ - Φ t x₁ ∧
            Φ t x₂ - Φ t x₁ ≤ (x₂ - x₁) * Real.exp (-(∫ s in (0 : ℝ)..t, μ s))) ∧
          (∀ t x d, 0 ≤ t → HasDerivAt (Φ t) d x →
            0 ≤ d ∧ d ≤ Real.exp (-(∫ s in (0 : ℝ)..t, μ s)))))) ∧
    -- (2) Autonomous semigroup property and exact non-smooth space-derivative formula
    (∀ (f : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
        Continuous f → IsMonotoneFlow (fun _ => f) Φ →
        (∀ t s x, 0 ≤ t → 0 ≤ s → Φ (t + s) x = Φ t (Φ s x)) ∧
        (∀ t x, 0 ≤ t → f x ≠ 0 → HasDerivAt (Φ t) (f (Φ t x) / f x) x)) ∧
    -- (3) Exact separable non-autonomous space-derivative formula
    (∀ (g h : ℝ → ℝ) (Φ_h : ℝ → ℝ → ℝ),
        Continuous g → (∀ t, 0 ≤ t → 0 ≤ g t) →
        Continuous h → IsMonotoneFlow (fun _ => h) Φ_h →
        let Φ : ℝ → ℝ → ℝ := fun t x => Φ_h (∫ s in (0 : ℝ)..t, g s) x
        IsMonotoneFlow (fun t y => g t * h y) Φ ∧
        ∀ t x, 0 ≤ t → h x ≠ 0 → HasDerivAt (Φ t) (h (Φ t x) / h x) x) ∧
    -- (4) Classical smooth variational exponential formula
    (∀ (t : ℝ) (w df_y : ℝ → ℝ),
        0 ≤ t → ContinuousOn df_y (Set.Icc 0 t) →
        (∀ s ∈ Set.Icc 0 t, df_y s ≤ 0) →
        w 0 = 1 → (∀ s ∈ Set.Icc 0 t, HasDerivAt w (df_y s * w s) s) →
        w t = Real.exp (∫ s in (0 : ℝ)..t, df_y s) ∧ 0 < w t ∧ w t ≤ 1) ∧
    -- (5) Canonical non-Lipschitz monotone coalescence example
    (Continuous sqrtSource ∧
      StrictAnti sqrtSource ∧
      (∀ L : ℝ, ∃ y : ℝ, 0 < y ∧ L * |y - 0| < |sqrtSource y - sqrtSource 0|) ∧
      IsMonotoneFlow (fun _ => sqrtSource) sqrtFlow ∧
      (∀ t : ℝ, 0 < t →
        (∀ x : ℝ, t ^ 2 < |x| →
          HasDerivAt (sqrtFlow t) (1 - t / Real.sqrt |x|) x ∧
          1 - t / Real.sqrt |x| = sqrtSource (sqrtFlow t x) / sqrtSource x ∧
          1 - t / Real.sqrt |x| =
            Real.exp (∫ s in (0 : ℝ)..t, -(1 / (Real.sqrt |x| - s)))) ∧
        (∀ x : ℝ, |x| ≤ t ^ 2 → sqrtFlow t x = 0) ∧
        (∀ x : ℝ, |x| < t ^ 2 → HasDerivAt (sqrtFlow t) 0 x))) := by
  sorry

end OMA.S_mo_333683
