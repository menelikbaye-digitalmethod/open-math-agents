import Mathlib

/-!
# Feynman–Kac theorem: probabilistic proof of existence of solution to parabolic PDE

Source: https://mathoverflow.net/questions/161693 (user31090, 28 March 2014).

Question (MathOverflow 161693). For the parabolic Cauchy problem
`∂_t u(t, x) = b(x) ∂_x u(t, x) + (1/2) σ(x)² ∂_{xx} u(t, x)` with `u(0, x) = f(x)`:
(1) Why does the analytic parametrix method require only `α`-Hölder continuity of `b, σ, f`
(under uniform ellipticity `σ ≥ σ₀ > 0`) to produce a `C^{1,2}` solution, whereas direct
differentiation of the stochastic flow in `v(t, x) = 𝔼[f(X_t^x)]` requires `b, σ, f ∈ C²_b`?
(2) Can one define `v(t, x) = 𝔼[f(X_t^x)]` and obtain `v ∈ C^{1,2}` solving the PDE under only
`α`-Hölder regularity via Gaussian smoothing, Bismut–Elworthy–Li formulas, and Duhamel/parametrix
contraction?

`main` formalizes all five tightly-coupled pillars of this theory:
1. **Exact Gaussian Feynman–Kac smoothing & classical `C^{1,2}` existence for merely bounded
   measurable / `α`-Hölder data (`σ > 0`)**: for `v(t, x) = ∫ f(x + b t + σ √t z) φ(z) dz`,
   `v` is classically `C^{1,2}` on `(0, ∞) × ℝ` with NO differentiability assumption on `f`,
   satisfies `∂_t v = b ∂_x v + (1/2) σ² ∂_{xx} v`, and for `α`-Hölder `f` obeys the uniform
   quantitative initial-condition bound `|v(t, x) - f(x)| ≤ L ((|b| t)^α + (σ √t)^α)`.
2. **Bismut–Elworthy–Li derivative formulas & sharp Schauder blow-up rates**: exact probabilistic
   integration-by-parts identities for `∂_x v` and `∂_{xx} v`, sharp bounded-data smoothing bounds
   `O(t^{-1/2})` and `O(t^{-1})`, improved `α`-Hölder Schauder rates `O(t^{(α-1)/2})` and
   `O(t^{(α-2)/2})`, and the exact integrability threshold `t ↦ t^{(α-2)/2} ∈ L¹(0, T) ↔ 0 < α`
   explaining why `α > 0` makes the parametrix kernel integrable in time.
3. **Why direct flow differentiation needs `C²_b` & sharpness of uniform ellipticity (`σ = 0`)**:
   when `σ = 0`, the bounded `α`-Hölder cusp `min(|x|^α, 1)` (`0 < α < 1`) produces
   `v(t, x) = f(x + b t)` which is NOT differentiable at `x = -b t` for any `t`, whereas for
   `f ∈ C²` the degenerate flow `v(t, x) = f(x + b t)` IS classically `C^{1,2}` and solves
   `∂_t v = b ∂_x v`.
4. **Variable-coefficient parabolic maximum principle, Chapman–Kolmogorov semigroup, and
   Phragmén–Lindelöf uniqueness**: compact-domain maximum principle for arbitrary variable
   coefficients `b(x), σ(x)`, exact Markov semigroup identity `P_t (P_s f) = P_{t + s} f`, and
   uniqueness of bounded `C^{1,2}` solutions on `[0, T] × ℝ` for bounded variable coefficients
   `b(x), σ(x)`.
5. **Global variable-drift Duhamel / parametrix fixed-point existence**: for any `T > 0`, `σ > 0`,
   bounded continuous perturbation drift `b̃`, and bounded continuous forcing `w₀`, the Duhamel
   gradient integral equation
   `w(t, x) = w₀(t, x) + ∫_{s ∈ (0, t)} (∂_x P_{t - s})(b̃ · w(s, ·))(x) ds`
   has a unique global bounded continuous solution on `[0, T] × ℝ` via exponentially weighted
   Banach contraction (`ContractingWith.exists_fixedPoint`) using the Bismut–Elworthy–Li kernel.
-/

namespace OMA.S_mo_161693

open MeasureTheory

/-- The standard one-dimensional Gaussian density `φ(z) = (2π)^{-1/2} exp(-z² / 2)`. -/
noncomputable def stdGauss (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))

/-- The Gaussian transition density `p_t(x, y)` for drift `b` and diffusion `σ`. -/
noncomputable def gaussKernel (b σ t x y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ *
    Real.exp (-((y - x - b * t) ^ 2 / (2 * σ ^ 2 * t)))

/-- The Feynman–Kac expectation `v(t, x) = 𝔼[f(x + b t + σ √t Z)]` with `Z ~ N(0, 1)`. -/
noncomputable def fkSemigroup (b σ : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z : ℝ, f (x + b * t + σ * Real.sqrt t * z) * stdGauss z

/-- The Bismut–Elworthy–Li gradient operator `(∂_x P_r g)(x)` for `b = 0`, diffusion `σ > 0`. -/
noncomputable def belGradOp (σ r : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (σ * Real.sqrt r)⁻¹ * ∫ z : ℝ, g (x + σ * Real.sqrt r * z) * z * stdGauss z

/-- Bounded `α`-Hölder cusp `x ↦ min(|x|^α, 1)` used to test sharpness of uniform ellipticity. -/
noncomputable def holderCusp (α x : ℝ) : ℝ :=
  min (|x| ^ α) 1

/-- Classical `C^{1,2}` parabolic solution predicate on `(0, T] × ℝ` with continuous extension to
`[0, T] × ℝ`. -/
def IsClassicalParabolicSol (b σ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
  ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ,
    DifferentiableAt ℝ (fun t' => u t' x) t ∧
    DifferentiableAt ℝ (fun x' => u t x') x ∧
    DifferentiableAt ℝ (fun x' => deriv (u t) x') x ∧
    deriv (fun t' => u t' x) t =
      b x * deriv (u t) x + (1 / 2 : ℝ) * (σ x) ^ 2 * deriv (deriv (u t)) x

/-- Five-part formalization of MathOverflow 161693: Gaussian Feynman–Kac `C^{1,2}` smoothing,
Bismut–Elworthy–Li and Schauder bounds, `σ = 0` sharpness, variable-coefficient maximum principle
and Phragmén–Lindelöf uniqueness, and global variable-drift Duhamel contraction existence. -/
theorem main :
    -- 1. Exact Gaussian Feynman–Kac smoothing, classical C^{1,2} PDE, and α-Hölder initial convergence
    ((∀ (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ),
        0 < σ → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          fkSemigroup b σ f t x = ∫ y : ℝ, f y * gaussKernel b σ t x y ∧
          HasDerivAt (fun x' => fkSemigroup b σ f t x')
            ((σ * Real.sqrt t)⁻¹ *
              ∫ z : ℝ, f (x + b * t + σ * Real.sqrt t * z) * z * stdGauss z) x ∧
          HasDerivAt (fun x' => deriv (fkSemigroup b σ f t) x')
            ((σ ^ 2 * t)⁻¹ *
              ∫ z : ℝ, f (x + b * t + σ * Real.sqrt t * z) * (z ^ 2 - 1) * stdGauss z) x ∧
          HasDerivAt (fun t' => fkSemigroup b σ f t' x)
            (b * deriv (fkSemigroup b σ f t) x +
              (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (fkSemigroup b σ f t)) x) t) ∧
      (∀ (b σ L α : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ L → 0 < α → α ≤ 1 → Measurable f →
        (∀ x y, |f x - f y| ≤ L * |x - y| ^ α) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |fkSemigroup b σ f t x - f x| ≤ L * ((|b| * t) ^ α + (σ * Real.sqrt t) ^ α))) ∧
    -- 2. Bismut–Elworthy–Li sharp smoothing bounds, α-Hölder Schauder rates, and integrability threshold
    ((∀ (b σ M : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ M → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |deriv (fkSemigroup b σ f t) x| ≤ M * Real.sqrt (2 / Real.pi) / (σ * Real.sqrt t) ∧
          |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 2 * M / (σ ^ 2 * t)) ∧
      (∀ (b σ L α M : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ L → 0 < α → α ≤ 1 → Measurable f →
        (∀ y, |f y| ≤ M) → (∀ x y, |f x - f y| ≤ L * |x - y| ^ α) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |deriv (fkSemigroup b σ f t) x| ≤ 2 * L * σ ^ (α - 1) * t ^ ((α - 1) / 2) ∧
          |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 5 * L * σ ^ (α - 2) * t ^ ((α - 2) / 2)) ∧
      (∀ (T α : ℝ), 0 < T →
        (IntervalIntegrable (fun t : ℝ => t ^ ((α - 2) / 2)) volume 0 T ↔ 0 < α))) ∧
    -- 3. Sharpness of uniform ellipticity (σ = 0 counterexample for α-Hölder vs C² flow differentiation)
    ((∀ (α b t : ℝ), 0 < α → α < 1 →
        (∀ y, |holderCusp α y| ≤ 1) ∧
        (∀ x y, |holderCusp α x - holderCusp α y| ≤ |x - y| ^ α) ∧
        ¬ DifferentiableAt ℝ (fun x => fkSemigroup b 0 (holderCusp α) t x) (-b * t)) ∧
      (∀ (b : ℝ) (f : ℝ → ℝ),
        (∀ y, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y) →
        ∀ t x : ℝ,
          HasDerivAt (fun x' => fkSemigroup b 0 f t x') (deriv f (x + b * t)) x ∧
          HasDerivAt (fun x' => deriv (fkSemigroup b 0 f t) x') (deriv (deriv f) (x + b * t)) x ∧
          HasDerivAt (fun t' => fkSemigroup b 0 f t' x) (b * deriv (fkSemigroup b 0 f t) x) t)) ∧
    -- 4. Variable-coefficient parabolic maximum principle, Chapman–Kolmogorov, and Phragmén–Lindelöf uniqueness
    ((∀ (b σ : ℝ → ℝ) (T a c M : ℝ) (u : ℝ → ℝ → ℝ),
        0 < T → a < c →
        ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Icc a c) →
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo a c,
          DifferentiableAt ℝ (fun t' => u t' x) t ∧
          DifferentiableAt ℝ (fun x' => u t x') x ∧
          DifferentiableAt ℝ (fun x' => deriv (u t) x') x ∧
          deriv (fun t' => u t' x) t ≤
            b x * deriv (u t) x + (1 / 2 : ℝ) * (σ x) ^ 2 * deriv (deriv (u t)) x) →
        (∀ x ∈ Set.Icc a c, u 0 x ≤ M) →
        (∀ t ∈ Set.Icc 0 T, u t a ≤ M ∧ u t c ≤ M) →
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a c, u t x ≤ M) ∧
      (∀ (b σ M : ℝ) (f : ℝ → ℝ),
        0 < σ → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t s : ℝ, 0 < t → 0 < s → ∀ x : ℝ,
          fkSemigroup b σ (fkSemigroup b σ f s) t x = fkSemigroup b σ f (t + s) x) ∧
      (∀ (b σ : ℝ → ℝ) (B S T M : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ),
        0 < T →
        (∀ x, |b x| ≤ B) → (∀ x, |σ x| ≤ S) →
        IsClassicalParabolicSol b σ T u₁ →
        IsClassicalParabolicSol b σ T u₂ →
        (∀ t ∈ Set.Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ M) →
        (∀ x, u₁ 0 x = u₂ 0 x) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ t x = u₂ t x)) ∧
    -- 5. Global variable-drift Duhamel / parametrix fixed-point existence on [0, T] × ℝ
    (∀ (σ T : ℝ) (bPert : BoundedContinuousFunction ℝ ℝ)
        (w₀ : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ),
      0 < σ → 0 < T →
      ∃! w : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ,
        ∀ (t : Set.Icc (0 : ℝ) T) (x : ℝ),
          w (t, x) = w₀ (t, x) +
            ∫ s in Set.Ioo (0 : ℝ) t.1,
              belGradOp σ (t.1 - s)
                (fun y =>
                  if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x) := by
  sorry

end OMA.S_mo_161693
