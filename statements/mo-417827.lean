import Mathlib

/-!
# The ODE modeling for gradient descent with decreasing step sizes

Source: https://mathoverflow.net/questions/417827 (MathOverflow question 417827, CC BY-SA).

For constant-stepsize gradient descent `x^{k+1} = x^k - α ∇f(x^k)`, rescaling time by
`X(k α) = x^k` and sending `α → 0⁺` gives the autonomous gradient-flow ODE `X'(t) = -∇f(X(t))`.
For polynomially diminishing step sizes `α_k = α / (k + 1)^β` with `β ∈ (1/2, 1)` (or more
generally `β ∈ (0, 1)`), the question asks what the limiting ODE is as `α → 0⁺`, reconciling
the singular ODE `X'(s) = -s^(-β) ∇f(X(s))` with the discrete dynamics.

Reading choices and formalization:
- We work in an arbitrary real normed space `E` with a vector field `g : E → E` (representing
  `∇f`). Working directly with `g : E → E` avoids unnecessary Fréchet derivative boilerplate
  while covering every gradient field `g = gradient f`.
- `stepSize α β k := α / (k + 1)^β`, `gdIter g α β x₀` is the discrete gradient descent
  iteration `x^{k+1} = x^k - α_k • g(x^k)`, `cumTime α β k := ∑ j < k, α_j` is the
  cumulative step-size time, `phi β s := s^(1 - β) / (1 - β)` is the power reparameterization,
  and `timeGrid α β k := α^(1 / (1 - β)) * k` is the natural index-time grid `s_k` (so that
  `phi β s_k = (α / (1 - β)) * k^(1 - β)`).

All five main results are combined in `theorem main`:
1. Exact non-autonomous limiting ODE & time-reparameterization equivalence: for `β ∈ (0, 1)`,
   if `Y` solves the autonomous ODE `Y'(τ) = -g(Y(τ))` on `[0, ∞)` with `Y 0 = x₀`, then
   `X(s) := Y(phi β s)` satisfies `X 0 = x₀` and `HasDerivAt X (-(s^(-β) • g(X s))) s` for
   every `s > 0` (resolving the `s = 0` singularity by exact reparameterization of the smooth
   autonomous flow `Y`).
2. Global convergence of diminishing-stepsize GD to `Y(cumTime α β k)` via discrete Grönwall:
   for `L`-Lipschitz `g` and `‖g(Y τ)‖ ≤ M` on `[0, T]`, every `k` with `cumTime α β k ≤ T`
   satisfies the `O(α)` bound `‖gdIter g α β x₀ k - Y(cumTime α β k)‖ ≤ (L M / 2) e^(L T) T α`
   for all `β ∈ (0, 1)`, AND the sharper `O(α²)` bound
   `‖gdIter g α β x₀ k - Y(cumTime α β k)‖ ≤ (L M / 2) e^(L T) (1 + 1/(2β - 1)) α²`
   specifically in the MathOverflow regime `β ∈ (1/2, 1)`.
3. Global convergence to the non-autonomous limiting ODE `X(s_k) = Y(phi β (timeGrid α β k))`:
   exact time-discrepancy bound `|cumTime α β k - phi β (timeGrid α β k)| ≤ α / (1 - β)` for
   all `k : ℕ`, yielding the uniform `O(α)` convergence bound
   `‖gdIter g α β x₀ k - Y(phi β (timeGrid α β k))‖ ≤ ((L M / 2) e^(L T) T + M / (1 - β)) α`.
4. Exact quadratic benchmark `g(x) = μ * x` (`μ > 0`): exact closed-form ODE solution
   `X(s) = x₀ * exp(-(μ / (1 - β)) * s^(1 - β))`, exact discrete product formula, and
   stretched-exponential decay bound proving `gdIter → 0` for `β ∈ (0, 1)`.
5. Phase transition across `β = 1` vs `β > 1`: for `β = 1`, harmonic step sums give polynomial
   decay `|x_k| ≤ |x₀| (k + 1)^(-μ α) → 0`; for `β > 1`, summability of step sizes forces
   `gdIter (μ * ·) α β x₀ k ≥ x₀ exp(-2 μ α (1 + 1/(β - 1))) > 0` for all `k`, so the iterates
   freeze strictly away from the minimizer `0` and do not converge to `0`.
-/

namespace OMA.S_mo_417827

universe u

/-- Diminishing step size `α_k = α / (k + 1)^β`. -/
noncomputable def stepSize (α β : ℝ) (k : ℕ) : ℝ :=
  α / ((k : ℝ) + 1) ^ β

/-- Discrete gradient-descent iterates `x^{k+1} = x^k - α_k • g(x^k)`. -/
noncomputable def gdIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (α β : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gdIter g α β x₀ k - stepSize α β k • g (gdIter g α β x₀ k)

/-- Cumulative step-size time `τ_k = ∑_{j < k} α_j`. -/
noncomputable def cumTime (α β : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, stepSize α β j

/-- Power time reparameterization `φ_β(s) = s^(1 - β) / (1 - β)`. -/
noncomputable def phi (β s : ℝ) : ℝ :=
  s ^ (1 - β) / (1 - β)

/-- Natural index-time grid `s_k = α^(1 / (1 - β)) * k`. -/
noncomputable def timeGrid (α β : ℝ) (k : ℕ) : ℝ :=
  α ^ (1 / (1 - β)) * (k : ℝ)

theorem main :
    -- (1) Exact non-autonomous limiting ODE & time-reparameterization equivalence
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (β : ℝ),
      0 < β → β < 1 → Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      Y (phi β 0) = x₀ ∧
      ∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => Y (phi β t)) (-(s ^ (-β) • g (Y (phi β s)))) s) ∧
    -- (2) Global discrete Grönwall convergence to Y(cumTime α β k): O(α) on (0, 1) & O(α²) on (1/2, 1)
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T →
        ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
          (L * M / 2) * Real.exp (L * T) * T * α ∧
        (1 / 2 < β →
          ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
            (L * M / 2) * Real.exp (L * T) * (1 + 1 / (2 * β - 1)) * α ^ 2)) ∧
    -- (3) Time-discrepancy bound & global convergence to the non-autonomous limiting ODE X(s_k)
    (∀ (α β : ℝ) (k : ℕ), 0 < β → β < 1 → 0 < α →
      |cumTime α β k - phi β (timeGrid α β k)| ≤ α / (1 - β)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T → phi β (timeGrid α β k) ≤ T →
        ‖gdIter g α β x₀ k - Y (phi β (timeGrid α β k))‖ ≤
          ((L * M / 2) * Real.exp (L * T) * T + M / (1 - β)) * α) ∧
    -- (4) Exact quadratic benchmark & stretched-exponential convergence rate for β ∈ (0, 1)
    (∀ (μ α β x₀ : ℝ), 0 < β → β < 1 → 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)))
          (-(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β)))))) s) ∧
      (∀ k : ℕ,
        gdIter (fun x : ℝ => μ * x) α β x₀ k =
          x₀ * ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)) ∧
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤
          |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0)) ∧
    -- (5) Phase transition across β = 1 (polynomial decay) vs β > 1 (freezing away from 0)
    (∀ (μ α x₀ : ℝ), 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α 1 x₀ k| ≤ |x₀| * ((k : ℝ) + 1) ^ (-(μ * α))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α 1 x₀) Filter.atTop (nhds 0)) ∧
    (∀ (μ α β x₀ : ℝ), 1 < β → 0 < α → 0 < μ → μ * α ≤ 1 / 2 → 0 < x₀ →
      (∀ k : ℕ,
        x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
          gdIter (fun x : ℝ => μ * x) α β x₀ k) ∧
      ¬ Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_417827
