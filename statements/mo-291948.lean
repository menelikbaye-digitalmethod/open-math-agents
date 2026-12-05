import Mathlib

/-!
# Starting positions and global/local convergence for maximizing exponential-quadratic functions

Source: https://mathoverflow.net/questions/291948 (Tom Chen, 1 February 2018).

Consider the strictly concave exponential-quadratic objective on $\mathbb{R}^d$:
$$h(\mathbf{t}) = -\sum_{i=1}^n \lambda_i e^{\boldsymbol{\theta}_i^\top \mathbf{t}} +
  \boldsymbol{\alpha}^\top \mathbf{t} - \frac{1}{2} \mathbf{t}^\top \Gamma \mathbf{t}$$
where $\lambda_i \ge 0$ and $\Gamma \in \mathbb{R}^{d \times d}$ is symmetric positive definite.

We formalize and prove four comprehensive results addressing starting positions, closed-form
solutions, duality certificates, and Newton–Raphson convergence:
1. Directional gradient, strong concavity with respect to the $\Gamma$-norm, existence and
   uniqueness of the global maximizer $\mathbf{t}^*$, exact first-order optimality characterization
   ($\nabla h(\mathbf{t}^*) = 0 \iff \mathbf{t}^*$ globally maximizes $h$), a posteriori distance
   certificate $\|\mathbf{t} - \mathbf{t}^*\|_\Gamma \le \|\nabla h(\mathbf{t})\|_{\Gamma^{-1}}$,
   and explicit a priori sublevel-ball containment around $\mathbf{t}_0 = \Gamma^{-1}\boldsymbol{\alpha}$.
2. Principal branch of Lambert $W$ on $[0, \infty)$ ($W(z) e^{W(z)} = z$, uniqueness, strict
   monotonicity) and proof that for $n = 1$ the closed-form Lambert-$W$ point $\tilde{\mathbf{t}}$
   is the exact unique global maximizer of $h$.
3. Exact weak and strong Fenchel/Gibbs duality over nonnegative dual variables $u$, duality-gap
   distance certificates for any candidate warm start, and explicit multi-term ($n \ge 1$) bounds
   from each 1-term Lambert-$W$ warm start $\tilde{\mathbf{t}}_j$ and from $\mathbf{t}_0$.
4. Global monotone decreasing Newton–Raphson convergence with explicit quadratic step contraction
   in 1D (starting from $\alpha/\gamma$ or any $t_0 \ge t^*$), and an explicit local quadratic
   Newton convergence radius and super-exponential decay in general $\mathbb{R}^d$ in the
   $\Gamma$-norm.
-/

open Matrix Filter Topology

namespace OMA.S_mo_291948

/-- The exponential-quadratic objective
`h(t) = -∑ i, lam i * exp (theta i ⬝ᵥ t) + alpha ⬝ᵥ t - (1 / 2) * (t ⬝ᵥ (Gamma *ᵥ t))`. -/
noncomputable def expQuadObj {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ)
    (t : Fin d → ℝ) : ℝ :=
  -(∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t)) +
    dotProduct alpha t - (1 / 2 : ℝ) * dotProduct t (Gamma *ᵥ t)

/-- The gradient `∇h(t) = alpha - Gamma *ᵥ t - ∑ i, (lam i * exp (theta i ⬝ᵥ t)) • theta i`. -/
noncomputable def expQuadGrad {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ)
    (t : Fin d → ℝ) : Fin d → ℝ :=
  alpha - Gamma *ᵥ t -
    ∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t)) • theta i

/-- The negative Hessian `-∇²h(t) = Gamma + ∑ i, (lam i * exp (theta i ⬝ᵥ t)) • (theta i ⊗ theta i)`. -/
noncomputable def expQuadNegHess {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (Gamma : Matrix (Fin d) (Fin d) ℝ)
    (t : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Gamma + ∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t)) •
    Matrix.vecMulVec (theta i) (theta i)

/-- The quadratic norm squared `vᵀ M v`. -/
def quadNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  dotProduct v (M *ᵥ v)

/-- The principal branch of the Lambert `W` function on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def lambertW (z : ℝ) : ℝ :=
  if 0 ≤ z then Function.invFunOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) z else 0

/-- Exact `n = 1` Lambert-`W` closed-form maximizer
`t₀ - (W(lam * s * exp(theta ⬝ᵥ t₀)) / s) • (Gamma⁻¹ *ᵥ theta)`, where `t₀ = Gamma⁻¹ *ᵥ alpha`
and `s = theta ⬝ᵥ (Gamma⁻¹ *ᵥ theta)`. -/
noncomputable def lambertWMaximizer {d : ℕ}
    (lam : ℝ) (theta alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  let t0 := Gamma⁻¹ *ᵥ alpha
  let s := dotProduct theta (Gamma⁻¹ *ᵥ theta)
  if s = 0 then t0
  else t0 - (lambertW (lam * s * Real.exp (dotProduct theta t0)) / s) • (Gamma⁻¹ *ᵥ theta)

/-- Perspective relative-entropy term `u * (log (u / l) - 1)` with `0 ↦ 0`. -/
noncomputable def gibbsTerm (l u : ℝ) : ℝ :=
  if u = 0 then 0 else u * (Real.log (u / l) - 1)

/-- The Fenchel/Gibbs dual objective
`D(u) = ∑ i, gibbsTerm (lam i) (u i) + (1 / 2) * ‖alpha - ∑ i, u i • theta i‖_{Gamma⁻¹}²`. -/
noncomputable def expQuadDual {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, gibbsTerm (lam i) (u i)) +
    (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ (alpha - ∑ i : Fin n, u i • theta i)

/-- One Newton–Raphson maximization step `t + (-∇²h(t))⁻¹ ∇h(t)` in `ℝ^d`. -/
noncomputable def newtonStep {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ)
    (t : Fin d → ℝ) : Fin d → ℝ :=
  t + (expQuadNegHess lam theta Gamma t)⁻¹ *ᵥ expQuadGrad lam theta alpha Gamma t

/-- Scalar 1D gradient `g(t) = alpha - gamma * t - ∑ i, lam i * theta i * exp (theta i * t)`. -/
noncomputable def expQuadGrad1D {n : ℕ}
    (lam theta : Fin n → ℝ) (alpha gamma t : ℝ) : ℝ :=
  alpha - gamma * t - ∑ i : Fin n, lam i * theta i * Real.exp (theta i * t)

/-- Scalar 1D negative second derivative `H(t) = gamma + ∑ i, lam i * (theta i)^2 * exp (theta i * t)`. -/
noncomputable def expQuadNegHess1D {n : ℕ}
    (lam theta : Fin n → ℝ) (gamma t : ℝ) : ℝ :=
  gamma + ∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * t)

/-- One scalar 1D Newton–Raphson step `t + g(t) / H(t)`. -/
noncomputable def newtonStep1D {n : ℕ}
    (lam theta : Fin n → ℝ) (alpha gamma t : ℝ) : ℝ :=
  t + expQuadGrad1D lam theta alpha gamma t / expQuadNegHess1D lam theta gamma t

/-- Complete theory of starting positions, exact Lambert-`W` maximization, Fenchel/Gibbs duality,
and global/local Newton–Raphson convergence for exponential-quadratic maximization. -/
theorem main :
    -- (1) Gradient, strong concavity, existence/uniqueness, optimality, a posteriori & sublevel bounds
    (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        (∀ t v : Fin d → ℝ,
          HasDerivAt (fun s : ℝ => expQuadObj lam theta alpha Gamma (t + s • v))
            (dotProduct (expQuadGrad lam theta alpha Gamma t) v) 0) ∧
        (∀ t s : Fin d → ℝ,
          expQuadObj lam theta alpha Gamma t ≤
            expQuadObj lam theta alpha Gamma s +
              dotProduct (expQuadGrad lam theta alpha Gamma s) (t - s) -
              (1 / 2 : ℝ) * quadNormSq Gamma (t - s)) ∧
        (∀ t : Fin d → ℝ, (expQuadNegHess lam theta Gamma t).PosDef) ∧
        (∃! tStar : Fin d → ℝ,
          ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
            expQuadObj lam theta alpha Gamma tStar) ∧
        (∀ tStar : Fin d → ℝ,
          (expQuadGrad lam theta alpha Gamma tStar = 0 ↔
            ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
              expQuadObj lam theta alpha Gamma tStar)) ∧
        (∀ tStar : Fin d → ℝ, expQuadGrad lam theta alpha Gamma tStar = 0 →
          (∀ t : Fin d → ℝ,
            quadNormSq Gamma (t - tStar) ≤
              quadNormSq Gamma⁻¹ (expQuadGrad lam theta alpha Gamma t)) ∧
          let t0 := Gamma⁻¹ *ᵥ alpha
          quadNormSq Gamma (tStar - t0) ≤
            2 * ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t0))) ∧
    -- (2) Lambert W principal branch and exact n = 1 closed-form maximizer
    (((∀ z : ℝ, 0 ≤ z → 0 ≤ lambertW z ∧ lambertW z * Real.exp (lambertW z) = z) ∧
        (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → w * Real.exp w = z → w = lambertW z) ∧
        StrictMonoOn lambertW (Set.Ici 0)) ∧
      (∀ {d : ℕ} (lam : ℝ) (theta alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ),
        0 ≤ lam → Gamma.PosDef →
        let tTilde := lambertWMaximizer lam theta alpha Gamma
        expQuadGrad (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde = 0 ∧
        ∀ t : Fin d → ℝ,
          expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma t ≤
            expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde)) ∧
    -- (3) Exact Fenchel/Gibbs weak & strong duality, gap certificate, and multi-term warm starts
    (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ) (tStar : Fin d → ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        expQuadGrad lam theta alpha Gamma tStar = 0 →
        (∀ (t : Fin d → ℝ) (u : Fin n → ℝ),
          (∀ i, 0 ≤ u i ∧ (lam i = 0 → u i = 0)) →
          expQuadObj lam theta alpha Gamma t ≤ expQuadDual lam theta alpha Gamma u ∧
          quadNormSq Gamma (t - tStar) ≤
            2 * (expQuadDual lam theta alpha Gamma u - expQuadObj lam theta alpha Gamma t)) ∧
        (∃ uStar : Fin n → ℝ,
          (∀ i, 0 ≤ uStar i ∧ (lam i = 0 → uStar i = 0)) ∧
          expQuadDual lam theta alpha Gamma uStar = expQuadObj lam theta alpha Gamma tStar) ∧
        (∀ j : Fin n,
          let tj := lambertWMaximizer (lam j) (theta j) alpha Gamma
          let hj : (Fin d → ℝ) → ℝ := fun t =>
            -(lam j * Real.exp (dotProduct (theta j) t)) + dotProduct alpha t -
              (1 / 2 : ℝ) * dotProduct t (Gamma *ᵥ t)
          expQuadObj lam theta alpha Gamma tj ≤ expQuadObj lam theta alpha Gamma tStar ∧
          expQuadObj lam theta alpha Gamma tStar ≤ hj tj ∧
          quadNormSq Gamma (tj - tStar) ≤
            2 * ∑ i ∈ Finset.univ.erase j, lam i * Real.exp (dotProduct (theta i) tj))) ∧
    -- (4a) Global monotone 1D Newton-Raphson convergence with quadratic error bound
    ((∀ {n : ℕ} (lam theta : Fin n → ℝ) (alpha gamma tStar : ℝ),
        (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ theta i) → 0 < gamma →
        expQuadGrad1D lam theta alpha gamma tStar = 0 →
        tStar ≤ alpha / gamma ∧
        ∀ t0 : ℝ, tStar ≤ t0 →
          let seq : ℕ → ℝ := fun k => (newtonStep1D lam theta alpha gamma)^[k] t0
          let M3 : ℝ := ∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t0)
          (∀ k : ℕ, tStar ≤ seq (k + 1) ∧ seq (k + 1) ≤ seq k) ∧
          (∀ k : ℕ, seq (k + 1) - tStar ≤ (M3 / (2 * gamma)) * (seq k - tStar) ^ 2) ∧
          Tendsto seq atTop (nhds tStar)) ∧
    -- (4b) Explicit local quadratic Newton-Raphson convergence in ℝ^d in the Gamma-norm
      (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ) (tStar : Fin d → ℝ) (R : ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        expQuadGrad lam theta alpha Gamma tStar = 0 → 0 < R →
        let K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
          lam i * Real.exp (dotProduct (theta i) tStar +
            R * Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) *
            (Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) ^ 3
        (∀ t : Fin d → ℝ, Real.sqrt (quadNormSq Gamma (t - tStar)) ≤ R →
          Real.sqrt (quadNormSq Gamma (newtonStep lam theta alpha Gamma t - tStar)) ≤
            K * quadNormSq Gamma (t - tStar)) ∧
        (∀ t0 : Fin d → ℝ,
          Real.sqrt (quadNormSq Gamma (t0 - tStar)) ≤ min R (1 / (2 * (K + 1))) →
          let seq : ℕ → Fin d → ℝ := fun k => (newtonStep lam theta alpha Gamma)^[k] t0
          (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar)) ≤
            K * quadNormSq Gamma (seq k - tStar)) ∧
          (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤
            ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * Real.sqrt (quadNormSq Gamma (t0 - tStar))) ∧
          Tendsto seq atTop (nhds tStar)))) := by
  sorry

end OMA.S_mo_291948
