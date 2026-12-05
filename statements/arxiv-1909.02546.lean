import Mathlib

/-!
# The Riccati system for Brownian motion in Yule's nonsense correlation problem

Source: https://arxiv.org/abs/1909.02546 (Philip A. Ernst, L.C.G. Rogers, Quan Zhou,
Yule's “nonsense correlation” solved: Part II, Section 4.1 (Brownian motion), the explicit
solution of the ODE system and equation (eq:bm.sol1))

> which leads to the following system of ordinary differential equations
> $\dot{V} − V^2 + \theta^2 = 0$, $\dot{b} − V b + z = 0$, $2\dot{\gamma} − b^2 + V = 0$.
> Using the boundary condition $V(T) = 0$, we obtain $V(t) = \theta \tanh \theta \tau$,
> where $\tau = T − t$. Using the condition $b(T) = 0$, one can show that the solution for $b$ is
> $b(t) = \frac{z}{\theta^2} V(t) = \frac{z}{\theta} \tanh \theta \tau$.
> Solving the third ODE, we obtain
> $2 \gamma(t) = \log \cosh \theta \tau + \frac{z^2}{\theta^3} ( − \theta \tau + \tanh \theta \tau )$,
> and thus $F(0,0;\theta^2, z) = \exp \{ − \frac{z^2}{2 \theta^3} ( − \theta T + \tanh \theta T )
> − \frac{1}{2}\log \cosh \theta T \}$.
> As at (eq25), we now mix this expression over $z \sim N(0,\theta^2/T)$ to discover that in this
> example the function $\psi$ takes the simple explicit form
> $\psi_{BM}(\theta^2) = ( \frac{ \theta T }{\sinh\theta T } )^{1/2}$.

What is stated: the two computational claims of this passage, for θ > 0 and real z, T.
(1) The explicit functions V, b, γ (with τ = T − t) satisfy the three ODEs at every real t and
the boundary conditions V(T) = b(T) = γ(T) = 0. (2) For T > 0, the integral of
F(0,0;θ², z) = exp(−γ(0)) against the Gaussian law N(0, θ²/T) in z equals (θT / sinh θT)^{1/2}.
The probabilistic identification of exp(−γ) with the Feynman–Kac expectation F and of the mixed
quantity with ψ_BM (Theorem 1, equation (eq25)) is not stated here; only the explicit
computations of Section 4.1 are. The paper allows θ ≥ 0, but its formulas divide by θ, so θ > 0
is assumed.

Conventions: the derivative in t is `HasDerivAt`; 2γ is differentiated as the function
s ↦ 2 * γ(s); tanh, cosh, sinh, log are the real functions of Mathlib; N(0, v) is
`ProbabilityTheory.gaussianReal 0 v` with variance v = θ²/T (as an `NNReal`), and the mixing is
the Bochner integral against it; the exponent 1/2 is `Real.sqrt`.
-/

namespace OMA.S_arxiv_1909_02546

open MeasureTheory ProbabilityTheory

/-- `V(t) = θ tanh θ(T − t)`. -/
noncomputable def Vf (θ T t : ℝ) : ℝ := θ * Real.tanh (θ * (T - t))

/-- `b(t) = (z/θ) tanh θ(T − t)`. -/
noncomputable def bf (θ z T t : ℝ) : ℝ := z / θ * Real.tanh (θ * (T - t))

/-- `γ(t)`, defined by `2γ(t) = log cosh θτ + (z²/θ³)(−θτ + tanh θτ)` with `τ = T − t`. -/
noncomputable def γf (θ z T t : ℝ) : ℝ :=
  (Real.log (Real.cosh (θ * (T - t))) +
    z ^ 2 / θ ^ 3 * (-(θ * (T - t)) + Real.tanh (θ * (T - t)))) / 2

theorem main :
    (∀ θ z T : ℝ, 0 < θ →
      (∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t) ∧
      (∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t) ∧
      (∀ t, HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t) ∧
      Vf θ T T = 0 ∧ bf θ z T T = 0 ∧ γf θ z T T = 0) ∧
    (∀ θ T : ℝ, 0 < θ → 0 < T →
      ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
        Real.sqrt (θ * T / Real.sinh (θ * T))) := by
  sorry

end OMA.S_arxiv_1909_02546
