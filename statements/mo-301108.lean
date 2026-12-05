import Mathlib

/-!
# Minimize the variance of a Boltzmann distribution

Source: https://mathoverflow.net/questions/301108 (dohmatob, 25 May 2018; CC BY-SA 3.0)

Given functions `f₁, …, f_m : 𝒳 → ℝ` and a probability distribution `P` on `𝒳` for which moments
of `f_i(x)` (and their derivatives) are known, the question asks for low-variance unbiased
estimators of the Boltzmann / softmax expectations
  `μ_i = E_{x ~ P}[exp(f_i(x)) / ∑_j exp(f_j(x))]`,
with special attention to the affine case `f_i(x) = ⟨a_i, x⟩ + b_i`, where `μ_i = ∂_{b_i} R(b)`
for the free energy `R(b) = E_{x ~ P}[log ∑_j exp(⟨a_j, x⟩ + b_j)]`.

We formalize a comprehensive suite of exact variance-reduction, curvature, Lipschitz, and Stein
identities for unbiased estimation of Boltzmann expectations:

1. **Free-energy gradient, Hessian, and exact variance-curvature decomposition (`FreeEnergyVarianceIdentity`):**
   For `softmax z i = exp (z i) / ∑ j, exp (z j)` and `lse z = log (∑ j, exp (z j))`, we establish
   positivity, normalization, exact first and second partial derivatives, and for any finite-support
   law `w` with affine potentials `f_i(ω) = a_i(ω) + b_i`:
   - `∂_{b_i} R(b) = μ_i` and `∂²_{b_i} R(b) = E[p_i (1 - p_i)]`,
   - exact variance-curvature identity `Var(p_i) = μ_i (1 - μ_i) - ∂²_{b_i} R(b) ≤ μ_i (1 - μ_i) ≤ 1/4`,
   - exact trace identity `∑_i Var(p_i) = 1 - ∑_i μ_i² - ∑_i ∂²_{b_i} R(b)`.

2. **Rao–Blackwellization (`RaoBlackwellBoltzmann`):**
   Conditioning `p_i` on any statistic `T : ι → κ` produces an unbiased estimator `p̂_i = E[p_i | T]`
   satisfying the exact law of total variance `Var(p_i) = Var(p̂_i) + E[(p_i - p̂_i)²]`, with
   `Var(p̂_i) ≤ Var(p_i)` and strict variance reduction if and only if `p_i` is non-constant on some
   positive-weight fiber of `T`.

3. **Optimal linear control variates (`OptimalControlVariates`):**
   Using zero-mean control variates `g : ι → Fin k → ℝ` (for instance centered functions of `f_i`
   whose moments are known), `Z_i(β) = p_i - β · g` is unbiased with exact quadratic variance
   `Var(Z_i(β)) = Var(p_i) - 2 β · c + βᵀ Σ β`. When `Σ` is positive definite, `β* = Σ⁻¹ c` is the
   unique variance minimizer achieving `Var(Z_i(β*)) = Var(p_i) - cᵀ Σ⁻¹ c`, with strict reduction
   whenever `c ≠ 0`. We also include the explicit scalar (`k = 1`) closed form `(1 - ρ²) Var(p_i)`.

4. **Antithetic variates (`AntitheticBoltzmann`):**
   For any law-preserving involution `τ : ι → ι`, `A_i(ω) = (p_i(ω) + p_i(τ ω)) / 2` is unbiased
   with `Var(A_i) = (Var(p_i) + Cov(p_i, p_i ∘ τ)) / 2 ≤ Var(p_i)`. In the 2-class affine/odd
   Boltzmann model `f_0(ω) - f_1(ω) = u(ω) + c` with `u(τ ω) = -u(ω)`, antithetic covariance is
   non-positive, yielding at least a 2x variance reduction `Var(A_0) ≤ Var(p_0) / 2`, and exact zero
   variance `Var(A_0) = 0` with `E[p_0] = 1/2` whenever `c = 0`.

5. **Sharp softmax gradient/Lipschitz/variance bounds and 1D Gaussian Stein identity
   (`SoftmaxLipschitzAndGaussianStein`):**
   We establish the exact gradient `ℓ₁` norm `∑_j |∂_j p_i(z)| = 2 p_i (1 - p_i) ≤ 1/2`, the sharp
   `ℓ₂²` bound `∑_j (∂_j p_i(z))² ≤ 2 p_i² (1 - p_i)² ≤ 1/8`, the `1/2`-Lipschitz `ℓ_∞` bound and
   `1/8`-Lipschitz `ℓ₂²` bound, the sharp variance bounds
   `Var(p_i) ≤ (1/8) ∑_j Var(f_j)` and `Var(σ(Y)) ≤ (1/16) Var(Y)`,
   and the exact 1D Gaussian Stein identity `∫ x φ(x) g(x) dx = ∫ φ(x) g'(x) dx` for bounded `C¹`
   functions `g`, yielding in closed form the Gaussian logistic covariance
   `∫ x φ(x) σ(a x + b) dx = a ∫ φ(x) σ(a x + b) (1 - σ(a x + b)) dx`.
-/

namespace OMA.S_mo_301108

/-- Softmax (Boltzmann) probability of class `i` for score vector `z : Fin m → ℝ`. -/
noncomputable def softmax {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (z i) / ∑ j : Fin m, Real.exp (z j)

/-- Log-sum-exp potential `log (∑ j, exp (z j))`. -/
noncomputable def lse {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  Real.log (∑ j : Fin m, Real.exp (z j))

/-- Logistic sigmoid function `σ(t) = (1 + exp(-t))⁻¹`. -/
noncomputable def sigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

/-- Standard 1D Gaussian probability density `φ(x) = (2π)^(-1/2) exp(-x² / 2)`. -/
noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- A probability weight vector on a finite sample space `ι`: non-negative weights summing to `1`. -/
def IsProbWeight {ι : Type} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1

/-- Expectation `E_w[X]` under finite-support probability weights `w`. -/
def expect {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → ℝ) : ℝ :=
  ∑ ω, w ω * X ω

/-- Covariance `Cov_w(X, Y)` under finite-support probability weights `w`. -/
def cov {ι : Type} [Fintype ι] (w : ι → ℝ) (X Y : ι → ℝ) : ℝ :=
  expect w (fun ω => (X ω - expect w X) * (Y ω - expect w Y))

/-- Variance `Var_w(X)` under finite-support probability weights `w`. -/
def var {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → ℝ) : ℝ :=
  cov w X X

/-- Boltzmann probability random variable `ω ↦ softmax (f ω) i`. -/
noncomputable def boltzmannProb {ι : Type} {m : ℕ}
    (f : ι → Fin m → ℝ) (i : Fin m) (ω : ι) : ℝ :=
  softmax (f ω) i

/-- Affine free energy `R(b) = E_w[log ∑_j exp(a_j(ω) + b_j)]`. -/
noncomputable def freeEnergy {ι : Type} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (a : ι → Fin m → ℝ) (b : Fin m → ℝ) : ℝ :=
  expect w (fun ω => lse (fun j => a ω j + b j))

/-- Fiber probability mass `P_w(T = y) = ∑_{ω : T ω = y} w ω`. -/
def fiberWeight {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (w : ι → ℝ) (T : ι → κ) (y : κ) : ℝ :=
  ∑ ω with T ω = y, w ω

/-- Rao–Blackwell conditional expectation estimator `E_w[X | T = T ω]` (taking value `0` on
zero-weight fibers). -/
noncomputable def condExpect {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (w : ι → ℝ) (T : ι → κ) (X : ι → ℝ) (ω : ι) : ℝ :=
  (∑ ω' with T ω' = T ω, w ω' * X ω') / fiberWeight w T (T ω)

/-- Multi-variable linear control-variate estimator `Z(β)(ω) = X(ω) - ∑_r β_r g_r(ω)`. -/
def controlVariate {ι : Type} {k : ℕ}
    (X : ι → ℝ) (g : ι → Fin k → ℝ) (β : Fin k → ℝ) (ω : ι) : ℝ :=
  X ω - ∑ r : Fin k, β r * g ω r

/-- Covariance vector `c_r = Cov_w(X, g_r)`. -/
def covVec {ι : Type} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (X : ι → ℝ) (g : ι → Fin k → ℝ) (r : Fin k) : ℝ :=
  cov w X (fun ω => g ω r)

/-- Control-variate covariance matrix `Σ_{r,s} = Cov_w(g_r, g_s)`. -/
def covMatrix {ι : Type} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (g : ι → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r s => cov w (fun ω => g ω r) (fun ω => g ω s)

/-- Antithetic estimator `A(ω) = (X(ω) + X(τ ω)) / 2`. -/
noncomputable def antithetic {ι : Type} (X : ι → ℝ) (τ : ι → ι) (ω : ι) : ℝ :=
  (X ω + X (τ ω)) / 2

/-- Part 1: Softmax & log-sum-exp derivatives, affine free-energy gradient & Hessian, and the
exact variance-curvature and trace identities. -/
def FreeEnergyVarianceIdentity : Prop :=
  (∀ (m : ℕ) (z : Fin m → ℝ) (i : Fin m),
      0 < softmax z i ∧ softmax z i ≤ 1 ∧ (2 ≤ m → softmax z i < 1)) ∧
  (∀ (m : ℕ), 0 < m → ∀ (z : Fin m → ℝ), ∑ i : Fin m, softmax z i = 1) ∧
  (∀ (m : ℕ) (z : Fin m → ℝ) (i : Fin m),
      HasDerivAt (fun t => lse (Function.update z i (z i + t))) (softmax z i) 0) ∧
  (∀ (m : ℕ) (z : Fin m → ℝ) (i j : Fin m),
      HasDerivAt (fun t => softmax (Function.update z j (z j + t)) i)
        (softmax z i * ((if i = j then 1 else 0) - softmax z j)) 0) ∧
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (m : ℕ), 0 < m → ∀ (a : ι → Fin m → ℝ) (b : Fin m → ℝ),
      let p : Fin m → ι → ℝ := fun i ω => softmax (fun k => a ω k + b k) i
      let μ : Fin m → ℝ := fun i => expect w (p i)
      (∀ i : Fin m,
          HasDerivAt (fun t => freeEnergy w a (Function.update b i (b i + t))) (μ i) 0) ∧
      (∀ i : Fin m,
          HasDerivAt
            (fun t => deriv (fun s => freeEnergy w a (Function.update b i (b i + s))) t)
            (expect w (fun ω => p i ω * (1 - p i ω))) 0) ∧
      (∀ i : Fin m,
          var w (p i) =
            μ i * (1 - μ i) -
              deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0) ∧
      (∀ i : Fin m, var w (p i) ≤ μ i * (1 - μ i) ∧ μ i * (1 - μ i) ≤ 1 / 4) ∧
      ∑ i : Fin m, var w (p i) =
        1 - ∑ i : Fin m, (μ i) ^ 2 -
          ∑ i : Fin m,
            deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0)

/-- Part 2: Exact Rao–Blackwellization and law-of-total-variance decomposition for Boltzmann
expectations conditioned on any statistic `T : ι → κ`. -/
def RaoBlackwellBoltzmann : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq κ] (w : ι → ℝ), IsProbWeight w →
    ∀ (T : ι → κ) (m : ℕ) (f : ι → Fin m → ℝ) (i : Fin m),
      let p := boltzmannProb f i
      let pHat := condExpect w T p
      expect w pHat = expect w p ∧
      var w p = var w pHat + expect w (fun ω => (p ω - pHat ω) ^ 2) ∧
      var w pHat ≤ var w p ∧
      (var w pHat < var w p ↔
        ∃ ω₁ ω₂ : ι, 0 < w ω₁ ∧ 0 < w ω₂ ∧ T ω₁ = T ω₂ ∧ p ω₁ ≠ p ω₂)

/-- Part 3: Optimal multi-variable and scalar linear control variates for Boltzmann
expectations using zero-mean control vectors. -/
def OptimalControlVariates : Prop :=
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (m k : ℕ) (f : ι → Fin m → ℝ) (i : Fin m) (g : ι → Fin k → ℝ),
      (∀ r : Fin k, expect w (fun ω => g ω r) = 0) →
      let p := boltzmannProb f i
      let c := covVec w p g
      let S := covMatrix w g
      (∀ β : Fin k → ℝ, expect w (controlVariate p g β) = expect w p) ∧
      (∀ β : Fin k → ℝ,
          var w (controlVariate p g β) =
            var w p - 2 * dotProduct β c + dotProduct β (S.mulVec β)) ∧
      (S.PosDef →
        let βStar := S⁻¹.mulVec c
        var w (controlVariate p g βStar) = var w p - dotProduct c (S⁻¹.mulVec c) ∧
        var w (controlVariate p g βStar) ≤ var w p ∧
        (∀ β : Fin k → ℝ, var w (controlVariate p g βStar) ≤ var w (controlVariate p g β)) ∧
        (∀ β : Fin k → ℝ,
            var w (controlVariate p g β) = var w (controlVariate p g βStar) ↔ β = βStar) ∧
        (c ≠ 0 → var w (controlVariate p g βStar) < var w p))) ∧
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (m : ℕ) (f : ι → Fin m → ℝ) (i : Fin m) (g : ι → ℝ),
      expect w g = 0 → 0 < var w g →
      let p := boltzmannProb f i
      let βStar := cov w p g / var w g
      (∀ β : ℝ, expect w (fun ω => p ω - β * g ω) = expect w p) ∧
      (∀ β : ℝ,
          var w (fun ω => p ω - β * g ω) =
            var w p - (cov w p g) ^ 2 / var w g + var w g * (β - βStar) ^ 2) ∧
      (0 < var w p →
          var w (fun ω => p ω - βStar * g ω) =
            (1 - (cov w p g) ^ 2 / (var w p * var w g)) * var w p))

/-- Part 4: Antithetic variates under a law-preserving involution `τ`, with guaranteed 2x
variance reduction and exact zero variance in the symmetric 2-class logistic model. -/
def AntitheticBoltzmann : Prop :=
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (τ : ι → ι), (∀ ω, τ (τ ω) = ω) → (∀ ω, w (τ ω) = w ω) →
    ∀ (m : ℕ) (f : ι → Fin m → ℝ) (i : Fin m),
      let p := boltzmannProb f i
      let A := antithetic p τ
      expect w A = expect w p ∧
      var w A = (var w p + cov w p (p ∘ τ)) / 2 ∧
      var w A ≤ var w p) ∧
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (τ : ι → ι), (∀ ω, τ (τ ω) = ω) → (∀ ω, w (τ ω) = w ω) →
    ∀ (f : ι → Fin 2 → ℝ) (u : ι → ℝ) (c : ℝ),
      (∀ ω, f ω 0 - f ω 1 = u ω + c) →
      (∀ ω, u (τ ω) = -u ω) →
      let p := boltzmannProb f 0
      let A := antithetic p τ
      (∀ ω, p ω = sigmoid (u ω + c)) ∧
      cov w p (p ∘ τ) ≤ 0 ∧
      var w A ≤ var w p / 2 ∧
      (c = 0 → expect w p = 1 / 2 ∧ var w A = 0))

/-- Part 5: Sharp softmax gradient norms, Lipschitz bounds, variance upper bounds, and the
exact 1D Gaussian Stein identity with its logistic-Gaussian covariance closed form. -/
def SoftmaxLipschitzAndGaussianStein : Prop :=
  (∀ (m : ℕ) (z z' : Fin m → ℝ) (i : Fin m),
      let J : Fin m → ℝ := fun j => softmax z i * ((if i = j then 1 else 0) - softmax z j)
      (∑ j : Fin m, |J j| = 2 * softmax z i * (1 - softmax z i) ∧
        ∑ j : Fin m, |J j| ≤ 1 / 2) ∧
      (∑ j : Fin m, (J j) ^ 2 ≤ 2 * (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 ∧
        ∑ j : Fin m, (J j) ^ 2 ≤ 1 / 8) ∧
      (∀ M : ℝ, (∀ j : Fin m, |z j - z' j| ≤ M) → |softmax z i - softmax z' i| ≤ M / 2) ∧
      (softmax z i - softmax z' i) ^ 2 ≤ (1 / 8) * ∑ j : Fin m, (z j - z' j) ^ 2) ∧
  (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
    ∀ (m : ℕ) (f : ι → Fin m → ℝ) (i : Fin m) (Y : ι → ℝ),
      var w (boltzmannProb f i) ≤ (1 / 8) * ∑ j : Fin m, var w (fun ω => f ω j) ∧
      var w (fun ω => sigmoid (Y ω)) ≤ (1 / 16) * var w Y) ∧
  ((∫ x : ℝ, stdGaussPdf x) = 1) ∧
  (∀ (g g' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt g (g' x) x) →
      Continuous g' →
      (∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) →
      (∃ D : ℝ, ∀ x : ℝ, |g' x| ≤ D) →
      (∫ x : ℝ, x * stdGaussPdf x * g x) = ∫ x : ℝ, stdGaussPdf x * g' x) ∧
  (∀ a b : ℝ,
      (∫ x : ℝ, x * stdGaussPdf x * sigmoid (a * x + b)) =
        a * ∫ x : ℝ, stdGaussPdf x * (sigmoid (a * x + b) * (1 - sigmoid (a * x + b))))

/-- **MathOverflow 301108.** Variance-reduction and structural identities for low-variance
unbiased estimation of Boltzmann / softmax expectations: free-energy curvature decomposition,
Rao–Blackwellization, optimal linear control variates, antithetic variates, sharp Lipschitz and
variance bounds, and the 1D Gaussian Stein identity. -/
theorem main :
    FreeEnergyVarianceIdentity ∧
    RaoBlackwellBoltzmann ∧
    OptimalControlVariates ∧
    AntitheticBoltzmann ∧
    SoftmaxLipschitzAndGaussianStein := by
  sorry

end OMA.S_mo_301108
