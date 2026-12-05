import Mathlib

/-!
# A question in elementary differential geometry
[Source](https://mathoverflow.net/questions/359887)

On the $(n + 2)$-dimensional hyperbolic space $\mathbb{H}^{n+2}_\kappa$ of constant sectional
curvature $\kappa < 0$ (modeled on the upper half-space $\{p \in \mathbb{R}^{n+2} : p_0 > 0\}$
with metric $g_p(v, w) = \frac{\langle v, w \rangle}{(-\kappa) p_0^2}$), there is no
semi-concavity modulus $\lambda_t$ independent of the initial data $u_0$ for smooth,
globally Lipschitz solutions of the Hamilton--Jacobi equation
$\partial_t u + |\nabla_g u|_g^2 = 0$.
-/

namespace OMA.S_mo_359887

noncomputable section

/-- The upper half-space model of $(n + 2)$-dimensional hyperbolic space. -/
def upperHalfSpace (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {p | 0 < p 0}

/-- Standard coordinate basis vector in `Fin (n + 2) → ℝ`. -/
def basisVec {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) → ℝ :=
  Pi.single i 1

/-- The hyperbolic Riemannian metric of constant sectional curvature `κ < 0`
on the upper half-space. -/
def metric {n : ℕ} (κ : ℝ) (p v w : Fin (n + 2) → ℝ) : ℝ :=
  (∑ i, v i * w i) / ((-κ) * (p 0) ^ 2)

/-- Squared Riemannian gradient norm $|\nabla_g f(p)|_g^2$ on $\mathbb{H}^{n+2}_\kappa$. -/
def gradNormSq {n : ℕ} (κ : ℝ) (f : (Fin (n + 2) → ℝ) → ℝ) (p : Fin (n + 2) → ℝ) : ℝ :=
  (-κ) * (p 0) ^ 2 * ∑ i, (fderiv ℝ f p (basisVec i)) ^ 2

/-- Levi-Civita Christoffel symbols $\Gamma^k_{ij}(p)$ of the hyperbolic metric `metric κ`. -/
def christoffel {n : ℕ} (κ : ℝ) (p : Fin (n + 2) → ℝ) (k i j : Fin (n + 2)) : ℝ :=
  (1 / 2) * ((-κ) * (p 0) ^ 2) *
    (fderiv ℝ (fun q => metric κ q (basisVec j) (basisVec k)) p (basisVec i) +
     fderiv ℝ (fun q => metric κ q (basisVec i) (basisVec k)) p (basisVec j) -
     fderiv ℝ (fun q => metric κ q (basisVec i) (basisVec j)) p (basisVec k))

/-- Riemannian Hessian quadratic form $(D^2_g f)(p)(v, v)$ on $\mathbb{H}^{n+2}_\kappa$. -/
def riemHessian {n : ℕ} (κ : ℝ) (f : (Fin (n + 2) → ℝ) → ℝ)
    (p v : Fin (n + 2) → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p v v -
    ∑ k, (∑ i, ∑ j, christoffel κ p k i j * v i * v j) * fderiv ℝ f p (basisVec k)

theorem main :
    ∀ (n : ℕ) (κ : ℝ), κ < 0 →
      ¬ ∃ lam : ℝ → ℝ,
        ∀ u : ℝ → (Fin (n + 2) → ℝ) → ℝ,
          ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => u q.1 q.2)
            (Set.univ ×ˢ upperHalfSpace n) →
          (∀ t : ℝ, ∀ p ∈ upperHalfSpace n,
            deriv (fun s => u s p) t + gradNormSq κ (u t) p = 0) →
          (∃ L : ℝ, ∀ t : ℝ, ∀ p ∈ upperHalfSpace n,
            gradNormSq κ (u t) p ≤ L ^ 2) →
          ∀ t : ℝ, 0 < t → ∀ p ∈ upperHalfSpace n, ∀ v : Fin (n + 2) → ℝ,
            riemHessian κ (u t) p v ≤ lam t * metric κ p v v := by
  sorry

end

end OMA.S_mo_359887
