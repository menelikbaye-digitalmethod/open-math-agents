import Mathlib

/-!
# $L^p$-Logvinenko-Sereda sets and $L^p$-Carleson measures on compact manifolds

Source: https://arxiv.org/abs/2506.22759
Credit: @myonlinecode1988

Conjecture 20 of Wang, Xu, Zhang (arXiv 2506.22759): for $1 \le p < \frac{2m}{m-1}$, a sequence
of sets $\mathcal{A} = \{A_\lambda\}$ is $L^p$-Logvinenko-Sereda for eigenfunctions on the standard
sphere $S^m$ ($m \ge 2$) if and only if $\mathcal{A}$ satisfies the tubular geometric control
condition (TGCC, eq. (8.2) of the paper).

Definitions in the paper:
* $\mathcal{A}$ is $L^p$-Logvinenko-Sereda for eigenfunctions if there is $C > 0$ such that for all
  $\lambda \ge 1$ and all eigenfunctions $e_\lambda$ with $-\Delta e_\lambda = \lambda^2 e_\lambda$,
  $\int_{A_\lambda} |e_\lambda|^p \, dV \ge C \int_{S^m} |e_\lambda|^p \, dV$.
* TGCC: there exist $c > 0$ and $\rho > 0$ such that for any closed geodesic $\gamma \subset S^m$
  and $\lambda \ge 1$,
  $\mathrm{vol}(A_\lambda \cap \mathcal{T}_{c\lambda^{-1/2}}(\gamma)) /
   \mathrm{vol}(\mathcal{T}_{c\lambda^{-1/2}}(\gamma)) \ge \rho$,
  where $\mathcal{T}_R(\gamma)$ is the $R$-neighborhood of $\gamma$.

Modelling choices (standard facts, not changes of the claim):
* $S^m$ is the unit sphere of $\mathbb{R}^{m+1}$; its Riemannian volume is a constant multiple of
  Mathlib's `Measure.toSphere` of Lebesgue measure. Both conditions are invariant under scaling the
  measure, so the constant is irrelevant.
* The Laplace-Beltrami eigenvalues of $S^m$ are $k(k+m-1)$, $k \in \mathbb{N}$, and the
  (complex-valued, as in the paper) eigenfunctions for $k(k+m-1)$ are exactly the restrictions to
  $S^m$ of complex homogeneous harmonic polynomials of degree $k$ on $\mathbb{R}^{m+1}$
  (spherical harmonics). So $\lambda$ ranges over $\lambda_k = \sqrt{k(k+m-1)}$, and
  $\lambda_k \ge 1$ iff $k \ge 1$.
* The sets are indexed by the spectral parameter. The paper quantifies TGCC over all real
  $\lambda \ge 1$, but the LS condition is vacuous at $\lambda$ outside the spectrum, so the
  paper's (proved) necessity direction only makes sense with $\lambda$ restricted to the spectrum;
  we index $A$ by $k \ge 1$, i.e. $A_{\lambda_k} = A\,k$, and require TGCC at every $\lambda_k$.
* Closed geodesics of $S^m$ are great circles, i.e. $S^m \cap W$ for a 2-dimensional linear
  subspace $W$; the Riemannian distance on $S^m$ is the angle $\arccos \langle x, y\rangle$
  (`InnerProductGeometry.angle`). The tube is the open $R$-neighborhood (the boundary is null).
* The ratio condition is written as $\rho \cdot \mathrm{vol}(T) \le \mathrm{vol}(A \cap T)$,
  equivalent since every tube has positive finite measure.
* The sets $A_\lambda$ are assumed measurable (implicit in the paper, which integrates over them).
-/

namespace OMA.S_arxiv_2506_22759

open MeasureTheory

/-- Ambient Euclidean space `ℝ^(m+1)`. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-- The standard unit sphere `S^m ⊆ ℝ^(m+1)`. -/
abbrev Sph (m : ℕ) := Metric.sphere (0 : E m) 1

/-- The surface measure on `S^m` (a constant multiple of the Riemannian volume). -/
noncomputable abbrev vol (m : ℕ) : Measure (Sph m) := (volume : Measure (E m)).toSphere

/-- The Euclidean Laplacian of a polynomial in `m+1` variables. -/
noncomputable def polyLaplacian (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

/-- `f` is a (complex) spherical harmonic of degree `k` on `S^m`, i.e. an eigenfunction of the
Laplace-Beltrami operator with `-Δ f = k(k+m-1) f`: the restriction of a homogeneous harmonic
polynomial of degree `k`. -/
def IsEigenfunction (m k : ℕ) (f : Sph m → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin (m + 1)) ℂ, P.IsHomogeneous k ∧ polyLaplacian m P = 0 ∧
    ∀ x : Sph m, f x = MvPolynomial.eval (fun i => (((x : E m) i : ℝ) : ℂ)) P

/-- The frequency `λ_k = √(k(k+m-1))`, so that the eigenvalue is `λ_k ^ 2`. -/
noncomputable def lam (m k : ℕ) : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) + (m : ℝ) - 1))

/-- `A` (with `A k` playing the role of `A_{λ_k}`) is `L^p`-Logvinenko-Sereda for eigenfunctions. -/
def IsLpLogvinenkoSeredaEigen (m : ℕ) (p : ℝ) (A : ℕ → Set (Sph m)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f : Sph m → ℂ, IsEigenfunction m k f →
    C * ∫ x, ‖f x‖ ^ p ∂(vol m) ≤ ∫ x in A k, ‖f x‖ ^ p ∂(vol m)

/-- The open `R`-neighborhood (for the geodesic distance) of the great circle `S^m ∩ W`. -/
def tube (m : ℕ) (W : Submodule ℝ (E m)) (R : ℝ) : Set (Sph m) :=
  {x | ∃ y : Sph m, (y : E m) ∈ W ∧ InnerProductGeometry.angle (x : E m) (y : E m) < R}

/-- The tubular geometric control condition (eq. (8.2)). -/
def TGCC (m : ℕ) (A : ℕ → Set (Sph m)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Submodule ℝ (E m), Module.finrank ℝ W = 2 →
    ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal ρ * vol m (tube m W (c * lam m k ^ (-(1 / 2 : ℝ)))) ≤
        vol m (A k ∩ tube m W (c * lam m k ^ (-(1 / 2 : ℝ))))

/-- Conjecture 20 of arXiv 2506.22759. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
      (IsLpLogvinenkoSeredaEigen m p A ↔ TGCC m A) := by
  sorry

end OMA.S_arxiv_2506_22759
