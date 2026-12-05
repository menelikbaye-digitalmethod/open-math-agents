import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Subcritical Bifurcations in the Kuramoto Model with Positive Coupling

Source: https://arxiv.org/abs/2001.11011
Credit: @alireza-karimi

Timothy Ferguson, "Subcritical Bifurcations in the Kuramoto Model with Positive Coupling"
(arXiv:2001.11011, 2020), studies the Kuramoto model on a ring network of `n ≥ 3` oscillators
with positive coupling strengths `γ_i > 0`:
  `dθ_i / dt = ω_i + σ (γ_i sin(θ_{i+1} - θ_i) - γ_{i-1} sin(θ_i - θ_{i-1}))`,
rewritten as `dθ/dt = ω - σ g(θ, γ)` with Jacobian `J(θ, γ) = B diag(γ cos η) Bᵀ`, reduced
determinant `det_Red(J) = det(P J Pᵀ)` (where the rows of `P` form an orthonormal basis of `1^⊥`),
vector field `v(θ, γ) = -Pᵀ adj(P J Pᵀ) P g(θ, γ)`, normal `n(θ, γ) = ∇_θ det_Red(J)`, and
inner product `δ(θ, γ) = n(θ, γ)ᵀ v(θ, γ)`.

The paper states three precise open conjectures/unproved claims in Section 2 (plus an informal
global "S-curve" conjecture in the abstract and Section 3, where "S-curve" is not given a
formal definition in the text):
1. **Local subcritical saddle-node & isolatedness of `V` (Abstract; Section 2, eq. (2.8) and
   p. 4):** Generically on the bifurcation locus `det_Red(J(θ₀, γ)) = 0`, `δ(θ₀, γ) < 0`
   (with `γ > 0`, `σ₀ > 0`, `ω = σ₀ g(θ₀, γ)`), `(θ₀, σ₀)` is an isolated zero of the analytic
   variety `V = {(θ, σ) : σ g(θ, γ) = ω and det_Red(J(θ, γ)) = 0}` modulo translations by `ℝ • 1`,
   and locally the phase-locked solution set `{σ g(θ, γ) = ω}` modulo `ℝ • 1` is a single regular
   differentiable branch undergoing a subcritical fold at `(θ₀, σ₀)` separating `det_Red < 0`
   from `det_Red > 0` with no other branches.
2. **Non-vanishing of `ℓ_I` (Section 2, p. 7, following Theorem 4):** For every `n ≥ 3` and every
   nonempty `I ⊆ {1, ..., n}`, the analytic function `ℓ_I(θ) = lim_{τ → ∞} (1/τ) det(R_τ(θ)_I)`
   is not identically zero, where `R_τ(θ) = τ S(θ) + (1/2)(T(θ) + T(θ)ᵀ)` and
   `T(θ) = A(θ) (Bᵀ)⁺ C(θ)` with `(Bᵀ)⁺` the Moore-Penrose pseudoinverse of `Bᵀ`.
3. **Sharpness of Theorem 5 for `n ∈ {3, 4}` (Section 2, p. 8, following the proof of
   Theorem 5):** For `n = 3` and `n = 4`, no configuration `(θ, γ)` with `γ > 0`,
   `det_Red(J(θ, γ)) = 0`, and `J(θ, γ)` positive semidefinite (equivalently `a₁ = 0` and
   `a_i ≥ 0` for `2 ≤ i ≤ n - 1` in the characteristic polynomial) satisfies `δ(θ, γ) < 0`.

Modelling choices:
* Indices modulo `n` are represented on `Fin n` via `nextIdx` and `prevIdx`.
* Translation invariance by `ℝ • 1` is quotiented canonically via the affine hyperplane slice
  `∑ i, θ i = ∑ i, θ₀ i`.
* "Generically" in (1) is formalized in the standard topological sense: on an open dense subset
  of the bifurcation locus `BifLocus n P` with its subspace topology.
* Positive semidefiniteness of the symmetric Laplacian `J(θ, γ)` in (3) is equivalent to
  Ferguson's characteristic polynomial conditions `a_i ≥ 0` for all `i`.
-/

namespace OMA.S_arxiv_2001_11011

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor `(i - 1) mod n` on `Fin n`. -/
def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Edge angle differences `η_i = θ_{i+1} - θ_i` along the ring edges `e_i = (i, i+1)`. -/
def eta {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  θ (nextIdx i) - θ i

/-- The Kuramoto ring vector field `g(θ, γ)_i = -γ_i sin η_i + γ_{i-1} sin η_{i-1}`
(Ferguson, Definition 1). -/
noncomputable def gVec {n : ℕ} (θ γ : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(γ i * Real.sin (eta θ i)) + γ (prevIdx i) * Real.sin (eta θ (prevIdx i))

/-- Oriented incidence matrix `B` of the `n`-cycle (Ferguson, Definition 4):
`B_{ij} = 1` if `i = j + 1`, `-1` if `i = j`, and `0` otherwise. -/
def incidenceB (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = nextIdx j then (1 : ℝ) else 0) - (if i = j then (1 : ℝ) else 0)

/-- The symmetric Laplacian Jacobian `J(θ, γ) = B diag(γ cos η) Bᵀ`
(Ferguson, Definition 1 and eq. (5.5)). -/
noncomputable def jacMat {n : ℕ} (θ γ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  incidenceB n * Matrix.diagonal (fun k => γ k * Real.cos (eta θ k)) * (incidenceB n).transpose

/-- `P` is an `(n - 1) × n` matrix whose rows form an orthonormal basis of `1^⊥`
(Ferguson, Definition 1). -/
def IsOrthoProj (n : ℕ) (P : Matrix (Fin (n - 1)) (Fin n) ℝ) : Prop :=
  P * P.transpose = 1 ∧ P.mulVec (fun _ => (1 : ℝ)) = 0

/-- The reduced determinant `det_Red(J(θ, γ)) = det(P J(θ, γ) Pᵀ)` (Ferguson, Theorem 1). -/
noncomputable def detRed {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ γ : Fin n → ℝ) : ℝ :=
  Matrix.det (P * jacMat θ γ * P.transpose)

/-- The vector field `v(θ, γ) = -Pᵀ adj(P J(θ, γ) Pᵀ) P g(θ, γ)` (Ferguson, Definition 2). -/
noncomputable def vVec {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ γ : Fin n → ℝ) : Fin n → ℝ :=
  -(P.transpose.mulVec ((Matrix.adjugate (P * jacMat θ γ * P.transpose)).mulVec (P.mulVec (gVec θ γ))))

/-- The gradient `n(θ, γ) = ∇_θ det_Red(J(θ, γ))` (Ferguson, Definition 2). -/
noncomputable def nVec {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ γ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => deriv (fun t => detRed P (Function.update θ j t) γ) (θ j)

/-- The inner product `δ(θ, γ) = n(θ, γ)ᵀ v(θ, γ)` (Ferguson, Definition 2). -/
noncomputable def delta {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ γ : Fin n → ℝ) : ℝ :=
  ∑ i, nVec P θ γ i * vVec P θ γ i

/-- The bifurcation locus `(2.5)` of Ferguson's Theorem 2: positive couplings `γ > 0`,
`σ₀ > 0`, `det_Red(J(θ₀, γ)) = 0`, and `δ(θ₀, γ) < 0`. -/
def BifLocus (n : ℕ) (P : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) :=
  {p | (∀ i, 0 < p.2.1 i) ∧ 0 < p.2.2 ∧
    detRed P p.1 p.2.1 = 0 ∧ delta P p.1 p.2.1 < 0}

/-- Local isolatedness of `(θ₀, σ₀)` in `V` modulo `ℝ • 1` and exact local subcritical
saddle-node curve characterization (Ferguson, eq. (2.8) and p. 4). -/
def IsLocalSubcriticalAndIsolated {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ₀ γ : Fin n → ℝ) (σ₀ : ℝ) : Prop :=
  let ω : Fin n → ℝ := fun i => σ₀ * gVec θ₀ γ i
  (∃ U : Set ((Fin n → ℝ) × ℝ), IsOpen U ∧ (θ₀, σ₀) ∈ U ∧
    ∀ p ∈ U, (∑ i, p.1 i = ∑ i, θ₀ i) → (∀ i, p.2 * gVec p.1 γ i = ω i) →
      detRed P p.1 γ = 0 → p = (θ₀, σ₀)) ∧
  (∃ (η : ℝ) (U : Set ((Fin n → ℝ) × ℝ)) (θc : ℝ → Fin n → ℝ) (σc : ℝ → ℝ)
      (v₀ : Fin n → ℝ),
    0 < η ∧ IsOpen U ∧ (θ₀, σ₀) ∈ U ∧
    θc 0 = θ₀ ∧ σc 0 = σ₀ ∧ v₀ ≠ 0 ∧
    (∀ p ∈ U, ((∑ i, p.1 i = ∑ i, θ₀ i) ∧ ∀ i, p.2 * gVec p.1 γ i = ω i) ↔
      ∃ τ ∈ Set.Ioo (-η) η, p = (θc τ, σc τ)) ∧
    (∀ τ ∈ Set.Ioo (-η) 0, detRed P (θc τ) γ < 0) ∧
    (∀ τ ∈ Set.Ioo 0 η, 0 < detRed P (θc τ) γ) ∧
    HasDerivAt σc 0 0 ∧
    HasDerivAt θc v₀ 0 ∧
    (∀ τ₁ τ₂, -η < τ₁ → τ₁ < τ₂ → τ₂ ≤ 0 → σc τ₁ < σc τ₂) ∧
    (∀ τ₁ τ₂, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ < η → σc τ₂ < σc τ₁))

/-- `h(x)_i = ∏_{j ≠ i} x_j` (Ferguson, Definition 3). -/
def hVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, x j

/-- `A(θ)_{ij} = n · ∂/∂θ_j h(cos η)_i` (Ferguson, Definition 4). -/
noncomputable def matA {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (n : ℝ) * deriv (fun t => hVec (fun k => Real.cos (eta (Function.update θ j t) k)) i) (θ j)

/-- `C(θ)` (Ferguson, Definition 4). -/
noncomputable def matC {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      (n : ℝ) * (∑ k ∈ Finset.univ.erase i, Real.sin (eta θ k) / Real.cos (eta θ k)) *
        hVec (fun k => Real.cos (eta θ k)) j
    else
      -(n : ℝ) * (Real.sin (eta θ i) / Real.cos (eta θ i)) *
        hVec (fun k => Real.cos (eta θ k)) j

/-- `S(θ)_{ij} = n² h(cos η)_i h(cos η)_j` (Ferguson, Definition 4). -/
noncomputable def matS {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (n : ℝ) ^ 2 * hVec (fun k => Real.cos (eta θ k)) i * hVec (fun k => Real.cos (eta θ k)) j

/-- Moore-Penrose pseudoinverse relation `X = M⁺` for real square matrices. -/
def IsMoorePenrose {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M * X * M = M ∧ X * M * X = X ∧ (M * X).transpose = M * X ∧ (X * M).transpose = X * M

/-- `T(θ) = A(θ) (Bᵀ)⁺ C(θ)` (Ferguson, Definition 4). -/
noncomputable def matT {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  matA θ * X * matC θ

/-- `R_τ(θ) = τ S(θ) + (1/2)(T(θ) + T(θ)ᵀ)` (Ferguson, Definition 5). -/
noncomputable def matR {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (θ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  τ • matS θ + ((1 / 2 : ℝ) • (matT X θ + (matT X θ).transpose))

/-- The three formal open conjectures/claims of Ferguson (arXiv:2001.11011):
1. Generically on the bifurcation locus `(2.5)`, the bifurcation is locally a subcritical
   saddle-node bifurcation and `(θ₀, σ₀)` is an isolated zero of `V` modulo `ℝ • 1`.
2. For every `n ≥ 3` and every nonempty `I ⊆ Fin n`, `ℓ_I(θ) = lim_{τ → ∞} (1/τ) det(R_τ(θ)_I)`
   is not identically zero.
3. For `n ∈ {3, 4}`, no positive-coupling configuration with `det_Red(J(θ, γ)) = 0` and
   `J(θ, γ) ⪰ 0` has `δ(θ, γ) < 0` (Theorem 5's `n ≥ 5` bound is sharp). -/
theorem main :
    (∀ (n : ℕ), 3 ≤ n → ∀ (P : Matrix (Fin (n - 1)) (Fin n) ℝ), IsOrthoProj n P →
      ∃ W : Set (BifLocus n P), IsOpen W ∧ Dense W ∧
        ∀ p ∈ W, IsLocalSubcriticalAndIsolated P p.1.1 p.1.2.1 p.1.2.2) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (X : Matrix (Fin n) (Fin n) ℝ),
      IsMoorePenrose (incidenceB n).transpose X →
      ∀ (I : Finset (Fin n)), I.Nonempty →
        ∃ (θ : Fin n → ℝ) (c : ℝ), c ≠ 0 ∧
          Filter.Tendsto
            (fun τ : ℝ =>
              (1 / τ) * Matrix.det ((matR X τ θ).submatrix (Subtype.val : I → Fin n) Subtype.val))
            Filter.atTop (nhds c)) ∧
    (∀ (n : ℕ), n = 3 ∨ n = 4 →
      ∀ (P : Matrix (Fin (n - 1)) (Fin n) ℝ), IsOrthoProj n P →
      ∀ (θ γ : Fin n → ℝ), (∀ i, 0 < γ i) →
        detRed P θ γ = 0 →
        (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * (jacMat θ γ).mulVec x i) →
        0 ≤ delta P θ γ) := by
  sorry

end OMA.S_arxiv_2001_11011
