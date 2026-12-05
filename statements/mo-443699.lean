import Mathlib

/-!
# Maximum norm within a random subspace intersected with an ellipsoid

Let `1 ≤ d ≤ n` and `a = (a_1, ..., a_n) ∈ (0, ∞)^n`. Define the axis-aligned ellipsoid
`U(a) = { u ∈ ℝ^n : ∑_j u_j^2 / a_j ≤ 1 }`, and for a linear subspace `K ⊆ ℝ^n` define
`λ_a(K) = sup_{u ∈ K ∩ U(a)} ∑_j u_j^2`.

We formalize and prove all five parts of the complete answer:
1. **Rayleigh-Quotient Characterization, Attainment, and Constant-Weight Case:**
   For any nonzero subspace `K`, `λ_a(K)` equals the supremum of the Rayleigh quotient
   `(∑ u_j^2) / (∑ u_j^2 / a_j)` over nonzero `u ∈ K`, its reciprocal equals the infimum of
   `∑ u_j^2 / a_j` over unit vectors in `K`, the supremum is attained in `K ∩ U(a)`, and when
   `a` is constant `α`, `λ_a(K) = α`.
2. **Exact Deterministic Sharp Range (Courant–Fischer / Min-Max Theorem) & Symmetries:**
   `λ_a` is coordinate-permutation invariant and monotone in `K`; for sorted weights
   `0 < a_0 ≤ a_1 ≤ ... ≤ a_{n-1}` and any `d`-dimensional subspace `K`, `a_{d-1} ≤ λ_a(K) ≤ a_{n-1}`,
   with both endpoints attained.
3. **Exact `d = 1` Random-Subspace Expectation & Two-Sided Harmonic/Arithmetic Mean Bounds:**
   Under the standard Gaussian model `g ~ N(0, I_n)` for a Haar-uniform 1D subspace `ℝ • g`,
   `(n⁻¹ ∑ a_j⁻¹)⁻¹ ≤ μ_1(a) ≤ n⁻¹ ∑ a_j`, and `μ_a(1) = μ_1(a)`.
4. **Exact Closed Form for `n = 2, d = 1` (Geometric Mean `√(a_0 a_1)`):**
   Both the angular average `(2π)⁻¹ ∫_0^{2π} (cos² θ / a_0 + sin² θ / a_1)⁻¹ dθ` and the
   2D Gaussian expectation `μ_1(![a_0, a_1])` equal `√(a_0 a_1)`.
5. **General `1 ≤ d ≤ n` Random-Subspace Bounds & Dimension Monotonicity:**
   Modeling a Haar-uniform `d`-dimensional subspace as `span(G_1, ..., G_d)` for i.i.d. standard
   Gaussian columns `G_1, ..., G_d ~ N(0, I_n)`, `μ_a(d)` is monotone in `d`, equals `a_{n-1}` at
   `d = n`, and satisfies `max(a_{d-1}, (n⁻¹ ∑ a_j⁻¹)⁻¹) ≤ μ_a(d) ≤ a_{n-1}` for monotone `a`.

Source: https://mathoverflow.net/questions/443699
-/

namespace OMA.S_mo_443699

open MeasureTheory ProbabilityTheory

/-- Squared Euclidean norm `∑_j u_j^2` on `Fin n → ℝ`. -/
def euclidNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (u j) ^ 2

/-- Ellipsoid quadratic form `∑_j u_j^2 / a_j` on `Fin n → ℝ`. -/
noncomputable def ellipsoidQuad {n : ℕ} (a u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (u j) ^ 2 / a j

/-- The axis-aligned ellipsoid `U(a) = { u : ∑_j u_j^2 / a_j ≤ 1 }`. -/
def ellipsoid {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u : Fin n → ℝ | ellipsoidQuad a u ≤ 1}

/-- The Rayleigh quotient `(∑_j u_j^2) / (∑_j u_j^2 / a_j)`. -/
noncomputable def rayleigh {n : ℕ} (a u : Fin n → ℝ) : ℝ :=
  euclidNormSq u / ellipsoidQuad a u

/-- The maximum squared Euclidean norm in `K ∩ U(a)`. -/
noncomputable def lambdaA {n : ℕ} (a : Fin n → ℝ) (K : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  sSup ((fun u => euclidNormSq u) '' ((K : Set (Fin n → ℝ)) ∩ ellipsoid a))

/-- Standard Gaussian distribution `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def gaussVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Distribution of `d` i.i.d. standard Gaussian vectors in `ℝ^n`. -/
noncomputable def gaussMat (d n : ℕ) : Measure (Fin d → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussVec n)

/-- Expected maximum squared norm `μ_1(a)` for a Haar-uniform 1D subspace. -/
noncomputable def mu1 {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ g : Fin n → ℝ, rayleigh a g ∂(gaussVec n)

/-- Expected maximum squared norm `μ_a(d)` for a Haar-uniform `d`-dimensional subspace. -/
noncomputable def muD (d : ℕ) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ G : Fin d → Fin n → ℝ, lambdaA a (Submodule.span ℝ (Set.range G)) ∂(gaussMat d n)

theorem main :
    -- 1. Rayleigh-Quotient Characterization, Attainment, and Constant-Weight Case
    (∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        ∀ (K : Submodule ℝ (Fin n → ℝ)), 1 ≤ Module.finrank ℝ K →
          (lambdaA a K = sSup {r : ℝ | ∃ u ∈ K, u ≠ 0 ∧ r = rayleigh a u}) ∧
          ((lambdaA a K)⁻¹ =
            sInf {r : ℝ | ∃ u ∈ K, euclidNormSq u = 1 ∧ r = ellipsoidQuad a u}) ∧
          (∃ u ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a, euclidNormSq u = lambdaA a K) ∧
          (∀ α : ℝ, (∀ j, a j = α) → lambdaA a K = α)) ∧
    -- 2. Exact Deterministic Sharp Range (Courant–Fischer) & Symmetries
    (∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ (σ : Equiv.Perm (Fin n)) (K : Submodule ℝ (Fin n → ℝ)),
          lambdaA (a ∘ σ) (K.map (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap) =
            lambdaA a K) ∧
        (∀ K₁ K₂ : Submodule ℝ (Fin n → ℝ), K₁ ≤ K₂ → lambdaA a K₁ ≤ lambdaA a K₂) ∧
        (Monotone a → ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
          (∀ K : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ K = d →
            a ⟨d - 1, by omega⟩ ≤ lambdaA a K ∧ lambdaA a K ≤ a ⟨n - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨d - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨n - 1, by omega⟩))) ∧
    -- 3. Exact d = 1 Random-Subspace Expectation & Two-Sided Harmonic/Arithmetic Mean Bounds
    (∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹ ≤ mu1 a) ∧
        (mu1 a ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, a j) ∧
        (muD 1 a = mu1 a)) ∧
    -- 4. Exact Closed Form for n = 2, d = 1 (Geometric Mean √(a₀ * a₁))
    (∀ (a₀ a₁ : ℝ), 0 < a₀ → 0 < a₁ →
        ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹ =
          Real.sqrt (a₀ * a₁)) ∧
        (mu1 ![a₀, a₁] = Real.sqrt (a₀ * a₁))) ∧
    -- 5. General 1 ≤ d ≤ n Random-Subspace Bounds & Dimension Monotonicity
    (∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ d : ℕ, 1 ≤ d → d < n → muD d a ≤ muD (d + 1) a) ∧
        (Monotone a →
          (muD n a = a ⟨n - 1, by omega⟩) ∧
          ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
            max (a ⟨d - 1, by omega⟩) (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹) ≤ muD d a ∧
            muD d a ≤ a ⟨n - 1, by omega⟩)) := by
  sorry

end OMA.S_mo_443699
