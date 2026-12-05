import Mathlib

/-!
# Schur stability of two image reconstruction operators

Source: D. Banerjee, K. N. Chaudhury, *On the Schur Stability of Some Image Reconstruction
Operators*, https://arxiv.org/abs/2509.06715 (Conjecture 1.1)

For real `n × n` matrices `W` and `B ≠ 0`, let `P(t) = W (I - t B)` and
`R(t) = I - W + (I + t B)⁻¹ (2 W - I)`. A matrix is (Schur) stable if its spectral radius, the
largest modulus of a complex eigenvalue, is less than one. `W` is stochastic if it is entrywise
nonnegative with `W e = e`, and primitive if some power of it is entrywise positive; its left
Perron vector `π` is positive with `πᵀ W = πᵀ` and `πᵀ e = 1`. The paper works with
nonsymmetric stochastic `W`.

**Conjecture 1.1.** Let `W` be primitive and stochastic, and let `B` be positive semidefinite
with `B e ≤ ϱ(B) e` and `πᵀ B e > 0`, where `π` is the left Perron eigenvector of `W`. Then
`P(t)` and `R(t)` are stable for all `0 < t < 2 / ϱ(B)`.

## Formalization notes

* `rho A` is the spectral radius of `A` viewed as a complex matrix.
* `B.PosSemidef` (over `ℝ`) includes symmetry.
* For positive semidefinite `B` and `t > 0`, `I + t B` is invertible, so `⁻¹` is the inverse.
-/

namespace OMA.S_arxiv_2509_06715

open Matrix

/-- Spectral radius of a real matrix: the largest modulus of a complex eigenvalue. -/
noncomputable def rho {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal

/-- `P(t) = W (I - t B)`. -/
def P {n : ℕ} (W B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  W * (1 - t • B)

/-- `R(t) = I - W + (I + t B)⁻¹ (2 W - I)`. -/
noncomputable def R {n : ℕ} (W B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - W + (1 + t • B)⁻¹ * (2 • W - 1)

/-- Conjecture 1.1 of Banerjee and Chaudhury. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (W B : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
      ¬ W.IsSymm → W ∈ rowStochastic ℝ (Fin n) → W.IsPrimitive →
      B ≠ 0 → B.PosSemidef →
      (∀ i, 0 < π i) → ∑ i, π i = 1 → π ᵥ* W = π →
      (∀ i, (B *ᵥ 1) i ≤ rho B) → 0 < π ⬝ᵥ (B *ᵥ 1) →
      ∀ t : ℝ, 0 < t → t < 2 / rho B → rho (P W B t) < 1 ∧ rho (R W B t) < 1 := by
  sorry

end OMA.S_arxiv_2509_06715
