import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Degenerate Matrix Perturbation Theory (Kato Eigenprojection & Effective Hamiltonian Expansion)

Source: https://mathoverflow.net/questions/121111 (Denys, 7 February 2013).

Consider a block-diagonal unperturbed complex matrix `M₀ = diag(0_k, B)` on `Fin k ⊕ Fin m`
where `B` is invertible (for instance the OP's `4 × 4` matrix with eigenvalues `{0, 0, a, -a}`,
given by `k = 2, m = 2, B = diag(a, -a)` with `a ≠ 0`), perturbed to
`M(ε) = M₀ + ε • M₁ = [[ε A, ε U], [ε V, B + ε D]]`.

This file formalizes the complete degenerate perturbation theory package answering MO 121111:
1. **Exact Schur-complement secular equation:** For invertible `B + ε D - λ I`,
   `det(M(ε) - λ I) = det(B + ε D - λ I) · det(ε A - λ I - ε² U (B + ε D - λ I)⁻¹ V)`,
   and for `ε ≠ 0`, `λ = ε μ` is an eigenvalue of `M(ε)` iff `μ` solves the reduced `k × k`
   secular equation `det(A - μ I - ε U (B + ε (D - μ I))⁻¹ V) = 0`.
2. **Kato's perturbed eigenprojection `P(ε)` and effective `k × k` reduced Hamiltonian `H_eff(ε)`:**
   For small `‖ε‖`, there exist an exact invariant projection `P(ε)` (`P² = P`, `P M(ε) = M(ε) P`,
   `tr P(ε) = k`) with Kato expansion `P(ε) = P₀ + ε P₁ + O(ε²)` (where
   `P₀ = [[I, 0], [0, 0]]`, `P₁ = [[0, -U B⁻¹], [-B⁻¹ V, 0]]`), and a `k × k` effective operator
   `H_eff(ε) = ε A - ε² U B⁻¹ V + O(ε³)` whose eigenvalues are exact eigenvalues of `M(ε)`.
3. **Explicit `{0, 0, a, -a}` (`k = 2, m = 2, B = diag(a, -a)`) degenerate eigenvalue series:**
   - First-order splitting (distinct eigenvalues `μ₁ ≠ μ₂` of `A` with biorthogonal left/right
     eigenvectors `w_r, u_r`): exact eigenvalues `λ_r(ε) = ε μ_r - ε² (w_rᵀ U B⁻¹ V u_r) + O(ε³)`.
   - Pure second-order splitting (`A = 0`, distinct eigenvalues `ν₁ ≠ ν₂` of `-U B⁻¹ V`):
     exact eigenvalues `λ_r(ε) = ε² ν_r + O(ε³)`.
-/

namespace OMA.S_mo_121111

open Matrix

/-- Unperturbed block-diagonal matrix `M₀ = diag(0, B)` on `Fin k ⊕ Fin m`. -/
def unperturbed {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 0 0 B

/-- Perturbed matrix `M(ε) = M₀ + ε • [[A, U], [V, D]]`. -/
def perturbed {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε : ℂ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
  unperturbed B + ε • Matrix.fromBlocks A U V D

/-- Unperturbed eigenprojection `P₀ = diag(I_k, 0_m)` onto the `0`-eigenspace. -/
def katoP0 (k m : ℕ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 1 0 0 0

/-- First-order Kato eigenprojection correction `P₁ = [[0, -U B⁻¹], [-B⁻¹ V, 0]]`. -/
noncomputable def katoP1 {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (U : Matrix (Fin k) (Fin m) ℂ) (V : Matrix (Fin m) (Fin k) ℂ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 (-U * B⁻¹) (-B⁻¹ * V) 0

/-- Complete degenerate matrix perturbation theory package answering MO 121111. -/
theorem main :
    (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε lam : ℂ),
      IsUnit (B + ε • D - lam • 1).det →
      (perturbed B A U V D ε - lam • 1).det =
        (B + ε • D - lam • 1).det *
          (ε • A - lam • 1 - (ε ^ 2) • (U * (B + ε • D - lam • 1)⁻¹ * V)).det) ∧
    (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε μ : ℂ),
      ε ≠ 0 → IsUnit (B + ε • (D - μ • 1)).det →
      ((perturbed B A U V D ε - (ε * μ) • 1).det = 0 ↔
        (A - μ • 1 - ε • (U * (B + ε • (D - μ • 1))⁻¹ * V)).det = 0)) ∧
    (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ),
      IsUnit B.det →
      ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
        ∃ (P : ℂ → Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ)
          (H_eff : ℂ → Matrix (Fin k) (Fin k) ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            P ε * P ε = P ε ∧
            P ε * perturbed B A U V D ε = perturbed B A U V D ε * P ε ∧
            (P ε).trace = (k : ℂ) ∧
            (∀ i j, ‖(P ε - (katoP0 k m + ε • katoP1 B U V)) i j‖ ≤ C * ‖ε‖ ^ 2) ∧
            (∀ lam : ℂ, (H_eff ε - lam • 1).det = 0 →
              (perturbed B A U V D ε - lam • 1).det = 0) ∧
            (∀ i j, ‖(H_eff ε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))) i j‖ ≤ C * ‖ε‖ ^ 3)) ∧
    (∀ (a : ℂ), a ≠ 0 →
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
      ∀ (A U V D : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : ℂ)
        (u₁ u₂ w₁ w₂ : Fin 2 → ℂ),
        μ₁ ≠ μ₂ →
        A *ᵥ u₁ = μ₁ • u₁ → A *ᵥ u₂ = μ₂ • u₂ →
        w₁ ᵥ* A = μ₁ • w₁ → w₂ ᵥ* A = μ₂ • w₂ →
        w₁ ⬝ᵥ u₁ = 1 → w₂ ⬝ᵥ u₂ = 1 →
        ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            (perturbed B A U V D ε - lam₁ ε • 1).det = 0 ∧
            (perturbed B A U V D ε - lam₂ ε • 1).det = 0 ∧
            ‖lam₁ ε - (ε * μ₁ - ε ^ 2 * (w₁ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₁)))‖ ≤ C * ‖ε‖ ^ 3 ∧
            ‖lam₂ ε - (ε * μ₂ - ε ^ 2 * (w₂ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₂)))‖ ≤ C * ‖ε‖ ^ 3) ∧
    (∀ (a : ℂ), a ≠ 0 →
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
      ∀ (U V D : Matrix (Fin 2) (Fin 2) ℂ) (ν₁ ν₂ : ℂ),
        ν₁ ≠ ν₂ →
        (-(U * B⁻¹ * V)).trace = ν₁ + ν₂ →
        (-(U * B⁻¹ * V)).det = ν₁ * ν₂ →
        ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            (perturbed B 0 U V D ε - lam₁ ε • 1).det = 0 ∧
            (perturbed B 0 U V D ε - lam₂ ε • 1).det = 0 ∧
            ‖lam₁ ε - ε ^ 2 * ν₁‖ ≤ C * ‖ε‖ ^ 3 ∧
            ‖lam₂ ε - ε ^ 2 * ν₂‖ ≤ C * ‖ε‖ ^ 3) := by
  sorry

end OMA.S_mo_121111
