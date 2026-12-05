import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic derivative of tr(T(λ) log T(λ)) along a segment of density matrices

For real symmetric positive semidefinite matrices T₁, T₂ of unit trace, let
T(λ) = T₁ + λ (T₂ - T₁) and f(λ) = tr(T(λ) log T(λ)) = ∑ μ_i log μ_i (with 0 log 0 = 0).
Conjecture: f'(λ) = tr(P_{ker T₁} T₂) log(λ) + O(1) as λ → 0⁺.

Source: https://mathoverflow.net/questions/392789
-/

namespace OMA.S_mo_392789

/-- Spectral entropy tr(A log A) = ∑_i μ_i log μ_i of a real Hermitian matrix A. -/
noncomputable def spectralEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : A.IsHermitian then
    ∑ i : Fin n, h.eigenvalues i * Real.log (h.eigenvalues i)
  else 0

/-- Trace of P_{ker T₁} T₂ computed in the orthonormal eigenbasis of a Hermitian matrix T₁. -/
noncomputable def kerProjTrace {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : T₁.IsHermitian then
    ∑ i : Fin n,
      if h.eigenvalues i = 0 then
        dotProduct (h.eigenvectorBasis i : Fin n → ℝ)
          (T₂.mulVec (h.eigenvectorBasis i : Fin n → ℝ))
      else 0
  else 0

theorem main :
    ∀ (n : ℕ) (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ),
      T₁.PosSemidef → T₂.PosSemidef → T₁.trace = 1 → T₂.trace = 1 →
      let f : ℝ → ℝ := fun lam => spectralEntropy (T₁ + lam • (T₂ - T₁))
      ∃ C δ : ℝ, 0 < δ ∧
        ∀ lam : ℝ, 0 < lam → lam < δ →
          |deriv f lam - kerProjTrace T₁ T₂ * Real.log lam| ≤ C := by
  sorry

end OMA.S_mo_392789
