import Mathlib

/-!
# Trace adjoint of the linearized measurement coefficient

Sangsidhya Kar, *A Dynamic Central Limit Theorem for Mean-Field Quantum
Filtering*, Lemma 4.6, equation (21).
https://arxiv.org/abs/2609.13346

The measurement derivative at a density matrix and its observable-side adjoint
are dual under the bilinear trace pairing. Both terms involving the trace of
the measurement operator are retained in the adjoint.
-/

namespace OMA.S_arxiv_2609_13346

open scoped ComplexOrder Matrix

variable {d : ℕ}

def measurementDerivative (L γ ξ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ

def measurementAdjoint (L A γ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  A * L + Lᴴ * A - ((L + Lᴴ) * γ).trace • A - (A * γ).trace • (L + Lᴴ)

theorem main :
    ∀ (d : ℕ) (_hd : 2 ≤ d) (L A γ ξ : Matrix (Fin d) (Fin d) ℂ)
    (_hγ : γ.PosSemidef) (_htr : γ.trace = 1),
    (A * measurementDerivative L γ ξ).trace =
      (measurementAdjoint L A γ * ξ).trace := by
  sorry

end OMA.S_arxiv_2609_13346
