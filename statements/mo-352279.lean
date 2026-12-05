import Mathlib

/-!
# Completely positive, unital maps acting on unitary operators

Source: https://mathoverflow.net/questions/352279

The question asks whether there exists a completely positive, irreducible, unital, primitive
linear map `E` on the operators on a finite-dimensional Hilbert space and a Hermitian unitary
operator `U` (so `Uᴴ = U` and `U^2 = 1`) such that `E U` is also a Hermitian unitary operator
not proportional to the identity.

The answer is yes, already on `M_2(ℂ)`. Here we formalize:
- `IsCompletelyPositive E`: every blockwise application of `E` preserves `Matrix.PosSemidef`;
- `E_star`: the Hilbert-Schmidt adjoint of `E`, satisfying `(Aᴴ * E B).trace = ((E_star A)ᴴ * B).trace`;
- irreducibility: `E_star` has a unique fixed point up to scaling, normalized to a strictly
  positive (`PosDef`) trace-1 density matrix `ρ`;
- primitivity: `1` is the only eigenvalue of `E` of modulus `≥ 1`, with 1-dimensional eigenspace
  spanned by `1`;
- a Hermitian unitary `U` whose image `E U` is also Hermitian unitary and not a scalar multiple
  of `1`.
-/

namespace OMA.S_mo_352279

open scoped ComplexOrder Matrix

/-- Complete positivity of a linear map `E : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)`: for every `k : ℕ` and
positive semidefinite `k × k` block matrix `M`, applying `E` blockwise yields a positive
semidefinite matrix. -/
def IsCompletelyPositive (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ), M.PosSemidef →
    (Matrix.of fun (ia jb : Fin k × Fin 2) =>
      E (Matrix.of fun r c => M (ia.1, r) (jb.1, c)) ia.2 jb.2).PosSemidef

theorem main :
    ∃ (E E_star : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ U : Matrix (Fin 2) (Fin 2) ℂ),
      IsCompletelyPositive E ∧
      E 1 = 1 ∧
      (∀ A B, (Aᴴ * E B).trace = ((E_star A)ᴴ * B).trace) ∧
      (E_star ρ = ρ ∧ ρ.PosDef ∧ ρ.trace = 1 ∧
        ∀ B, E_star B = B → ∃ c : ℂ, B = c • ρ) ∧
      (∀ (μ : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
        A ≠ 0 → E A = μ • A → 1 ≤ ‖μ‖ → μ = 1 ∧ ∃ c : ℂ, A = c • 1) ∧
      (Uᴴ = U ∧ U * U = 1 ∧ (¬ ∃ c : ℂ, U = c • 1) ∧
        (E U)ᴴ = E U ∧ E U * E U = 1 ∧ ¬ ∃ c : ℂ, E U = c • 1) := by
  sorry

end OMA.S_mo_352279
