import Mathlib

/-!
# Non-linear positive map

Source: https://mathoverflow.net/questions/211274
Credit: @harryxo

The second question asks whether there are nonlinear positive maps that preserve
Hermiticity and fail complete positivity, with genuinely matrix-valued output.
`main` asserts the existence of such a map. A disproof would rule out every
finite-dimensional example of this form.

Formalization notes:
* The source asks for an example. The domain and codomain dimensions are existential.
* Positive means preserving positive semidefinite complex matrices. Hermiticity
  preserving means sending Hermitian matrices to Hermitian matrices.
* Amplification applies the map to each block of a complex block matrix. Complete
  positivity requires positivity of every finite amplification, including for a
  nonlinear map.
* Nonlinearity excludes representation by a complex linear map. The last clause
  implements the update by requiring some output to differ from every scalar matrix.
-/

open scoped ComplexOrder

namespace OMA.S_mo_211274

/-- Apply a matrix-valued function to the blocks of a block matrix. -/
def amplify {n m k : ℕ} (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  fun p q => f (fun i j => A (p.1, i) (q.1, j)) p.2 q.2

theorem main :
    ∃ (n m : ℕ) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (f A).PosSemidef) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian → (f A).IsHermitian) ∧
      ¬ (∀ (k : ℕ) (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
        A.PosSemidef → (amplify f A).PosSemidef) ∧
      ¬ (∃ L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
        ∀ A, L A = f A) ∧
      (∃ A, ∀ c : ℂ, f A ≠ c • 1) := by
  sorry

end OMA.S_mo_211274
