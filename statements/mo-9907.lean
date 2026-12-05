import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Diagonalizing matrices over cyclotomic fields with unitaries

Source: https://mathoverflow.net/questions/9907

The fixed embedding is represented by taking the number field \(F\) inside \(\mathbb C\).
For every such \(F\) stable under complex conjugation, every unitary matrix \(U\) over \(F\),
and every overfield \(E\) in which \(U\) is diagonalizable, the question is whether there
is a single field over \(E\) obtained by the proposed construction for every diagonalizer
\(M\) over \(E\). The construction adjoins the complex square roots of all eigenvalues
of \(M^\dagger M\). Adjoining both signs is equivalent to adjoining one root per eigenvalue.
The generators and Galois questions in the post concern this proposed intrinsic field.
The quantifiers include cyclotomic \(F\) and finite-order \(U\).
-/

namespace OMA.S_mo_9907

open Matrix

/-- The entries of the matrix belong to the given embedded field. -/
def HasEntriesIn {n : ℕ} (E : IntermediateField ℚ ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Prop :=
  ∀ i j, M i j ∈ E

/-- The invertible matrix \(M\) conjugates \(U\) to a diagonal matrix over \(E\). -/
def DiagonalizesOver {n : ℕ} (E : IntermediateField ℚ ℂ)
    (U M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  HasEntriesIn E M ∧ IsUnit M ∧
    ∃ d : Fin n → ℂ, (∀ i, d i ∈ E) ∧ M * U = diagonal d * M

/-- The field obtained by adjoining the square roots specified in the question. -/
noncomputable def normalizationField {n : ℕ} (E : IntermediateField ℚ ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : IntermediateField E ℂ :=
  IntermediateField.adjoin E {z : ℂ | (Mᴴ * M).charpoly.IsRoot (z ^ 2)}

/-- Does the proposed extension depend only on \(F,E,U\)? -/
theorem main :
    ∀ (F E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F),
      F ≤ E → (∀ z : ℂ, z ∈ F → star z ∈ F) →
      ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
        HasEntriesIn F U → Uᴴ * U = 1 →
        (∃ M, DiagonalizesOver E U M) →
        ∃ L : IntermediateField E ℂ,
          ∀ M, DiagonalizesOver E U M → normalizationField E M = L := by
  sorry

end OMA.S_mo_9907
