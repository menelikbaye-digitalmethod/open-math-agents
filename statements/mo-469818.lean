import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic

/-!
# Tips for how I can proceed with my Lie theoretical problem?

Source: https://mathoverflow.net/questions/469818.
Credit: @yhay81

The question considers `φ(P) = U₁† P U₁ + U₂† P U₂` for `n × n` unitary matrices `U₁, U₂` and the
(invertible) generalized Pauli matrices `P ≠ I`, and asks how to characterize the `Uᵢ` with
`φ(P) = 0`. The answer (collecting the comments) states that this is impossible for any odd `n`,
since `φ(P) = 0` means that `P` and `-P` are conjugate while `det(-P) = -det P` for odd `n`; and
that for `n = 2` it works with `U₂ = U₁ [[0, 1], [-1, 0]]`.

Stated here:

* the odd case: for odd `n`, every invertible `P` (`det P ≠ 0`, as for the generalized Pauli
  matrices) and all unitary `U₁, U₂`: `U₁† P U₁ + U₂† P U₂ ≠ 0`;
* the claim for `n = 2` is false as stated: for the Sylvester generalized Pauli matrices
  `X = [[0, 1], [1, 0]]`, `Z = [[1, 0], [0, -1]]` and `XZ = [[0, -1], [1, 0]]`, no unitary
  `U₁, U₂` give `φ(P) = 0` for all three `P` (conjugation by `U₂ U₁†` would send `X ↦ -X` and
  `Z ↦ -Z`, hence `XZ ↦ XZ`). In particular `U₂ = U₁ [[0, 1], [-1, 0]]` does not work.

Not stated here: the characterization for even `n ≥ 4` and the sums with more than two terms.
-/

namespace OMA.S_mo_469818

open Matrix

/-- `φ(P) ≠ 0` for odd `n`; for `n = 2`, `φ` never vanishes on all of `X`, `Z`, `XZ`. -/
theorem main :
    (∀ n : ℕ, Odd n → ∀ (P : Matrix (Fin n) (Fin n) ℂ), P.det ≠ 0 →
      ∀ U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ U₂ ∈ Matrix.unitaryGroup (Fin n) ℂ,
        U₁.conjTranspose * P * U₁ + U₂.conjTranspose * P * U₂ ≠ 0) ∧
    (∀ U₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ U₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      ¬ (∀ P ∈ ({!![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -1; 1, 0]} :
          Set (Matrix (Fin 2) (Fin 2) ℂ)),
        U₁.conjTranspose * P * U₁ + U₂.conjTranspose * P * U₂ = 0)) := by
  sorry

end OMA.S_mo_469818
