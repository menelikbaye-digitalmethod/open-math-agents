import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Laplace spectrum on `U(n)`

Source: https://mathoverflow.net/questions/482122
Credit: @yhay81

The question considers `ψ : SU(n) × U(1) → U(n)`, `(w, z) ↦ z̄ · w`, and states that one can
show that `ψ` serves as a projection, making `SU(n) × U(1)` a principal `ℤ/n`-bundle over
`U(n)`. A comment adds that `ψ` is a surjective Lie group homomorphism with discrete kernel.

The algebraic content of that claim is formalized here, for every `n ≥ 1`, with `U(n)` the
unitary `n × n` complex matrices, `SU(n)` those of determinant `1`, and `U(1)` the complex
numbers of norm `1`: `ψ(w, z) = z̄ · w` lies in `U(n)`, `ψ` is multiplicative, `ψ` is
surjective, and `ψ(w, z) = 1` exactly when `z` is an `n`-th root of unity and `w = z · 1`
(so the kernel is a copy of the `n`-th roots of unity, cyclic of order `n`).

Not stated here: the topology of the bundle, and the questions themselves (the induced
bi-invariant metric on `U(n)` and the Laplace spectrum).
-/

namespace OMA.S_mo_482122

/-- `SU(n)`: unitary matrices of determinant `1`. -/
def SU (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {w | w ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ w.det = 1}

/-- `ψ(w, z) = z̄ · w`. -/
def ψ {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := star z • w

/-- `ψ` maps `SU(n) × U(1)` multiplicatively onto `U(n)`, with kernel the pairs
`(ζ · 1, ζ)` for `ζⁿ = 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ), w ∈ SU n → ‖z‖ = 1 →
        ψ w z ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      (∀ (w w' : Matrix (Fin n) (Fin n) ℂ) (z z' : ℂ), ψ (w * w') (z * z') = ψ w z * ψ w' z') ∧
      (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ w z, w ∈ SU n ∧ ‖z‖ = 1 ∧ ψ w z = U) ∧
      (∀ (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ), w ∈ SU n → ‖z‖ = 1 →
        (ψ w z = 1 ↔ z ^ n = 1 ∧ w = z • 1)) := by
  sorry

end OMA.S_mo_482122
