import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Complex.Basic

/-!
# Spectrum of an almost Hamiltonian matrix

Source: https://mathoverflow.net/questions/463808
Credit: @yhay81

The question considers the complex block matrix `N = [[A, B], [C, -A^*]]`, where `A` is diagonal,
`B = B^*`, and `C` has rank one but is not Hermitian, and the matrix `M = [[A, B], [C^*, -A^*]]`.
The asker states: "I was able to prove that without any additional hypothesis,
`λ ∈ σ(N) ⟹ -conj λ ∈ σ(M)`". That claim is stated here, with the blocks indexed by `Fin n`,
`A^*` the conjugate transpose, and `σ` the spectrum of a square complex matrix.

Not stated here: the question itself, which asks for extra conditions under which `N` has the same
spectrum as the Hamiltonian matrix `[[A, B], [(C + C^*)/2, -A^*]]`.
-/

namespace OMA.S_mo_463808

open Matrix

/-- If `λ` is an eigenvalue of `N = [[A, B], [C, -A^*]]` then `-conj λ` is an eigenvalue of
`M = [[A, B], [C^*, -A^*]]`, under the hypotheses of the question. -/
theorem main :
    ∀ (n : ℕ) (d : Fin n → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ),
      B.conjTranspose = B → C.rank = 1 → C.conjTranspose ≠ C →
      ∀ μ : ℂ,
        μ ∈ spectrum ℂ (fromBlocks (diagonal d) B C (-(diagonal d).conjTranspose)) →
        -(starRingEnd ℂ μ) ∈
          spectrum ℂ (fromBlocks (diagonal d) B C.conjTranspose (-(diagonal d).conjTranspose)) := by
  sorry

end OMA.S_mo_463808
