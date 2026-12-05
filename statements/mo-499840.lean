import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic

/-!
# Number of real forms of abelian nilpotent Lie algebra

Source: https://mathoverflow.net/questions/499840.
Credit: @yhay81

The question considers the abelian three-dimensional algebra `𝔤` of `4 × 4` matrices
`[[0, a, b, c], [0, 0, 0, a], [0, 0, 0, b], [0, 0, 0, 0]]` and asks for its real forms up to
conjugacy by `GL(4, ℝ)`. As an example it states that the algebra `𝔤₁` of the matrices
`[[0, a, b, c], [0, 0, 0, b], [0, 0, 0, a], [0, 0, 0, 0]]` is not conjugate to `𝔤` over `ℝ`, but is
conjugate to it over `ℂ`. That claim is stated here: with the parameters `a, b, c` real
(respectively complex), there is no invertible real matrix `P` with `P 𝔤 P⁻¹ = 𝔤₁`, and there
is an invertible complex matrix `P` with `P 𝔤 P⁻¹ = 𝔤₁`. Invertibility is written as
`P * Q = 1` for some `Q`, and `P 𝔤 P⁻¹` is the set of all `P * M * Q`, `M ∈ 𝔤`.

Not stated here: the full count of the real forms of `𝔤` up to conjugacy (an answer says there
are exactly three) and the general method asked for.
-/

namespace OMA.S_mo_499840

/-- `𝔤₁` is not conjugate to `𝔤` over `ℝ`, but it is conjugate to `𝔤` over `ℂ`. -/
theorem main :
    (¬ ∃ P Q : Matrix (Fin 4) (Fin 4) ℝ, P * Q = 1 ∧
        {N | ∃ a b c : ℝ, N = P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q} =
        {N | ∃ a b c : ℝ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]}) ∧
    (∃ P Q : Matrix (Fin 4) (Fin 4) ℂ, P * Q = 1 ∧
        {N | ∃ a b c : ℂ, N = P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q} =
        {N | ∃ a b c : ℂ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]}) := by
  sorry

end OMA.S_mo_499840
