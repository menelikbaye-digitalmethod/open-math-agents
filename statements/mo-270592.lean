import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Is there an anti-commutator analog of Zassenhaus formula?

Source: https://mathoverflow.net/questions/270592
Credit: @yhay81

The question asks for an anti-commutator analog of the Zassenhaus formula. On the way it
reports the anti-commutator analog of the BCH formula it found:
`e^A B e^A = B + {B,A} + (1/2!) {{B,A},A} + (1/3!) {{{B,A},A},A} + ⋯`, where
`{X, A} = X A + A X`.

That identity is stated here, in every complete normed algebra over `ℝ` (for instance square
matrices with an operator norm): with `L X = X A + A X`, the series `∑_k (1/k!) L^k(B)`
converges to `e^A B e^A`.

Not stated here: the Zassenhaus-type formula the question asks for.
-/

namespace OMA.S_mo_270592

/-- `e^A B e^A = ∑_k (1/k!) L^k(B)` with `L X = {X, A} = X A + A X`. -/
theorem main :
    ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸),
      HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (fun X => X * A + A * X)^[k] B)
        (NormedSpace.exp A * B * NormedSpace.exp A) := by
  sorry

end OMA.S_mo_270592
