import Mathlib

/-!
# Reverse mathematics of Noetherian rings over `ℚ`

Source: https://mathoverflow.net/questions/381946
Credit: @yhay81

The question takes the Hilbert basis theorem over the rationals in the form "for every `n ∈ ℕ`
every ideal of the polynomial ring `ℚ[x₁, …, xₙ]` is finitely generated", recalls Simpson's
result that (in second-order arithmetic) this is stronger than `EFA`, and asks how strong the
statement is for specific small `n`.

Stated here: that form of the Hilbert basis theorem, in ordinary mathematics (Lean's classical
foundations).

Not stated here: the questions about its strength over weak subsystems of arithmetic, for all `n`
or for specific `n`.
-/

namespace OMA.S_mo_381946

/-- For every `n`, every ideal of `ℚ[x₁, …, xₙ]` is finitely generated. -/
theorem main : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)), I.FG := by
  sorry

end OMA.S_mo_381946
