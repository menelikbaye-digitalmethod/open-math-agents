import Mathlib

/-!
# Class of differentiated Gamma functions: are there any algebras where they are elementary?

Source: https://mathoverflow.net/questions/381282
Credit: @bry789123-star

Among its arguments that differentiated Gamma functions are nearly elementary, the post states
the identity `(1/π) ψ(1 - x/π) - (1/π) ψ(x/π) = cot x`, where `ψ` is the digamma function
(standard definition, not spelled out in the post: `ψ = Γ'/Γ`, Mathlib's `Complex.digamma`).
It is stated here for every complex `x` at which `cot x` is defined (`sin x ≠ 0`), which is also
exactly where both digamma values are finite. The post's question (whether these functions
become elementary in some extended algebra) is not what is stated.
-/

open Real

namespace OMA.S_mo_381282

theorem main : ∀ x : ℂ, Complex.sin x ≠ 0 →
    (1 / (π : ℂ)) * Complex.digamma (1 - x / π) - (1 / (π : ℂ)) * Complex.digamma (x / π) =
      Complex.cot x := by
  sorry

end OMA.S_mo_381282
