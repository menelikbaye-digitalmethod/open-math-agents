import Mathlib

/-!
# Is every quasi-nilpotent element in a C*-algebra a norm-limit of nilpotent elements?

Source: https://mathoverflow.net/questions/420506

Known for `B(H)` with `H` separable (Herrero et al.), the Calkin algebra and AF-algebras.
The question asks about all C*-algebras. This statement records the affirmative claim.

Conventions:
* An element `a` is quasi-nilpotent if its spectrum is `{0}`, that is, its spectral radius
  is `0`.
* The statement is made for unital C*-algebras (Mathlib's `CStarAlgebra`). This loses
  nothing. If `A` is non-unital, apply the unital statement in the unitization `Ã = ℂ ⊕ A`.
  A nilpotent `λ + b` of `Ã` has `λ = 0` (apply the scalar-part character), so nilpotents
  of `Ã` near `a ∈ A` already lie in `A`.
-/

namespace OMA.S_mo_420506

theorem main : ∀ (A : Type) [CStarAlgebra A] (a : A),
    spectralRadius ℂ a = 0 → a ∈ closure {x : A | IsNilpotent x} := by
  sorry

end OMA.S_mo_420506
