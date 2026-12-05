import Mathlib
open scoped NumberField

/-! Source: https://mathoverflow.net/questions/364927 -/

namespace OMA.S_mo_364927

/-- For a nonzero algebraic integer, the principal ideal is prime exactly
when the absolute field norm matches the norm of some nonzero prime ideal
containing it. Equivalently one can compare the absolute field norm with
the residue-field size at each candidate prime above its rational divisors.
The zero element generates the zero prime ideal. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K),
    (Ideal.span ({a} : Set (𝓞 K))).IsPrime ↔
      a = 0 ∨ ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ a ∈ P ∧
        (Algebra.norm ℤ a).natAbs = Ideal.absNorm P := by sorry

end OMA.S_mo_364927
