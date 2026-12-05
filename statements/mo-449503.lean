import Mathlib

namespace OMA.S_mo_449503

/--
Title: Unicity of modifications of vector bundle on a regular base
Source: https://mathoverflow.net/questions/449503

The proposed uniqueness, specialized to the regular scheme `Spec ℤ`, the
prime divisor `(2)`, the trivial line bundle and the zero subspace of its
fibre. A coherent subsheaf of the structure sheaf is represented by a
finitely generated ideal `I`. The image on the fibre is zero exactly when
`I ≤ (2)` (the residue field is already `ℤ/(2)`). Being an isomorphism off
this divisor says that `I` is contained in no prime outside `V(2)`:
localizing an ideal at a prime gives the unit ideal exactly when that prime
does not contain it.
-/
theorem main :
    ∃! I : Ideal ℤ, I.FG ∧ I ≤ Ideal.span ({2} : Set ℤ) ∧
      ∀ P : Ideal ℤ, P.IsPrime → I ≤ P → Ideal.span ({2} : Set ℤ) ≤ P := by
  sorry

end OMA.S_mo_449503
