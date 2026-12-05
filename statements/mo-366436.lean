import Mathlib

/-!
# Is End - {0} = Aut for derivation Lie algebra?

Source: https://mathoverflow.net/questions/366436 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: is it true that every nonzero endomorphism of the Lie `C`-algebra
`C[x_1, ..., x_n] d/dx_1 + ... + C[x_1, ..., x_n] d/dx_n` is an automorphism? (The asker notes
that a positive answer implies the Jacobian conjecture for affine `n`-space, and asks whether it
is equivalent or stronger; that follow-up is not formalized.) The question has no answer on the
source page.

`main` states the affirmative answer for every `n`; a disproof would answer no.

Formalization notes.
* The Lie algebra in question is the Lie algebra of polynomial vector fields, that is, of all
  `C`-derivations of the polynomial ring `C[x_1, ..., x_n]`: every derivation is uniquely
  `sum_i f_i d/dx_i`. It is Mathlib's `Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)`
  with the commutator bracket.
* An endomorphism is a Lie algebra homomorphism from this Lie algebra to itself; it is an
  automorphism when it is bijective.
* For `n = 0` the Lie algebra is zero and the statement is vacuous.
-/

namespace OMA.S_mo_366436

/-- The Lie algebra of polynomial vector fields in `n` variables over `ℂ`. -/
abbrev W (n : ℕ) : Type := Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)

/-- Every nonzero Lie algebra endomorphism of `W n` is bijective. -/
theorem main : ∀ (n : ℕ) (φ : W n →ₗ⁅ℂ⁆ W n), φ ≠ 0 → Function.Bijective φ := by
  sorry

end OMA.S_mo_366436
