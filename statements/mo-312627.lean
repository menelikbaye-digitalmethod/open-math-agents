import Mathlib

/-!
# An annihilated element in a one-generator potential algebra

Source: https://mathoverflow.net/questions/312627

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the one-generator potential w=X⁴, the relation f=X³ gives the quotient
K[X]/(X³). The class of X² is nonzero and is annihilated by X. This answers
the question in the n=1 case; the principally interesting n=2 case is not
addressed.
-/
namespace OMA.S_mo_312627

theorem main : ∀ {K : Type*} [Field K],
    let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X^3}
    let x := Ideal.Quotient.mk I Polynomial.X
    x^2 ≠ 0 ∧ x*x^2 = 0 := by
  sorry
end OMA.S_mo_312627
