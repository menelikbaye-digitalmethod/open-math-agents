import Mathlib

/-!
# A 2×2 tensor-decomposition criterion

A 2×2 matrix over any field is an outer product of two vectors exactly when
its determinant is zero. This solves the k=2, n=2, identity-transformation
special case of the decomposition question, including finite fields. It
makes no complexity claim for general T.

Source: https://mathoverflow.net/questions/282000
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_282000

theorem main : ∀ (K : Type*) [Field K] (a b c d : K),
  a*d=b*c ↔ ∃ p q r s : K, a=p*r ∧ b=p*s ∧ c=q*r ∧ d=q*s := by sorry

end OMA.S_mo_282000