import Mathlib

/-!
# Irreducibility of f(X)+1 when f is reducible over ℚ

Source: https://mathoverflow.net/questions/390251
Credit: @jaredwilder

READING CHOICES:
- The first precise yes/no question is interpreted universally:
  for each reducible polynomial f over ℚ, must f+1 be irreducible?
- Reducible means a product of two nonunits over ℚ[X], excluding units,
  constants and the zero polynomial as degenerate inputs where appropriate.
- The shift by 1 is the constant polynomial 1.
- Irreducible is Mathlib's monoid-theoretic Irreducible predicate.
- The later request for literature and examples is not an additional
  mathematical assertion. The answer is negative even in degree two,
  as the thread's comments recognize.
-/

namespace OMA.S_mo_390251

def ReduciblePoly (f : Polynomial ℚ) : Prop :=
  ∃ a b : Polynomial ℚ, ¬ IsUnit a ∧ ¬ IsUnit b ∧ f = a * b

theorem main :
    ∀ f : Polynomial ℚ, ReduciblePoly f →
      Irreducible (f + 1) := by
  sorry

end OMA.S_mo_390251
