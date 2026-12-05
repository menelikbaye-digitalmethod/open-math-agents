import Mathlib

/-!
# The Mason-Stothers theorem (abc for polynomials)

The question asks whether it is known unconditionally that the abc conjecture cannot fail along a
variety, using polynomial identities `a + b - c = f g` whose radical has small degree. Formalized
here: the unconditional polynomial abc theorem (Mason-Stothers): for coprime nonzero polynomials
with `a + b + c = 0`, each degree is below the degree of the radical of `abc`, unless all three
derivatives vanish.

Source: https://mathoverflow.net/questions/414431
-/

namespace OMA.S_mo_414431

theorem main : ∀ (k : Type) [Field k] [DecidableEq k] (a b c : Polynomial k), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → a + b + c = 0 →
    (a.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree) ∨
    (Polynomial.derivative a = 0 ∧ Polynomial.derivative b = 0 ∧ Polynomial.derivative c = 0) := by
  sorry

end OMA.S_mo_414431
