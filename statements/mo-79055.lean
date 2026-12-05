import Mathlib

/-!
# Quadratic forms question

Source: https://mathoverflow.net/questions/79055

Formalisation notes.
* F is a field of characteristic not 2, written as (2 : F) ≠ 0.
* The question asks for the implication (4) ⇒ (5) of an exercise in
  Szymiczek's book: if the diagonal form ⟨1, a, b, ab⟩ is isotropic for all
  a, b in F^× (nonzero elements of F), then ⟨1, a⟩ is universal for all a
  in F^×. Only this implication is formalised; the other items of the
  exercise (I^2(F) = 0, Witt ring, hyperbolic, ⟨a, b⟩ universal) are left out.
* Diagonal forms are written out in coordinates instead of through Mathlib's
  QuadraticForm API. ⟨1, a, b, ab⟩ is isotropic means that
  x^2 + a y^2 + b z^2 + a b w^2 = 0 for some x, y, z, w in F, not all zero.
  ⟨1, a⟩ is universal means that it represents every nonzero element c of F:
  c = x^2 + a y^2 for some x, y in F (zero is always represented).
-/

namespace OMA.S_mo_79055

theorem main : ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
    (∀ a b : F, a ≠ 0 → b ≠ 0 → ∃ x y z w : F,
      ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
        x ^ 2 + a * y ^ 2 + b * z ^ 2 + a * b * w ^ 2 = 0) →
    ∀ a : F, a ≠ 0 → ∀ c : F, c ≠ 0 → ∃ x y : F, x ^ 2 + a * y ^ 2 = c := by
  sorry

end OMA.S_mo_79055
