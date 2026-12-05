import Mathlib

/-!
# Do coproducts injections of Heyting algebras have left and right adjoints?

Source: https://mathoverflow.net/questions/462061 (user713327, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Given two Heyting algebras `A` and `B`, let `A + B` be their coproduct in the
category of Heyting algebras. Is it true that the inclusion `A → A + B` always has a left and
a right adjoint?" Context given in the source: by Pitts' uniform interpolation theorem for
intuitionistic logic (1992), this holds when `B` is finitely presented; the author can also
show it when `B` is a free Heyting algebra over a distributive lattice, a finite or a linear
Heyting algebra, and that the class of such `B` is closed under subalgebras and products.

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* The coproduct is any colimit cocone of the pair `A`, `B` in Mathlib's category `HeytAlg` of
  Heyting algebras and Heyting homomorphisms (coproducts being unique up to isomorphism), and
  the inclusion is its first leg.
* Adjoints are adjoints of the inclusion as a monotone map between the two posets, that is,
  Galois connections: a left adjoint `l` with `l x ≤ a ↔ x ≤ i a` and a right adjoint `r`
  with `i a ≤ x ↔ a ≤ r x`. They are not required to be Heyting homomorphisms.

Status (not part of the statement): no answer was posted.

Not stated here: the stronger property mentioned in the source (that the dual map of Esakia
spaces is open).
-/

namespace OMA.S_mo_462061

open CategoryTheory Limits

universe u

theorem main :
    ∀ (A B : HeytAlg.{u}) (c : BinaryCofan A B), IsColimit c →
      (∃ l : c.pt → A, GaloisConnection l c.inl) ∧
      (∃ r : c.pt → A, GaloisConnection c.inl r) := by
  sorry

end OMA.S_mo_462061
