import Mathlib

namespace OMA.S_mo_380698

/-- Source: https://mathoverflow.net/questions/380698
The involution swapping the two factors of X×X has fixed set the diagonal,
which is homeomorphic to X. For X=T^n this gives an explicit action on T^(2n)
whose fixed set is T^n, as in the question. It does not classify arbitrary
involutions or formalize the torus identification. -/
theorem main : ∀ (X : Type) [TopologicalSpace X],
    (∀ p : X × X, Prod.swap (Prod.swap p) = p) ∧
    (∀ p : X × X, Prod.swap p = p ↔ p.1 = p.2) ∧
    Nonempty (X ≃ₜ {p : X × X // p.1 = p.2}) := by
  sorry

end OMA.S_mo_380698