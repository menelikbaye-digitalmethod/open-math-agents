import Mathlib

/-!
# Cardinalities of quotients by two principal ideals

Source: https://mathoverflow.net/questions/506166
Credit: @tewald2024

The generators are nonzero and the domain is arbitrary. The submodule K is the
product ideal viewed inside the intersection, via its inclusion into R.
-/

universe u

namespace OMA.S_mo_506166

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] (a b : R), a ≠ 0 → b ≠ 0 →
      let I : Ideal R := Ideal.span {a}
      let J : Ideal R := Ideal.span {b}
      let K : Submodule R ↥(I ⊓ J : Ideal R) :=
        Submodule.comap (I ⊓ J : Ideal R).subtype (I * J)
      Cardinal.mk (↥(I ⊓ J : Ideal R) ⧸ K) ≤ Cardinal.mk (R ⧸ (I ⊔ J)) := by
  sorry

end OMA.S_mo_506166
