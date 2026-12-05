import Mathlib

/-!
# Milnor's link group for a trivial knot in a lens space

Source: https://mathoverflow.net/questions/395170
Credit: @harryxo

The source gives the complement group of the trivial knot in the lens space L(p,q) as
ℤ * (ℤ/pℤ). It asks for an explicit description of the quotient by
the commutator subgroup of the kernel of the map to π₁(L(p,q)), and asks
when that quotient is isomorphic to the original free product.

Formalization notes
* The free-product description is the starting point supplied by the question. Filling
  the knot kills the meridian in the infinite cyclic factor and fixes the lens-space
  factor, so the map to the ambient fundamental group is the second projection.
* The lens-space order p is positive. The other lens-space parameter does not
  occur in the two groups or this projection.
* The regular wreath product on the right is the semidirect product of p copies
  of the infinite cyclic group by the cyclic group of order p, acting by regular
  permutation of the coordinates. The second assertion answers the comparison
  with the free product for every p, including p = 1.
-/

namespace OMA.S_mo_395170

abbrev Cyclic (p : ℕ) := Multiplicative (ZMod p)

abbrev Complement (p : ℕ) := Monoid.Coprod (Multiplicative ℤ) (Cyclic p)

abbrev filling (p : ℕ) : Complement p →* Cyclic p := Monoid.Coprod.snd

abbrev relationSubgroup (p : ℕ) : Subgroup (Complement p) :=
  ⁅(filling p).ker, (filling p).ker⁆

abbrev LinkGroup (p : ℕ) := Complement p ⧸ relationSubgroup p

theorem main : ∀ p : ℕ, 0 < p →
    Nonempty (LinkGroup p ≃* RegularWreathProduct (Multiplicative ℤ) (Cyclic p)) ∧
    (Nonempty (LinkGroup p ≃* Complement p) ↔ p = 1) := by
  sorry

end OMA.S_mo_395170
