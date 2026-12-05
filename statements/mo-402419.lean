import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Defs

/-!
# Is there data base of quadratic fields which have abelian Hilbert class field?

Source: https://mathoverflow.net/questions/402419 (2021).
Credit: @yhay81

The question asks for a database of quadratic fields whose Hilbert class field is abelian over
`ℚ`. A comment explains the criterion: if `L/K` is the Hilbert class field of a quadratic field
`K`, then `Gal(L/ℚ) ≅ Gal(L/K) ⋊ ℤ/2ℤ`, where `ℤ/2ℤ` acts by `σ ↦ σ⁻¹`, and this implies that
`Gal(L/ℚ)` is abelian if and only if the class group of `K` (`≅ Gal(L/K)`) has exponent `1` or
`2`.

Stated here: the group-theoretic step of that criterion. For an abelian group `A` and the
action `φ` of `ℤ/2ℤ` (written `Multiplicative (ZMod 2)`) on `A` whose generator acts by
inversion, the semidirect product `A ⋊ ℤ/2ℤ` is commutative if and only if `a * a = 1` for every
`a ∈ A`, i.e. `A` has exponent `1` or `2`.

Not stated here: the Galois-theoretic description of `Gal(L/ℚ)`, class field theory, and the
request for a database.
-/

namespace OMA.S_mo_402419

/-- `A ⋊ ℤ/2ℤ` with the generator acting by inversion is abelian iff `A` has exponent dividing 2. -/
theorem main :
    ∀ (A : Type) [CommGroup A] (φ : Multiplicative (ZMod 2) →* MulAut A),
      φ (Multiplicative.ofAdd 1) = MulEquiv.inv A →
        ((∀ x y : A ⋊[φ] Multiplicative (ZMod 2), x * y = y * x) ↔ ∀ a : A, a * a = 1) := by
  sorry

end OMA.S_mo_402419
