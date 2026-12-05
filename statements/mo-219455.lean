import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Endofunctors on the category of groups which are Galois-related to a linear map

Source: https://mathoverflow.net/questions/219455

The question asks for a nonidentity example of a Galois-related pair. Here
nonidentity means the group endofunctor is not naturally isomorphic to the
identity on the category of all groups. The relation is a group isomorphism
for every rational polynomial, including zero, whose Galois group is trivial
under Mathlib's splitting-field convention. The universe lift places the
input Galois group in the universe of the endofunctor.
-/

namespace OMA.S_mo_219455

open CategoryTheory
open scoped Polynomial

universe u

theorem main :
    ∃ (T : ℚ[X] →ₗ[ℚ] ℚ[X]) (F : GrpCat.{u} ⥤ GrpCat.{u}),
      ¬ Nonempty (F ≅ 𝟭 GrpCat.{u}) ∧
        ∀ f : ℚ[X], Nonempty ((T f).Gal ≃* F.obj (GrpCat.of (ULift.{u} f.Gal))) := by
  sorry

end OMA.S_mo_219455
