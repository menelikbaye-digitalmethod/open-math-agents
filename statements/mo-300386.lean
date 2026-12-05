import Mathlib

/-!
# MathOverflow 300386

Source: https://mathoverflow.net/questions/300386

Let g be a complex semisimple Lie algebra and (e, f, h) a principal sl₂-triple:
[h, e] = 2e, [h, f] = -2f, [e, f] = h, and e is regular, meaning that the
centralizer of e has dimension equal to the rank of g. Let gₑ be that
centralizer, and let x lie in the affine space f + gₑ. Is it true that
g = gₑ ⊕ [x, g]?

The sl₂ relations are Mathlib's IsSl2Triple (ordered as h, e, f). The
centralizer of e is the kernel of ad e, and [x, g] is the range of ad x.
The internal direct sum is expressed as IsCompl of those two subspaces.
Finite-dimensionality is the usual meaning of a complex semisimple Lie algebra.
-/

open LieAlgebra Module

namespace OMA.S_mo_300386

universe u

/-- The centralizer of an element in a Lie algebra. -/
abbrev centralizerOf (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L] (e : L) :
    Submodule R L :=
  (ad R L e).ker

theorem main :
    ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
      [IsSemisimple ℂ L] (h e f : L),
      IsSl2Triple h e f →
      finrank ℂ (centralizerOf ℂ L e) = rank ℂ L →
      ∀ x : L, x - f ∈ centralizerOf ℂ L e →
        IsCompl (centralizerOf ℂ L e) (ad ℂ L x).range := by
  sorry

end OMA.S_mo_300386
