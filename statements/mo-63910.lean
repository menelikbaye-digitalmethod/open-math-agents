import Mathlib

/-!
# Flatness of the dual and double dual

https://mathoverflow.net/questions/63910

The answer gives a criterion for the dual of a finitely generated module over
a commutative Noetherian ring to be flat. The criterion is precisely flatness
of the double dual.
-/

namespace OMA.S_mo_63910

theorem main : ∀ (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M],
    Module.Flat R (Module.Dual R M) ↔
      Module.Flat R (Module.Dual R (Module.Dual R M)) := by
  sorry

end OMA.S_mo_63910
