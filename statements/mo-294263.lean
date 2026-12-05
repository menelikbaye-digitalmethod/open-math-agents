import Mathlib

/-!
# The adjoint characteristic polynomial from a root system

Source: https://mathoverflow.net/questions/294263

Multiply the linear factors obtained by evaluating every root on a Cartan
element. Multiply also by the zero-eigenvalue factor of degree the rank of
the root system. This constructs the full adjoint characteristic polynomial
from the root system alone, with multiplicities even on root hyperplanes.
-/

namespace OMA.S_mo_294263

open LieAlgebra Polynomial
open scoped BigOperators

noncomputable def rootPolynomial {ι V W : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : RootPairing ι ℂ V W) (h : W) : ℂ[X] :=
  X ^ Module.finrank ℂ W * ∏ i, (X - C (P.toLinearMap (P.root i) h))

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieAlgebra.IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (h : H), (LieAlgebra.ad ℂ L (h : L)).charpoly =
        rootPolynomial (LieAlgebra.IsKilling.rootSystem H) h := by
  sorry

end OMA.S_mo_294263
