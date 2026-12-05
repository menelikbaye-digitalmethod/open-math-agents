import Mathlib

/-!
# Torsion ideal in symmetric algebra

Source: https://mathoverflow.net/questions/219439 (Algirdas Rugys, 28 September 2015)
Credit: @sobrien032

Let $D$ be a commutative domain, $M$ a $D$-module without torsion, and $S(M)$ its symmetric algebra.

> Is the $D$-torsion ideal of $S(M)$ the prime ideal of $S(M)$?

`main` states the affirmative answer.

Conventions:
* `D` is a commutative integral domain and `M` is any torsion-free `D`-module, using
  `Module.IsTorsionFree`. The symmetric algebra is Mathlib's `SymmetricAlgebra D M`.
  The coefficient ring may be a field, and the module may be zero or infinitely generated.
* As clarified by the asker, the `D`-torsion ideal consists of elements `x` of the symmetric
  algebra with `d • x = 0` for some nonzero `d : D`. Mathlib's `D⁰` is the submonoid of
  non-zero-divisors, which in a domain is precisely the set of nonzero scalars. We use
  `Submodule.torsion'` with this scalar action to obtain an ideal of the symmetric algebra.
* The comment exchange reads “the prime ideal” as asking whether the torsion ideal is prime,
  expressed by `Ideal.IsPrime`. The subsequent discussion of prime submodules is a separate
  generalization. The question itself is stated in full.
-/

namespace OMA.S_mo_219439

open nonZeroDivisors

/-- The ideal of elements of the symmetric algebra killed by a nonzero scalar from `D`. -/
def torsionIdeal (D M : Type*) [CommRing D] [IsDomain D] [AddCommGroup M] [Module D M] :
    Ideal (SymmetricAlgebra D M) :=
  Submodule.torsion' (SymmetricAlgebra D M) (SymmetricAlgebra D M) D⁰

/-- The scalar torsion ideal of the symmetric algebra of a torsion-free module is prime. -/
theorem main :
    ∀ (D : Type*) [CommRing D] [IsDomain D] (M : Type*) [AddCommGroup M] [Module D M]
      [Module.IsTorsionFree D M], (torsionIdeal D M).IsPrime := by
  sorry

end OMA.S_mo_219439
