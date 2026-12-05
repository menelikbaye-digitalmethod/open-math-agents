import Mathlib

/-!
# morphism which is open but not universally open

Source: https://mathoverflow.net/questions/42775
Credit: @lucataco

The question quotes an example from a note. Let `k` be a field, `A = k[T]_(T)` the discrete
valuation ring obtained by localizing `k[T]` at the prime ideal `(T)`, and `Â` the completion
of `A` with respect to `(T)`, which (as the question says) is the power series ring `k[[T]]`.
The morphism `i : Spec(Â) → Spec(A)` is open; base-changing it along `j = i` gives
`i' : Spec(Â ⊗_A Â) → Spec(Â)`, and the note claims that `i'` is not an open morphism.
The asker writes that they cannot show that `i'` is not universally open and asks whether the
example is right and how to see it.

Status on the page: there is no answer. In a comment, the user BCnrd states that `i'` is
in fact open, by a flatness argument.

What `main` states: the claim of the note, for every field `k`, namely that the map
`Spec(Â ⊗_A Â) → Spec(Â)` is not an open map of topological spaces (a morphism of schemes is
called open when its underlying continuous map is open, as confirmed in the comments). The
underlying map of `Spec` of a ring homomorphism `f` is `PrimeSpectrum.comap f` in Mathlib.

Conventions and encoding choices:
* `A` is `Localization.AtPrime` of the ideal `(X)` of `k[X]`.
* `Â` is modelled by `PowerSeries k`, with the `A`-algebra structure that extends the
  inclusion `k[X] → k[[X]]`; this is the identification of the completion made in the
  question itself.
* `Â ⊗_A Â` is the tensor product of `A`-algebras, and `i'` is induced by the ring map
  `Â → Â ⊗_A Â`, `a ↦ a ⊗ 1` (the two factors play symmetric roles).

Not stated here: the side remarks (the separate example in EGA IV, and the asker's request
for other examples of open but not universally open morphisms).
-/

namespace OMA.S_mo_42775

universe u

open Polynomial

/-- The ideal `(X)` of `k[X]` is prime. -/
instance spanX_isPrime (k : Type u) [Field k] : (Ideal.span {(X : k[X])}).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

/-- The discrete valuation ring `A = k[T]_(T)`. -/
abbrev A (k : Type u) [Field k] : Type u :=
  Localization.AtPrime (Ideal.span {(X : k[X])})

/-- The ring homomorphism `A → k[[T]]` extending the inclusion `k[T] → k[[T]]`: a polynomial
outside `(T)` has nonzero constant term, so it is a unit in `k[[T]]`. -/
noncomputable def toPowerSeries (k : Type u) [Field k] : A k →+* PowerSeries k :=
  IsLocalization.lift (M := (Ideal.span {(X : k[X])}).primeCompl) (S := A k)
    (g := (Polynomial.coeToPowerSeries.ringHom : k[X] →+* PowerSeries k))
    (by
      intro y
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hy : (y : k[X]) ∉ Ideal.span {(X : k[X])} := y.2
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hy
      simpa [Polynomial.coeToPowerSeries.ringHom_apply] using isUnit_iff_ne_zero.mpr hy)

/-- `Â = k[[T]]` as an `A`-algebra. -/
noncomputable instance (k : Type u) [Field k] : Algebra (A k) (PowerSeries k) :=
  (toPowerSeries k).toAlgebra

theorem main : ∀ (k : Type u) [Field k],
    ¬ IsOpenMap (PrimeSpectrum.comap
      (algebraMap (PowerSeries k) (TensorProduct (A k) (PowerSeries k) (PowerSeries k)))) := by
  sorry

end OMA.S_mo_42775
