import Mathlib

/-!
# Approximating ring maps of finite Tor-dimension

Source: https://mathoverflow.net/questions/352921
Asked by David Hansen.
Credit: @evnsnclr
-/

namespace OMA.S_mo_352921

open scoped TensorProduct

universe u

/-- The underlying module of the algebra has finite Tor-dimension over its base ring.
There is a uniform natural number bound above which Tor with every module vanishes.
Mathlib computes this Tor by resolving the second tensor factor. -/
def FiniteTorDimension (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ d : ℕ, ∀ i : ℕ, d < i → ∀ N : ModuleCat.{u} R,
    CategoryTheory.Limits.IsZero
      (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R S)).obj N)

/--
David Hansen, https://mathoverflow.net/questions/352921.

Every finitely presented commutative R-algebra S of finite Tor-dimension over R
is the base change of a finitely presented algebra S₀ of finite Tor-dimension
over a Noetherian ring R₀, along some ring homomorphism R₀ → R.

The opening sentence gives the arbitrary commutative base R and the two
hypotheses on S. The first question gives the Noetherian condition on R₀
and the corresponding two conditions on S₀. Rings are commutative and unital
throughout, as in the opening commutative algebra setting. The algebra
structures encode the unital ring maps. All rings and test modules are
taken in a common arbitrary universe. In both sentences finite presentation
means finite presentation as an algebra, and finite Tor-dimension is for
the underlying module over the base ring, with a separate bound for each
base ring. Base change in the first question is the ordinary tensor product,
and realization of the ring map is expressed by an R-algebra isomorphism.

Not stated here: the final question asks for the stronger finite-type condition
over ℤ. Only the first question is formalized.

Controls: for 1 ≤ m, n ≤ 12, enumerated the image and kernel of multiplication
by n in ℤ/mℤ. For base change of ℤ/nℤ from ℤ to ℤ/mℤ, the image cosets matched
reduction modulo gcd(m, n). For Tor in degree one from the two-term free
resolution of ℤ/nℤ over ℤ, the kernel had gcd(m, n) elements.
-/
theorem main :
    ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S],
    Algebra.FinitePresentation R S → FiniteTorDimension R S →
    ∃ (R₀ S₀ : Type u) (_ : CommRing R₀) (_ : CommRing S₀)
      (_ : Algebra R₀ R) (_ : Algebra R₀ S₀),
      IsNoetherianRing R₀ ∧
      Algebra.FinitePresentation R₀ S₀ ∧
      FiniteTorDimension R₀ S₀ ∧
      Nonempty ((R ⊗[R₀] S₀) ≃ₐ[R] S) := by
  sorry

end OMA.S_mo_352921

