import Mathlib

/-!
# MathOverflow 306306: Does the $G$-norm coincide with the ordinary norm for quasi-$G$-Galois extensions

Source: https://mathoverflow.net/questions/306306
Credit: @YevhenDiachenko0

A finite group `G` acts on a commutative ring `S` by ring automorphisms (not necessarily faithfully),
and `R ⊆ S` is the subring of all `G`-fixed elements (here: `algebraMap R S` is injective and its
range is exactly the set of fixed elements).  `S/R` is called quasi-`G`-Galois when `S` is a
projective `R`-module of rank `|G|`: finitely generated projective with rank `|G|` at every prime
(`Module.rankAtStalk`).  The question asks whether then the ordinary norm `N_{S/R}(s)` (determinant
of multiplication by `s`) always equals the `G`-norm `∏ g, g • s`.

Convention: for a finitely generated projective module the determinant of an endomorphism `φ` is
`det (φ ⊕ id_Q)` for any `Q` with `S × Q` finite free (it does not depend on `Q`; when `S` itself
is free one may take `Q` trivial and this is Mathlib's `Algebra.norm`).  `IsOrdinaryNorm R S s n`
says `n` is that determinant for `φ` = multiplication by `s`.  All types live in `Type`.
-/

namespace OMA.S_mo_306306

/-- `n` is the ordinary norm `N_{S/R}(s)`: the determinant of multiplication by `s` on the finitely
generated projective `R`-module `S`, computed in the standard way as `det (mul_s ⊕ id_Q)` for a
complement `Q` making `S × Q` finite free. -/
def IsOrdinaryNorm (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (s : S) (n : R) : Prop :=
  ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Free R (S × Q))
    (_ : Module.Finite R (S × Q)),
    n = LinearMap.det ((LinearMap.mulLeft R s).prodMap (LinearMap.id : Q →ₗ[R] Q))

theorem main : ∀ (R S G : Type) [CommRing R] [CommRing S] [Algebra R S] [Group G] [Fintype G]
    [MulSemiringAction G S],
    Function.Injective (algebraMap R S) →
    (∀ s : S, (∀ g : G, g • s = s) ↔ s ∈ Set.range (algebraMap R S)) →
    Module.Finite R S → Module.Projective R S →
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = Fintype.card G) →
    ∀ (s : S) (n : R), IsOrdinaryNorm R S s n → algebraMap R S n = ∏ g : G, g • s := by
  sorry

end OMA.S_mo_306306
