import Mathlib

/-!
# Catenarity of monoid algebras

Source: https://mathoverflow.net/questions/212537

A commutative ring `A` is catenary if for all prime ideals `p ⊆ q` of `A`, all maximal chains of
prime ideals from `p` to `q` are finite and have the same length. A noetherian ring `R` is
universally catenary if every finitely generated `R`-algebra is catenary. Let `R` be universally
catenary and `M` a commutative monoid. The monoid algebra `R[M]` is catenary when `M` is finitely
generated (then `R[M]` is a finitely generated `R`-algebra), when `M` is cancellative and torsionfree
of rank one (Améziane, Dobbs and Kabbaj), and when `M` is a torsionfree group of finite rank
(Améziane, Costa, Kabbaj and Zarzuela), but not in general: the polynomial ring over `ℚ` in countably
many variables is not catenary (Dobbs, Fontana and Kabbaj).

Question: if `M` is cancellative and torsionfree of finite rank, is `R[M]` catenary? `main` states
the answer yes. A disproof is a universally catenary ring `R` and such a monoid `M` for which `R[M]`
is not catenary.

Formalization: `IsCatenary A` says that for primes `p ≤ q` there is `n : ℕ` such that every maximal
chain in the interval `[p, q]` of `PrimeSpectrum A` has exactly `n` elements (an infinite chain has
`encard = ⊤`). A cancellative torsionfree commutative monoid of rank `r` embeds in its group of
differences, a torsionfree abelian group of rank `r`, which embeds in `ℚ ^ r`; conversely every
submonoid of `ℚ ^ r` is cancellative and torsionfree of rank at most `r`. As `R[M]` depends on `M`
only up to isomorphism, `main` lets `M` range over the submonoids of `Fin r → ℚ`, written additively,
and `R[M]` is `AddMonoidAlgebra R M`. Rings range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_212537

def IsCatenary (A : Type*) [CommRing A] : Prop :=
  ∀ p q : PrimeSpectrum A, p ≤ q → ∃ n : ℕ, ∀ c : Set (Set.Icc p q),
    IsMaxChain (· ≤ ·) c → c.encard = n

def IsUniversallyCatenary (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (A : Type) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsCatenary A

theorem main : ∀ (R : Type) [CommRing R], IsUniversallyCatenary R →
    ∀ (r : ℕ) (M : AddSubmonoid (Fin r → ℚ)), IsCatenary (AddMonoidAlgebra R M) := by
  sorry

end OMA.S_mo_212537
