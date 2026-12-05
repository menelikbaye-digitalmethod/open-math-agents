import Mathlib

/-!
# Finite dimensionality of fibers of etale ring map

Source: https://mathoverflow.net/questions/331548 (user223794, 15 May 2019)
Credit: @sobrien032

Question (MathOverflow 331548, user223794, 2019):
> Let $A\rightarrow B$ be an etale map of rings (https://stacks.math.columbia.edu/tag/00U0).
> Then $$\sup_{P\in \text{Spec(A)}}\{\dim_{\kappa(P)}\kappa(P)\otimes_{A}B\}$$ exists and is
> finite, where $P\subset A$ runs throughout the prime ideals of $A$ and $\kappa(P)$ is the
> residue field at the prime ideal $P$.
> Why is that true? [...] I can only see why the $\dim_{\kappa(P)}\kappa(P)\otimes_{A}B$ is
> finite, but why is there a uniform bound?

`main` states the affirmative answer: the claim quoted above holds for every étale ring map.

Conventions:
* Rings are commutative (as in the Stacks project, which the question links), in arbitrary
  universes. The étale map `A → B` is an arbitrary ring homomorphism `f : A →+* B` with
  `f.Etale` (Mathlib's `RingHom.Etale`: `B` is a finitely presented and formally étale
  `A`-algebra via `f`, which is the Stacks project definition of étale ring map, tag 00U0).
  No finiteness, flatness or Noetherian hypothesis is added. `B` is an `A`-algebra via
  `f.toAlgebra`.
* `P` ranges over all of `PrimeSpectrum A`, i.e. all prime ideals of `A`, including those with
  empty fiber. `κ(P)` is Mathlib's `P.ResidueField` (the fraction field of `A/P`) and
  `κ(P) ⊗_A B` is `P.Fiber B`, which is by definition `P.ResidueField ⊗[A] B`.
* `dim_{κ(P)}` is the vector space dimension `Module.rank`, a cardinal, so no finiteness of the
  individual fibers is assumed in the statement.
* "the supremum exists and is finite" is stated as the conjunction of: the set of these
  dimensions is bounded above (so its supremum `⨆` is the genuine least upper bound in the
  conditionally complete lattice of cardinals), and this supremum is `< ℵ₀`, i.e. a natural
  number. This is the uniform bound the asker asks about. For `A` the zero ring, `Spec A` is
  empty and the supremum is `0`.
* Not stated: the request for an explanation ("why is that true?"), which is not a
  mathematical claim; a proof of `main` provides it.
-/

namespace OMA.S_mo_331548

universe u v

/-- For an étale ring map `A → B`, the dimensions `dim_{κ(P)} κ(P) ⊗_A B` over all primes `P`
of `A` have a supremum, and it is finite. -/
theorem main : ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] (f : A →+* B),
    f.Etale →
    letI : Algebra A B := f.toAlgebra
    BddAbove (Set.range fun P : PrimeSpectrum A ↦
        Module.rank P.asIdeal.ResidueField (P.asIdeal.Fiber B)) ∧
      (⨆ P : PrimeSpectrum A, Module.rank P.asIdeal.ResidueField (P.asIdeal.Fiber B)) <
        Cardinal.aleph0 := by
  sorry

end OMA.S_mo_331548
