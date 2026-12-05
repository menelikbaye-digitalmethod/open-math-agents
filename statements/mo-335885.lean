import Mathlib

namespace OMA.S_mo_335885

/-- A module is isoartinian if each descending chain of submodules stabilizes up to linear
isomorphism. The term at index zero can be prepended to a one-based chain. -/
def IsIsoartinian (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ c : ℕ → Submodule R M, Antitone c →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ i ≥ n, Nonempty ((c n) ≃ₗ[R] (c i))

/-- An isosimple submodule is nonzero and is linearly isomorphic to each of its nonzero
submodules, which are viewed here as submodules of the ambient module. -/
def IsIsosimple {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) : Prop :=
  L ≠ ⊥ ∧ ∀ K ≤ L, K ≠ ⊥ → Nonempty (K ≃ₗ[R] L)

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- MathOverflow 335885 quotes Theorem 2.9 of Facchini and Nazemian,
*Modules with chain conditions up to isomorphism* (doi:10.1016/j.jalgebra.2016.01.025).
Every isoartinian module contains an essential submodule `E`, meaning that `E` meets every
nonzero submodule nontrivially. The supremum of the independent family `S` is its internal
direct sum. -/
theorem main : IsIsoartinian R M →
    ∃ E : Submodule R M, (∀ N : Submodule R M, N ≠ ⊥ → N ⊓ E ≠ ⊥) ∧
      ∃ S : Set (Submodule R M), sSupIndep S ∧ (∀ L ∈ S, IsIsosimple L) ∧ sSup S = E := by
  sorry

end OMA.S_mo_335885
