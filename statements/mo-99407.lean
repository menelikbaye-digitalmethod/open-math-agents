import Mathlib

/-!
# The absolute Galois group of a Laurent series field
Source: https://mathoverflow.net/questions/99407
Credit: @Aryan-Poonacha
My question is whether the same holds true for arbitrary $K$ of positive charactersitic (perhaps we need to further assume that $K$ is infinite?).
This question had no accepted answer on 2026-11-29. Lior Bary-Soroker's
answer of 2012-06-13, following a discussion with Aaron Silberstein,
gives the Artin–Schreier family and the argument. Only the Lean
formalization is this submission's own. The remarks about splitting
the restriction map are left out. Galois extensions are taken inside
a separable closure, and generation is in the Krull topology.
-/
namespace OMA.S_mo_99407

theorem main :
    ∀ (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
      let F := LaurentSeries K
      let A := SeparableClosure F
      Infinite {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p} ∧
        ¬ ∃ S : Finset (A ≃ₐ[F] A), Dense (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) := by
  sorry

end OMA.S_mo_99407
